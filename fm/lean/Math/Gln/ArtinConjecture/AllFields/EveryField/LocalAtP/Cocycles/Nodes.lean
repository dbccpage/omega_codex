import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.Cocycles.Class
noncomputable section
namespace ArtinAllFields.EF.LocalAtP.PrimitiveCocycles
open ArtinSoluble ArtinSoluble.CA Gal RankInduction₂ Filter IsLocalRing
variable {p : ℕ} [hp : Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] {D : Setting p} {A : D.Cls} {R B τ : Type} [CommRing R]
  [CommRing B] [Algebra (ResidueField O) B] {s : Seeds D} {Q Q₀ : Set (Place p)} {ψ₁ ψ₂ : 𝔾 p → R} {γ : 𝔾 p → ℤ_[p]}

theorem anti_inert (h : IsAnti D s.F' Q γ) {w} (m : w ∈ s.inert) (n : w ∉ Q) {g} (k : g ∈ kp s) (d : g ∈ w.D) : γ g = 0 := by
  obtain ⟨σ, hσ, o⟩ := SetLike.not_le_iff_exists.1 (s.spec w m).2.2.1
  have c := s.galois.le D.c_mem
  have cj {x} (m : x ∈ s.F'.toSubgroup) : x * g * x⁻¹ ∈ kp s := ⟨mul_mem (mul_mem m k.1) (s.F'.toSubgroup.inv_mem m), conj_mem_E k.2 x⟩
  have u : complexConjugation p * σ⁻¹ ∈ kp s := ⟨mul_mem c (s.F'.toSubgroup.inv_mem hσ.2), (Subgroup.mul_mem_iff_of_index_two D.E.index_eq).2
    (iff_of_false (fun e => D.c_notMem ⟨D.c_mem, e⟩) (mt inv_mem_iff.1 o))⟩
  have add : ∀ x ∈ kp s, ∀ y ∈ kp s, γ (x * y) = γ x + γ y := h.add
  have cm : σ * g * σ⁻¹ * g⁻¹ ∈ kp s := mul_mem (cj hσ.2) (inv_mem k)
  have e₁ := add _ cm g k
  rw [h.unr w (fun o => o.elim (inert_tame m) n) _ cm (Place.commutator_mem_I hσ.1 d), inv_mul_cancel_right] at e₁
  have e₂ := add _ u _ (cj hσ.2)
  rw [show complexConjugation p * σ⁻¹ * (σ * g * σ⁻¹) = complexConjugation p * g * (complexConjugation p)⁻¹ * (complexConjugation p * σ⁻¹) by group, add _ (cj c) _ u, h.anti g k, e₁] at e₂
  exact add_self_eq_zero.1 (by linear_combination -e₂)

theorem anti_mul {F} (h : IsAnti D F Q γ) (c : ℤ_[p]) : IsAnti D F Q fun g => c * γ g :=
  ⟨fun g m x n => by rw [h.add g m x n, mul_add], continuousOn_const.mul h.cont, fun g m => by rw [h.anti g m, mul_neg],
    fun w n g m i => by rw [h.unr w n g m i, mul_zero]⟩

theorem IsChar.prod {ι : Type} [Fintype ι] {ψ : ι → 𝔾 p → R} (h : ∀ i, IsChar s Q (ψ i)) : IsChar s Q fun g => ∏ i, ψ i g :=
  ⟨fun g m x n => by simp only [(h _).mul g m x n, Finset.prod_mul_distrib], .prod _ fun i _ => (h i).cont,
    fun g m => Finset.prod_mul_distrib.symm.trans (Finset.prod_eq_one fun i _ => (h i).anti g m),
    fun w n g m k => Finset.prod_eq_one fun i _ => (h i).unr w n g m k, fun w n g m k => Finset.prod_eq_one fun i _ => (h i).inert w n g m k⟩

theorem IsChar.times (a : IsChar s Q ψ₁) (b : IsChar s Q ψ₂) : IsChar s Q fun g => ψ₁ g * ψ₂ g := by
  simpa using IsChar.prod (s := s) (Q := Q) (ψ := ![ψ₁, ψ₂]) (Fin.forall_fin_two.2 ⟨a, b⟩)

theorem cont_addChar [IsLocalRing R] (p0 : (p : R) = 0) (e : AddChar ℤ_[p] R) (h : ∀ c, e c - 1 ∈ maximalIdeal R) : IsCont R e := by
  have : CharP R p := (CharP.charP_iff_prime_eq_zero hp.out).2 p0
  refine isCont_self_iff.2 fun n c => ?_
  filter_upwards [Metric.closedBall_mem_nhds c (zpow_pos (Nat.cast_pos.2 hp.out.pos) (-n : ℤ))] with d m
  obtain ⟨x, k⟩ := Ideal.mem_span_singleton.1 ((PadicInt.norm_le_pow_iff_mem_span_pow _ _).1 (mem_closedBall_iff_norm.1 m))
  have := Ideal.pow_le_pow_right (Nat.lt_pow_self (n := n) hp.out.one_lt).le (Ideal.pow_mem_pow (h x) _)
  rw [sub_pow_char_pow, one_pow, ← e.map_nsmul_eq_pow, nsmul_eq_mul, Nat.cast_pow] at this
  rw [eq_add_of_sub_eq k, e.map_add_eq_mul, ← sub_one_mul]
  exact Ideal.mul_mem_right _ _ this

variable (O) in
def ser : AddChar ℤ_[p] (PowerSeries (ResidueField O)) :=
  ⟨fun c => (PowerSeries.binomialSeries ℤ_[p] c).map ((residue O).comp (padicIntHom p O)), by simp, by simp⟩

variable (O) in
def bin (c : ℤ_[p]) (f : MvPowerSeries τ B) : MvPowerSeries τ B :=
  PowerSeries.subst f ((PowerSeries.binomialSeries ℤ_[p] c).map ((residue O).comp (padicIntHom p O)))

variable (p) in
theorem p_zero (f : ResidueField O →+* R) : (p : R) = 0 := by
  rw [← map_natCast f, ← map_natCast (residue O), (residue_eq_zero_iff _).2 IsScal.p_mem, map_zero]

theorem ser_ne {c : ℤ_[p]} (h : c ≠ 0) : ser O c ≠ 1 := fun e => by
  have : CharP (PowerSeries (ResidueField O)) p := (CharP.charP_iff_prime_eq_zero hp.out).2 (p_zero p (O := O) PowerSeries.C)
  rw [PadicInt.unitCoeff_spec h, mul_comm, ← Nat.cast_pow, ← nsmul_eq_mul, AddChar.map_nsmul_eq_pow] at e
  have : ser O (PadicInt.unitCoeff h).1 = 1 := iterateFrobenius_inj _ p c.valuation (e.trans (map_one _).symm)
  exact ((PadicInt.unitCoeff h).isUnit.map ((residue O).comp (padicIntHom p O))).ne_zero (by simpa [ser] using congrArg (PowerSeries.coeff 1) this)

section
variable {f : MvPowerSeries τ B} (hf : f.constantCoeff = 0) (φ : MvPowerSeries τ B →+* R)
include hf

variable (p O) in
theorem exists_hom : ∃ g : PowerSeries (ResidueField O) →+* R, g .X = φ f ∧ ∀ c : ℤ_[p], φ (bin O c f) = g (ser O c) :=
  have h := PowerSeries.HasSubst.of_constantCoeff_zero hf
  ⟨φ.comp (PowerSeries.substAlgHom h).toRingHom, congrArg φ (PowerSeries.substAlgHom_X h),
    fun _ => congrArg φ (congrFun (PowerSeries.coe_substAlgHom h) _).symm⟩

theorem bin_mem {I : Ideal R} (m : φ f ∈ I) (c : ℤ_[p]) : φ (bin O c f) - 1 ∈ I := by
  obtain ⟨g, x, e⟩ := exists_hom p O hf φ
  rw [e, ← map_one g, ← map_sub]
  exact I.mem_of_dvd (map_dvd g (PowerSeries.X_dvd_iff.2 (by rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]; simp [ser, -PowerSeries.coeff_zero_eq_constantCoeff]))) (x ▸ m)

theorem isChar_bin [IsLocalRing R] (m : φ f ∈ maximalIdeal R) (lo : pPlaces p ⊆ Q) (hi : Q ⊆ pPlaces p ∪ D.all.set) (h : IsAnti D s.F' Q₀ γ)
    (le : Q₀ ⊆ Q) : IsChar s Q fun g => φ (bin O (γ g) f) := by
  obtain ⟨e, k⟩ : ∃ e : AddChar ℤ_[p] R, ∀ c, φ (bin O c f) = e c :=
    let ⟨g, _, e⟩ := exists_hom p O hf φ; ⟨g.toMonoidHom.compAddChar (ser O), e⟩
  simp only [k]
  refine ⟨fun g m x n => by rw [h.add g m x n, e.map_add_eq_mul],
    (cont_addChar (p_zero p (O := O) (φ.comp (algebraMap _ _))) e fun c => k c ▸ bin_mem hf φ m c).comp h.cont.restrict,
    fun g m => by rw [h.anti g m, ← e.map_add_eq_mul]; simp, fun w n g m i => ?_, fun w n g m d => ?_⟩
  · rw [h.unr w (fun o => n (o.elim (lo ·) (le ·))) g m i, e.map_zero_eq_one]
  · rw [anti_inert h n (fun o => (hi (le o)).elim (inert_tame n) fun a => a.1 (s.spec w n).1) m d, e.map_zero_eq_one]
end

theorem bin_ne {c : ℤ_[p]} (h : c ≠ 0) (d : ℤ_[p]) : bin O c (.X 0 : MvPowerSeries (Fin 2) (ResidueField O)) ≠ bin O d (.X 1) := fun e => by
  have s : MvPowerSeries.HasSubst ![(.X : PowerSeries (ResidueField O)), 0] :=
    MvPowerSeries.hasSubst_of_constantCoeff_zero (Fin.forall_fin_two.2 ⟨MvPowerSeries.constantCoeff_X _, rfl⟩)
  have : MvPowerSeries.substAlgHom s (bin O d (.X 1 : MvPowerSeries (Fin 2) (ResidueField O))) - 1 = 0 :=
    bin_mem (MvPowerSeries.constantCoeff_X 1) (MvPowerSeries.substAlgHom s).toRingHom (I := ⊥) (MvPowerSeries.substAlgHom_X s 1) d
  rw [← e, MvPowerSeries.coe_substAlgHom, bin, PowerSeries.subst, MvPowerSeries.subst_comp_subst_apply
    (MvPowerSeries.hasSubst_of_constantCoeff_zero fun _ => MvPowerSeries.constantCoeff_X _) s, MvPowerSeries.subst_X s, sub_eq_zero] at this
  exact ser_ne (O := O) h ((congrFun MvPowerSeries.subst_self (ser O c)).symm.trans this)

variable (O s) in
theorem exists_universal_class_holds {ι : Type} (k : ι → 𝔾 p → ℤ_[p]) (hk : ∀ i, k i = s.γ' ∨ k i = s.γ) :
    ∃ (E : ι → ι → 𝔾 p → MvPowerSeries (Fin 2) (ResidueField O)) (z zc : ι → ι → WildPrime D.K → MvPowerSeries (Fin 2) (ResidueField O)), ∀ i j,
      IsCls s.S.set (fun g => bin O (k i g) (.X 0)) (fun g => bin O (k j g) (.X 1)) (· ∈ s.S.primes) (¬ Wild ·)
        (algebraMap _ (FractionRing (MvPowerSeries (Fin 2) (ResidueField O)))) (E i j) (z i j) (zc i j) := by
  have : IsDomain (MvPowerSeries (Fin 2) (ResidueField O)) := NoZeroDivisors.to_isDomain _
  have : IsCNL (MvPowerSeries (Fin 2) (ResidueField O)) := {}
  have val (R : Type) [CommRing R] [IsDomain R] : ValuationRing (Localization.AtPrime (⊥ : Ideal R)) := by
    refine ValuationRing.iff_dvd_total.2 ⟨fun a b => (em (IsUnit a)).imp (·.dvd) fun h => ?_⟩
    have : a ∈ maximalIdeal _ := h
    rw [← Localization.AtPrime.map_eq_maximalIdeal, Ideal.map_bot, Ideal.mem_bot] at this
    exact this ▸ dvd_zero b
  have ch (i) (x : Fin 2) : IsChar s s.S.set fun g => bin O (k i g) (.X x : MvPowerSeries (Fin 2) (ResidueField O)) := by
    have this {Q₀ γ} := isChar_bin (O := O) (s := s) (Q₀ := Q₀) (γ := γ) (B := ResidueField O) (MvPowerSeries.constantCoeff_X x) (.id _)
      (fun u => by simpa using u.map MvPowerSeries.constantCoeff) s.stable.pPlaces_subset s.level.mem
    rcases hk i with e | e <;> rw [e]
    exacts [this s.anti' le_rfl, this s.anti (Set.empty_subset _)]
  have ne (i j) {g} (a : s.γ g ≠ 0) (b : s.γ' g ≠ 0) := sub_ne_zero.2 (bin_ne (O := O) (c := k i g) (by rcases hk i with e | e <;> rwa [e]) (k j g))
  choose E z zc h using fun i j => exists_class (p_zero p (O := O) MvPowerSeries.C) ⊥ s.stable (ch i 0) (ch j 1)
    (algebraMap _ (FractionRing (MvPowerSeries (Fin 2) (ResidueField O)))) (fun _ => IsFractionRing.to_map_eq_zero_iff)
    (s.ne.imp fun g h => ⟨h.1, ne i j h.2.1 h.2.2⟩) (P := (· ∈ s.S.primes)) (P' := (¬ Wild ·)) fun w m t =>
      ⟨s.S.mem_primes.1 m, (s.level.mem _ (s.S.mem_primes.1 m)).resolve_left t, ne i j (s.deep w m t).1 (s.deep w m t).2.1⟩
  exact ⟨E, z, zc, h⟩

theorem step2 {ι ν : Type} (s : Seeds D) (h : ∀ v : D.K.Prime, v.place ∈ A.set → s.γ (frob v) ≠ 0 ∧ s.γ' (frob v) ≠ 0 ∧ s.γ₁ (frob v) ≠ 0)
    (k : ι → 𝔾 p → ℤ_[p]) (hk : ∀ x, k x = s.γ' ∨ k x = s.γ) (c : ι → ℤ_[p]) (f : ι → MvPowerSeries ν (ResidueField O))
    (hf : ∀ x, (f x).constantCoeff = 0) (sep : ∀ c : ι → ℤ_[p], (∀ x, c x ≠ 0) → Function.Injective fun x => bin O (c x) (f x))
    (T : Finset D.K.Prime) (hT : ∀ w ∈ T, ¬ Wild w ∧ w.place.prime s.F' ⊆ s.S.set ∪ A.set ∧ w.place.prime s.F' ⊆ D.all.set)
    (γ : D.K.Prime → 𝔾 p → ℤ_[p]) (hγ : ∀ v ∈ T, IsAnti D s.F' (⋃ w ∈ T, w.place.prime s.F') (γ v))
    (χ : ι → 𝔾 p → MvPowerSeries (Option (ι × T)) (MvPowerSeries ν (ResidueField O)))
    (hχ : ∀ x g, χ x g = .C (bin O (k x g) (f x)) * (bin O (c x * s.γ₁ g) (.X none) * ∏ v : T, bin O (γ v.1 g) (.X (some (x, v)))))
    [IsDomain R] (φ : MvPowerSeries (Option (ι × T)) (MvPowerSeries ν (ResidueField O)) →+* R) (cnl : IsCNL R) (𝔮 : Ideal R) [pr : 𝔮.IsPrime]
    (dvr : IsDiscreteValuationRing (Localization.AtPrime 𝔮)) (hq : 𝔮.comap (φ.comp MvPowerSeries.C) = ⊥) (hX : ∀ i, φ (.X i) ∈ 𝔮)
    (loc : ∀ x, ¬ IsUnit (φ (.C (f x)))) : ∃ (E : ι → ι → 𝔾 p → R) (z zc : WildPrime D.K → ι → ι → R), ∀ x y, x ≠ y →
      IsCls (s.S.set ∪ ⋃ w ∈ T, w.place.prime s.F') (fun g => φ (χ x g)) (fun g => φ (χ y g)) (¬ Wild ·)
        (fun v => ∃ w ∈ T, v.place.prime s.F' = w.place.prime s.F') ((algebraMap (R ⧸ 𝔮) (FractionRing (R ⧸ 𝔮))).comp (Ideal.Quotient.mk 𝔮))
        (E x y) (z · x y) (zc · x y) := by
  have lev : ArtinSoluble.IsLevel s.F' (s.S.set ∪ ⋃ w ∈ T, w.place.prime s.F') := s.stable.union
    ⟨fun g m v n => let ⟨w, a, b⟩ := Set.mem_iUnion₂.1 n; Set.mem_iUnion₂.2 ⟨w, a, (Place.isPrimeSet_prime _ _).1 g m v b⟩,
      by rw [Set.image_iUnion₂]; exact T.finite_toSet.biUnion fun w _ => (Place.isPrimeSet_prime _ _).2⟩
  have hi : s.S.set ∪ ⋃ w ∈ T, w.place.prime s.F' ⊆ pPlaces p ∪ D.all.set :=
    Set.union_subset s.level.mem (Set.iUnion₂_subset fun w m _ n => .inr ((hT w m).2.2 n))
  have ch (x) : IsChar s (s.S.set ∪ ⋃ w ∈ T, w.place.prime s.F') fun g => φ (χ x g) := by
    have a {Q₀ γ} := isChar_bin (O := O) (s := s) (Q₀ := Q₀) (γ := γ) (hf x) (φ.comp MvPowerSeries.C) (loc x) lev.pPlaces_subset hi
    have b {Q₀ γ} (i) := isChar_bin (O := O) (s := s) (Q₀ := Q₀) (γ := γ) (MvPowerSeries.constantCoeff_X i) φ
      (le_maximalIdeal pr.ne_top (hX i)) lev.pPlaces_subset hi
    simp only [hχ, map_mul, map_prod]
    refine .times ?_ ((b _ (anti_mul s.anti₁ _) (Set.empty_subset _)).times (.prod fun v : T => b _ (hγ v v.2) Set.subset_union_right))
    rcases hk x with e | e <;> rw [e]
    exacts [a s.anti' Set.subset_union_left, a s.anti (Set.empty_subset _)]
  have ne {x y} (n : x ≠ y) {g} (a : s.γ g ≠ 0) (b : s.γ' g ≠ 0) : φ (χ x g) - φ (χ y g) ∉ 𝔮 := fun m => by
    have this (i) (c : ℤ_[p]) := Ideal.Quotient.eq.2 (bin_mem (O := O) (MvPowerSeries.constantCoeff_X i) φ (hX i) c)
    simp only [← Ideal.Quotient.eq, hχ, map_mul, map_prod, this, map_one, Finset.prod_const_one, mul_one] at m
    rw [Ideal.Quotient.eq, ← map_sub, ← map_sub] at m
    exact n (sep (k · g) (fun i => by rcases hk i with e | e <;> rwa [e]) (sub_eq_zero.1 (hq.le m)))
  choose! E z zc h using fun x y (n : x ≠ y) => exists_class (p_zero p (O := O) (φ.comp (algebraMap _ _))) 𝔮 lev (ch x) (ch y)
    ((algebraMap (R ⧸ 𝔮) (FractionRing (R ⧸ 𝔮))).comp (Ideal.Quotient.mk 𝔮))
    (fun _ => (IsFractionRing.to_map_eq_zero_iff (R := R ⧸ 𝔮)).trans Ideal.Quotient.eq_zero_iff_mem) (s.ne.imp fun g h => ⟨h.1, ne n h.2.1 h.2.2⟩)
    (P := (¬ Wild ·)) (P' := fun v => ∃ w ∈ T, v.place.prime s.F' = w.place.prime s.F') fun v t ⟨w, m, e⟩ =>
      have i := e.le (v.place.mem_prime_self _)
      ⟨.inr (Set.mem_iUnion₂.2 ⟨w, m, i⟩), (hT w m).2.2 i, ((hT w m).2.1 i).elim
        (fun m => have d := s.deep v (s.S.mem_primes.2 m) t; ne n d.1 d.2.1) fun m => ne n (h v m).1 (h v m).2.1⟩
  exact ⟨E, fun v x y => z x y v, fun v x y => zc x y v, h⟩

end ArtinAllFields.EF.LocalAtP.PrimitiveCocycles
