import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.Comparison.PresentedFunctors
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.Comparison.WilesFormula
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Representations.Models
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Lines.Defs

noncomputable section
namespace ArtinSoluble.R.ModelComparison₂
open Matrix Function Lines DiscreteCohomology Dual IsLocalRing

variable {p : ℕ} [Fact p.Prime] {K : LimitField p} {R ν ι κ κ' M M' : Type} [CommRing R] [Fintype ν] [DecidableEq ν]
  [AddCommGroup M] [Module R M] [AddCommGroup M'] [Module R M']
  {ρ : MatRep K.toSubgroup ν R} {S Z : Set (Place p)} {Q : ι → Marked p} {e ℓ : ι → ν → R}

structure Fixed (ρ : MatRep K.toSubgroup ν R) (Q : ι → Marked p) (e ℓ : ι → ν → R) : Prop where
  rep : ρ.IsRep R (pPlaces p)
  new : IsNew K (pPlaces p) Q
  one : ∀ i, ℓ i ⬝ᵥ e i = 1
  fix : ∀ i, ρ (inK K (Q i).φ) *ᵥ e i = e i
  row : ∀ i, ℓ i ᵥ* ρ (inK K (Q i).φ) = ℓ i

variable (ρ Q e) in
def globalCocycleFamily : Fam R K.toSubgroup ν :=
  Fam.lined (fun M _ _ => ρ.Z1 R (pPlaces p ∪ primes K Q) M) (fun i => inK K (Q i).τ) e

variable (ρ Q e) in
def strictSymbolFamily (Z : Set (Place p)) (z : Place p) : Fam R (Place p × Place p) ν :=
  Fam.lined (fun M _ _ => ρ.H1 R (pPlaces p ∪ primes K Q) Z M) (fun i => (z, inK K (Q i).τ • z)) e

theorem Fixed.coe_τ (h : Fixed ρ Q e ℓ) (i) : (inK K (Q i).τ : 𝔾 p) = (Q i).τ := by
  rw [inK_of_mem (h.new.deep i).isTau.1.2]

theorem Fixed.coe_φ (h : Fixed ρ Q e ℓ) (i) : (inK K (Q i).φ : 𝔾 p) = (Q i).φ := by
  rw [inK_of_mem (h.new.deep i).isFrob.1]

theorem Fixed.τ_mem (h : Fixed ρ Q e ℓ) (i) : (inK K (Q i).τ : 𝔾 p) ∈ (Q i).w.I := by
  rw [h.coe_τ]; exact (h.new.deep i).isTau.1.1

theorem Fixed.ρ_τ (h : Fixed ρ Q e ℓ) (i) : ρ (inK K (Q i).τ) = 1 := h.rep.unr _ ⟨_, h.new.not_mem i, h.τ_mem i⟩

theorem level_primes [Finite ι] (K : Subgroup (𝔾 p)) (Q : ι → Marked p) : IsLevel K (pPlaces p ∪ primes K Q) :=
  (isLevel_pPlaces _).union ⟨fun g hg w hw => by
    obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hw
    exact Set.mem_iUnion.2 ⟨i, (Place.isPrimeSet_prime K _).1 g hg w hi⟩, by
    rw [Set.image_iUnion]; exact Set.finite_iUnion fun i => (Place.isPrimeSet_prime K _).2⟩

theorem reps_sum {v : κ → Place p} {v' : κ' → Place p} (h : IsReps K S v) (h' : IsReps K Z v') (hS : IsStable K S)
    (hd : ∀ i, v' i ∉ S) : IsReps K (S ∪ Z) (Sum.elim v v') := by
  refine ⟨Sum.forall.2 ⟨fun i => .inl (h.mem i), fun i => .inr (h'.mem i)⟩,
    fun w hw => Sum.exists.2 (hw.imp (h.surj w) (h'.surj w)), ?_⟩
  rintro (i | i) (j | j) g hg H <;> simp only [Sum.elim_inl, Sum.elim_inr] at H
  · rw [h.inj i j g hg H]
  · exact (hd j (H ▸ hS g hg _ (h.mem i))).elim
  · exact (hd i ((hS.smul_mem_iff hg).1 (H ▸ h.mem j))).elim
  · rw [h'.inj i j g hg H]

variable [IsLocalRing R] [IsNoetherianRing R]

variable (R M) in
theorem exists_pow_kill [Finite M] : ∃ n : ℕ, ∀ r ∈ Ring.jacobson R ^ n, ∀ x : M, r • x = 0 := by
  have : ∀ x : M, ∃ n : ℕ, x ∈ Ring.jacobson R ^ n • (⊤ : Submodule R M) → x = 0 := fun x => by
    by_contra! H
    exact (H 0).2 (IsCont.krull Module.Finite.fg_top fun n => (H n).1)
  choose n hn using this
  obtain ⟨N, hN⟩ := Finite.exists_le n
  exact ⟨N, fun r hr x => hn _ (Submodule.smul_mem_smul (Ideal.pow_le_pow_right (hN _) hr) trivial)⟩

theorem mem_Z1S_iff_isContCocycle_of_finite [Finite M] {π : Representation R K.toSubgroup M} {h} :
    h ∈ Z1S π S ↔ IsContCocycle R π (inertiaOff K S) h := by
  constructor
  · rintro ⟨⟨⟨U, hU⟩, b⟩, c⟩
    refine ⟨fun _ _ => b _ _ trivial trivial, .of_isLocallyConstant ((IsLocallyConstant.iff_exists_open _).2 fun g =>
      ⟨{x | (g : 𝔾 p)⁻¹ * x ∈ U}, U.isOpen.preimage (continuous_const.mul continuous_subtype_val), by simp [one_mem],
        fun x hx => by simpa using hU g (g⁻¹ * x) trivial trivial hx⟩), fun g ⟨w, hw, hg⟩ => c w hw g hg⟩
  · intro a
    obtain ⟨n, hn⟩ := exists_pow_kill R M
    obtain ⟨V, hV, e⟩ := isOpen_induced_iff.1 (a.cont.isLocallyConstant hn {0})
    obtain ⟨U, hU⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one hV ((Set.ext_iff.1 e 1).2 a.one)
    exact ⟨⟨⟨U, fun g u _ _ hu => by simp [a.mul, show h u = 0 from e.le (hU hu)]⟩, fun _ _ _ _ => a.mul _ _⟩,
      fun w hw g hg => a.unr g ⟨w, hw, hg⟩⟩

variable (M) in
theorem isFin_tensor [Finite M] (h : ρ.IsRep R S) : IsFin p (ρ.tensor M) := by
  obtain ⟨n, hn⟩ := exists_pow_kill R (ν → M)
  refine ⟨inferInstance, smooth_of_isOpen fun x => (h.cont.orbit x).isLocallyConstant hn {x}, n, fun x => ?_⟩
  rw [← Nat.cast_smul_eq_nsmul R, Nat.cast_pow]
  exact hn _ (Ideal.pow_mem_pow (by rw [ringJacobson_eq_maximalIdeal]; exact h.p_mem) n) x

variable (ρ Q e M) in
def PairsL (v : κ → Place p) : Set (globalCocycleFamily ρ Q e M × (κ → ν → M)) :=
  {x | ∀ k (g : K.toSubgroup), (g : 𝔾 p) ∈ (v k).D → x.1.1 g = ρ.tensor M g (x.2 k) - x.2 k}

variable (K Q e M κ κ') in
def conds : (κ ⊕ κ') ⊕ ι → K.toSubgroup → Submodule R (ν → M) :=
  Sum.elim (Sum.elim ⊥ ⊤) fun i g => ⨅ _ : g = inK K (Q i).τ, LinearMap.range (along M (e i))

variable [Fintype ι] [Fintype κ] [Fintype κ']

variable (M) in
theorem Fixed.ln_selmer_eq_ln_pairs_add [Finite M] (h : Fixed ρ Q e ℓ) (v : κ → Place p) (v' : κ' → Place p) :
    ln (SelmerCocyclePairs (ρ.tensor M) (pPlaces p ∪ primes K Q) (Sum.elim (Sum.elim v v') fun i => (Q i).w) (conds K κ κ' M Q e)) =
      ln (PairsL M ρ Q e v) + Nat.card (κ' ⊕ ι) * ln (ν → M) := by
  have := finite_Z1S (isFin_tensor M h.rep) (level_primes K Q).1
  have E : SelmerCocyclePairs (ρ.tensor M) (pPlaces p ∪ primes K Q) (Sum.elim (Sum.elim v v') fun i => (Q i).w) (conds K κ κ' M Q e) ≃
      PairsL M ρ Q e v × (κ' ⊕ ι → ν → M) :=
    { toFun x := (⟨(⟨x.1.1.1, mem_Z1S_iff_isContCocycle_of_finite.1 x.1.1.2, fun i => by
        simpa [conds, h.ρ_τ] using x.2 (.inr i) _ ((Q i).w.I_le_D (h.τ_mem i))⟩, fun k => x.1.2 (.inl (.inl k))),
        fun k g hg => sub_eq_zero.1 (x.2 (.inl (.inl k)) g hg)⟩, fun i => x.1.2 (i.map .inr id))
      invFun x := ⟨(⟨x.1.1.1.1, mem_Z1S_iff_isContCocycle_of_finite.2 x.1.1.1.2.1⟩, Sum.elim (Sum.elim x.1.1.2 (x.2 ∘ .inl)) (x.2 ∘ .inr)), by
        rintro ((k | k) | i) g hg
        · exact sub_eq_zero.2 (x.1.2 k g hg)
        · trivial
        · refine (Submodule.mem_iInf _).2 ?_
          rintro rfl
          simpa [h.ρ_τ] using x.1.1.1.2.2 i⟩
      left_inv x := Subtype.ext (Prod.ext rfl (by funext i; rcases i with (k | k) | i <;> rfl))
      right_inv x := Prod.ext rfl (by funext i; rcases i with k | i <;> rfl) }
  have : Nonempty (PairsL M ρ Q e v) := ⟨(E 0).1⟩
  have := Finite.of_equiv _ E
  have : Finite (PairsL M ρ Q e v) := Finite.prod_left (κ' ⊕ ι → ν → M)
  rw [logCard_congr E, logCard_prod, ln_fun_eq_card_mul]

theorem Fixed.gain [Finite M] [Finite M'] (h : Fixed ρ Q e ℓ) (hK : TotallyComplex K.toSubgroup) {v : κ → Place p}
    (hv : IsReps K Z v) (hZ : IsStable K Z) (hp : Z ⊆ pPlaces p) (hne : (pPlaces p \ Z).Nonempty) (π : M →ₗ[R] M')
    (hπ : Surjective π) :
    ((1 + (K.toSubgroup.index / 2 : ℕ) - (∑ k, pDeg K (v k) : ℕ)) * Fintype.card ν + Fintype.card ι) * (ln M - ln M') ≤
      ln (PairsL M ρ Q e v) - ln (PairsL M' ρ Q e v) := by
  obtain ⟨n, v', hv'⟩ := ((isLevel_pPlaces K.toSubgroup).1.diff hZ).exists_reps
  obtain ⟨i₀, -⟩ := hv'.surj _ hne.choose_spec
  have r1 := reps_sum hv hv' hZ fun i => (hv'.mem i).2
  rw [Set.union_diff_cancel hp] at r1
  have r2 := reps_sum r1 (Z := primes K.toSubgroup Q) (v' := fun i => (Q i).w)
    ⟨fun i => Set.mem_iUnion.2 ⟨i, Place.mem_prime_self _ _⟩, fun w hw => let ⟨i, hi⟩ := Set.mem_iUnion.1 hw; ⟨i, hi⟩, h.new.inj⟩
    (isLevel_pPlaces _).1.1 h.new.not_mem
  have O : Onto (ρ.tensor M) (ρ.tensor M') (π.compLeft ν) :=
    ⟨isFin_tensor M h.rep, isFin_tensor M' h.rep, hπ.comp_left, fun g x => (mulVec_comp₂ π _ x).symm⟩
  have un : ∀ (M : Type) [AddCommGroup M] [Module R M], ∀ w ∉ pPlaces p, TrivialOn (ρ.tensor M) w.I :=
    fun M _ _ w hw g hg x => by simp [h.rep.unr g ⟨w, hw, hg⟩]
  have l0 : ∀ (M : Type) [AddCommGroup M] [Module R M] w, ln (Loc (ρ.tensor M) w ⊥) = 0 := fun M _ _ w => by
    rw [(Submodule.eq_bot_iff (Loc (ρ.tensor M) w ⊥)).2 fun c hc => funext hc.2]; simp [ln]
  have l1 : ∀ (M : Type) [AddCommGroup M] [Module R M] [Finite M] i,
      ln (Loc (ρ.tensor M) (Q i).w (conds K κ (Fin n) M Q e (.inr i))) = ln M + ln (ν → M) := fun M _ _ _ i => by
    refine (ln_loc_iInf_eq_add (isFin_tensor M h.rep) (h.new.deep i) (h.coe_τ i) (un M _ (h.new.not_mem i)) ?_).trans ?_
    · rintro _ ⟨x, rfl⟩
      exact mem_Z0_deep (h.new.deep i).1 (h.coe_φ i) (isFin_tensor M h.rep).smooth (un M _ (h.new.not_mem i))
        (by rw [MatRep.tensor_apply, mv_along, h.fix])
    · rw [logCard_congr (LinearEquiv.ofInjective (along M (e i)) fun a b H => by
        simpa [dot_along, h.one] using congrArg (dot (ℓ i)) H).toEquiv]
  have := O.eulerChar_le_ln_selmer_sub hK (level_primes K Q) r2 (fun w hw => un M w fun H => hw (.inl H)) (conds K κ _ M Q e)
    (conds K κ _ M' Q e) ?_ (.inl (.inr i₀)) rfl rfl
    (Sum.elim (Sum.elim (fun k => -(pDeg K (v k) * (ln (ν → M) - ln (ν → M')))) fun _ => ln (ν → M) - ln (ν → M'))
      fun _ => ln M + ln (ν → M) - (ln M' + ln (ν → M'))) rfl ?_
  · rw [h.ln_selmer_eq_ln_pairs_add M, h.ln_selmer_eq_ln_pairs_add M'] at this
    simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Finset.sum_neg_distrib, ← Finset.sum_mul,
      Finset.sum_const, nsmul_eq_mul, ln_fun_eq_card_mul, Nat.card_eq_fintype_card, Finset.card_univ, Fintype.card_sum,
      Nat.cast_add, Nat.cast_sum] at this ⊢
    linarith
  · rintro ((k | k) | i) g x hx
    · rw [show x = 0 from hx, map_zero]; exact zero_mem _
    · trivial
    · refine (Submodule.mem_iInf _).2 fun H => ?_
      obtain ⟨y, rfl⟩ := (Submodule.mem_iInf _).1 hx H
      exact ⟨π y, by ext; simp⟩
  · rintro ((k | k) | i)
    · exact le_of_le_of_eq (by simp) (congrArg₂ (· - ·) (l0 M _) (l0 M' _)).symm
    · exact le_of_eq_of_le (by simp only [Sum.elim_inl, Sum.elim_inr]; ring) (O.loc (v' k))
    · exact le_of_le_of_eq (by simp [pDeg, h.new.not_mem i]) (congrArg₂ (· - ·) (l1 M i) (l1 M' i)).symm

variable [Finite (ResidueField R)]

omit [Fintype ν] [DecidableEq ν] in
theorem Pres.exists_of_gain {I : Type} {F : Fam R I ν} (P : Pres F) (e : ℕ)
    (h : ∀ (M M' : Type) [AddCommGroup M] [Module R M] [Finite M] [AddCommGroup M'] [Module R M'] [Finite M']
      [Finite (F M)] [Finite (F M')] (π : M →ₗ[R] M'), Surjective π → e * (ln M - ln M') ≤ ln (F M) - ln (F M')) :
    ∃ P : Pres F, P.m + e ≤ P.n := P.exists_small e fun M M' _ _ _ _ _ _ _ _ π hπ => by
  have := Real.exp_le_exp.2 (show ln (F M') + e * ln M ≤ ln (F M) + e * ln M' by linarith [h M M' π hπ])
  simp only [Real.exp_add, Real.exp_nat_mul, exp_ln_eq_card] at this
  exact_mod_cast this

variable [IsAdicComplete (maximalIdeal R) R] {E : ImagQuad p}

theorem half_index (hK : K ≤ E.E) : K.toSubgroup.index / 2 = K.toSubgroup.relIndex E.E := by
  rw [← Subgroup.relIndex_mul_index (show K.toSubgroup ≤ E.E from hK), E.index_eq]; simp

theorem Fixed.exists_pres_globalCocycleFamily (h : Fixed ρ Q e ℓ) (hK : K ≤ E.E) : ∃ P : Pres (globalCocycleFamily ρ Q e),
    P.m + (Fintype.card ι + (Fintype.card ν + K.toSubgroup.relIndex E.E * Fintype.card ν)) ≤ P.n := by
  have hc : TotallyComplex K.toSubgroup := E.complex.mono hK
  obtain ⟨m, n, D, u, -, H, -⟩ := (h.rep.mono Set.subset_union_left).exists_presents_Z1 hc (level_primes K Q)
  obtain ⟨P⟩ : Nonempty (Pres (globalCocycleFamily ρ Q e)) := Pres.nonempty_lined ⟨m, n, D, u, fun M _ _ => H M⟩ _ h.one
  refine P.exists_of_gain _ fun M M' _ _ _ _ _ _ _ _ π hπ => ?_
  have k : ∀ (M : Type) [AddCommGroup M] [Module R M], ln (PairsL M ρ Q e Empty.elim) = ln (globalCocycleFamily ρ Q e M) := fun M _ _ =>
    logCard_congr ⟨fun x => x.1.1, fun x => ⟨(x, 0), isEmptyElim⟩, fun _ => Subtype.ext (Prod.ext rfl (Subsingleton.elim _ _)),
      fun _ => rfl⟩
  have := h.gain hc (Z := ∅) (v := Empty.elim) ⟨isEmptyElim, by simp, isEmptyElim⟩ (isPrimeSet_empty _).1 (by simp)
    ⟨E.v, E.v_mem, id⟩ π hπ
  rw [k, k, half_index hK, Fintype.sum_empty] at this
  push_cast at this ⊢
  linarith

theorem Fixed.exists_pres_strictSymbolFamily (h : Fixed ρ Q e ℓ) (hK : K ≤ E.E) {z : Place p} (hz : z ∈ E.ConjugatePlaces) :
    ∃ P : Pres (strictSymbolFamily ρ Q e E.ConjugatePlaces z), P.m + Fintype.card ι ≤ P.n := by
  have hc : TotallyComplex K.toSubgroup := E.complex.mono hK
  have hZ : IsPrimeSet K E.ConjugatePlaces := E.isPrimeSet_conjugatePlaces hK
  have st : ∀ g : K.toSubgroup, ∀ z ∈ E.ConjugatePlaces, g • z ∈ E.ConjugatePlaces := fun g => hZ.1 g g.2
  have hρ : ρ.IsRep R (pPlaces p ∪ primes K Q) := h.rep.mono Set.subset_union_left
  obtain ⟨m, n, D, u, H⟩ := hρ.exists_presents_H1 hc (level_primes K Q) hZ.1
    (E.Pbar_subset_pPlaces.trans Set.subset_union_left) ⟨z, hz⟩
  obtain ⟨P⟩ : Nonempty (Pres (strictSymbolFamily ρ Q e E.ConjugatePlaces z)) := Pres.nonempty_lined ⟨m, n, D, u, fun M _ _ => H M⟩ _ h.one
  obtain ⟨r, v, hv⟩ := hZ.exists_reps
  have k : ∀ (M : Type) [AddCommGroup M] [Module R M],
      ln (strictSymbolFamily ρ Q e E.ConjugatePlaces z M × (ν → M)) = ln (PairsL M ρ Q e v) := fun M _ _ => by
    have sy : ∀ b : strictSymbolFamily ρ Q e E.ConjugatePlaces z M, IsSymbol R (ρ.tensor M) (inertiaOff K (pPlaces p ∪ primes K Q)) E.ConjugatePlaces b.1 :=
      fun b => b.2.1
    refine logCard_congr (.ofBijective (fun x => ⟨(⟨fun g => x.1.1 (z, g • z) + (ρ.tensor M g x.2 - x.2),
      (ρ.Z1 R _ M).add_mem ((sy x.1).cocycle st hz) (hρ.cobd x.2), fun i => by simpa [h.ρ_τ] using x.1.2.2 i⟩,
      fun k => x.1.1 (v k, z) + x.2), fun k g hg => by
        simp only [(sy x.1).cocycle_eq st hz (hv.mem k) g, show g • v k = v k from hg, map_add]; abel⟩) ⟨?_, ?_⟩)
    · intro x y H
      have key : ∀ w ∈ E.ConjugatePlaces, x.1.1 (w, z) + x.2 = y.1.1 (w, z) + y.2 := fun w hw => by
        obtain ⟨k, g, hg, rfl⟩ := hv.surj w hw
        have := congrArg (fun t => ρ.tensor M ⟨g, hg⟩ (t.1.2 k) - t.1.1.1 ⟨g, hg⟩) H
        simp only [(sy _).cocycle_eq st hz (hv.mem k) ⟨g, hg⟩, map_add] at this
        change x.1.1 ((⟨g, hg⟩ : K.toSubgroup) • v k, z) + _ = y.1.1 ((⟨g, hg⟩ : K.toSubgroup) • v k, z) + _
        linear_combination (norm := abel) this
      have e2 : x.2 = y.2 := by simpa [(sy _).self] using key z hz
      simp only [e2, add_left_inj] at key
      exact Prod.ext (Subtype.ext ((sy _).ext (sy _) st hz (fun g => by rw [(sy x.1).swap, key _ (st g z hz), ← (sy _).swap])
        fun w hw => ⟨1, key _ (st 1 w hw)⟩)) e2
    · rintro ⟨⟨c, a⟩, ha⟩
      obtain ⟨b, hb, hbv⟩ := IsContCocycle.exists_symbol (Z := E.ConjugatePlaces) c.2.1 hρ.cobd (v := v)
        (fun w => ⟨fun hw => let ⟨k, g, hg, e⟩ := hv.surj w hw; ⟨k, ⟨g, hg⟩, e⟩, fun ⟨k, g, e⟩ => e ▸ st g _ (hv.mem k)⟩)
        (fun i j g => hv.inj i j g g.2) a ha
      obtain ⟨o, -⟩ := hv.surj z hz
      have e1 : ∀ g : K.toSubgroup, b (z, g • z) + (ρ.tensor M g (a o - b (v o, z)) - (a o - b (v o, z))) = c.1 g := fun g => by
        have := hbv o o g
        rw [hb.eq_sub hz (hv.mem o) (st g _ (hv.mem o))] at this
        rw [hb.cocycle_eq st hz (hv.mem o), map_sub]
        linear_combination (norm := abel) this
      refine ⟨(⟨b, hb, fun i => by simpa [← e1, h.ρ_τ] using c.2.2 i⟩, a o - b (v o, z)),
        Subtype.ext (Prod.ext (Subtype.ext (funext e1)) (funext fun k => ?_))⟩
      have := hbv k o 1
      rw [one_smul, hb.eq_sub hz (hv.mem k) (hv.mem o), IsContCocycle.one c.2.1, map_one, Module.End.one_apply] at this
      dsimp only
      linear_combination (norm := abel) this
  refine P.exists_of_gain _ fun M M' _ _ _ _ _ _ _ _ π hπ => ?_
  have := h.gain hc hv hZ.1 E.Pbar_subset_pPlaces ⟨E.v, E.v_mem, fun H => H.2 (Place.mem_prime_self _ _)⟩ π hπ
  have s : ∑ k, pDeg K (v k) = K.toSubgroup.relIndex E.E :=
    (Finset.sum_congr rfl fun k _ => if_pos (hv.mem k).1).trans (E.star.sum_locDeg (K := K) hK (by rwa [E.star_P]))
  rw [← k, ← k, half_index hK, s, logCard_prod, logCard_prod, ln_fun_eq_card_mul, ln_fun_eq_card_mul, Nat.card_eq_fintype_card] at this
  linarith

end ArtinSoluble.R.ModelComparison₂
