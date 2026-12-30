import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.Linking.Defs
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.TwistSmoothness.ClassGroupTorsionFree
set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace ArtinAllFieldsProofs.TwistSpaceSmoothness
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.RankInduction₂ ArtinAllFields.Gal ArtinSoluble ArtinSoluble.CA IsLocalRing Topology Filter

section rank0
variable {R : Type} [CommRing R]

omit [CommRing R] in
theorem rankOne_element_ext {g h : El 0 R} (e : g.y 0 0 = h.y 0 0) : g = h := by
  refine El.ext ?_ (funext fun j => j.elim0)
  ext i k
  fin_cases i; fin_cases k
  exact e

theorem gmul_y_zero_zero_eq_mul (t : Fin 0 → R) (g h : El 0 R) : (groupLaw₂ t g h).y 0 0 = g.y 0 0 * h.y 0 0 := by
  simp [groupMul_y_eq_algebraMul, orderMul_apply]

theorem one_y_zero_zero : (1 : El 0 R).y 0 0 = 1 := by simp

theorem orderPolyShift_00 (t : Fin 0 → R) (η : Fin 1 → R) (y : Mat 0 R) : orderPolyShift t η y 0 0 = η 0 := by
  simp [orderPolyShift]

theorem val_y_zero_zero (g : El 0 R) : ElementCoordinate.val g (.y 0 0) = g.y 0 0 - 1 := by
  simp [ElementCoordinate.val]

theorem coordOf_y_zero_zero (f : ElementCoordinate 0 → R) : (ElementCoordinate.of f).y 0 0 = 1 + f (.y 0 0) := by
  simp [ElementCoordinate.of]
end rank0

section pow
variable {C : Type} [CommRing C] (J : Ideal C)

theorem pow_p_sub_one_mem {p : ℕ} (hp : (p : C) ∈ J) {u : C} (hu : u - 1 ∈ J) (m : ℕ) : u ^ p ^ m - 1 ∈ J ^ (m + 1) := by
  induction m with
  | zero => simpa using hu
  | succ m ih =>
    have hv : u ^ p ^ m - 1 ∈ J := Ideal.pow_le_self (Nat.succ_ne_zero m) ih
    have hs : ∑ i ∈ Finset.range p, (u ^ p ^ m) ^ i ∈ J := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sum]
      have h1 : Ideal.Quotient.mk J (u ^ p ^ m) = 1 := by
        rw [← map_one (Ideal.Quotient.mk J)]; exact Ideal.Quotient.eq.2 hv
      simp only [map_pow, h1, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
      exact (Ideal.Quotient.eq_zero_iff_mem.2 hp)
    have := Ideal.mul_mem_mul ih hs
    rw [← pow_succ, mul_comm, geom_sum_mul] at this
    rwa [← pow_mul, ← pow_succ] at this
end pow

section factor
variable {p : ℕ} [Fact p.Prime] {D : Setting p}

instance (S : D.K.Lev) (X : Finset D.K.Prime) : IsClosed (old S X : Set S.LevelClassGroup) := Subgroup.isClosed_topologicalClosure _

variable {C : Type} [CommRing C] [IsLocalRing C]

def cong {G' : Type} [Group G'] (y : G' →* Cˣ) (n : ℕ) : Subgroup G' :=
  ((Units.map (Ideal.Quotient.mk (maximalIdeal C ^ n)).toMonoidHom).comp y).ker

theorem mem_cong {G' : Type} [Group G'] {y : G' →* Cˣ} {n : ℕ} {g : G'} : g ∈ cong y n ↔ (y g : C) - 1 ∈ maximalIdeal C ^ n := by
  simp only [cong, MonoidHom.mem_ker, MonoidHom.comp_apply, Units.ext_iff, Units.coe_map, Units.val_one,
    RingHom.toMonoidHom_eq_coe, MonoidHom.coe_coe]
  rw [← map_one (Ideal.Quotient.mk _), Ideal.Quotient.eq]

theorem factor (S : D.K.Lev) (X : Finset D.K.Prime) [IsHausdorff (maximalIdeal C) C]
    (hp : (p : C) ∈ maximalIdeal C) (x : D.K.G →* Cˣ) (h1 : ∀ g, (x g : C) - 1 ∈ maximalIdeal C)
    (hc : ∀ n, ∀ᶠ g in 𝓝 (1 : D.K.G), (x g : C) - 1 ∈ maximalIdeal C ^ n)
    (hu : ∀ g ∈ inertiaOff D.K.G S.set, x g = 1) (ho : ∀ v : D.K.Prime, Wild v ∨ v ∈ X → ∀ g ∈ Dec v, x g = 1) :
    ∃ χ : S.LevelClassGroup ⧸ old S X →* Cˣ, ∀ g, χ (QuotientGroup.mk (S.toCl g)) = x g := by
  have one {G' : Type} [Group G'] {y : G' →* Cˣ} {g : G'} (h : ∀ n, g ∈ cong y n) : y g = 1 :=
    Units.ext (sub_eq_zero.1 (eq_zero_of_mem_pow (maximalIdeal C) fun n => mem_cong.1 (h n)))
  have opn (n : ℕ) : IsOpen (cong x n : Set D.K.G) :=
    Subgroup.isOpen_of_mem_nhds _ (g := 1) ((hc n).mono fun g h => mem_cong.2 h)
  have hcl (n : ℕ) : clKer D.K.G S.set ≤ cong x n := by
    refine sInf_le ⟨opn n, Abelianization.commutator_subset_ker _, ⟨n, fun g => ?_⟩, fun w hw g hg => ?_⟩
    · rw [mem_cong, map_pow, Units.val_pow_eq_pow_val]
      exact Ideal.pow_le_pow_right (Nat.le_succ n) (pow_p_sub_one_mem _ hp (h1 g) n)
    · rw [mem_cong, hu g ⟨w, hw, Subgroup.mem_subgroupOf.1 hg⟩, Units.val_one, sub_self]
      exact zero_mem _
  have hker : clKer D.K.G S.set ≤ x.ker := fun g h => MonoidHom.mem_ker.2 (one fun n => hcl n h)
  let x1 : S.LevelClassGroup →* Cˣ := QuotientGroup.lift (clKer D.K.G S.set) x hker
  have hd (g : D.K.G) : x1 (S.toCl g) = x g := rfl
  have hold : old S X ≤ (x1).ker := by
    intro c hc'
    refine one fun n => ?_
    have pre : (S.toCl : D.K.G → S.LevelClassGroup) ⁻¹' (cong (x1) n : Set S.LevelClassGroup) = cong x n := by
      ext g; simp only [Set.mem_preimage, SetLike.mem_coe, mem_cong, hd]
    have o : IsOpen (cong (x1) n : Set S.LevelClassGroup) :=
      (QuotientGroup.isQuotientMap_mk (clKer D.K.G S.set)).isOpen_preimage.1 (pre ▸ opn n)
    refine Subgroup.topologicalClosure_minimal _ ((Subgroup.closure_le _).2 ?_) (Subgroup.isClosed_of_isOpen _ o) hc'
    rintro _ ⟨v, hv, g, hg, rfl⟩
    rw [SetLike.mem_coe, mem_cong, hd, ho v hv g hg, Units.val_one, sub_self]
    exact zero_mem _
  exact ⟨QuotientGroup.lift (old S X) (x1) hold, fun g => by rw [QuotientGroup.lift_mk, hd]⟩
end factor

section coords
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {n : ℕ} {R : Type} [CommRing R]

theorem coordOf_coord_val (g : El n R) : ElementCoordinate.of (fun a => ElementCoordinate.val g a) = g :=
  El.ext (by ext i k; simp [ElementCoordinate.of, ElementCoordinate.val]) (funext fun j => by simp [ElementCoordinate.of, ElementCoordinate.val])

theorem sol_of_co (P : Sol F n R) : Sol.of P.co = P := by
  apply Sol.ext
  · rfl
  · funext v g i; simp [Sol.of, Sol.co, Loc.of, Loc.co, Par.of, Par.co]
  · rfl
  · funext v g; exact coordOf_coord_val _
  · funext g; exact coordOf_coord_val _
  · rfl
  · funext v; exact coordOf_coord_val _
end coords

section univ
variable {p : ℕ} [Fact p.Prime] {D : Setting p} (O : Type) [CommRing O] [IsScal p O]

abbrev T2 (p : ℕ) [Fact p.Prime] (a : ℕ) : Type := Multiplicative (Fin a → ℤ_[p])
def bas {a : ℕ} (k : Fin a) : T2 p a := Multiplicative.ofAdd (Pi.single k 1)

instance pcO : PComplete p O := PComplete.of_mem (maximalIdeal O) IsScal.p_mem
instance isCompleteNoetherianLocal_lambda (a : ℕ) : IsCNL (Iwasawa O (T2 p a)) := ⟨⟩

theorem of_sub_one_mem {a : ℕ} (t : T2 p a) : Iwasawa.of O t - 1 ∈ maximalIdeal (Iwasawa O (T2 p a)) := by
  rw [Iwasawa.maximalIdeal_eq]; exact Iwasawa.of_sub_one_mem_adicIdeal _ _

theorem p_mem_Λ (a : ℕ) : ((p : ℕ) : Iwasawa O (T2 p a)) ∈ maximalIdeal (Iwasawa O (T2 p a)) := by
  rw [← map_natCast (algebraMap O (Iwasawa O (T2 p a)))]
  exact map_nonunit _ _ IsScal.p_mem

theorem adicCont_univ (a : ℕ) : Iwasawa.AdicCont (maximalIdeal (Iwasawa O (T2 p a))) (Iwasawa.univChar O (T2 p a)) :=
  Iwasawa.AdicCont.of_sub_one_mem (p := p) (p_mem_Λ O a) fun t => of_sub_one_mem O t

theorem isCont_of {a : ℕ} (q : D.K.G →ₜ* T2 p a) :
    IsCont (Iwasawa O (T2 p a)) fun g : D.K.G => Iwasawa.of O (q g) - 1 := by
  refine ⟨⊤, Module.Finite.fg_top, fun _ => trivial, fun n g => ?_⟩
  obtain ⟨V, hV⟩ := adicCont_univ O a n
  have o : IsOpen {g' : D.K.G | q (g⁻¹ * g') ∈ V} :=
    V.isOpen.preimage (q.continuous.comp (continuous_const_mul g⁻¹))
  filter_upwards [o.mem_nhds (by simp)] with g' hg'
  rw [ringJacobson_eq_maximalIdeal, Ideal.smul_eq_mul, Ideal.mul_top]
  have e1 : q g' = q g * q (g⁻¹ * g') := by rw [← map_mul, mul_inv_cancel_left]
  have e : Iwasawa.of O (q g') - 1 - (Iwasawa.of O (q g) - 1) = Iwasawa.of O (q g) * (Iwasawa.of O (q (g⁻¹ * g')) - 1) := by
    rw [e1, map_mul]; ring
  rw [e]
  have h := hV _ hg'
  rw [Iwasawa.univChar, MonoidHom.coe_toHomUnits] at h
  exact Ideal.mul_mem_left _ _ h

variable {O} {a : ℕ}
def U (q : D.K.G →* T2 p a) (fr : WildPrime D.K → Fin a) : Sol D.K 0 (Iwasawa O (T2 p a)) where
  w := 0
  δ _ _ _ := 1
  t := 0
  c _ _ := 1
  x g := ⟨Matrix.of fun _ _ => Iwasawa.of O (q g), 0⟩
  η v _ := Iwasawa.of O (q (tau v.1)) - 1
  j v := ⟨Matrix.of fun _ _ => Iwasawa.of O (bas (fr v)), 0⟩

variable (S : D.K.Lev) (q : D.K.G →ₜ* T2 p a) (fr : WildPrime D.K → Fin a)

theorem U_isSol (hu : ∀ g ∈ inertiaOff D.K.G S.set, q g = 1) (hw : ∀ v : D.K.Prime, Wild v → ∀ g ∈ Dec v, q g = 1) :
    IsSol S (U (O := O) q.toMonoidHom fr) where
  chr v i := ⟨fun _ _ => (mul_one 1).symm, IsCont.const _, fun _ _ => rfl⟩
  comp v := ⟨rfl, fun _ _ => (one_groupMul _ _).symm, fun e => IsCont.const (ElementCoordinate.val (1 : El 0 _) e)⟩
  tors v g _ := ⟨by simp [U], fun j => j.elim0⟩
  rep := by
    refine ⟨rankOne_element_ext (by simp [U]), fun g h => rankOne_element_ext (by simp [U, gmul_y_zero_zero_eq_mul]), fun e => ?_⟩
    cases e with
    | y i k =>
      fin_cases i; fin_cases k
      convert isCont_of O q using 1
      funext g; simp [U, ElementCoordinate.val]
    | e j => exact j.elim0
  unr g hg := rankOne_element_ext (by simp [U, hu g hg])
  chart v := by
    ext i k; fin_cases i; fin_cases k
    simp [U, orderPolyShift_00]
  η_zero v hv := funext fun _ => by
    have : q (tau v.1) = 1 := hu _ ⟨v.1.place, fun h => hv ((S.mem_primes).2 h), (isTau_tau v.2).1.1.1⟩
    simp [U, this]
  frame v g := rankOne_element_ext (by simp [U, gmul_y_zero_zero_eq_mul, hw v.1 v.2 g g.2])

theorem U_co_mem (i : SCo D.K 0) : (U (O := O) q.toMonoidHom fr).co i ∈ maximalIdeal (Iwasawa O (T2 p a)) := by
  rcases i with ((_ | ⟨v, g, i⟩) | j | ⟨v, g, (⟨i, k⟩ | j)⟩) | ⟨g, (⟨i, k⟩ | j)⟩ | ⟨v, i⟩ | ⟨v, (⟨i, k⟩ | j)⟩
  · simp [Sol.co, Loc.co, Par.co, U]
  · simp [Sol.co, Loc.co, Par.co, U]
  · exact j.elim0
  · fin_cases i; fin_cases k; simp [Sol.co, Loc.co, U, ElementCoordinate.val]
  · exact j.elim0
  · fin_cases i; fin_cases k; simpa [Sol.co, U, ElementCoordinate.val] using of_sub_one_mem O (q g)
  · exact j.elim0
  · simpa [Sol.co, U] using of_sub_one_mem O (q (tau v.1))
  · fin_cases i; fin_cases k; simpa [Sol.co, U, ElementCoordinate.val] using of_sub_one_mem O (bas (fr v))
  · exact j.elim0
end univ

section main
variable {p : ℕ} [Fact p.Prime] {D : Setting p} {O : Type} [CommRing O] [IsScal p O]
variable {S : D.K.Lev} {X : Finset D.K.Prime} {r k : ℕ}

def ε (wk : WildPrime D.K ≃ Fin k) : Fin r ⊕ WildPrime D.K ≃ Fin (r + k) := (Equiv.sumCongr (Equiv.refl _) wk).trans finSumFinEquiv

def incl (wk : WildPrime D.K ≃ Fin k) : Multiplicative (Fin r → ℤ_[p]) →ₜ* T2 p (r + k) where
  toFun t := Multiplicative.ofAdd fun j => Sum.elim (fun i => Multiplicative.toAdd t i) (fun _ => 0) ((ε wk).symm j)
  map_one' := by
    apply Multiplicative.toAdd.injective; funext j
    simp only [toAdd_ofAdd, toAdd_one]; cases (ε wk).symm j <;> rfl
  map_mul' s t := by
    apply Multiplicative.toAdd.injective; funext j
    simp only [toAdd_ofAdd, toAdd_mul, Pi.add_apply]; cases (ε wk).symm j <;> simp
  continuous_toFun := by
    refine continuous_ofAdd.comp (continuous_pi fun j => ?_)
    cases (ε wk).symm j
    · exact (continuous_apply _).comp continuous_toAdd
    · exact continuous_const

theorem incl_apply (wk : WildPrime D.K ≃ Fin k) (t : Multiplicative (Fin r → ℤ_[p])) : incl (p := p) wk t =
    Multiplicative.ofAdd fun j => Sum.elim (fun i => Multiplicative.toAdd t i) (fun _ => 0) ((ε wk).symm j) := rfl

theorem incl_basis (wk : WildPrime D.K ≃ Fin k) (i : Fin r) :
    incl (p := p) wk (Multiplicative.ofAdd (Pi.single i 1)) = bas ((ε wk) (.inl i)) := by
  apply Multiplicative.toAdd.injective; funext j
  obtain ⟨c, rfl⟩ := (ε wk).surjective j
  rw [incl_apply, bas, toAdd_ofAdd, toAdd_ofAdd, Equiv.symm_apply_apply]
  rcases c with i' | v
  · simp [Pi.single_apply, (ε wk).injective.eq_iff]
  · simp [Pi.single_apply, (ε wk).injective.eq_iff]

def piS (e : S.LevelClassGroup ⧸ old S X ≃ₜ* Multiplicative (Fin r → ℤ_[p])) : D.K.G →ₜ* Multiplicative (Fin r → ℤ_[p]) where
  toFun g := e (QuotientGroup.mk (S.toCl g))
  map_one' := by simp
  map_mul' g h := by simp
  continuous_toFun := e.continuous.comp (continuous_quot_mk.comp S.toCl.continuous)

theorem piS_apply (e : S.LevelClassGroup ⧸ old S X ≃ₜ* Multiplicative (Fin r → ℤ_[p])) (g : D.K.G) :
    piS e g = e (QuotientGroup.mk (S.toCl g)) := rfl

theorem piS_surjective (e : S.LevelClassGroup ⧸ old S X ≃ₜ* Multiplicative (Fin r → ℤ_[p])) : Function.Surjective (piS e) := fun t => by
  obtain ⟨c, hc⟩ := QuotientGroup.mk_surjective (e.symm t)
  obtain ⟨g, rfl⟩ := toCl_surjective D.K.G S.set c
  exact ⟨g, by rw [piS_apply, show (QuotientGroup.mk (S.toCl g) : S.LevelClassGroup ⧸ old S X) = e.symm t from hc, ContinuousMulEquiv.apply_symm_apply]⟩
end main

section maps
variable {p : ℕ} [Fact p.Prime] {D : Setting p} (O : Type) [CommRing O] [IsScal p O]
variable {S : D.K.Lev} {X : Finset D.K.Prime} {r k : ℕ}
variable (e : S.LevelClassGroup ⧸ old S X ≃ₜ* Multiplicative (Fin r → ℤ_[p])) (wk : WildPrime D.K ≃ Fin k)

def qq : D.K.G →ₜ* T2 p (r + k) := (incl wk).comp (piS e)
def frm : WildPrime D.K → Fin (r + k) := fun v => ε wk (.inr v)
def gs (i : Fin r) : D.K.G := (piS_surjective e (Multiplicative.ofAdd (Pi.single i 1))).choose
theorem piS_gs_eq_ofAdd_single (i : Fin r) : piS e (gs e i) = Multiplicative.ofAdd (Pi.single i 1) :=
  (piS_surjective e (Multiplicative.ofAdd (Pi.single i 1))).choose_spec
theorem inclProjection_apply (g : D.K.G) : qq e wk g = incl wk (piS e g) := rfl
theorem qq_gs_eq_bas (i : Fin r) : qq e wk (gs e i) = bas (ε wk (.inl i)) := by rw [inclProjection_apply, piS_gs_eq_ofAdd_single, incl_basis]

theorem qq_eq_one_of_mem_inertiaOff (g : D.K.G) (hg : g ∈ inertiaOff D.K.G S.set) : qq e wk g = 1 := by
  obtain ⟨w, hw, hg⟩ := hg
  have : S.toCl g = 1 := (ArtinSoluble.cl_coe _).symm.trans (ArtinSoluble.cl_eq_one_of_mem_I hw hg)
  rw [inclProjection_apply, piS_apply, this, QuotientGroup.mk_one, map_one, map_one]

theorem qq_eq_one_of_mem_decomposition (v : D.K.Prime) (hv : Wild v ∨ v ∈ X) (g : D.K.G) (hg : g ∈ Dec v) : qq e wk g = 1 := by
  have : (QuotientGroup.mk (S.toCl g) : S.LevelClassGroup ⧸ old S X) = 1 :=
    (QuotientGroup.eq_one_iff _).2 (Subgroup.le_topologicalClosure _ (Subgroup.subset_closure ⟨v, hv, g, hg, rfl⟩))
  rw [inclProjection_apply, piS_apply, this, map_one, map_one]

def U0 : Sol D.K 0 (Iwasawa O (T2 p (r + k))) := U (O := O) (qq e wk).toMonoidHom (frm wk)

instance analytic_iwasawa (a : ℕ) : AnalyticLocalRing O (Iwasawa O (T2 p a)) := AnalyticLocalRing.of_isCNL

def φ0 : 𝒰 O D.K 0 →ₐ[O] Iwasawa O (T2 p (r + k)) := (U0 O e wk).hom O

theorem φ0_X (c : SCo D.K 0) : φ0 O e wk (Ser.X O c) = (U0 O e wk).co c :=
  Ser.ev_X (U_co_mem (O := O) (qq e wk) (frm wk)) c

instance φ0_local : IsLocalHom (φ0 O e wk) :=
  (Ser.isLocalHom_iff _).2 fun c => by rw [φ0_X]; exact U_co_mem (O := O) (qq e wk) (frm wk) c

def cv : Fin (r + k) → SCo D.K 0 := fun j => Sum.elim (fun i => .x (gs e i) (.y 0 0)) (fun v => .j v (.y 0 0)) ((ε wk).symm j)

omit [IsScal p O] in
theorem coord_eq_iwasawa_of_sub_one (j : Fin (r + k)) : (U0 O e wk).co (cv e wk j) = Iwasawa.of O (bas j) - 1 := by
  obtain ⟨c, rfl⟩ := (ε wk).surjective j
  rcases c with i | v
  · simp [cv, U0, U, Sol.co, ElementCoordinate.val, qq_gs_eq_bas]
  · simp [cv, U0, U, Sol.co, ElementCoordinate.val, frm]

def serEquivMvPowerSeries (a : ℕ) : Ser O (Fin a) ≃ₐ[O] MvPowerSeries (Fin a) O := (Ser.exists_equiv (O := O) (σ := Fin a)).choose
omit [Fact p.Prime] in
theorem serEquivMvPowerSeries_X {a : ℕ} (j : Fin a) : serEquivMvPowerSeries O a (Ser.X O j) = MvPowerSeries.X j :=
  (Ser.exists_equiv (O := O) (σ := Fin a)).choose_spec j

def ψ0 : Iwasawa O (T2 p (r + k)) →ₐ[O] 𝒰 O D.K 0 :=
  (Ser.ev O fun j => Ser.X O (cv e wk j)).comp
    ((serEquivMvPowerSeries O (r + k)).symm.toAlgHom.comp (Iwasawa.coords O (ContinuousMulEquiv.refl (T2 p (r + k)))).toAlgHom)

theorem coords_bas {a : ℕ} (j : Fin a) :
    Iwasawa.coords O (ContinuousMulEquiv.refl (T2 p a)) (Iwasawa.of O (bas j)) = 1 + MvPowerSeries.X j :=
  Iwasawa.coords_of_basis _ j

theorem ψ0_bas (j : Fin (r + k)) : ψ0 O e wk (Iwasawa.of O (bas j)) = 1 + Ser.X O (cv e wk j) := by
  simp only [ψ0, AlgHom.comp_apply]
  erw [coords_bas]
  rw [map_add, map_one, map_add, map_one]
  erw [show (serEquivMvPowerSeries O (r + k)).symm (MvPowerSeries.X j) = Ser.X O j from (AlgEquiv.symm_apply_eq _).2 (serEquivMvPowerSeries_X O j).symm]
  rw [Ser.ev_X (fun j => Ser.X_mem _)]

theorem φψ (x : Iwasawa O (T2 p (r + k))) : φ0 O e wk (ψ0 O e wk x) = x := by
  have h : ((φ0 O e wk).comp (ψ0 O e wk)).toRingHom = RingHom.id _ := by
    refine Iwasawa.ringHom_ext_basis (ContinuousMulEquiv.refl (T2 p (r + k))) (maximalIdeal _) (fun j => ?_) (fun c => ?_) (fun j => ?_)
    · change φ0 O e wk (ψ0 O e wk (Iwasawa.of O (bas j))) - 1 ∈ _
      rw [ψ0_bas, map_add, map_one, φ0_X, coord_eq_iwasawa_of_sub_one]; simpa using of_sub_one_mem O (bas j)
    · simp
    · change φ0 O e wk (ψ0 O e wk (Iwasawa.of O (bas j))) = Iwasawa.of O (bas j)
      rw [ψ0_bas, map_add, map_one, φ0_X, coord_eq_iwasawa_of_sub_one]; ring
  exact DFunLike.congr_fun h x
end maps

section points
variable {p : ℕ} [Fact p.Prime] {D : Setting p} (O : Type) [CommRing O] [IsScal p O]
variable {S : D.K.Lev} {X : Finset D.K.Prime} {r k : ℕ}

def TwCond (S : D.K.Lev) (X : Finset D.K.Prime) {B : Type} [CommRing B] (P : Sol D.K 0 B) : Prop :=
  IsSol S P ∧ P.w = 0 ∧ (∀ v g, P.δ v g 0 = 1) ∧ (∀ v g, P.c v g = 1) ∧ ∀ v ∈ X, ∀ g ∈ Dec v, P.x g = 1

omit [IsScal p O] in
theorem mem_twists {x : 𝒰 O D.K 0} : x ∈ ArtinAllFieldsProofs.TwoBlockLinking.twists O D S X ↔ ∀ (B : Type) [CommRing B] [Algebra O B] [IsCNL B]
    (f : 𝒰 O D.K 0 →ₐ[O] B) [IsLocalHom f], TwCond S X (Sol.of fun i => f (Ser.X O i)) → f x = 0 := by
  simp only [ArtinAllFieldsProofs.TwoBlockLinking.twists, Ser.cut, Submodule.mem_iInf, RingHom.mem_ker, TwCond]

theorem isUnit_of_sub_one {C : Type} [CommRing C] [IsLocalRing C] {u : C} (h : u - 1 ∈ maximalIdeal C) : IsUnit u := by
  by_contra hu
  exact (maximalIdeal.isMaximal C).ne_top ((Ideal.eq_top_iff_one _).2 (by simpa using sub_mem ((mem_maximalIdeal u).2 hu) h))

variable (e : S.LevelClassGroup ⧸ old S X ≃ₜ* Multiplicative (Fin r → ℤ_[p])) (wk : WildPrime D.K ≃ Fin k)

theorem twists_le_ker : ArtinAllFieldsProofs.TwoBlockLinking.twists O D S X ≤ RingHom.ker (φ0 O e wk) := fun x hx => by
  refine (mem_twists O).1 hx _ (φ0 O e wk) ?_
  have : (fun i => φ0 O e wk (Ser.X O i)) = (U0 O e wk).co := funext (φ0_X O e wk)
  rw [this, sol_of_co]
  refine ⟨U_isSol S (qq e wk) (frm wk) (qq_eq_one_of_mem_inertiaOff e wk) (fun v hv => qq_eq_one_of_mem_decomposition e wk v (.inl hv)), rfl, fun _ _ => rfl, fun _ _ => rfl,
    fun v hv g hg => rankOne_element_ext (by simp [U0, U, qq_eq_one_of_mem_decomposition e wk v (.inr hv) g hg])⟩
end points

section key
variable {p : ℕ} [Fact p.Prime] {D : Setting p} (O : Type) [CommRing O] [IsScal p O]
variable {S : D.K.Lev} {X : Finset D.K.Prime} {r k : ℕ}
variable (e : S.LevelClassGroup ⧸ old S X ≃ₜ* Multiplicative (Fin r → ℤ_[p])) (wk : WildPrime D.K ≃ Fin k)

theorem key {B : Type} [CommRing B] [Algebra O B] [IsCNL B] (f : 𝒰 O D.K 0 →ₐ[O] B) [IsLocalHom f]
    (h : TwCond S X (Sol.of fun i => f (Ser.X O i))) (x : 𝒰 O D.K 0) : f x = f (ψ0 O e wk (φ0 O e wk x)) := by
  set P : Sol D.K 0 B := Sol.of fun i => f (Ser.X O i) with hP
  have locB : IsLocalHom (algebraMap O B) := by
    have l1 : IsLocalHom (algebraMap O (𝒰 O D.K 0)) := AnalyticLocalRing.loc (O := O)
    have l2 : IsLocalHom (f : 𝒰 O D.K 0 →+* B) := ⟨fun a h => IsLocalHom.map_nonunit (f := f) a h⟩
    have : algebraMap O B = (f : 𝒰 O D.K 0 →+* B).comp (algebraMap O (𝒰 O D.K 0)) := by ext a; simp
    rw [this]; exact RingHom.isLocalHom_comp _ _
  have : AnalyticLocalRing O B := AnalyticLocalRing.of_isCNL
  have fX (c : SCo D.K 0) : f (Ser.X O c) ∈ maximalIdeal B := (Ser.isLocalHom_iff f).1 ‹_› c
  have hp : ((p : ℕ) : B) ∈ maximalIdeal B := by
    rw [← map_natCast (algebraMap O B)]; exact map_nonunit _ _ IsScal.p_mem
  have xy (g : D.K.G) : (P.x g).y 0 0 = 1 + f (Ser.X O (.x g (.y 0 0))) := coordOf_y_zero_zero (fun a => f (Ser.X O (.x g a)))
  have jy (v : WildPrime D.K) : (P.j v).y 0 0 = 1 + f (Ser.X O (.j v (.y 0 0))) := coordOf_y_zero_zero (fun a => f (Ser.X O (.j v a)))
  let x0' : D.K.G →* B :=
    { toFun := fun g => (P.x g).y 0 0
      map_one' := by rw [h.1.rep.one]; simp
      map_mul' := fun g g' => by rw [h.1.rep.mul, gmul_y_zero_zero_eq_mul] }
  let x0 : D.K.G →* Bˣ := x0'.toHomUnits
  have x0v (g : D.K.G) : (x0 g : B) = (P.x g).y 0 0 := rfl
  have h1 (g : D.K.G) : (x0 g : B) - 1 ∈ maximalIdeal B := by rw [x0v, xy]; simpa using fX _
  have hc (n : ℕ) : ∀ᶠ g in 𝓝 (1 : D.K.G), (x0 g : B) - 1 ∈ maximalIdeal B ^ n := by
    obtain ⟨N, -, -, hN⟩ := h.1.rep.cont (.y 0 0)
    filter_upwards [hN n 1] with g hg
    have e1 : ElementCoordinate.val (P.x g) (.y 0 0) - ElementCoordinate.val (P.x 1) (.y 0 0) = (x0 g : B) - 1 := by
      rw [h.1.rep.one, val_y_zero_zero, val_y_zero_zero, x0v, one_y_zero_zero]; ring
    rw [e1, ringJacobson_eq_maximalIdeal] at hg
    have := Submodule.smul_mono (le_refl (maximalIdeal B ^ n)) (le_top : N ≤ ⊤) hg
    rwa [Ideal.smul_eq_mul, Ideal.mul_top] at this
  have hu (g : D.K.G) (hg : g ∈ inertiaOff D.K.G S.set) : x0 g = 1 := Units.ext (by rw [x0v, h.1.unr g hg, one_y_zero_zero]; rfl)
  have ho (v : D.K.Prime) (hv : Wild v ∨ v ∈ X) (g : D.K.G) (hg : g ∈ Dec v) : x0 g = 1 := by
    refine Units.ext ?_
    rw [x0v, Units.val_one]
    rcases hv with hw | hx
    · have fr := congrArg (fun z : El 0 B => z.y 0 0) (h.1.frame ⟨v, hw⟩ ⟨g, hg⟩)
      simp only [gmul_y_zero_zero_eq_mul, h.2.2.2.1 ⟨v, hw⟩ ⟨g, hg⟩, one_y_zero_zero, mul_one] at fr
      have u : IsUnit ((P.j ⟨v, hw⟩).y 0 0) := isUnit_of_sub_one (by rw [jy]; simpa using fX _)
      exact (IsUnit.mul_left_inj u).1 (fr.trans (one_mul _).symm)
    · rw [h.2.2.2.2 v hx g hg, one_y_zero_zero]
  obtain ⟨χ, hχ⟩ := factor S X hp x0 h1 hc hu ho
  let χP : Multiplicative (Fin r → ℤ_[p]) →* Bˣ := χ.comp e.symm.toMonoidHom
  have hχP (g : D.K.G) : χP (piS e g) = x0 g := by
    simp only [χP, MonoidHom.comp_apply, piS_apply]; rw [← hχ g]; congr 1; exact e.symm_apply_apply _
  let bv : Fin (r + k) → B := fun j => 1 + f (Ser.X O (cv e wk j))
  obtain ⟨χ', hχ', h1', hb'⟩ := (IsFreeFamily.of_hom (p := p) (ContinuousMulEquiv.refl (T2 p (r + k)) : T2 p (r + k) →ₜ* T2 p (r + k))
    (g := bas) fun _ => rfl).exists_char (maximalIdeal B) hp bv (fun j => by simpa [bv] using fX _)
  have E1 : ((f.comp (ψ0 O e wk)) : Iwasawa O (T2 p (r + k)) →+* B) = Iwasawa.eval (algebraMap O B) (maximalIdeal B) χ' hχ' := by
    refine Iwasawa.ringHom_ext_basis (ContinuousMulEquiv.refl (T2 p (r + k))) (maximalIdeal B) (fun j => ?_) (fun c => ?_) (fun j => ?_)
    · change f (ψ0 O e wk (Iwasawa.of O (bas j))) - 1 ∈ _
      rw [ψ0_bas, map_add, map_one]; simpa using fX _
    · simp [Iwasawa.eval_algebraMap]
    · change f (ψ0 O e wk (Iwasawa.of O (bas j))) = Iwasawa.eval (algebraMap O B) (maximalIdeal B) χ' hχ' (Iwasawa.of O (bas j))
      rw [Iwasawa.eval_of, ψ0_bas, map_add, map_one, hb']
  have fψ (t : T2 p (r + k)) : f (ψ0 O e wk (Iwasawa.of O t)) = χ' t := by
    have := DFunLike.congr_fun E1 (Iwasawa.of O t)
    rwa [Iwasawa.eval_of] at this
  have E2 (t : Multiplicative (Fin r → ℤ_[p])) : (χ' (incl wk t) : B) = χP t := by
    have a1 : Iwasawa.AdicCont (maximalIdeal B) (χ'.comp (incl (p := p) wk).toMonoidHom) :=
      Iwasawa.AdicCont.of_sub_one_mem (p := p) hp fun t => h1' _
    have a2 : Iwasawa.AdicCont (maximalIdeal B) χP := Iwasawa.AdicCont.of_sub_one_mem (p := p) hp fun t => by
      obtain ⟨g, rfl⟩ := piS_surjective e t
      rw [hχP]; exact h1 g
    have := Iwasawa.ringHom_ext_basis (A := O) (ContinuousMulEquiv.refl (Multiplicative (Fin r → ℤ_[p]))) (maximalIdeal B)
      (F := Iwasawa.eval (algebraMap O B) (maximalIdeal B) _ a1) (F' := Iwasawa.eval (algebraMap O B) (maximalIdeal B) _ a2)
      (fun i => by rw [Iwasawa.eval_of]; exact h1' _) (fun c => by simp [Iwasawa.eval_algebraMap]) (fun i => by
        rw [Iwasawa.eval_of, Iwasawa.eval_of]
        change (χ' (incl wk (Multiplicative.ofAdd (Pi.single i 1))) : B) = χP (Multiplicative.ofAdd (Pi.single i 1))
        rw [incl_basis, hb', ← piS_gs_eq_ofAdd_single e i, hχP, x0v, xy]
        simp [bv, cv])
    have := DFunLike.congr_fun this (Iwasawa.of O t)
    rwa [Iwasawa.eval_of, Iwasawa.eval_of] at this
  have fψq (g : D.K.G) : f (ψ0 O e wk (Iwasawa.of O (qq e wk g))) = (P.x g).y 0 0 := by
    rw [fψ, inclProjection_apply, E2, hχP, x0v]
  refine DFunLike.congr_fun (Ser.hom_ext f ((f.comp (ψ0 O e wk)).comp (φ0 O e wk)) fun c => ?_) x
  rw [AlgHom.comp_apply, AlgHom.comp_apply, φ0_X]
  rcases c with ((_ | ⟨v, g, i⟩) | j | ⟨v, g, (⟨i, k⟩ | j)⟩) | ⟨g, (⟨i, k⟩ | j)⟩ | ⟨v, i⟩ | ⟨v, (⟨i, k⟩ | j)⟩
  · have := h.2.1
    simp only [hP, Sol.of, Loc.of, Par.of] at this
    simp [this, Sol.co, Loc.co, Par.co, U0, U]
  · fin_cases i
    show f (Ser.X O (.loc (.par (.δ v g 0)))) = _
    have := h.2.2.1 v g
    simp only [hP, Sol.of, Loc.of, Par.of] at this
    simp [Sol.co, Loc.co, Par.co, U0, U]
    linear_combination this
  · exact j.elim0
  · fin_cases i; fin_cases k
    show f (Ser.X O (.loc (.c v g (.y 0 0)))) = _
    have := congrArg (fun z : El 0 B => z.y 0 0) (h.2.2.2.1 v g)
    simp only [hP, Sol.of, Loc.of, coordOf_y_zero_zero, one_y_zero_zero] at this
    simp [Sol.co, Loc.co, U0, U, ElementCoordinate.val]
    linear_combination this
  · exact j.elim0
  · fin_cases i; fin_cases k
    show f (Ser.X O (.x g (.y 0 0))) = _
    simp only [Sol.co, U0, U, ElementCoordinate.val]
    simp only [Matrix.sub_apply, Matrix.of_apply, Matrix.one_apply_eq, map_sub, map_one]
    change _ = f (ψ0 O e wk (Iwasawa.of O (qq e wk g))) - 1
    rw [fψq, xy]; ring
  · exact j.elim0
  · fin_cases i
    show f (Ser.X O (.η v 0)) = _
    simp only [Sol.co, U0, U, map_sub, map_one]
    change _ = f (ψ0 O e wk (Iwasawa.of O (qq e wk (tau v.1)))) - 1
    rw [fψq]
    have ch := congrArg (fun z : Mat 0 B => z 0 0) (h.1.chart v)
    simp only [Matrix.add_apply, Matrix.one_apply_eq, orderPolyShift_00] at ch
    rw [ch]
    simp [hP, Sol.of]
  · fin_cases i; fin_cases k
    show f (Ser.X O (.j v (.y 0 0))) = _
    simp only [Sol.co, U0, U, ElementCoordinate.val]
    simp only [Matrix.sub_apply, Matrix.of_apply, Matrix.one_apply_eq, map_sub, map_one]
    have := ψ0_bas O e wk (frm wk v)
    rw [this, map_add, map_one]
    simp [cv, frm]
  · exact j.elim0
end key

section final
variable {p : ℕ} [Fact p.Prime] {D : Setting p} (O : Type) [CommRing O] [IsScal p O]
variable {S : D.K.Lev} {X : Finset D.K.Prime} {r k : ℕ}

theorem sub_mem_twists (e : S.LevelClassGroup ⧸ old S X ≃ₜ* Multiplicative (Fin r → ℤ_[p])) (wk : WildPrime D.K ≃ Fin k) (x : 𝒰 O D.K 0) :
    x - ψ0 O e wk (φ0 O e wk x) ∈ ArtinAllFieldsProofs.TwoBlockLinking.twists O D S X :=
  (mem_twists O).2 fun B _ _ _ f _ h => by rw [map_sub, sub_eq_zero]; exact key O e wk f h x

theorem smooth_of_data (e : S.LevelClassGroup ⧸ old S X ≃ₜ* Multiplicative (Fin r → ℤ_[p])) (wk : WildPrime D.K ≃ Fin k) :
    SmoothAt (Algebra.ofId O (𝒰 O D.K 0)) ⊥ (ArtinAllFieldsProofs.TwoBlockLinking.twists O D S X) (maximalIdeal _) := by
  set I := ArtinAllFieldsProofs.TwoBlockLinking.twists O D S X
  have hI : I ≤ RingHom.ker (φ0 O e wk) := twists_le_ker O e wk
  have ne : I ≠ ⊤ := fun h => by
    have := hI (h ▸ Submodule.mem_top : (1 : 𝒰 O D.K 0) ∈ I)
    rw [RingHom.mem_ker, map_one] at this
    exact one_ne_zero this
  have le : I ≤ maximalIdeal _ := le_maximalIdeal ne
  have : Nontrivial (O ⧸ (⊥ : Ideal O)) := Ideal.Quotient.nontrivial_iff.2 bot_ne_top
  have cnl : IsCNL (O ⧸ (⊥ : Ideal O)) := isCNL_of_surjective_of_nontrivial (Ideal.Quotient.mk ⊥) Ideal.Quotient.mk_surjective
  have lb : (⊥ : Ideal O) ≤ I.comap (Algebra.ofId O (𝒰 O D.K 0)) := bot_le
  refine ⟨cnl, inferInstance, le, lb, ?_⟩
  let qb : O ⧸ (⊥ : Ideal O) ≃+* O := RingEquiv.quotientBot O
  let co := Iwasawa.coords O (ContinuousMulEquiv.refl (T2 p (r + k)))
  let π : MvPowerSeries (Fin (r + k)) (O ⧸ (⊥ : Ideal O)) →+* 𝒰 O D.K 0 ⧸ I :=
    (Ideal.Quotient.mk I).comp ((ψ0 O e wk : Iwasawa O (T2 p (r + k)) →+* 𝒰 O D.K 0).comp
      ((co.symm : MvPowerSeries (Fin (r + k)) O →+* Iwasawa O (T2 p (r + k))).comp (MvPowerSeries.map qb.toRingHom)))
  have mm (F : MvPowerSeries (Fin (r + k)) O) : MvPowerSeries.map qb.toRingHom (MvPowerSeries.map qb.symm.toRingHom F) = F := by
    ext n; simp
  have mi : Function.Injective (MvPowerSeries.map (σ := Fin (r + k)) qb.toRingHom) := fun F G h => by
    ext n; simpa [MvPowerSeries.coeff_map] using congrArg (MvPowerSeries.coeff n) h
  refine ⟨r + k, 0, π, Fin.elim0, Fin.elim0, ?_, ?_, fun i => i.elim0, ?_, ?_⟩
  · intro y
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
    refine ⟨MvPowerSeries.map qb.symm.toRingHom (co (φ0 O e wk x)), ?_⟩
    simp only [π, RingHom.comp_apply, mm]
    rw [Ideal.Quotient.eq]
    change ψ0 O e wk (co.symm (co (φ0 O e wk x))) - x ∈ I
    rw [AlgEquiv.symm_apply_apply, ← neg_sub]
    exact neg_mem (sub_mem_twists O e wk x)
  · refine RingHom.ext fun a => ?_
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
    simp only [π, RingHom.comp_apply, MvPowerSeries.map_C]
    change Ideal.Quotient.mk I (ψ0 O e wk (co.symm (MvPowerSeries.C (qb (Ideal.Quotient.mk ⊥ a))))) = _
    rw [show qb (Ideal.Quotient.mk ⊥ a) = a from rfl]
    rw [show (MvPowerSeries.C a : MvPowerSeries (Fin (r + k)) O) = algebraMap O _ a by simp [MvPowerSeries.algebraMap_apply]]
    rw [AlgEquiv.commutes, AlgHom.commutes]
    erw [Ideal.quotientMap_mk]
  · intro F hF
    have h0 : ψ0 O e wk (co.symm (MvPowerSeries.map qb.toRingHom F)) ∈ I := Ideal.Quotient.eq_zero_iff_mem.1 hF
    have h1 := hI h0
    rw [RingHom.mem_ker, φψ] at h1
    have : F = 0 := mi (by rw [map_zero]; exact co.symm.injective (by rw [h1, map_zero]))
    rw [this]; exact zero_mem _
  · rw [Matrix.det_isEmpty, map_one]
    intro h
    rw [← map_one (Ideal.Quotient.mk I), Ideal.mem_quotient_iff_mem le] at h
    exact (maximalIdeal.isMaximal _).ne_top ((Ideal.eq_top_iff_one _).2 h)

theorem wp_finite (S : D.K.Lev) : Finite (WildPrime D.K) := by
  refine Finite.of_injective (fun v : WildPrime D.K => (⟨v.1, (S.mem_primes).2 (S.isLevel.pPlaces_subset v.2)⟩ : S.primes)) ?_
  intro v w h; apply Subtype.ext; exact congrArg (fun z : S.primes => z.1) h

theorem smooth (A : D.Cls) (X : Finset D.K.Prime) : ∀ᶠ S in far A,
    SmoothAt (Algebra.ofId O (𝒰 O D.K 0)) ⊥ (ArtinAllFieldsProofs.TwoBlockLinking.twists O D S X) (maximalIdeal _) := by
  filter_upwards [torsionFree A X] with S hS
  obtain ⟨r, ⟨e⟩⟩ := IsFiniteZpModule.exists_basis (p := p) (S.LevelClassGroup ⧸ old S X)
  have := wp_finite S
  exact smooth_of_data O e (Finite.equivFin (WildPrime D.K))
end final

end ArtinAllFieldsProofs.TwistSpaceSmoothness
