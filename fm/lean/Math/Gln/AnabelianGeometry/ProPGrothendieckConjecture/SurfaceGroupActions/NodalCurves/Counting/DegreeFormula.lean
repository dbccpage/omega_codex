import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.NodalCurves.Counting.GenusFormulas
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FunctionFields.RiemannRoch
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FunctionFields.Divisors
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FunctionFields.OrderAtPlace

noncomputable section
namespace ProPGrothendieck.NodalCurveReduction
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch Filter ProPGrothendieck.SeriesGrowthTranscendence
open scoped Classical

theorem map_zero_of_rs {K k : Type} [Field K] [Field k] {O : ValuationSubring K} {π : K → k} (h : IsResidueMap₂ O π) :
    π 0 = 0 :=
  (h.ker 0 O.zero_mem).2 (by simp)

theorem sum_mem_and_map_sum_of_rs {K k ι : Type} [Field K] [Field k] {O : ValuationSubring K} {π : K → k} (h : IsResidueMap₂ O π)
    (s : Finset ι) (g : ι → K) (hg : ∀ i ∈ s, g i ∈ O) :
    (∑ i ∈ s, g i) ∈ O ∧ π (∑ i ∈ s, g i) = ∑ i ∈ s, π (g i) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨O.zero_mem, by simp [map_zero_of_rs h]⟩
  | insert a s ha ih =>
    have h1 := ih (fun i hi => hg i (Finset.mem_insert_of_mem hi))
    have h2 := hg a (Finset.mem_insert_self a s)
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact ⟨add_mem h2 h1.1, by rw [h.add _ h2 _ h1.1, h1.2]⟩

theorem finite_preimage_sigma_mk {V : Type} {β : V → Type} (Z : Set (Σ v, β v)) (hZ : Z.Finite) (v : V) :
    (Sigma.mk v ⁻¹' Z).Finite :=
  hZ.preimage (fun _ _ _ _ e => sigma_mk_injective e)

theorem ncard_eq_sum_ncard_preimage_sigma_mk {V : Type} [Fintype V] {β : V → Type} (Z : Set (Σ v, β v)) (hZ : Z.Finite) :
    Z.ncard = ∑ v, (Sigma.mk v ⁻¹' Z).ncard := by
  have hv : ∀ v, (Sigma.mk v ⁻¹' Z).Finite := fun v => hZ.preimage (fun _ _ _ _ e => sigma_mk_injective e)
  have e : hZ.toFinset = Finset.univ.sigma (fun v => (hv v).toFinset) := by
    ext ⟨v, P⟩
    simp
  rw [Set.ncard_eq_toFinset_card Z hZ, e, Finset.card_sigma]
  exact Finset.sum_congr rfl (fun v _ => (Set.ncard_eq_toFinset_card _ (hv v)).symm)

theorem deg_sum_single_one_eq_card₃ {k : Type} [Field k] [CharZero k] [IsAlgClosed k] {F : Type} [Field F] [Algebra (RatFunc k) F]
    [FiniteDimensional (RatFunc k) F] [Algebra k F] [IsScalarTower k (RatFunc k) F] (s : Finset (Place k F)) :
    deg (∑ P ∈ s, Finsupp.single P (1 : ℤ)) = s.card := by
  induction s using Finset.induction_on with
  | empty => simp [deg_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, deg_add, deg_single, ih, Finset.card_insert_of_notMem ha]
    push_cast
    ring

theorem cnb_of_nrm : FunctionAndNormValues₂ → CNb := by
  intro hN
  unfold CNb ForAllBaseFields
  intro k _ _ _ V _ F Z C c D n f hZ hD0 hdeg hli hLL hcl
  have hv : ∀ v, (Sigma.mk v ⁻¹' Z).Finite := fun v => finite_preimage_sigma_mk Z hZ v
  have hcard := ncard_eq_sum_ncard_preimage_sigma_mk Z hZ
  let S : ∀ v, Finset (F v).FunctionFieldPlace := fun v => (hv v).toFinset
  have hS : ∀ v P, P ∈ S v ↔ (⟨v, P⟩ : Σ v, (F v).FunctionFieldPlace) ∈ Z := fun v P => by simp [S]
  have hSc : ∀ v, (S v).card = (Sigma.mk v ⁻¹' Z).ncard := fun v =>
    (Set.ncard_eq_toFinset_card _ (hv v)).symm
  let E : ∀ v, Dv k (F v).F := fun v => D v - ∑ P ∈ S v, Finsupp.single P (1 : ℤ)
  have hE : ∀ v P, E v P = D v P - if P ∈ S v then 1 else 0 := fun v P => by
    simp [E, Finsupp.single_apply]
  have hdegE : ∀ v, deg (E v) = deg (D v) - (Sigma.mk v ⁻¹' Z).ncard := fun v => by
    rw [show deg (E v) = deg (D v) - deg (∑ P ∈ S v, Finsupp.single P (1 : ℤ)) from deg_sub _ _, deg_sum_single_one_eq_card₃, hSc]
  have hle : ∀ v, (Sigma.mk v ⁻¹' Z).ncard ≤ Z.ncard := fun v => by
    rw [hcard]
    exact Finset.single_le_sum (f := fun v => (Sigma.mk v ⁻¹' Z).ncard) (fun i _ => Nat.zero_le _) (Finset.mem_univ v)
  have hdim : ∀ v, (Module.finrank k (RiemannRochSubspace₄ (E v)) : ℤ) =
      deg (D v) - (Sigma.mk v ⁻¹' Z).ncard + 1 - gen k (F v).F := fun v => by
    have h := (riemann_roch_of_large_deg (k := k) (F := (F v).F) (D := E v) (by
      have := hdeg v
      have := hle v
      rw [hdegE]
      omega)).2
    rw [dim_eq_finrank_riemannRochSpace, hdegE] at h
    exact h
  have hY : (c '' Z).Finite := hZ.image c
  let _ : Fintype (c '' Z) := hY.fintype
  have hrep : ∀ y : c '' Z, ∃ z ∈ Z, c z = y.1 := fun y => y.2
  choose rep hrepZ hrepc using hrep
  let w : c '' Z → Fin n → k := fun y l => CoordinatisedFunctionField.ev (rep y).2 (f l (rep y).1)
  let Em : (Fin n → k) →ₗ[k] (c '' Z → k) :=
    { toFun := fun a y => ∑ l, a l * w y l
      map_add' := fun a b => by
        funext y
        simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun r a => by
        funext y
        simp [Finset.mul_sum, mul_assoc] }
  let G : (Fin n → k) →ₗ[k] (∀ v, (F v).F) :=
    { toFun := fun a => ∑ l, a l • f l
      map_add' := fun a b => by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun r a => by simp [Finset.smul_sum, smul_smul] }
  have hG : ∀ a v, G a v = ∑ l, a l • f l v := fun a v => by simp [G]
  have key : ∀ a ∈ LinearMap.ker Em, ∀ v, G a v ∈ RiemannRochSubspace₄ (E v) := by
    intro a ha v
    have ha' : ∀ y, ∑ l, a l * w y l = 0 := fun y => congrFun (LinearMap.mem_ker.1 ha) y
    have hxD : G a v ∈ RiemannRochSubspace₄ (D v) := by
      rw [hG]
      exact Submodule.sum_mem _ (fun l _ => Submodule.smul_mem _ _ (Submodule.subset_span (hLL l v)))
    rcases (mem_riemannRochSpace_iff₆ _ _).1 hxD with h0 | hord
    · rw [h0]
      exact Submodule.zero_mem _
    · by_cases hx0 : G a v = 0
      · rw [hx0]
        exact Submodule.zero_mem _
      refine (mem_riemannRochSpace_iff₆ _ _).2 (Or.inr fun P => ?_)
      rw [hE]
      by_cases hP : P ∈ S v
      · rw [if_pos hP]
        have hZP := (hS v P).1 hP
        have hD : D v P = 0 := hD0 _ hZP
        obtain ⟨hR, -, hκ⟩ := (hN k (F v)).1 P
        have hc : ∀ l, algebraMap k (F v).F (a l) ∈ P.1 := fun l =>
          (mem_iff_ord P _).2 (le_of_eq (ord_const P (a l)).symm)
        have hmem : ∀ l, f l v ∈ P.1 := fun l => by
          rcases hLL l v with h | h
          · rw [h]
            exact P.1.zero_mem
          · exact (mem_iff_ord P _).2 (by have := h P; rw [hD] at this; omega)
        have hg : ∀ l ∈ Finset.univ, (a l • f l v) ∈ P.1 := fun l _ => by
          rw [Algebra.smul_def]
          exact mul_mem (hc l) (hmem l)
        have hs := sum_mem_and_map_sum_of_rs hR Finset.univ _ hg
        let y : c '' Z := ⟨c ⟨v, P⟩, ⟨_, hZP, rfl⟩⟩
        have hev : CoordinatisedFunctionField.ev P (G a v) = 0 := by
          rw [hG, hs.2]
          have e1 : ∀ l, CoordinatisedFunctionField.ev P (a l • f l v) = a l * w y l := fun l => by
            rw [Algebra.smul_def, hR.mul _ (hc l) _ (hmem l), hκ]
            congr 1
            exact hcl l _ hZP _ (hrepZ y) (hrepc y).symm
          simp only [e1]
          exact ha' _
        have hval := (hR.ker (G a v) (by rw [hG]; exact hs.1)).1 hev
        rcases (val_lt_one_iff P (G a v)).1 hval with h | h
        · exact absurd h hx0
        · rw [hD]
          omega
      · rw [if_neg hP, sub_zero]
        exact hord P
  let Gk : LinearMap.ker Em →ₗ[k] (∀ v, RiemannRochSubspace₄ (E v)) :=
    LinearMap.pi fun v => LinearMap.codRestrict (RiemannRochSubspace₄ (E v))
      ((LinearMap.proj v).comp (G.comp (LinearMap.ker Em).subtype)) (fun a => key a.1 a.2 v)
  have hinj : Function.Injective Gk := by
    refine (injective_iff_map_eq_zero Gk).2 fun a ha => ?_
    have h0 : G a.1 = 0 := funext fun v => congrArg Subtype.val (congrFun ha v)
    have := (Fintype.linearIndependent_iff.1 hli) a.1 h0
    exact Subtype.ext (funext this)
  have hrk := LinearMap.finrank_range_add_finrank_ker Em
  rw [Module.finrank_fin_fun] at hrk
  have h1 : Module.finrank k (LinearMap.range Em) ≤ (c '' Z).ncard := by
    have := Submodule.finrank_le (LinearMap.range Em)
    rw [Module.finrank_fintype_fun_eq_card] at this
    rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
    exact this
  have _ : ∀ v, FiniteDimensional k (RiemannRochSubspace₄ (E v)) := fun v => riemannRochSpace_finiteDimensional _
  have h2 : Module.finrank k (LinearMap.ker Em) ≤ ∑ v, Module.finrank k (RiemannRochSubspace₄ (E v)) := by
    rw [← Module.finrank_pi_fintype]
    exact LinearMap.finrank_le_finrank_of_injective hinj
  have h3 : ((∑ v, Module.finrank k (RiemannRochSubspace₄ (E v)) : ℕ) : ℤ) =
      ∑ v, (deg (D v) + 1 - gen k (F v).F) - Z.ncard := by
    have e : ∀ v, (deg (D v) - (Sigma.mk v ⁻¹' Z).ncard + 1 - gen k (F v).F : ℤ) =
        (deg (D v) + 1 - gen k (F v).F) - (Sigma.mk v ⁻¹' Z).ncard := fun v => by ring
    push_cast
    rw [Finset.sum_congr rfl fun v _ => (hdim v).trans (e v), Finset.sum_sub_distrib, hcard, Nat.cast_sum]
  have h2' : (Module.finrank k (LinearMap.ker Em) : ℤ) ≤ ((∑ v, Module.finrank k (RiemannRochSubspace₄ (E v)) : ℕ) : ℤ) := by
    exact_mod_cast h2
  have h1' : (Module.finrank k (LinearMap.range Em) : ℤ) ≤ (c '' Z).ncard := by exact_mod_cast h1
  have hrk' : (Module.finrank k (LinearMap.range Em) : ℤ) + Module.finrank k (LinearMap.ker Em) = n := by
    exact_mod_cast hrk
  rw [h3] at h2'
  linarith

end ProPGrothendieck.NodalCurveReduction
