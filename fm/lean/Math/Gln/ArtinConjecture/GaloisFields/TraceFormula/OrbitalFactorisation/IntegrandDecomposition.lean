import Gln.ArtinConjecture.GaloisFields.TraceFormula.OrbitalFactorisation.GlobalIntegrand
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option linter.unusedSectionVars false
open NumberField MeasureTheory Matrix IsDedekindDomain
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.LocalOrbitalIntegrals
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal ArtinGalois.AutomorphicHeckeAnalysis.Fg ArtinGalois.AutomorphicHeckeAnalysis.SupportNonzeroScalar ArtinGalois.PW DworkFamily.St ArtinGalois.AW.Places ArtinGalois.AutomorphicHeckeAnalysis.L8
variable {k : Fld} [NumberField k] [IsCMField k]

theorem bad_fin {N : ℕ} (x : QL.Tri N → RamanujanSelberg.Ad k) :
    {v : (places k).V | ∃ a, ¬ ‖(x a).2 v.1‖ ≤ 1}.Finite := by
  let val : (places k).V → RamanujanSelberg.Pl k := fun v => v.1
  have hinj : Function.Injective val := fun a b h => Subtype.ext h
  refine (Set.finite_iUnion fun a => Set.Finite.preimage (f := val) hinj.injOn ?_).subset
    (fun v hv => ?_ : {v : (places k).V | ∃ a, ¬ ‖(x a).2 v.1‖ ≤ 1} ⊆ ⋃ a, val ⁻¹' {w : RamanujanSelberg.Pl k | ¬ ‖(x a).2 w‖ ≤ 1})
  · have h := Filter.eventually_cofinite.mp (x a).2.2
    refine h.subset fun w hw => ?_
    intro hin; exact hw ((int_iff w _).mpr hin)
  · obtain ⟨a, ha⟩ := hv
    exact Set.mem_iUnion.mpr ⟨a, ha⟩

theorem psi_sum (g : GlobalChoices k) (T : Finset (places k).V) (b : (places k).V → RamanujanSelberg.Ad k) :
    ((g.ψ (∑ v ∈ T, b v) : Circle) : ℂ) = ∏ v ∈ T, (g.ψ (b v) : ℂ) := by
  classical
  induction T using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, Finset.prod_empty, AddChar.map_zero_eq_one]; rfl
  | insert v T hv ih =>
    rw [Finset.sum_insert hv, Finset.prod_insert hv, AddChar.map_add_eq_mul, Circle.coe_mul, ih]

theorem psi_prod (g : GlobalChoices k) (T : Finset (places k).V) (a : RamanujanSelberg.Ad k) (b : (places k).V → RamanujanSelberg.Ad k) (r : RamanujanSelberg.Ad k)
    (hr : g.ψ r = 1) : ((g.ψ (a + ∑ v ∈ T, b v + r) : Circle) : ℂ) = (g.ψ a : ℂ) * ∏ v ∈ T, (g.ψ (b v) : ℂ) := by
  rw [AddChar.map_add_eq_mul, AddChar.map_add_eq_mul, hr, mul_one, Circle.coe_mul, psi_sum]

theorem decomp (hS : IntegralSupportOfNeZero) (hC : ArtinGalois.BaseChangeLemmaOfInputs.ConjStd) (g : GlobalChoices k) {n : ℕ} (D : FiniteLocalData g n) (Φa Φ : RamanujanSelberg.G k (2 * n + 1) → ℂ)
    (T : Finset (places k).V) (Sψ : Finset (RamanujanSelberg.Pl k))
    (hψ : ∀ x : RamanujanSelberg.Ad k, x.1 = 0 → (∀ w ∈ Sψ, x.2 w = 0) → (∀ w, ‖x.2 w‖ ≤ 1) → g.ψ x = 1)
    (hT : ∀ v ∉ T, ‖(2 : v.1.adicCompletion k)‖ = 1 ∧ v.1 ∉ Sψ ∧ conjOf v.1 ∉ Sψ)
    (hA : ArchOnly Φa) (hΦ : ∀ s, g.InAdelicSymmetricSpace s → Φ s = Φa s * D.Φ s) (hstd : ∀ v ∉ T, StdAt g n D v)
    (x : QL.Tri (2 * n + 1) → RamanujanSelberg.Ad k) (hx : ∀ a, g.c (x a) = -x a) :
    Φ (g.act 1 (ux x)) * ((g.Z (2 * n + 1)).χ (ux x) : ℂ)⁻¹ =
      if ∀ v ∉ T, ∀ a, IsIntegralAbovePlace v (x a) then
        fI g Φa (fun a => adeleOfInfinite (x a).1) * ∏ v ∈ T, fv g n D v (fun a => componentAbovePlace v (x a)) else 0 := by
  rw [hΦ _ (act_one_mem_symmetricSpace_of_standardConj hC g _)]
  have hDΦ : D.Φ (g.act 1 (ux x)) = ∏ᶠ v, loc g n D v (g.act 1 (ux x)) := rfl
  rw [hDΦ]
  by_cases hI : ∀ v ∉ T, ∀ a, IsIntegralAbovePlace v (x a)
  · rw [if_pos hI]
    have hsub : Function.mulSupport (fun v => loc g n D v (g.act 1 (ux x))) ⊆ ↑T := by
      intro v hv
      by_contra hvT
      exact hv (loc_one hC g D v (hstd v hvT) x hx fun a => (hI v hvT a).1)
    rw [finprod_eq_prod_of_mulSupport_subset _ hsub]
    have hlocT : ∀ v ∈ T, loc g n D v (g.act 1 (ux x)) = loc g n D v (g.act 1 (ux fun a => componentAbovePlace v (x a))) :=
      fun v _ => loc_dep hC g D v _ _ (fun a => by rw [componentAbovePlace_at, if_pos (Or.inl rfl)])
        (fun a => by rw [componentAbovePlace_at, if_pos (Or.inr rfl)])
    rw [Finset.prod_congr rfl hlocT]
    have harch : Φa (g.act 1 (ux x)) = Φa (g.act 1 (ux fun a => adeleOfInfinite (x a).1)) :=
      hA _ _ fun w => archimedeanComponent_act_one_congr hC g w x _ fun a => rfl
    rw [harch]
    let r : QL.Tri (2 * n + 1) → RamanujanSelberg.Ad k := fun a => x a - adeleOfInfinite (x a).1 - ∑ v ∈ T, componentAbovePlace v (x a)
    have hxd : x = fun a => adeleOfInfinite (x a).1 + ∑ v ∈ T, componentAbovePlace v (x a) + r a := by
      funext a; simp only [r]; abel
    have hsd : superdiagonalEntrySum x = superdiagonalEntrySum (fun a => adeleOfInfinite (x a).1) + ∑ v ∈ T, superdiagonalEntrySum (fun a => componentAbovePlace v (x a)) + superdiagonalEntrySum r := by
      conv_lhs => rw [hxd]
      rw [superdiagonalEntrySum_add, superdiagonalEntrySum_add, superdiagonalEntrySum_sum]
    have hr : g.ψ (superdiagonalEntrySum r) = 1 := by
      refine hψ _ ?_ ?_ ?_
      · rw [superdiagonalEntrySum_fst]
        have : ∀ a, (r a).1 = 0 := fun a => by
          simp only [r]; rw [fst_sub', fst_sub', sum_componentAbovePlace_fst]; show (x a).1 - (x a).1 - 0 = 0; simp
        simp only [this]; exact superdiagonalEntrySum_zero'
      · intro w hw
        rw [superdiagonalEntrySum_snd]
        have : ∀ a, (r a).2 w = 0 := fun a => by
          simp only [r]; rw [snd_sub', snd_sub']
          show (x a).2 w - 0 - (∑ v ∈ T, componentAbovePlace v (x a)).2 w = 0
          rw [sum_componentAbovePlace hC g]
          have hin : chosenPlaceBelow₂ hC g w ∈ T := by
            by_contra hn
            rcases eq_chOf_or_eq_conjOf_chOf hC g w with e | e
            · exact (hT _ hn).2.1 (e ▸ hw)
            · exact (hT _ hn).2.2 (e ▸ hw)
          rw [if_pos hin]; simp
        simp only [this]; exact superdiagonalEntrySum_zero'
      · intro w
        rw [superdiagonalEntrySum_snd]
        refine superdiagonalEntrySum_int w _ fun a => ?_
        simp only [r]; rw [snd_sub', snd_sub']
        show ‖(x a).2 w - 0 - (∑ v ∈ T, componentAbovePlace v (x a)).2 w‖ ≤ 1
        rw [sum_componentAbovePlace hC g]
        by_cases hin : chosenPlaceBelow₂ hC g w ∈ T
        · rw [if_pos hin]; simp
        · rw [if_neg hin, sub_zero, sub_zero]
          rcases eq_chOf_or_eq_conjOf_chOf hC g w with e | e
          · rw [e]; exact (hI _ hin a).1
          · rw [e]; exact (hI _ hin a).2
    rw [character_unipotentOfEntries, hsd, psi_prod g T _ _ _ hr]
    unfold fI fv
    rw [character_unipotentOfEntries]
    simp only [character_unipotentOfEntries]
    rw [Finset.prod_mul_distrib, Finset.prod_inv_distrib, mul_inv]
    ring
  · rw [if_neg hI]
    simp only [not_forall] at hI
    obtain ⟨v, hvT, a, ha⟩ := hI
    have hn : ¬ ‖(x a).2 v.1‖ ≤ 1 := fun h' => ha ⟨h', by rw [anti_norm hC g _ (hx a)]; exact h'⟩
    have h0 : loc g n D v (g.act 1 (ux x)) = 0 := loc_zero hS hC g D v (hstd v hvT) (hT v hvT).1 x hx a hn
    have hfin : (Function.mulSupport fun v => loc g n D v (g.act 1 (ux x))).Finite := by
      refine ((T.finite_toSet).union (bad_fin x)).subset fun v' hv' => ?_
      by_contra hc
      simp only [Set.mem_union, Finset.mem_coe, Set.mem_setOf_eq, not_or, not_exists, not_not] at hc
      exact hv' (loc_one hC g D v' (hstd v' hc.1) x hx hc.2)
    rw [finprod_eq_zero _ v h0 hfin, mul_zero, zero_mul]

end ArtinGaloisProofs.LocalOrbitalIntegrals
