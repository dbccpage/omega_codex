import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPCurveGroup.ConstantExtension.DecompositionSubgroup

namespace AbsoluteGrothendieck.CurveSurfaceGroup
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.L0
noncomputable section

theorem semilinear_action_closure_holds (p : ℕ) [Fact p.Prime] : Sec_Cut p := by
  intro M _ _ _ _ _ Ω _ _ _ S B V O G2 hO hG2
  letI : Algebra (RatFunc (Qb p)) Ω := ((algebraMap M Ω).comp (algebraMap (RatFunc (Qb p)) M)).toAlgebra
  letI : Algebra (Qb p) Ω := ((algebraMap M Ω).comp (algebraMap (Qb p) M)).toAlgebra
  haveI : IsScalarTower (RatFunc (Qb p)) M Ω := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : IsScalarTower (Qb p) M Ω := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : IsAlgClosed Ω := IsAlgClosure.isAlgClosed M
  haveI : CharZero M := charZero_of_injective_algebraMap (algebraMap (Qb p) M).injective
  haveI : IsGalois M Ω := IsGalois.mk
  haveI : IsAlgClosure (RatFunc (Qb p)) Ω := ⟨inferInstance, Algebra.IsAlgebraic.trans (RatFunc (Qb p)) M Ω⟩
  haveI := isGalois_padicRatFuncSubfield p Ω
  obtain ⟨r, hr, hs, hrc, hrg⟩ := exists_continuous_restriction_to_constants₂ p Ω
  obtain ⟨D, A', hD, hA, hle, hDO, hinj⟩ := exists_closed_subgroup_stabilising_injective V O hO r hrc hrg
  choose Z hZ hpin using fun W : Place (Qb p) M => preserves_place_of_fixes_finite_set Ω W
  have hfin : ((B : Set Ω) ∪ (Z V ∪ ⋃ W ∈ (S : Set (Place (Qb p) M)), Z W)).Finite :=
    B.finite_toSet.union ((hZ V).union (S.finite_toSet.biUnion fun W _ => hZ W))
  set Y := (B : Set Ω) ∪ (Z V ∪ ⋃ W ∈ (S : Set (Place (Qb p) M)), Z W) with hY
  have hinj' : ∀ T ∈ D, ∀ T' ∈ D, r T = r T' → T = T' := fun T hT T' hT' h =>
    mul_inv_eq_one.1 (hinj _ (D.mul_mem hT (D.inv_mem hT')) (by rw [map_mul, map_inv, h, mul_inv_cancel]))
  let G1 : Subgroup (padicAbsGaloisGroup p) := (D ⊓ fixingSubgroup _ Y).map r ⊓ G2
  have hex : ∀ σ : G1, ∃ T : Ω ≃ₐ[padicRatFuncSubfield p] Ω, (T ∈ D ∧ ∀ z ∈ Y, T z = z) ∧ r T = σ := fun σ => by
    obtain ⟨T, hT, h⟩ := σ.2.1
    exact ⟨T, ⟨hT.1, (mem_fixingSubgroup_iff _).1 hT.2⟩, h⟩
  choose f hf hrf using hex
  have hmul : ∀ σ τ : G1, f (σ * τ) = f σ * f τ := fun σ τ =>
    hinj' _ (hf _).1 _ (D.mul_mem (hf σ).1 (hf τ).1) (by rw [map_mul, hrf, hrf, hrf]; rfl)
  let s : G1 →* RingAut Ω := MonoidHom.mk' (fun σ => (f σ).toRingEquiv) fun σ τ =>
    RingEquiv.ext fun z => by rw [hmul]; rfl
  have hc : ∀ c : Qb p, algebraMap M Ω (algebraMap (Qb p) M c) = constantInClosure p Ω c := fun c => by
    rw [constantInClosure, IsScalarTower.algebraMap_apply (Qb p) (RatFunc (Qb p)) M]; rfl
  refine ⟨G1, s, (isOpen_map_inf_of_map_le r hr hs D A' _ hD hA hle (isOpen_fixingSubgroup_of_finite_set hfin)).inter hG2, inf_le_right,
    ⟨fun σ c => ?_, fun σ z => ?_, fun z => ?_⟩, fun W hW σ => ?_, fun σ z hz => (hf σ).2 z (Or.inl hz),
    fun σ => hDO _ (hf σ).1⟩
  · rw [hc, hc, ← hrf]
    exact hrc (f σ) c
  · exact (hpin V (f σ : Ω →+* Ω) _ (hrg _) fun w hw => (hf σ).2 w (Or.inr (Or.inl hw))).1 z
  · refine ⟨_, isOpen_map_inf_of_map_le r hr hs D A' _ hD hA hle (isOpen_fixingSubgroup_of_finite_set (Set.finite_singleton z)), fun σ hσ => ?_⟩
    obtain ⟨T, hT, h⟩ := hσ
    have h1 : f σ = T := hinj' _ (hf σ).1 _ hT.1 ((hrf σ).trans h.symm)
    show f σ z = z
    rw [h1]
    exact (mem_fixingSubgroup_iff _).1 hT.2 z rfl
  · exact (hpin W (f σ : Ω →+* Ω) _ (hrg _) fun w hw =>
      (hf σ).2 w (Or.inr (Or.inr (Set.mem_biUnion hW hw)))).2

end
end AbsoluteGrothendieck.CurveSurfaceGroup
