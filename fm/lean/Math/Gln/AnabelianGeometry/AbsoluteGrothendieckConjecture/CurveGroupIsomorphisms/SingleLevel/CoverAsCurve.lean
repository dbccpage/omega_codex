import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CurveGroupIsomorphisms.SingleLevel.CoverGroupAction
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPCurveGroup.Main

namespace AbsoluteGrothendieck.CurveGroupIsomorphisms.SingleLevel
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion
open AbsoluteGrothendieck.L0 (Qb)
open AbsoluteGrothendieck.ProPCurveIsomorphisms (IsCurveW IsOpenOuterEquivariant Semi Ind KernelFixedField₃)
open AbsoluteGrothendieck.MarkedGraphOfGroups (Cv)
open AbsoluteGrothendieck.CrossedProductExtension (Fx)
open AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal (Up)
open AbsoluteGrothendieck.CurveSurfaceGroup (as_restr fixesMaxProPUnramifiedOutside_iff₂ curveGroupExists_holds inertia_image_finite_pGroup_holds w86_Sec w86_Rho)
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem exists_cover_isCurve_over_openSubgroup {F E J F1 M1 : Type} [Group F] [TopologicalSpace F] [Group E] [TopologicalSpace E]
    [IsTopologicalGroup E] [CompactSpace E] [Group F1] [TopologicalSpace F1] [IsTopologicalGroup F1]
    [CompactSpace F1] [T2Space F1] [TotallyDisconnectedSpace F1] [Field M1] [Algebra (RatFunc (Qb p)) M1]
    [FiniteDimensional (RatFunc (Qb p)) M1] [Algebra (Qb p) M1] [IsScalarTower (Qb p) (RatFunc (Qb p)) M1]
    {C : Cv p F E J} {ι : F →* E} {pr : E →* padicAbsGaloisGroup p} {g : ℕ} {N : Subgroup E} {q : N.comap ι →* F1}
    {π1 : GaM M1 →* F1} {i : AlgebraicClosure M1 ≃+* AlgebraicClosure C.M} {S1 : Finset (Place (Qb p) M1)}
    (hC : Gal C ι pr g) (h : identifiesOpenSubgroupField p C.π (N.comap ι) q π1 i) (hN : IsOpen (N : Set E)) (hπ : CurveSurfaceGroup.Grp p S1 π1) :
    ∃ (G1 : Subgroup (padicAbsGaloisGroup p)) (ρ1 : G1 →* MulAut F1) (x : Fin S1.card → F1)
      (b : Fin S1.card → Place (Qb p) M1) (a : G1 →* RingAut M1) (ε : ℕ → Qb p), IsOpen (G1 : Set (padicAbsGaloisGroup p)) ∧
      IsCurveW p ρ1 x (FunctionFieldAdelesRiemannRoch.gen (Qb p) M1) M1 b S1 π1 a ε ∧
      ∀ τ : G1, ∃ e ∈ N, pr e = τ ∧ ∀ u u' : N.comap ι, ι u' = e * ι u * e⁻¹ → q u' = ρ1 τ (q u) := by
  classical
  have : CharZero M1 := charZero_of_injective_algebraMap (algebraMap (Qb p) M1).injective
  have hchar : CharZero (RatFunc (Qb p)) := algebraRat.charZero _
  obtain ⟨y, hy⟩ := Field.exists_primitive_element (RatFunc (Qb p)) M1
  have := FunctionFieldAdelesRiemannRoch.infinite_places (k := Qb p) (F := M1)
  obtain ⟨V⟩ : Nonempty (Place (Qb p) M1) := inferInstance
  obtain ⟨⟨ε, hε⟩, -, h3⟩ := curveGroupExists_holds p (Qb p) M1 (AlgebraicClosure M1) S1
  have h4 := (h3 F1 π1 hπ).2 ε hε
  choose O hO using fun W : Place (Qb p) M1 => (inertia_image_finite_pGroup_holds p (Qb p) M1 (AlgebraicClosure M1) ε W hε).1
  choose γ hγ using fun W : Place (Qb p) M1 => h4 W (O W) (hO W)
  let St : Fx C.π → Subgroup E := fun z =>
    { carrier := {e : E | C.Φ e z = z}
      one_mem' := by simp
      mul_mem' := fun {e e'} a1 a2 => by
        rw [Set.mem_ofPred_eq] at a1 a2 ⊢
        rw [map_mul, RingAut.mul_apply, a2, a1]
      inv_mem' := fun {e} a1 => by
        rw [Set.mem_ofPred_eq] at a1 ⊢
        conv_lhs => rw [← a1]
        rw [← RingAut.mul_apply, ← map_mul, inv_mul_cancel, map_one]
        rfl }
  have hSt : ∀ z : Fx C.π, IsOpen (St z : Set E) := hC.2.2.2.2.2.2.2.2.1
  let X : M1 := algebraMap (RatFunc (Qb p)) M1 RatFunc.X
  obtain ⟨G, s, hG, hle, hs, hf, hB, -⟩ := w86_Sec p M1 (AlgebraicClosure M1) S1
    {algebraMap M1 (AlgebraicClosure M1) X, algebraMap M1 (AlgebraicClosure M1) y} V (O V)
    ((N ⊓ St ⟨_, coverField_mem_fixedField h X⟩ ⊓ St ⟨_, coverField_mem_fixedField h y⟩).map pr) (hO V)
    (isOpen_map_padicAbsGaloisGroup_of_isOpen hC.2.2.2.2.1.2.2.1 hC.2.2.2.2.1.2.2.2.1 ((hN.inter (hSt _)).inter (hSt _)))
  obtain ⟨-, ρ1, -, -, hj⟩ := w86_Rho p M1 (AlgebraicClosure M1) F1 π1 S1 G s hG hπ hs hf
  obtain ⟨a, hsa⟩ := as_restr s hs.2.1
  have hi := (algebraMap M1 (AlgebraicClosure M1)).injective
  let b : Fin S1.card → Place (Qb p) M1 := fun c => (S1.equivFin.symm c : Place (Qb p) M1)
  have hS : ∀ W : Place (Qb p) M1, W ∈ S1 ↔ ∃ c : Fin S1.card, b c = W := fun W =>
    ⟨fun k => ⟨S1.equivFin ⟨W, k⟩, by simp [b]⟩, fun ⟨c, k⟩ => k ▸ (S1.equivFin.symm c).2⟩
  have hsm : ∀ (σ : G) (c : Qb p), a σ (algebraMap (Qb p) M1 c) = algebraMap (Qb p) M1 ((σ : padicAbsGaloisGroup p) c) :=
    fun σ c => hi (by rw [← hsa, hs.1])
  refine ⟨G, ρ1, fun c => π1 (γ (b c)), b, a, ε, hG, ⟨rfl,
    Subtype.val_injective.comp S1.equivFin.symm.injective, hS,
    hπ.1, hπ.2.1, fun δ => (hπ.2.2 δ).trans (fixesMaxProPUnramifiedOutside_iff₂ S1 δ).symm, fun z => ?_,
    fun σ => ⟨hsm σ, fun c z => hf (b c) ((hS _).2 ⟨c, rfl⟩) σ z _ (hsa σ z), s σ,
      hsa σ, hj σ⟩, hε, fun c => ⟨O _, γ _, (hγ _).1.1, (hγ _).1.2, IsConj.refl _, (hγ _).2⟩⟩, fun τ => ?_⟩
  · obtain ⟨U, hU, k⟩ := hs.2.2 (algebraMap M1 (AlgebraicClosure M1) z)
    exact ⟨U, hU, fun σ hσ => hi (by rw [← hsa, k σ hσ])⟩
  · obtain ⟨e, ⟨⟨a1, a2⟩, a3⟩, a4⟩ := hle τ.2
    obtain ⟨e', b1, b2, b3⟩ := action_on_coverGroup hC h hy a1 a2 a3 (s τ) (a τ) (hsa τ) (fun c => by rw [a4]; exact hsm τ c)
      (hi (by rw [← hsa]; exact hB τ _ (by simp [X]))) (hi (by rw [← hsa]; exact hB τ _ (by simp))) (ρ1 τ) (hj τ)
    exact ⟨e', b1, b2.trans a4, b3⟩

end
end AbsoluteGrothendieck.CurveGroupIsomorphisms.SingleLevel
