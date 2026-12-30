import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CurveGroupIsomorphisms.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPIsomorphisms.Assembly.Isomorphism
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocal.Converse.SectionAtPoint

namespace AbsoluteGrothendieck.CurveGroupIsomorphisms.CompleteCurves
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion AbsoluteGrothendieck.CurveSurfaceGroup
open AbsoluteGrothendieck.L0 (Qb)
open AbsoluteGrothendieck.ProPCurveIsomorphisms (IsCurveW)
noncomputable section
variable {p : ℕ} [Fact p.Prime] {G1 : Subgroup (padicAbsGaloisGroup p)} {F : Type} [Group F] [TopologicalSpace F]
  [IsTopologicalGroup F] [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] {ρ1 : G1 →* MulAut F} {g n : ℕ}
  {x : Fin n → F} {M : Type} [Field M] [Algebra (RatFunc (Qb p)) M] [FiniteDimensional (RatFunc (Qb p)) M]
  [Algebra (Qb p) M] [IsScalarTower (Qb p) (RatFunc (Qb p)) M] {b : Fin n → Place (Qb p) M}
  {S : Finset (Place (Qb p) M)} {π : GaM M →* F} {a : G1 →* RingAut M} {ε : ℕ → Qb p}

def sectionLiesOverUpToInner (ρ1 : G1 →* MulAut F) (a : G1 →* RingAut M) {G : Subgroup (padicAbsGaloisGroup p)} (ρ3 : G →* MulAut F)
    (s : G →* RingAut (AlgebraicClosure M)) : Prop := ∀ (τ : G) (τ1 : G1), (τ : padicAbsGaloisGroup p) = τ1 →
  (∀ z : M, s τ (algebraMap M (AlgebraicClosure M) z) = algebraMap M (AlgebraicClosure M) (a τ1 z)) ∧
    ∃ u : F, ∀ v : F, ρ3 τ v = u * ρ1 τ1 v * u⁻¹

theorem z0_rel (hX : IsCurveW p ρ1 x g M b S π a ε) (ho : IsOpen (G1 : Set (padicAbsGaloisGroup p))) :
    ∃ (B : Finset (AlgebraicClosure M)) (G2 : Subgroup (padicAbsGaloisGroup p)), IsOpen (G2 : Set (padicAbsGaloisGroup p)) ∧ G2 ≤ G1 ∧
      ∀ (G : Subgroup (padicAbsGaloisGroup p)) (s : G →* RingAut (AlgebraicClosure M)) (ρ3 : G →* MulAut F), G ≤ G2 →
        Sec p M s → (∀ σ : G, ∀ z ∈ B, s σ z = z) → IsConjugationAction₂ p s π ρ3 → sectionLiesOverUpToInner ρ1 a ρ3 s := by
  classical
  obtain ⟨-, -, -, -, hsu, -, hcont, hσ, -, -⟩ := hX
  have hchar : CharZero (RatFunc (Qb p)) := algebraRat.charZero _
  obtain ⟨y0, hy0⟩ := Field.exists_primitive_element (RatFunc (Qb p)) M
  obtain ⟨Ux, hUx, hx⟩ := hcont (algebraMap (RatFunc (Qb p)) M RatFunc.X)
  obtain ⟨Uy, hUy, hy'⟩ := hcont y0
  refine ⟨{algebraMap M (AlgebraicClosure M) (algebraMap (RatFunc (Qb p)) M RatFunc.X),
    algebraMap M (AlgebraicClosure M) y0}, G1 ⊓ Ux ⊓ Uy, (ho.inter hUx).inter hUy, fun σ h => h.1.1,
    fun G s ρ3 hGle hs hfx hj τ τ1 e => ?_⟩
  have hsa : ∀ z : M, s τ (algebraMap M (AlgebraicClosure M) z) = algebraMap M (AlgebraicClosure M) (a τ1 z) := by
    intro z
    refine as_ext ((s τ).toRingHom.comp (algebraMap M (AlgebraicClosure M)))
      ((algebraMap M (AlgebraicClosure M)).comp (a τ1).toRingHom) hy0 (fun c => ?_) ?_ ?_ z
    · refine (hs.1 τ c).trans (congrArg _ ?_)
      rw [e]
      exact ((hσ τ1).1 c).symm
    · exact (hfx τ _ (by simp)).trans (congrArg _ (hx τ1 (e ▸ (hGle τ.2).1.2)).symm)
    · exact (hfx τ _ (by simp)).trans (congrArg _ (hy' τ1 (e ▸ (hGle τ.2).2)).symm)
  refine ⟨hsa, ?_⟩
  obtain ⟨T, hT1, hT2⟩ := (hσ τ1).2.2
  obtain ⟨δ, hδ⟩ := as_quot T (s τ) _ hT1 hsa
  refine ⟨π δ, fun w => ?_⟩
  obtain ⟨γ, rfl⟩ := hsu w
  obtain ⟨γ', hγ'⟩ := as_conj (M := M) T (fun z => ⟨(a τ1).symm z, by rw [hT1]; simp⟩) γ
  rw [← hT2 γ γ' hγ', ← map_inv, ← map_mul, ← map_mul]
  refine (hj τ γ _ fun z => ?_).symm
  rw [← hδ, ← hδ, ← hγ']
  simp

theorem z0_sec (hX : IsCurveW p ρ1 x g M b S π a ε) (ho : IsOpen (G1 : Set (padicAbsGaloisGroup p))) :
    ∃ (G : Subgroup (padicAbsGaloisGroup p)) (H : Subgroup (padicInertiaSubgroup p)) (s : G →* RingAut (AlgebraicClosure M))
      (ρ3 : G →* MulAut F) (ρ : H →* MulAut F), G ≤ G1 ∧ Act p ρ3 ρ ∧ Sec p M s ∧ IsConjugationAction₂ p s π ρ3 ∧ sectionLiesOverUpToInner ρ1 a ρ3 s := by
  obtain ⟨hπ, hε, -⟩ := ProPCurveIsomorphisms.ProPIsomorphismAssembly.grp_eps_cus_of_isCurveW hX
  obtain ⟨B, G2, h1, h2, h3⟩ := z0_rel hX ho
  have : CharZero M := charZero_of_injective_algebraMap (algebraMap (Qb p) M).injective
  have := FunctionFieldAdelesRiemannRoch.infinite_places (k := Qb p) (F := M)
  obtain ⟨V⟩ : Nonempty (Place (Qb p) M) := inferInstance
  obtain ⟨O, hO⟩ := (inertia_image_finite_pGroup_holds p (Qb p) M (AlgebraicClosure M) ε V hε).1
  obtain ⟨G, s, hG, hle, hs, hf, hB, -⟩ := w86_Sec p M (AlgebraicClosure M) S B V O G2 hO h1
  obtain ⟨H0, ρ3, ρ, ha, hj⟩ := w86_Rho p M (AlgebraicClosure M) F π S G s hG hπ hs hf
  exact ⟨G, H0, s, ρ3, ρ, hle.trans h2, ha, hs, hj, h3 G s ρ3 hle hs hB hj⟩

end
end AbsoluteGrothendieck.CurveGroupIsomorphisms.CompleteCurves
