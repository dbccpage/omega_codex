import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalDataProfiniteIntegers.IntermediateStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalDataProfiniteIntegers.CyclotomicCharacter
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalDataConverse.Assembly.GraphFixed

namespace AbsoluteGrothendieck.NodalCurveGraphOfGroups
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion
open AbsoluteGrothendieck.MarkedGraphOfGroups (GraphFlag CuspidalGraphOfGroups ExtensionNormaliser E1 VertexStabiliser₂ inc prj Cv FlagAtVertex yAt as_NE as_NE_cyc)
open AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal (PreAll InAll IsCompatiblePrimitiveRootSystem₃ NuA MkAll IsQuotE)
open AbsoluteGrothendieck.ProfiniteNodalTheorem (HasHyperbolicVertexGroups PresAll NoInclusionsBetweenVertexGroups Nod Onto)
open AbsoluteGrothendieck.NodalDataConverse (NodalGraphShape grd conjNormal_map_eq_map_conjNormal fix_ne imageGraph_flagGenerator_eq continuous_ofInjective_vertex)
open AbsoluteGrothendieck.L0 (Qb)
open AbsoluteGrothendieck.CrossedProductExtension (Fx)
noncomputable section
variable {p : ℕ} [Fact p.Prime]

section
variable {Γ : Subgroup (padicAbsGaloisGroup p)} {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [T2Space E]
  [TotallyDisconnectedSpace E] {π : E →* Γ} [CompactSpace π.ker]

theorem exists_pow_conj_of_marking {n : ℕ} {x : Fin n → π.ker} (h : MkAll p π x) (e : E) (c : Fin n) :
    ∃ f : π.ker, PwA (x c) (chF π e) (f * MulAut.conjNormal e (x c) * f⁻¹) := by
  obtain ⟨f, hf⟩ := h e c
  refine ⟨f, profinitePow_iff_isLevelwisePow.2 fun N m hN ho hm => ?_⟩
  have := N.quotient_finite_of_isOpen ho
  let l : ℕ+ := ⟨N.index, Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite⟩
  have h1 := hf N hN ho (ex (chF π e) (l * m)) fun ζ hζ => profiniteCyclotomicChar_spec _ (l * m) ζ (by
    rw [PNat.mul_coe, pow_mul, show ζ ^ (l : ℕ) = 1 from hζ, one_pow])
  have h2 := pow_mul_inv_pow_mem_of_modEq hN hm (profiniteInt_residue_modEq_of_dvd (chF π e) (m := m) (m' := l * m) (by rw [PNat.mul_coe]; exact dvd_mul_left _ _))
  have h3 := N.mul_mem h1 h2
  rwa [mul_assoc, inv_mul_cancel_left] at h3

theorem marking_of_exists_pow_conj {n : ℕ} {x : Fin n → π.ker} (h : ∀ (e : E) (c : Fin n),
    ∃ f : π.ker, PwA (x c) (chF π e) (f * MulAut.conjNormal e (x c) * f⁻¹)) : MkAll p π x := by
  intro e c
  obtain ⟨f, hf⟩ := h e c
  refine ⟨f, fun N hN ho a ha => ?_⟩
  have := N.quotient_finite_of_isOpen ho
  let l : ℕ+ := ⟨N.index, Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite⟩
  obtain ⟨ζ, hζ⟩ := exists_isPrimitiveRoot_padicAlgClosure p l
  have h0 : x c ^ (l : ℕ) ∈ N := N.pow_index_mem _
  unfold chF at hf
  have h3 := N.mul_mem (profinitePow_iff_isLevelwisePow.1 hf N l hN ho h0)
    (pow_mul_inv_pow_mem_of_modEq hN h0 (modEq_of_isPrimitiveRoot_pow_eq hζ ((profiniteCyclotomicChar_spec _ l ζ hζ.pow_eq_one).symm.trans (ha ζ hζ.pow_eq_one))))
  rwa [mul_assoc, inv_mul_cancel_left] at h3

omit [T2Space E] [TotallyDisconnectedSpace E] [CompactSpace π.ker] in
theorem am_loc {B : Type} [Group B] [TopologicalSpace B] [IsTopologicalGroup B] [T2Space B]
    [TotallyDisconnectedSpace B] {pr : B →* Γ} [CompactSpace pr.ker] {i : pr.ker →* π.ker} {J : B →* E}
    (hi : Continuous i) (hs : Function.Surjective pr) (h1 : ∀ γ : B, π (J γ) = pr γ) (h2 : ∀ d : pr.ker, J d = i d)
    {n : ℕ} {x : Fin n → pr.ker} (h : MkAll p pr x) (e : E) (c : Fin n) :
    ∃ γ : B, π (J γ) = π e ∧ PwA (i (x c)) (chF π e) (MulAut.conjNormal (J γ) (i (x c))) := by
  obtain ⟨γ, hγ⟩ := hs (π e)
  obtain ⟨f, hf⟩ := exists_pow_conj_of_marking h γ c
  have q : pr f = 1 := f.2
  refine ⟨f * γ, by rw [h1, map_mul, q, one_mul, hγ], ?_⟩
  have h3 := profinitePow_map i hi hf
  rw [conjNormal_map_eq_map_conjNormal h2, show MulAut.conjNormal ((f : B) * γ) (x c) = f * MulAut.conjNormal γ (x c) * f⁻¹ from
    Subtype.ext (by simp [mul_assoc])]
  unfold chF at h3 ⊢
  rwa [hγ] at h3
end

theorem am_cnt {k n g : ℕ} {S : NodalGraphShape k n} (hS : S.IsStableConnectedWithLeg) (h : (∑ v : Fin (S.r + 1), S.gv v) + k = g + S.r) :
    3 ≤ 2 * g + n := by
  classical
  have h1 : ∑ v : Fin (S.r + 1), S.nv v = 2 * k + n := by
    have := Fintype.card_congr (Equiv.sigmaFiberEquiv S.vx)
    rw [Fintype.card_sigma, Finset.sum_congr rfl fun v _ => (Fintype.card_congr (S.ev v)).symm] at this
    simpa [mul_comm] using this
  have h2 := Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) => hS.2.1 v
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, h1] at h2
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h2
  omega

end
end AbsoluteGrothendieck.NodalCurveGraphOfGroups
