import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LevelComparison.Subgroups.Conjugation
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProfiniteSurfaceGroup.SufficientConditions.Main

namespace AbsoluteGrothendieck.LevelTreeComparison.MaximalProPQuotient
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion AbsoluteGrothendieck.MarkedGraphOfGroups
open AbsoluteGrothendieck.L0 (Qb)
open AbsoluteGrothendieck.LevelTreeComparison.Ba
noncomputable section
open AbsoluteGrothendieck.CrossedProductTowers.CP AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.Malnormality AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal
section
variable {p : ℕ} [Fact p.Prime] {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F]
theorem proPResidual_le_of_pow_mem {N M : Subgroup F} (hN : IsClosed (N : Set F)) (hM : IsOpen ((M.subgroupOf N : Subgroup N) : Set N))
    (k : ℕ) (h : ∀ g ∈ N, g ^ p ^ k ∈ M) : Op p N ≤ M := fun a ha => by
  have : CompactSpace N := isCompact_iff_compactSpace.1 hN.isCompact
  obtain ⟨h1, h2⟩ := mem_proPResidual_iff.1 ha
  have : Finite (N ⧸ M.subgroupOf N) := (M.subgroupOf N).quotient_finite_of_isOpen hM
  have : (M.subgroupOf N).FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  have hc : IsClosed (((M.subgroupOf N).normalCore : Subgroup N) : Set N) :=
    Subgroup.normalCore_isClosed _ ((M.subgroupOf N).isClosed_of_isOpen hM)
  refine (M.subgroupOf N).normalCore_le (h2 _ inferInstance
    (Subgroup.isOpen_of_isClosed_of_finiteIndex _ hc) ?_)
  refine IsPGroup.iff_card.1 fun g => ?_
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective g
  refine ⟨k, ?_⟩
  rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]
  intro b
  rw [← conj_pow]
  exact h _ (b * g * b⁻¹).2
theorem proPResidual_eq_of_pow_mem {N U : Subgroup F} (hN : IsOpen (N : Set F)) (hle : N ≤ U) (k : ℕ) (h : ∀ g ∈ U, g ^ p ^ k ∈ N) :
    Op p U = Op p N := by
  have hU : IsOpen (U : Set F) := Subgroup.isOpen_mono hle hN
  have key : ∀ (A B : Subgroup F), IsOpen (A : Set F) → IsOpen (B : Set F) → (∀ g ∈ A, g ^ p ^ k ∈ B) →
      Op p A ≤ Op p B := fun A B hA hB hAB a ha => by
    have h0 : a ∈ B := proPResidual_le_of_pow_mem (A.isClosed_of_isOpen hA) (hB.preimage continuous_subtype_val) k hAB ha
    refine mem_proPResidual_iff.2 ⟨h0, fun V h1 h2 ⟨c, h3⟩ => ?_⟩
    obtain ⟨v, hv, e⟩ := proPResidual_le_of_pow_mem (p := p) (M := V.map B.subtype) (A.isClosed_of_isOpen hA)
      ((hB.isOpenEmbedding_subtypeVal.isOpenMap _ h2).preimage continuous_subtype_val) (k + c) (fun g hg =>
        ⟨⟨_, hAB g hg⟩ ^ p ^ c, h3 ▸ V.pow_index_mem _, by simp [pow_add, pow_mul]⟩) ha
    rwa [← show v = ⟨a, h0⟩ from Subtype.ext e]
  exact le_antisymm (key U N hU hN h) (key N U hN hU fun g hg => hle (N.pow_mem hg _))
end

variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
  [TotallyDisconnectedSpace F] {F1 : Type} [Group F1] [TopologicalSpace F1] [IsTopologicalGroup F1] [CompactSpace F1]
  [T2Space F1] [TotallyDisconnectedSpace F1] {U : Subgroup F} {q : U →* F1}
  {n n1 : ℕ} {x : Fin n → F} {y : Fin n1 → F1} {cb : Fin n1 → Fin n} {tb : Fin n1 → F}
theorem map_mem_procyclic_conj_cusp (hU : IsOpen (U : Set F)) (hq : Continuous q) (hI : Img x q cb tb y) (b : Fin n1) (u : U)
    {z : F} (hz : z ∈ Cyc (x (cb b))) (v : U)
    (hv : (v : F) ∈ Cyc ((u * tb b * z) * x (cb b) * (u * tb b * z)⁻¹)) : q v ∈ Cyc (q u * y b * (q u)⁻¹) := by
  have hc := mul_comm_of_mem_cyc₃ (x (cb b)) hz (self_mem_procyclic _)
  have e1 : (u * tb b * z) * x (cb b) * (u * tb b * z)⁻¹ = u * (tb b * x (cb b) * (tb b)⁻¹) * (u : F)⁻¹ := by
    calc (u * tb b * z) * x (cb b) * (u * tb b * z)⁻¹ = u * tb b * (z * x (cb b)) * (u * tb b * z)⁻¹ := by group
      _ = _ := by rw [hc]; group
  rw [e1, mem_cyc_conj_iff_conj_mem_cyc] at hv
  rw [mem_cyc_conj_iff_conj_mem_cyc, ← map_inv, ← map_mul, ← map_mul, ← hI b ⟨_, cu_mem_of_isOpen hU _ _⟩ rfl]
  have : CompactSpace U := isCompact_iff_compactSpace.1 (U.isClosed_of_isOpen hU).isCompact
  have h1 := procyclic_map_of_continuous U.subtype continuous_subtype_val ⟨cu U (tb b) (x (cb b)), cu_mem_of_isOpen hU _ _⟩
  obtain ⟨d, hd, e⟩ := (h1.trans (procyclic_cuspElement_eq_inf hU _ _)).ge ⟨hv, (u⁻¹ * v * u).2⟩
  rw [← procyclic_map_of_continuous q hq]
  exact ⟨d, hd, congrArg q (Subtype.ext e)⟩

end
end AbsoluteGrothendieck.LevelTreeComparison.MaximalProPQuotient
