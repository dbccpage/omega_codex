import Gln.AutomorphicForms.GeneralLinear.Proofs.IwahoriForms.InnerProducts.IwahoriInvarianceKey
import Gln.AutomorphicForms.GeneralLinear.Proofs.ConverseTheoremPreliminaries.CongruenceGroups.CompactOpen
import Gln.AutomorphicForms.GeneralLinear.Proofs.ConverseTheoremPreliminaries.Translates.OpenStabilisers
import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalZetaFunction.BigCell.LevelsAndContinuity

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial Set
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.IwahoriHeckeIdentityKey
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ReductionTheory GeneralLinearForms.AdelicAnalysis GeneralLinearForms.IwahoriForms GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.ClassAdmissibility GeneralLinearForms.LocalZetaFunction
open GeneralLinearForms.Proofs₂.LocalUltrametricBounds (add_lt norm_sum_lt_one_adicCompletion mul_lt)
open GeneralLinearForms.Proofs₂.IwahoriBlockMatrices (vlt)

variable {k : Type} [Field k] [NumberField k] {v : Pl k} {n : ℕ}
open GeneralLinearForms.Proofs₂.PureFormTranslates (stab)
open GeneralLinearForms.Proofs₂.CongruenceNeighbourhoods (box_of)
open GeneralLinearForms.Proofs₂.BigCellSupportInduction (kl_nhd)

theorem isCompact_maximalCompact₁₀ (C : AdelicGLComponentProperties k n) (hO : OmApi k n) (v : Pl k) : IsCompact (KO v n : Set (GL (Fin n) (v.adicCompletion k))) := by
  have : (KO v n : Set (GL (Fin n) (v.adicCompletion k))) = gv v '' (BoundedEntriesSet₂ 1 : Set (G k n)) := by
    ext y
    constructor
    · intro hy
      have hj := C.jF v y
      have hw : ∀ w, gv w (finitePlaceEmbedding v y) ∈ KO w n := fun w => by
        by_cases h : w = v
        · subst h; rw [hj.2.1]; exact hy
        · rw [hj.2.2 w h]; exact one_mem _
      refine ⟨finitePlaceEmbedding v y, fun a b => ⟨box_of C hj.1 hw a b, ?_⟩, hj.2.1⟩
      exact box_of C (g := (finitePlaceEmbedding v y)⁻¹) (by rw [map_inv, hj.1, inv_one])
        (fun w => by rw [map_inv]; exact inv_mem (hw w)) a b
    · rintro ⟨o, ho, rfl⟩
      exact hO.ko 1 o ho v
  rw [this]
  exact (hO.cpt 1).image (C.cont.2.2 v)

theorem reps (Bs : AdeleComponentProperties k) (C : AdelicGLComponentProperties k n) (hO : OmApi k n) (s : v.adicCompletion k) (hs0 : s ≠ 0) (hs1 : ‖s‖ < 1) (x : G k n → ℂ)
    (t : v.adicCompletion k) (ht : t ≠ 0) (hL : HasLevelAlong v (finitePlaceEmbedding v) t x) :
    ∃ (ι : Type) (_ : Fintype ι) (_ : Nonempty ι) (τ : ι → GL (Fin n) (v.adicCompletion k)), (∀ c, τ c ∈ IwahoriCarrier v n) ∧
      ∀ κ₀ ∈ IwahoriCarrier v n, ∀ g, ∑ c, x (g * finitePlaceEmbedding v κ₀ * finitePlaceEmbedding v (τ c)) = ∑ c, x (g * finitePlaceEmbedding v (τ c)) := by
  have hIo : IsOpen ((IwahoriSubgroup₆ Bs C v : Subgroup _) : Set (GL (Fin n) (v.adicCompletion k))) := by
    refine Subgroup.isOpen_of_mem_nhds _ (g := 1) (Filter.mem_of_superset (kl_nhd Bs s hs0) fun κ hκ => ⟨hκ.1, fun a b hab => ?_⟩)
    have := hκ.2 a b
    rw [Matrix.sub_apply, Matrix.one_apply_ne hab.ne', sub_zero] at this
    exact lt_of_le_of_lt this hs1
  have hIc : IsCompact ((IwahoriSubgroup₆ Bs C v : Subgroup _) : Set (GL (Fin n) (v.adicCompletion k))) :=
    (isCompact_maximalCompact₁₀ C hO v).of_isClosed_subset (Subgroup.isClosed_of_isOpen _ hIo) fun κ hκ => hκ.1
  have : CompactSpace (IwahoriSubgroup₆ Bs C v) := isCompact_iff_compactSpace.1 hIc
  have hSo : IsOpen ((stab v x : Subgroup _) : Set (GL (Fin n) (v.adicCompletion k))) :=
    Subgroup.isOpen_of_mem_nhds _ (g := 1) (Filter.mem_of_superset (kl_nhd Bs t ht) fun κ hκ g => hL κ hκ g)
  have hNo : IsOpen (((stab v x).subgroupOf (IwahoriSubgroup₆ Bs C v) : Subgroup _) : Set (IwahoriSubgroup₆ Bs C v)) := hSo.preimage continuous_subtype_val
  have hfin : Finite (IwahoriSubgroup₆ Bs C v ⧸ (stab v x).subgroupOf (IwahoriSubgroup₆ Bs C v)) := Subgroup.quotient_finite_of_isOpen _ hNo
  refine ⟨IwahoriSubgroup₆ Bs C v ⧸ (stab v x).subgroupOf (IwahoriSubgroup₆ Bs C v), Fintype.ofFinite _, ⟨((1 : IwahoriSubgroup₆ Bs C v) : _ ⧸ _)⟩, fun c => (c.out : IwahoriSubgroup₆ Bs C v).1,
    fun c => (c.out : IwahoriSubgroup₆ Bs C v).2, fun κ₀ hκ₀ g => ?_⟩
  letI := Fintype.ofFinite (IwahoriSubgroup₆ Bs C v ⧸ (stab v x).subgroupOf (IwahoriSubgroup₆ Bs C v))
  rw [← Equiv.sum_comp (MulAction.toPerm (⟨κ₀, hκ₀⟩ : IwahoriSubgroup₆ Bs C v)) fun c : IwahoriSubgroup₆ Bs C v ⧸ (stab v x).subgroupOf (IwahoriSubgroup₆ Bs C v) => x (g * finitePlaceEmbedding v (c.out : IwahoriSubgroup₆ Bs C v).1)]
  refine Finset.sum_congr rfl fun c _ => ?_
  obtain ⟨ν, hν⟩ := QuotientGroup.mk_out_eq_mul ((stab v x).subgroupOf (IwahoriSubgroup₆ Bs C v)) ((⟨κ₀, hκ₀⟩ : IwahoriSubgroup₆ Bs C v) * c.out)
  have e1 : MulAction.toPerm (⟨κ₀, hκ₀⟩ : IwahoriSubgroup₆ Bs C v) c = (((⟨κ₀, hκ₀⟩ : IwahoriSubgroup₆ Bs C v) * c.out : IwahoriSubgroup₆ Bs C v) : _ ⧸ (stab v x).subgroupOf (IwahoriSubgroup₆ Bs C v)) := by
    conv_lhs => rw [← QuotientGroup.out_eq' c]
    rfl
  rw [e1, hν]
  have hν' : ∀ g, x (g * finitePlaceEmbedding v ν.1.1) = x g := ν.2
  show _ = x (g * finitePlaceEmbedding v (κ₀ * (c.out : IwahoriSubgroup₆ Bs C v).1 * ν.1.1))
  rw [map_mul, map_mul, ← mul_assoc, ← mul_assoc, hν']

end GeneralLinearForms.Proofs₂.IwahoriHeckeIdentityKey
