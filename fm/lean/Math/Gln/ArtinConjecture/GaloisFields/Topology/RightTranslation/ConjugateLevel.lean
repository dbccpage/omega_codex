import Gln.ArtinConjecture.GaloisFields.Statements.TwistedChains.Defs
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ConeQuotientIntegration.ActionAndMeasure
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspFormVectors.LocalHeckeOperators
import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.LocalField
set_option autoImplicit false
open NumberField Matrix MeasureTheory
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.LabelTranslationSplit
open ArtinGalois.Z ArtinGalois.FundamentalChainEigenclass ArtinGalois.FundamentalChainRealization ArtinGalois.TwistedCoverLabel ArtinSoluble

variable {K : Type} [Field K] [NumberField K] {N : ℕ}

theorem norm_det_maximalCompact_eq_one {w : RamanujanSelberg.Pl K} {k : GL (Fin N) (w.adicCompletion K)} (hk : k ∈ RamanujanSelberg.KO w N) :
    ‖k.val.det‖ = 1 :=
  SymplecticTransfer.norm_det_integralGLSubgroup ((SetLike.ext_iff.1 RamanujanSelberg.HeckeCosetSatake.integralGeneralLinearAt_eq_integralGL _).1 hk)

theorem adet_eq_one_of_mem_KO {u : FiniteAdelicGeneralLinear₂ K N} (hu : ∀ w : RamanujanSelberg.Pl K, cpt w u ∈ RamanujanSelberg.KO w N) : Setup.adet u = 1 := by
  unfold Setup.adet
  rw [finprod_congr fun w => norm_det_maximalCompact_eq_one (hu w)]
  exact finprod_one

theorem adet_mul_of_mem_KO (a : FiniteAdelicGeneralLinear₂ K N) {u : FiniteAdelicGeneralLinear₂ K N} (hu : ∀ w : RamanujanSelberg.Pl K, cpt w u ∈ RamanujanSelberg.KO w N) :
    Setup.adet (a * u) = Setup.adet a := by
  rw [ArtinGaloisProofs.z6quo.adelicDet_mul₄, adet_eq_one_of_mem_KO hu, mul_one]

theorem norm_entry_maximalCompact_le_one {w : RamanujanSelberg.Pl K} {u : GL (Fin N) (w.adicCompletion K)} (h : u ∈ RamanujanSelberg.KO w N) (i j : Fin N) :
    ‖u.val i j‖ ≤ 1 := by
  obtain ⟨g, rfl⟩ := h
  exact (SymplecticTransfer.mem_int_iff _).1 (g.val i j).2

theorem mulVec_int {w : RamanujanSelberg.Pl K} {M : Matrix (Fin N) (Fin N) (w.adicCompletion K)} (hM : ∀ i j, ‖M i j‖ ≤ 1)
    {v : Fin N → w.adicCompletion K} (hv : ∀ j, ‖v j‖ ≤ 1) (i : Fin N) : ‖(M *ᵥ v) i‖ ≤ 1 :=
  (SymplecticTransfer.mem_int_iff _).1 (sum_mem fun j _ => mul_mem ((SymplecticTransfer.mem_int_iff _).2 (hM i j)) ((SymplecticTransfer.mem_int_iff _).2 (hv j)))

theorem inLattice_mul_maximalCompact {a u : FiniteAdelicGeneralLinear₂ K N} (hu : ∀ w : RamanujanSelberg.Pl K, cpt w u ∈ RamanujanSelberg.KO w N) {v : Fin N → K}
    (h : Setup.InLat a v) : Setup.InLat (a * u) v := by
  intro w i
  rw [map_mul, _root_.mul_inv_rev, Units.val_mul, ← Matrix.mulVec_mulVec]
  exact mulVec_int (norm_entry_maximalCompact_le_one (inv_mem (hu w))) (h w) i

theorem inLattice_mul_maximalCompact_iff {a u : FiniteAdelicGeneralLinear₂ K N} (hu : ∀ w : RamanujanSelberg.Pl K, cpt w u ∈ RamanujanSelberg.KO w N) {v : Fin N → K} :
    Setup.InLat (a * u) v ↔ Setup.InLat a v := by
  refine ⟨fun h => ?_, inLattice_mul_maximalCompact hu⟩
  have hu' : ∀ w : RamanujanSelberg.Pl K, cpt w u⁻¹ ∈ RamanujanSelberg.KO w N := fun w => by rw [map_inv]; exact inv_mem (hu w)
  simpa using inLattice_mul_maximalCompact hu' h

theorem mk_conj {G : Type} [Group G] {H : Subgroup G} {a x c : G} (hx : c⁻¹ * x * c ∈ H) :
    (QuotientGroup.mk (a * x * c) : G ⧸ H) = QuotientGroup.mk (a * c) := by
  rw [QuotientGroup.eq]
  convert inv_mem hx using 1
  group

def lev (X Y : Setup K N) : Setup K N :=
  { X with U := Y.U, opn := Y.opn, cptU := Y.cptU, neat := Y.neat }

section tr
variable (X Y : Setup K N) (b : FiniteAdelicGeneralLinear₂ K N)

def qT (q : FiniteAdelicGeneralLinear₂ K N ⧸ Y.U) : FiniteAdelicGeneralLinear₂ K N ⧸ X.U := QuotientGroup.mk (q.out * b)
def qS (q : FiniteAdelicGeneralLinear₂ K N ⧸ X.U) : FiniteAdelicGeneralLinear₂ K N ⧸ Y.U := QuotientGroup.mk (q.out * b⁻¹)

variable {X Y b} (hb : ∀ u, u ∈ Y.U ↔ b⁻¹ * u * b ∈ X.U)
include hb

theorem quotientTranslate_mk (a : FiniteAdelicGeneralLinear₂ K N) : qT X Y b (QuotientGroup.mk a) = QuotientGroup.mk (a * b) := by
  obtain ⟨v, hv⟩ := QuotientGroup.mk_out_eq_mul Y.U a
  unfold qT
  rw [hv]
  exact mk_conj ((hb v).1 v.2)

theorem qS_mk_eq_mk_mul_inv (a : FiniteAdelicGeneralLinear₂ K N) : qS X Y b (QuotientGroup.mk a) = QuotientGroup.mk (a * b⁻¹) := by
  obtain ⟨u, hu⟩ := QuotientGroup.mk_out_eq_mul X.U a
  unfold qS
  rw [hu]
  refine mk_conj ((hb _).2 ?_)
  convert u.2 using 1
  group

theorem qT_qS_cancel (q : FiniteAdelicGeneralLinear₂ K N ⧸ X.U) : qT X Y b (qS X Y b q) = q := by
  rw [qS, quotientTranslate_mk hb, inv_mul_cancel_right, QuotientGroup.out_eq']

theorem qS_qT_cancel (q : FiniteAdelicGeneralLinear₂ K N ⧸ Y.U) : qS X Y b (qT X Y b q) = q := by
  rw [qT, qS_mk_eq_mk_mul_inv hb, mul_inv_cancel_right, QuotientGroup.out_eq']

theorem qT_smul_comm (g : FiniteAdelicGeneralLinear₂ K N) (q : FiniteAdelicGeneralLinear₂ K N ⧸ Y.U) : qT X Y b (g • q) = g • qT X Y b q := by
  conv_lhs => rw [← QuotientGroup.out_eq' q]
  conv_rhs => rw [← QuotientGroup.out_eq' q]
  show qT X Y b (QuotientGroup.mk (g * q.out)) = g • qT X Y b (QuotientGroup.mk q.out)
  rw [quotientTranslate_mk hb, quotientTranslate_mk hb, mul_assoc]
  rfl

theorem qS_smul_comm (g : FiniteAdelicGeneralLinear₂ K N) (q : FiniteAdelicGeneralLinear₂ K N ⧸ X.U) : qS X Y b (g • q) = g • qS X Y b q := by
  conv_lhs => rw [← QuotientGroup.out_eq' q]
  conv_rhs => rw [← QuotientGroup.out_eq' q]
  show qS X Y b (QuotientGroup.mk (g * q.out)) = g • qS X Y b (QuotientGroup.mk q.out)
  rw [qS_mk_eq_mk_mul_inv hb, qS_mk_eq_mk_mul_inv hb, mul_assoc]
  rfl

end tr
end ArtinGaloisProofs.LabelTranslationSplit
