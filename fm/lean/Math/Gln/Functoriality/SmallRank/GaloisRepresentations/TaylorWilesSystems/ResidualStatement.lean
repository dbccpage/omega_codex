import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitary.IrreducibleConstituents
import Gln.Functoriality.SmallRank.GaloisRepresentations.Patching.ResidualData
import Gln.Functoriality.SmallRank.GaloisRepresentations.Patching.BaseLevelLifts
import Gln.Functoriality.SmallRank.GaloisRepresentations.TaylorWilesSystems.Lattices
import Gln.Functoriality.SmallRank.GaloisRepresentations.TaylorWilesSystems.Interpolation
section

open scoped Matrix Classical NumberField
open IsDedekindDomain IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing

namespace AutomorphyLifting.E
open _root_.TameTaylorWilesSystems hiding Aut
def TaylorWilesSystemsExist₄ : Prop := ∀ (l a : ℕ) [Fact l.Prime] (E : Cf l) (F L : Fld) [NumberField L]
  (T : Finset (Ideal Zb)) (ρb : Rep a (kl l)) (Γ : Type) [Group Γ] (U Δ : Subgroup Γ)
  (D : Fac F L T a Γ U) (ι : Type) [Fintype ι] [DecidableEq ι] (κ : Type) [Finite κ]
  (τ : κ → Γ → Matrix ι ι (OE E)) (𝒜 : ∀ k, AutomorphyLifting.LR.Aut D Δ E (τ k)) (S : κ → Ideal Zb → Rep a (Ol l) → Prop),
  RankTwoModularityLifting.LI.Res F L T E ρb → (∀ g ∈ Gal L, ∀ α, (ρb g).val.charpoly.IsRoot α → α ∈ (rs E).range) →
  2 ^ a < Nat.card (rs E).range →
  (∀ k k', ∀ u ∈ U, ∀ i j, τ k u i j - τ k' u i j ∈ maximalIdeal (OE E)) →
  (∀ k x Q b χ, Adm F T Q b χ → (𝒜 k).OccursAtLevel Q b χ x → ∀ σ ∈ Lifts (Gal L) ρb,
    AutomorphyLiftingStatement.Iso (Gal L) (gen σ) (gen ((𝒜 k).r x)) → ∀ P ∈ T, S k P σ) →
  (∃ k x, (𝒜 k).OccursAtLevel ∅ 0 1 x ∧ HasSameResidualTraces L ρb ((𝒜 k).r x)) →
  ∃ (d : ℕ) (M₀ : κ → PolarisedDeformation.HeckeModule E (Gal L) a (Fin d → OE E)), PolarisedDeformation.Sys F L T ρb S M₀ ∧
    ∀ k, (∀ z, ∃ x, (𝒜 k).OccursAtLevel ∅ 0 1 x ∧ AutomorphyLiftingStatement.Iso (Gal L) (gen ((M₀ k).r z)) (gen ((𝒜 k).r x))) ∧
      ∀ x, (𝒜 k).OccursAtLevel ∅ 0 1 x → HasSameResidualTraces L ρb ((𝒜 k).r x) →
        ∃ z, AutomorphyLiftingStatement.Iso (Gal L) (gen ((M₀ k).r z)) (gen ((𝒜 k).r x))
end AutomorphyLifting.E
end
section
namespace AutomorphyLifting.E
namespace LR.Aut
export _root_.AutomorphyLifting.LR.Aut (OccursAtLevel)
end LR.Aut
namespace LR
export _root_.AutomorphyLifting.LR (Aut cong congruence_of_formsFreeBaseChange₂ interpolationModPower_of_heckeOperatorsExtend)
export _root_.TameTaylorWilesSystems (Adm HasSameResidualTraces AlgebraicForms₃ Fv Gd Iso Pl Small cap uniformiserDiagonal₂ hk rc)
end LR
namespace LR.T
export _root_.AutomorphyLifting.LR.T (Cong InterpolationModPower)
end LR.T
namespace LR.CgE
export _root_.AutomorphyLifting.LR.CongruenceIsotypicEigenvalues (S_le_Iso' eig)
end LR.CgE
namespace LR.CgN
export _root_.AutomorphyLifting.LR.CongruenceReductionIso (red_iso scale)
end LR.CgN
namespace LR.CgJ
export _root_.AutomorphyLifting.LR.CongruenceBaseChange (span_residue_basis_eq_forms)
end LR.CgJ
namespace LR.CgO
export _root_.AutomorphyLifting.LR.CongruenceEigenvectors (exists_iwahori_hecke_eigenvector u_ne)
export _root_.TameTaylorWilesSystems.CommonEigenvector₂ (uniformiserDiagonal_zero)
end LR.CgO
namespace LR.CgR
export _root_.AutomorphyLifting.LR.CongruencePoint (point)
end LR.CgR
namespace LR.CgU.IC
export _root_.AutomorphyLifting.LR.CgU.IC (A C colMatrix_mul_rowMatrix_eq_idempotent D D0 GoodFrobeniusInverses₂ E F J K L MM InterpolatedHeckeMatrix interpolatedHeckeMatrix_mulVec_eq_trace_smul O P PointPiece RootOfUnityCoordinatePiece heckeMatrix_mulVec_eq_trace_smul₂ Pd localisedLatticePiece_congr top_le_biSup_localisedPiece_of_top_le InterpolationPoints R RC SR baseChangedForms_eq baseChangedForms_rootOfUnity_eq_span baseChangedForms_rootOfUnity_eq T SpecialisedHeckeEnd TVg TVg_eq_trace_smul_of_mem_pointPiece TVg_apply_jM Tm Tm_mulVec_eq_trace_smul U SpecialisationSpace₂ a aA aO residue_eigenvalue_eq_trace_frobenius adm admissible_singleton_map_character apos augLocal cyclicAugmentationRingHom augmentation_eigenvalue_eq b bM basis_ex bs twistedFormsBasis_baseChange_spec c casesOn cg_piece cl close close_σ cm dd deq e eC eQ eQ_tmul e_adj e_idem heckeOperator_eq_trace_smul_rootOfUnity evZ eval_one_eq_augmentation₂ ev_max fct fd fin fin_ex formsFiniteBaseChange gr_ex grp h1 hDn hL hO hac hact hb hbc hc hcK hcl hcomm hdvd hk exists_continuous_trace_operator_extension hmext hmono hprim hq hq1 hw hz1 instFinitePt instFiniteSubtypeQlLMemSubringOEEMM instFreeSubtypeQlLMemSubringOEEMM invR irr iso jM jM_injective interpolationMap_single jQ_jM_injective jQ_jM_surjective l exists_matrix_localisation_eq_map_range exists_tameLogarithm₂ lift loc locBC lr main map_operatorMatrix heckeOperator_basis_mem_span map_mem_baseChangedForms mem_max mk specialisationScalarMul specialisationScalarMul_eq_smul_of_mem_pointPiece specialisationScalarMul_jM nf noConfusion npos occ occurs_of_Pd_ne_bot ov ovr piece_scalar pow_small prim_ex rec recOn reg repOn_universalCoefficients repOn_map_universalCoefficients root_eq sF mem_sF_and_top_le_iSup_Pc single_mem tA tame_χA top_le tr_range tr_σ tt tt_eig tt_lin tw t₀ w x x_piece Γ Δ γ γ_add γ_one γ_onto ζ0 ζk ζk_inj ζk_zero ι ρb σ τ τA χA χA_w χZ χZ_close χZ_one χZ_w ϖf ϖf_spec 𝒜)
export _root_.TameTaylorWilesSystems.CgU.IC (frob_gal inj_of_basis not_apart_self residueMap_eq_residue)
end LR.CgU.IC
namespace LR.CgU
export _root_.AutomorphyLifting.LR.CgU (IC)
end LR.CgU
namespace LR.CgU.IC.mk
export _root_.AutomorphyLifting.LR.CgU.IC.mk (noConfusion)
end LR.CgU.IC.mk
namespace LR.EhC
export _root_.AutomorphyLifting.LR.IntegralEigenvalues₃ (int_eig)
export _root_.TameTaylorWilesSystems (Adm Fv Pl)
end LR.EhC
namespace LR.EhD
export _root_.AutomorphyLifting.LR.HeckeStableSubspaces (T_stab U_comm U_stab inv_Q lift_eig rep_Q)
export _root_.TameTaylorWilesSystems (Adm HasSameResidualTraces Fv Gd Iso Pl cap uniformiserDiagonal₂ hk)
export _root_.TameTaylorWilesSystems.HeckeStability (anti_first)
end LR.EhD
namespace LR.EhE
export _root_.AutomorphyLifting.LR.EigenvalueComparison (beta_eq)
export _root_.TameTaylorWilesSystems (Adm HasSameResidualTraces Fv Iso Pl rc)
export _root_.TameTaylorWilesSystems.TriangularCharpoly (charpoly_conj_gl)
end LR.EhE
namespace LR.EhG
export _root_.AutomorphyLifting.LR.LevelFormsLifting (S_fd residual_forms_le_iwahori_invariants S_lift spherical_hecke_comm_residual spherical_hecke_mem_residual_forms iwahori_hecke_mem_residual_forms inv_K rep_K)
export _root_.TameTaylorWilesSystems (Adm Fv Gd Iso Pl hk)
end LR.EhG
namespace LR.EhH
export _root_.AutomorphyLifting.LR.IwahoriLevelTypes (core)
export _root_.TameTaylorWilesSystems (Adm HasSameResidualTraces Fv Gd Iso Pl hk rc)
end LR.EhH
namespace LR.Q4
export _root_.AutomorphyLifting.LR.FixedVectorLifting (lift_fix ps_gen)
export _root_.TameTaylorWilesSystems (Adm Fv Iso Pl hk rc)
export _root_.TameTaylorWilesSystems.ResidualLifting (admissible_update_iwahori)
end LR.Q4
namespace LR.ResidualHeckeModules
export _root_.TameTaylorWilesSystems (Adm HasSameResidualTraces AlgebraicForms₃ Fv Gd Iso Pl Small cap hk rc)
export _root_.TameTaylorWilesSystems.TaylorWilesLevels (Vop b2_mono blk io mat mat_spec mem_lev changeCoeff_injective residueMap_eq_zero_iff₅ trace_generic_conj)
export _root_.RankTwoModularityLifting.LR.BaseLevelHeckeModules (GalQ galQ)
end LR.ResidualHeckeModules
namespace LR.ResidualHeckeModules.Ctx
end LR.ResidualHeckeModules.Ctx
namespace LR.ResidualHeckeModules.ResidualTaylorWilesLevelData
end LR.ResidualHeckeModules.ResidualTaylorWilesLevelData
namespace LR.ResidualHeckeModules.ResidualTaylorWilesLattices
export _root_.TameTaylorWilesSystems.TaylorWilesLevels (io lift mat mat_spec pow_small trace_generic_conj)
export _root_.TameTaylorWilesSystems.TaylorWilesLevels.CharacterDecomposition₂ (chr prim)
export _root_.TameTaylorWilesSystems (HasSameResidualTraces Pl cap rc)
end LR.ResidualHeckeModules.ResidualTaylorWilesLattices
namespace LR.ResidualHeckeModules.ResidualTaylorWilesLattices.Lat
end LR.ResidualHeckeModules.ResidualTaylorWilesLattices.Lat
end AutomorphyLifting.E
end
section
set_option linter.unusedSectionVars false
namespace AutomorphyLifting.E
section
open scoped Matrix Classical NumberField
open IsDedekindDomain IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing
namespace LR.ResidualHeckeModules
open _root_.TameTaylorWilesSystems _root_.TameTaylorWilesSystems.TaylorWilesLevels
noncomputable section
structure Ctx : Type 1 where
  l : ℕ
  [fct : Fact l.Prime]
  a : ℕ
  E : Cf l
  F : Fld
  L : Fld
  [nf : NumberField L]
  T : Finset (Ideal Zb)
  ρb : Rep a (kl l)
  Γ : Type
  [grp : Group Γ]
  U : Subgroup Γ
  Δ : Subgroup Γ
  D : Fac F L T a Γ U
  ι : Type
  [fin : Fintype ι]
  [deq : DecidableEq ι]
  κ : Type
  [finiteIndexType₃ : Finite κ]
  τ : κ → Γ → Matrix ι ι (OE E)
  𝒜 : ∀ k, Aut D Δ E (τ k)
  S : κ → Ideal Zb → Rep a (Ol l) → Prop
  res : RankTwoModularityLifting.LI.Res F L T E ρb
  eig : ∀ g ∈ Gal L, ∀ α, (ρb g).val.charpoly.IsRoot α → α ∈ (rs E).range
  card : 2 ^ a < Nat.card (rs E).range
  cong : ∀ k k', ∀ u ∈ U, ∀ i j, τ k u i j - τ k' u i j ∈ maximalIdeal (OE E)
  hS : ∀ k x Q b χ, Adm F T Q b χ → (𝒜 k).OccursAtLevel Q b χ x → ∀ σ ∈ Lifts (Gal L) ρb,
    AutomorphyLiftingStatement.Iso (Gal L) (gen σ) (gen ((𝒜 k).r x)) → ∀ P ∈ T, S k P σ
  ex : ∃ k x, (𝒜 k).OccursAtLevel ∅ 0 1 x ∧ HasSameResidualTraces L ρb ((𝒜 k).r x)
  residualFormsBaseChange : TameTaylorWilesSystems.T.FormsFiniteFreeBaseChange
  locBC : TameTaylorWilesSystems.T.LocalisationIdempotentBaseChange
  finIdx : TameTaylorWilesSystems.T.FinIdx
  h1 : TameTaylorWilesSystems.T.H1
  h2 : TameTaylorWilesSystems.T.H2
  tw : TameTaylorWilesSystems.T.TaylorWilesLevelResidual
  rc : TameTaylorWilesSystems.T.LocalReciprocityProperties
  hmext : PolarisedDeformation.D.HeckeOperatorsExtend
  splitDense : SplitDense
  lift : Lift
  jointTri : JointTri
  hkS : HkS
  hkC : HkC
  gRloc : GroupRingCompleteLocal
  commonEig : CommonEig
  nilRed : NilRed
  hyp : Hyp
  tameLog : TameLog
  tw0unr : TaylorWilesUnramified
  tw0ram : TaylorWilesRamified
  irrGen : IrrGen
  galConj : GalConj
attribute [instance] Ctx.fct Ctx.nf Ctx.grp Ctx.fin Ctx.deq Ctx.finiteIndexType₃
namespace Ctx
open _root_.TameTaylorWilesSystems.TaylorWilesLevels.Ctx
variable (c : Ctx)
def unif (w : Pl c.L) : (Fv w)ˣ :=
  Units.mk0 (Classical.choose (exists_unif (E := c.L) w)) (by
    intro h; have := Classical.choose_spec (exists_unif (E := c.L) w); rw [h] at this; simp at this; exact WithZero.zero_ne_coe this)
lemma unif_spec (w : Pl c.L) : Unif (c.unif w) := Classical.choose_spec (exists_unif (E := c.L) w)
def J0 : Type := {j : Pl c.L × Ideal Zb × G // Gd c.F c.T j.1 ∧ Ov j.1 j.2.1 ∧ IsFrob c.L j.2.1 j.2.2}
def UnramifiedHeckeOperator₂ (A : Type) [CommRing A] (w : Pl c.L) : Module.End A (c.Γ → c.ι → A) :=
  hkR (c.D.tr w A c.ι) (Kx w c.a) (Kx w c.a) 1 (diagonalPowerOnSet (c.unif w) (firstS c.a 1))
end Ctx
end
end LR.ResidualHeckeModules
end
section
open scoped Matrix Classical NumberField
open IsDedekindDomain IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing
namespace LR.ResidualHeckeModules
open _root_.TameTaylorWilesSystems _root_.TameTaylorWilesSystems.TaylorWilesLevels
noncomputable section
namespace Ctx
open _root_.TameTaylorWilesSystems.TaylorWilesLevels.Ctx
variable (c : Ctx)
theorem exists_basis_forms_baseChange₂ (k : c.κ) : ∃ (d : ℕ) (b : Fin d → c.Γ → c.ι → OE c.E), ∀ (A' : Type) [CommRing A']
    (φ : OE c.E →+* A'), LinearIndependent A' (fun i => pf φ (b i)) ∧
      Submodule.span A' (Set.range fun i => pf φ (b i)) = AlgebraicForms₃ c.Δ c.U fun g => (c.τ k g).map φ := c.residualFormsBaseChange c.Γ (OE c.E) c.ι c.Δ c.U (c.τ k) (c.𝒜 k).rep (c.𝒜 k).small
def D0 (k : c.κ) : ℕ := Classical.choose (c.exists_basis_forms_baseChange₂ k)
def b0 (k : c.κ) : Fin (c.D0 k) → c.Γ → c.ι → OE c.E := Classical.choose (Classical.choose_spec (c.exists_basis_forms_baseChange₂ k))
lemma b0_spec (k : c.κ) (A' : Type) [CommRing A'] (φ : OE c.E →+* A') :
    LinearIndependent A' (fun i => pf φ (c.b0 k i)) ∧
      Submodule.span A' (Set.range fun i => pf φ (c.b0 k i)) = AlgebraicForms₃ c.Δ c.U fun g => (c.τ k g).map φ :=
  Classical.choose_spec (Classical.choose_spec (c.exists_basis_forms_baseChange₂ k)) A' φ
lemma unramifiedHeckeOperator_mem_forms (k : c.κ) (A' : Type) [CommRing A'] (φ : OE c.E →+* A') {w : Pl c.L} (hw : Gd c.F c.T w)
    (f : c.Γ → c.ι → A') (hf : f ∈ AlgebraicForms₃ c.Δ c.U fun g => (c.τ k g).map φ) :
    c.UnramifiedHeckeOperator₂ A' w f ∈ AlgebraicForms₃ c.Δ c.U fun g => (c.τ k g).map φ := by
  have hadm : Adm c.F c.T (∅ : Finset (Pl c.L)) 0 (1 : ∀ w : Pl c.L, Fin c.a → Fv w → A') :=
    ⟨fun w h => absurd h (Finset.notMem_empty w), fun w h => absurd h (Finset.notMem_empty w)⟩
  have := c.hkS c.a c.F c.L c.T c.Γ c.U c.Δ c.D c.ι A' (fun g => (c.τ k g).map φ) ∅ 0 1 w (Kx w c.a) 1
    (diagonalPowerOnSet (c.unif w) (firstS c.a 1)) c.finIdx (repOn_map (c.𝒜 k).rep φ)
    (fun w hw g h => by simp only [(c.𝒜 k).inv w hw g h]) hadm hw (fun w' h => absurd h (Finset.notMem_empty w'))
    (fun h => absurd h (Finset.notMem_empty w)) (fun _ => ⟨rfl, rfl⟩) (fun _ _ _ => rfl) f
  rw [S_empty] at this
  exact this hf
end Ctx
end
end LR.ResidualHeckeModules
end
section
open scoped Matrix Classical NumberField
open IsDedekindDomain IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing
namespace LR.ResidualHeckeModules
open _root_.TameTaylorWilesSystems _root_.TameTaylorWilesSystems.TaylorWilesLevels
noncomputable section
namespace Ctx
open _root_.TameTaylorWilesSystems.TaylorWilesLevels.Ctx
variable (c : Ctx)
def T0 (k : c.κ) (j : c.J0) : Matrix (Fin (c.D0 k)) (Fin (c.D0 k)) (OE c.E) :=
  mat (c.b0 k) (c.UnramifiedHeckeOperator₂ (OE c.E) j.1.1)
lemma b0_mem (k : c.κ) (A' : Type) [CommRing A'] (φ : OE c.E →+* A') (i : Fin (c.D0 k)) :
    pf φ (c.b0 k i) ∈ AlgebraicForms₃ c.Δ c.U fun g => (c.τ k g).map φ := by
  rw [← (c.b0_spec k A' φ).2]; exact Submodule.subset_span ⟨i, rfl⟩
lemma unramifiedHeckeOperator_basis_mem_span (k : c.κ) (A' : Type) [CommRing A'] (φ : OE c.E →+* A') {w : Pl c.L} (hw : Gd c.F c.T w)
    (i : Fin (c.D0 k)) : c.UnramifiedHeckeOperator₂ A' w (pf φ (c.b0 k i)) ∈
      Submodule.span A' (Set.range fun i => pf φ (c.b0 k i)) := by
  rw [(c.b0_spec k A' φ).2]; exact c.unramifiedHeckeOperator_mem_forms k A' φ hw _ (c.b0_mem k A' φ i)
lemma T0_map (k : c.κ) (j : c.J0) (A' : Type) [CommRing A'] (φ : OE c.E →+* A') :
    (c.T0 k j).map φ = mat (fun i => pf φ (c.b0 k i)) (c.UnramifiedHeckeOperator₂ A' j.1.1) := by
  have hb := (c.b0_spec k (OE c.E) (RingHom.id _)).1
  refine (mat_map φ ⟨⟨pf φ, by ext; simp [pf]⟩, by intros; ext; simp [pf]⟩ (fun _ _ => by ext; simp [pf]) (c.b0 k) (c.b0_spec k A' φ).1
    (c.UnramifiedHeckeOperator₂ (OE c.E) j.1.1) (c.UnramifiedHeckeOperator₂ A' j.1.1) (fun i => c.unramifiedHeckeOperator_basis_mem_span k (OE c.E) (RingHom.id _) j.2.1 i) ?_).symm
  intro i
  have := changeCoeff_doubleCoset_hecke c.D c.ι (OE c.E) A' j.1.1 _ 1 (diagonalPowerOnSet (c.unif j.1.1) (firstS c.a 1)) φ c.finIdx (.inl rfl) (c.b0 k i)
  simp only [Pi.one_apply, map_one] at this
  exact this.symm
def P0 (k : c.κ) (x : (c.𝒜 k).X) : Submodule (Ql c.l) (c.Γ → c.ι → Ql c.l) :=
  (c.𝒜 k).V x ⊓ c.D.S c.Δ (fun g => (c.τ k g).map (↑)) ∅ 0 1
lemma admissible_empty_one (A : Type) [CommRing A] : Adm c.F c.T (∅ : Finset (Pl c.L)) 0 (1 : ∀ w : Pl c.L, Fin c.a → Fv w → A) :=
  ⟨fun w h => absurd h (Finset.notMem_empty w), fun w h => absurd h (Finset.notMem_empty w)⟩
lemma rationalForms_le_iSup_piece (k : c.κ) : (AlgebraicForms₃ c.Δ c.U fun g => (c.τ k g).map (io c.E)) ≤ ⨆ x, c.P0 k x := by
  intro f hf
  have := (c.𝒜 k).span ∅ 0 1 (c.admissible_empty_one _)
  exact this (by rw [S_empty]; exact hf)
lemma P0_eig (k : c.κ) (x : (c.𝒜 k).X) (j : c.J0) :
    ∀ f ∈ c.P0 k x, c.UnramifiedHeckeOperator₂ (Ql c.l) j.1.1 f = (gen ((c.𝒜 k).r x) j.1.2.2⁻¹).val.trace • f := fun f hf =>
  CgE.eig c.D (c.𝒜 k) (c.admissible_empty_one _) x j.2.1 (fun w h => absurd h (Finset.notMem_empty w)) j.2.2.1
    (c.unif_spec j.1.1) j.2.2.2 hf
lemma T0_comm (k : c.κ) (j j' : c.J0) : c.T0 k j * c.T0 k j' = c.T0 k j' * c.T0 k j := by
  apply Matrix.map_injective (f := io c.E) Subtype.val_injective
  simp only
  rw [Matrix.map_mul, Matrix.map_mul, c.T0_map, c.T0_map]
  have hb := (c.b0_spec k (Ql c.l) (io c.E)).1
  have sp := fun (w : Pl c.L) (hw : Gd c.F c.T w) i => c.unramifiedHeckeOperator_basis_mem_span k (Ql c.l) (io c.E) hw i
  rw [← mat_mul _ hb _ _ (sp _ j.2.1) (sp _ j'.2.1), ← mat_mul _ hb _ _ (sp _ j'.2.1) (sp _ j.2.1)]
  refine mat_congr _ hb _ _ (fun i => ?_) (fun i => ?_)
  · rw [(c.b0_spec k (Ql c.l) (io c.E)).2]
    exact c.unramifiedHeckeOperator_mem_forms k (Ql c.l) (io c.E) j'.2.1 _ (c.unramifiedHeckeOperator_mem_forms k (Ql c.l) (io c.E) j.2.1 _ (c.b0_mem k _ _ i))
  · exact comm_of_pieces (c.P0 k) _ _ (fun x => ⟨_, c.P0_eig k x j⟩) (fun x => ⟨_, c.P0_eig k x j'⟩) _
      (c.rationalForms_le_iSup_piece k (c.b0_mem k _ _ i))
end Ctx
end
end LR.ResidualHeckeModules
end
section
open scoped Matrix Classical NumberField
open IsDedekindDomain IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing
namespace LR.ResidualHeckeModules
open _root_.TameTaylorWilesSystems _root_.TameTaylorWilesSystems.TaylorWilesLevels
noncomputable section
namespace Ctx
open _root_.TameTaylorWilesSystems.TaylorWilesLevels.Ctx
variable (c : Ctx)
lemma frob_gal (j : c.J0) : j.1.2.2 ∈ Gal c.L := j.2.2.2.1
lemma tr_mem (g : G) (hg : g ∈ Gal c.L) : (c.ρb g).val.trace ∈ (rs c.E).range :=
  Subring.sum_mem _ fun i _ => c.res.ovr.2.2 g hg i i
def a0 (j : c.J0) : OE c.E :=
  Classical.choose (c.tr_mem j.1.2.2⁻¹ (inv_mem (c.frob_gal j)))
lemma a0_spec (j : c.J0) : rs c.E (c.a0 j) = (c.ρb j.1.2.2⁻¹).val.trace :=
  Classical.choose_spec (c.tr_mem j.1.2.2⁻¹ (inv_mem (c.frob_gal j)))
theorem e0_ex (k : c.κ) : ∃ e ∈ Algebra.adjoin (OE c.E) (Set.range (c.T0 k)), e * e = e ∧
    ∀ (A' : Type) [CommRing A'] [IsLocalRing A'] (φ : OE c.E →+* A'), IsCompleteNoetherianLocal₇ A' → IsLocalHom φ →
      Loc (maximalIdeal A') (fun j => Matrix.toLin' ((c.T0 k j).map φ)) (fun j => φ (c.a0 j)) ⊤ =
        LinearMap.range (Matrix.toLin' (e.map φ)) := c.locBC (OE c.E) (c.D0 k) c.J0 (c.T0 k) c.a0 (completeLocal_integers c.E c.res.fd)
  (fun i j => c.T0_comm k i j)
def e0 (k : c.κ) : Matrix (Fin (c.D0 k)) (Fin (c.D0 k)) (OE c.E) := Classical.choose (c.e0_ex k)
lemma e0_adj (k : c.κ) : c.e0 k ∈ Algebra.adjoin (OE c.E) (Set.range (c.T0 k)) :=
  (Classical.choose_spec (c.e0_ex k)).1
lemma e0_idem (k : c.κ) : c.e0 k * c.e0 k = c.e0 k := (Classical.choose_spec (c.e0_ex k)).2.1
lemma e0_loc (k : c.κ) (A' : Type) [CommRing A'] [IsLocalRing A'] (φ : OE c.E →+* A') (h1 : IsCompleteNoetherianLocal₇ A')
    (h2 : IsLocalHom φ) : Loc (maximalIdeal A') (fun j => Matrix.toLin' ((c.T0 k j).map φ))
      (fun j => φ (c.a0 j)) ⊤ = LinearMap.range (Matrix.toLin' ((c.e0 k).map φ)) :=
  (Classical.choose_spec (c.e0_ex k)).2.2 A' φ h1 h2
lemma e0_comm (k : c.κ) (j : c.J0) : c.e0 k * c.T0 k j = c.T0 k j * c.e0 k :=
  (Algebra.commute_of_mem_adjoin_of_forall_mem_commute (c.e0_adj k)
    (by rintro _ ⟨j', rfl⟩; exact c.T0_comm k j j')).symm.eq
end Ctx
end
end LR.ResidualHeckeModules
end
section
open scoped Matrix Classical NumberField
open IsDedekindDomain IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing
namespace LR.ResidualHeckeModules
open _root_.TameTaylorWilesSystems _root_.TameTaylorWilesSystems.TaylorWilesLevels
noncomputable section
namespace Ctx
open _root_.TameTaylorWilesSystems.TaylorWilesLevels.Ctx
variable (c : Ctx)
theorem exists_idempotent_factorisation (k : c.κ) : ∃ (d : ℕ) (C : Matrix (Fin (c.D0 k)) (Fin d) (OE c.E))
    (R : Matrix (Fin d) (Fin (c.D0 k)) (OE c.E)), R * C = 1 ∧ C * R = c.e0 k := free_idem (c.e0 k) (c.e0_idem k)
def d0 (k : c.κ) : ℕ := Classical.choose (c.exists_idempotent_factorisation k)
def C0 (k : c.κ) : Matrix (Fin (c.D0 k)) (Fin (c.d0 k)) (OE c.E) :=
  Classical.choose (Classical.choose_spec (c.exists_idempotent_factorisation k))
def R0 (k : c.κ) : Matrix (Fin (c.d0 k)) (Fin (c.D0 k)) (OE c.E) :=
  Classical.choose (Classical.choose_spec (Classical.choose_spec (c.exists_idempotent_factorisation k)))
lemma proj_mul_incl_eq_one (k : c.κ) : c.R0 k * c.C0 k = 1 :=
  (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (c.exists_idempotent_factorisation k)))).1
lemma incl_mul_proj_eq_idempotent (k : c.κ) : c.C0 k * c.R0 k = c.e0 k :=
  (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (c.exists_idempotent_factorisation k)))).2
abbrev kE : Type := ResidueField (OE c.E)
abbrev rE : OE c.E →+* c.kE := residue (OE c.E)
def FmE (k : c.κ) : Submodule c.kE (c.Γ → c.ι → c.kE) := AlgebraicForms₃ c.Δ c.U fun g => (c.τ k g).map c.rE
lemma residualForms_eq₂ (k k' : c.κ) : c.FmE k = c.FmE k' := by
  have e : ∀ u ∈ c.U, (c.τ k u).map c.rE = (c.τ k' u).map c.rE := fun u hu => by
    ext i j
    simp only [Matrix.map_apply]
    rw [← sub_eq_zero, ← map_sub, residue_eq_zero_iff]
    exact c.cong k k' u hu i j
  ext f
  simp only [FmE, AlgebraicForms₃, Submodule.mem_mk, AddSubmonoid.mem_mk, AddSubsemigroup.mem_mk, Set.mem_setOf_eq]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨h1, fun u hu x => by rw [← e u hu]; exact h2 u hu x⟩
  · rintro ⟨h1, h2⟩; exact ⟨h1, fun u hu x => by rw [e u hu]; exact h2 u hu x⟩
end Ctx
end
end LR.ResidualHeckeModules
end
end AutomorphyLifting.E
end
section
set_option linter.unusedSectionVars false
namespace AutomorphyLifting.E
section
open scoped Matrix Classical NumberField
open IsDedekindDomain IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing
namespace LR.ResidualHeckeModules
open _root_.TameTaylorWilesSystems _root_.TameTaylorWilesSystems.TaylorWilesLevels
noncomputable section
namespace Ctx
open _root_.TameTaylorWilesSystems.TaylorWilesLevels.Ctx
variable (c : Ctx)
def LocalisedFormsOverResidueField (k : c.κ) : Submodule c.kE (c.Γ → c.ι → c.kE) :=
  c.FmE k ⊓ ⨅ j : c.J0, (c.UnramifiedHeckeOperator₂ c.kE j.1.1).maxGenEigenspace (c.rE (c.a0 j))
lemma LE_eq (k k' : c.κ) : c.LocalisedFormsOverResidueField k = c.LocalisedFormsOverResidueField k' := by simp only [LocalisedFormsOverResidueField, c.residualForms_eq₂ k k']
lemma mem_LE (k : c.κ) (f : c.Γ → c.ι → c.kE) :
    f ∈ c.LocalisedFormsOverResidueField k ↔ f ∈ Loc (maximalIdeal c.kE) (fun j : c.J0 => c.UnramifiedHeckeOperator₂ c.kE j.1.1) (fun j => c.rE (c.a0 j))
      (c.FmE k) := by
  rw [loc_field]
  simp only [LocalisedFormsOverResidueField, Submodule.mem_inf, Submodule.mem_iInf, Module.End.mem_maxGenEigenspace]
lemma LE_map (k : c.κ) : c.LocalisedFormsOverResidueField k = Submodule.map (cb fun i => pf c.rE (c.b0 k i))
    (LinearMap.range (Matrix.toLin' ((c.C0 k).map c.rE))) := by
  have hb := (c.b0_spec k c.kE c.rE).1
  have hsp := (c.b0_spec k c.kE c.rE).2
  have hloc := c.e0_loc k c.kE c.rE (cl_field _) inferInstance
  rw [range_idempotent_map_eq_range_factor (c.proj_mul_incl_eq_one k) (c.incl_mul_proj_eq_idempotent k)] at hloc
  ext f
  constructor
  · intro hf
    have hS : f ∈ c.FmE k := (c.mem_LE k f).1 hf |>.1
    rw [FmE, ← hsp, ← range_basisCombination] at hS
    obtain ⟨x, rfl⟩ := hS
    refine ⟨x, ?_, rfl⟩
    rw [← hloc]
    have := (basisCombination_mem_localization_iff (maximalIdeal c.kE) _ hb (fun j : c.J0 => c.UnramifiedHeckeOperator₂ c.kE j.1.1) (fun j => c.rE (c.a0 j))
      (fun j i => c.unramifiedHeckeOperator_basis_mem_span k c.kE c.rE j.2.1 i) x).1 (by rw [hsp]; exact (c.mem_LE k _).1 hf)
    simpa only [c.T0_map] using this
  · rintro ⟨x, hx, rfl⟩
    rw [← hloc] at hx
    rw [c.mem_LE k, FmE, ← hsp]
    refine (basisCombination_mem_localization_iff (maximalIdeal c.kE) _ hb (fun j : c.J0 => c.UnramifiedHeckeOperator₂ c.kE j.1.1) (fun j => c.rE (c.a0 j))
      (fun j i => c.unramifiedHeckeOperator_basis_mem_span k c.kE c.rE j.2.1 i) x).2 ?_
    simpa only [c.T0_map] using hx
lemma finrank_LE (k : c.κ) : Module.finrank c.kE (c.LocalisedFormsOverResidueField k) = c.d0 k := by
  have hb := (c.b0_spec k c.kE c.rE).1
  rw [c.LE_map k, ← LinearMap.range_comp]
  have inj : Function.Injective ((cb fun i => pf c.rE (c.b0 k i)) ∘ₗ Matrix.toLin' ((c.C0 k).map c.rE)) :=
    fun x y h => inj_C (c.proj_mul_incl_eq_one k) c.rE (cb_injective_of_linearIndependent _ hb h)
  rw [LinearMap.finrank_range_of_inj inj]
  simp
end Ctx
end
end LR.ResidualHeckeModules
end
section
open scoped Matrix Classical NumberField
open IsDedekindDomain IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing
namespace LR.ResidualHeckeModules
open _root_.TameTaylorWilesSystems _root_.TameTaylorWilesSystems.TaylorWilesLevels
noncomputable section
namespace Ctx
open _root_.TameTaylorWilesSystems.TaylorWilesLevels.Ctx
variable (c : Ctx)
def k₀ : c.κ := Classical.choose c.ex
def dd : ℕ := c.d0 c.k₀
instance fdLE (k : c.κ) : FiniteDimensional c.kE (c.LocalisedFormsOverResidueField k) := by
  rw [c.LE_map k]; infer_instance
lemma d0_eq (k : c.κ) : c.d0 k = c.dd := by
  rw [dd, ← c.finrank_LE, ← c.finrank_LE, c.LE_eq]
def γB : Module.Basis (Fin c.dd) c.kE (c.LocalisedFormsOverResidueField c.k₀) :=
  Module.finBasisOfFinrankEq c.kE (c.LocalisedFormsOverResidueField c.k₀) (c.finrank_LE c.k₀)
def γ (i : Fin c.dd) : c.Γ → c.ι → c.kE := c.γB i
lemma residualBasis_linearIndependent : LinearIndependent c.kE c.γ :=
  c.γB.linearIndependent.map' (c.LocalisedFormsOverResidueField c.k₀).subtype (Submodule.ker_subtype _)
lemma γ_mem (k : c.κ) (i : Fin c.dd) : c.γ i ∈ c.LocalisedFormsOverResidueField k := by rw [c.LE_eq k c.k₀]; exact (c.γB i).2
lemma z_ex (k : c.κ) (i : Fin c.dd) : ∃ z : Fin (c.d0 k) → c.kE,
    cb (fun m => pf c.rE (c.b0 k m)) ((c.C0 k).map c.rE *ᵥ z) = c.γ i := by
  have := c.γ_mem k i
  rw [c.LE_map k] at this
  obtain ⟨_, ⟨z, rfl⟩, h⟩ := this
  exact ⟨z, h⟩
def zl (k : c.κ) (i : Fin c.dd) (m : Fin (c.d0 k)) : OE c.E :=
  Classical.choose (residue_surjective (Classical.choose (c.z_ex k i) m))
lemma residue_basisLift_eq_choose₂ (k : c.κ) (i : Fin c.dd) : (fun m => c.rE (c.zl k i m)) = Classical.choose (c.z_ex k i) :=
  funext fun m => Classical.choose_spec (residue_surjective (Classical.choose (c.z_ex k i) m))
def C0' (k : c.κ) : Matrix (Fin (c.D0 k)) (Fin c.dd) (OE c.E) := c.C0 k * Matrix.of fun m i => c.zl k i m
lemma baseIdempotent_mul_basisMatrix₂ (k : c.κ) : c.e0 k * c.C0' k = c.C0' k := by
  rw [C0', ← c.incl_mul_proj_eq_idempotent k, Matrix.mul_assoc, ← Matrix.mul_assoc (c.R0 k), c.proj_mul_incl_eq_one k, Matrix.one_mul]
lemma basisComb_incl_mulVec (k : c.κ) (v : Fin c.dd → c.kE) :
    cb (fun m => pf c.rE (c.b0 k m)) ((c.C0' k).map c.rE *ᵥ v) = cb c.γ v := by
  have hz : ∀ i, cb (fun m => pf c.rE (c.b0 k m)) ((c.C0 k).map c.rE *ᵥ fun m => c.rE (c.zl k i m)) = c.γ i :=
    fun i => by rw [c.residue_basisLift_eq_choose₂]; exact Classical.choose_spec (c.z_ex k i)
  rw [C0', Matrix.map_mul, ← Matrix.mulVec_mulVec]
  have : (Matrix.of fun m i => c.zl k i m).map c.rE *ᵥ v = ∑ i, v i • fun m => c.rE (c.zl k i m) := by
    ext m; simp [Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]
  rw [this, Matrix.mulVec_sum, map_sum, basisCombination_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.mulVec_smul, map_smul, hz]
lemma C0'_inj (k : c.κ) : Function.Injective (Matrix.toLin' ((c.C0' k).map c.rE)) := by
  intro v w h
  simp only [Matrix.toLin'_apply] at h
  have := congr_arg (cb fun m => pf c.rE (c.b0 k m)) h
  rw [c.basisComb_incl_mulVec, c.basisComb_incl_mulVec] at this
  exact cb_injective_of_linearIndependent _ c.residualBasis_linearIndependent this
theorem exists_leftInverse_basisMatrix_mul_eq_idempotent₂ (k : c.κ) : ∃ R' : Matrix (Fin c.dd) (Fin (c.D0 k)) (OE c.E), R' * c.C0' k = 1 ∧
    c.C0' k * R' = c.e0 k :=
  rebase (c.e0 k) (c.C0 k) (c.R0 k) (c.proj_mul_incl_eq_one k) (c.incl_mul_proj_eq_idempotent k) (c.C0' k) (c.baseIdempotent_mul_basisMatrix₂ k) (c.d0_eq k).symm (c.C0'_inj k)
def R0' (k : c.κ) : Matrix (Fin c.dd) (Fin (c.D0 k)) (OE c.E) := Classical.choose (c.exists_leftInverse_basisMatrix_mul_eq_idempotent₂ k)
lemma latticeProj_mul_latticeIncl_eq_one (k : c.κ) : c.R0' k * c.C0' k = 1 := (Classical.choose_spec (c.exists_leftInverse_basisMatrix_mul_eq_idempotent₂ k)).1
lemma latticeIncl_mul_latticeProj_eq_idempotent (k : c.κ) : c.C0' k * c.R0' k = c.e0 k := (Classical.choose_spec (c.exists_leftInverse_basisMatrix_mul_eq_idempotent₂ k)).2
def HeckeMatrixOnLocalisation (k : c.κ) (j : c.J0) : Matrix (Fin c.dd) (Fin c.dd) (OE c.E) := c.R0' k * c.T0 k j * c.C0' k
lemma incl_mul_heckeMatrix (k : c.κ) (j : c.J0) : c.C0' k * c.HeckeMatrixOnLocalisation k j = c.T0 k j * c.C0' k := by
  rw [HeckeMatrixOnLocalisation, ← Matrix.mul_assoc, ← Matrix.mul_assoc, c.latticeIncl_mul_latticeProj_eq_idempotent k, c.e0_comm k j, Matrix.mul_assoc, c.baseIdempotent_mul_basisMatrix₂ k]
end Ctx
end
end LR.ResidualHeckeModules
end
section
open scoped Matrix Classical NumberField TensorProduct
open IsDedekindDomain IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing
namespace LR.ResidualHeckeModules
open _root_.TameTaylorWilesSystems _root_.TameTaylorWilesSystems.TaylorWilesLevels
noncomputable section
namespace Ctx
open _root_.TameTaylorWilesSystems.TaylorWilesLevels.Ctx
variable (c : Ctx)
def j0 (k : c.κ) : (Fin c.dd → OE c.E) →ₗ[OE c.E] (Fin (c.D0 k) → Ql c.l) where
  toFun y := (c.C0' k).map (io c.E) *ᵥ fun i => (y i : Ql c.l)
  map_add' y y' := by
    rw [← Matrix.mulVec_add]; rfl
  map_smul' o y := by
    ext r
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, RingHom.id_apply]
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_eq_mul, Algebra.smul_def]
    show _ = (o : Ql c.l) * _
    push_cast; ring
lemma baseChange_embedding_eq_basisMatrix_mulVec₂ (k : c.κ) (w : Ql c.l ⊗[OE c.E] (Fin c.dd → OE c.E)) :
    jQ (c.j0 k) w = (c.C0' k).map (io c.E) *ᵥ TensorProduct.piScalarRight (OE c.E) (Ql c.l) (Ql c.l) (Fin c.dd) w := by
  induction w using TensorProduct.induction_on with
  | zero => simp
  | tmul s y =>
    rw [LinearMap.liftBaseChange_tmul, TensorProduct.piScalarRight_apply]
    show s • ((c.C0' k).map (io c.E) *ᵥ fun i => (y i : Ql c.l)) = _
    rw [← Matrix.mulVec_smul]
    congr 1
    ext i
    simp only [Pi.smul_apply, smul_eq_mul, TensorProduct.piScalarRightHom_tmul]
    rw [Algebra.smul_def, mul_comm]; rfl
  | add x y hx hy => rw [map_add, map_add, hx, hy, Matrix.mulVec_add]
end Ctx
end
end LR.ResidualHeckeModules
end
section
open scoped Matrix Classical NumberField
open IsDedekindDomain IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing
namespace LR.ResidualHeckeModules
open _root_.TameTaylorWilesSystems _root_.TameTaylorWilesSystems.TaylorWilesLevels
noncomputable section
namespace Ctx
open _root_.TameTaylorWilesSystems.TaylorWilesLevels.Ctx
variable (c : Ctx)
lemma residualRep_irreducible₃ : Irr (Gal c.L) c.ρb := fun V hV =>
  c.res.irr V fun h hh v hv => hV h hh.1 v hv
lemma apos : 0 < c.a := c.res.pos
lemma lift_of_cg (r : Rep c.a (Ol c.l)) (hr : IsRep (Gal c.L) r) (hc : HasSameResidualTraces c.L c.ρb r) :
    ∃ X : GL (Fin c.a) (Ol c.l), cj X r ∈ Lifts (Gal c.L) c.ρb :=
  c.lift c.l c.a (Gal c.L) c.ρb r c.apos c.res.ovr.1 c.residualRep_irreducible₃ hr hc
lemma exists_lift : ∃ σ : Rep c.a (Ol c.l), σ ∈ Lifts (Gal c.L) c.ρb := by
  obtain ⟨k, x, -, hx⟩ := c.ex
  obtain ⟨X, hX⟩ := c.lift_of_cg _ ((c.𝒜 k).cont x) hx
  exact ⟨_, hX⟩
lemma cg_of_close (r : Rep c.a (Ol c.l)) (hr : IsRep (Gal c.L) r) (Q : Finset (Pl c.L))
    (h : ∀ (w : Pl c.L) (P : Ideal Zb) (φ : G), Gd c.F c.T w → Ov w P → (∀ w' ∈ Q, Apart c.F w w') →
      IsFrob c.L P φ → (red r φ⁻¹).val.trace = (c.ρb φ⁻¹).val.trace) : HasSameResidualTraces c.L c.ρb r := by
  obtain ⟨σ, hσ⟩ := c.exists_lift
  by_contra hn
  have hn' : ¬ HasSameResidualTraces c.L (red σ) r := fun hc => hn fun g hg => by rw [hc g hg, hσ.2 g hg]
  obtain ⟨w, P, φ, hw, hP, hap, hφ, hne⟩ := ReducedTraces.frob_sep c.splitDense c.res.cm hσ.1 hr Q hn'
  apply hne
  rw [h w P φ hw hP hap hφ, hσ.2 _ (inv_mem hφ.1)]
end Ctx
end
end LR.ResidualHeckeModules
end
section
open scoped Matrix Classical NumberField TensorProduct
open IsDedekindDomain IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing
namespace LR.ResidualHeckeModules
open _root_.TameTaylorWilesSystems _root_.TameTaylorWilesSystems.TaylorWilesLevels
noncomputable section
namespace Ctx
open _root_.TameTaylorWilesSystems.TaylorWilesLevels.Ctx
variable (c : Ctx)
def cbQ (k : c.κ) : (Fin (c.D0 k) → Ql c.l) →ₗ[Ql c.l] (c.Γ → c.ι → Ql c.l) :=
  cb fun i => pf (io c.E) (c.b0 k i)
lemma rationalCombination_injective₂ (k : c.κ) : Function.Injective (c.cbQ k) := cb_injective_of_linearIndependent _ (c.b0_spec k _ (io c.E)).1
lemma range_rationalCombination_eq_forms₂ (k : c.κ) : LinearMap.range (c.cbQ k) = AlgebraicForms₃ c.Δ c.U fun g => (c.τ k g).map (io c.E) :=
  (range_basisCombination _).trans (c.b0_spec k _ (io c.E)).2
lemma P0_le (k : c.κ) (x : (c.𝒜 k).X) : c.P0 k x ≤ LinearMap.range (c.cbQ k) := by
  rw [c.range_rationalCombination_eq_forms₂]
  intro f hf
  have := hf.2
  rw [S_empty] at this
  exact this
def CoordinatePiece (k : c.κ) (x : (c.𝒜 k).X) : Submodule (Ql c.l) (Fin (c.D0 k) → Ql c.l) := (c.P0 k x).comap (c.cbQ k)
def μ0 (k : c.κ) (x : (c.𝒜 k).X) (j : c.J0) : Ql c.l := (gen ((c.𝒜 k).r x) j.1.2.2⁻¹).val.trace
lemma heckeMatrix_mulVec_of_mem_coordinatePiece (k : c.κ) (x : (c.𝒜 k).X) : ∀ z ∈ c.CoordinatePiece k x, ∀ j,
    (c.T0 k j).map (io c.E) *ᵥ z = c.μ0 k x j • z := by
  intro z hz j
  apply c.rationalCombination_injective₂ k
  have h1 := mat_spec (fun i => pf (io c.E) (c.b0 k i)) (c.UnramifiedHeckeOperator₂ (Ql c.l) j.1.1)
    (fun i => c.unramifiedHeckeOperator_basis_mem_span k _ (io c.E) j.2.1 i) z
  rw [← c.T0_map] at h1
  rw [cbQ, h1, map_smul]
  exact c.P0_eig k x j _ hz
lemma exists_finset_top_le_iSup_coordinatePiece (k : c.κ) : ∃ s : Finset (c.𝒜 k).X, (⊤ : Submodule (Ql c.l) (Fin (c.D0 k) → Ql c.l)) ≤
    ⨆ x ∈ s, c.CoordinatePiece k x := by
  have hfg : (AlgebraicForms₃ c.Δ c.U fun g => (c.τ k g).map (io c.E)).FG := by
    rw [← c.range_rationalCombination_eq_forms₂, LinearMap.range_eq_map]
    exact (Module.Finite.fg_top (R := Ql c.l) (M := Fin (c.D0 k) → Ql c.l)).map _
  obtain ⟨s, hs⟩ := exists_finset_le _ hfg (c.P0 k) (c.rationalForms_le_iSup_piece k)
  refine ⟨s, fun z _ => comap_iSup_le _ (c.rationalCombination_injective₂ k) _ (c.P0_le k) s ?_⟩
  rw [Submodule.mem_comap]
  apply hs
  rw [← c.range_rationalCombination_eq_forms₂]; exact ⟨z, rfl⟩
def s0 (k : c.κ) : Finset (c.𝒜 k).X := Classical.choose (c.exists_finset_top_le_iSup_coordinatePiece k)
lemma s0_spec (k : c.κ) : (⊤ : Submodule (Ql c.l) (Fin (c.D0 k) → Ql c.l)) ≤ ⨆ x ∈ c.s0 k, c.CoordinatePiece k x :=
  Classical.choose_spec (c.exists_finset_top_le_iSup_coordinatePiece k)
lemma pieces0 (k : c.κ) :
    (∀ x, (∀ j, ‖c.μ0 k x j - (c.a0 j : Ql c.l)‖ < 1) → ∀ z ∈ c.CoordinatePiece k x, (c.e0 k).map (io c.E) *ᵥ z = z) ∧
    LinearMap.range (Matrix.toLin' ((c.e0 k).map (io c.E))) ≤
      ⨆ x ∈ (c.s0 k).filter (fun x => c.CoordinatePiece k x ≠ ⊥ ∧ ∀ j, ‖c.μ0 k x j - (c.a0 j : Ql c.l)‖ < 1), c.CoordinatePiece k x :=
  pieces_range c.E c.res.fd (c.T0 k) c.a0 (c.e0 k) (c.e0_adj k) (c.e0_idem k) (c.e0_loc k) (c.CoordinatePiece k) (c.μ0 k)
    (c.heckeMatrix_mulVec_of_mem_coordinatePiece k) (c.s0 k) (c.s0_spec k)
end Ctx
end
end LR.ResidualHeckeModules
end
end AutomorphyLifting.E
end
section
set_option linter.unusedSectionVars false
namespace AutomorphyLifting.E
section
open scoped Matrix Classical NumberField TensorProduct
open IsDedekindDomain IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing
namespace LR.ResidualHeckeModules
open _root_.TameTaylorWilesSystems _root_.TameTaylorWilesSystems.TaylorWilesLevels
noncomputable section
namespace Ctx
open _root_.TameTaylorWilesSystems.TaylorWilesLevels.Ctx
variable (c : Ctx)
def X0 (k : c.κ) : Type :=
  {x // x ∈ (c.s0 k).filter (fun x => c.CoordinatePiece k x ≠ ⊥ ∧ ∀ j, ‖c.μ0 k x j - (c.a0 j : Ql c.l)‖ < 1)}
instance (k : c.κ) : Finite (c.X0 k) := by unfold X0; infer_instance
lemma norm_eigenvalue_sub_lt_one_of_basePoint₂ (k : c.κ) (x : c.X0 k) : ∀ j, ‖c.μ0 k x.1 j - (c.a0 j : Ql c.l)‖ < 1 :=
  (Finset.mem_filter.1 x.2).2.2
lemma coordinatePiece_basePoint_ne_bot (k : c.κ) (x : c.X0 k) : c.CoordinatePiece k x.1 ≠ ⊥ := (Finset.mem_filter.1 x.2).2.1
lemma res_trace_of_close (r : Rep c.a (Ol c.l)) (j : c.J0)
    (h : ‖(gen r j.1.2.2⁻¹).val.trace - (c.a0 j : Ql c.l)‖ < 1) :
    (red r j.1.2.2⁻¹).val.trace = (c.ρb j.1.2.2⁻¹).val.trace := by
  rw [← c.a0_spec j, ReducedTraces.trace_red]
  have : ((c.a0 j : Ql c.l)) = ((⟨(c.a0 j : Ql c.l), (c.a0 j).2.2⟩ : Ol c.l) : Ql c.l) := rfl
  rw [ReducedTraces.trace_gen, this] at h
  exact (ReducedTraces.res_eq_iff _ _).2 h
lemma basePoint_congruent_residualRep₂ (k : c.κ) (x : c.X0 k) : HasSameResidualTraces c.L c.ρb ((c.𝒜 k).r x.1) :=
  c.cg_of_close _ ((c.𝒜 k).cont x.1) ∅ fun w P φ hw hP _ hφ =>
    c.res_trace_of_close _ ⟨(w, P, φ), hw, hP, hφ⟩ (c.norm_eigenvalue_sub_lt_one_of_basePoint₂ k x ⟨(w, P, φ), hw, hP, hφ⟩)
def LiftConjugator (k : c.κ) (x : c.X0 k) : GL (Fin c.a) (Ol c.l) :=
  Classical.choose (c.lift_of_cg _ ((c.𝒜 k).cont x.1) (c.basePoint_congruent_residualRep₂ k x))
def rr (k : c.κ) (x : c.X0 k) : Rep c.a (Ol c.l) := cj (c.LiftConjugator k x) ((c.𝒜 k).r x.1)
lemma basePointRep_mem_lifts₂ (k : c.κ) (x : c.X0 k) : c.rr k x ∈ Lifts (Gal c.L) c.ρb :=
  Classical.choose_spec (c.lift_of_cg _ ((c.𝒜 k).cont x.1) (c.basePoint_congruent_residualRep₂ k x))
def GeometricFrobeniusSet : Set G := {g | ∃ j : c.J0, g = j.1.2.2⁻¹}
lemma geometricFrobeniusSet_subset_gal : c.GeometricFrobeniusSet ⊆ Gal c.L := by
  rintro _ ⟨j, rfl⟩; exact inv_mem (c.frob_gal j)
lemma gal_subset_closure_geometricFrobeniusSet : (Gal c.L : Set G) ⊆ closure c.GeometricFrobeniusSet :=
  c.splitDense c.F c.L c.T ∅ (closure c.GeometricFrobeniusSet) c.res.cm isClosed_closure fun w P φ hw hP _ hφ =>
    subset_closure ⟨⟨(w, P, φ), hw, hP, hφ⟩, rfl⟩
def t00 (k : c.κ) (g : G) : Module.End (OE c.E) (Fin c.dd → OE c.E) :=
  if h : ∃ j : c.J0, g = j.1.2.2⁻¹ then Matrix.toLin' (c.HeckeMatrixOnLocalisation k (Classical.choose h)) else 0
def HeckeEndAtFrobenius (k : c.κ) (g : G) : Module.End (Ql c.l) (Fin (c.D0 k) → Ql c.l) :=
  if h : ∃ j : c.J0, g = j.1.2.2⁻¹ then Matrix.toLin' ((c.T0 k (Classical.choose h)).map (io c.E)) else 0
lemma baseChange_embedding_injective₂ (k : c.κ) : Function.Injective (jQ (c.j0 k)) := by
  intro w w' h
  rw [c.baseChange_embedding_eq_basisMatrix_mulVec₂, c.baseChange_embedding_eq_basisMatrix_mulVec₂] at h
  exact (TensorProduct.piScalarRight (OE c.E) (Ql c.l) (Ql c.l) (Fin c.dd)).injective
    (inj_C (c.latticeProj_mul_latticeIncl_eq_one k) (io c.E) h)
lemma range_baseChange_embedding_eq_range_basisMatrix₂ (k : c.κ) : LinearMap.range (jQ (c.j0 k)) = LinearMap.range (Matrix.toLin' ((c.C0' k).map (io c.E))) := by
  ext z
  constructor
  · rintro ⟨w, rfl⟩; rw [c.baseChange_embedding_eq_basisMatrix_mulVec₂]; exact ⟨_, rfl⟩
  · rintro ⟨v, rfl⟩
    refine ⟨(TensorProduct.piScalarRight (OE c.E) (Ql c.l) (Ql c.l) (Fin c.dd)).symm v, ?_⟩
    rw [c.baseChange_embedding_eq_basisMatrix_mulVec₂, LinearEquiv.apply_symm_apply, Matrix.toLin'_apply]
lemma coordinatePiece_le_range_embedding (k : c.κ) (x : c.X0 k) : c.CoordinatePiece k x.1 ≤ LinearMap.range (jQ (c.j0 k)) := by
  intro z hz
  rw [c.range_baseChange_embedding_eq_range_basisMatrix₂, ← range_idempotent_map_eq_range_factor (c.latticeProj_mul_latticeIncl_eq_one k) (c.latticeIncl_mul_latticeProj_eq_idempotent k)]
  refine ⟨z, ?_⟩
  rw [Matrix.toLin'_apply]
  exact (c.pieces0 k).1 x.1 (c.norm_eigenvalue_sub_lt_one_of_basePoint₂ k x) z hz
lemma range_embedding_le_iSup_coordinatePiece (k : c.κ) : LinearMap.range (jQ (c.j0 k)) ≤ ⨆ x : c.X0 k, c.CoordinatePiece k x.1 := by
  rw [c.range_baseChange_embedding_eq_range_basisMatrix₂, ← range_idempotent_map_eq_range_factor (c.latticeProj_mul_latticeIncl_eq_one k) (c.latticeIncl_mul_latticeProj_eq_idempotent k)]
  refine (c.pieces0 k).2.trans (iSup₂_le fun x hx => ?_)
  exact le_iSup (fun x : c.X0 k => c.CoordinatePiece k x.1) ⟨x, hx⟩
end Ctx
end
end LR.ResidualHeckeModules
end
section
open scoped Matrix Classical NumberField TensorProduct
open IsDedekindDomain IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing
namespace LR.ResidualHeckeModules
open _root_.TameTaylorWilesSystems _root_.TameTaylorWilesSystems.TaylorWilesLevels
noncomputable section
namespace Ctx
open _root_.TameTaylorWilesSystems.TaylorWilesLevels.Ctx
variable (c : Ctx)
lemma hc0 (k : c.κ) : ∀ g ∈ c.GeometricFrobeniusSet, ∀ m, c.j0 k (c.t00 k g m) = c.HeckeEndAtFrobenius k g (c.j0 k m) := by
  rintro g hg m
  have h : ∃ j : c.J0, g = j.1.2.2⁻¹ := hg
  simp only [t00, HeckeEndAtFrobenius, dif_pos h, Matrix.toLin'_apply, j0, LinearMap.coe_mk, AddHom.coe_mk]
  have e1 : (fun i => ((c.HeckeMatrixOnLocalisation k (Classical.choose h) *ᵥ m) i : Ql c.l)) =
      (c.HeckeMatrixOnLocalisation k (Classical.choose h)).map (io c.E) *ᵥ fun i => (m i : Ql c.l) := by
    ext i; exact RingHom.map_mulVec (io c.E) _ m i
  rw [e1, Matrix.mulVec_mulVec, ← Matrix.map_mul, c.incl_mul_heckeMatrix, Matrix.map_mul, ← Matrix.mulVec_mulVec]
lemma heckeEndAtFrobenius_apply_eq_trace_smul (k : c.κ) : ∀ g ∈ c.GeometricFrobeniusSet, ∀ x : c.X0 k, ∀ v ∈ c.CoordinatePiece k x.1,
    c.HeckeEndAtFrobenius k g v = (gen (c.rr k x) g).val.trace • v := by
  rintro g hg x v hv
  have h : ∃ j : c.J0, g = j.1.2.2⁻¹ := hg
  simp only [HeckeEndAtFrobenius, dif_pos h, Matrix.toLin'_apply]
  rw [c.heckeMatrix_mulVec_of_mem_coordinatePiece k x.1 v hv, μ0, rr, trace_generic_conj, ← Classical.choose_spec h]
theorem t0_ex (k : c.κ) : ∃ t : G → Module.End (OE c.E) (Fin c.dd → OE c.E), (∀ g ∈ c.GeometricFrobeniusSet, t g = c.t00 k g) ∧
      (∀ g ∈ Gal c.L, ∀ x : c.X0 k, ∀ w ∈ (c.CoordinatePiece k x.1).comap (jQ (c.j0 k)),
        (t g).baseChange (Ql c.l) w = (gen (c.rr k x) g).val.trace • w) ∧
      ∀ g ∈ Gal c.L, ∀ n : ℕ, ∃ U ∈ nhds g, ∀ g' ∈ U, g' ∈ Gal c.L → ∀ m, ∃ m',
        t g' m - t g m = ((c.l : OE c.E) ^ n) • m' :=
  exists_extension_hecke_operators c.hmext c.res.fd c.L (c.rr k) (c.j0 k) (c.baseChange_embedding_injective₂ k) (fun x : c.X0 k => c.CoordinatePiece k x.1) (c.coordinatePiece_le_range_embedding k)
    (c.range_embedding_le_iSup_coordinatePiece k) (c.t00 k) (c.HeckeEndAtFrobenius k) c.GeometricFrobeniusSet c.geometricFrobeniusSet_subset_gal c.gal_subset_closure_geometricFrobeniusSet (fun x => (c.basePointRep_mem_lifts₂ k x).1) (c.hc0 k)
    (c.heckeEndAtFrobenius_apply_eq_trace_smul k)
def t0 (k : c.κ) : G → Module.End (OE c.E) (Fin c.dd → OE c.E) := Classical.choose (c.t0_ex k)
lemma t0_Dn (k : c.κ) : ∀ g ∈ c.GeometricFrobeniusSet, c.t0 k g = c.t00 k g := (Classical.choose_spec (c.t0_ex k)).1
lemma t0_act (k : c.κ) : ∀ g ∈ Gal c.L, ∀ x : c.X0 k, ∀ w ∈ (c.CoordinatePiece k x.1).comap (jQ (c.j0 k)),
    (c.t0 k g).baseChange (Ql c.l) w = (gen (c.rr k x) g).val.trace • w :=
  (Classical.choose_spec (c.t0_ex k)).2.1
lemma t0_cont (k : c.κ) : ∀ g ∈ Gal c.L, ∀ n : ℕ, ∃ U ∈ nhds g, ∀ g' ∈ U, g' ∈ Gal c.L → ∀ m, ∃ m',
    c.t0 k g' m - c.t0 k g m = ((c.l : OE c.E) ^ n) • m' :=
  (Classical.choose_spec (c.t0_ex k)).2.2
def M0 (k : c.κ) : PolarisedDeformation.HeckeModule c.E (Gal c.L) c.a (Fin c.dd → OE c.E) where
  X := c.X0 k
  fin := inferInstance
  r := c.rr k
  W x := (c.CoordinatePiece k x.1).comap (jQ (c.j0 k))
  top := iSup_comap_eq_top (c.j0 k) (c.baseChange_embedding_injective₂ k) (fun x : c.X0 k => c.CoordinatePiece k x.1) (c.coordinatePiece_le_range_embedding k) (c.range_embedding_le_iSup_coordinatePiece k)
  ne x := comap_ne_bot (c.j0 k) _ (c.coordinatePiece_le_range_embedding k x) (c.coordinatePiece_basePoint_ne_bot k x)
  t := c.t0 k
  act := c.t0_act k
end Ctx
end
end LR.ResidualHeckeModules
end
section
open scoped Matrix Classical NumberField
open IsDedekindDomain IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing
namespace LR.ResidualHeckeModules
open _root_.TameTaylorWilesSystems _root_.TameTaylorWilesSystems.TaylorWilesLevels
noncomputable section
def BaseModuleRankPos (c : Ctx) : Prop := 0 < c.dd
def M0Base (c : Ctx) : Prop := ∀ k x, PolarisedDeformation.GPt c.F c.L c.T c.ρb (Fin.elim0 : Fin 0 → Ideal Zb) ((c.M0 k).r x)
def BaseLevelOccurrence (c : Ctx) : Prop := ∀ k, (∀ z, ∃ x, (c.𝒜 k).OccursAtLevel ∅ 0 1 x ∧
    AutomorphyLiftingStatement.Iso (Gal c.L) (gen ((c.M0 k).r z)) (gen ((c.𝒜 k).r x))) ∧
  ∀ x, (c.𝒜 k).OccursAtLevel ∅ 0 1 x → HasSameResidualTraces c.L c.ρb ((c.𝒜 k).r x) →
    ∃ z, AutomorphyLiftingStatement.Iso (Gal c.L) (gen ((c.M0 k).r z)) (gen ((c.𝒜 k).r x))
end
end LR.ResidualHeckeModules
end
section
open scoped Matrix Classical NumberField Pointwise
open IsDedekindDomain IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing
namespace LR.ResidualHeckeModules
open _root_.TameTaylorWilesSystems _root_.TameTaylorWilesSystems.TaylorWilesLevels
noncomputable section
structure ResidualTaylorWilesLevelData (c : Ctx) : Type where
  q : ℕ
  N : ℕ
  Q : PolarisedDeformation.TaylorWilesData₂ c.E q
  ok : Q.Ok c.F c.L c.T c.ρb N
  galQ : GalQ
  hN : c.a ≤ c.l ^ N
namespace ResidualTaylorWilesLevelData
open _root_.TameTaylorWilesSystems.TaylorWilesLevels.TaylorWilesLevelData₃
variable {c : Ctx} (d : ResidualTaylorWilesLevelData c)
lemma w_ex (i : Fin d.q) : ∃ w : Pl c.L, Ov w (d.Q.P i) ∧ Gd c.F c.T w ∧ IsFrob c.L (d.Q.P i) (d.Q.φ i) ∧
    c.l ^ (d.N + 2) ∣ Ideal.absNorm w.asIdeal - 1 ∧ ∀ j, j ≠ i → ∀ w' : Pl c.L, Ov w' (d.Q.P j) → Apart c.F w w' :=
  (d.galQ c.l c.a c.E c.F c.L c.T c.ρb d.q d.N d.Q c.res d.ok).1 i
def w (i : Fin d.q) : Pl c.L := Classical.choose (d.w_ex i)
lemma taylorWilesPlace_under_prime₂ (i : Fin d.q) : Ov (d.w i) (d.Q.P i) := (Classical.choose_spec (d.w_ex i)).1
lemma taylorWilesPlace_good₃ (i : Fin d.q) : Gd c.F c.T (d.w i) := (Classical.choose_spec (d.w_ex i)).2.1
lemma w_frob (i : Fin d.q) : IsFrob c.L (d.Q.P i) (d.Q.φ i) := (Classical.choose_spec (d.w_ex i)).2.2.1
lemma w_norm (i : Fin d.q) : c.l ^ (d.N + 2) ∣ Ideal.absNorm (d.w i).asIdeal - 1 :=
  (Classical.choose_spec (d.w_ex i)).2.2.2.1
lemma w_apart (i j : Fin d.q) (h : j ≠ i) : Apart c.F (d.w i) (d.w j) :=
  (Classical.choose_spec (d.w_ex i)).2.2.2.2 j h _ (d.taylorWilesPlace_under_prime₂ j)
def TaylorWilesPlaceSet : Finset (Pl c.L) := Finset.univ.image d.w
def β (i : Fin d.q) : Multiset (kl c.l) := (c.ρb (d.Q.φ i)⁻¹).val.charpoly.roots
def αb (i : Fin d.q) : kl c.l := (rs c.E (d.Q.α i))⁻¹
def n (i : Fin d.q) : ℕ := (d.β i).count (d.αb i)
def idx (v : Pl c.L) (h : ∃ i, d.w i = v) : Fin d.q := Classical.choose h
lemma w_idx (v : Pl c.L) (h : ∃ i, d.w i = v) : d.w (d.idx v h) = v := Classical.choose_spec h
def bQ (v : Pl c.L) : Fin c.a → ℕ :=
  if h : ∃ i, d.w i = v then (if d.n (d.idx v h) = c.a then 0 else b2 c.a (d.n (d.idx v h))) else 0
def ℓ (v : Pl c.L) : Fv v → ZMod (c.l ^ d.N) :=
  if h : c.l ^ d.N ∣ Ideal.absNorm v.asIdeal - 1 then
    Classical.choose (c.tameLog c.L v (c.l ^ d.N) (pow_pos (Fact.out : c.l.Prime).pos _) h) else 0
def χA (v : Pl c.L) (j : Fin c.a) (y : Fv v) : PolarisedDeformation.DiamondGroupRing c.E d.q d.N :=
  if h : ∃ i, d.w i = v then
    (if j.val = blk c.a (d.n (d.idx v h)) then AddMonoidAlgebra.single (Pi.single (d.idx v h) (d.ℓ v y)) 1 else 1)
  else 1
def ϖ (v : Pl c.L) : (Fv v)ˣ :=
  if h : ∃ i, d.w i = v then
    (if h2 : rc v (d.Q.P (d.idx v h)) (d.Q.φ (d.idx v h))⁻¹ ≠ 0 then Units.mk0 _ h2 else c.unif v)
  else c.unif v
def TaylorWilesPlaceHypotheses (i : Fin d.q) : Prop :=
  Finite (rs c.E).range ∧ (∀ b ∈ d.β i, b ∈ (rs c.E).range) ∧ d.αb i ∈ (rs c.E).range ∧
    (d.β i).card = c.a ∧ (d.β i).count (d.αb i) = d.n i ∧ 2 ^ c.a < Nat.card (rs c.E).range
def cc (i : Fin d.q) : ℕ → kl c.l :=
  if h : d.TaylorWilesPlaceHypotheses i then Classical.choose (c.hyp (kl c.l) (rs c.E).range c.a (d.n i) (d.β i) (d.αb i) h.1 h.2.1
    h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2) else 0
def lft (z : kl c.l) : OE c.E := if h : z ∈ (rs c.E).range then Classical.choose h else 0
def ct (i : Fin d.q) (j : ℕ) : OE c.E := lft (d.cc i j)
def αt (i : Fin d.q) : OE c.E := lft (d.αb i)
def xv (i : Fin d.q) : OE c.E :=
  ∑ j ∈ Finset.range (d.n i + 1), d.ct i j * (Multiset.replicate (d.n i) (d.αt i)).esymm j
def Vop (A' : Type) [CommRing A'] (ψ' : OE c.E →+* A') (χ' : ∀ v : Pl c.L, Fin c.a → Fv v → A') (i : Fin d.q) :
    Module.End A' (c.Γ → c.ι → A') :=
  ∑ j ∈ Finset.range (d.n i + 1), ψ' (d.ct i j) •
    hkR (c.D.tr (d.w i) A' c.ι) (Par (d.w i) (d.bQ (d.w i))) (Par (d.w i) (d.bQ (d.w i)))
      (chB (d.w i) (d.bQ (d.w i)) (χ' (d.w i))) (diagonalPowerOnSet (d.ϖ (d.w i)) (lastIndices c.a j))
def JT : Type := {j : c.J0 // ∀ w' ∈ d.TaylorWilesPlaceSet, Apart c.F j.1.1 w'}
def OpQ (A' : Type) [CommRing A'] (ψ' : OE c.E →+* A') (χ' : ∀ v : Pl c.L, Fin c.a → Fv v → A') :
    d.JT ⊕ Fin d.q → Module.End A' (c.Γ → c.ι → A')
  | .inl j => c.UnramifiedHeckeOperator₂ A' j.1.1.1
  | .inr i => d.Vop A' ψ' χ' i
def aQ : d.JT ⊕ Fin d.q → OE c.E
  | .inl j => c.a0 j.1
  | .inr i => d.xv i
def ResidualTaylorWilesLevelForms (k : c.κ) (A' : Type) [CommRing A'] (ψ' : OE c.E →+* A') (χ' : ∀ v : Pl c.L, Fin c.a → Fv v → A') :
    Submodule A' (c.Γ → c.ι → A') :=
  c.D.S c.Δ (fun g => (c.τ k g).map ψ') d.TaylorWilesPlaceSet d.bQ χ'
abbrev alg : OE c.E →+* PolarisedDeformation.DiamondGroupRing c.E d.q d.N := algebraMap (OE c.E) (PolarisedDeformation.DiamondGroupRing c.E d.q d.N)
end ResidualTaylorWilesLevelData
end
end LR.ResidualHeckeModules
end
end AutomorphyLifting.E
end
section
set_option linter.unusedSectionVars false
namespace AutomorphyLifting.E
section
open scoped Matrix Classical NumberField
open IsDedekindDomain IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing
namespace LR.ResidualHeckeModules
open _root_.TameTaylorWilesSystems _root_.TameTaylorWilesSystems.TaylorWilesLevels
noncomputable section
namespace Ctx
open _root_.TameTaylorWilesSystems.TaylorWilesLevels.Ctx
variable (c : Ctx)
lemma coordinatePiece_ne_bot_iff (k : c.κ) (x : (c.𝒜 k).X) : c.CoordinatePiece k x ≠ ⊥ ↔ c.P0 k x ≠ ⊥ := by
  rw [Submodule.ne_bot_iff, Submodule.ne_bot_iff]
  constructor
  · rintro ⟨z, hz, h0⟩
    exact ⟨_, hz, fun h => h0 (c.rationalCombination_injective₂ k (by rw [h, map_zero]))⟩
  · rintro ⟨f, hf, h0⟩
    obtain ⟨z, rfl⟩ := c.P0_le k x hf
    exact ⟨z, hf, fun h => h0 (by rw [h, map_zero])⟩
lemma close_of_cg (k : c.κ) (x : (c.𝒜 k).X) (h : HasSameResidualTraces c.L c.ρb ((c.𝒜 k).r x)) (j : c.J0) :
    ‖c.μ0 k x j - (c.a0 j : Ql c.l)‖ < 1 := by
  have h1 := h _ (inv_mem (c.frob_gal j))
  rw [← c.a0_spec j, ReducedTraces.trace_red] at h1
  rw [μ0, ReducedTraces.trace_gen]
  exact (ReducedTraces.res_eq_iff _ ⟨(c.a0 j : Ql c.l), (c.a0 j).2.2⟩).1 h1
end Ctx
theorem baseModuleRankPos₂ (c : Ctx) : BaseModuleRankPos c := by
  obtain ⟨k, x, ho, hcg⟩ := c.ex
  obtain ⟨z, hz, h0⟩ := (Submodule.ne_bot_iff _).1 ((c.coordinatePiece_ne_bot_iff k x).2 ho)
  have hfix := (c.pieces0 k).1 x (c.close_of_cg k x hcg) z hz
  show 0 < c.dd
  rw [← c.d0_eq k]
  by_contra hd
  have hd0 : c.d0 k = 0 := by omega
  have : IsEmpty (Fin (c.d0 k)) := by rw [hd0]; infer_instance
  have he : c.e0 k = 0 := by
    rw [← c.incl_mul_proj_eq_idempotent k]; ext i j; simp [Matrix.mul_apply]
  rw [he] at hfix
  apply h0
  rw [← hfix]
  ext i
  simp [Matrix.mulVec, dotProduct]
end
end LR.ResidualHeckeModules
end
section
open scoped Matrix Classical NumberField Pointwise
open IsDedekindDomain IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing
namespace LR.ResidualHeckeModules
open _root_.TameTaylorWilesSystems _root_.TameTaylorWilesSystems.TaylorWilesLevels
noncomputable section
namespace Ctx
open _root_.TameTaylorWilesSystems.TaylorWilesLevels.Ctx
variable (c : Ctx)
lemma trace_basePointRep_eq₂ (k : c.κ) (x : c.X0 k) (g : G) :
    (gen (c.rr k x) g).val.trace = (gen ((c.𝒜 k).r x.1) g).val.trace := trace_generic_conj _ _ _
lemma good_place_of_split₂ {P : Ideal Zb} {w : Pl c.L} (hw : Ov w P) (hO : PolarisedDeformation.GreenbergWilesCohomology.Out c.F c.T P)
    (hs : loc c.F P ≤ Gal c.L) : Gd c.F c.T w := by
  intro P' hP'
  have hLF : Gal c.L ≤ Gal c.F := Gal_anti c.res.cm.le
  obtain ⟨s, hsL, rfl⟩ := (c.galConj c.L).1 w P P' hw hP'
  refine ⟨S1.out_same hO ⟨s, hLF hsL, rfl⟩, fun g hg => ?_⟩
  have hg1 : g • s • P = s • P := mem_Dec.1 (Subgroup.mem_inf.1 hg).1
  have h1 : s⁻¹ * g * s ∈ loc c.F P := by
    refine Subgroup.mem_inf.2 ⟨mem_Dec.2 ?_, mul_mem (mul_mem (inv_mem (hLF hsL)) (Subgroup.mem_inf.1 hg).2) (hLF hsL)⟩
    rw [mul_smul, mul_smul, hg1, inv_smul_smul]
  have := mul_mem (mul_mem hsL (hs h1)) (inv_mem hsL)
  simpa [mul_assoc] using this
lemma unram_r (k : c.κ) (x : c.X0 k) {P : Ideal Zb} (hP : P.IsMaximal) (hO : PolarisedDeformation.GreenbergWilesCohomology.Out c.F c.T P) :
    Unram c.L P ((c.𝒜 k).r x.1) := by
  by_cases hs : loc c.F P ≤ Gal c.L
  · obtain ⟨w, hw⟩ : ∃ w : Pl c.L, (PolarisedDeformation.pt c.L P hP).v = w := ⟨_, rfl⟩
    have hov : Ov w P := hw ▸ UnitaryFormTowers.liesOver_place₂ hP
    have hgd := c.good_place_of_split₂ hov hO hs
    refine ((c.𝒜 k).sph x.1 w P hgd hov ?_).1
    obtain ⟨f, hf, h0⟩ := (Submodule.ne_bot_iff _).1 ((c.coordinatePiece_ne_bot_iff k x.1).1 (c.coordinatePiece_basePoint_ne_bot k x))
    refine (Submodule.ne_bot_iff _).2 ⟨f, ⟨hf.1, ?_⟩, h0⟩
    exact CgE.S_le_Iso' c.D (c.𝒜 k) (c.admissible_empty_one _) hgd (fun w' h => absurd h (Finset.notMem_empty w')) hf.2
  · exact (c.𝒜 k).inert x.1 P hP hO hs
end Ctx
theorem m0Base (c : Ctx) : M0Base c := by
  intro k (x : c.X0 k)
  refine ⟨c.basePointRep_mem_lifts₂ k x, fun s hs hsL g hg => ?_, fun P hP hO _ g hg => ?_⟩
  · show _ * (gen (c.rr k x) _).val.trace = (gen (c.rr k x) _).val.trace
    rw [c.trace_basePointRep_eq₂ k x, c.trace_basePointRep_eq₂ k x]
    exact (c.𝒜 k).pol x.1 s hs hsL g hg
  · show c.rr k x g = 1
    have := c.unram_r k x hP hO g hg
    simp [Ctx.rr, cj, this]
theorem baseLevelOccurrence₄ (c : Ctx) : BaseLevelOccurrence c := by
  intro k
  refine ⟨fun z => ⟨z.1, (c.coordinatePiece_ne_bot_iff k z.1).1 (c.coordinatePiece_basePoint_ne_bot k z), Ctx.generic_conj_iso _ _ _⟩, fun x ho hcg => ?_⟩
  obtain ⟨z, hz, h0⟩ := (Submodule.ne_bot_iff _).1 ((c.coordinatePiece_ne_bot_iff k x).2 ho)
  have hfix := (c.pieces0 k).1 x (c.close_of_cg k x hcg) z hz
  have hr : z ∈ LinearMap.range (Matrix.toLin' ((c.e0 k).map (io c.E))) :=
    ⟨z, by rw [Matrix.toLin'_apply]; exact hfix⟩
  obtain ⟨y, hy, hμ⟩ := eig_in_pieces (fun j => Matrix.toLin' ((c.T0 k j).map (io c.E))) (c.CoordinatePiece k) (c.μ0 k)
    (fun x z hz j => by rw [Matrix.toLin'_apply]; exact c.heckeMatrix_mulVec_of_mem_coordinatePiece k x z hz j) (c.μ0 k x) z h0
    (fun j => by rw [Matrix.toLin'_apply]; exact c.heckeMatrix_mulVec_of_mem_coordinatePiece k x z hz j) _ ((c.pieces0 k).2 hr)
  let y' : c.X0 k := ⟨y, hy⟩
  refine ⟨y', ?_⟩
  show AutomorphyLiftingStatement.Iso (Gal c.L) (gen (c.rr k y')) (gen ((c.𝒜 k).r x))
  have htr : Continuous fun M : Matrix (Fin c.a) (Fin c.a) (Ql c.l) => M.trace := continuous_id.matrix_trace
  have hE : Set.EqOn (fun g => (gen ((c.𝒜 k).r y) g).val.trace) (fun g => (gen ((c.𝒜 k).r x) g).val.trace)
      (Gal c.L : Set G) := by
    refine Set.EqOn.of_subset_closure (s := c.GeometricFrobeniusSet) ?_ (htr.comp_continuousOn ((c.𝒜 k).cont y).2)
      (htr.comp_continuousOn ((c.𝒜 k).cont x).2) c.geometricFrobeniusSet_subset_gal c.gal_subset_closure_geometricFrobeniusSet
    rintro _ ⟨j, rfl⟩
    exact hμ j
  have e : ∀ g ∈ Gal c.L, (gen (c.rr k y') g).val.trace = (gen ((c.𝒜 k).r x) g).val.trace := fun g hg => by
    rw [c.trace_basePointRep_eq₂ k y']; exact hE hg
  have h1 : IsHom (Gal c.L) (gen (c.rr k y')) := by
    have := (c.basePointRep_mem_lifts₂ k y').1
    exact this.1.gen
  have h2 : IsHom (Gal c.L) (gen ((c.𝒜 k).r x)) := ((c.𝒜 k).cont x).1.gen
  have i1 : Irr (Gal c.L) (gen (c.rr k y')) := c.irrGen c.l c.a (Gal c.L) c.ρb _ (c.basePointRep_mem_lifts₂ k y') c.residualRep_irreducible₃
  exact brauer_nesbitt c.apos h1 h2 i1 (PolarisedDeformation.ka.irr_of_tr c.apos h2 h1 i1 fun g hg => (e g hg).symm) e
end
end LR.ResidualHeckeModules
end
end AutomorphyLifting.E
end
section
set_option linter.unusedSectionVars false
namespace AutomorphyLifting.E
section
open scoped Matrix Classical NumberField Pointwise
open IsDedekindDomain IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing
namespace LR.ResidualHeckeModules
open _root_.TameTaylorWilesSystems _root_.TameTaylorWilesSystems.TaylorWilesLevels
noncomputable section
namespace ResidualTaylorWilesLevelData
open _root_.TameTaylorWilesSystems.TaylorWilesLevels.TaylorWilesLevelData₃
variable {c : Ctx} (d : ResidualTaylorWilesLevelData c)
def residualAugmentation₂ : PolarisedDeformation.DiamondGroupRing c.E d.q d.N →+* kl c.l := (rs c.E).comp (PolarisedDeformation.aug c.E d.q d.N).toRingHom
def TrQ (A' : Type) [CommRing A'] : Module.End A' (c.Γ → c.ι → A') :=
  ((List.finRange d.q).map fun i =>
    hkR (c.D.tr (d.w i) A' c.ι) (Kx (d.w i) c.a) (Par (d.w i) (d.bQ (d.w i))) 1 1).prod
def LQk (k : c.κ) : Submodule (kl c.l) (c.Γ → c.ι → kl c.l) :=
  d.ResidualTaylorWilesLevelForms k (kl c.l) (rs c.E) 1 ⊓ ⨅ j, (d.OpQ (kl c.l) (rs c.E) 1 j).maxGenEigenspace (rs c.E (d.aQ j))
def L0k (k : c.κ) : Submodule (kl c.l) (c.Γ → c.ι → kl c.l) :=
  AlgebraicForms₃ c.Δ c.U (fun g => (c.τ k g).map (rs c.E)) ⊓
    ⨅ j : d.JT, (c.UnramifiedHeckeOperator₂ (kl c.l) j.1.1.1).maxGenEigenspace (rs c.E (c.a0 j.1))
def TraceMapBijective (c : Ctx) (d : ResidualTaylorWilesLevelData c) : Prop := ∀ k, Set.BijOn (d.TrQ (kl c.l)) (d.LQk k) (d.L0k k)
def HasTaylorWilesFormsLattice (c : Ctx) (d : ResidualTaylorWilesLevelData c) : Prop :=
  ∃ (DA : c.κ → ℕ) (bA : ∀ k, Fin (DA k) → c.Γ → c.ι → PolarisedDeformation.DiamondGroupRing c.E d.q d.N)
    (eQ : ∀ k, Matrix (Fin (DA k)) (Fin (DA k)) (PolarisedDeformation.DiamondGroupRing c.E d.q d.N))
    (CQ : ∀ k, Matrix (Fin (DA k)) (Fin c.dd) (PolarisedDeformation.DiamondGroupRing c.E d.q d.N))
    (RQ : ∀ k, Matrix (Fin c.dd) (Fin (DA k)) (PolarisedDeformation.DiamondGroupRing c.E d.q d.N)),
  (∀ k (A' : Type) [CommRing A'] (φ : PolarisedDeformation.DiamondGroupRing c.E d.q d.N →+* A'),
    LinearIndependent A' (fun i => pf φ (bA k i)) ∧
    Submodule.span A' (Set.range fun i => pf φ (bA k i)) = d.ResidualTaylorWilesLevelForms k A' (φ.comp d.alg) (fun v j y => φ (d.χA v j y))) ∧
  (∀ k, RQ k * CQ k = 1 ∧ CQ k * RQ k = eQ k ∧ eQ k * eQ k = eQ k ∧
    eQ k ∈ Algebra.adjoin (PolarisedDeformation.DiamondGroupRing c.E d.q d.N) (Set.range fun j => mat (bA k) (d.OpQ _ d.alg d.χA j))) ∧
  (∀ k (A' : Type) [CommRing A'] [IsLocalRing A'] (φ : PolarisedDeformation.DiamondGroupRing c.E d.q d.N →+* A'), IsCompleteNoetherianLocal₇ A' → IsLocalHom φ →
    Loc (maximalIdeal A') (d.OpQ A' (φ.comp d.alg) fun v j y => φ (d.χA v j y)) (fun j => φ (d.alg (d.aQ j)))
      (d.ResidualTaylorWilesLevelForms k A' (φ.comp d.alg) fun v j y => φ (d.χA v j y)) =
      ↑(Submodule.map (cb fun i => pf φ (bA k i)) (LinearMap.range (Matrix.toLin' ((CQ k).map φ))))) ∧
  (∀ k (j : d.JT), (RQ k * mat (bA k) (c.UnramifiedHeckeOperator₂ _ j.1.1.1) * CQ k).map (PolarisedDeformation.aug c.E d.q d.N) = c.HeckeMatrixOnLocalisation k j.1) ∧
  ∀ k k' (j : d.JT) r s, (RQ k * mat (bA k) (c.UnramifiedHeckeOperator₂ _ j.1.1.1) * CQ k) r s -
    (RQ k' * mat (bA k') (c.UnramifiedHeckeOperator₂ _ j.1.1.1) * CQ k') r s ∈ PolarisedDeformation.maximalIdealExtension c.E (PolarisedDeformation.DiamondGroupRing c.E d.q d.N)
def TaylorWilesClauseAt (c : Ctx) (d : ResidualTaylorWilesLevelData c) : Prop :=
  ∃ (M : c.κ → PolarisedDeformation.HeckeModule c.E (Gal c.L) c.a (Fin c.dd → PolarisedDeformation.DiamondGroupRing c.E d.q d.N)) (τ : Fin d.q → G),
    (∀ i, τ i ∈ Ine (d.Q.P i) ⊓ Gal c.L) ∧
    (∀ k x, PolarisedDeformation.GPt c.F c.L c.T c.ρb d.Q.P ((M k).r x) ∧ (∀ P ∈ c.T, c.S k P ((M k).r x)) ∧ ∀ i, ∃ cst,
      PolarisedDeformation.IsTaylorWilesConditionIntegral c.L (d.Q.P i) (d.Q.φ i) (d.Q.α i : Ql c.l) ((M k).r x) (τ i) cst ∧
      ∀ w ∈ (M k).W x, (PolarisedDeformation.diamondGenerator c.E d.q d.N c.dd i).baseChange (Ql c.l) w = cst • w) ∧
    (∀ k, ∀ g ∈ Gal c.L, ∀ m, (fun j => PolarisedDeformation.aug c.E d.q d.N ((M k).t g m j)) =
      (c.M0 k).t g fun j => PolarisedDeformation.aug c.E d.q d.N (m j)) ∧
    ∀ k k', ∀ g ∈ Gal c.L, ∀ m j, (M k).t g m j - (M k').t g m j ∈ PolarisedDeformation.maximalIdealExtension c.E (PolarisedDeformation.DiamondGroupRing c.E d.q d.N)
def TaylorWilesHeckeModuleSystem (c : Ctx) (d : ResidualTaylorWilesLevelData c) : Prop := HasTaylorWilesFormsLattice c d → TaylorWilesClauseAt c d
end ResidualTaylorWilesLevelData
end
end LR.ResidualHeckeModules
end
section
open scoped Matrix Classical NumberField Pointwise
open IsDedekindDomain IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing
namespace LR.ResidualHeckeModules
open _root_.TameTaylorWilesSystems _root_.TameTaylorWilesSystems.TaylorWilesLevels
noncomputable section
namespace ResidualTaylorWilesLevelData
open _root_.TameTaylorWilesSystems.TaylorWilesLevels.TaylorWilesLevelData₃
variable {c : Ctx} (d : ResidualTaylorWilesLevelData c)
def cyclicFactorGenerator (i : Fin d.q) : PolarisedDeformation.DiamondGroupRing c.E d.q d.N := AddMonoidAlgebra.single (Pi.single i 1) 1
def TaylorWilesForPiece (c : Ctx) (d : ResidualTaylorWilesLevelData c) : Prop := ∀ (τ : Fin d.q → G),
  (∀ i, τ i ∈ Ine (d.Q.P i) ⊓ Gal c.L ∧ d.ℓ (d.w i) (rc (d.w i) (d.Q.P i) (τ i)) = 1) →
  ∀ k (x : (c.𝒜 k).X) (ψ : PolarisedDeformation.DiamondGroupRing c.E d.q d.N →+* Ql c.l) (f : c.Γ → c.ι → Ql c.l), ψ.comp d.alg = io c.E → f ≠ 0 →
  f ∈ (c.𝒜 k).V x ⊓ d.ResidualTaylorWilesLevelForms k (Ql c.l) (ψ.comp d.alg) (fun v j y => ψ (d.χA v j y)) →
  (∀ j : d.JT, ‖(gen ((c.𝒜 k).r x) j.1.1.2.2⁻¹).val.trace - (c.a0 j.1 : Ql c.l)‖ < 1) →
  (∀ i, ∃ μ : Ql c.l, ‖μ - (d.xv i : Ql c.l)‖ < 1 ∧
    ∃ n : ℕ, ((d.Vop (Ql c.l) (ψ.comp d.alg) (fun v j y => ψ (d.χA v j y)) i - μ • 1) ^ n) f = 0) →
  ∀ σ ∈ Lifts (Gal c.L) c.ρb, AutomorphyLiftingStatement.Iso (Gal c.L) (gen σ) (gen ((c.𝒜 k).r x)) →
  ∀ i, PolarisedDeformation.IsTaylorWilesConditionIntegral c.L (d.Q.P i) (d.Q.φ i) (d.Q.α i : Ql c.l) σ (τ i) (ψ (d.cyclicFactorGenerator i))
def TauEx (c : Ctx) (d : ResidualTaylorWilesLevelData c) : Prop :=
  ∃ τ : Fin d.q → G, ∀ i, τ i ∈ Ine (d.Q.P i) ⊓ Gal c.L ∧ d.ℓ (d.w i) (rc (d.w i) (d.Q.P i) (τ i)) = 1
def TaylorWilesForPieceCases (c : Ctx) (d : ResidualTaylorWilesLevelData c) (triv : Bool) : Prop := ∀ (τ : Fin d.q → G),
  (∀ i, τ i ∈ Ine (d.Q.P i) ⊓ Gal c.L ∧ d.ℓ (d.w i) (rc (d.w i) (d.Q.P i) (τ i)) = 1) →
  ∀ k (x : (c.𝒜 k).X) (ψ : PolarisedDeformation.DiamondGroupRing c.E d.q d.N →+* Ql c.l) (f : c.Γ → c.ι → Ql c.l), ψ.comp d.alg = io c.E → f ≠ 0 →
  f ∈ (c.𝒜 k).V x ⊓ d.ResidualTaylorWilesLevelForms k (Ql c.l) (ψ.comp d.alg) (fun v j y => ψ (d.χA v j y)) →
  (∀ j : d.JT, ‖(gen ((c.𝒜 k).r x) j.1.1.2.2⁻¹).val.trace - (c.a0 j.1 : Ql c.l)‖ < 1) →
  (∀ i, ∃ μ : Ql c.l, ‖μ - (d.xv i : Ql c.l)‖ < 1 ∧
    ∃ n : ℕ, ((d.Vop (Ql c.l) (ψ.comp d.alg) (fun v j y => ψ (d.χA v j y)) i - μ • 1) ^ n) f = 0) →
  ∀ σ ∈ Lifts (Gal c.L) c.ρb, AutomorphyLiftingStatement.Iso (Gal c.L) (gen σ) (gen ((c.𝒜 k).r x)) →
  ∀ i, (ψ (d.cyclicFactorGenerator i) = 1 ↔ triv = true) →
    PolarisedDeformation.IsTaylorWilesConditionIntegral c.L (d.Q.P i) (d.Q.φ i) (d.Q.α i : Ql c.l) σ (τ i) (ψ (d.cyclicFactorGenerator i))
def TaylorWilesResidualStep (c : Ctx) (d : ResidualTaylorWilesLevelData c) : Prop := ∀ k i, ∀ y ∈ d.LQk k,
  (∀ s ∈ lastIndices c.a (d.n i), ∃ M : ℕ,
    ((hkR (c.D.tr (d.w i) (kl c.l) c.ι) (IwahoriSubgroup₃ (d.w i) c.a) (IwahoriSubgroup₃ (d.w i) c.a) 1 (diagonalPowerOnSet (d.ϖ (d.w i)) {s}) -
      d.αb i • 1) ^ M) y = 0) ∧
  (hkR (c.D.tr (d.w i) (kl c.l) c.ι) (Kx (d.w i) c.a) (Par (d.w i) (d.bQ (d.w i))) 1 1 y = 0 → y = 0)
end ResidualTaylorWilesLevelData
end
end LR.ResidualHeckeModules
end
section
open scoped Matrix Classical NumberField Pointwise
open IsDedekindDomain IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing
namespace LR.ResidualHeckeModules
open _root_.TameTaylorWilesSystems _root_.TameTaylorWilesSystems.TaylorWilesLevels
noncomputable section
def EigHyp : Prop := ∀ (l a : ℕ) [Fact l.Prime] (E : Cf l) (F L : Fld) [NumberField L] (T : Finset (Ideal Zb))
  (ρb : Rep a (kl l)) (Γ : Type) [Group Γ] (U Δ : Subgroup Γ) (D : Fac F L T a Γ U) (ι : Type) [Fintype ι]
  [DecidableEq ι] (τ : Γ → Matrix ι ι (OE E)) (𝒜 : Aut D Δ E τ) (Q : Finset (Pl L)) (b : Pl L → Fin a → ℕ)
  (w : Pl L) (P : Ideal Zb) (φ : G) (ϖ : (Fv w)ˣ) (ϖ' : ∀ w' : Pl L, (Fv w')ˣ) (N : ℕ),
  RankTwoModularityLifting.LI.Res F L T E ρb → Adm F T Q b (1 : ∀ w : Pl L, Fin a → Fv w → Ql l) → w ∉ Q → Gd F T w →
  (∀ w' ∈ Q, Apart F w w') → Ov w P → IsFrob L P φ → rc w P φ⁻¹ = ϖ → Unif ϖ → (∀ w', Unif (ϖ' w')) →
  a ≤ l ^ N → l ^ N ∣ Ideal.absNorm w.asIdeal - 1 →
  (∃ x, 𝒜.OccursAtLevel ∅ 0 1 x ∧ HasSameResidualTraces L ρb (𝒜.r x)) →
  let J := {j : Pl L × Ideal Zb × G // Gd F T j.1 ∧ Ov j.1 j.2.1 ∧ IsFrob L j.2.1 j.2.2 ∧
    ∀ w' ∈ insert w Q, Apart F j.1 w'}
  let O : J → Module.End (kl l) (Γ → ι → kl l) := fun j =>
    hkR (D.tr j.1.1 (kl l) ι) (Kx j.1.1 a) (Kx j.1.1 a) 1 (diagonalPowerOnSet (ϖ' j.1.1) (firstS a 1))
  let t : J → kl l := fun j => (ρb j.1.2.2⁻¹).val.trace
  ∀ j ≤ a, ∃ M : ℕ, ∀ m ∈ D.S Δ (fun g => (τ g).map (rs E)) (insert w Q) (Function.update b w fun i => i.val) 1 ⊓
      ⨅ j', (O j').maxGenEigenspace (t j'),
    ((∑ S ∈ Finset.univ.powersetCard j, hkR (D.tr w (kl l) ι) (IwahoriSubgroup₃ w a) (IwahoriSubgroup₃ w a) 1 (diagonalPowerOnSet ϖ S) -
      ((ρb φ⁻¹).val.charpoly.roots).esymm j • 1 : Module.End (kl l) (Γ → ι → kl l)) ^ M) m = 0
end
end LR.ResidualHeckeModules
end
section
open scoped Matrix Classical NumberField Pointwise
open IsDedekindDomain IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing
namespace LR.EhH
open _root_.TameTaylorWilesSystems _root_.TameTaylorWilesSystems.ResidualEigenvalues
noncomputable section
open _root_.TameTaylorWilesSystems.SphericalAtGoodPlaces hiding S_le_Iso' eig
open _root_.TameTaylorWilesSystems.FormsBaseChangeConditions hiding span_residue_basis_eq_algebraicForms
open _root_.TameTaylorWilesSystems.ReductionIsomorphism hiding red_iso scale
open _root_.TameTaylorWilesSystems.CommonEigenvector₂ hiding exists_common_eigenvector₃ u_ne
open _root_.TameTaylorWilesSystems.CongruenceKernel hiding int_eig
open _root_.TameTaylorWilesSystems.HeckeStability hiding T_stab U_comm U_stab inv_Q lift_eig rep_Q
open _root_.TameTaylorWilesSystems.TriangularCharpoly hiding beta_eq
open _root_.TameTaylorWilesSystems.ResidualOperators₂ hiding S_fd residualForms_le_iwahoriFixed S_lift sphericalHecke_comm_residualForms sphericalHecke_mem_residualForms iwahoriHecke_mem_residualForms inv_K rep_K
open _root_.TameTaylorWilesSystems.IwahoriCharacters _root_.AutomorphyLifting.E.LR.CgE _root_.TameTaylorWilesSystems.CgF _root_.TameTaylorWilesSystems.IntegralTwistedLevel _root_.TameTaylorWilesSystems.ReducedTraces _root_.TameTaylorWilesSystems.IntegralEigenvalues₂ _root_.AutomorphyLifting.E.LR.CgJ _root_.TameTaylorWilesSystems.HeckeOperatorCongruence _root_.AutomorphyLifting.E.LR.CgN _root_.AutomorphyLifting.E.LR.CgO _root_.AutomorphyLifting.E.LR.EhC _root_.AutomorphyLifting.E.LR.EhD _root_.AutomorphyLifting.E.LR.EhE _root_.TameTaylorWilesSystems.OneDimHeckeRatio _root_.AutomorphyLifting.E.LR.EhG
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {F L : Fld} [NumberField L] {T : Finset (Ideal Zb)} {a : ℕ}
  {Γ : Type} [Group Γ] {U Δ : Subgroup Γ} (D : Fac F L T a Γ U) {ι : Type} [Fintype ι] [DecidableEq ι]
end
end LR.EhH
namespace LR.ResidualHeckeModules
open _root_.TameTaylorWilesSystems _root_.TameTaylorWilesSystems.TaylorWilesLevels
open scoped Matrix Classical NumberField Pointwise
open IsDedekindDomain IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing
theorem eigHyp : EigHyp := by
  intro l a _ E F L _ T ρb Γ _ U Δ D ι _ _ τ 𝒜 Q b w P φ ϖ ϖ' N hRes hAdm hwQ hGd hap hOv hφ hrc hϖ
    hϖ' haN hd hx
  obtain ⟨x₀, -, hx₀⟩ := hx
  obtain ⟨χw, hχ, hχ1, hreg⟩ := RootOfUnityCharacter₂.exists_chi (l := l) w a N haN hd
  have ha : 0 < a := hRes.pos
  let χ : ∀ w' : Pl L, Fin a → Fv w' → Ql l := Function.update 1 w χw
  have hχw : χ w = χw := Function.update_self _ _ _
  have hχo : ∀ w', w' ≠ w → χ w' = 1 := fun w' h => Function.update_of_ne h _ _
  let b' : Pl L → Fin a → ℕ := Function.update b w fun i => i.val
  have hb' : b' w = fun i => i.val := Function.update_self _ _ _
  have hbo : ∀ w', w' ≠ w → b' w' = b w' := fun w' h => Function.update_of_ne h _ _
  have hQ : Adm F T (insert w Q) b' χ := by
    refine ⟨fun w' hw' => ?_, fun w1 h1 w2 h2 hne => ?_⟩
    · by_cases e : w' = w
      · subst e
        rw [hb', hχw]
        exact ⟨hGd, fun i j h => h, fun i => i.2, hχ⟩
      · have hm := Finset.mem_of_mem_insert_of_ne hw' e
        rw [hbo w' e, hχo w' e]
        exact ⟨(hAdm.1 w' hm).1, (hAdm.1 w' hm).2.1, (hAdm.1 w' hm).2.2.1,
          fun _ => ⟨rfl, fun _ _ _ _ => by simp, fun _ _ => rfl⟩⟩
    · by_cases e1 : w1 = w
      · subst e1
        exact hap w2 (Finset.mem_of_mem_insert_of_ne h2 (Ne.symm hne))
      · by_cases e2 : w2 = w
        · subst e2
          intro P1 P2 o1 o2 hs
          obtain ⟨g, hg, rfl⟩ := hs
          exact hap w1 (Finset.mem_of_mem_insert_of_ne h1 e1) _ P1 o2 o1
            ⟨g⁻¹, Subgroup.inv_mem _ hg, by rw [inv_smul_smul]⟩
        · exact hAdm.2 w1 (Finset.mem_of_mem_insert_of_ne h1 e1) w2
            (Finset.mem_of_mem_insert_of_ne h2 e2) hne
  have hχ1' : ∀ w' ∈ insert w Q, ∀ j y, Valued.v y = 1 → ‖χ w' j y - 1‖ < 1 := by
    intro w' _ j y hy
    by_cases e : w' = w
    · subst e
      rw [hχw]; exact hχ1 j y hy
    · rw [hχo w' e]; simp
  have hqa : (Ideal.absNorm w.asIdeal : kl l) = 1 ∨ a = 1 := by
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · right
      have : a ≤ 1 := by simpa using haN
      omega
    · left
      have hl : l ∣ Ideal.absNorm w.asIdeal - 1 := (dvd_pow_self l hN.ne').trans hd
      have hpos : 1 ≤ Ideal.absNorm w.asIdeal := Nat.pos_of_ne_zero fun h =>
        w.ne_bot (Ideal.absNorm_eq_zero_iff.1 h)
      obtain ⟨k, hk⟩ := hl
      have e : Ideal.absNorm w.asIdeal = 1 + l * k := by omega
      rw [e]
      simp
  exact EhH.core D 𝒜 hQ (Finset.mem_insert_self _ _) hb' hχ1' (by rw [hχw]; exact hreg) hRes.cm ha
    hRes.ovr.1 (fun V hV => hRes.irr V fun h hh v hv => hV h hh.1 v hv) hOv hφ hrc hϖ ϖ' hϖ' x₀ hx₀ hqa
end LR.ResidualHeckeModules
end
end AutomorphyLifting.E
end
section
set_option linter.unusedSectionVars false
namespace AutomorphyLifting.E
section
open scoped Matrix Classical NumberField Pointwise
open IsDedekindDomain IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing
namespace LR.ResidualHeckeModules
open _root_.TameTaylorWilesSystems _root_.TameTaylorWilesSystems.TaylorWilesLevels
noncomputable section
namespace ResidualTaylorWilesLevelData
open _root_.TameTaylorWilesSystems.TaylorWilesLevels.TaylorWilesLevelData₃
variable {c : Ctx} (d : ResidualTaylorWilesLevelData c)
lemma q2_w_inj : Function.Injective d.w := fun i j h => by
  by_contra hne
  have := d.w_apart i j (Ne.symm hne)
  rw [h] at this
  exact UnitaryFormTowers.not_apart_self _ this
lemma mem_taylorWilesPlaceSet_iff {v : Pl c.L} : v ∈ d.TaylorWilesPlaceSet ↔ ∃ i, d.w i = v := by simp [TaylorWilesPlaceSet]
lemma good_of_mem_taylorWilesPlaceSet {v : Pl c.L} (h : v ∈ d.TaylorWilesPlaceSet) : Gd c.F c.T v := by
  obtain ⟨i, rfl⟩ := d.mem_taylorWilesPlaceSet_iff.1 h; exact d.taylorWilesPlace_good₃ i
lemma apart_of_mem_taylorWilesPlaceSet {v v' : Pl c.L} (h : v ∈ d.TaylorWilesPlaceSet) (h' : v' ∈ d.TaylorWilesPlaceSet) (hne : v ≠ v') : Apart c.F v v' := by
  obtain ⟨i, rfl⟩ := d.mem_taylorWilesPlaceSet_iff.1 h
  obtain ⟨j, rfl⟩ := d.mem_taylorWilesPlaceSet_iff.1 h'
  exact d.w_apart i j fun e => hne (e ▸ rfl)
lemma q2_n_le (i : Fin d.q) : d.n i ≤ c.a := by
  refine (Multiset.count_le_card _ _).trans ?_
  refine (Polynomial.card_roots' _).trans ?_
  rw [Matrix.charpoly_natDegree_eq_dim]; simp
lemma blockIndex_monotone_and_lt₃ (v : Pl c.L) (h : ∃ i, d.w i = v) : Monotone (d.bQ v) ∧ ∀ i, d.bQ v i < c.a := by
  have hn := d.q2_n_le (d.idx v h)
  simp only [bQ, dif_pos h]
  split_ifs with e
  · exact ⟨fun _ _ _ => le_rfl, fun i => by have := i.2; simp; omega⟩
  · refine ⟨fun i j hij => ?_, fun i => ?_⟩
    · have := Fin.le_def.1 hij
      simp only [b2]; split_ifs <;> omega
    · have := i.2
      simp only [b2]; split_ifs <;> omega
lemma ℓ_spec (v : Pl c.L) (h : ∃ i, d.w i = v) :
    (∀ x y, Valued.v x = 1 → Valued.v y = 1 → d.ℓ v (x * y) = d.ℓ v x + d.ℓ v y) ∧
    ∀ x, Valued.v (x - 1) < 1 → d.ℓ v x = 0 := by
  obtain ⟨i, rfl⟩ := id h
  have hd : c.l ^ d.N ∣ Ideal.absNorm (d.w i).asIdeal - 1 :=
    (pow_dvd_pow _ (by omega)).trans (d.w_norm i)
  have e : d.ℓ (d.w i) = Classical.choose (c.tameLog c.L (d.w i) (c.l ^ d.N)
      (pow_pos (Fact.out : c.l.Prime).pos _) hd) := by
    simp only [ℓ, dif_pos hd]
  have := Classical.choose_spec (c.tameLog c.L (d.w i) (c.l ^ d.N) (pow_pos (Fact.out : c.l.Prime).pos _) hd)
  rw [e]
  exact ⟨this.1, this.2.1⟩
lemma χA_tame (v : Pl c.L) (h : ∃ i, d.w i = v) (j : Fin c.a) : IsTameChar v (d.χA v j) := by
  obtain ⟨h1, h2⟩ := d.ℓ_spec v h
  by_cases e : j.val = blk c.a (d.n (d.idx v h))
  · have hχ : ∀ y, d.χA v j y = AddMonoidAlgebra.single (Pi.single (d.idx v h) (d.ℓ v y)) 1 := fun y => by
      simp only [χA, dif_pos h, if_pos e]
    refine ⟨?_, fun x y hx hy => ?_, fun x hx => ?_⟩
    · rw [hχ, h2 1 (by simp)]; simp [AddMonoidAlgebra.one_def]
    · rw [hχ, hχ, hχ, h1 x y hx hy, AddMonoidAlgebra.single_mul_single, Pi.single_add, mul_one]
    · rw [hχ, h2 x hx]; simp [AddMonoidAlgebra.one_def]
  · have hχ : ∀ y, d.χA v j y = 1 := fun y => by simp only [χA, dif_pos h, if_neg e]
    exact ⟨hχ 1, fun x y _ _ => by simp [hχ], fun x _ => hχ x⟩
lemma q2_adm {A' : Type} [CommRing A'] (φ : PolarisedDeformation.DiamondGroupRing c.E d.q d.N →+* A') :
    Adm c.F c.T d.TaylorWilesPlaceSet d.bQ (fun v j y => φ (d.χA v j y)) :=
  ⟨fun v hv => ⟨d.good_of_mem_taylorWilesPlaceSet hv, (d.blockIndex_monotone_and_lt₃ v (d.mem_taylorWilesPlaceSet_iff.1 hv)).1, (d.blockIndex_monotone_and_lt₃ v (d.mem_taylorWilesPlaceSet_iff.1 hv)).2,
    fun j => GroupRingTwist.tame_map φ (d.χA_tame v (d.mem_taylorWilesPlaceSet_iff.1 hv) j)⟩, fun _ h _ h' e => d.apart_of_mem_taylorWilesPlaceSet h h' e⟩
lemma admissible_taylorWilesPlaceSet_one (A' : Type) [CommRing A'] : Adm c.F c.T d.TaylorWilesPlaceSet d.bQ (1 : ∀ w : Pl c.L, Fin c.a → Fv w → A') :=
  ⟨fun v hv => ⟨d.good_of_mem_taylorWilesPlaceSet hv, (d.blockIndex_monotone_and_lt₃ v (d.mem_taylorWilesPlaceSet_iff.1 hv)).1, (d.blockIndex_monotone_and_lt₃ v (d.mem_taylorWilesPlaceSet_iff.1 hv)).2,
    fun j => ⟨rfl, fun _ _ _ _ => by simp, fun _ _ => rfl⟩⟩, fun _ h _ h' e => d.apart_of_mem_taylorWilesPlaceSet h h' e⟩
instance grLocal : IsLocalRing (PolarisedDeformation.DiamondGroupRing c.E d.q d.N) := (c.gRloc c.l c.E d.q d.N c.res.fd).1
lemma groupRing_completeLocal₃ : IsCompleteNoetherianLocal₇ (PolarisedDeformation.DiamondGroupRing c.E d.q d.N) := by
  obtain ⟨i, h, -⟩ := c.gRloc c.l c.E d.q d.N c.res.fd
  exact h
lemma gr_max (x : PolarisedDeformation.DiamondGroupRing c.E d.q d.N) :
    x ∈ maximalIdeal (PolarisedDeformation.DiamondGroupRing c.E d.q d.N) ↔ ‖(PolarisedDeformation.aug c.E d.q d.N x : Ql c.l)‖ < 1 := by
  obtain ⟨i, -, h⟩ := c.gRloc c.l c.E d.q d.N c.res.fd
  exact h x
def τA (k : c.κ) (g : c.Γ) : Matrix c.ι c.ι (PolarisedDeformation.DiamondGroupRing c.E d.q d.N) := (c.τ k g).map d.alg
lemma repOn_groupRing_coefficients₃ (k : c.κ) : RepOn c.U (d.τA k) := repOn_map (c.𝒜 k).rep d.alg
def twA (k : c.κ) : c.Γ → Matrix c.ι c.ι (PolarisedDeformation.DiamondGroupRing c.E d.q d.N) := GroupRingTwist.twG c.D d.TaylorWilesPlaceSet d.bQ d.χA (d.τA k)
theorem exists_basis_levelForms_baseChange₂ (k : c.κ) : ∃ (D : ℕ) (b : Fin D → c.Γ → c.ι → PolarisedDeformation.DiamondGroupRing c.E d.q d.N),
    ∀ (A' : Type) [CommRing A'] (φ : PolarisedDeformation.DiamondGroupRing c.E d.q d.N →+* A'),
    LinearIndependent A' (fun i => pf φ (b i)) ∧
      Submodule.span A' (Set.range fun i => pf φ (b i)) =
        d.ResidualTaylorWilesLevelForms k A' (φ.comp d.alg) (fun v j y => φ (d.χA v j y)) := by
  have hrep := GroupRingTwist.repOn_twistedRep c.D (d.q2_adm (RingHom.id _)) (d.repOn_groupRing_coefficients₃ k)
  have hsm : Small (PolarisedDeformation.DiamondGroupRing c.E d.q d.N) c.Δ (c.D.lev d.TaylorWilesPlaceSet d.bQ) :=
    IntegralTwistedLevel.small_sub d.alg inf_le_left (IntegralTwistedLevel.lev_fin c.D (d.admissible_taylorWilesPlaceSet_one (Ql c.l))) (c.𝒜 k).small
  obtain ⟨D, b, h⟩ := c.residualFormsBaseChange c.Γ _ c.ι c.Δ _ (d.twA k) hrep hsm
  refine ⟨D, b, fun A' _ φ => ⟨(h A' φ).1, ?_⟩⟩
  rw [(h A' φ).2, ResidualTaylorWilesLevelForms, GroupRingTwist.levelForms_eq_algebraicForms_twist]
  congr 1
  funext g
  rw [twA, GroupRingTwist.twistedRep_map]
  congr 1
def TaylorWilesFormsRank (k : c.κ) : ℕ := Classical.choose (d.exists_basis_levelForms_baseChange₂ k)
def bA (k : c.κ) : Fin (d.TaylorWilesFormsRank k) → c.Γ → c.ι → PolarisedDeformation.DiamondGroupRing c.E d.q d.N :=
  Classical.choose (Classical.choose_spec (d.exists_basis_levelForms_baseChange₂ k))
lemma levelBasis_baseChange_spec₂ (k : c.κ) (A' : Type) [CommRing A'] (φ : PolarisedDeformation.DiamondGroupRing c.E d.q d.N →+* A') :
    LinearIndependent A' (fun i => pf φ (d.bA k i)) ∧
      Submodule.span A' (Set.range fun i => pf φ (d.bA k i)) =
        d.ResidualTaylorWilesLevelForms k A' (φ.comp d.alg) (fun v j y => φ (d.χA v j y)) :=
  Classical.choose_spec (Classical.choose_spec (d.exists_basis_levelForms_baseChange₂ k)) A' φ
end ResidualTaylorWilesLevelData
end
end LR.ResidualHeckeModules
end
section
open scoped Matrix Classical NumberField Pointwise
open IsDedekindDomain IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing
namespace LR.ResidualHeckeModules
open _root_.TameTaylorWilesSystems _root_.TameTaylorWilesSystems.TaylorWilesLevels
noncomputable section
namespace ResidualTaylorWilesLevelData
open _root_.TameTaylorWilesSystems.TaylorWilesLevels.TaylorWilesLevelData₃
variable {c : Ctx} (d : ResidualTaylorWilesLevelData c)
lemma heckeIndex_notMem_taylorWilesPlaceSet (j : d.JT) : j.1.1.1 ∉ d.TaylorWilesPlaceSet := fun h => UnitaryFormTowers.not_apart_self _ (j.2 _ h)
lemma levelOperator_mem_levelForms₃ (k : c.κ) (A' : Type) [CommRing A'] (ψ' : OE c.E →+* A') (χ' : ∀ v : Pl c.L, Fin c.a → Fv v → A')
    (hχ : Adm c.F c.T d.TaylorWilesPlaceSet d.bQ χ') (j : d.JT ⊕ Fin d.q) :
    ∀ f ∈ d.ResidualTaylorWilesLevelForms k A' ψ' χ', d.OpQ A' ψ' χ' j f ∈ d.ResidualTaylorWilesLevelForms k A' ψ' χ' := by
  have hinv : ∀ w, Gd c.F c.T w → ∀ g h, (fun g => (c.τ k g).map ψ') (g * c.D.i w h) =
      (fun g => (c.τ k g).map ψ') g := fun w hw g h => by simp only [(c.𝒜 k).inv w hw g h]
  have hrep : RepOn c.U fun g => (c.τ k g).map ψ' := repOn_map (c.𝒜 k).rep ψ'
  intro f hf
  rcases j with j | i
  · exact c.hkS c.a c.F c.L c.T c.Γ c.U c.Δ c.D c.ι A' _ d.TaylorWilesPlaceSet d.bQ χ' j.1.1.1 (Kx _ c.a) 1 _ c.finIdx hrep hinv
      hχ j.1.2.1 (fun w' h _ => j.2 w' h) (fun h => absurd h (d.heckeIndex_notMem_taylorWilesPlaceSet j)) (fun _ => ⟨rfl, rfl⟩)
      (fun _ _ _ => rfl) f hf
  · show d.Vop A' ψ' χ' i f ∈ _
    rw [Vop, LinearMap.sum_apply]
    refine Submodule.sum_mem _ fun m _ => ?_
    rw [LinearMap.smul_apply]
    refine Submodule.smul_mem _ _ ?_
    have hw : d.w i ∈ d.TaylorWilesPlaceSet := d.mem_taylorWilesPlaceSet_iff.2 ⟨i, rfl⟩
    refine c.hkS c.a c.F c.L c.T c.Γ c.U c.Δ c.D c.ι A' _ d.TaylorWilesPlaceSet d.bQ χ' (d.w i) (Par _ (d.bQ (d.w i)))
      (chB _ _ (χ' (d.w i))) _ c.finIdx hrep hinv hχ (d.taylorWilesPlace_good₃ i) (fun w' h e => d.apart_of_mem_taylorWilesPlaceSet hw h (Ne.symm e))
      (fun _ => ⟨rfl, rfl⟩) (fun h => absurd hw h) ?_ f hf
    exact ((c.finIdx c.L (d.w i) c.a (d.bQ (d.w i)) (d.bQ (d.w i)) 1).2.2 A' c.a (χ' (d.w i)) (hχ.1 _ hw).2.2.2).2.2 _ _
lemma map_heckeOperator₃ {A A' : Type} [CommRing A] [CommRing A'] (φ : A →+* A') (w : Pl c.L) (f : c.Γ → c.ι → A) :
    pf φ (c.UnramifiedHeckeOperator₂ A w f) = c.UnramifiedHeckeOperator₂ A' w (pf φ f) := by
  have := changeCoeff_doubleCoset_hecke c.D c.ι A A' w _ 1 (diagonalPowerOnSet (c.unif w) (firstS c.a 1)) φ c.finIdx (.inl rfl) f
  simp only [Pi.one_apply, map_one] at this
  exact this
lemma levelOperator_inl₃ {A : Type} [CommRing A] (ψ : OE c.E →+* A) (χ : ∀ v : Pl c.L, Fin c.a → Fv v → A) (j : d.JT) :
    d.OpQ A ψ χ (.inl j) = c.UnramifiedHeckeOperator₂ A j.1.1.1 := rfl
lemma levelOperator_inr₃ {A : Type} [CommRing A] (ψ : OE c.E →+* A) (χ : ∀ v : Pl c.L, Fin c.a → Fv v → A) (i : Fin d.q) :
    d.OpQ A ψ χ (.inr i) = d.Vop A ψ χ i := rfl
lemma map_levelOperator₃ {A A' : Type} [CommRing A] [CommRing A'] (ψ : OE c.E →+* A) (χ : ∀ v : Pl c.L, Fin c.a → Fv v → A)
    (φ : A →+* A') (j : d.JT ⊕ Fin d.q) (f : c.Γ → c.ι → A) :
    pf φ (d.OpQ A ψ χ j f) = d.OpQ A' (φ.comp ψ) (fun v j y => φ (χ v j y)) j (pf φ f) := by
  rcases j with j | i
  · rw [levelOperator_inl₃, levelOperator_inl₃]
    exact map_heckeOperator₃ φ _ f
  · rw [levelOperator_inr₃, levelOperator_inr₃]
    simp only [Vop, LinearMap.sum_apply, LinearMap.smul_apply]
    rw [IntegralEigenvalues₂.mapCoeff_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [IntegralEigenvalues₂.pf_smul, changeCoeff_doubleCoset_hecke c.D c.ι A A' _ _ _ _ φ c.finIdx (.inr ⟨_, rfl⟩) f]
    have : (fun h => φ (chB (d.w i) (d.bQ (d.w i)) (χ (d.w i)) h)) =
        chB (d.w i) (d.bQ (d.w i)) (fun j y => φ (χ (d.w i) j y)) := by
      funext h; simp [chB, map_prod]
    rw [this]
    rfl
lemma map_mem_levelForms₃ (k : c.κ) {A A' : Type} [CommRing A] [CommRing A'] (ψ : OE c.E →+* A)
    (χ : ∀ v : Pl c.L, Fin c.a → Fv v → A) (φ : A →+* A') (f : c.Γ → c.ι → A) (hf : f ∈ d.ResidualTaylorWilesLevelForms k A ψ χ) :
    pf φ f ∈ d.ResidualTaylorWilesLevelForms k A' (φ.comp ψ) (fun v j y => φ (χ v j y)) := by
  have := forms_map₂ c.Δ _ _ φ f hf
  rw [ResidualTaylorWilesLevelForms, GroupRingTwist.levelForms_eq_algebraicForms_twist]
  convert this using 2
  funext g
  have := GroupRingTwist.twistedRep_map c.D φ d.TaylorWilesPlaceSet d.bQ χ (fun g => (c.τ k g).map ψ) g
  rw [show (∏ w ∈ d.TaylorWilesPlaceSet, chB w (d.bQ w) (χ w) (c.D.p w g⁻¹)) • (c.τ k g).map ψ =
    GroupRingTwist.twG c.D d.TaylorWilesPlaceSet d.bQ χ (fun g => (c.τ k g).map ψ) g from rfl, this]
  congr 1
lemma comm_apart (A : Type) [CommRing A] {w w' : Pl c.L} (hw : Gd c.F c.T w) (hw' : Gd c.F c.T w')
    (ap : Apart c.F w w') (V : Subgroup (Gv w c.a)) (V' : Subgroup (Gv w' c.a)) (ψ : Gv w c.a → A)
    (ψ' : Gv w' c.a → A) (g : Gv w c.a) (g' : Gv w' c.a) (hV : V = Kx w c.a ∨ ∃ b, V = Par w b) :
    Commute (hkR (c.D.tr w A c.ι) V V ψ g) (hkR (c.D.tr w' A c.ι) V' V' ψ' g') :=
  LinearMap.ext fun f => (c.hkC c.a c.F c.L c.T c.Γ c.U c.D c.ι A A w w' V V' ψ ψ' g g' (RingHom.id A)
    c.finIdx hw hw' ap hV).1 f
lemma commute_heckeOperator_vOperator₂ {A : Type} [CommRing A] (ψ : OE c.E →+* A) (χ : ∀ v : Pl c.L, Fin c.a → Fv v → A) (j : d.JT)
    (i : Fin d.q) : Commute (c.UnramifiedHeckeOperator₂ A j.1.1.1) (d.Vop A ψ χ i) := by
  refine Commute.sum_right _ _ _ fun m _ => Commute.smul_right ?_ _
  exact comm_apart A j.1.2.1 (d.taylorWilesPlace_good₃ i) (j.2 _ (d.mem_taylorWilesPlaceSet_iff.2 ⟨i, rfl⟩)) _ _ _ _ _ _ (.inl rfl)
lemma commute_vOperator_vOperator₂ {A : Type} [CommRing A] (ψ : OE c.E →+* A) (χ : ∀ v : Pl c.L, Fin c.a → Fv v → A) (i i' : Fin d.q) :
    Commute (d.Vop A ψ χ i) (d.Vop A ψ χ i') := by
  by_cases e : i = i'
  · subst e; exact Commute.refl _
  refine Commute.sum_right _ _ _ fun m _ => Commute.smul_right ?_ _
  refine Commute.sum_left _ _ _ fun m' _ => Commute.smul_left ?_ _
  exact comm_apart A (d.taylorWilesPlace_good₃ i) (d.taylorWilesPlace_good₃ i') (d.w_apart i i' (Ne.symm e)) _ _ _ _ _ _ (.inr ⟨_, rfl⟩)
lemma TT_comm (k : c.κ) (j j' : d.JT) (f : c.Γ → c.ι → PolarisedDeformation.DiamondGroupRing c.E d.q d.N) (hf : f ∈ d.ResidualTaylorWilesLevelForms k _ d.alg d.χA) :
    c.UnramifiedHeckeOperator₂ _ j.1.1.1 (c.UnramifiedHeckeOperator₂ _ j'.1.1.1 f) = c.UnramifiedHeckeOperator₂ _ j'.1.1.1 (c.UnramifiedHeckeOperator₂ _ j.1.1.1 f) := by
  funext x i
  rw [← sub_eq_zero]
  refine gr_sep c.E d.q d.N _ fun ψ => ?_
  let ψ' : PolarisedDeformation.DiamondGroupRing c.E d.q d.N →+* Ql c.l := ψ.toRingHom
  have e0 : ψ'.comp d.alg = io c.E := by
    ext o; exact ψ.commutes o
  have hS : pf ψ' f ∈ c.D.S c.Δ (fun g => (c.τ k g).map (↑)) d.TaylorWilesPlaceSet d.bQ (fun v j y => ψ' (d.χA v j y)) := by
    have := d.map_mem_levelForms₃ k d.alg d.χA ψ' f hf
    rw [e0] at this
    exact this
  have hp := (c.𝒜 k).span d.TaylorWilesPlaceSet d.bQ _ (d.q2_adm ψ') hS
  have h1 : ∀ j : d.JT, ∀ x : (c.𝒜 k).X, ∃ s : Ql c.l, ∀ f ∈ (c.𝒜 k).V x ⊓ c.D.S c.Δ (fun g => (c.τ k g).map (↑))
      d.TaylorWilesPlaceSet d.bQ (fun v j y => ψ' (d.χA v j y)), c.UnramifiedHeckeOperator₂ (Ql c.l) j.1.1.1 f = s • f := fun j x =>
    ⟨_, fun f hf => CgE.eig c.D (c.𝒜 k) (d.q2_adm ψ') x j.1.2.1 j.2 j.1.2.2.1 (c.unif_spec _) j.1.2.2.2 hf⟩
  have key := comm_of_pieces _ (c.UnramifiedHeckeOperator₂ (Ql c.l) j.1.1.1) (c.UnramifiedHeckeOperator₂ (Ql c.l) j'.1.1.1) (h1 j) (h1 j') _ hp
  have e1 := congr_fun (congr_fun (((map_heckeOperator₃ ψ' _ _).trans (congr_arg _ (map_heckeOperator₃ ψ' _ f))).trans key) x) i
  have e2 := congr_fun (congr_fun ((map_heckeOperator₃ ψ' j'.1.1.1 (c.UnramifiedHeckeOperator₂ _ j.1.1.1 f)).trans
    (congr_arg _ (map_heckeOperator₃ ψ' j.1.1.1 f))) x) i
  show ψ' _ = 0
  rw [map_sub, sub_eq_zero]
  exact e1.trans e2.symm
def LevelOperatorsBaseChange (A' : Type) [CommRing A'] (φ : PolarisedDeformation.DiamondGroupRing c.E d.q d.N →+* A') : d.JT ⊕ Fin d.q → Module.End A' (c.Γ → c.ι → A') :=
  d.OpQ A' (φ.comp d.alg) (fun v j y => φ (d.χA v j y))
def ResidualBaseChangedLevelForms (k : c.κ) (A' : Type) [CommRing A'] (φ : PolarisedDeformation.DiamondGroupRing c.E d.q d.N →+* A') : Submodule A' (c.Γ → c.ι → A') :=
  d.ResidualTaylorWilesLevelForms k A' (φ.comp d.alg) (fun v j y => φ (d.χA v j y))
lemma levelOperatorsBaseChange_id : d.LevelOperatorsBaseChange _ (RingHom.id _) = d.OpQ _ d.alg d.χA := by
  simp only [LevelOperatorsBaseChange, RingHom.id_comp, RingHom.id_apply]
lemma Sq_id (k : c.κ) : d.ResidualBaseChangedLevelForms k _ (RingHom.id _) = d.ResidualTaylorWilesLevelForms k _ d.alg d.χA := by
  simp only [ResidualBaseChangedLevelForms, RingHom.id_comp, RingHom.id_apply]
lemma levelOperatorsBaseChange_id_comm (k : c.κ) (j j' : d.JT ⊕ Fin d.q) (f : c.Γ → c.ι → PolarisedDeformation.DiamondGroupRing c.E d.q d.N)
    (hf : f ∈ d.ResidualBaseChangedLevelForms k _ (RingHom.id _)) :
    d.LevelOperatorsBaseChange _ (RingHom.id _) j (d.LevelOperatorsBaseChange _ (RingHom.id _) j' f) = d.LevelOperatorsBaseChange _ (RingHom.id _) j' (d.LevelOperatorsBaseChange _ (RingHom.id _) j f) := by
  rw [d.Sq_id] at hf
  rw [d.levelOperatorsBaseChange_id]
  rcases j with j | i <;> rcases j' with j' | i'
  · exact d.TT_comm k j j' f hf
  · exact LinearMap.congr_fun (d.commute_heckeOperator_vOperator₂ d.alg d.χA j i').eq f
  · exact (LinearMap.congr_fun (d.commute_heckeOperator_vOperator₂ d.alg d.χA j' i).eq f).symm
  · exact LinearMap.congr_fun (d.commute_vOperator_vOperator₂ d.alg d.χA i i').eq f
theorem loc_ex (k : c.κ) : ∃ (e : Matrix (Fin (d.TaylorWilesFormsRank k)) (Fin (d.TaylorWilesFormsRank k)) (PolarisedDeformation.DiamondGroupRing c.E d.q d.N)) (m : ℕ)
    (C : Matrix (Fin (d.TaylorWilesFormsRank k)) (Fin m) (PolarisedDeformation.DiamondGroupRing c.E d.q d.N)) (R : Matrix (Fin m) (Fin (d.TaylorWilesFormsRank k)) (PolarisedDeformation.DiamondGroupRing c.E d.q d.N)),
    e ∈ Algebra.adjoin (PolarisedDeformation.DiamondGroupRing c.E d.q d.N) (Set.range fun j => mat (d.bA k) (d.LevelOperatorsBaseChange _ (RingHom.id _) j)) ∧
    R * C = 1 ∧ C * R = e ∧
    ∀ (A' : Type) [CommRing A'] [IsLocalRing A'] (φ : PolarisedDeformation.DiamondGroupRing c.E d.q d.N →+* A'), IsCompleteNoetherianLocal₇ A' → IsLocalHom φ →
      Loc (maximalIdeal A') (d.LevelOperatorsBaseChange A' φ) (fun j => φ (d.alg (d.aQ j))) (d.ResidualBaseChangedLevelForms k A' φ) =
        ↑(Submodule.map (cb fun i => pf φ (d.bA k i)) (LinearMap.range (Matrix.toLin' (C.map φ)))) :=
  loc_free' d.groupRing_completeLocal₃ c.locBC (d.bA k) (d.ResidualBaseChangedLevelForms k) (d.levelBasis_baseChange_spec₂ k) d.LevelOperatorsBaseChange
    (fun A' _ φ j f hf => d.levelOperator_mem_levelForms₃ k A' _ _ (d.q2_adm φ) j f hf)
    (fun A' _ φ j f => d.map_levelOperator₃ _ _ φ j f) (fun j j' f hf => d.levelOperatorsBaseChange_id_comm k j j' f hf) _
end ResidualTaylorWilesLevelData
end
end LR.ResidualHeckeModules
end
end AutomorphyLifting.E
end
