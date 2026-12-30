import Gln.Functoriality.SmallRank.HeckeAlgebras.TaylorWilesSystems.BaseLevelHeckeMatrices
import Gln.Functoriality.SmallRank.GaloisRepresentations.Patching.ResidualData
section
set_option linter.unusedSectionVars false
namespace RankTwoModularityLifting
section
open scoped Matrix Classical NumberField
open IsDedekindDomain IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing
namespace LR.BaseLevelHeckeModules
open _root_.TameTaylorWilesSystems _root_.TameTaylorWilesSystems.TaylorWilesLevels
export _root_.TameTaylorWilesSystems (Adm HasSameResidualTraces Fv Gd Pl rc)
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
  [finiteIndexType₂ : Finite κ]
  τ : κ → Γ → Matrix ι ι (OE E)
  𝒜 : ∀ k, Aut D Δ E (τ k)
  S : κ → Ideal Zb → Rep a (Ol l) → Prop
  res : LI.Res F L T E ρb
  eig : ∀ g ∈ Gal L, ∀ α, (ρb g).val.charpoly.IsRoot α → α ∈ (rs E).range
  card : 2 ^ a < Nat.card (rs E).range
  cong : ∀ k k', ∀ u ∈ U, ∀ i j, τ k u i j - τ k' u i j ∈ maximalIdeal (OE E)
  hS : ∀ k x Q b χ, Adm F T Q b χ → (𝒜 k).OccursAtLevel₂ Q b χ x → ∀ σ ∈ Lifts (Gal L) ρb,
    AutomorphyLiftingStatement.Iso (Gal L) (gen σ) (gen ((𝒜 k).r x)) → ∀ P ∈ T, S k P σ
  ex : ∃ k x, (𝒜 k).OccursAtLevel₂ ∅ 0 1 x ∧ HasSameResidualTraces L ρb ((𝒜 k).r x)
  formsBaseChange : TameTaylorWilesSystems.T.FormsFiniteFreeBaseChange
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
attribute [instance] Ctx.fct Ctx.nf Ctx.grp Ctx.fin Ctx.deq Ctx.finiteIndexType₂
namespace Ctx
open _root_.TameTaylorWilesSystems.TaylorWilesLevels.Ctx
variable (c : Ctx)
def unif (w : Pl c.L) : (Fv w)ˣ :=
  Units.mk0 (Classical.choose (exists_unif (E := c.L) w)) (by
    intro h; have := Classical.choose_spec (exists_unif (E := c.L) w); rw [h] at this; simp at this; exact WithZero.zero_ne_coe this)
lemma unif_spec (w : Pl c.L) : Unif (c.unif w) := Classical.choose_spec (exists_unif (E := c.L) w)
def J0 : Type := {j : Pl c.L × Ideal Zb × G // Gd c.F c.T j.1 ∧ Ov j.1 j.2.1 ∧ IsFrob c.L j.2.1 j.2.2}
def SphericalHeckeEnd (A : Type) [CommRing A] (w : Pl c.L) : Module.End A (c.Γ → c.ι → A) :=
  hkR (c.D.tr w A c.ι) (Kx w c.a) (Kx w c.a) 1 (diagonalPowerOnSet (c.unif w) (firstS c.a 1))
end Ctx
end
end LR.BaseLevelHeckeModules
end
section
open scoped Matrix Classical NumberField
open IsDedekindDomain IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing
namespace LR.BaseLevelHeckeModules
open _root_.TameTaylorWilesSystems _root_.TameTaylorWilesSystems.TaylorWilesLevels
export _root_.TameTaylorWilesSystems (Adm AlgebraicForms₃ Fv Gd Pl)
noncomputable section
namespace Ctx
open _root_.TameTaylorWilesSystems.TaylorWilesLevels.Ctx
variable (c : Ctx)
theorem exists_basis_forms_baseChange (k : c.κ) : ∃ (d : ℕ) (b : Fin d → c.Γ → c.ι → OE c.E), ∀ (A' : Type) [CommRing A']
    (φ : OE c.E →+* A'), LinearIndependent A' (fun i => pf φ (b i)) ∧
      Submodule.span A' (Set.range fun i => pf φ (b i)) = AlgebraicForms₃ c.Δ c.U fun g => (c.τ k g).map φ := c.formsBaseChange c.Γ (OE c.E) c.ι c.Δ c.U (c.τ k) (c.𝒜 k).rep (c.𝒜 k).small
def D0 (k : c.κ) : ℕ := Classical.choose (c.exists_basis_forms_baseChange k)
def b0 (k : c.κ) : Fin (c.D0 k) → c.Γ → c.ι → OE c.E := Classical.choose (Classical.choose_spec (c.exists_basis_forms_baseChange k))
lemma b0_spec (k : c.κ) (A' : Type) [CommRing A'] (φ : OE c.E →+* A') :
    LinearIndependent A' (fun i => pf φ (c.b0 k i)) ∧
      Submodule.span A' (Set.range fun i => pf φ (c.b0 k i)) = AlgebraicForms₃ c.Δ c.U fun g => (c.τ k g).map φ :=
  Classical.choose_spec (Classical.choose_spec (c.exists_basis_forms_baseChange k)) A' φ
lemma sphericalHeckeEnd_mem_forms (k : c.κ) (A' : Type) [CommRing A'] (φ : OE c.E →+* A') {w : Pl c.L} (hw : Gd c.F c.T w)
    (f : c.Γ → c.ι → A') (hf : f ∈ AlgebraicForms₃ c.Δ c.U fun g => (c.τ k g).map φ) :
    c.SphericalHeckeEnd A' w f ∈ AlgebraicForms₃ c.Δ c.U fun g => (c.τ k g).map φ := by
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
end LR.BaseLevelHeckeModules
end
section
open scoped Matrix Classical NumberField
open IsDedekindDomain IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing
namespace LR.BaseLevelHeckeModules
open _root_.TameTaylorWilesSystems _root_.TameTaylorWilesSystems.TaylorWilesLevels
export _root_.TameTaylorWilesSystems (Adm AlgebraicForms₃ Fv Gd Pl)
export _root_.TameTaylorWilesSystems.TaylorWilesLevels (io mat)
noncomputable section
namespace Ctx
open _root_.TameTaylorWilesSystems.TaylorWilesLevels.Ctx
variable (c : Ctx)
def T0 (k : c.κ) (j : c.J0) : Matrix (Fin (c.D0 k)) (Fin (c.D0 k)) (OE c.E) :=
  mat (c.b0 k) (c.SphericalHeckeEnd (OE c.E) j.1.1)
lemma b0_mem (k : c.κ) (A' : Type) [CommRing A'] (φ : OE c.E →+* A') (i : Fin (c.D0 k)) :
    pf φ (c.b0 k i) ∈ AlgebraicForms₃ c.Δ c.U fun g => (c.τ k g).map φ := by
  rw [← (c.b0_spec k A' φ).2]; exact Submodule.subset_span ⟨i, rfl⟩
lemma sphericalHeckeEnd_basis_mem_span (k : c.κ) (A' : Type) [CommRing A'] (φ : OE c.E →+* A') {w : Pl c.L} (hw : Gd c.F c.T w)
    (i : Fin (c.D0 k)) : c.SphericalHeckeEnd A' w (pf φ (c.b0 k i)) ∈
      Submodule.span A' (Set.range fun i => pf φ (c.b0 k i)) := by
  rw [(c.b0_spec k A' φ).2]; exact c.sphericalHeckeEnd_mem_forms k A' φ hw _ (c.b0_mem k A' φ i)
lemma T0_map (k : c.κ) (j : c.J0) (A' : Type) [CommRing A'] (φ : OE c.E →+* A') :
    (c.T0 k j).map φ = mat (fun i => pf φ (c.b0 k i)) (c.SphericalHeckeEnd A' j.1.1) := by
  have hb := (c.b0_spec k (OE c.E) (RingHom.id _)).1
  refine (mat_map φ ⟨⟨pf φ, by ext; simp [pf]⟩, by intros; ext; simp [pf]⟩ (fun _ _ => by ext; simp [pf]) (c.b0 k) (c.b0_spec k A' φ).1
    (c.SphericalHeckeEnd (OE c.E) j.1.1) (c.SphericalHeckeEnd A' j.1.1) (fun i => c.sphericalHeckeEnd_basis_mem_span k (OE c.E) (RingHom.id _) j.2.1 i) ?_).symm
  intro i
  have := changeCoeff_doubleCoset_hecke c.D c.ι (OE c.E) A' j.1.1 _ 1 (diagonalPowerOnSet (c.unif j.1.1) (firstS c.a 1)) φ c.finIdx (.inl rfl) (c.b0 k i)
  simp only [Pi.one_apply, map_one] at this
  exact this.symm
def P0 (k : c.κ) (x : (c.𝒜 k).X) : Submodule (Ql c.l) (c.Γ → c.ι → Ql c.l) :=
  (c.𝒜 k).V x ⊓ c.D.S c.Δ (fun g => (c.τ k g).map (↑)) ∅ 0 1
lemma admissible_empty_trivial (A : Type) [CommRing A] : Adm c.F c.T (∅ : Finset (Pl c.L)) 0 (1 : ∀ w : Pl c.L, Fin c.a → Fv w → A) :=
  ⟨fun w h => absurd h (Finset.notMem_empty w), fun w h => absurd h (Finset.notMem_empty w)⟩
lemma forms_le_iSup_components (k : c.κ) : (AlgebraicForms₃ c.Δ c.U fun g => (c.τ k g).map (io c.E)) ≤ ⨆ x, c.P0 k x := by
  intro f hf
  have := (c.𝒜 k).span ∅ 0 1 (c.admissible_empty_trivial _)
  exact this (by rw [S_empty]; exact hf)
lemma P0_eig (k : c.κ) (x : (c.𝒜 k).X) (j : c.J0) :
    ∀ f ∈ c.P0 k x, c.SphericalHeckeEnd (Ql c.l) j.1.1 f = (gen ((c.𝒜 k).r x) j.1.2.2⁻¹).val.trace • f := fun f hf =>
  SphericalAtGoodPlaces.eig c.D (c.𝒜 k) (c.admissible_empty_trivial _) x j.2.1 (fun w h => absurd h (Finset.notMem_empty w)) j.2.2.1
    (c.unif_spec j.1.1) j.2.2.2 hf
lemma T0_comm (k : c.κ) (j j' : c.J0) : c.T0 k j * c.T0 k j' = c.T0 k j' * c.T0 k j := by
  apply Matrix.map_injective (f := io c.E) Subtype.val_injective
  simp only
  rw [Matrix.map_mul, Matrix.map_mul, c.T0_map, c.T0_map]
  have hb := (c.b0_spec k (Ql c.l) (io c.E)).1
  have sp := fun (w : Pl c.L) (hw : Gd c.F c.T w) i => c.sphericalHeckeEnd_basis_mem_span k (Ql c.l) (io c.E) hw i
  rw [← mat_mul _ hb _ _ (sp _ j.2.1) (sp _ j'.2.1), ← mat_mul _ hb _ _ (sp _ j'.2.1) (sp _ j.2.1)]
  refine mat_congr _ hb _ _ (fun i => ?_) (fun i => ?_)
  · rw [(c.b0_spec k (Ql c.l) (io c.E)).2]
    exact c.sphericalHeckeEnd_mem_forms k (Ql c.l) (io c.E) j'.2.1 _ (c.sphericalHeckeEnd_mem_forms k (Ql c.l) (io c.E) j.2.1 _ (c.b0_mem k _ _ i))
  · exact comm_of_pieces (c.P0 k) _ _ (fun x => ⟨_, c.P0_eig k x j⟩) (fun x => ⟨_, c.P0_eig k x j'⟩) _
      (c.forms_le_iSup_components k (c.b0_mem k _ _ i))
end Ctx
end
end LR.BaseLevelHeckeModules
end
section
open scoped Matrix Classical NumberField
open IsDedekindDomain IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing
namespace LR.BaseLevelHeckeModules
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
end LR.BaseLevelHeckeModules
end
section
open scoped Matrix Classical NumberField
open IsDedekindDomain IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing
namespace LR.BaseLevelHeckeModules
open _root_.TameTaylorWilesSystems _root_.TameTaylorWilesSystems.TaylorWilesLevels
export _root_.TameTaylorWilesSystems (AlgebraicForms₃)
noncomputable section
namespace Ctx
open _root_.TameTaylorWilesSystems.TaylorWilesLevels.Ctx
variable (c : Ctx)
theorem exists_splitting_idempotent (k : c.κ) : ∃ (d : ℕ) (C : Matrix (Fin (c.D0 k)) (Fin d) (OE c.E))
    (R : Matrix (Fin d) (Fin (c.D0 k)) (OE c.E)), R * C = 1 ∧ C * R = c.e0 k := free_idem (c.e0 k) (c.e0_idem k)
def d0 (k : c.κ) : ℕ := Classical.choose (c.exists_splitting_idempotent k)
def C0 (k : c.κ) : Matrix (Fin (c.D0 k)) (Fin (c.d0 k)) (OE c.E) :=
  Classical.choose (Classical.choose_spec (c.exists_splitting_idempotent k))
def R0 (k : c.κ) : Matrix (Fin (c.d0 k)) (Fin (c.D0 k)) (OE c.E) :=
  Classical.choose (Classical.choose_spec (Classical.choose_spec (c.exists_splitting_idempotent k)))
lemma row_mul_col_eq_one (k : c.κ) : c.R0 k * c.C0 k = 1 :=
  (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (c.exists_splitting_idempotent k)))).1
lemma col_mul_row_eq_idempotent (k : c.κ) : c.C0 k * c.R0 k = c.e0 k :=
  (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (c.exists_splitting_idempotent k)))).2
abbrev kE : Type := ResidueField (OE c.E)
abbrev rE : OE c.E →+* c.kE := residue (OE c.E)
def FmE (k : c.κ) : Submodule c.kE (c.Γ → c.ι → c.kE) := AlgebraicForms₃ c.Δ c.U fun g => (c.τ k g).map c.rE
lemma residualForms_eq (k k' : c.κ) : c.FmE k = c.FmE k' := by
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
end LR.BaseLevelHeckeModules
end
end RankTwoModularityLifting
end
section
set_option linter.unusedSectionVars false
namespace RankTwoModularityLifting
section
open scoped Matrix Classical NumberField
open IsDedekindDomain IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing
namespace LR.BaseLevelHeckeModules
open _root_.TameTaylorWilesSystems _root_.TameTaylorWilesSystems.TaylorWilesLevels
noncomputable section
namespace Ctx
open _root_.TameTaylorWilesSystems.TaylorWilesLevels.Ctx
variable (c : Ctx)
def ResidualLocalisedBaseForms (k : c.κ) : Submodule c.kE (c.Γ → c.ι → c.kE) :=
  c.FmE k ⊓ ⨅ j : c.J0, (c.SphericalHeckeEnd c.kE j.1.1).maxGenEigenspace (c.rE (c.a0 j))
lemma LE_eq (k k' : c.κ) : c.ResidualLocalisedBaseForms k = c.ResidualLocalisedBaseForms k' := by simp only [ResidualLocalisedBaseForms, c.residualForms_eq k k']
lemma mem_LE (k : c.κ) (f : c.Γ → c.ι → c.kE) :
    f ∈ c.ResidualLocalisedBaseForms k ↔ f ∈ Loc (maximalIdeal c.kE) (fun j : c.J0 => c.SphericalHeckeEnd c.kE j.1.1) (fun j => c.rE (c.a0 j))
      (c.FmE k) := by
  rw [loc_field]
  simp only [ResidualLocalisedBaseForms, Submodule.mem_inf, Submodule.mem_iInf, Module.End.mem_maxGenEigenspace]
lemma LE_map (k : c.κ) : c.ResidualLocalisedBaseForms k = Submodule.map (cb fun i => pf c.rE (c.b0 k i))
    (LinearMap.range (Matrix.toLin' ((c.C0 k).map c.rE))) := by
  have hb := (c.b0_spec k c.kE c.rE).1
  have hsp := (c.b0_spec k c.kE c.rE).2
  have hloc := c.e0_loc k c.kE c.rE (cl_field _) inferInstance
  rw [range_idempotent_map_eq_range_factor (c.row_mul_col_eq_one k) (c.col_mul_row_eq_idempotent k)] at hloc
  ext f
  constructor
  · intro hf
    have hS : f ∈ c.FmE k := (c.mem_LE k f).1 hf |>.1
    rw [FmE, ← hsp, ← range_basisCombination] at hS
    obtain ⟨x, rfl⟩ := hS
    refine ⟨x, ?_, rfl⟩
    rw [← hloc]
    have := (basisCombination_mem_localization_iff (maximalIdeal c.kE) _ hb (fun j : c.J0 => c.SphericalHeckeEnd c.kE j.1.1) (fun j => c.rE (c.a0 j))
      (fun j i => c.sphericalHeckeEnd_basis_mem_span k c.kE c.rE j.2.1 i) x).1 (by rw [hsp]; exact (c.mem_LE k _).1 hf)
    simpa only [c.T0_map] using this
  · rintro ⟨x, hx, rfl⟩
    rw [← hloc] at hx
    rw [c.mem_LE k, FmE, ← hsp]
    refine (basisCombination_mem_localization_iff (maximalIdeal c.kE) _ hb (fun j : c.J0 => c.SphericalHeckeEnd c.kE j.1.1) (fun j => c.rE (c.a0 j))
      (fun j i => c.sphericalHeckeEnd_basis_mem_span k c.kE c.rE j.2.1 i) x).2 ?_
    simpa only [c.T0_map] using hx
lemma finrank_LE (k : c.κ) : Module.finrank c.kE (c.ResidualLocalisedBaseForms k) = c.d0 k := by
  have hb := (c.b0_spec k c.kE c.rE).1
  rw [c.LE_map k, ← LinearMap.range_comp]
  have inj : Function.Injective ((cb fun i => pf c.rE (c.b0 k i)) ∘ₗ Matrix.toLin' ((c.C0 k).map c.rE)) :=
    fun x y h => inj_C (c.row_mul_col_eq_one k) c.rE (cb_injective_of_linearIndependent _ hb h)
  rw [LinearMap.finrank_range_of_inj inj]
  simp
end Ctx
end
end LR.BaseLevelHeckeModules
end
section
open scoped Matrix Classical NumberField
open IsDedekindDomain IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing
namespace LR.BaseLevelHeckeModules
open _root_.TameTaylorWilesSystems _root_.TameTaylorWilesSystems.TaylorWilesLevels
noncomputable section
namespace Ctx
open _root_.TameTaylorWilesSystems.TaylorWilesLevels.Ctx
variable (c : Ctx)
def k₀ : c.κ := Classical.choose c.ex
def dd : ℕ := c.d0 c.k₀
instance fdLE (k : c.κ) : FiniteDimensional c.kE (c.ResidualLocalisedBaseForms k) := by
  rw [c.LE_map k]; infer_instance
lemma d0_eq (k : c.κ) : c.d0 k = c.dd := by
  rw [dd, ← c.finrank_LE, ← c.finrank_LE, c.LE_eq]
def γB : Module.Basis (Fin c.dd) c.kE (c.ResidualLocalisedBaseForms c.k₀) :=
  Module.finBasisOfFinrankEq c.kE (c.ResidualLocalisedBaseForms c.k₀) (c.finrank_LE c.k₀)
def γ (i : Fin c.dd) : c.Γ → c.ι → c.kE := c.γB i
lemma residual_basis_linearIndependent : LinearIndependent c.kE c.γ :=
  c.γB.linearIndependent.map' (c.ResidualLocalisedBaseForms c.k₀).subtype (Submodule.ker_subtype _)
lemma γ_mem (k : c.κ) (i : Fin c.dd) : c.γ i ∈ c.ResidualLocalisedBaseForms k := by rw [c.LE_eq k c.k₀]; exact (c.γB i).2
lemma z_ex (k : c.κ) (i : Fin c.dd) : ∃ z : Fin (c.d0 k) → c.kE,
    cb (fun m => pf c.rE (c.b0 k m)) ((c.C0 k).map c.rE *ᵥ z) = c.γ i := by
  have := c.γ_mem k i
  rw [c.LE_map k] at this
  obtain ⟨_, ⟨z, rfl⟩, h⟩ := this
  exact ⟨z, h⟩
def zl (k : c.κ) (i : Fin c.dd) (m : Fin (c.d0 k)) : OE c.E :=
  Classical.choose (residue_surjective (Classical.choose (c.z_ex k i) m))
lemma residue_basisLift_eq_choose (k : c.κ) (i : Fin c.dd) : (fun m => c.rE (c.zl k i m)) = Classical.choose (c.z_ex k i) :=
  funext fun m => Classical.choose_spec (residue_surjective (Classical.choose (c.z_ex k i) m))
def C0' (k : c.κ) : Matrix (Fin (c.D0 k)) (Fin c.dd) (OE c.E) := c.C0 k * Matrix.of fun m i => c.zl k i m
lemma baseIdempotent_mul_basisMatrix (k : c.κ) : c.e0 k * c.C0' k = c.C0' k := by
  rw [C0', ← c.col_mul_row_eq_idempotent k, Matrix.mul_assoc, ← Matrix.mul_assoc (c.R0 k), c.row_mul_col_eq_one k, Matrix.one_mul]
lemma basisComb_incl_mulVec (k : c.κ) (v : Fin c.dd → c.kE) :
    cb (fun m => pf c.rE (c.b0 k m)) ((c.C0' k).map c.rE *ᵥ v) = cb c.γ v := by
  have hz : ∀ i, cb (fun m => pf c.rE (c.b0 k m)) ((c.C0 k).map c.rE *ᵥ fun m => c.rE (c.zl k i m)) = c.γ i :=
    fun i => by rw [c.residue_basisLift_eq_choose]; exact Classical.choose_spec (c.z_ex k i)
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
  exact cb_injective_of_linearIndependent _ c.residual_basis_linearIndependent this
theorem exists_leftInverse_basisMatrix_mul_eq_idempotent (k : c.κ) : ∃ R' : Matrix (Fin c.dd) (Fin (c.D0 k)) (OE c.E), R' * c.C0' k = 1 ∧
    c.C0' k * R' = c.e0 k :=
  rebase (c.e0 k) (c.C0 k) (c.R0 k) (c.row_mul_col_eq_one k) (c.col_mul_row_eq_idempotent k) (c.C0' k) (c.baseIdempotent_mul_basisMatrix k) (c.d0_eq k).symm (c.C0'_inj k)
def R0' (k : c.κ) : Matrix (Fin c.dd) (Fin (c.D0 k)) (OE c.E) := Classical.choose (c.exists_leftInverse_basisMatrix_mul_eq_idempotent k)
lemma latticeRow_mul_latticeCol_eq_one (k : c.κ) : c.R0' k * c.C0' k = 1 := (Classical.choose_spec (c.exists_leftInverse_basisMatrix_mul_eq_idempotent k)).1
lemma latticeCol_mul_latticeRow_eq_idempotent (k : c.κ) : c.C0' k * c.R0' k = c.e0 k := (Classical.choose_spec (c.exists_leftInverse_basisMatrix_mul_eq_idempotent k)).2
def LocalisedLatticeHeckeMatrix (k : c.κ) (j : c.J0) : Matrix (Fin c.dd) (Fin c.dd) (OE c.E) := c.R0' k * c.T0 k j * c.C0' k
lemma incl_mul_heckeMatrix (k : c.κ) (j : c.J0) : c.C0' k * c.LocalisedLatticeHeckeMatrix k j = c.T0 k j * c.C0' k := by
  rw [LocalisedLatticeHeckeMatrix, ← Matrix.mul_assoc, ← Matrix.mul_assoc, c.latticeCol_mul_latticeRow_eq_idempotent k, c.e0_comm k j, Matrix.mul_assoc, c.baseIdempotent_mul_basisMatrix k]
end Ctx
end
end LR.BaseLevelHeckeModules
end
section
open scoped Matrix Classical NumberField TensorProduct
open IsDedekindDomain IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing
namespace LR.BaseLevelHeckeModules
open _root_.TameTaylorWilesSystems _root_.TameTaylorWilesSystems.TaylorWilesLevels
export _root_.TameTaylorWilesSystems.TaylorWilesLevels (io)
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
lemma baseChange_embedding_eq_basisMatrix_mulVec (k : c.κ) (w : Ql c.l ⊗[OE c.E] (Fin c.dd → OE c.E)) :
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
end LR.BaseLevelHeckeModules
end
section
open scoped Matrix Classical NumberField
open IsDedekindDomain IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing
namespace LR.BaseLevelHeckeModules
open _root_.TameTaylorWilesSystems _root_.TameTaylorWilesSystems.TaylorWilesLevels
export _root_.TameTaylorWilesSystems (HasSameResidualTraces Gd Pl)
noncomputable section
namespace Ctx
open _root_.TameTaylorWilesSystems.TaylorWilesLevels.Ctx
variable (c : Ctx)
lemma residualRep_irreducible₂ : Irr (Gal c.L) c.ρb := fun V hV =>
  c.res.irr V fun h hh v hv => hV h hh.1 v hv
lemma apos : 0 < c.a := c.res.pos
lemma lift_of_cg (r : Rep c.a (Ol c.l)) (hr : IsRep (Gal c.L) r) (hc : HasSameResidualTraces c.L c.ρb r) :
    ∃ X : GL (Fin c.a) (Ol c.l), cj X r ∈ Lifts (Gal c.L) c.ρb :=
  c.lift c.l c.a (Gal c.L) c.ρb r c.apos c.res.ovr.1 c.residualRep_irreducible₂ hr hc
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
end LR.BaseLevelHeckeModules
end
section
open scoped Matrix Classical NumberField TensorProduct
open IsDedekindDomain IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing
namespace LR.BaseLevelHeckeModules
open _root_.TameTaylorWilesSystems _root_.TameTaylorWilesSystems.TaylorWilesLevels
export _root_.TameTaylorWilesSystems (AlgebraicForms₃)
export _root_.TameTaylorWilesSystems.TaylorWilesLevels (io mat_spec)
noncomputable section
namespace Ctx
open _root_.TameTaylorWilesSystems.TaylorWilesLevels.Ctx
variable (c : Ctx)
def cbQ (k : c.κ) : (Fin (c.D0 k) → Ql c.l) →ₗ[Ql c.l] (c.Γ → c.ι → Ql c.l) :=
  cb fun i => pf (io c.E) (c.b0 k i)
lemma rationalCombination_injective (k : c.κ) : Function.Injective (c.cbQ k) := cb_injective_of_linearIndependent _ (c.b0_spec k _ (io c.E)).1
lemma range_rationalCombination_eq_forms (k : c.κ) : LinearMap.range (c.cbQ k) = AlgebraicForms₃ c.Δ c.U fun g => (c.τ k g).map (io c.E) :=
  (range_basisCombination _).trans (c.b0_spec k _ (io c.E)).2
lemma P0_le (k : c.κ) (x : (c.𝒜 k).X) : c.P0 k x ≤ LinearMap.range (c.cbQ k) := by
  rw [c.range_rationalCombination_eq_forms]
  intro f hf
  have := hf.2
  rw [S_empty] at this
  exact this
def PieceInCoordinates (k : c.κ) (x : (c.𝒜 k).X) : Submodule (Ql c.l) (Fin (c.D0 k) → Ql c.l) := (c.P0 k x).comap (c.cbQ k)
def μ0 (k : c.κ) (x : (c.𝒜 k).X) (j : c.J0) : Ql c.l := (gen ((c.𝒜 k).r x) j.1.2.2⁻¹).val.trace
lemma heckeMatrix_mulVec_of_mem_pieceInCoordinates (k : c.κ) (x : (c.𝒜 k).X) : ∀ z ∈ c.PieceInCoordinates k x, ∀ j,
    (c.T0 k j).map (io c.E) *ᵥ z = c.μ0 k x j • z := by
  intro z hz j
  apply c.rationalCombination_injective k
  have h1 := mat_spec (fun i => pf (io c.E) (c.b0 k i)) (c.SphericalHeckeEnd (Ql c.l) j.1.1)
    (fun i => c.sphericalHeckeEnd_basis_mem_span k _ (io c.E) j.2.1 i) z
  rw [← c.T0_map] at h1
  rw [cbQ, h1, map_smul]
  exact c.P0_eig k x j _ hz
lemma exists_finset_top_le_iSup_pieceInCoordinates (k : c.κ) : ∃ s : Finset (c.𝒜 k).X, (⊤ : Submodule (Ql c.l) (Fin (c.D0 k) → Ql c.l)) ≤
    ⨆ x ∈ s, c.PieceInCoordinates k x := by
  have hfg : (AlgebraicForms₃ c.Δ c.U fun g => (c.τ k g).map (io c.E)).FG := by
    rw [← c.range_rationalCombination_eq_forms, LinearMap.range_eq_map]
    exact (Module.Finite.fg_top (R := Ql c.l) (M := Fin (c.D0 k) → Ql c.l)).map _
  obtain ⟨s, hs⟩ := exists_finset_le _ hfg (c.P0 k) (c.forms_le_iSup_components k)
  refine ⟨s, fun z _ => comap_iSup_le _ (c.rationalCombination_injective k) _ (c.P0_le k) s ?_⟩
  rw [Submodule.mem_comap]
  apply hs
  rw [← c.range_rationalCombination_eq_forms]; exact ⟨z, rfl⟩
def s0 (k : c.κ) : Finset (c.𝒜 k).X := Classical.choose (c.exists_finset_top_le_iSup_pieceInCoordinates k)
lemma s0_spec (k : c.κ) : (⊤ : Submodule (Ql c.l) (Fin (c.D0 k) → Ql c.l)) ≤ ⨆ x ∈ c.s0 k, c.PieceInCoordinates k x :=
  Classical.choose_spec (c.exists_finset_top_le_iSup_pieceInCoordinates k)
lemma pieces0 (k : c.κ) :
    (∀ x, (∀ j, ‖c.μ0 k x j - (c.a0 j : Ql c.l)‖ < 1) → ∀ z ∈ c.PieceInCoordinates k x, (c.e0 k).map (io c.E) *ᵥ z = z) ∧
    LinearMap.range (Matrix.toLin' ((c.e0 k).map (io c.E))) ≤
      ⨆ x ∈ (c.s0 k).filter (fun x => c.PieceInCoordinates k x ≠ ⊥ ∧ ∀ j, ‖c.μ0 k x j - (c.a0 j : Ql c.l)‖ < 1), c.PieceInCoordinates k x :=
  pieces_range c.E c.res.fd (c.T0 k) c.a0 (c.e0 k) (c.e0_adj k) (c.e0_idem k) (c.e0_loc k) (c.PieceInCoordinates k) (c.μ0 k)
    (c.heckeMatrix_mulVec_of_mem_pieceInCoordinates k) (c.s0 k) (c.s0_spec k)
end Ctx
end
end LR.BaseLevelHeckeModules
end
end RankTwoModularityLifting
end
section
set_option linter.unusedSectionVars false
namespace RankTwoModularityLifting
section
open scoped Matrix Classical NumberField TensorProduct
open IsDedekindDomain IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing
namespace LR.BaseLevelHeckeModules
open _root_.TameTaylorWilesSystems _root_.TameTaylorWilesSystems.TaylorWilesLevels
export _root_.TameTaylorWilesSystems (HasSameResidualTraces)
export _root_.TameTaylorWilesSystems.TaylorWilesLevels (io)
noncomputable section
namespace Ctx
open _root_.TameTaylorWilesSystems.TaylorWilesLevels.Ctx
variable (c : Ctx)
def X0 (k : c.κ) : Type :=
  {x // x ∈ (c.s0 k).filter (fun x => c.PieceInCoordinates k x ≠ ⊥ ∧ ∀ j, ‖c.μ0 k x j - (c.a0 j : Ql c.l)‖ < 1)}
instance (k : c.κ) : Finite (c.X0 k) := by unfold X0; infer_instance
lemma norm_eigenvalue_sub_lt_one_of_basePoint (k : c.κ) (x : c.X0 k) : ∀ j, ‖c.μ0 k x.1 j - (c.a0 j : Ql c.l)‖ < 1 :=
  (Finset.mem_filter.1 x.2).2.2
lemma pieceInCoordinates_basePoint_ne_bot (k : c.κ) (x : c.X0 k) : c.PieceInCoordinates k x.1 ≠ ⊥ := (Finset.mem_filter.1 x.2).2.1
lemma res_trace_of_close (r : Rep c.a (Ol c.l)) (j : c.J0)
    (h : ‖(gen r j.1.2.2⁻¹).val.trace - (c.a0 j : Ql c.l)‖ < 1) :
    (red r j.1.2.2⁻¹).val.trace = (c.ρb j.1.2.2⁻¹).val.trace := by
  rw [← c.a0_spec j, ReducedTraces.trace_red]
  have : ((c.a0 j : Ql c.l)) = ((⟨(c.a0 j : Ql c.l), (c.a0 j).2.2⟩ : Ol c.l) : Ql c.l) := rfl
  rw [ReducedTraces.trace_gen, this] at h
  exact (ReducedTraces.res_eq_iff _ _).2 h
lemma basePoint_congruent_residualRep (k : c.κ) (x : c.X0 k) : HasSameResidualTraces c.L c.ρb ((c.𝒜 k).r x.1) :=
  c.cg_of_close _ ((c.𝒜 k).cont x.1) ∅ fun w P φ hw hP _ hφ =>
    c.res_trace_of_close _ ⟨(w, P, φ), hw, hP, hφ⟩ (c.norm_eigenvalue_sub_lt_one_of_basePoint k x ⟨(w, P, φ), hw, hP, hφ⟩)
def LiftConjugatingMatrix₂ (k : c.κ) (x : c.X0 k) : GL (Fin c.a) (Ol c.l) :=
  Classical.choose (c.lift_of_cg _ ((c.𝒜 k).cont x.1) (c.basePoint_congruent_residualRep k x))
def rr (k : c.κ) (x : c.X0 k) : Rep c.a (Ol c.l) := cj (c.LiftConjugatingMatrix₂ k x) ((c.𝒜 k).r x.1)
lemma basePointRep_mem_lifts (k : c.κ) (x : c.X0 k) : c.rr k x ∈ Lifts (Gal c.L) c.ρb :=
  Classical.choose_spec (c.lift_of_cg _ ((c.𝒜 k).cont x.1) (c.basePoint_congruent_residualRep k x))
def GoodGeometricFrobenii : Set G := {g | ∃ j : c.J0, g = j.1.2.2⁻¹}
lemma goodGeometricFrobenii_subset_gal : c.GoodGeometricFrobenii ⊆ Gal c.L := by
  rintro _ ⟨j, rfl⟩; exact inv_mem (c.frob_gal j)
lemma gal_subset_closure_goodGeometricFrobenii : (Gal c.L : Set G) ⊆ closure c.GoodGeometricFrobenii :=
  c.splitDense c.F c.L c.T ∅ (closure c.GoodGeometricFrobenii) c.res.cm isClosed_closure fun w P φ hw hP _ hφ =>
    subset_closure ⟨⟨(w, P, φ), hw, hP, hφ⟩, rfl⟩
def t00 (k : c.κ) (g : G) : Module.End (OE c.E) (Fin c.dd → OE c.E) :=
  if h : ∃ j : c.J0, g = j.1.2.2⁻¹ then Matrix.toLin' (c.LocalisedLatticeHeckeMatrix k (Classical.choose h)) else 0
def FrobeniusHeckeEnd (k : c.κ) (g : G) : Module.End (Ql c.l) (Fin (c.D0 k) → Ql c.l) :=
  if h : ∃ j : c.J0, g = j.1.2.2⁻¹ then Matrix.toLin' ((c.T0 k (Classical.choose h)).map (io c.E)) else 0
lemma baseChange_embedding_injective (k : c.κ) : Function.Injective (jQ (c.j0 k)) := by
  intro w w' h
  rw [c.baseChange_embedding_eq_basisMatrix_mulVec, c.baseChange_embedding_eq_basisMatrix_mulVec] at h
  exact (TensorProduct.piScalarRight (OE c.E) (Ql c.l) (Ql c.l) (Fin c.dd)).injective
    (inj_C (c.latticeRow_mul_latticeCol_eq_one k) (io c.E) h)
lemma range_baseChange_embedding_eq_range_basisMatrix (k : c.κ) : LinearMap.range (jQ (c.j0 k)) = LinearMap.range (Matrix.toLin' ((c.C0' k).map (io c.E))) := by
  ext z
  constructor
  · rintro ⟨w, rfl⟩; rw [c.baseChange_embedding_eq_basisMatrix_mulVec]; exact ⟨_, rfl⟩
  · rintro ⟨v, rfl⟩
    refine ⟨(TensorProduct.piScalarRight (OE c.E) (Ql c.l) (Ql c.l) (Fin c.dd)).symm v, ?_⟩
    rw [c.baseChange_embedding_eq_basisMatrix_mulVec, LinearEquiv.apply_symm_apply, Matrix.toLin'_apply]
lemma pieceInCoordinates_le_range_embedding (k : c.κ) (x : c.X0 k) : c.PieceInCoordinates k x.1 ≤ LinearMap.range (jQ (c.j0 k)) := by
  intro z hz
  rw [c.range_baseChange_embedding_eq_range_basisMatrix, ← range_idempotent_map_eq_range_factor (c.latticeRow_mul_latticeCol_eq_one k) (c.latticeCol_mul_latticeRow_eq_idempotent k)]
  refine ⟨z, ?_⟩
  rw [Matrix.toLin'_apply]
  exact (c.pieces0 k).1 x.1 (c.norm_eigenvalue_sub_lt_one_of_basePoint k x) z hz
lemma range_embedding_le_iSup_pieceInCoordinates (k : c.κ) : LinearMap.range (jQ (c.j0 k)) ≤ ⨆ x : c.X0 k, c.PieceInCoordinates k x.1 := by
  rw [c.range_baseChange_embedding_eq_range_basisMatrix, ← range_idempotent_map_eq_range_factor (c.latticeRow_mul_latticeCol_eq_one k) (c.latticeCol_mul_latticeRow_eq_idempotent k)]
  refine (c.pieces0 k).2.trans (iSup₂_le fun x hx => ?_)
  exact le_iSup (fun x : c.X0 k => c.PieceInCoordinates k x.1) ⟨x, hx⟩
end Ctx
end
end LR.BaseLevelHeckeModules
end
section
open scoped Matrix Classical NumberField TensorProduct
open IsDedekindDomain IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing
namespace LR.BaseLevelHeckeModules
open _root_.TameTaylorWilesSystems _root_.TameTaylorWilesSystems.TaylorWilesLevels
export _root_.TameTaylorWilesSystems.TaylorWilesLevels (io trace_generic_conj)
noncomputable section
namespace Ctx
open _root_.TameTaylorWilesSystems.TaylorWilesLevels.Ctx
variable (c : Ctx)
lemma hc0 (k : c.κ) : ∀ g ∈ c.GoodGeometricFrobenii, ∀ m, c.j0 k (c.t00 k g m) = c.FrobeniusHeckeEnd k g (c.j0 k m) := by
  rintro g hg m
  have h : ∃ j : c.J0, g = j.1.2.2⁻¹ := hg
  simp only [t00, FrobeniusHeckeEnd, dif_pos h, Matrix.toLin'_apply, j0, LinearMap.coe_mk, AddHom.coe_mk]
  have e1 : (fun i => ((c.LocalisedLatticeHeckeMatrix k (Classical.choose h) *ᵥ m) i : Ql c.l)) =
      (c.LocalisedLatticeHeckeMatrix k (Classical.choose h)).map (io c.E) *ᵥ fun i => (m i : Ql c.l) := by
    ext i; exact RingHom.map_mulVec (io c.E) _ m i
  rw [e1, Matrix.mulVec_mulVec, ← Matrix.map_mul, c.incl_mul_heckeMatrix, Matrix.map_mul, ← Matrix.mulVec_mulVec]
lemma frobeniusHeckeEnd_apply_eq_trace_smul (k : c.κ) : ∀ g ∈ c.GoodGeometricFrobenii, ∀ x : c.X0 k, ∀ v ∈ c.PieceInCoordinates k x.1,
    c.FrobeniusHeckeEnd k g v = (gen (c.rr k x) g).val.trace • v := by
  rintro g hg x v hv
  have h : ∃ j : c.J0, g = j.1.2.2⁻¹ := hg
  simp only [FrobeniusHeckeEnd, dif_pos h, Matrix.toLin'_apply]
  rw [c.heckeMatrix_mulVec_of_mem_pieceInCoordinates k x.1 v hv, μ0, rr, trace_generic_conj, ← Classical.choose_spec h]
theorem t0_ex (k : c.κ) : ∃ t : G → Module.End (OE c.E) (Fin c.dd → OE c.E), (∀ g ∈ c.GoodGeometricFrobenii, t g = c.t00 k g) ∧
      (∀ g ∈ Gal c.L, ∀ x : c.X0 k, ∀ w ∈ (c.PieceInCoordinates k x.1).comap (jQ (c.j0 k)),
        (t g).baseChange (Ql c.l) w = (gen (c.rr k x) g).val.trace • w) ∧
      ∀ g ∈ Gal c.L, ∀ n : ℕ, ∃ U ∈ nhds g, ∀ g' ∈ U, g' ∈ Gal c.L → ∀ m, ∃ m',
        t g' m - t g m = ((c.l : OE c.E) ^ n) • m' :=
  exists_extension_hecke_operators c.hmext c.res.fd c.L (c.rr k) (c.j0 k) (c.baseChange_embedding_injective k) (fun x : c.X0 k => c.PieceInCoordinates k x.1) (c.pieceInCoordinates_le_range_embedding k)
    (c.range_embedding_le_iSup_pieceInCoordinates k) (c.t00 k) (c.FrobeniusHeckeEnd k) c.GoodGeometricFrobenii c.goodGeometricFrobenii_subset_gal c.gal_subset_closure_goodGeometricFrobenii (fun x => (c.basePointRep_mem_lifts k x).1) (c.hc0 k)
    (c.frobeniusHeckeEnd_apply_eq_trace_smul k)
def t0 (k : c.κ) : G → Module.End (OE c.E) (Fin c.dd → OE c.E) := Classical.choose (c.t0_ex k)
lemma t0_Dn (k : c.κ) : ∀ g ∈ c.GoodGeometricFrobenii, c.t0 k g = c.t00 k g := (Classical.choose_spec (c.t0_ex k)).1
lemma t0_act (k : c.κ) : ∀ g ∈ Gal c.L, ∀ x : c.X0 k, ∀ w ∈ (c.PieceInCoordinates k x.1).comap (jQ (c.j0 k)),
    (c.t0 k g).baseChange (Ql c.l) w = (gen (c.rr k x) g).val.trace • w :=
  (Classical.choose_spec (c.t0_ex k)).2.1
lemma t0_cont (k : c.κ) : ∀ g ∈ Gal c.L, ∀ n : ℕ, ∃ U ∈ nhds g, ∀ g' ∈ U, g' ∈ Gal c.L → ∀ m, ∃ m',
    c.t0 k g' m - c.t0 k g m = ((c.l : OE c.E) ^ n) • m' :=
  (Classical.choose_spec (c.t0_ex k)).2.2
def M0 (k : c.κ) : PolarisedDeformation.HeckeModule c.E (Gal c.L) c.a (Fin c.dd → OE c.E) where
  X := c.X0 k
  fin := inferInstance
  r := c.rr k
  W x := (c.PieceInCoordinates k x.1).comap (jQ (c.j0 k))
  top := iSup_comap_eq_top (c.j0 k) (c.baseChange_embedding_injective k) (fun x : c.X0 k => c.PieceInCoordinates k x.1) (c.pieceInCoordinates_le_range_embedding k) (c.range_embedding_le_iSup_pieceInCoordinates k)
  ne x := comap_ne_bot (c.j0 k) _ (c.pieceInCoordinates_le_range_embedding k x) (c.pieceInCoordinates_basePoint_ne_bot k x)
  t := c.t0 k
  act := c.t0_act k
end Ctx
end
end LR.BaseLevelHeckeModules
end
section
open scoped Matrix Classical NumberField
open IsDedekindDomain IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing
namespace LR.BaseLevelHeckeModules
open _root_.TameTaylorWilesSystems _root_.TameTaylorWilesSystems.TaylorWilesLevels
export _root_.TameTaylorWilesSystems (HasSameResidualTraces Gd)
noncomputable section
def BaseLevelRankPos₃ (c : Ctx) : Prop := 0 < c.dd
def M0Base (c : Ctx) : Prop := ∀ k x, PolarisedDeformation.GPt c.F c.L c.T c.ρb (Fin.elim0 : Fin 0 → Ideal Zb) ((c.M0 k).r x)
def BaseLevelOccurrence (c : Ctx) : Prop := ∀ k, (∀ z, ∃ x, (c.𝒜 k).OccursAtLevel₂ ∅ 0 1 x ∧
    AutomorphyLiftingStatement.Iso (Gal c.L) (gen ((c.M0 k).r z)) (gen ((c.𝒜 k).r x))) ∧
  ∀ x, (c.𝒜 k).OccursAtLevel₂ ∅ 0 1 x → HasSameResidualTraces c.L c.ρb ((c.𝒜 k).r x) →
    ∃ z, AutomorphyLiftingStatement.Iso (Gal c.L) (gen ((c.M0 k).r z)) (gen ((c.𝒜 k).r x))
end
end LR.BaseLevelHeckeModules
end
section
open scoped Matrix Classical NumberField Pointwise
open IsDedekindDomain IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing
namespace LR.BaseLevelHeckeModules
open _root_.TameTaylorWilesSystems _root_.TameTaylorWilesSystems.TaylorWilesLevels
export _root_.TameTaylorWilesSystems (Gd Pl)
noncomputable section
def GalQ : Prop := ∀ (l a : ℕ) [Fact l.Prime] (E : Cf l) (F L : Fld) [NumberField L] (T : Finset (Ideal Zb))
  (ρb : Rep a (kl l)) (q N : ℕ) (Q : PolarisedDeformation.TaylorWilesData₂ E q), LI.Res F L T E ρb → Q.Ok F L T ρb N →
  (∀ i, ∃ w : Pl L, Ov w (Q.P i) ∧ Gd F T w ∧ IsFrob L (Q.P i) (Q.φ i) ∧
    l ^ (N + 2) ∣ Ideal.absNorm w.asIdeal - 1 ∧
    ∀ j, j ≠ i → ∀ w' : Pl L, Ov w' (Q.P j) → Apart F w w') ∧
  ∀ P : Ideal Zb, P.IsMaximal → PolarisedDeformation.GreenbergWilesCohomology.Out F T P → (∀ i, ¬ Same F (Q.P i) P) → loc F P ≤ Gal L →
    ∃ w : Pl L, Ov w P ∧ Gd F T w ∧ ∀ i, ∀ w' : Pl L, Ov w' (Q.P i) → Apart F w w'
end
end LR.BaseLevelHeckeModules
end
section
open scoped Matrix Classical NumberField Pointwise
open IsDedekindDomain IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing
namespace LR.BaseLevelHeckeModules
open _root_.TameTaylorWilesSystems _root_.TameTaylorWilesSystems.TaylorWilesLevels
export _root_.TameTaylorWilesSystems (Fv Gd Pl rc)
export _root_.TameTaylorWilesSystems.TaylorWilesLevels (blk)
noncomputable section
structure TaylorWilesLevelData₄ (c : Ctx) : Type where
  q : ℕ
  N : ℕ
  Q : PolarisedDeformation.TaylorWilesData₂ c.E q
  ok : Q.Ok c.F c.L c.T c.ρb N
  galQ : GalQ
  hN : c.a ≤ c.l ^ N
namespace TaylorWilesLevelData₄
open _root_.TameTaylorWilesSystems.TaylorWilesLevels.TaylorWilesLevelData₃
variable {c : Ctx} (d : TaylorWilesLevelData₄ c)
lemma w_ex (i : Fin d.q) : ∃ w : Pl c.L, Ov w (d.Q.P i) ∧ Gd c.F c.T w ∧ IsFrob c.L (d.Q.P i) (d.Q.φ i) ∧
    c.l ^ (d.N + 2) ∣ Ideal.absNorm w.asIdeal - 1 ∧ ∀ j, j ≠ i → ∀ w' : Pl c.L, Ov w' (d.Q.P j) → Apart c.F w w' :=
  (d.galQ c.l c.a c.E c.F c.L c.T c.ρb d.q d.N d.Q c.res d.ok).1 i
def w (i : Fin d.q) : Pl c.L := Classical.choose (d.w_ex i)
lemma taylorWilesPlace_under_prime (i : Fin d.q) : Ov (d.w i) (d.Q.P i) := (Classical.choose_spec (d.w_ex i)).1
lemma taylorWilesPlace_good₂ (i : Fin d.q) : Gd c.F c.T (d.w i) := (Classical.choose_spec (d.w_ex i)).2.1
lemma w_frob (i : Fin d.q) : IsFrob c.L (d.Q.P i) (d.Q.φ i) := (Classical.choose_spec (d.w_ex i)).2.2.1
lemma w_norm (i : Fin d.q) : c.l ^ (d.N + 2) ∣ Ideal.absNorm (d.w i).asIdeal - 1 :=
  (Classical.choose_spec (d.w_ex i)).2.2.2.1
lemma w_apart (i j : Fin d.q) (h : j ≠ i) : Apart c.F (d.w i) (d.w j) :=
  (Classical.choose_spec (d.w_ex i)).2.2.2.2 j h _ (d.taylorWilesPlace_under_prime j)
def TaylorWilesPlaces₅ : Finset (Pl c.L) := Finset.univ.image d.w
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
def JT : Type := {j : c.J0 // ∀ w' ∈ d.TaylorWilesPlaces₅, Apart c.F j.1.1 w'}
def OpQ (A' : Type) [CommRing A'] (ψ' : OE c.E →+* A') (χ' : ∀ v : Pl c.L, Fin c.a → Fv v → A') :
    d.JT ⊕ Fin d.q → Module.End A' (c.Γ → c.ι → A')
  | .inl j => c.SphericalHeckeEnd A' j.1.1.1
  | .inr i => d.Vop A' ψ' χ' i
def aQ : d.JT ⊕ Fin d.q → OE c.E
  | .inl j => c.a0 j.1
  | .inr i => d.xv i
def TaylorWilesLevelForms₂ (k : c.κ) (A' : Type) [CommRing A'] (ψ' : OE c.E →+* A') (χ' : ∀ v : Pl c.L, Fin c.a → Fv v → A') :
    Submodule A' (c.Γ → c.ι → A') :=
  c.D.S c.Δ (fun g => (c.τ k g).map ψ') d.TaylorWilesPlaces₅ d.bQ χ'
abbrev alg : OE c.E →+* PolarisedDeformation.DiamondGroupRing c.E d.q d.N := algebraMap (OE c.E) (PolarisedDeformation.DiamondGroupRing c.E d.q d.N)
end TaylorWilesLevelData₄
end
end LR.BaseLevelHeckeModules
end
end RankTwoModularityLifting
end
