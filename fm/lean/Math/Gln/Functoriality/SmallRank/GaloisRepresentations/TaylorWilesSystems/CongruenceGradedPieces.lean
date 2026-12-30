import Gln.Functoriality.SmallRank.HeckeAlgebras.CongruenceInterpolation.GroupRingForms
import Gln.Functoriality.SmallRank.GaloisRepresentations.TaylorWilesSystems.CongruenceEigenvectors
import Gln.Functoriality.SmallRank.GaloisRepresentations.TaylorWilesSystems.Uniformisers
section
set_option linter.unusedSectionVars false
namespace AutomorphyLifting
section
open scoped Matrix Classical NumberField
open IsDedekindDomain IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing
namespace LR
open _root_.TameTaylorWilesSystems
export _root_.TameTaylorWilesSystems (Adm AlgebraicForms₃ Fv Gd Pl Small hk)
noncomputable section
namespace CgU
open _root_.TameTaylorWilesSystems.CgU
open _root_.TameTaylorWilesSystems.SphericalAtGoodPlaces hiding S_le_Iso' eig
open _root_.TameTaylorWilesSystems.IwahoriCharacters _root_.AutomorphyLifting.LR.CongruenceIsotypicEigenvalues _root_.TameTaylorWilesSystems.CgF _root_.TameTaylorWilesSystems.IntegralTwistedLevel _root_.TameTaylorWilesSystems.ReducedTraces _root_.TameTaylorWilesSystems.IntegralEigenvalues₂ _root_.TameTaylorWilesSystems.HeckeOperatorCongruence _root_.TameTaylorWilesSystems.RootOfUnityEvaluation _root_.TameTaylorWilesSystems.GroupRingTwist
structure IC : Type 1 where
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
  τ : Γ → Matrix ι ι (OE E)
  𝒜 : Aut D Δ E τ
  w : Pl L
  P : Ideal Zb
  b : Pl L → Fin a → ℕ
  K : ℕ
  c : ℕ
  x : 𝒜.X
  σ : Rep a (Ol l)
  cm : PolarisedDeformation.CM F L
  fd : FiniteDimensional ℚ_[l] E
  ovr : Over E (Gal L) ρb
  irr : Irr (Gal L) ρb
  adm : Adm F T {w} b (1 : ∀ w : Pl L, Fin a → Fv w → Ql l)
  ov : Ov w P
  hq : Ideal.absNorm w.asIdeal ≡ 1 [MOD l ^ K]
  hac : a ≤ l ^ c
  occ : 𝒜.OccursAtLevel {w} b 1 x
  lift : σ ∈ Lifts (Gal L) ρb
  iso : AutomorphyLiftingStatement.Iso (Gal L) (gen σ) (gen (𝒜.r x))
  hcK : c < K
  apos : 0 < a
  formsFiniteBaseChange : TameTaylorWilesSystems.T.FormsFiniteFreeBaseChange
  locBC : TameTaylorWilesSystems.T.LocalisationIdempotentBaseChange
  h1 : TameTaylorWilesSystems.T.H1
  hmext : PolarisedDeformation.D.HeckeOperatorsExtend
attribute [instance] IC.fct IC.nf IC.grp IC.fin IC.deq
namespace IC
open _root_.TameTaylorWilesSystems.CgU.IC
variable (c : IC)
abbrev A : Type := PolarisedDeformation.DiamondGroupRing c.E 1 c.K
theorem gr_ex : ∃ _ : IsLocalRing c.A, IsCompleteNoetherianLocal₇ c.A ∧
    ∀ y : c.A, y ∈ @maximalIdeal c.A _ ‹_› ↔ ‖(PolarisedDeformation.aug c.E 1 c.K y : Ql c.l)‖ < 1 :=
  TaylorWilesLevels.groupRingCompleteLocal_restated c.l c.E 1 c.K c.fd
instance lr : IsLocalRing c.A := Classical.choose c.gr_ex
theorem cl : IsCompleteNoetherianLocal₇ c.A := (Classical.choose_spec c.gr_ex).1
theorem mem_max (y : c.A) : y ∈ maximalIdeal c.A ↔ ‖(PolarisedDeformation.aug c.E 1 c.K y : Ql c.l)‖ < 1 :=
  (Classical.choose_spec c.gr_ex).2 y
theorem hw : Gd c.F c.T c.w := (c.adm.1 c.w (Finset.mem_singleton_self _)).1
theorem hb (i : Fin c.a) : c.b c.w i < c.a := (c.adm.1 c.w (Finset.mem_singleton_self _)).2.2.1 i
theorem hmono : Monotone (c.b c.w) := (c.adm.1 c.w (Finset.mem_singleton_self _)).2.1
theorem hdvd : c.l ^ c.K ∣ Ideal.absNorm c.w.asIdeal - 1 := by
  have h := c.hq
  have hpos : 1 ≤ Ideal.absNorm c.w.asIdeal := by
    rcases Nat.eq_zero_or_pos (Ideal.absNorm c.w.asIdeal) with h0 | h0
    · exact absurd (Ideal.absNorm_eq_zero_iff.1 h0) c.w.ne_bot
    · exact h0
  exact (Nat.modEq_iff_dvd' hpos).1 h.symm
theorem hq1 : (Ideal.absNorm c.w.asIdeal : kl c.l) = 1 := by
  obtain ⟨k, hk⟩ := c.hdvd
  have hpos : 1 ≤ Ideal.absNorm c.w.asIdeal := by
    rcases Nat.eq_zero_or_pos (Ideal.absNorm c.w.asIdeal) with h0 | h0
    · exact absurd (Ideal.absNorm_eq_zero_iff.1 h0) c.w.ne_bot
    · exact h0
  have e : Ideal.absNorm c.w.asIdeal = 1 + c.l ^ c.K * k := by omega
  rw [e]; push_cast
  have hK : c.K ≠ 0 := by have := c.hcK; omega
  rw [CharP.cast_eq_zero (kl c.l) c.l, zero_pow hK, zero_mul, add_zero]
theorem exists_tameLogarithm₂ : ∃ γ : Fv c.w → ZMod (c.l ^ c.K),
    (∀ x y, Valued.v x = 1 → Valued.v y = 1 → γ (x * y) = γ x + γ y) ∧
    (∀ x, Valued.v (x - 1) < 1 → γ x = 0) ∧ ∀ m, ∃ y, Valued.v y = 1 ∧ γ y = m :=
  TaylorWilesLevels.tameLog _ c.w (c.l ^ c.K) (pow_pos (Fact.out : c.l.Prime).pos _) c.hdvd
def γ : Fv c.w → ZMod (c.l ^ c.K) := Classical.choose c.exists_tameLogarithm₂
theorem γ_add : ∀ x y, Valued.v x = 1 → Valued.v y = 1 → c.γ (x * y) = c.γ x + c.γ y :=
  (Classical.choose_spec c.exists_tameLogarithm₂).1
theorem γ_one : ∀ x, Valued.v (x - 1) < 1 → c.γ x = 0 := (Classical.choose_spec c.exists_tameLogarithm₂).2.1
theorem γ_onto : ∀ m, ∃ y, Valued.v y = 1 ∧ c.γ y = m := (Classical.choose_spec c.exists_tameLogarithm₂).2.2
def χA : ∀ w' : Pl c.L, Fin c.a → Fv w' → c.A := fun w' =>
  if h : c.w = w' then h ▸ groupRingTameChar c.E c.K c.a c.γ else fun _ _ => 1
theorem χA_w : c.χA c.w = groupRingTameChar c.E c.K c.a c.γ := by simp [χA]
theorem tame_χA (j : Fin c.a) : IsTameChar c.w (c.χA c.w j) := by
  rw [χA_w]; exact isTameChar_groupRingTameChar c.γ_add c.γ_one j
def τA (g : c.Γ) : Matrix c.ι c.ι c.A := (c.τ g).map (algebraMap (OE c.E) c.A)
theorem admissible_singleton_map_character {R : Type} [CommRing R] (φ : c.A →+* R) :
    Adm c.F c.T {c.w} c.b (fun w' j y => φ (c.χA w' j y)) := by
  refine ⟨fun w' hw' => ?_, fun w1 h1 w2 h2 hne =>
    absurd ((Finset.mem_singleton.1 h1).trans (Finset.mem_singleton.1 h2).symm) hne⟩
  rw [Finset.mem_singleton] at hw'; subst hw'
  exact ⟨c.hw, c.hmono, c.hb, fun j => tame_map φ (c.tame_χA j)⟩
theorem repOn_universalCoefficients : RepOn c.U c.τA :=
  ⟨by simp only [τA, c.𝒜.rep.1]; exact Matrix.map_one _ (map_zero _) (map_one _), fun x hx y hy => by
    simp only [τA, c.𝒜.rep.2 x hx y hy]; exact Matrix.map_mul (f := algebraMap (OE c.E) c.A)⟩
def tw : c.Γ → Matrix c.ι c.ι c.A := twG c.D {c.w} c.b c.χA c.τA
theorem basis_ex : ∃ (d : ℕ) (bs : Fin d → c.Γ → c.ι → c.A), ∀ (R : Type) [CommRing R] (φ : c.A →+* R),
    LinearIndependent R (fun i => pf φ (bs i)) ∧
      Submodule.span R (Set.range fun i => pf φ (bs i)) = AlgebraicForms₃ c.Δ (c.D.lev {c.w} c.b) fun g => (c.tw g).map φ := by
  have hrep := repOn_twistedRep c.D (by simpa using c.admissible_singleton_map_character (RingHom.id c.A)) c.repOn_universalCoefficients
  have hsm : Small c.A c.Δ (c.D.lev {c.w} c.b) :=
    IntegralTwistedLevel.small_sub (algebraMap (OE c.E) c.A) inf_le_left (lev_fin c.D c.adm) c.𝒜.small
  exact c.formsFiniteBaseChange c.Γ c.A c.ι c.Δ _ c.tw hrep hsm
def D0 : ℕ := Classical.choose c.basis_ex
def bs : Fin c.D0 → c.Γ → c.ι → c.A := Classical.choose (Classical.choose_spec c.basis_ex)
theorem twistedFormsBasis_baseChange_spec (R : Type) [CommRing R] (φ : c.A →+* R) :
    LinearIndependent R (fun i => pf φ (c.bs i)) ∧
      Submodule.span R (Set.range fun i => pf φ (c.bs i)) = AlgebraicForms₃ c.Δ (c.D.lev {c.w} c.b) fun g => (c.tw g).map φ :=
  Classical.choose_spec (Classical.choose_spec c.basis_ex) R φ
def SR (R : Type) [CommRing R] (φ : c.A →+* R) : Submodule R (c.Γ → c.ι → R) :=
  AlgebraicForms₃ c.Δ (c.D.lev {c.w} c.b) fun g => (c.tw g).map φ
theorem baseChangedForms_eq (R : Type) [CommRing R] (φ : c.A →+* R) :
    c.SR R φ = c.D.S c.Δ (fun g => (c.τA g).map φ) {c.w} c.b (fun w' j y => φ (c.χA w' j y)) := by
  rw [SR, levelForms_eq_algebraicForms_twist]
  congr 1
  funext g
  exact twistedRep_map c.D φ _ _ _ _ g
end IC
end CgU
end
end LR
end
section
open scoped Matrix Classical NumberField
open IsDedekindDomain IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing
namespace LR
open _root_.TameTaylorWilesSystems
export _root_.TameTaylorWilesSystems (Fv Gd Pl hk)
noncomputable section
namespace CgU
open _root_.TameTaylorWilesSystems.CgU
open _root_.TameTaylorWilesSystems.SphericalAtGoodPlaces hiding S_le_Iso' eig
open _root_.TameTaylorWilesSystems.IwahoriCharacters _root_.AutomorphyLifting.LR.CongruenceIsotypicEigenvalues _root_.TameTaylorWilesSystems.CgF _root_.TameTaylorWilesSystems.IntegralTwistedLevel _root_.TameTaylorWilesSystems.ReducedTraces _root_.TameTaylorWilesSystems.IntegralEigenvalues₂ _root_.TameTaylorWilesSystems.HeckeOperatorCongruence _root_.TameTaylorWilesSystems.RootOfUnityEvaluation _root_.TameTaylorWilesSystems.GroupRingTwist
namespace IC
open _root_.TameTaylorWilesSystems.CgU.IC
export _root_.TameTaylorWilesSystems.CgU.IC (not_apart_self)
variable (c : IC)
def J : Type := {j : Pl c.L × Ideal Zb × G // Gd c.F c.T j.1 ∧ Ov j.1 j.2.1 ∧ Apart c.F j.1 c.w ∧
  IsFrob c.L j.2.1 j.2.2}
def ϖf (w' : Pl c.L) : (Fv w')ˣ := Classical.choose (IntegralEigenvalues₂.exists_unif w')
theorem ϖf_spec (w' : Pl c.L) : Unif (c.ϖf w') := Classical.choose_spec (IntegralEigenvalues₂.exists_unif w')
def O (R : Type) [CommRing R] (j : c.J) : Module.End R (c.Γ → c.ι → R) :=
  hkR (c.D.tr j.1.1 R c.ι) (Kx j.1.1 c.a) (Kx j.1.1 c.a) 1 (diagonalPowerOnSet (c.ϖf j.1.1) (firstS c.a 1))
theorem repOn_map_universalCoefficients {R : Type} [CommRing R] (φ : c.A →+* R) : RepOn c.U fun g => (c.τA g).map φ :=
  ⟨show (c.τA 1).map φ = 1 by rw [c.repOn_universalCoefficients.1]; exact Matrix.map_one _ (map_zero _) (map_one _),
   fun x hx y hy => show (c.τA (x * y)).map φ = (c.τA x).map φ * (c.τA y).map φ by
     rw [c.repOn_universalCoefficients.2 x hx y hy]; exact Matrix.map_mul⟩
theorem invR {R : Type} [CommRing R] (φ : c.A →+* R) :
    ∀ w', Gd c.F c.T w' → ∀ g h, (c.τA (g * c.D.i w' h)).map φ = (c.τA g).map φ :=
  fun w' hw' g h => by simp only [τA, c.𝒜.inv w' hw' g h]
theorem hO (R : Type) [CommRing R] (φ : c.A →+* R) (j : c.J) : ∀ f ∈ c.SR R φ, c.O R j f ∈ c.SR R φ := by
  obtain ⟨⟨w1, P1, φ1⟩, hj1, hj2, hj3, hj4⟩ := j
  intro f hf
  rw [baseChangedForms_eq] at hf ⊢
  refine TaylorWilesLevels.hkS c.a c.F c.L c.T c.Γ c.U c.Δ c.D c.ι R _ {c.w} c.b _ w1 (Kx w1 c.a) 1 _ ParahoricHeckeTheory.finIdx
    (c.repOn_map_universalCoefficients φ) (c.invR φ) (c.admissible_singleton_map_character φ) hj1 (fun w'' hw'' _ => ?_) (fun h => ?_) (fun _ => ⟨rfl, rfl⟩)
    (fun _ _ _ => rfl) f hf
  · rw [Finset.mem_singleton.1 hw'']; exact hj3
  · rw [Finset.mem_singleton] at h
    subst h
    exact absurd hj3 (not_apart_self hj2)
theorem hbc (R : Type) [CommRing R] (φ : c.A →+* R) (j : c.J) (f : c.Γ → c.ι → c.A) :
    pf φ (c.O c.A j f) = c.O R j (pf φ f) := mapCoeff_heckeOperator_spherical c.D φ j.1.1 _ f
theorem map_mem_baseChangedForms {R : Type} [CommRing R] (φ : c.A →+* R) {f : c.Γ → c.ι → c.A}
    (hf : f ∈ c.SR c.A (RingHom.id c.A)) : pf φ f ∈ c.SR R φ := by
  rw [SR, ← (c.twistedFormsBasis_baseChange_spec c.A (RingHom.id c.A)).2] at hf
  obtain ⟨k, hk⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 hf
  rw [SR, ← (c.twistedFormsBasis_baseChange_spec R φ).2, ← hk, mapCoeff_sum]
  exact Submodule.sum_mem _ fun i _ => by
    rw [pf_smul]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
abbrev evZ {ζ : Ql c.l} (hζ : ζ ^ (c.l ^ c.K) = 1) : c.A →+* Ql c.l := evR ParahoricCharacters.gRhom c.E c.K hζ
def χZ {ζ : Ql c.l} (hζ : ζ ^ (c.l ^ c.K) = 1) : ∀ w' : Pl c.L, Fin c.a → Fv w' → Ql c.l :=
  fun w' j y => c.evZ hζ (c.χA w' j y)
theorem baseChangedForms_rootOfUnity_eq {ζ : Ql c.l} (hζ : ζ ^ (c.l ^ c.K) = 1) :
    c.SR (Ql c.l) (c.evZ hζ) = c.D.S c.Δ (fun g => (c.τ g).map (↑)) {c.w} c.b (c.χZ hζ) := by
  rw [baseChangedForms_eq]
  congr 1
  funext g
  ext i k
  simp only [τA, Matrix.map_apply]
  exact ev_algebraMap c.E c.K ζ _
theorem heckeOperator_eq_trace_smul_rootOfUnity {ζ : Ql c.l} (hζ : ζ ^ (c.l ^ c.K) = 1) (j : c.J) (x' : c.𝒜.X) {f : c.Γ → c.ι → Ql c.l}
    (hf : f ∈ c.𝒜.V x' ⊓ c.SR (Ql c.l) (c.evZ hζ)) :
    c.O (Ql c.l) j f = (gen (c.𝒜.r x') j.1.2.2⁻¹).val.trace • f := by
  rw [baseChangedForms_rootOfUnity_eq] at hf
  exact eig c.D c.𝒜 (c.admissible_singleton_map_character (c.evZ hζ)) x' j.2.1 (fun w'' hw'' => by
    rw [Finset.mem_singleton.1 hw'']; exact j.2.2.2.1) j.2.2.1 (c.ϖf_spec _) j.2.2.2.2 hf
theorem hcomm (j j' : c.J) : ∀ f ∈ c.SR c.A (RingHom.id c.A),
    c.O c.A j (c.O c.A j' f) = c.O c.A j' (c.O c.A j f) := by
  intro f hf
  funext γ0 i
  rw [← sub_eq_zero]
  apply ParahoricCharacters.gRsep c.l c.E c.K
  intro ζ hζ
  have key : pf (c.evZ hζ) (c.O c.A j (c.O c.A j' f)) = pf (c.evZ hζ) (c.O c.A j' (c.O c.A j f)) := by
    rw [c.hbc, c.hbc, c.hbc, c.hbc]
    have hfZ := c.map_mem_baseChangedForms (c.evZ hζ) hf
    have hsp := c.𝒜.span {c.w} c.b (c.χZ hζ) (c.admissible_singleton_map_character (c.evZ hζ))
    rw [← baseChangedForms_rootOfUnity_eq] at hsp
    refine TaylorWilesLevels.comm_of_pieces (fun x' => c.𝒜.V x' ⊓ c.SR (Ql c.l) (c.evZ hζ)) _ _
      (fun x' => ⟨_, fun g hg => c.heckeOperator_eq_trace_smul_rootOfUnity hζ j x' hg⟩) (fun x' => ⟨_, fun g hg => c.heckeOperator_eq_trace_smul_rootOfUnity hζ j' x' hg⟩) _
      (hsp hfZ)
  have := congrFun (congrFun key γ0) i
  simp only [pf] at this
  rw [← groupRingEval_apply ParahoricCharacters.gRhom c.E c.K hζ, map_sub, sub_eq_zero]
  exact this
end IC
end CgU
end
end LR
end
end AutomorphyLifting
end
section
set_option linter.unusedSectionVars false
namespace AutomorphyLifting
section
open scoped Matrix Classical NumberField
open IsDedekindDomain IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing
namespace LR
open _root_.TameTaylorWilesSystems
noncomputable section
namespace CgU
open _root_.TameTaylorWilesSystems.CgU
open _root_.TameTaylorWilesSystems.SphericalAtGoodPlaces hiding S_le_Iso' eig
open _root_.TameTaylorWilesSystems.TaylorWilesLevels hiding Ctx
open _root_.TameTaylorWilesSystems.IwahoriCharacters _root_.AutomorphyLifting.LR.CongruenceIsotypicEigenvalues _root_.TameTaylorWilesSystems.CgF _root_.TameTaylorWilesSystems.IntegralTwistedLevel _root_.TameTaylorWilesSystems.ReducedTraces _root_.TameTaylorWilesSystems.IntegralEigenvalues₂ _root_.TameTaylorWilesSystems.HeckeOperatorCongruence _root_.TameTaylorWilesSystems.RootOfUnityEvaluation _root_.TameTaylorWilesSystems.GroupRingTwist _root_.AutomorphyLifting.LR.HeckeModuleSystems
namespace IC
open _root_.TameTaylorWilesSystems.CgU.IC
export _root_.TameTaylorWilesSystems.CgU.IC (frob_gal)
variable (c : IC)
theorem tr_range (g : G) (hg : g ∈ Gal c.L) : (c.ρb g).val.trace ∈ (rs c.E).range :=
  Subring.sum_mem _ fun i _ => c.ovr.2.2 g hg i i
def aO (j : c.J) : OE c.E := Classical.choose (c.tr_range _ (frob_gal j.2.2.2.2))
theorem residue_eigenvalue_eq_trace_frobenius (j : c.J) : rs c.E (c.aO j) = (c.ρb j.1.2.2⁻¹).val.trace :=
  Classical.choose_spec (c.tr_range _ (frob_gal j.2.2.2.2))
def aA (j : c.J) : c.A := algebraMap (OE c.E) c.A (c.aO j)
theorem exists_matrix_localisation_eq_map_range : ∃ (e : Matrix (Fin c.D0) (Fin c.D0) c.A) (d : ℕ) (C : Matrix (Fin c.D0) (Fin d) c.A)
    (R : Matrix (Fin d) (Fin c.D0) c.A), e ∈ Algebra.adjoin c.A (Set.range fun j => mat c.bs (c.O c.A j)) ∧
      R * C = 1 ∧ C * R = e ∧ ∀ (A' : Type) [CommRing A'] [IsLocalRing A'] (φ : c.A →+* A'), IsCompleteNoetherianLocal₇ A' →
        IsLocalHom φ → Loc (maximalIdeal A') (c.O A') (fun j => φ (c.aA j)) (c.SR A' φ) =
          ↑(Submodule.map (cb fun i => pf φ (c.bs i)) (LinearMap.range (Matrix.toLin' (C.map φ)))) :=
  TaylorWilesLevels.loc_free c.cl c.locBC c.bs c.SR c.twistedFormsBasis_baseChange_spec c.O c.hO c.hbc c.hcomm c.aA
def e : Matrix (Fin c.D0) (Fin c.D0) c.A := Classical.choose c.exists_matrix_localisation_eq_map_range
def dd : ℕ := Classical.choose (Classical.choose_spec c.exists_matrix_localisation_eq_map_range)
def C : Matrix (Fin c.D0) (Fin c.dd) c.A := Classical.choose (Classical.choose_spec (Classical.choose_spec c.exists_matrix_localisation_eq_map_range))
def R : Matrix (Fin c.dd) (Fin c.D0) c.A :=
  Classical.choose (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec c.exists_matrix_localisation_eq_map_range)))
theorem e_adj : c.e ∈ Algebra.adjoin c.A (Set.range fun j => mat c.bs (c.O c.A j)) :=
  (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec c.exists_matrix_localisation_eq_map_range)))).1
theorem RC : c.R * c.C = 1 :=
  (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec c.exists_matrix_localisation_eq_map_range)))).2.1
theorem colMatrix_mul_rowMatrix_eq_idempotent : c.C * c.R = c.e :=
  (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec c.exists_matrix_localisation_eq_map_range)))).2.2.1
theorem loc (A' : Type) [CommRing A'] [IsLocalRing A'] (φ : c.A →+* A') (h1 : IsCompleteNoetherianLocal₇ A') (h2 : IsLocalHom φ) :
    Loc (maximalIdeal A') (c.O A') (fun j => φ (c.aA j)) (c.SR A' φ) =
      ↑(Submodule.map (cb fun i => pf φ (c.bs i)) (LinearMap.range (Matrix.toLin' (c.C.map φ)))) :=
  (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec c.exists_matrix_localisation_eq_map_range)))).2.2.2
    A' φ h1 h2
theorem e_idem : c.e * c.e = c.e := by
  simp only [← c.colMatrix_mul_rowMatrix_eq_idempotent, Matrix.mul_assoc]; rw [← Matrix.mul_assoc c.R c.C, c.RC, Matrix.one_mul]
theorem eC : c.e * c.C = c.C := by
  rw [← c.colMatrix_mul_rowMatrix_eq_idempotent, Matrix.mul_assoc, c.RC, Matrix.mul_one]
theorem heckeOperator_basis_mem_span {R' : Type} [CommRing R'] (φ : c.A →+* R') (j : c.J) (i : Fin c.D0) :
    c.O R' j (pf φ (c.bs i)) ∈ Submodule.span R' (Set.range fun i => pf φ (c.bs i)) := by
  have h2 : c.SR R' φ = Submodule.span R' (Set.range fun i => pf φ (c.bs i)) := (c.twistedFormsBasis_baseChange_spec R' φ).2.symm
  rw [← h2]; apply c.hO R' φ j; rw [h2]
  exact Submodule.subset_span ⟨i, rfl⟩
theorem map_operatorMatrix {R' : Type} [CommRing R'] (φ : c.A →+* R') (j : c.J) :
    (mat c.bs (c.O c.A j)).map φ = mat (fun i => pf φ (c.bs i)) (c.O R' j) := by
  have mem0 : ∀ i, c.O c.A j (c.bs i) ∈ Submodule.span c.A (Set.range c.bs) := fun i => by
    exact c.heckeOperator_basis_mem_span (RingHom.id c.A) j i
  exact (mat_map φ ⟨⟨pf φ, by ext; simp [pf]⟩, by intros; ext; simp [pf]⟩ (fun _ _ => by ext; simp [pf])
    c.bs (c.twistedFormsBasis_baseChange_spec R' φ).1 (c.O c.A j) (c.O R' j) mem0 (fun i => (c.hbc R' φ j (c.bs i)).symm)).symm
def RootOfUnityCoordinatePiece {ζ : Ql c.l} (hζ : ζ ^ (c.l ^ c.K) = 1) (x' : c.𝒜.X) : Submodule (Ql c.l) (Fin c.D0 → Ql c.l) :=
  (c.𝒜.V x' ⊓ c.SR (Ql c.l) (c.evZ hζ)).comap (cb fun i => pf (c.evZ hζ) (c.bs i))
theorem heckeMatrix_mulVec_eq_trace_smul₂ {ζ : Ql c.l} (hζ : ζ ^ (c.l ^ c.K) = 1) (x' : c.𝒜.X) (j : c.J) {z : Fin c.D0 → Ql c.l}
    (hz : z ∈ c.RootOfUnityCoordinatePiece hζ x') :
    (mat c.bs (c.O c.A j)).map (c.evZ hζ) *ᵥ z = (gen (c.𝒜.r x') j.1.2.2⁻¹).val.trace • z := by
  apply cb_injective_of_linearIndependent _ (c.twistedFormsBasis_baseChange_spec (Ql c.l) (c.evZ hζ)).1
  rw [c.map_operatorMatrix, mat_spec _ _ (c.heckeOperator_basis_mem_span (c.evZ hζ) j), map_smul]
  exact c.heckeOperator_eq_trace_smul_rootOfUnity hζ j x' hz
end IC
end CgU
end
end LR
end
section
open scoped Matrix Classical NumberField
open IsDedekindDomain IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing
namespace LR
open _root_.TameTaylorWilesSystems
noncomputable section
namespace CgU
open _root_.TameTaylorWilesSystems.CgU
open _root_.TameTaylorWilesSystems.SphericalAtGoodPlaces hiding S_le_Iso' eig
open _root_.TameTaylorWilesSystems.TaylorWilesLevels hiding Ctx
open _root_.TameTaylorWilesSystems.IwahoriCharacters _root_.AutomorphyLifting.LR.CongruenceIsotypicEigenvalues _root_.TameTaylorWilesSystems.CgF _root_.TameTaylorWilesSystems.IntegralTwistedLevel _root_.TameTaylorWilesSystems.ReducedTraces _root_.TameTaylorWilesSystems.IntegralEigenvalues₂ _root_.TameTaylorWilesSystems.HeckeOperatorCongruence _root_.TameTaylorWilesSystems.RootOfUnityEvaluation _root_.TameTaylorWilesSystems.GroupRingTwist _root_.AutomorphyLifting.LR.HeckeModuleSystems
namespace IC
open _root_.TameTaylorWilesSystems.CgU.IC
variable (c : IC)
theorem ev_max {ζ : Ql c.l} (hζ : ζ ^ (c.l ^ c.K) = 1) {y : c.A} (hy : y ∈ maximalIdeal c.A) :
    ‖c.evZ hζ y‖ < 1 := by
  have h1 := ev_close c.E c.K hζ y
  have h2 := (c.mem_max y).1 hy
  have := IsUltrametricDist.norm_add_le_max (ParahoricCharacters.ev c.E c.K ζ y - ((PolarisedDeformation.aug c.E 1 c.K y : OE c.E) : Ql c.l))
    ((PolarisedDeformation.aug c.E 1 c.K y : OE c.E) : Ql c.l)
  rw [sub_add_cancel] at this
  exact this.trans_lt (max_lt h1 h2)
theorem pow_small (j : c.J) : ∃ n : ℕ, ∀ i k,
    (((mat c.bs (c.O c.A j) - c.aA j • (1 : Matrix (Fin c.D0) (Fin c.D0) c.A)) ^ n) * c.C) i k ∈ maximalIdeal c.A := by
  have hb := (c.twistedFormsBasis_baseChange_spec c.A (RingHom.id c.A)).1
  have hL := c.loc c.A (RingHom.id c.A) c.cl (isLocalHom_id c.A)
  have hO' : ∀ j k, c.O c.A j (c.bs k) ∈ Submodule.span c.A (Set.range c.bs) := fun j k =>
    c.heckeOperator_basis_mem_span (RingHom.id c.A) j k
  have hS : c.SR c.A (RingHom.id c.A) = Submodule.span c.A (Set.range c.bs) :=
    (c.twistedFormsBasis_baseChange_spec c.A (RingHom.id c.A)).2.symm
  have col : ∀ k, ∃ n : ℕ, ((Matrix.toLin' (mat c.bs (c.O c.A j)) - c.aA j • 1) ^ n)
      (c.C *ᵥ Pi.single k 1) ∈ maximalIdeal c.A ^ 1 • (⊤ : Submodule c.A (Fin c.D0 → c.A)) := by
    intro k
    have hmem : cb c.bs (c.C *ᵥ Pi.single k 1) ∈
        Loc (maximalIdeal c.A) (c.O c.A) (fun j => (RingHom.id c.A) (c.aA j)) (c.SR c.A (RingHom.id c.A)) := by
      rw [hL]
      refine ⟨c.C.map (RingHom.id c.A) *ᵥ Pi.single k 1, ⟨Pi.single k 1, ?_⟩, ?_⟩
      · rw [Matrix.toLin'_apply]
      · rfl
    rw [hS] at hmem
    have := (basisCombination_mem_localization_iff (maximalIdeal c.A) c.bs hb (c.O c.A) (fun j => c.aA j) hO' _).1 hmem
    exact this.2 j 1
  choose nk hnk using col
  refine ⟨∑ k, nk k, fun i k => ?_⟩
  have h1 := hnk k
  have hle : nk k ≤ ∑ k, nk k := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ k)
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hle
  rw [pow_one, mem_smul_top_iff, toLin'_sub_pow] at h1
  have e1 : (((mat c.bs (c.O c.A j) - c.aA j • (1 : Matrix (Fin c.D0) (Fin c.D0) c.A)) ^ (∑ k, nk k)) * c.C) i k =
      (((mat c.bs (c.O c.A j) - c.aA j • (1 : Matrix (Fin c.D0) (Fin c.D0) c.A)) ^ m) *ᵥ
        (((mat c.bs (c.O c.A j) - c.aA j • (1 : Matrix (Fin c.D0) (Fin c.D0) c.A)) ^ nk k) *ᵥ (c.C *ᵥ Pi.single k 1))) i := by
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← pow_add, add_comm m, ← hm, Matrix.mulVec_single_one]
    rfl
  rw [e1, Matrix.mulVec, dotProduct]
  exact Ideal.sum_mem _ fun k' _ => Ideal.mul_mem_left _ _ (h1 k')
end IC
end CgU
end
end LR
end
section
open scoped Matrix Classical NumberField
open IsDedekindDomain IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing
namespace LR
open _root_.TameTaylorWilesSystems
export _root_.TameTaylorWilesSystems (HasSameResidualTraces)
noncomputable section
namespace CgU
open _root_.TameTaylorWilesSystems.CgU
open _root_.TameTaylorWilesSystems.SphericalAtGoodPlaces hiding S_le_Iso' eig
open _root_.TameTaylorWilesSystems.TaylorWilesLevels hiding Ctx
open _root_.TameTaylorWilesSystems.IwahoriCharacters _root_.AutomorphyLifting.LR.CongruenceIsotypicEigenvalues _root_.TameTaylorWilesSystems.CgF _root_.TameTaylorWilesSystems.IntegralTwistedLevel _root_.TameTaylorWilesSystems.ReducedTraces _root_.TameTaylorWilesSystems.IntegralEigenvalues₂ _root_.TameTaylorWilesSystems.HeckeOperatorCongruence _root_.TameTaylorWilesSystems.RootOfUnityEvaluation _root_.TameTaylorWilesSystems.GroupRingTwist _root_.AutomorphyLifting.LR.HeckeModuleSystems
namespace IC
open _root_.TameTaylorWilesSystems.CgU.IC
export _root_.TameTaylorWilesSystems.CgU.IC (frob_gal)
variable (c : IC)
theorem close {ζ : Ql c.l} (hζ : ζ ^ (c.l ^ c.K) = 1) (x' : c.𝒜.X) {z : Fin c.D0 → Ql c.l}
    (hz : z ∈ c.RootOfUnityCoordinatePiece hζ x') (hz0 : z ≠ 0) (he : c.e.map (c.evZ hζ) *ᵥ z = z) (j : c.J) :
    ‖(gen (c.𝒜.r x') j.1.2.2⁻¹).val.trace - ((c.aO j : OE c.E) : Ql c.l)‖ < 1 := by
  obtain ⟨n, hn⟩ := c.pow_small j
  set φ := c.evZ hζ
  set W := mat c.bs (c.O c.A j) - c.aA j • (1 : Matrix (Fin c.D0) (Fin c.D0) c.A)
  set lam := (gen (c.𝒜.r x') j.1.2.2⁻¹).val.trace
  have hev := c.heckeMatrix_mulVec_eq_trace_smul₂ hζ x' j hz
  have hExteriorPairMap : (W ^ n).map φ = ((mat c.bs (c.O c.A j)).map φ - φ (c.aA j) • 1) ^ n := by
    rw [← RingHom.mapMatrix_apply, map_pow, RingHom.mapMatrix_apply]
    congr 1
    ext i k
    simp [W, Matrix.one_apply, apply_ite φ]
  have h1 : (W ^ n).map φ *ᵥ z = (lam - φ (c.aA j)) ^ n • z := by
    rw [hExteriorPairMap]; exact sub_pow_eig _ _ _ n z hev
  have hzC : z = c.C.map φ *ᵥ (c.R.map φ *ᵥ z) := by
    rw [Matrix.mulVec_mulVec, ← Matrix.map_mul, c.colMatrix_mul_rowMatrix_eq_idempotent, he]
  have h2 : (W ^ n).map φ *ᵥ z = (W ^ n * c.C).map φ *ᵥ (c.R.map φ *ᵥ z) := by
    conv_lhs => rw [hzC]
    rw [Matrix.mulVec_mulVec, ← Matrix.map_mul]
  obtain ⟨i1, hi1⟩ : ∃ i, z i ≠ 0 := by by_contra h; push Not at h; exact hz0 (funext h)
  obtain ⟨i0, -, hi0⟩ := Finset.exists_max_image Finset.univ (fun i => ‖z i‖) ⟨i1, Finset.mem_univ _⟩
  have hz0' : 0 < ‖z i0‖ := lt_of_lt_of_le (norm_pos_iff.2 hi1) (hi0 i1 (Finset.mem_univ _))
  have hu : ∀ k, ‖(c.R.map φ *ᵥ z) k‖ ≤ ‖z i0‖ := fun k => by
    rw [Matrix.mulVec, dotProduct]
    refine norm_sum_le' _ _ (norm_nonneg _) fun i _ => ?_
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (norm_ev_le c.E c.K hζ _)).trans (hi0 i (Finset.mem_univ _))
  have h3 : ‖((W ^ n * c.C).map φ *ᵥ (c.R.map φ *ᵥ z)) i0‖ < ‖z i0‖ := by
    rw [Matrix.mulVec, dotProduct]
    refine norm_sum_lt' _ _ hz0' fun k _ => ?_
    rw [norm_mul]
    exact (mul_le_mul_of_nonneg_left (hu k) (norm_nonneg _)).trans_lt
      (mul_lt_of_lt_one_left hz0' (c.ev_max hζ (hn i0 k)))
  rw [← h2, h1, Pi.smul_apply, smul_eq_mul, norm_mul, norm_pow] at h3
  have h4 : ‖lam - φ (c.aA j)‖ ^ n < 1 := by
    by_contra h; push Not at h
    exact absurd h3 (not_lt.2 (le_mul_of_one_le_left (norm_nonneg _) h))
  have hφa : φ (c.aA j) = ((c.aO j : OE c.E) : Ql c.l) := ev_algebraMap c.E c.K ζ _
  rw [← hφa]
  by_contra h; push Not at h
  exact absurd h4 (not_lt.2 (one_le_pow₀ h))
theorem cg_piece {ζ : Ql c.l} (hζ : ζ ^ (c.l ^ c.K) = 1) (x' : c.𝒜.X) {z : Fin c.D0 → Ql c.l}
    (hz : z ∈ c.RootOfUnityCoordinatePiece hζ x') (hz0 : z ≠ 0) (he : c.e.map (c.evZ hζ) *ᵥ z = z) :
    HasSameResidualTraces c.L c.ρb (c.𝒜.r x') := by
  by_contra hno
  have hnc : ¬ HasSameResidualTraces c.L (red c.σ) (c.𝒜.r x') := fun h => hno fun g hg => (h g hg).trans (by rw [c.lift.2 g hg])
  obtain ⟨w', P', φ', hw', hP', hap, hφ', htr⟩ :=
    frob_sep (T := c.T) TaylorWilesLevels.splitDense c.cm c.lift.1 (c.𝒜.cont x') {c.w} hnc
  let j : c.J := ⟨(w', P', φ'), hw', hP', hap c.w (Finset.mem_singleton_self _), hφ'⟩
  have hcl := c.close hζ x' hz hz0 he j
  apply htr
  rw [trace_red, trace_red]
  have e1 : residue (Ol c.l) (c.𝒜.r x' φ'⁻¹).val.trace = rs c.E (c.aO j) := by
    show residue (Ol c.l) _ = residue (Ol c.l) ⟨_, (c.aO j).2.2⟩
    rw [res_eq_iff]
    rw [trace_gen] at hcl
    exact hcl
  rw [e1, c.residue_eigenvalue_eq_trace_frobenius j, ← c.lift.2 _ (frob_gal hφ'), trace_red]
end IC
end CgU
end
end LR
end
end AutomorphyLifting
end
section
set_option linter.unusedSectionVars false
namespace AutomorphyLifting
section
open scoped Matrix Classical NumberField
open IsDedekindDomain IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing
namespace LR
open _root_.TameTaylorWilesSystems
noncomputable section
namespace CgU
open _root_.TameTaylorWilesSystems.CgU
open _root_.TameTaylorWilesSystems.SphericalAtGoodPlaces hiding S_le_Iso' eig
open _root_.TameTaylorWilesSystems.TaylorWilesLevels hiding Ctx
open _root_.TameTaylorWilesSystems.IwahoriCharacters _root_.AutomorphyLifting.LR.CongruenceIsotypicEigenvalues _root_.TameTaylorWilesSystems.CgF _root_.TameTaylorWilesSystems.IntegralTwistedLevel _root_.TameTaylorWilesSystems.ReducedTraces _root_.TameTaylorWilesSystems.IntegralEigenvalues₂ _root_.TameTaylorWilesSystems.HeckeOperatorCongruence _root_.TameTaylorWilesSystems.RootOfUnityEvaluation _root_.TameTaylorWilesSystems.GroupRingTwist _root_.AutomorphyLifting.LR.HeckeModuleSystems
namespace IC
open _root_.TameTaylorWilesSystems.CgU.IC
variable (c : IC)
theorem piece_scalar {ζ : Ql c.l} (hζ : ζ ^ (c.l ^ c.K) = 1) (x' : c.𝒜.X) {z : Fin c.D0 → Ql c.l}
    (hz : z ∈ c.RootOfUnityCoordinatePiece hζ x') : ∃ s : Ql c.l, c.e.map (c.evZ hζ) *ᵥ z = s • z ∧ (z ≠ 0 → (s = 0 ∨ s = 1)) := by
  obtain ⟨s, hs⟩ := adjoin_eig' (fun j => mat c.bs (c.O c.A j)) (c.evZ hζ) z
    (fun j => (gen (c.𝒜.r x') j.1.2.2⁻¹).val.trace) (fun j => c.heckeMatrix_mulVec_eq_trace_smul₂ hζ x' j hz) c.e c.e_adj
  refine ⟨s, hs, fun hz0 => ?_⟩
  have h2 : c.e.map (c.evZ hζ) *ᵥ (c.e.map (c.evZ hζ) *ᵥ z) = c.e.map (c.evZ hζ) *ᵥ z := by
    rw [Matrix.mulVec_mulVec, ← Matrix.map_mul, c.e_idem]
  rw [hs, Matrix.mulVec_smul, hs, smul_smul] at h2
  have h3 : (s * s - s) • z = 0 := by rw [sub_smul, h2, sub_self]
  have hss : s * s - s = 0 := by
    by_contra h; exact hz0 ((smul_eq_zero.1 h3).resolve_left h)
  have h4 : s * (s - 1) = 0 := by rw [mul_sub, mul_one]; exact hss
  rcases mul_eq_zero.1 h4 with h | h
  · exact Or.inl h
  · exact Or.inr (sub_eq_zero.1 h)
theorem baseChangedForms_rootOfUnity_eq_span {ζ : Ql c.l} (hζ : ζ ^ (c.l ^ c.K) = 1) :
    c.SR (Ql c.l) (c.evZ hζ) = Submodule.span (Ql c.l) (Set.range fun i => pf (c.evZ hζ) (c.bs i)) :=
  (c.twistedFormsBasis_baseChange_spec (Ql c.l) (c.evZ hζ)).2.symm
theorem fin_ex {ζ : Ql c.l} (hζ : ζ ^ (c.l ^ c.K) = 1) : ∃ s : Finset c.𝒜.X, c.x ∈ s ∧
    (⊤ : Submodule (Ql c.l) (Fin c.D0 → Ql c.l)) ≤ ⨆ x' ∈ s, c.RootOfUnityCoordinatePiece hζ x' := by
  have hS := c.baseChangedForms_rootOfUnity_eq_span hζ
  have hfg : (c.SR (Ql c.l) (c.evZ hζ)).FG := by rw [hS]; exact Submodule.fg_span (Set.finite_range _)
  have hsp := c.𝒜.span {c.w} c.b (c.χZ hζ) (c.admissible_singleton_map_character (c.evZ hζ))
  rw [← c.baseChangedForms_rootOfUnity_eq] at hsp
  obtain ⟨s0, hs0⟩ := exists_finset_le _ hfg (fun x' => c.𝒜.V x' ⊓ c.SR (Ql c.l) (c.evZ hζ)) hsp
  refine ⟨insert c.x s0, Finset.mem_insert_self _ _, fun z _ => ?_⟩
  have hz : cb (fun i => pf (c.evZ hζ) (c.bs i)) z ∈ c.SR (Ql c.l) (c.evZ hζ) := by
    rw [hS, ← range_basisCombination]; exact ⟨z, rfl⟩
  obtain ⟨μ, hμ⟩ := (Submodule.mem_iSup_finset_iff_exists_sum _ _).1 (hs0 hz)
  have hpre : ∀ y, ∃ zy : Fin c.D0 → Ql c.l, cb (fun i => pf (c.evZ hζ) (c.bs i)) zy = (μ y : c.Γ → c.ι → Ql c.l) :=
    fun y => by
      have h' : (μ y : c.Γ → c.ι → Ql c.l) ∈ LinearMap.range (cb (A := Ql c.l) fun i => pf (c.evZ hζ) (c.bs i)) := by
        rw [range_basisCombination, ← hS]; exact (μ y).2.2
      exact h'
  choose zy hzy using hpre
  have hz_eq : z = ∑ y ∈ s0, zy y := by
    apply cb_injective_of_linearIndependent _ (c.twistedFormsBasis_baseChange_spec (Ql c.l) (c.evZ hζ)).1
    rw [map_sum]; simp only [hzy]; exact hμ.symm
  rw [hz_eq]
  refine Submodule.sum_mem _ fun y hy => ?_
  have hy' : zy y ∈ c.RootOfUnityCoordinatePiece hζ y := by
    rw [RootOfUnityCoordinatePiece, Submodule.mem_comap, hzy]; exact (μ y).2
  exact Submodule.mem_iSup_of_mem y (Submodule.mem_iSup_of_mem (Finset.mem_insert_of_mem hy) hy')
def Pd {ζ : Ql c.l} (hζ : ζ ^ (c.l ^ c.K) = 1) (x' : c.𝒜.X) : Submodule (Ql c.l) (Fin c.dd → Ql c.l) :=
  (c.RootOfUnityCoordinatePiece hζ x').comap (Matrix.toLin' (c.C.map (c.evZ hζ)))
theorem top_le_biSup_localisedPiece_of_top_le {ζ : Ql c.l} (hζ : ζ ^ (c.l ^ c.K) = 1) (s : Finset c.𝒜.X)
    (hs : (⊤ : Submodule (Ql c.l) (Fin c.D0 → Ql c.l)) ≤ ⨆ x' ∈ s, c.RootOfUnityCoordinatePiece hζ x') :
    (⊤ : Submodule (Ql c.l) (Fin c.dd → Ql c.l)) ≤ ⨆ x' ∈ s, c.Pd hζ x' := by
  intro v _
  set φ := c.evZ hζ
  obtain ⟨μ, hμ⟩ := (Submodule.mem_iSup_finset_iff_exists_sum _ _).1 (hs (Submodule.mem_top (x := c.C.map φ *ᵥ v)))
  have heC : c.e.map φ *ᵥ (c.C.map φ *ᵥ v) = c.C.map φ *ᵥ v := by
    rw [Matrix.mulVec_mulVec, ← Matrix.map_mul, c.eC]
  have hsum : c.C.map φ *ᵥ v = c.C.map φ *ᵥ ∑ y ∈ s, c.R.map φ *ᵥ (μ y : Fin c.D0 → Ql c.l) := by
    rw [Matrix.mulVec_sum]
    conv_lhs => rw [← heC, ← hμ]
    rw [Matrix.mulVec_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Matrix.mulVec_mulVec, ← Matrix.map_mul, c.colMatrix_mul_rowMatrix_eq_idempotent]
  have hv : v = ∑ y ∈ s, c.R.map φ *ᵥ (μ y : Fin c.D0 → Ql c.l) := inj_C c.RC φ hsum
  rw [hv]
  refine Submodule.sum_mem _ fun y hy => ?_
  have hmem : c.R.map φ *ᵥ (μ y : Fin c.D0 → Ql c.l) ∈ c.Pd hζ y := by
    show Matrix.toLin' (c.C.map φ) _ ∈ c.RootOfUnityCoordinatePiece hζ y
    rw [Matrix.toLin'_apply, Matrix.mulVec_mulVec, ← Matrix.map_mul, c.colMatrix_mul_rowMatrix_eq_idempotent]
    obtain ⟨s', hs', -⟩ := c.piece_scalar hζ y (μ y).2
    rw [hs']; exact Submodule.smul_mem _ _ (μ y).2
  exact Submodule.mem_iSup_of_mem y (Submodule.mem_iSup_of_mem hy hmem)
end IC
end CgU
end
end LR
end
section
open scoped Matrix Classical NumberField
open IsDedekindDomain IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing
namespace LR
open _root_.TameTaylorWilesSystems
noncomputable section
namespace CgU
open _root_.TameTaylorWilesSystems.CgU
open _root_.TameTaylorWilesSystems.SphericalAtGoodPlaces hiding S_le_Iso' eig
open _root_.TameTaylorWilesSystems.TaylorWilesLevels hiding Ctx
open _root_.TameTaylorWilesSystems.IwahoriCharacters _root_.AutomorphyLifting.LR.CongruenceIsotypicEigenvalues _root_.TameTaylorWilesSystems.CgF _root_.TameTaylorWilesSystems.IntegralTwistedLevel _root_.TameTaylorWilesSystems.ReducedTraces _root_.TameTaylorWilesSystems.IntegralEigenvalues₂ _root_.TameTaylorWilesSystems.HeckeOperatorCongruence _root_.TameTaylorWilesSystems.RootOfUnityEvaluation _root_.TameTaylorWilesSystems.GroupRingTwist _root_.AutomorphyLifting.LR.HeckeModuleSystems
namespace IC
open _root_.TameTaylorWilesSystems.CgU.IC
variable (c : IC)
theorem hz1 : (1 : Ql c.l) ^ (c.l ^ c.K) = 1 := one_pow _
theorem eval_one_eq_augmentation₂ (y : c.A) : c.evZ c.hz1 y = ((PolarisedDeformation.aug c.E 1 c.K y : OE c.E) : Ql c.l) := by
  show ParahoricCharacters.ev c.E c.K 1 y = _
  simp [PolarisedDeformation.aug, AddMonoidAlgebra.lift_apply, ParahoricCharacters.ev, Finsupp.sum]
theorem χZ_one : c.χZ c.hz1 = 1 := by
  funext w' j y
  simp only [χZ, Pi.one_apply]
  by_cases hw : c.w = w'
  · subst hw
    rw [χA_w, groupRingTameChar]
    split_ifs
    · show ParahoricCharacters.ev c.E c.K 1 _ = 1
      rw [ev_single]; simp
    · exact map_one _
  · simp [χA, dif_neg hw]
def cyclicAugmentationRingHom : c.A →+* OE c.E := (PolarisedDeformation.aug c.E 1 c.K).toRingHom
instance augLocal : IsLocalHom c.cyclicAugmentationRingHom := by
  refine ⟨fun y hy => ?_⟩
  by_contra h
  have hmax : y ∈ maximalIdeal c.A := (IsLocalRing.mem_maximalIdeal _).2 h
  have := (c.mem_max y).1 hmax
  exact (IsLocalRing.mem_maximalIdeal _).1 (LocalLiftingRing.mem_lam.2 this) hy
theorem augmentation_eigenvalue_eq (j : c.J) : c.cyclicAugmentationRingHom (c.aA j) = c.aO j := (PolarisedDeformation.aug c.E 1 c.K).commutes _
theorem hL (A' : Type) [CommRing A'] [IsLocalRing A'] (φ : OE c.E →+* A') (hA' : IsCompleteNoetherianLocal₇ A') (hφ : IsLocalHom φ) :
    Loc (maximalIdeal A') (fun j => Matrix.toLin' (((mat c.bs (c.O c.A j)).map c.cyclicAugmentationRingHom).map φ))
      (fun j => φ (c.aO j)) ⊤ = LinearMap.range (Matrix.toLin' ((c.e.map c.cyclicAugmentationRingHom).map φ)) := by
  set ψ : c.A →+* A' := φ.comp c.cyclicAugmentationRingHom
  haveI : IsLocalHom ψ := RingHom.isLocalHom_comp φ c.cyclicAugmentationRingHom
  have hloc := c.loc A' ψ hA' inferInstance
  have hb := (c.twistedFormsBasis_baseChange_spec A' ψ).1
  have hspan := (c.twistedFormsBasis_baseChange_spec A' ψ).2
  have hmat : ∀ j, ((mat c.bs (c.O c.A j)).map c.cyclicAugmentationRingHom).map φ = mat (fun i => pf ψ (c.bs i)) (c.O A' j) :=
    fun j => by rw [Matrix.map_map, ← c.map_operatorMatrix ψ j]; rfl
  have ha : ∀ j, φ (c.aO j) = ψ (c.aA j) := fun j => by simp only [ψ, RingHom.comp_apply, c.augmentation_eigenvalue_eq]
  have he : (c.e.map c.cyclicAugmentationRingHom).map φ = c.e.map ψ := by rw [Matrix.map_map]; rfl
  simp only [hmat, ha, he]
  ext v
  have key := basisCombination_mem_localization_iff (maximalIdeal A') (fun i => pf ψ (c.bs i)) hb (c.O A') (fun j => ψ (c.aA j))
    (fun j k => c.heckeOperator_basis_mem_span ψ j k) v
  rw [SetLike.mem_coe, ← key, hspan]
  change _ ∈ Loc (maximalIdeal A') (c.O A') (fun j => ψ (c.aA j)) (c.SR A' ψ) ↔ _
  rw [hloc, range_idempotent_map_eq_range_factor c.RC c.colMatrix_mul_rowMatrix_eq_idempotent ψ]
  constructor
  · rintro ⟨u, hu, heq⟩
    rw [← cb_injective_of_linearIndependent _ hb heq]; exact hu
  · intro hv; exact ⟨v, hv, rfl⟩
end IC
end CgU
end
end LR
end
section
open scoped Matrix Classical NumberField
open IsDedekindDomain IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing
namespace LR
open _root_.TameTaylorWilesSystems
noncomputable section
namespace CgU
open _root_.TameTaylorWilesSystems.CgU
open _root_.TameTaylorWilesSystems.SphericalAtGoodPlaces hiding S_le_Iso' eig
open _root_.TameTaylorWilesSystems.TaylorWilesLevels hiding Ctx
open _root_.TameTaylorWilesSystems.IwahoriCharacters _root_.AutomorphyLifting.LR.CongruenceIsotypicEigenvalues _root_.TameTaylorWilesSystems.CgF _root_.TameTaylorWilesSystems.IntegralTwistedLevel _root_.TameTaylorWilesSystems.ReducedTraces _root_.TameTaylorWilesSystems.IntegralEigenvalues₂ _root_.TameTaylorWilesSystems.HeckeOperatorCongruence _root_.TameTaylorWilesSystems.RootOfUnityEvaluation _root_.TameTaylorWilesSystems.GroupRingTwist _root_.AutomorphyLifting.LR.HeckeModuleSystems
namespace IC
open _root_.TameTaylorWilesSystems.CgU.IC
export _root_.TameTaylorWilesSystems.CgU.IC (frob_gal residueMap_eq_residue)
variable (c : IC)
theorem tr_σ (h : G) (hh : h ∈ Gal c.L) : (gen (c.𝒜.r c.x) h).val.trace = (gen c.σ h).val.trace := by
  obtain ⟨X, hX⟩ := c.iso
  rw [hX h hh, Units.val_mul, Units.val_mul, Matrix.trace_mul_cycle, Units.inv_mul, Matrix.one_mul]
theorem close_σ (j : c.J) : ‖(gen (c.𝒜.r c.x) j.1.2.2⁻¹).val.trace - ((c.aO j : OE c.E) : Ql c.l)‖ < 1 := by
  have hg := frob_gal j.2.2.2.2
  have e0 : (c.ρb j.1.2.2⁻¹).val.trace = residue (Ol c.l) (c.σ j.1.2.2⁻¹).val.trace := by
    rw [← trace_red, c.lift.2 _ hg]
  have e1 : residue (Ol c.l) (c.σ j.1.2.2⁻¹).val.trace =
      residue (Ol c.l) (⟨((c.aO j : OE c.E) : Ql c.l), (c.aO j).2.2⟩ : Ol c.l) := by
    rw [← residueMap_eq_residue, c.residue_eigenvalue_eq_trace_frobenius j, e0]
  have e2 := (res_eq_iff _ _).1 e1
  rw [c.tr_σ _ hg, trace_gen]
  exact e2
theorem x_piece : ∃ u, u ∈ c.Pd c.hz1 c.x ∧ u ≠ 0 := by
  have hS := c.baseChangedForms_rootOfUnity_eq c.hz1
  rw [c.χZ_one] at hS
  obtain ⟨f, hf, hf0⟩ := (Submodule.ne_bot_iff _).1 c.occ
  have hf' : f ∈ c.𝒜.V c.x ⊓ c.SR (Ql c.l) (c.evZ c.hz1) := ⟨hf.1, by rw [hS]; exact hf.2⟩
  have hfr : f ∈ LinearMap.range (cb (A := Ql c.l) fun i => pf (c.evZ c.hz1) (c.bs i)) := by
    rw [range_basisCombination, ← c.baseChangedForms_rootOfUnity_eq_span]; exact hf'.2
  obtain ⟨v, hv⟩ := hfr
  have hvP : v ∈ c.RootOfUnityCoordinatePiece c.hz1 c.x := by rw [RootOfUnityCoordinatePiece, Submodule.mem_comap, hv]; exact hf'
  have hv0 : v ≠ 0 := fun h => hf0 (by rw [← hv, h, map_zero])
  have hmap : ∀ (M : Matrix (Fin c.D0) (Fin c.D0) c.A), (M.map c.cyclicAugmentationRingHom).map (io c.E) = M.map (c.evZ c.hz1) :=
    fun M => by rw [Matrix.map_map]; congr 1; funext y; exact (c.eval_one_eq_augmentation₂ y).symm
  have hev : ∀ j, ((mat c.bs (c.O c.A j)).map c.cyclicAugmentationRingHom).map (io c.E) *ᵥ v =
      (gen (c.𝒜.r c.x) j.1.2.2⁻¹).val.trace • v := fun j => by
    rw [hmap]; exact c.heckeMatrix_mulVec_eq_trace_smul₂ c.hz1 c.x j hvP
  have he' : c.e.map c.cyclicAugmentationRingHom ∈ Algebra.adjoin (OE c.E) (Set.range fun j => (mat c.bs (c.O c.A j)).map c.cyclicAugmentationRingHom) :=
    adjoin_map _ c.cyclicAugmentationRingHom c.e c.e_adj
  have hee : c.e.map c.cyclicAugmentationRingHom * c.e.map c.cyclicAugmentationRingHom = c.e.map c.cyclicAugmentationRingHom := by rw [← Matrix.map_mul, c.e_idem]
  have hid := (TaylorWilesLevels.eig_idem c.E c.fd (fun j => (mat c.bs (c.O c.A j)).map c.cyclicAugmentationRingHom) c.aO (c.e.map c.cyclicAugmentationRingHom) he' hee
    (fun A' _ _ φ h1 h2 => c.hL A' φ h1 h2) v hv0 _ hev).1 (fun j => c.close_σ j)
  rw [hmap] at hid
  refine ⟨c.R.map (c.evZ c.hz1) *ᵥ v, ?_, fun h => hv0 ?_⟩
  · rw [Pd, Submodule.mem_comap, Matrix.toLin'_apply, Matrix.mulVec_mulVec, ← Matrix.map_mul, c.colMatrix_mul_rowMatrix_eq_idempotent, hid]
    exact hvP
  · rw [← hid, ← c.colMatrix_mul_rowMatrix_eq_idempotent, Matrix.map_mul, ← Matrix.mulVec_mulVec, h, Matrix.mulVec_zero]
end IC
end CgU
end
end LR
end
end AutomorphyLifting
end
