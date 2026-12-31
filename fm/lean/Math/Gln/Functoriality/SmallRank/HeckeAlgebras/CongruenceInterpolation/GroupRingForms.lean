import Gln.Functoriality.SmallRank.HeckeAlgebras.CongruenceInterpolation.CommonEigenvector
import Gln.Functoriality.SmallRank.HeckeAlgebras.TaylorWilesSystems.BaseLevelHeckeMatrices
import Gln.Functoriality.SmallRank.HeckeAlgebras.TaylorWilesSystems.AbstractAutomorphicData
section

open scoped Matrix Classical NumberField
open IsDedekindDomain IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing

namespace TameTaylorWilesSystems
noncomputable section
namespace CgU
open IwahoriCharacters SphericalAtGoodPlaces CgF IntegralTwistedLevel ReducedTraces IntegralEigenvalues₂ HeckeOperatorCongruence RootOfUnityEvaluation GroupRingTwist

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
  occ : 𝒜.OccursAtLevel₂ {w} b 1 x
  lift : σ ∈ Lifts (Gal L) ρb
  iso : AutomorphyLiftingStatement.Iso (Gal L) (gen σ) (gen (𝒜.r x))
  hcK : c < K
  apos : 0 < a
  formsFiniteFreeBaseChange₂ : TameTaylorWilesSystems.T.FormsFiniteFreeBaseChange
  locBC : TameTaylorWilesSystems.T.LocalisationIdempotentBaseChange
  h1 : TameTaylorWilesSystems.T.H1
  hmext : PolarisedDeformation.D.HeckeOperatorsExtend

attribute [instance] IC.fct IC.nf IC.grp IC.fin IC.deq

namespace IC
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

theorem exists_tameLogarithm : ∃ γ : Fv c.w → ZMod (c.l ^ c.K),
    (∀ x y, Valued.v x = 1 → Valued.v y = 1 → γ (x * y) = γ x + γ y) ∧
    (∀ x, Valued.v (x - 1) < 1 → γ x = 0) ∧ ∀ m, ∃ y, Valued.v y = 1 ∧ γ y = m :=
  TaylorWilesLevels.tameLog _ c.w (c.l ^ c.K) (pow_pos (Fact.out : c.l.Prime).pos _) c.hdvd

def γ : Fv c.w → ZMod (c.l ^ c.K) := Classical.choose c.exists_tameLogarithm
theorem γ_add : ∀ x y, Valued.v x = 1 → Valued.v y = 1 → c.γ (x * y) = c.γ x + c.γ y :=
  (Classical.choose_spec c.exists_tameLogarithm).1
theorem γ_one : ∀ x, Valued.v (x - 1) < 1 → c.γ x = 0 := (Classical.choose_spec c.exists_tameLogarithm).2.1
theorem γ_onto : ∀ m, ∃ y, Valued.v y = 1 ∧ c.γ y = m := (Classical.choose_spec c.exists_tameLogarithm).2.2

def χA : ∀ w' : Pl c.L, Fin c.a → Fv w' → c.A := fun w' =>
  if h : c.w = w' then h ▸ groupRingTameChar c.E c.K c.a c.γ else fun _ _ => 1

theorem χA_w : c.χA c.w = groupRingTameChar c.E c.K c.a c.γ := by simp [χA]

theorem tame_χA (j : Fin c.a) : IsTameChar c.w (c.χA c.w j) := by
  rw [χA_w]; exact isTameChar_groupRingTameChar c.γ_add c.γ_one j

def τA (g : c.Γ) : Matrix c.ι c.ι c.A := (c.τ g).map (algebraMap (OE c.E) c.A)

theorem admissible_map_groupRingChar {R : Type} [CommRing R] (φ : c.A →+* R) :
    Adm c.F c.T {c.w} c.b (fun w' j y => φ (c.χA w' j y)) := by
  refine ⟨fun w' hw' => ?_, fun w1 h1 w2 h2 hne =>
    absurd ((Finset.mem_singleton.1 h1).trans (Finset.mem_singleton.1 h2).symm) hne⟩
  rw [Finset.mem_singleton] at hw'; subst hw'
  exact ⟨c.hw, c.hmono, c.hb, fun j => tame_map φ (c.tame_χA j)⟩

theorem repOn_groupRingRep : RepOn c.U c.τA :=
  ⟨by simp only [τA, c.𝒜.rep.1]; exact Matrix.map_one _ (map_zero _) (map_one _), fun x hx y hy => by
    simp only [τA, c.𝒜.rep.2 x hx y hy]; exact Matrix.map_mul (f := algebraMap (OE c.E) c.A)⟩

def tw : c.Γ → Matrix c.ι c.ι c.A := twG c.D {c.w} c.b c.χA c.τA

theorem basis_ex : ∃ (d : ℕ) (bs : Fin d → c.Γ → c.ι → c.A), ∀ (R : Type) [CommRing R] (φ : c.A →+* R),
    LinearIndependent R (fun i => pf φ (bs i)) ∧
      Submodule.span R (Set.range fun i => pf φ (bs i)) = AlgebraicForms₃ c.Δ (c.D.lev {c.w} c.b) fun g => (c.tw g).map φ := by
  have hrep := repOn_twistedRep c.D (by simpa using c.admissible_map_groupRingChar (RingHom.id c.A)) c.repOn_groupRingRep
  have hsm : Small c.A c.Δ (c.D.lev {c.w} c.b) :=
    IntegralTwistedLevel.small_sub (algebraMap (OE c.E) c.A) inf_le_left (lev_fin c.D c.adm) c.𝒜.small
  exact c.formsFiniteFreeBaseChange₂ c.Γ c.A c.ι c.Δ _ c.tw hrep hsm

def D0 : ℕ := Classical.choose c.basis_ex
def bs : Fin c.D0 → c.Γ → c.ι → c.A := Classical.choose (Classical.choose_spec c.basis_ex)
theorem basis_linearIndependent_and_span_eq (R : Type) [CommRing R] (φ : c.A →+* R) :
    LinearIndependent R (fun i => pf φ (c.bs i)) ∧
      Submodule.span R (Set.range fun i => pf φ (c.bs i)) = AlgebraicForms₃ c.Δ (c.D.lev {c.w} c.b) fun g => (c.tw g).map φ :=
  Classical.choose_spec (Classical.choose_spec c.basis_ex) R φ

def SR (R : Type) [CommRing R] (φ : c.A →+* R) : Submodule R (c.Γ → c.ι → R) :=
  AlgebraicForms₃ c.Δ (c.D.lev {c.w} c.b) fun g => (c.tw g).map φ

theorem baseChangeForms_eq (R : Type) [CommRing R] (φ : c.A →+* R) :
    c.SR R φ = c.D.S c.Δ (fun g => (c.τA g).map φ) {c.w} c.b (fun w' j y => φ (c.χA w' j y)) := by
  rw [SR, levelForms_eq_algebraicForms_twist]
  congr 1
  funext g
  exact twistedRep_map c.D φ _ _ _ _ g
end IC
end CgU
end
end TameTaylorWilesSystems
end
section

open scoped Matrix Classical NumberField
open IsDedekindDomain IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing

namespace TameTaylorWilesSystems
noncomputable section
namespace CgU
open IwahoriCharacters SphericalAtGoodPlaces CgF IntegralTwistedLevel ReducedTraces IntegralEigenvalues₂ HeckeOperatorCongruence RootOfUnityEvaluation GroupRingTwist
namespace IC
variable (c : IC)

theorem not_apart_self {L : Fld} {F : Fld} {w : Pl L} {P : Ideal Zb} (h : Ov w P) : ¬ Apart F w w :=
  fun hA => hA P P h h ⟨1, Subgroup.one_mem _, by simp⟩

def J : Type := {j : Pl c.L × Ideal Zb × G // Gd c.F c.T j.1 ∧ Ov j.1 j.2.1 ∧ Apart c.F j.1 c.w ∧
  IsFrob c.L j.2.1 j.2.2}

def ϖf (w' : Pl c.L) : (Fv w')ˣ := Classical.choose (IntegralEigenvalues₂.exists_unif w')
theorem ϖf_spec (w' : Pl c.L) : Unif (c.ϖf w') := Classical.choose_spec (IntegralEigenvalues₂.exists_unif w')

def O (R : Type) [CommRing R] (j : c.J) : Module.End R (c.Γ → c.ι → R) :=
  hkR (c.D.tr j.1.1 R c.ι) (Kx j.1.1 c.a) (Kx j.1.1 c.a) 1 (diagonalPowerOnSet (c.ϖf j.1.1) (firstS c.a 1))

theorem repOn_map_groupRingRep {R : Type} [CommRing R] (φ : c.A →+* R) : RepOn c.U fun g => (c.τA g).map φ :=
  ⟨show (c.τA 1).map φ = 1 by rw [c.repOn_groupRingRep.1]; exact Matrix.map_one _ (map_zero _) (map_one _),
   fun x hx y hy => show (c.τA (x * y)).map φ = (c.τA x).map φ * (c.τA y).map φ by
     rw [c.repOn_groupRingRep.2 x hx y hy]; exact Matrix.map_mul⟩

theorem invR {R : Type} [CommRing R] (φ : c.A →+* R) :
    ∀ w', Gd c.F c.T w' → ∀ g h, (c.τA (g * c.D.i w' h)).map φ = (c.τA g).map φ :=
  fun w' hw' g h => by simp only [τA, c.𝒜.inv w' hw' g h]

theorem hO (R : Type) [CommRing R] (φ : c.A →+* R) (j : c.J) : ∀ f ∈ c.SR R φ, c.O R j f ∈ c.SR R φ := by
  obtain ⟨⟨w1, P1, φ1⟩, hj1, hj2, hj3, hj4⟩ := j
  intro f hf
  rw [baseChangeForms_eq] at hf ⊢
  refine TaylorWilesLevels.hkS c.a c.F c.L c.T c.Γ c.U c.Δ c.D c.ι R _ {c.w} c.b _ w1 (Kx w1 c.a) 1 _ ParahoricHeckeTheory.finIdx
    (c.repOn_map_groupRingRep φ) (c.invR φ) (c.admissible_map_groupRingChar φ) hj1 (fun w'' hw'' _ => ?_) (fun h => ?_) (fun _ => ⟨rfl, rfl⟩)
    (fun _ _ _ => rfl) f hf
  · rw [Finset.mem_singleton.1 hw'']; exact hj3
  · rw [Finset.mem_singleton] at h
    subst h
    exact absurd hj3 (not_apart_self hj2)

theorem hbc (R : Type) [CommRing R] (φ : c.A →+* R) (j : c.J) (f : c.Γ → c.ι → c.A) :
    pf φ (c.O c.A j f) = c.O R j (pf φ f) := mapCoeff_heckeOperator_spherical c.D φ j.1.1 _ f

theorem mapCoeff_mem_baseChangeForms {R : Type} [CommRing R] (φ : c.A →+* R) {f : c.Γ → c.ι → c.A}
    (hf : f ∈ c.SR c.A (RingHom.id c.A)) : pf φ f ∈ c.SR R φ := by
  rw [SR, ← (c.basis_linearIndependent_and_span_eq c.A (RingHom.id c.A)).2] at hf
  obtain ⟨k, hk⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 hf
  rw [SR, ← (c.basis_linearIndependent_and_span_eq R φ).2, ← hk, mapCoeff_sum]
  exact Submodule.sum_mem _ fun i _ => by
    rw [pf_smul]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

abbrev evZ {ζ : Ql c.l} (hζ : ζ ^ (c.l ^ c.K) = 1) : c.A →+* Ql c.l := evR ParahoricCharacters.gRhom c.E c.K hζ

def χZ {ζ : Ql c.l} (hζ : ζ ^ (c.l ^ c.K) = 1) : ∀ w' : Pl c.L, Fin c.a → Fv w' → Ql c.l :=
  fun w' j y => c.evZ hζ (c.χA w' j y)

theorem baseChangeForms_eval_rootOfUnity {ζ : Ql c.l} (hζ : ζ ^ (c.l ^ c.K) = 1) :
    c.SR (Ql c.l) (c.evZ hζ) = c.D.S c.Δ (fun g => (c.τ g).map (↑)) {c.w} c.b (c.χZ hζ) := by
  rw [baseChangeForms_eq]
  congr 1
  funext g
  ext i k
  simp only [τA, Matrix.map_apply]
  exact ev_algebraMap c.E c.K ζ _

theorem heckeOp_eq_trace_smul {ζ : Ql c.l} (hζ : ζ ^ (c.l ^ c.K) = 1) (j : c.J) (x' : c.𝒜.X) {f : c.Γ → c.ι → Ql c.l}
    (hf : f ∈ c.𝒜.V x' ⊓ c.SR (Ql c.l) (c.evZ hζ)) :
    c.O (Ql c.l) j f = (gen (c.𝒜.r x') j.1.2.2⁻¹).val.trace • f := by
  rw [baseChangeForms_eval_rootOfUnity] at hf
  exact eig c.D c.𝒜 (c.admissible_map_groupRingChar (c.evZ hζ)) x' j.2.1 (fun w'' hw'' => by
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
    have hfZ := c.mapCoeff_mem_baseChangeForms (c.evZ hζ) hf
    have hsp := c.𝒜.span {c.w} c.b (c.χZ hζ) (c.admissible_map_groupRingChar (c.evZ hζ))
    rw [← baseChangeForms_eval_rootOfUnity] at hsp
    refine TaylorWilesLevels.comm_of_pieces (fun x' => c.𝒜.V x' ⊓ c.SR (Ql c.l) (c.evZ hζ)) _ _
      (fun x' => ⟨_, fun g hg => c.heckeOp_eq_trace_smul hζ j x' hg⟩) (fun x' => ⟨_, fun g hg => c.heckeOp_eq_trace_smul hζ j' x' hg⟩) _
      (hsp hfZ)
  have := congrFun (congrFun key γ0) i
  simp only [pf] at this
  rw [← groupRingEval_apply ParahoricCharacters.gRhom c.E c.K hζ, map_sub, sub_eq_zero]
  exact this
end IC
end CgU
end
end TameTaylorWilesSystems
end
section

open scoped Matrix Classical NumberField
open IsDedekindDomain IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing

namespace TameTaylorWilesSystems
noncomputable section
namespace CgU
open IwahoriCharacters SphericalAtGoodPlaces CgF IntegralTwistedLevel ReducedTraces IntegralEigenvalues₂ HeckeOperatorCongruence RootOfUnityEvaluation GroupRingTwist TaylorWilesLevels
namespace IC
variable (c : IC)

theorem frob_gal {L : Fld} {P : Ideal Zb} {φ : G} (h : IsFrob L P φ) : φ⁻¹ ∈ Gal L :=
  Subgroup.inv_mem _ h.1

theorem tr_range (g : G) (hg : g ∈ Gal c.L) : (c.ρb g).val.trace ∈ (rs c.E).range :=
  Subring.sum_mem _ fun i _ => c.ovr.2.2 g hg i i

def aO (j : c.J) : OE c.E := Classical.choose (c.tr_range _ (frob_gal j.2.2.2.2))
theorem residue_lift_eq_trace (j : c.J) : rs c.E (c.aO j) = (c.ρb j.1.2.2⁻¹).val.trace :=
  Classical.choose_spec (c.tr_range _ (frob_gal j.2.2.2.2))
def aA (j : c.J) : c.A := algebraMap (OE c.E) c.A (c.aO j)

theorem exists_matrix_localisedForms_eq_range : ∃ (e : Matrix (Fin c.D0) (Fin c.D0) c.A) (d : ℕ) (C : Matrix (Fin c.D0) (Fin d) c.A)
    (R : Matrix (Fin d) (Fin c.D0) c.A), e ∈ Algebra.adjoin c.A (Set.range fun j => mat c.bs (c.O c.A j)) ∧
      R * C = 1 ∧ C * R = e ∧ ∀ (A' : Type) [CommRing A'] [IsLocalRing A'] (φ : c.A →+* A'), IsCompleteNoetherianLocal₇ A' →
        IsLocalHom φ → Loc (maximalIdeal A') (c.O A') (fun j => φ (c.aA j)) (c.SR A' φ) =
          ↑(Submodule.map (cb fun i => pf φ (c.bs i)) (LinearMap.range (Matrix.toLin' (C.map φ)))) :=
  TaylorWilesLevels.loc_free c.cl c.locBC c.bs c.SR c.basis_linearIndependent_and_span_eq c.O c.hO c.hbc c.hcomm c.aA

def e : Matrix (Fin c.D0) (Fin c.D0) c.A := Classical.choose c.exists_matrix_localisedForms_eq_range
def dd : ℕ := Classical.choose (Classical.choose_spec c.exists_matrix_localisedForms_eq_range)
def C : Matrix (Fin c.D0) (Fin c.dd) c.A := Classical.choose (Classical.choose_spec (Classical.choose_spec c.exists_matrix_localisedForms_eq_range))
def R : Matrix (Fin c.dd) (Fin c.D0) c.A :=
  Classical.choose (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec c.exists_matrix_localisedForms_eq_range)))
theorem e_adj : c.e ∈ Algebra.adjoin c.A (Set.range fun j => mat c.bs (c.O c.A j)) :=
  (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec c.exists_matrix_localisedForms_eq_range)))).1
theorem RC : c.R * c.C = 1 :=
  (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec c.exists_matrix_localisedForms_eq_range)))).2.1
theorem column_mul_row_eq_idempotent : c.C * c.R = c.e :=
  (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec c.exists_matrix_localisedForms_eq_range)))).2.2.1
theorem loc (A' : Type) [CommRing A'] [IsLocalRing A'] (φ : c.A →+* A') (h1 : IsCompleteNoetherianLocal₇ A') (h2 : IsLocalHom φ) :
    Loc (maximalIdeal A') (c.O A') (fun j => φ (c.aA j)) (c.SR A' φ) =
      ↑(Submodule.map (cb fun i => pf φ (c.bs i)) (LinearMap.range (Matrix.toLin' (c.C.map φ)))) :=
  (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec c.exists_matrix_localisedForms_eq_range)))).2.2.2
    A' φ h1 h2

theorem e_idem : c.e * c.e = c.e := by
  simp only [← c.column_mul_row_eq_idempotent, Matrix.mul_assoc]; rw [← Matrix.mul_assoc c.R c.C, c.RC, Matrix.one_mul]
theorem eC : c.e * c.C = c.C := by
  rw [← c.column_mul_row_eq_idempotent, Matrix.mul_assoc, c.RC, Matrix.mul_one]

theorem heckeOp_basis_mem_span {R' : Type} [CommRing R'] (φ : c.A →+* R') (j : c.J) (i : Fin c.D0) :
    c.O R' j (pf φ (c.bs i)) ∈ Submodule.span R' (Set.range fun i => pf φ (c.bs i)) := by
  have h2 : c.SR R' φ = Submodule.span R' (Set.range fun i => pf φ (c.bs i)) := (c.basis_linearIndependent_and_span_eq R' φ).2.symm
  rw [← h2]; apply c.hO R' φ j; rw [h2]
  exact Submodule.subset_span ⟨i, rfl⟩

theorem map_operatorMatrix {R' : Type} [CommRing R'] (φ : c.A →+* R') (j : c.J) :
    (mat c.bs (c.O c.A j)).map φ = mat (fun i => pf φ (c.bs i)) (c.O R' j) := by
  have mem0 : ∀ i, c.O c.A j (c.bs i) ∈ Submodule.span c.A (Set.range c.bs) := fun i => by
    exact c.heckeOp_basis_mem_span (RingHom.id c.A) j i
  exact (mat_map φ ⟨⟨pf φ, by ext; simp [pf]⟩, by intros; ext; simp [pf]⟩ (fun _ _ => by ext; simp [pf])
    c.bs (c.basis_linearIndependent_and_span_eq R' φ).1 (c.O c.A j) (c.O R' j) mem0 (fun i => (c.hbc R' φ j (c.bs i)).symm)).symm

theorem adjoin_eig' {R' K' : Type} [CommRing R'] [Field K'] {D : ℕ} {J' : Type}
    (T' : J' → Matrix (Fin D) (Fin D) R') (ψ : R' →+* K') (v : Fin D → K') (μ : J' → K')
    (hv : ∀ j, (T' j).map ψ *ᵥ v = μ j • v) :
    ∀ y ∈ Algebra.adjoin R' (Set.range T'), ∃ s : K', y.map ψ *ᵥ v = s • v := by
  intro y hy
  induction hy using Algebra.adjoin_induction with
  | mem y hy => obtain ⟨j, rfl⟩ := hy; exact ⟨μ j, hv j⟩
  | algebraMap r =>
    refine ⟨ψ r, ?_⟩
    rw [Matrix.algebraMap_eq_diagonal, Matrix.diagonal_map (map_zero ψ)]
    funext i; simp [Matrix.mulVec_diagonal]
  | add y z _ _ hy hz =>
    obtain ⟨s, hs⟩ := hy; obtain ⟨t, ht⟩ := hz
    exact ⟨s + t, by rw [Matrix.map_add ψ (map_add ψ), Matrix.add_mulVec, hs, ht, add_smul]⟩
  | mul y z _ _ hy hz =>
    obtain ⟨s, hs⟩ := hy; obtain ⟨t, ht⟩ := hz
    exact ⟨s * t, by rw [Matrix.map_mul, ← Matrix.mulVec_mulVec, ht, Matrix.mulVec_smul, hs, smul_smul, mul_comm]⟩

def CoordinatePieceAtRoot {ζ : Ql c.l} (hζ : ζ ^ (c.l ^ c.K) = 1) (x' : c.𝒜.X) : Submodule (Ql c.l) (Fin c.D0 → Ql c.l) :=
  (c.𝒜.V x' ⊓ c.SR (Ql c.l) (c.evZ hζ)).comap (cb fun i => pf (c.evZ hζ) (c.bs i))

theorem heckeMatrix_mulVec_eq_trace_smul {ζ : Ql c.l} (hζ : ζ ^ (c.l ^ c.K) = 1) (x' : c.𝒜.X) (j : c.J) {z : Fin c.D0 → Ql c.l}
    (hz : z ∈ c.CoordinatePieceAtRoot hζ x') :
    (mat c.bs (c.O c.A j)).map (c.evZ hζ) *ᵥ z = (gen (c.𝒜.r x') j.1.2.2⁻¹).val.trace • z := by
  apply cb_injective_of_linearIndependent _ (c.basis_linearIndependent_and_span_eq (Ql c.l) (c.evZ hζ)).1
  rw [c.map_operatorMatrix, mat_spec _ _ (c.heckeOp_basis_mem_span (c.evZ hζ) j), map_smul]
  exact c.heckeOp_eq_trace_smul hζ j x' hz
end IC
end CgU
end
end TameTaylorWilesSystems
end
section

open scoped Matrix Classical NumberField
open IsDedekindDomain IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing

namespace TameTaylorWilesSystems
noncomputable section
namespace CgU
open IwahoriCharacters SphericalAtGoodPlaces CgF IntegralTwistedLevel ReducedTraces IntegralEigenvalues₂ HeckeOperatorCongruence RootOfUnityEvaluation GroupRingTwist TaylorWilesLevels

theorem toLin'_sub_pow {R' : Type} [CommRing R'] {D : ℕ} (M : Matrix (Fin D) (Fin D) R') (a : R') (n : ℕ)
    (x : Fin D → R') : ((Matrix.toLin' M - a • 1) ^ n) x = ((M - a • 1) ^ n) *ᵥ x := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', Module.End.mul_apply, ih, pow_succ', ← Matrix.mulVec_mulVec, LinearMap.sub_apply,
      LinearMap.smul_apply, Module.End.one_apply, Matrix.toLin'_apply, Matrix.sub_mulVec, Matrix.smul_mulVec,
      Matrix.one_mulVec]

theorem sub_pow_eig {K' : Type} [Field K'] {D : ℕ} (M : Matrix (Fin D) (Fin D) K') (a lam : K') (n : ℕ)
    (z : Fin D → K') (hz : M *ᵥ z = lam • z) : ((M - a • 1) ^ n) *ᵥ z = (lam - a) ^ n • z := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, Matrix.sub_mulVec, hz,
      Matrix.smul_mulVec, Matrix.one_mulVec, ← sub_smul, smul_smul, pow_succ', mul_comm]

theorem mem_smul_top_iff {R' : Type} [CommRing R'] {n : ℕ} (I : Ideal R') (x : Fin n → R') :
    x ∈ I • (⊤ : Submodule R' (Fin n → R')) ↔ ∀ i, x i ∈ I := by
  refine ⟨fun h i => mem_smul_top_pi I x h i, fun h => ?_⟩
  rw [TaylorWilesLevels.sum_single x]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem_smul (h i) Submodule.mem_top

theorem norm_sum_lt' {l : ℕ} [Fact l.Prime] {ι : Type} (s : Finset ι) (f : ι → Ql l) {r : ℝ} (hr : 0 < r)
    (h : ∀ i ∈ s, ‖f i‖ < r) : ‖∑ i ∈ s, f i‖ < r := by
  induction s using Finset.induction_on with
  | empty => simpa using hr
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt (h i (Finset.mem_insert_self i s))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj)))

theorem norm_sum_le' {l : ℕ} [Fact l.Prime] {ι : Type} (s : Finset ι) (f : ι → Ql l) {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ i ∈ s, ‖f i‖ ≤ r) : ‖∑ i ∈ s, f i‖ ≤ r := by
  induction s using Finset.induction_on with
  | empty => simpa using hr
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (h i (Finset.mem_insert_self i s))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj)))

namespace IC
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
  have hb := (c.basis_linearIndependent_and_span_eq c.A (RingHom.id c.A)).1
  have hL := c.loc c.A (RingHom.id c.A) c.cl (isLocalHom_id c.A)
  have hO' : ∀ j k, c.O c.A j (c.bs k) ∈ Submodule.span c.A (Set.range c.bs) := fun j k =>
    c.heckeOp_basis_mem_span (RingHom.id c.A) j k
  have hS : c.SR c.A (RingHom.id c.A) = Submodule.span c.A (Set.range c.bs) :=
    (c.basis_linearIndependent_and_span_eq c.A (RingHom.id c.A)).2.symm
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
end TameTaylorWilesSystems
end
section

open scoped Matrix Classical NumberField
open IsDedekindDomain IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing

namespace TameTaylorWilesSystems
noncomputable section
namespace CgU
open IwahoriCharacters SphericalAtGoodPlaces CgF IntegralTwistedLevel ReducedTraces IntegralEigenvalues₂ HeckeOperatorCongruence RootOfUnityEvaluation GroupRingTwist TaylorWilesLevels
namespace IC
variable (c : IC)

theorem close {ζ : Ql c.l} (hζ : ζ ^ (c.l ^ c.K) = 1) (x' : c.𝒜.X) {z : Fin c.D0 → Ql c.l}
    (hz : z ∈ c.CoordinatePieceAtRoot hζ x') (hz0 : z ≠ 0) (he : c.e.map (c.evZ hζ) *ᵥ z = z) (j : c.J) :
    ‖(gen (c.𝒜.r x') j.1.2.2⁻¹).val.trace - ((c.aO j : OE c.E) : Ql c.l)‖ < 1 := by
  obtain ⟨n, hn⟩ := c.pow_small j
  set φ := c.evZ hζ
  set W := mat c.bs (c.O c.A j) - c.aA j • (1 : Matrix (Fin c.D0) (Fin c.D0) c.A)
  set lam := (gen (c.𝒜.r x') j.1.2.2⁻¹).val.trace
  have hev := c.heckeMatrix_mulVec_eq_trace_smul hζ x' j hz
  have hExteriorPairMap : (W ^ n).map φ = ((mat c.bs (c.O c.A j)).map φ - φ (c.aA j) • 1) ^ n := by
    rw [← RingHom.mapMatrix_apply, map_pow, RingHom.mapMatrix_apply]
    congr 1
    ext i k
    simp [W, Matrix.one_apply, apply_ite φ]
  have h1 : (W ^ n).map φ *ᵥ z = (lam - φ (c.aA j)) ^ n • z := by
    rw [hExteriorPairMap]; exact sub_pow_eig _ _ _ n z hev
  have hzC : z = c.C.map φ *ᵥ (c.R.map φ *ᵥ z) := by
    rw [Matrix.mulVec_mulVec, ← Matrix.map_mul, c.column_mul_row_eq_idempotent, he]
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
    (hz : z ∈ c.CoordinatePieceAtRoot hζ x') (hz0 : z ≠ 0) (he : c.e.map (c.evZ hζ) *ᵥ z = z) :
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
  rw [e1, c.residue_lift_eq_trace j, ← c.lift.2 _ (frob_gal hφ'), trace_red]
end IC
end CgU
end
end TameTaylorWilesSystems
end
section

open scoped Matrix Classical NumberField
open IsDedekindDomain IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing

namespace TameTaylorWilesSystems
noncomputable section
namespace CgU
open IwahoriCharacters SphericalAtGoodPlaces CgF IntegralTwistedLevel ReducedTraces IntegralEigenvalues₂ HeckeOperatorCongruence RootOfUnityEvaluation GroupRingTwist TaylorWilesLevels
namespace IC
variable (c : IC)

theorem piece_scalar {ζ : Ql c.l} (hζ : ζ ^ (c.l ^ c.K) = 1) (x' : c.𝒜.X) {z : Fin c.D0 → Ql c.l}
    (hz : z ∈ c.CoordinatePieceAtRoot hζ x') : ∃ s : Ql c.l, c.e.map (c.evZ hζ) *ᵥ z = s • z ∧ (z ≠ 0 → (s = 0 ∨ s = 1)) := by
  obtain ⟨s, hs⟩ := adjoin_eig' (fun j => mat c.bs (c.O c.A j)) (c.evZ hζ) z
    (fun j => (gen (c.𝒜.r x') j.1.2.2⁻¹).val.trace) (fun j => c.heckeMatrix_mulVec_eq_trace_smul hζ x' j hz) c.e c.e_adj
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

theorem baseChangeForms_eq_span {ζ : Ql c.l} (hζ : ζ ^ (c.l ^ c.K) = 1) :
    c.SR (Ql c.l) (c.evZ hζ) = Submodule.span (Ql c.l) (Set.range fun i => pf (c.evZ hζ) (c.bs i)) :=
  (c.basis_linearIndependent_and_span_eq (Ql c.l) (c.evZ hζ)).2.symm

theorem fin_ex {ζ : Ql c.l} (hζ : ζ ^ (c.l ^ c.K) = 1) : ∃ s : Finset c.𝒜.X, c.x ∈ s ∧
    (⊤ : Submodule (Ql c.l) (Fin c.D0 → Ql c.l)) ≤ ⨆ x' ∈ s, c.CoordinatePieceAtRoot hζ x' := by
  have hS := c.baseChangeForms_eq_span hζ
  have hfg : (c.SR (Ql c.l) (c.evZ hζ)).FG := by rw [hS]; exact Submodule.fg_span (Set.finite_range _)
  have hsp := c.𝒜.span {c.w} c.b (c.χZ hζ) (c.admissible_map_groupRingChar (c.evZ hζ))
  rw [← c.baseChangeForms_eval_rootOfUnity] at hsp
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
    apply cb_injective_of_linearIndependent _ (c.basis_linearIndependent_and_span_eq (Ql c.l) (c.evZ hζ)).1
    rw [map_sum]; simp only [hzy]; exact hμ.symm
  rw [hz_eq]
  refine Submodule.sum_mem _ fun y hy => ?_
  have hy' : zy y ∈ c.CoordinatePieceAtRoot hζ y := by
    rw [CoordinatePieceAtRoot, Submodule.mem_comap, hzy]; exact (μ y).2
  exact Submodule.mem_iSup_of_mem y (Submodule.mem_iSup_of_mem (Finset.mem_insert_of_mem hy) hy')

def Pd {ζ : Ql c.l} (hζ : ζ ^ (c.l ^ c.K) = 1) (x' : c.𝒜.X) : Submodule (Ql c.l) (Fin c.dd → Ql c.l) :=
  (c.CoordinatePieceAtRoot hζ x').comap (Matrix.toLin' (c.C.map (c.evZ hζ)))

theorem top_le_iSup_localisedEigenspace {ζ : Ql c.l} (hζ : ζ ^ (c.l ^ c.K) = 1) (s : Finset c.𝒜.X)
    (hs : (⊤ : Submodule (Ql c.l) (Fin c.D0 → Ql c.l)) ≤ ⨆ x' ∈ s, c.CoordinatePieceAtRoot hζ x') :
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
    rw [Matrix.mulVec_mulVec, ← Matrix.map_mul, c.column_mul_row_eq_idempotent]
  have hv : v = ∑ y ∈ s, c.R.map φ *ᵥ (μ y : Fin c.D0 → Ql c.l) := inj_C c.RC φ hsum
  rw [hv]
  refine Submodule.sum_mem _ fun y hy => ?_
  have hmem : c.R.map φ *ᵥ (μ y : Fin c.D0 → Ql c.l) ∈ c.Pd hζ y := by
    show Matrix.toLin' (c.C.map φ) _ ∈ c.CoordinatePieceAtRoot hζ y
    rw [Matrix.toLin'_apply, Matrix.mulVec_mulVec, ← Matrix.map_mul, c.column_mul_row_eq_idempotent]
    obtain ⟨s', hs', -⟩ := c.piece_scalar hζ y (μ y).2
    rw [hs']; exact Submodule.smul_mem _ _ (μ y).2
  exact Submodule.mem_iSup_of_mem y (Submodule.mem_iSup_of_mem hy hmem)
end IC
end CgU
end
end TameTaylorWilesSystems
end
section

open scoped Matrix Classical NumberField
open IsDedekindDomain IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing

namespace TameTaylorWilesSystems
noncomputable section
namespace CgU
open IwahoriCharacters SphericalAtGoodPlaces CgF IntegralTwistedLevel ReducedTraces IntegralEigenvalues₂ HeckeOperatorCongruence RootOfUnityEvaluation GroupRingTwist TaylorWilesLevels

theorem adjoin_map {R' B' : Type} [CommRing R'] [CommRing B'] {D : ℕ} {J' : Type}
    (T' : J' → Matrix (Fin D) (Fin D) R') (ψ : R' →+* B') :
    ∀ y ∈ Algebra.adjoin R' (Set.range T'), y.map ψ ∈ Algebra.adjoin B' (Set.range fun j => (T' j).map ψ) := by
  intro y hy
  induction hy using Algebra.adjoin_induction with
  | mem y hy => obtain ⟨j, rfl⟩ := hy; exact Algebra.subset_adjoin ⟨j, rfl⟩
  | algebraMap r =>
    have : (algebraMap R' (Matrix (Fin D) (Fin D) R') r).map ψ = algebraMap B' _ (ψ r) := by
      rw [Matrix.algebraMap_eq_diagonal, Matrix.diagonal_map (map_zero ψ), Matrix.algebraMap_eq_diagonal]; rfl
    rw [this]; exact Subalgebra.algebraMap_mem _ _
  | add y z _ _ hy hz => rw [Matrix.map_add ψ (map_add ψ)]; exact Subalgebra.add_mem _ hy hz
  | mul y z _ _ hy hz => rw [Matrix.map_mul]; exact Subalgebra.mul_mem _ hy hz

namespace IC
variable (c : IC)

theorem hz1 : (1 : Ql c.l) ^ (c.l ^ c.K) = 1 := one_pow _

theorem eval_one_eq_augmentation (y : c.A) : c.evZ c.hz1 y = ((PolarisedDeformation.aug c.E 1 c.K y : OE c.E) : Ql c.l) := by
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

def augmentationRingHom : c.A →+* OE c.E := (PolarisedDeformation.aug c.E 1 c.K).toRingHom

instance augLocal : IsLocalHom c.augmentationRingHom := by
  refine ⟨fun y hy => ?_⟩
  by_contra h
  have hmax : y ∈ maximalIdeal c.A := (IsLocalRing.mem_maximalIdeal _).2 h
  have := (c.mem_max y).1 hmax
  exact (IsLocalRing.mem_maximalIdeal _).1 (LocalLiftingRing.mem_lam.2 this) hy

theorem augmentationRingHom_traceLift (j : c.J) : c.augmentationRingHom (c.aA j) = c.aO j := (PolarisedDeformation.aug c.E 1 c.K).commutes _

theorem hL (A' : Type) [CommRing A'] [IsLocalRing A'] (φ : OE c.E →+* A') (hA' : IsCompleteNoetherianLocal₇ A') (hφ : IsLocalHom φ) :
    Loc (maximalIdeal A') (fun j => Matrix.toLin' (((mat c.bs (c.O c.A j)).map c.augmentationRingHom).map φ))
      (fun j => φ (c.aO j)) ⊤ = LinearMap.range (Matrix.toLin' ((c.e.map c.augmentationRingHom).map φ)) := by
  set ψ : c.A →+* A' := φ.comp c.augmentationRingHom
  haveI : IsLocalHom ψ := RingHom.isLocalHom_comp φ c.augmentationRingHom
  have hloc := c.loc A' ψ hA' inferInstance
  have hb := (c.basis_linearIndependent_and_span_eq A' ψ).1
  have hspan := (c.basis_linearIndependent_and_span_eq A' ψ).2
  have hmat : ∀ j, ((mat c.bs (c.O c.A j)).map c.augmentationRingHom).map φ = mat (fun i => pf ψ (c.bs i)) (c.O A' j) :=
    fun j => by rw [Matrix.map_map, ← c.map_operatorMatrix ψ j]; rfl
  have ha : ∀ j, φ (c.aO j) = ψ (c.aA j) := fun j => by simp only [ψ, RingHom.comp_apply, c.augmentationRingHom_traceLift]
  have he : (c.e.map c.augmentationRingHom).map φ = c.e.map ψ := by rw [Matrix.map_map]; rfl
  simp only [hmat, ha, he]
  ext v
  have key := basisCombination_mem_localization_iff (maximalIdeal A') (fun i => pf ψ (c.bs i)) hb (c.O A') (fun j => ψ (c.aA j))
    (fun j k => c.heckeOp_basis_mem_span ψ j k) v
  rw [SetLike.mem_coe, ← key, hspan]
  change _ ∈ Loc (maximalIdeal A') (c.O A') (fun j => ψ (c.aA j)) (c.SR A' ψ) ↔ _
  rw [hloc, range_idempotent_map_eq_range_factor c.RC c.column_mul_row_eq_idempotent ψ]
  constructor
  · rintro ⟨u, hu, heq⟩
    rw [← cb_injective_of_linearIndependent _ hb heq]; exact hu
  · intro hv; exact ⟨v, hv, rfl⟩
end IC
end CgU
end
end TameTaylorWilesSystems
end
section

open scoped Matrix Classical NumberField
open IsDedekindDomain IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing

namespace TameTaylorWilesSystems
noncomputable section
namespace CgU
open IwahoriCharacters SphericalAtGoodPlaces CgF IntegralTwistedLevel ReducedTraces IntegralEigenvalues₂ HeckeOperatorCongruence RootOfUnityEvaluation GroupRingTwist TaylorWilesLevels
namespace IC
variable (c : IC)

theorem tr_σ (h : G) (hh : h ∈ Gal c.L) : (gen (c.𝒜.r c.x) h).val.trace = (gen c.σ h).val.trace := by
  obtain ⟨X, hX⟩ := c.iso
  rw [hX h hh, Units.val_mul, Units.val_mul, Matrix.trace_mul_cycle, Units.inv_mul, Matrix.one_mul]

theorem residueMap_eq_residue {l : ℕ} [Fact l.Prime] {E : Cf l} (o : OE E) :
    rs E o = residue (Ol l) (⟨(o : Ql l), o.2.2⟩ : Ol l) := rfl

theorem close_σ (j : c.J) : ‖(gen (c.𝒜.r c.x) j.1.2.2⁻¹).val.trace - ((c.aO j : OE c.E) : Ql c.l)‖ < 1 := by
  have hg := frob_gal j.2.2.2.2
  have e0 : (c.ρb j.1.2.2⁻¹).val.trace = residue (Ol c.l) (c.σ j.1.2.2⁻¹).val.trace := by
    rw [← trace_red, c.lift.2 _ hg]
  have e1 : residue (Ol c.l) (c.σ j.1.2.2⁻¹).val.trace =
      residue (Ol c.l) (⟨((c.aO j : OE c.E) : Ql c.l), (c.aO j).2.2⟩ : Ol c.l) := by
    rw [← residueMap_eq_residue, c.residue_lift_eq_trace j, e0]
  have e2 := (res_eq_iff _ _).1 e1
  rw [c.tr_σ _ hg, trace_gen]
  exact e2

theorem x_piece : ∃ u, u ∈ c.Pd c.hz1 c.x ∧ u ≠ 0 := by
  have hS := c.baseChangeForms_eval_rootOfUnity c.hz1
  rw [c.χZ_one] at hS
  obtain ⟨f, hf, hf0⟩ := (Submodule.ne_bot_iff _).1 c.occ
  have hf' : f ∈ c.𝒜.V c.x ⊓ c.SR (Ql c.l) (c.evZ c.hz1) := ⟨hf.1, by rw [hS]; exact hf.2⟩
  have hfr : f ∈ LinearMap.range (cb (A := Ql c.l) fun i => pf (c.evZ c.hz1) (c.bs i)) := by
    rw [range_basisCombination, ← c.baseChangeForms_eq_span]; exact hf'.2
  obtain ⟨v, hv⟩ := hfr
  have hvP : v ∈ c.CoordinatePieceAtRoot c.hz1 c.x := by rw [CoordinatePieceAtRoot, Submodule.mem_comap, hv]; exact hf'
  have hv0 : v ≠ 0 := fun h => hf0 (by rw [← hv, h, map_zero])
  have hmap : ∀ (M : Matrix (Fin c.D0) (Fin c.D0) c.A), (M.map c.augmentationRingHom).map (io c.E) = M.map (c.evZ c.hz1) :=
    fun M => by rw [Matrix.map_map]; congr 1; funext y; exact (c.eval_one_eq_augmentation y).symm
  have hev : ∀ j, ((mat c.bs (c.O c.A j)).map c.augmentationRingHom).map (io c.E) *ᵥ v =
      (gen (c.𝒜.r c.x) j.1.2.2⁻¹).val.trace • v := fun j => by
    rw [hmap]; exact c.heckeMatrix_mulVec_eq_trace_smul c.hz1 c.x j hvP
  have he' : c.e.map c.augmentationRingHom ∈ Algebra.adjoin (OE c.E) (Set.range fun j => (mat c.bs (c.O c.A j)).map c.augmentationRingHom) :=
    adjoin_map _ c.augmentationRingHom c.e c.e_adj
  have hee : c.e.map c.augmentationRingHom * c.e.map c.augmentationRingHom = c.e.map c.augmentationRingHom := by rw [← Matrix.map_mul, c.e_idem]
  have hid := (TaylorWilesLevels.eig_idem c.E c.fd (fun j => (mat c.bs (c.O c.A j)).map c.augmentationRingHom) c.aO (c.e.map c.augmentationRingHom) he' hee
    (fun A' _ _ φ h1 h2 => c.hL A' φ h1 h2) v hv0 _ hev).1 (fun j => c.close_σ j)
  rw [hmap] at hid
  refine ⟨c.R.map (c.evZ c.hz1) *ᵥ v, ?_, fun h => hv0 ?_⟩
  · rw [Pd, Submodule.mem_comap, Matrix.toLin'_apply, Matrix.mulVec_mulVec, ← Matrix.map_mul, c.column_mul_row_eq_idempotent, hid]
    exact hvP
  · rw [← hid, ← c.column_mul_row_eq_idempotent, Matrix.map_mul, ← Matrix.mulVec_mulVec, h, Matrix.mulVec_zero]
end IC
end CgU
end
end TameTaylorWilesSystems
end
section

open scoped Matrix Classical NumberField TensorProduct
open IsDedekindDomain IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing

namespace TameTaylorWilesSystems
noncomputable section
namespace CgU
open IwahoriCharacters SphericalAtGoodPlaces CgF IntegralTwistedLevel ReducedTraces IntegralEigenvalues₂ HeckeOperatorCongruence RootOfUnityEvaluation GroupRingTwist TaylorWilesLevels
namespace IC
variable (c : IC)

theorem prim_ex : ∃ ζ : Ql c.l, IsPrimitiveRoot ζ (c.l ^ c.K) :=
  HasEnoughRootsOfUnity.exists_primitiveRoot (Ql c.l) (c.l ^ c.K)
def ζ0 : Ql c.l := Classical.choose c.prim_ex
theorem hprim : IsPrimitiveRoot c.ζ0 (c.l ^ c.K) := Classical.choose_spec c.prim_ex
def ζk (k : ZMod (c.l ^ c.K)) : Ql c.l := c.ζ0 ^ k.val
theorem hk (k : ZMod (c.l ^ c.K)) : c.ζk k ^ (c.l ^ c.K) = 1 := by
  rw [ζk, ← pow_mul, mul_comm, pow_mul, c.hprim.pow_eq_one, one_pow]

instance npos : NeZero (c.l ^ c.K) := ⟨(pow_pos (Fact.out : c.l.Prime).pos c.K).ne'⟩

theorem ζk_inj : Function.Injective c.ζk := fun k k' h => by
  have := c.hprim.pow_inj (ZMod.val_lt k) (ZMod.val_lt k') h
  exact ZMod.val_injective _ this

abbrev MM : Type := Fin c.dd → c.A
abbrev SpecialisationSpace : Type := ZMod (c.l ^ c.K) → Fin c.dd → Ql c.l

def bM : Module.Basis (Σ _ : Fin c.dd, Fin 1 → ZMod (c.l ^ c.K)) (OE c.E) c.MM :=
  Pi.basis fun _ => AddMonoidAlgebra.basis (Fin 1 → ZMod (c.l ^ c.K)) (OE c.E)

instance instFreeSubtypeQlLMemSubringOEEMM : Module.Free (OE c.E) c.MM := Module.Free.of_basis c.bM
instance instFiniteSubtypeQlLMemSubringOEEMM : Module.Finite (OE c.E) c.MM := Module.Finite.of_basis c.bM

def jM : c.MM →ₗ[OE c.E] c.SpecialisationSpace where
  toFun m := fun k i => c.evZ (c.hk k) (m i)
  map_add' m m' := by funext k i; simp [map_add]
  map_smul' o m := by
    funext k i
    simp only [Pi.smul_apply, RingHom.id_apply, Algebra.smul_def, map_mul]
    rw [show c.evZ (c.hk k) (algebraMap (OE c.E) c.A o) = (o : Ql c.l) from ev_algebraMap c.E c.K _ o]
    rfl

theorem specialisationMap_single (i : Fin c.dd) (g : Fin 1 → ZMod (c.l ^ c.K)) :
    c.jM (Pi.single i (AddMonoidAlgebra.single g 1)) = fun k i' => if i' = i then c.ζk k ^ (g 0).val else 0 := by
  funext k i'
  show c.evZ (c.hk k) ((Pi.single i (AddMonoidAlgebra.single g 1) : Fin c.dd → c.A) i') = _
  by_cases h : i' = i
  · subst h; rw [Pi.single_eq_same, if_pos rfl]
    show ParahoricCharacters.ev c.E c.K _ _ = _
    rw [ev_single]; simp [ζk]
  · rw [Pi.single_eq_of_ne h, map_zero, if_neg h]

theorem inj_of_basis {K' N V' κ : Type} [Field K'] [AddCommGroup N] [Module K' N] [AddCommGroup V']
    [Module K' V'] [Fintype κ] (b : Module.Basis κ K' N) (f : N →ₗ[K'] V')
    (h : LinearIndependent K' (fun i => f (b i))) : Function.Injective f := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro x hx
  have hx' := b.sum_repr x
  rw [← hx'] at hx
  simp only [map_sum, map_smul] at hx
  have := Fintype.linearIndependent_iff.1 h _ hx
  rw [← hx']; simp [this]

theorem rationalSpecialisationMap_injective : Function.Injective (jQ c.jM) := by
  set b' := Algebra.TensorProduct.basis (Ql c.l) c.bM
  have hv : ∀ κ, jQ c.jM (b' κ) = c.jM (c.bM κ) := fun κ => by
    rw [Algebra.TensorProduct.basis_apply, LinearMap.liftBaseChange_tmul, one_smul]
  refine inj_of_basis b' _ ?_
  rw [Fintype.linearIndependent_iff]
  intro w hw κ0
  obtain ⟨i0, g0⟩ := κ0
  have hsum : ∀ k, ∑ g : Fin 1 → ZMod (c.l ^ c.K), w ⟨i0, g⟩ * c.ζk k ^ (g 0).val = 0 := fun k => by
    have h1 := congrFun (congrFun hw k) i0
    simp only [hv, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h1
    rw [Fintype.sum_sigma, Finset.sum_eq_single i0] at h1
    · simpa [bM, Pi.basis_apply, AddMonoidAlgebra.basis_apply, specialisationMap_single] using h1
    · intro i _ hi
      refine Finset.sum_eq_zero fun g _ => ?_
      simp [bM, Pi.basis_apply, AddMonoidAlgebra.basis_apply, specialisationMap_single, Ne.symm hi]
    · simp
  let P : Polynomial (Ql c.l) := ∑ g : Fin 1 → ZMod (c.l ^ c.K),
    Polynomial.C (w ⟨i0, g⟩) * Polynomial.X ^ (g 0).val
  have hev : ∀ k, P.eval (c.ζk k) = 0 := fun k => by
    simp only [P, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_X]
    exact hsum k
  have hdeg : P.natDegree < Fintype.card (ZMod (c.l ^ c.K)) := by
    rw [ZMod.card]
    refine lt_of_le_of_lt (Polynomial.natDegree_sum_le_of_forall_le (n := c.l ^ c.K - 1) _ _ fun g _ => ?_) ?_
    · refine (Polynomial.natDegree_C_mul_X_pow_le _ _).trans ?_
      have := ZMod.val_lt (g 0)
      omega
    · have := pow_pos (Fact.out : c.l.Prime).pos c.K
      omega
  have hP := Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero P c.ζk_inj hev hdeg
  have hc := congrArg (fun p => Polynomial.coeff p (g0 0).val) hP
  simp only [P, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_zero] at hc
  rw [Finset.sum_eq_single g0] at hc
  · simpa using hc
  · intro g _ hg
    rw [if_neg]
    intro h
    apply hg
    funext t
    have ht : t = 0 := Subsingleton.elim _ _
    subst ht
    exact ZMod.val_injective _ h.symm
  · simp

theorem rationalSpecialisationMap_surjective : Function.Surjective (jQ c.jM) := by
  have h1 : Module.finrank (Ql c.l) (Ql c.l ⊗[OE c.E] c.MM) = c.dd * c.l ^ c.K := by
    rw [Module.finrank_eq_card_basis (Algebra.TensorProduct.basis (Ql c.l) c.bM)]
    simp [Fintype.card_sigma, ZMod.card]
  have h2 : Module.finrank (Ql c.l) c.SpecialisationSpace = c.dd * c.l ^ c.K := by
    simp [Module.finrank_pi_fintype, ZMod.card, mul_comm]
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (h1.trans h2.symm)).1 c.rationalSpecialisationMap_injective
end IC
end CgU
end
end TameTaylorWilesSystems
end
section

open scoped Matrix Classical NumberField TensorProduct
open IsDedekindDomain IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing

namespace TameTaylorWilesSystems
noncomputable section
namespace CgU
open IwahoriCharacters SphericalAtGoodPlaces CgF IntegralTwistedLevel ReducedTraces IntegralEigenvalues₂ HeckeOperatorCongruence RootOfUnityEvaluation GroupRingTwist TaylorWilesLevels
namespace IC
variable (c : IC)

def sF (k : ZMod (c.l ^ c.K)) : Finset c.𝒜.X := Classical.choose (c.fin_ex (c.hk k))
theorem mem_and_top_le_iSup_eigenspace (k : ZMod (c.l ^ c.K)) : c.x ∈ c.sF k ∧
    (⊤ : Submodule (Ql c.l) (Fin c.D0 → Ql c.l)) ≤ ⨆ x' ∈ c.sF k, c.CoordinatePieceAtRoot (c.hk k) x' :=
  Classical.choose_spec (c.fin_ex (c.hk k))

def Pt : Type := Σ k : ZMod (c.l ^ c.K), {x' : c.𝒜.X // x' ∈ c.sF k ∧ c.Pd (c.hk k) x' ≠ ⊥}

instance instFinitePt : Finite c.Pt := by
  refine Finite.of_injective (β := Σ k : ZMod (c.l ^ c.K), (c.sF k : Set c.𝒜.X))
    (fun p => ⟨p.1, ⟨p.2.1, p.2.2.1⟩⟩) ?_
  rintro ⟨k, x', h⟩ ⟨k', y', h'⟩ e
  simp only [Sigma.mk.injEq] at e
  obtain ⟨rfl, e2⟩ := e
  simp only [heq_eq_eq, Subtype.mk.injEq] at e2
  subst e2; rfl

def PointSubspace (p : c.Pt) : Submodule (Ql c.l) c.SpecialisationSpace where
  carrier := {v | v p.1 ∈ c.Pd (c.hk p.1) p.2.1 ∧ ∀ k, k ≠ p.1 → v k = 0}
  add_mem' := fun ha hb => ⟨Submodule.add_mem _ ha.1 hb.1, fun k hk => by
    simp [ha.2 k hk, hb.2 k hk]⟩
  zero_mem' := ⟨Submodule.zero_mem _, fun _ _ => rfl⟩
  smul_mem' := fun s v hv => ⟨Submodule.smul_mem _ s hv.1, fun k hk => by simp [hv.2 k hk]⟩

theorem single_mem (p : c.Pt) {u : Fin c.dd → Ql c.l} (hu : u ∈ c.Pd (c.hk p.1) p.2.1) :
    (Pi.single p.1 u : c.SpecialisationSpace) ∈ c.PointSubspace p :=
  ⟨by simpa using hu, fun k hk => by simp [Pi.single_apply, hk]⟩

theorem top_le : (⊤ : Submodule (Ql c.l) c.SpecialisationSpace) ≤ ⨆ p, c.PointSubspace p := by
  intro v _
  rw [show v = ∑ k, Pi.single k (v k) from (Finset.univ_sum_single v).symm]
  refine Submodule.sum_mem _ fun k _ => ?_
  have h := c.top_le_iSup_localisedEigenspace (c.hk k) (c.sF k) (c.mem_and_top_le_iSup_eigenspace k).2 (Submodule.mem_top (x := v k))
  obtain ⟨μ, hμ⟩ := (Submodule.mem_iSup_finset_iff_exists_sum _ _).1 h
  have hk' : (Pi.single k (v k) : c.SpecialisationSpace) = ∑ x' ∈ c.sF k, Pi.single k (μ x' : Fin c.dd → Ql c.l) := by
    rw [← hμ]; exact map_sum (LinearMap.single (Ql c.l) (fun _ : ZMod (c.l ^ c.K) => Fin c.dd → Ql c.l) k) _ _
  rw [hk']
  refine Submodule.sum_mem _ fun x' hx' => ?_
  by_cases hne : c.Pd (c.hk k) x' = ⊥
  · rw [(Submodule.eq_bot_iff _).1 hne _ (μ x').2, Pi.single_zero]; exact Submodule.zero_mem _
  · exact Submodule.mem_iSup_of_mem (⟨k, ⟨x', hx', hne⟩⟩ : c.Pt) (c.single_mem _ (μ x').2)

def LocalisedHeckeMatrix (j : c.J) : Matrix (Fin c.dd) (Fin c.dd) c.A := c.R * mat c.bs (c.O c.A j) * c.C

theorem localisedHeckeMatrix_mulVec_eq_trace_smul {ζ : Ql c.l} (hζ : ζ ^ (c.l ^ c.K) = 1) (j : c.J) (x' : c.𝒜.X) {u : Fin c.dd → Ql c.l}
    (hu : u ∈ c.Pd hζ x') : (c.LocalisedHeckeMatrix j).map (c.evZ hζ) *ᵥ u = (gen (c.𝒜.r x') j.1.2.2⁻¹).val.trace • u := by
  have hu' : c.C.map (c.evZ hζ) *ᵥ u ∈ c.CoordinatePieceAtRoot hζ x' := hu
  rw [LocalisedHeckeMatrix, Matrix.map_mul, Matrix.map_mul, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    c.heckeMatrix_mulVec_eq_trace_smul hζ x' j hu', Matrix.mulVec_smul, Matrix.mulVec_mulVec, ← Matrix.map_mul, c.RC,
    Matrix.map_one _ (map_zero _) (map_one _), Matrix.one_mulVec]

def GoodFrobeniusInverses : Set G := {g | ∃ j : c.J, g = j.1.2.2⁻¹}

def t₀ (g : G) : Module.End (OE c.E) c.MM :=
  if h : g ∈ c.GoodFrobeniusInverses then (Matrix.toLin' (c.LocalisedHeckeMatrix (Classical.choose h))).restrictScalars (OE c.E) else 0

def SpecialisedHeckeOperator (g : G) : Module.End (Ql c.l) c.SpecialisationSpace :=
  if h : g ∈ c.GoodFrobeniusInverses then LinearMap.pi fun k =>
    (Matrix.toLin' ((c.LocalisedHeckeMatrix (Classical.choose h)).map (c.evZ (c.hk k)))).comp (LinearMap.proj k) else 0

theorem hc (g : G) (hg : g ∈ c.GoodFrobeniusInverses) (m : c.MM) : c.jM (c.t₀ g m) = c.SpecialisedHeckeOperator g (c.jM m) := by
  simp only [t₀, SpecialisedHeckeOperator, dif_pos hg]
  funext k i
  simp only [LinearMap.restrictScalars_apply, Matrix.toLin'_apply, LinearMap.pi_apply, LinearMap.comp_apply,
    LinearMap.proj_apply]
  exact RingHom.map_mulVec (c.evZ (c.hk k)) _ _ i

theorem hact (g : G) (hg : g ∈ c.GoodFrobeniusInverses) (p : c.Pt) (v : c.SpecialisationSpace) (hv : v ∈ c.PointSubspace p) :
    c.SpecialisedHeckeOperator g v = (gen (c.𝒜.r p.2.1) g).val.trace • v := by
  have hj := Classical.choose_spec hg
  simp only [SpecialisedHeckeOperator, dif_pos hg]
  funext k
  simp only [LinearMap.pi_apply, LinearMap.comp_apply, LinearMap.proj_apply, Matrix.toLin'_apply,
    Pi.smul_apply]
  by_cases hk : k = p.1
  · subst hk
    rw [c.localisedHeckeMatrix_mulVec_eq_trace_smul (c.hk _) _ _ hv.1, ← hj]
  · rw [hv.2 k hk, Matrix.mulVec_zero, smul_zero]

theorem hDn : c.GoodFrobeniusInverses ⊆ Gal c.L := by
  rintro g ⟨j, rfl⟩; exact frob_gal j.2.2.2.2

theorem hcl : (Gal c.L : Set G) ⊆ closure c.GoodFrobeniusInverses := by
  obtain ⟨pw, hpw, hpm⟩ := exists_prime_mem c.w
  exact TaylorWilesLevels.splitDense c.F c.L c.T {pw} (closure c.GoodFrobeniusInverses) c.cm isClosed_closure
    fun w' P' φ hw' hP' hB hφ => subset_closure ⟨⟨(w', P', φ), hw', hP', apart_of hpm fun hmem =>
      hB pw (Finset.mem_singleton_self _) hpw ((natCast_mem_iff_of_over hP' pw).2 hmem), hφ⟩, rfl⟩

theorem exists_continuous_traceOperator : ∃ t : G → Module.End (OE c.E) c.MM, (∀ g ∈ c.GoodFrobeniusInverses, t g = c.t₀ g) ∧
    (∀ g ∈ Gal c.L, ∀ p, ∀ w ∈ (c.PointSubspace p).comap (jQ c.jM),
      (t g).baseChange (Ql c.l) w = (gen (c.𝒜.r p.2.1) g).val.trace • w) ∧
    ∀ g ∈ Gal c.L, ∀ n : ℕ, ∃ U ∈ nhds g, ∀ g' ∈ U, g' ∈ Gal c.L → ∀ m, ∃ m',
      t g' m - t g m = ((c.l : OE c.E) ^ n) • m' :=
  TaylorWilesLevels.exists_extension_hecke_operators c.hmext c.fd c.L (fun p : c.Pt => c.𝒜.r p.2.1) c.jM c.rationalSpecialisationMap_injective c.PointSubspace
    (fun p => by rw [LinearMap.range_eq_top.2 c.rationalSpecialisationMap_surjective]; exact le_top)
    (by rw [LinearMap.range_eq_top.2 c.rationalSpecialisationMap_surjective]; exact c.top_le) c.t₀ c.SpecialisedHeckeOperator c.GoodFrobeniusInverses c.hDn c.hcl
    (fun p => c.𝒜.cont _) c.hc c.hact

end IC
end CgU
end
end TameTaylorWilesSystems
end
section

open scoped Matrix Classical NumberField TensorProduct
open IsDedekindDomain IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing

namespace TameTaylorWilesSystems
noncomputable section
namespace CgU
open IwahoriCharacters SphericalAtGoodPlaces CgF IntegralTwistedLevel ReducedTraces IntegralEigenvalues₂ HeckeOperatorCongruence RootOfUnityEvaluation GroupRingTwist TaylorWilesLevels
namespace IC
variable (c : IC)

def tt : G → Module.End (OE c.E) c.MM := Classical.choose c.exists_continuous_traceOperator
theorem tt_eig (g : G) (hg : g ∈ Gal c.L) (p : c.Pt) (w : Ql c.l ⊗[OE c.E] c.MM)
    (hw : w ∈ (c.PointSubspace p).comap (jQ c.jM)) :
    (c.tt g).baseChange (Ql c.l) w = (gen (c.𝒜.r p.2.1) g).val.trace • w :=
  (Classical.choose_spec c.exists_continuous_traceOperator).2.1 g hg p w hw

theorem root_eq {ζ : Ql c.l} (hζ : ζ ^ (c.l ^ c.K) = 1) : ∃ k, c.ζk k = ζ := by
  obtain ⟨i, hi, rfl⟩ := c.hprim.eq_pow_of_pow_eq_one hζ
  refine ⟨(i : ZMod (c.l ^ c.K)), ?_⟩
  rw [ζk, ZMod.val_natCast, Nat.mod_eq_of_lt hi]

theorem specialisationMap_injective : Function.Injective c.jM := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro m hm
  funext i
  apply ParahoricCharacters.gRsep c.l c.E c.K
  intro ζ hζ
  obtain ⟨k, rfl⟩ := c.root_eq hζ
  exact congrFun (congrFun hm k) i

def eQ : (Ql c.l ⊗[OE c.E] c.MM) ≃ₗ[Ql c.l] c.SpecialisationSpace := LinearEquiv.ofBijective (jQ c.jM) ⟨c.rationalSpecialisationMap_injective, c.rationalSpecialisationMap_surjective⟩

theorem eQ_tmul (m : c.MM) : c.eQ (1 ⊗ₜ m) = c.jM m := by
  show jQ c.jM (1 ⊗ₜ m) = _
  rw [LinearMap.liftBaseChange_tmul, one_smul]

def TVg (g : G) : Module.End (Ql c.l) c.SpecialisationSpace :=
  c.eQ.toLinearMap ∘ₗ (c.tt g).baseChange (Ql c.l) ∘ₗ c.eQ.symm.toLinearMap

theorem traceOperator_specialisationMap (g : G) (m : c.MM) : c.TVg g (c.jM m) = c.jM (c.tt g m) := by
  simp only [TVg, LinearMap.comp_apply, LinearEquiv.coe_coe]
  rw [← c.eQ_tmul, LinearEquiv.symm_apply_apply, LinearMap.baseChange_tmul, c.eQ_tmul]

theorem traceOperator_eq_trace_smul (g : G) (hg : g ∈ Gal c.L) (p : c.Pt) (v : c.SpecialisationSpace) (hv : v ∈ c.PointSubspace p) :
    c.TVg g v = (gen (c.𝒜.r p.2.1) g).val.trace • v := by
  have hw : c.eQ.symm v ∈ (c.PointSubspace p).comap (jQ c.jM) := by
    rw [Submodule.mem_comap]
    show c.eQ (c.eQ.symm v) ∈ c.PointSubspace p
    rw [LinearEquiv.apply_symm_apply]; exact hv
  simp only [TVg, LinearMap.comp_apply, LinearEquiv.coe_coe]
  rw [c.tt_eig g hg p _ hw, map_smul, LinearEquiv.apply_symm_apply]

def specialisationMul (y : c.A) : Module.End (Ql c.l) c.SpecialisationSpace :=
  LinearMap.pi fun k => c.evZ (c.hk k) y • LinearMap.proj k

theorem specialisationMul_specialisationMap (y : c.A) (m : c.MM) : c.specialisationMul y (c.jM m) = c.jM (y • m) := by
  funext k i
  simp [specialisationMul, jM, map_mul]

theorem specialisationMul_eq_eval_smul (y : c.A) (p : c.Pt) (v : c.SpecialisationSpace) (hv : v ∈ c.PointSubspace p) :
    c.specialisationMul y v = c.evZ (c.hk p.1) y • v := by
  funext k
  simp only [specialisationMul, LinearMap.pi_apply, LinearMap.smul_apply, LinearMap.proj_apply, Pi.smul_apply]
  by_cases hk : k = p.1
  · subst hk; rfl
  · rw [hv.2 k hk, smul_zero, smul_zero]

theorem tt_lin (g : G) (hg : g ∈ Gal c.L) (y : c.A) (m : c.MM) : c.tt g (y • m) = y • c.tt g m := by
  apply c.specialisationMap_injective
  rw [← c.traceOperator_specialisationMap, ← c.specialisationMul_specialisationMap, ← c.specialisationMul_specialisationMap, ← c.traceOperator_specialisationMap]
  have htop := c.top_le
  exact TaylorWilesLevels.comm_of_pieces c.PointSubspace (c.TVg g) (c.specialisationMul y)
    (fun p => ⟨_, fun v hv => c.traceOperator_eq_trace_smul g hg p v hv⟩) (fun p => ⟨_, fun v hv => c.specialisationMul_eq_eval_smul y p v hv⟩)
    (c.jM m) (htop Submodule.mem_top)

def tA (g : G) : c.MM →ₗ[c.A] c.MM :=
  if hg : g ∈ Gal c.L then
    { toFun := c.tt g
      map_add' := (c.tt g).map_add
      map_smul' := fun y m => c.tt_lin g hg y m }
  else 0

def Tm (g : G) : Matrix (Fin c.dd) (Fin c.dd) c.A := LinearMap.toMatrix' (c.tA g)

theorem traceMatrix_mulVec_eq_trace_smul (p : c.Pt) (g : G) (hg : g ∈ Gal c.L) (u : Fin c.dd → Ql c.l)
    (hu : u ∈ c.Pd (c.hk p.1) p.2.1) :
    (c.Tm g).map (c.evZ (c.hk p.1)) *ᵥ u = (gen (c.𝒜.r p.2.1) g).val.trace • u := by
  let TVm : Module.End (Ql c.l) c.SpecialisationSpace :=
    LinearMap.pi fun k => (Matrix.toLin' ((c.Tm g).map (c.evZ (c.hk k)))).comp (LinearMap.proj k)
  have hagree : ∀ w, TVm (jQ c.jM w) = c.TVg g (jQ c.jM w) := by
    intro w
    induction w using TensorProduct.induction_on with
    | zero => simp
    | tmul q m =>
      rw [LinearMap.liftBaseChange_tmul, map_smul, map_smul]
      congr 1
      rw [c.traceOperator_specialisationMap]
      funext k i
      simp only [TVm, LinearMap.pi_apply, LinearMap.comp_apply, LinearMap.proj_apply, Matrix.toLin'_apply]
      show ((c.Tm g).map (c.evZ (c.hk k)) *ᵥ (c.evZ (c.hk k) ∘ m)) i = c.evZ (c.hk k) ((c.tt g m) i)
      rw [← RingHom.map_mulVec]
      congr 2
      have : c.tt g m = c.tA g m := by simp [tA, dif_pos hg]
      rw [this, Tm, LinearMap.toMatrix'_mulVec]
    | add w w' hw hw' => rw [map_add, map_add, map_add, hw, hw']
  obtain ⟨w, hw⟩ := c.rationalSpecialisationMap_surjective (Pi.single p.1 u)
  have h1 := hagree w
  rw [hw, c.traceOperator_eq_trace_smul g hg p _ (c.single_mem p hu)] at h1
  have h2 := congrFun h1 p.1
  simpa [TVm] using h2
end IC
end CgU
end
end TameTaylorWilesSystems
end
