import Gln.Functoriality.SmallRank.AutomorphicForms.PoincareSeries.GaussIntegral
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.LocalField
import Gln.Functoriality.SmallRank.GaloisRepresentations.Patching.RankTwoUnitaryDatum
import Gln.Functoriality.SmallRank.AutomorphicForms.QuaternionToUnitary.UnitaryDatum
import Gln.Functoriality.SmallRank.GaloisRepresentations.TensorProductLifting.Defs
import Gln.Functoriality.SmallRank.PadicGroups.ParahoricTypes.PowerSumsTriangularMatrices
import Gln.Functoriality.SmallRank.GaloisRepresentations.HilbertBaseChange.UltrametricIntegers
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.PlaceRepresentatives
import Gln.Functoriality.SmallRank.NumberFields.CharactersWithLocalConditions.InertiaLifting
import Gln.Functoriality.SmallRank.GaloisRepresentations.Patching.HeckeOperatorTransport
import Gln.Functoriality.SmallRank.GaloisRepresentations.TensorProductLifting.KroneckerProduct
import Gln.Functoriality.SmallRank.NumberFields.Towers.QuadraticSteps
import Gln.Functoriality.SmallRank.GaloisRepresentations.HarrisTrick.Statement
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteQuaternionAlgebras.HeckeCharacterExtension
import Gln.Functoriality.SmallRank.ClassFieldTheory.HeckeCharacters.Parameters
import Gln.Functoriality.SmallRank.Statements.JacquetLanglands.Correspondence
import Gln.Functoriality.SmallRank.AutomorphicForms.QuaternionToUnitary.Statement
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.SmallIwahoriLevels
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.AbstractDatum
import Gln.Functoriality.SmallRank.HeckeAlgebras.TaylorWilesSystems.IdempotentFactorisation
import Gln.Functoriality.SmallRank.HeckeAlgebras.CongruenceInterpolation.SphericalAtGoodPlaces
import Gln.Functoriality.SmallRank.GaloisRepresentations.AttachedRepresentations.Frobenius
import Gln.Functoriality.SmallRank.Adeles.GeneralLinearGroup.RestrictedProduct
import Gln.Functoriality.SmallRank.PadicGroups.ParahoricTypes.LocalFieldParahorics
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteQuaternionAlgebras.StrongApproximation
section
open NumberField IsDedekindDomain Filter Topology
noncomputable section
namespace RankTwoModularityLifting
namespace LocalBallsConductor
open AdelicSymplecticBasics SymplecticTransfer
variable {F : Type} [Field F] [NumberField F] {v : Pl F}

def B (v : Pl F) (k : ℤ) : AddSubgroup (Fv F v) where
  carrier := {x | ‖x‖ ≤ qv v ^ k}
  zero_mem' := by simpa using (zpow_pos (residueCard_pos₃ v) k).le
  add_mem' := norm_add_le_of_le_local
  neg_mem' := by simp

theorem mem_B {k : ℤ} {x : Fv F v} : x ∈ B v k ↔ ‖x‖ ≤ qv v ^ k := Iff.rfl
theorem B_mono {j k : ℤ} (h : j ≤ k) : B v j ≤ B v k := fun _ hx =>
  mem_B.2 ((mem_B.1 hx).trans (zpow_le_zpow_right₀ (one_lt_residueCard₇ v).le h))
theorem mul_mem_B {j k : ℤ} {a b : Fv F v} (ha : a ∈ B v j) (hb : b ∈ B v k) : a * b ∈ B v (j + k) := by
  rw [mem_B, norm_mul, zpow_add₀ (residueCard_ne_zero₄ v)]
  exact mul_le_mul ha hb (norm_nonneg _) (zpow_pos (residueCard_pos₃ v) _).le
theorem exists_mem_B (x : Fv F v) : ∃ k, x ∈ B v k := by
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt ‖x‖ (one_lt_residueCard₇ v)
  exact ⟨n, by rw [mem_B, zpow_natCast]; exact hn.le⟩
theorem isOpen_B (k : ℤ) : IsOpen (B v k : Set (Fv F v)) :=
  (isClopen_ball v _ (zpow_pos (residueCard_pos₃ v) k).ne').isOpen
theorem isCompact_B (k : ℤ) : IsCompact (B v k : Set (Fv F v)) := by
  have := isCompact_closedBall (0 : Fv F v) (qv v ^ k)
  convert this using 1; ext; simp [mem_B]
theorem small {U : Set (Fv F v)} (h : U ∈ 𝓝 0) : ∃ k, (B v k : Set (Fv F v)) ⊆ U := by
  obtain ⟨ε, hε, hU⟩ := Metric.mem_nhds_iff.1 h
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε (inv_lt_one_of_one_lt₀ (one_lt_residueCard₇ v))
  refine ⟨-n, fun x hx => hU ?_⟩
  rw [Metric.mem_ball, dist_zero_right]
  refine lt_of_le_of_lt (mem_B.1 hx) ?_
  rwa [zpow_neg, zpow_natCast, ← inv_pow]

abbrev Q (v : Pl F) (j k : ℤ) : Type := ↥(B v k) ⧸ (B v j).addSubgroupOf (B v k)
instance fin (j k : ℤ) : Finite (Q v j k) := by
  have : CompactSpace ↥(B v k) := isCompact_iff_compactSpace.1 (isCompact_B k)
  refine AddSubgroup.quotient_finite_of_isOpen _ ?_
  rw [AddSubgroup.coe_addSubgroupOf]
  exact (isOpen_B j).preimage continuous_subtype_val
instance (j k : ℤ) : Fintype (Q v j k) := Fintype.ofFinite _
def o {j k : ℤ} (q : Q v j k) : Fv F v := (Quotient.out q : ↥(B v k))
theorem o_mem {j k : ℤ} (q : Q v j k) : o q ∈ B v k := (Quotient.out q : ↥(B v k)).2
theorem o_add {j k : ℤ} (q : Q v j k) (y : ↥(B v k)) :
    o (q + QuotientAddGroup.mk y) - (o q + (y : Fv F v)) ∈ B v j := by
  have e : (QuotientAddGroup.mk (Quotient.out q + y) : Q v j k) =
      QuotientAddGroup.mk (Quotient.out (q + QuotientAddGroup.mk y)) := by
    rw [QuotientAddGroup.mk_add, QuotientAddGroup.out_eq', QuotientAddGroup.out_eq']
  have := QuotientAddGroup.eq.1 e
  rw [AddSubgroup.mem_addSubgroupOf] at this
  have e2 : o (q + QuotientAddGroup.mk y) - (o q + (y : Fv F v)) =
      ((-(Quotient.out q + y) + Quotient.out (q + QuotientAddGroup.mk y) : ↥(B v k)) : Fv F v) := by
    simp only [o, AddSubgroup.coe_add, AddSubgroup.coe_neg]; abel
  rw [e2]; exact this
theorem o_zero {j k : ℤ} : o (0 : Q v j k) ∈ B v j := by
  have e : (QuotientAddGroup.mk 0 : Q v j k) = QuotientAddGroup.mk (Quotient.out (0 : Q v j k)) := by
    rw [QuotientAddGroup.out_eq']; rfl
  have := QuotientAddGroup.eq.1 e
  rw [AddSubgroup.mem_addSubgroupOf] at this
  simpa [o] using this
theorem sum_add {G M : Type} [AddCommGroup G] [AddCommMonoid M] (H : AddSubgroup G) [Fintype (G ⧸ H)]
    (g : G ⧸ H → M) (a : G ⧸ H) : ∑ q, g (q + a) = ∑ q, g q := Equiv.sum_comp (Equiv.addRight a) g
theorem f_shift {j k : ℤ} {M : Type} (f : Fv F v → M)
    (hf : ∀ g, ∀ h ∈ B v j, f (g + h) = f g) (y : ↥(B v k)) (q : Q v j k) :
    f (o q + (y : Fv F v)) = f (o (q + QuotientAddGroup.mk y)) := by
  have := hf (o q + (y : Fv F v)) (o (q + QuotientAddGroup.mk y) - (o q + (y : Fv F v))) (o_add q y)
  rw [add_sub_cancel] at this
  exact this.symm
theorem sum_shift {j k : ℤ} {M : Type} [AddCommMonoid M] (f : Fv F v → M)
    (hf : ∀ g, ∀ h ∈ B v j, f (g + h) = f g) {y : Fv F v} (hy : y ∈ B v k) :
    ∑ q : Q v j k, f (o q + y) = ∑ q : Q v j k, f (o q) := by
  have h := sum_add ((B v j).addSubgroupOf (B v k)) (fun q : Q v j k => f (o q)) (QuotientAddGroup.mk ⟨y, hy⟩)
  exact (Finset.sum_congr rfl fun q _ => f_shift f hf ⟨y, hy⟩ q).trans h

variable (ψ : AddChar (Fv F v) Circle)
def c (x : Fv F v) : ℂ := (ψ x : ℂ)
theorem c_add (x y : Fv F v) : c ψ (x + y) = c ψ x * c ψ y := by
  simp [c, AddChar.map_add_eq_mul]
theorem c_zero : c ψ 0 = 1 := by simp [c]
theorem c_neg {x : Fv F v} (h : c ψ x = 1) : c ψ (-x) = 1 := by
  have := c_add ψ x (-x)
  rwa [add_neg_cancel, c_zero, h, one_mul, eq_comm] at this
variable {ψ}
theorem triv_ball (hc : Continuous ψ) : ∃ j, ∀ b ∈ B v j, c ψ b = 1 := by
  have h0 : Continuous fun x => (ψ x : ℂ) := continuous_subtype_val.comp hc
  have hU : {x : Fv F v | ‖(ψ x : ℂ) - 1‖ < 1} ∈ 𝓝 0 :=
    (isOpen_lt (h0.sub continuous_const).norm continuous_const).mem_nhds (by simp)
  obtain ⟨j, hj⟩ := small hU
  refine ⟨j, fun b hb => no_small (Circle.norm_coe _) fun k => ?_⟩
  have : k • b ∈ B v j := AddSubgroup.nsmul_mem _ hb k
  have e : c ψ b ^ k = (ψ (k • b) : ℂ) := by rw [AddChar.map_nsmul_eq_pow]; simp [c]
  rw [e]; exact hj this
theorem conductor (hc : Continuous ψ) (h1 : ψ ≠ 1) :
    ∃ m, (∀ b ∈ B v m, c ψ b = 1) ∧ ∃ x ∈ B v (m + 1), c ψ x ≠ 1 := by
  obtain ⟨x1, hx⟩ : ∃ x, ψ x ≠ 1 := by
    by_contra h; push Not at h; exact h1 (by ext x; simp [h x])
  have hx' : c ψ x1 ≠ 1 := fun h => hx (Circle.ext (by simpa [c] using h))
  obtain ⟨k, hk⟩ := exists_mem_B x1
  obtain ⟨m, hm, hg⟩ := Int.exists_greatest_of_bdd (P := fun j => ∀ b ∈ B v j, c ψ b = 1)
    ⟨k, fun z hz => by
      by_contra h
      exact hx' (hz _ (B_mono (by omega) hk))⟩ (triv_ball hc)
  refine ⟨m, hm, ?_⟩
  by_contra h; push Not at h
  have := hg (m + 1) h
  omega
end LocalBallsConductor
end RankTwoModularityLifting
end
end
section
open NumberField IsDedekindDomain Filter Topology
noncomputable section
namespace RankTwoModularityLifting
namespace LocalBallsConductor
open AdelicSymplecticBasics SymplecticTransfer
variable {F : Type} [Field F] [NumberField F] {v : Pl F} {V : Type} [AddCommGroup V] [Module ℂ V]
  (σ : Fv F v → V →ₗ[ℂ] V) (ψ : AddChar (Fv F v) Circle)

def IsFixedByBall (j : ℤ) (ξ : V) : Prop := ∀ b ∈ B v j, σ b ξ = ξ
def S (a : Fv F v) (k j : ℤ) : Submodule ℂ V :=
  Submodule.span ℂ {w | ∃ y ∈ B v k, ∃ ξ, IsFixedByBall σ j ξ ∧ w = σ y ξ - c ψ (a * y) • ξ}
def TwistedCoinvariantRelations (a : Fv F v) : Submodule ℂ V :=
  Submodule.span ℂ {w | ∃ y ξ, w = σ y ξ - c ψ (a * y) • ξ}
def E (a : Fv F v) (j k : ℤ) : V →ₗ[ℂ] V := ∑ q : Q v j k, c ψ (-(a * o q)) • σ (o q)
theorem E_apply (a : Fv F v) (j k : ℤ) (ξ : V) :
    E σ ψ a j k ξ = ∑ q : Q v j k, c ψ (-(a * o q)) • σ (o q) ξ := by
  simp [E, LinearMap.sum_apply]
variable {σ ψ}
theorem jl {a : Fv F v} {w : V} (hs : ∀ ξ : V, ∃ j, IsFixedByBall σ j ξ) (hw : w ∈ TwistedCoinvariantRelations σ ψ a) :
    ∃ k0 j0, ∀ k ≥ k0, ∀ j ≤ j0, w ∈ S σ ψ a k j := by
  induction hw using Submodule.span_induction with
  | mem w h =>
    obtain ⟨y, ξ, rfl⟩ := h
    obtain ⟨k0, hk⟩ := exists_mem_B y
    obtain ⟨j0, hj⟩ := hs ξ
    exact ⟨k0, j0, fun k hk' j hj' => Submodule.subset_span
      ⟨y, B_mono hk' hk, ξ, fun b hb => hj b (B_mono hj' hb), rfl⟩⟩
  | zero => exact ⟨0, 0, fun _ _ _ _ => zero_mem _⟩
  | add _ _ _ _ h1 h2 =>
    obtain ⟨k1, j1, a1⟩ := h1
    obtain ⟨k2, j2, a2⟩ := h2
    exact ⟨max k1 k2, min j1 j2, fun k hk j hj => add_mem (a1 k (le_of_max_le_left hk) j (le_min_iff.1 hj).1)
      (a2 k (le_of_max_le_right hk) j (le_min_iff.1 hj).2)⟩
  | smul r _ _ h =>
    obtain ⟨k0, j0, a0⟩ := h
    exact ⟨k0, j0, fun k hk j hj => Submodule.smul_mem _ _ (a0 k hk j hj)⟩
theorem S_near {m k0 k j : ℤ} {a a' : Fv F v} (hm : ∀ b ∈ B v m, c ψ b = 1) (hk : k0 ≤ k)
    (h : a' - a ∈ B v (m - k0)) : S σ ψ a k0 j ≤ S σ ψ a' k j := by
  refine Submodule.span_mono ?_
  rintro _ ⟨y, hy, ξ, hξ, rfl⟩
  refine ⟨y, B_mono hk hy, ξ, hξ, ?_⟩
  have e : a' * y = a * y + (a' - a) * y := by ring
  rw [e, c_add, hm _ (B_mono (by omega) (mul_mem_B h hy)), mul_one]
theorem uniform {m R t0 : ℤ} {z : V} (hm : ∀ b ∈ B v m, c ψ b = 1) (hs : ∀ ξ : V, ∃ j, IsFixedByBall σ j ξ)
    (hz : ∀ a, z ∈ TwistedCoinvariantRelations σ ψ a) : ∃ k j, j ≤ t0 ∧ ∀ a ∈ B v R, z ∈ S σ ψ a k j := by
  choose K J hKJ using fun a => jl hs (hz a)
  have hU : ∀ a ∈ (B v R : Set (Fv F v)), {a' | a' - a ∈ B v (m - K a)} ∈ 𝓝 a := fun a _ =>
    ((isOpen_B _).preimage (continuous_id.sub continuous_const)).mem_nhds (by simp [zero_mem])
  obtain ⟨T, -, hT⟩ := (isCompact_B (v := v) R).elim_nhds_subcover _ hU
  obtain ⟨k, hk⟩ := (T.finite_toSet.image K).bddAbove
  obtain ⟨j, hj⟩ := (T.finite_toSet.image J).bddBelow
  refine ⟨k, min j t0, min_le_right _ _, fun a' ha' => ?_⟩
  obtain ⟨a, haT, h⟩ := Set.mem_iUnion₂.1 (hT ha')
  exact S_near hm (hk ⟨a, haT, rfl⟩) h
    (hKJ a (K a) le_rfl _ ((min_le_left _ _).trans (hj ⟨a, haT, rfl⟩)))
theorem sum_addChar_quotient_eq_zero {m r R k : ℤ} {x a0 : Fv F v} (hm : ∀ b ∈ B v m, c ψ b = 1) (h : r + k ≤ m)
    (hx : x ∈ B v k) (ha0 : a0 ∈ B v R) (hne : c ψ (-(a0 * x)) ≠ 1) :
    ∑ α : Q v r R, c ψ (-(o α * x)) = 0 := by
  have e : ∀ g h : Fv F v, c ψ (-((g + h) * x)) = c ψ (-(g * x)) * c ψ (-(h * x)) := fun g h => by
    rw [← c_add]; congr 1; ring
  have hf : ∀ g, ∀ h ∈ B v r, (fun g => c ψ (-(g * x))) (g + h) = (fun g => c ψ (-(g * x))) g := by
    intro g b hb
    simp only [e, c_neg ψ (hm _ (B_mono h (mul_mem_B hb hx))), mul_one]
  have := sum_shift (k := R) (fun g => c ψ (-(g * x))) hf ha0
  simp only [e, ← Finset.sum_mul] at this
  have h2 : (∑ α : Q v r R, c ψ (-(o α * x))) * (c ψ (-(a0 * x)) - 1) = 0 := by
    rw [mul_sub, this, mul_one, sub_self]
  exact (mul_eq_zero.1 h2).resolve_right (sub_ne_zero.2 hne)
variable (hσ : ∀ a b ξ, σ (a + b) ξ = σ a (σ b ξ))
include hσ
theorem E_gen {a y : Fv F v} {j k : ℤ} {ξ : V} (hξ : IsFixedByBall σ j ξ) (hy : y ∈ B v k)
    (ha : ∀ b ∈ B v j, c ψ (a * b) = 1) : E σ ψ a j k (σ y ξ) = c ψ (a * y) • E σ ψ a j k ξ := by
  have hf : ∀ g, ∀ h ∈ B v j, (fun g => c ψ (-(a * g)) • σ g ξ) (g + h) =
      (fun g => c ψ (-(a * g)) • σ g ξ) g := by
    intro g h hh
    have e : -(a * (g + h)) = -(a * g) + -(a * h) := by ring
    simp only [e, c_add, c_neg ψ (ha h hh), mul_one, hσ, hξ h hh]
  have := sum_shift (k := k) (fun g => c ψ (-(a * g)) • σ g ξ) hf hy
  rw [E_apply, E_apply, ← this, Finset.smul_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  have e : a * y + -(a * (o q + y)) = -(a * o q) := by ring
  rw [smul_smul, ← c_add, e, hσ]
theorem E_S {a : Fv F v} {j k : ℤ} {z : V} (hz : z ∈ S σ ψ a k j)
    (ha : ∀ b ∈ B v j, c ψ (a * b) = 1) : E σ ψ a j k z = 0 := by
  induction hz using Submodule.span_induction with
  | mem w h =>
    obtain ⟨y, hy, ξ, hξ, rfl⟩ := h
    rw [map_sub, E_gen hσ hξ hy ha, map_smul, sub_self]
  | zero => simp
  | add _ _ _ _ h1 h2 => simp [h1, h2]
  | smul r _ _ h => simp [h]
omit hσ in
theorem zero_of {m t0 t k : ℤ} {z : V} {x1 : Fv F v} (hm : ∀ b ∈ B v m, c ψ b = 1)
    (hx1m : x1 ∈ B v (m + 1)) (hx1 : c ψ x1 ≠ 1) (ht : t ≤ t0) (hz : IsFixedByBall σ t0 z)
    (hE : ∀ a ∈ B v (m - t0), E σ ψ a t k z = 0) : z = 0 := by
  classical
  have key : ∀ q : Q v t k, (∑ α : Q v (m - k) (m - t0), c ψ (-(o α * o q))) • σ (o q) z =
      (if o q ∈ B v t0 then (Fintype.card (Q v (m - k) (m - t0)) : ℂ) else 0) • z := by
    intro q
    by_cases h : o q ∈ B v t0
    · have e : ∀ α : Q v (m - k) (m - t0), c ψ (-(o α * o q)) = 1 := fun α =>
        c_neg ψ (hm _ (B_mono (by omega) (mul_mem_B (o_mem α) h)))
      rw [if_pos h, hz _ h]; simp [e, Finset.card_univ]
    · have hq : qv v ^ (t0 + 1) ≤ ‖o q‖ := not_lt.1 ((norm_lt_zpow_iff (o q) t0).not.2 h)
      have hq0 : o q ≠ 0 := fun e => by
        rw [e, norm_zero] at hq; exact absurd hq (not_le.2 (zpow_pos (residueCard_pos₃ v) _))
      have a0m : -x1 / o q ∈ B v (m - t0) := by
        rw [mem_B, norm_div, norm_neg, div_le_iff₀ (norm_pos_iff.2 hq0)]
        calc ‖x1‖ ≤ qv v ^ (m + 1) := hx1m
          _ = qv v ^ (m - t0) * qv v ^ (t0 + 1) := by rw [← zpow_add₀ (residueCard_ne_zero₄ v)]; congr 1; ring
          _ ≤ qv v ^ (m - t0) * ‖o q‖ := mul_le_mul_of_nonneg_left hq (zpow_pos (residueCard_pos₃ v) _).le
      have hne : c ψ (-(-x1 / o q * o q)) ≠ 1 := by rwa [div_mul_cancel₀ _ hq0, neg_neg]
      rw [if_neg h, sum_addChar_quotient_eq_zero hm (by omega) (o_mem q) a0m hne, zero_smul, zero_smul]
  have h0 : ∑ α : Q v (m - k) (m - t0), E σ ψ (o α) t k z = 0 :=
    Finset.sum_eq_zero fun α _ => hE _ (o_mem α)
  simp only [E_apply] at h0
  rw [Finset.sum_comm] at h0
  simp only [← Finset.sum_smul, key] at h0
  refine (smul_eq_zero.1 h0).resolve_left ?_
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
  have h1 : (Finset.univ.filter fun q : Q v t k => o q ∈ B v t0).card ≠ 0 :=
    Finset.card_ne_zero.2 ⟨0, by simpa using B_mono ht o_zero⟩
  exact mul_ne_zero (Nat.cast_ne_zero.2 h1) (Nat.cast_ne_zero.2 Fintype.card_ne_zero)
theorem triv (hs : ∀ ξ : V, ∃ j, IsFixedByBall σ j ξ) (hc : Continuous ψ) (h1 : ψ ≠ 1)
    (hW : ∀ a, a ≠ 0 → ∀ Λ : V →ₗ[ℂ] ℂ, (∀ y ξ, Λ (σ y ξ) = c ψ (a * y) * Λ ξ) → Λ = 0)
    (x0 : Fv F v) (y : V) : σ x0 y = y := by
  obtain ⟨m, hm, x1, hx1m, hx1⟩ := conductor hc h1
  obtain ⟨t0, ht0⟩ := hs y
  have hz : IsFixedByBall σ t0 (σ x0 y - y) := fun b hb => by
    have e : σ b (σ x0 y) = σ x0 y := by rw [← hσ, add_comm, hσ, ht0 b hb]
    rw [map_sub, e, ht0 b hb]
  have hS : ∀ a, σ x0 y - y ∈ TwistedCoinvariantRelations σ ψ a := fun a => by
    by_cases ha : a = 0
    · subst ha; exact Submodule.subset_span ⟨x0, y, by simp [c_zero]⟩
    by_contra hn
    obtain ⟨f, hf, hf'⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hn inferInstance
    refine hf ?_
    rw [hW a ha f fun y ξ => ?_]; · simp
    have h2 : σ y ξ - c ψ (a * y) • ξ ∈ TwistedCoinvariantRelations σ ψ a := Submodule.subset_span ⟨y, ξ, rfl⟩
    have h3 := Submodule.mem_map_of_mem (f := f) h2
    rw [hf', Submodule.mem_bot, map_sub, map_smul, smul_eq_mul, sub_eq_zero] at h3
    exact h3
  obtain ⟨k, j, hj, h⟩ := uniform (R := m - t0) (t0 := t0) hm hs hS
  exact sub_eq_zero.1 (zero_of hm hx1m hx1 hj hz (k := k) fun a ha =>
    E_S hσ (h a ha) fun b hb => hm _ (B_mono (by omega) (mul_mem_B ha hb)))
end LocalBallsConductor
end RankTwoModularityLifting
end
end
section

open scoped Matrix Classical NumberField
open IsDedekindDomain CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing TameTaylorWilesSystems Polynomial
open QuaternionJacquetLanglands (Quat U2 IntegralUnitaryLevel LocalUnitarySubgroup IsSplitPlaceEmbedding Const)
open AutomorphicRepresentationsGL (Hecke)
open NumberField (IsCMField)
open LocalHarmonicAnalysis.LinkedSegments (cl supp)

noncomputable section
namespace RankTwoModularityLifting
structure One {a l : ℕ} [Fact l.Prime] {K : Fld} [NumberField K] (𝒰 : DefiniteUnitaryDatum₂ a K) (ι : Ql l ≃+* ℂ) (x : 𝒰.X)
    (R : Rep a (Ol l)) : Prop where
  cont : IsRep (Gal K) R
  pol : PolarisedDeformation.Pol (PolarisedDeformation.kp K) K (eps l) (gen R)
  inert : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∉ P → ¬ PolarisedDeformation.Spl K P → Unram K P R
  sph : ∀ w P, Gd (PolarisedDeformation.kp K) ∅ w → Ov w P → (l : Zb) ∉ P →
    𝒰.V x ⊓ Iso (tr 𝒰.D w) (Kx w a) 1 ≠ ⊥ → Unram K P R ∧
    ∀ ϖ φ, Unif ϖ → IsFrob K P φ → ∀ f ∈ 𝒰.V x ⊓ Iso (tr 𝒰.D w) (Kx w a) 1,
      hkR (tr 𝒰.D w) (Kx w a) (Kx w a) 1 (diagonalPowerOnSet ϖ (firstS a 1)) f = ι (gen R φ⁻¹).val.trace • f ∧
      (Ideal.absNorm w.asIdeal : ℂ) ^ (a * (a - 1) / 2) • tr 𝒰.D w (diagonalPowerOnSet ϖ Finset.univ) f =
        ι (gen R φ⁻¹).val.det • f
  ps : ∀ w P ϖ (b : Fin a → ℕ) (hb : ∀ i, b i < a) (χ : Fin a → Fv w → ℂ) (u : ℕ → ℂ),
    Gd (PolarisedDeformation.kp K) ∅ w → Ov w P → (l : Zb) ∉ P → Unif ϖ → Monotone b → (∀ j, IsTameChar w (χ j)) →
    (∀ i j, b i ≠ b j → ∃ y, Valued.v y = 1 ∧ χ ⟨b i, hb i⟩ y ≠ χ ⟨b j, hb j⟩ y) →
    𝒰.V x ⊓ Iso (tr 𝒰.D w) (Par w b) (chB w b χ) ≠ ⊥ →
    ∀ f ∈ 𝒰.V x ⊓ Iso (tr 𝒰.D w) (TameTaylorWilesSystems.IwahoriSubgroup₃ w a) (chB w (fun i => i.val) fun i => χ ⟨b i, hb i⟩), f ≠ 0 →
    (∀ j ≤ a, u j ≠ 0 ∧ hkR (tr 𝒰.D w) (TameTaylorWilesSystems.IwahoriSubgroup₃ w a) (TameTaylorWilesSystems.IwahoriSubgroup₃ w a)
      (chB w (fun i => i.val) fun i => χ ⟨b i, hb i⟩) (diagonalPowerOnSet ϖ (firstS a j)) f = u j • f) →
    PSg w P R ϖ (fun i y => ι.symm (χ ⟨b i, hb i⟩ y))
      fun i => ι.symm ((Ideal.absNorm w.asIdeal : ℂ) ^ i.val * u (i + 1) / u i)
def SplitsCompletelyAbove (l : ℕ) (K : Fld) : Prop := ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → CharactersWithLocalConditions.Dec P ≤ Gal K
def Anti {L : Type} [Field L] [NumberField L] [NumberField.IsCMField L] (C : AdConj L) (χ : Hecke L) : Prop :=
  IsOfFinOrder χ.χ ∧ (∀ x, χ.χ (x, 1) = 1) ∧ ∀ y, χ.χ (1, y) * χ.χ (1, C.u y) = 1
structure LC {l : ℕ} [Fact l.Prime] {K : Fld} [NumberField K] (𝒰 : DefiniteUnitaryDatum₂ 2 K) (ι : Ql l ≃+* ℂ) (x : 𝒰.X)
    (R : Rep 2 (Ol l)) : Prop where
  cont : IsRep (Gal K) R
  pol : PolarisedDeformation.Pol (PolarisedDeformation.kp K) K (eps l) (gen R)
  inert : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∉ P → ¬ PolarisedDeformation.Spl K P → Unram K P R
  loc : ∀ P hP, (l : Zb) ∉ P → Gd (PolarisedDeformation.kp K) ∅ (PolarisedDeformation.pt K P hP).v → ∃ τ : AutomorphicComparison.Rp (AutomorphicComparison.GLv (Fin 2) (PolarisedDeformation.pt K P hP).v),
    τ.Good ∧ QuaternionJacquetLanglands.IsIsotypic₂ (𝒰.D.i _) (𝒰.V x) τ ∧ (∃ h : AutomorphicComparison.GLv (Fin 2) (PolarisedDeformation.pt K P hP).v, h.val.det = 1 ∧ τ.π h ≠ 1) ∧
    (τ.Sph → PolarisedDeformation.UnramifiedWithFrobeniusCharpoly ι K P R ((AutomorphicTensorProduct.sat τ).map fun z : ℂ => X - C (((√(GaloisComparison.qq K P) : ℝ) : ℂ) * z)).prod) ∧
    ∀ ξ : Fin 2 → BaseChangeAndInduction.Chr (PolarisedDeformation.pt K P hP), (∀ a, Continuous (ξ a)) →
      supp (cl (x := PolarisedDeformation.pt K P hP) τ) = Finset.univ.val.map (fun a => BaseChangeAndInduction.ch (ξ a)) →
      (∀ a b, ξ a ≠ ξ b * BaseChangeAndInduction.nu _ 1) → (∃ e, 0 < e ∧ ∀ g ∈ Ine P ⊓ Gal K, R g ^ e = 1) ∧
        ∀ g : (PolarisedDeformation.pt K P hP).W, ι (gen R g).val.trace = ∑ a, WeilDeligneTheory.chQ _ (ξ a * BaseChangeAndInduction.nu _ (-1 / 2)) g
def IsSmoothUnitaryGroupCharacter {K L : Fld} [NumberField K] [NumberField L] [IsCMField L] [Algebra K L] (Q : Quat K) (C : AdConj L)
    (θ : U2 C →* ℂˣ) : Prop := IsOpen (θ.ker : Set (U2 C)) ∧ (∀ δ ∈ Q.ΔU C, θ δ = 1) ∧
  ∀ g : U2 C, g.1.val.det = 1 → θ g = 1
namespace T
def DecOf : Prop := QuaternionJacquetLanglands.AdelicHilbert90 → QuaternionJacquetLanglands.Alg → QuaternionJacquetLanglands.CMExtensionsEmbedInQuaternion → QuaternionJacquetLanglands.Proj → QuaternionJacquetLanglands.QuaternionFixedVectorGlobalization → QDec
def Cnt : Prop := ∀ (K : Type) [Field K] [NumberField K] (v : HeightOneSpectrum (𝓞 K)) (ϖ : (Fv v)ˣ), Unif ϖ →
  Nat.card (Kx v 2 ⧸ cap (Kx v 2) (Kx v 2) (diagonalPowerOnSet ϖ (firstS 2 1))) = Ideal.absNorm v.asIdeal + 1 ∧
  Nat.card (TameTaylorWilesSystems.IwahoriSubgroup₃ v 2 ⧸ cap (TameTaylorWilesSystems.IwahoriSubgroup₃ v 2) (TameTaylorWilesSystems.IwahoriSubgroup₃ v 2) (diagonalPowerOnSet ϖ (firstS 2 1))) = Ideal.absNorm v.asIdeal
def Gen2 : Prop := ∀ (x : WeilDeligneTheory.Pt) (ρ : AutomorphicComparison.Rp (AutomorphicComparison.GLv (Fin 2) x.v)) ψ, WeilDeligneTheory.GoodPsi x ψ → ρ.Good →
  AutomorphicRepresentationsGL.Generic ρ ψ ∨ ∀ h : AutomorphicComparison.GLv (Fin 2) x.v, h.val.det = 1 → ρ.π h = 1
def OneDimConstituentHeckeCharacter : Prop := QuaternionJacquetLanglands.AdelicHilbert90 → QuaternionJacquetLanglands.UnitaryGroupLatticeProperties → ForallCMPairs fun K L _ _ _ _ => ∀ (Q : Quat K) (C : AdConj L) (θ : U2 C →* ℂˣ),
  Dec Q C → IsSmoothUnitaryGroupCharacter Q C θ → ∃ χ : Hecke L, Anti C χ ∧
    (∀ w i, conjPlace L w ≠ w → IsSplitPlaceEmbedding C w i → ∀ h, θ (i h) = χ.loc w (Matrix.GeneralLinearGroup.det h)) ∧
    ∀ w, (∀ u ∈ IntegralUnitaryLevel C ⊓ LocalUnitarySubgroup C w, θ u = 1) → ∀ t : (Fv w)ˣ, Valued.v t.val = 1 → χ.loc w t = 1
def Ch : Prop := ∀ (l : ℕ) [Fact l.Prime] (ι : Ql l ≃+* ℂ) (L : Fld) [NumberField L] [IsCMField L]
  (C : AdConj L) (χ : Hecke L), PolarisedDeformation.Fd L → Anti C χ → ∃ ϑ : G → (Ol l)ˣ, IsRep (Gal L) (PolarisedDeformation.c1 ϑ) ∧
    (∀ (w : TameTaylorWilesSystems.Pl L) P, Ov w P → ∀ g ∈ loc L P, ∀ t : (Fv w)ˣ, rc w P g = t → ι (ϑ g : Ol l) = χ.loc w t) ∧
    ∀ s ∈ Gal (PolarisedDeformation.kp L), s ∉ Gal L → ∀ g ∈ Gal L, ϑ (s * g * s⁻¹) * ϑ g = 1
def Gal1 : Prop := QuaternionJacquetLanglands.AdelicHilbert90 → QuaternionJacquetLanglands.UnitaryGroupLatticeProperties → ForallCMPairs fun K L _ _ _ _ => ∀ (Q : Quat K) (C : AdConj L) (𝒟 : RankTwoUnitaryDatum Q C)
  (l : ℕ) [Fact l.Prime] (ι : Ql l ≃+* ℂ) (x : 𝒟.X) (θ : U2 C →* ℂˣ), Dec Q C → IsSmoothUnitaryGroupCharacter Q C θ →
  𝒟.V x ≤ Submodule.span ℂ {fun g => (θ g : ℂ)} → 𝒟.uc.OccursAtTameParahoricLevel l x → ∃ R, One 𝒟.uc ι x R ∧ ¬ Irr (Gal L) (gen R)
def GalN : Prop := BaseChangeAndInduction.Glob → ∀ (l : ℕ) [Fact l.Prime] (K : Fld) [NumberField K] (𝒰 : DefiniteUnitaryDatum₂ 2 K) (ι : Ql l ≃+* ℂ)
  (x : 𝒰.X) (R : Rep 2 (Ol l)), LC 𝒰 ι x R → One 𝒰 ι x R
def OneDimRestrictionCharacters : Prop := QuaternionJacquetLanglands.AdelicHilbert90 → QuaternionJacquetLanglands.RestrictionToUnitaryGroup → QuaternionJacquetLanglands.One → ForallCMPairs fun K L _ _ _ _ => ∀ (Q : Quat K) (C : AdConj L) σ χ,
  Const Q.Γ σ → QuaternionJacquetLanglands.Pair σ χ → QuaternionJacquetLanglands.FactorsThroughDet σ →
  ∃ θ : U2 C →* ℂˣ, IsSmoothUnitaryGroupCharacter Q C θ ∧ QuaternionJacquetLanglands.Res C σ χ ≤ Submodule.span ℂ {fun g => (θ g : ℂ)}
end T
end RankTwoModularityLifting
end
end
section
open NumberField IsDedekindDomain Filter Topology Matrix
noncomputable section
namespace RankTwoModularityLifting
namespace LocalBallsConductor
open AdelicSymplecticBasics SymplecticTransfer
open Matrix.GeneralLinearGroup (upperRightHom)
variable {F : Type} [Field F] [NumberField F] {v : Pl F}

abbrev nn (b : Fv F v) : GL (Fin 2) (Fv F v) := upperRightHom b
theorem nn_val (b : Fv F v) : (nn b).val = !![1, b; 0, 1] := rfl
theorem nn_inv_val (b : Fv F v) : ((nn b)⁻¹).val = !![1, -b; 0, 1] := rfl
theorem nn_add (a b : Fv F v) : nn (a + b) = nn a * nn b := AddChar.map_add_eq_mul _ _ _
theorem nn_zero : nn (0 : Fv F v) = 1 := AddChar.map_zero_eq_one _
theorem nn_cont : Continuous (nn : Fv F v → GL (Fin 2) (Fv F v)) := by
  refine Units.continuous_iff.2 ⟨continuous_pi fun i => continuous_pi fun j => ?_,
    continuous_pi fun i => continuous_pi fun j => ?_⟩
  · simp only [Function.comp_def, nn_val]
    fin_cases i <;> fin_cases j <;> simp <;> fun_prop
  · simp only [nn_inv_val]
    fin_cases i <;> fin_cases j <;> simp <;> fun_prop
def nl (b : Fv F v) : GL (Fin 2) (Fv F v) :=
  ⟨!![1, 0; b, 1], !![1, 0; -b, 1], by simp [one_fin_two], by simp [one_fin_two]⟩
def ww : GL (Fin 2) (Fv F v) :=
  ⟨!![0, 1; -1, 0], !![0, -1; 1, 0], by simp [one_fin_two], by simp [one_fin_two]⟩
def dd (a : Fv F v) (h : a ≠ 0) : GL (Fin 2) (Fv F v) :=
  ⟨!![a⁻¹, 0; 0, 1], !![a, 0; 0, 1], by simp [one_fin_two, h], by simp [one_fin_two, h]⟩
theorem lowerUnipotent_eq_weyl_conj (b : Fv F v) : nl b = ww⁻¹ * nn (-b) * ww := Units.ext (by
  change !![1, 0; b, 1] = !![0, -1; 1, 0] * !![1, -b; 0, 1] * !![0, 1; -1, 0]
  simp)
theorem diagonal_mul_upperUnipotent (a b : Fv F v) (h : a ≠ 0) : dd a h * nn b = nn (a⁻¹ * b) * dd a h := Units.ext (by
  change !![a⁻¹, 0; 0, 1] * !![1, b; 0, 1] = !![1, a⁻¹ * b; 0, 1] * !![a⁻¹, 0; 0, 1]
  simp)
theorem uni_eq {u : GL (Fin 2) (Fv F v)} (hu : UniT u) : u = nn (u.val 0 1) := Units.ext (by
  rw [nn_val]
  have h0 := hu 0 0 le_rfl
  have h1 := hu 1 0 (by decide)
  have h2 := hu 1 1 le_rfl
  ext i j
  fin_cases i <;> fin_cases j <;> simp_all)
theorem sup_eq (u : Matrix (Fin 2) (Fin 2) (Fv F v)) : supA u = u 0 1 := by
  simp [supA, Fin.sum_univ_two]
theorem alg {K : Type} [Field K] {p q r s : K} (hr : r ≠ 0) (hd : p * s - q * r = 1) :
    !![p, q; r, s] = !![1, (p - 1) / r; 0, 1] * !![1, 0; r, 1] * !![1, (s - 1) / r; 0, 1] := by
  obtain rfl : q = (p * s - 1) / r := by field_simp; linear_combination -hd
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> field_simp <;> ring
theorem sl_aux (K : Subgroup (GL (Fin 2) (Fv F v))) (h1 : ∀ b, nn b ∈ K) (h2 : ∀ b, nl b ∈ K)
    {h : GL (Fin 2) (Fv F v)} (hd : h.val.det = 1) (hr : h.val 1 0 ≠ 0) : h ∈ K := by
  have e : h = nn ((h.val 0 0 - 1) / h.val 1 0) * nl (h.val 1 0) * nn ((h.val 1 1 - 1) / h.val 1 0) :=
    Units.ext ((Matrix.eta_fin_two h.val).trans (alg hr (by rwa [det_fin_two] at hd)))
  rw [e]; exact K.mul_mem (K.mul_mem (h1 _) (h2 _)) (h1 _)
theorem sl_mem (K : Subgroup (GL (Fin 2) (Fv F v))) (h1 : ∀ b, nn b ∈ K) (h2 : ∀ b, nl b ∈ K)
    {h : GL (Fin 2) (Fv F v)} (hd : h.val.det = 1) : h ∈ K := by
  by_cases hr : h.val 1 0 = 0
  · have hs : h.val 1 1 ≠ 0 := fun e => by simp [det_fin_two, hr, e] at hd
    have e : (h * nl 1).val 1 0 = h.val 1 1 := by
      change (h.val * (!![1, 0; 1, 1] : Matrix (Fin 2) (Fin 2) (Fv F v))) 1 0 = _
      simp [Matrix.mul_apply, Fin.sum_univ_two, hr]
    have d : (h * nl 1).val.det = 1 := by
      change (h.val * (!![1, 0; 1, 1] : Matrix (Fin 2) (Fin 2) (Fv F v))).det = 1
      simp [det_mul, hd, det_fin_two]
    have := K.mul_mem (sl_aux K h1 h2 d (by rwa [e])) (h2 (-1))
    convert this using 1
    refine Units.ext ?_
    change h.val = h.val * !![1, 0; 1, 1] * !![1, 0; -1, 1]
    have e1 : (!![1, 0; 1, 1] * !![1, 0; -1, 1] : Matrix (Fin 2) (Fin 2) (Fv F v)) = 1 := by
      simp [one_fin_two]
    rw [Matrix.mul_assoc, e1, Matrix.mul_one]
  · exact sl_aux K h1 h2 hd hr
theorem core (ρ : AutomorphicComparison.Rp (AutomorphicComparison.GLv (Fin 2) v)) {ψ : AddChar (Fv F v) Circle} (hc : Continuous ψ)
    (h1 : ψ ≠ 1) (hs : Smooth ρ.π) (hn : ¬ AutomorphicRepresentationsGL.Generic ρ ψ) (h : AutomorphicComparison.GLv (Fin 2) v)
    (hd : h.val.det = 1) : ρ.π h = 1 := by
  have hσ : ∀ a b ξ, ρ.π (nn (a + b)) ξ = ρ.π (nn a) (ρ.π (nn b) ξ) := fun a b ξ => by
    rw [nn_add, map_mul]; rfl
  have hsm : ∀ ξ : ρ.Y, ∃ j, IsFixedByBall (fun b : Fv F v => ρ.π (nn b)) j ξ := fun ξ => by
    obtain ⟨j, hj⟩ := small (((hs ξ).preimage nn_cont).mem_nhds (by
      change ρ.π (nn 0) ξ = ξ
      rw [nn_zero, map_one]; rfl))
    exact ⟨j, fun b hb => hj hb⟩
  have hW : ∀ a : Fv F v, a ≠ 0 → ∀ Λ : ρ.Y →ₗ[ℂ] ℂ,
      (∀ y ξ, Λ (ρ.π (nn y) ξ) = c ψ (a * y) * Λ ξ) → Λ = 0 := fun a ha Λ hΛ => by
    by_contra hne
    obtain ⟨y, hy⟩ : ∃ y, Λ y ≠ 0 := by
      by_contra h0; push Not at h0; exact hne (LinearMap.ext h0)
    refine hn ⟨fun g => (Λ ∘ₗ ρ.π (dd a ha)) (ρ.π g (ρ.π (dd a ha)⁻¹ y)),
      ⟨Λ ∘ₗ ρ.π (dd a ha), fun u hu ξ => ?_, _, rfl⟩, fun e => hy ?_⟩
    · have e : ρ.π (dd a ha) (ρ.π u ξ) = ρ.π (nn (a⁻¹ * u.val 0 1)) (ρ.π (dd a ha) ξ) := by
        rw [← Module.End.mul_apply, ← Module.End.mul_apply, ← map_mul, ← map_mul, ← diagonal_mul_upperUnipotent, ← uni_eq hu]
      simp only [LinearMap.comp_apply]
      rw [e, hΛ, sup_eq, mul_inv_cancel_left₀ ha]; rfl
    · have := congrFun e 1
      simpa [← Module.End.mul_apply, ← map_mul] using this
  have ht := triv hσ hsm hc h1 hW
  have hnn : ∀ b, nn b ∈ ρ.π.ker := fun b => MonoidHom.mem_ker.2 (LinearMap.ext (ht b))
  refine MonoidHom.mem_ker.1 (sl_mem ρ.π.ker hnn (fun b => ?_) hd)
  rw [lowerUnipotent_eq_weyl_conj]
  have := (MonoidHom.normal_ker ρ.π).conj_mem _ (hnn (-b)) ww⁻¹
  simpa using this
end LocalBallsConductor
theorem gl2_generic_or_trivial_on_sl2 : T.Gen2 := fun _ ρ ψ G g => by
  by_cases hn : AutomorphicRepresentationsGL.Generic ρ ψ
  · exact .inl hn
  · exact .inr (LocalBallsConductor.core ρ G.1 G.2 g.1 hn)
end RankTwoModularityLifting
end
end
section

open scoped Matrix Classical NumberField
open IsDedekindDomain CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing TameTaylorWilesSystems
open QuaternionJacquetLanglands (Const)
open HilbertGaloisRepresentation.A (CMQuaternionData AdelicUnitaryGroupFacts)

noncomputable section
namespace RankTwoModularityLifting
namespace T
def UnitaryGaloisRepsOfDatum : Prop := HilbertGaloisRepresentation.A.UnitaryGaloisCompatibilityAwayFromL → QuaternionJacquetLanglands.RestrictionToUnitaryGroup → QuaternionJacquetLanglands.One → QuaternionJacquetLanglands.UnitaryGroupLatticeProperties → ∀ (d : CMQuaternionData) (𝒟 : RankTwoUnitaryDatum d.Q d.C) (l : ℕ) [Fact l.Prime]
  (ι : Ql l ≃+* ℂ) (x : 𝒟.X) σ χ, IsChainCMExtension d.F d.K → Const d.Q.Γ σ → QuaternionJacquetLanglands.Pair σ χ → ¬ QuaternionJacquetLanglands.FactorsThroughDet σ → 𝒟.V x = QuaternionJacquetLanglands.Res d.C σ χ →
  𝒟.uc.OccursAtTameParahoricLevel l x → SplitsCompletelyAbove l d.K → ∃ R, LC 𝒟.uc ι x R
def CrisOf : Prop := HilbertGaloisRepresentation.A.UnitaryGaloisRepCrystalline → QuaternionJacquetLanglands.UnitaryGroupLatticeProperties → ∀ (d : CMQuaternionData) (𝒟 : RankTwoUnitaryDatum d.Q d.C) (l : ℕ) [Fact l.Prime] (ι : Ql l ≃+* ℂ)
  (x : 𝒟.X) (R σ : Rep 2 (Ol l)), AdelicUnitaryGroupFacts d → IsChainCMExtension d.F d.K → d.IsIsotypicPiece (𝒟.V x) → (∀ f ∈ 𝒟.V x, f ≠ 0 → ¬ d.Det f) →
  𝒟.uc.OccursAtTameParahoricLevel l x → l ≠ 2 → SplitsCompletelyAbove l d.K → One 𝒟.uc ι x R → IsRep (Gal d.K) σ → Irr (Gal d.K) (red σ) →
  AutomorphyLiftingStatement.Iso (Gal d.K) (gen σ) (gen R) → (∃ g ∈ Gal d.K, ‖eps l g + 1‖ < 1 ∧ (red σ g).val.trace = 0) →
  ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → TameTaylorWilesSystems.Box 2 1 d.K P σ
def UGalOf : Prop := Gal1 → GalN → OneDimRestrictionCharacters → UnitaryGaloisRepsOfDatum → CrisOf → BaseChangeAndInduction.Glob → QuaternionJacquetLanglands.ExQ → QuaternionJacquetLanglands.UnitaryGroupTwoDatumExists → QuaternionJacquetLanglands.UnitaryGroupLatticeProperties → QuaternionJacquetLanglands.AdelicHilbert90 → QuaternionJacquetLanglands.RestrictionToUnitaryGroup →
  QuaternionJacquetLanglands.One → QDec → HilbertGaloisRepresentation.A.AllAdelicUnitaryGroupFacts → HilbertGaloisRepresentation.A.NotDet → HilbertGaloisRepresentation.A.UnitaryGaloisCompatibilityAwayFromL → HilbertGaloisRepresentation.A.UnitaryGaloisRepCrystalline → UnitaryDatumGaloisRepsExist
end T
end RankTwoModularityLifting
end
end
section

open scoped Matrix Classical NumberField
open IsDedekindDomain CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing TameTaylorWilesSystems
open QuaternionJacquetLanglands (Quat U2 IntegralUnitaryLevel LocalUnitarySubgroup IsSplitPlaceEmbedding Const)
open HilbertGaloisRepresentation.A (CMQuaternionData)

noncomputable section
namespace RankTwoModularityLifting
namespace CrystallineLocalComponents

theorem conjPlace_ne_of_good {L : Fld} [NumberField L] [NumberField.IsCMField L] (h : PolarisedDeformation.Fd L) {w : TameTaylorWilesSystems.Pl L}
    (hg : Gd (PolarisedDeformation.kp L) ∅ w) : conjPlace L w ≠ w := by
  obtain ⟨P, hP⟩ := (UnitaryDatumConstruction₂.dict L h).2.2.1 w
  exact ((UnitaryDatumConstruction₂.dict L h).2.2.2.2.1 w P hP).1 (hg P hP).2

theorem blockCharacter_one {L : Fld} [NumberField L] (w : TameTaylorWilesSystems.Pl L) (b : Fin 2 → ℕ) (χ : Fin 2 → TameTaylorWilesSystems.Fv w → ℂ)
    (h : ∀ j, IsTameChar w (χ j)) : chB w b χ 1 = 1 := by
  simp [chB, blockDet, Matrix.submatrix_one _ Subtype.val_injective, (h _).1]

theorem fix {K L : Fld} [NumberField K] [NumberField L] [NumberField.IsCMField L] [Algebra K L] {Q : Quat K}
    {C : AdConj L} (hf : PolarisedDeformation.Fd L) (𝒟 : RankTwoUnitaryDatum Q C) {l : ℕ} {x : 𝒟.X} (hL : 𝒟.uc.OccursAtTameParahoricLevel l x) {w : TameTaylorWilesSystems.Pl L}
    (hw : conjPlace L w = w) : ∃ Φ ∈ 𝒟.V x, Φ ≠ 0 ∧ ∀ k ∈ LocalUnitarySubgroup C w ⊓ IntegralUnitaryLevel C, SymplecticTransfer.rt k Φ = Φ := by
  obtain ⟨S, b, χ, hA, -, hne⟩ := hL
  obtain ⟨Φ, hΦ, h0⟩ := Submodule.ne_bot_iff _ |>.1 hne
  refine ⟨Φ, hΦ.1, h0, fun k hk => ?_⟩
  have hp1 : ∀ w' ∈ S, 𝒟.D.p w' k = 1 := by
    intro w' hw'
    rw [𝒟.hp]
    have hn := conjPlace_ne_of_good hf (hA.1 w' hw').1
    refine Subgroup.mem_iInf.1 (Subgroup.mem_iInf.1 hk.1 w') ⟨?_, ?_⟩ <;> rintro rfl
    · exact hn hw
    · exact hn (by rw [hw, hw])
  have hlev : k ∈ 𝒟.D.lev S b := ⟨hk.2, Subgroup.mem_iInf.2 fun w' => Subgroup.mem_iInf.2 fun hw' => by
    rw [Subgroup.mem_comap, hp1 w' hw']; exact one_mem _⟩
  refine funext fun y => (hΦ.2.2 k hlev y).trans ?_
  rw [Finset.prod_eq_one fun w' hw' => by
    rw [show 𝒟.uc.D.p w' k = 1 from hp1 w' hw']; exact blockCharacter_one w' _ _ (hA.1 w' hw').2.2.2, one_mul]

end CrystallineLocalComponents
end RankTwoModularityLifting
end
end
section

open scoped Matrix Classical NumberField
open IsDedekindDomain CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing TameTaylorWilesSystems
open QuaternionJacquetLanglands (Quat U2 IntegralUnitaryLevel LocalUnitarySubgroup IsSplitPlaceEmbedding Const)
open HilbertGaloisRepresentation.A (CMQuaternionData)
open AutomorphicRepresentationsGL (Hecke)

noncomputable section
namespace RankTwoModularityLifting
namespace CrystallineLocalComponents

theorem ntriv (hO : QuaternionJacquetLanglands.One) {F L : Fld} [NumberField F] [NumberField.IsTotallyReal F] [NumberField L]
    [NumberField.IsCMField L] [Algebra F L] (Q : Quat F) {σ} (hc : Const Q.Γ σ) (hn : ¬ QuaternionJacquetLanglands.FactorsThroughDet σ)
    (χ : Hecke L) {v : AdelicSymplecticBasics.Pl F} {w : AdelicSymplecticBasics.Pl L} (e : AdelicSymplecticBasics.Fv F v ≃+* AdelicSymplecticBasics.Fv L w) {ρ}
    (hl : QuaternionJacquetLanglands.Loc σ v ρ) : ∃ h : AutomorphicComparison.GLv (Fin 2) w, h.val.det = 1 ∧ (QuaternionJacquetLanglands.locU χ e ρ).π h ≠ 1 := by
  by_contra hc'
  push Not at hc'
  obtain ⟨j, hj, hjσ, hjπ⟩ := hl.2
  obtain ⟨y, hy⟩ : ∃ y, j y ≠ 0 := by
    by_contra h; push Not at h; exact hj (LinearMap.ext h)
  refine hy (((hO _ Q).2.2 σ hc).2.1 hn v (j y) (hjσ y) fun h hd => ?_)
  have hdv : (Matrix.GeneralLinearGroup.map e.toRingHom h).val.det = 1 := by
    show (e.toRingHom.mapMatrix h.val).det = 1
    rw [← RingHom.map_det, hd, map_one]
  have hdt : Matrix.GeneralLinearGroup.det (Matrix.GeneralLinearGroup.map e.toRingHom h) = 1 :=
    Units.ext hdv
  have hm : Matrix.GeneralLinearGroup.map e.symm.toRingHom (Matrix.GeneralLinearGroup.map e.toRingHom h) = h := by
    ext i j; simp [Matrix.GeneralLinearGroup.map_apply]
  have h2 : (QuaternionJacquetLanglands.locU χ e ρ).π (Matrix.GeneralLinearGroup.map e.toRingHom h) =
      ((χ.loc w (Matrix.GeneralLinearGroup.det (Matrix.GeneralLinearGroup.map e.toRingHom h)) : ℂˣ) : ℂ) •
        ρ.π (Matrix.GeneralLinearGroup.map e.symm.toRingHom (Matrix.GeneralLinearGroup.map e.toRingHom h)) := rfl
  rw [hdt, map_one, Units.val_one, one_smul, hm, hc' _ hdv] at h2
  rw [← hjπ]; congr 1
  rw [← h2]; rfl

theorem localComponents_holds : T.UnitaryGaloisRepsOfDatum := by
  intro hG hU hO hS d 𝒟 l _ ι x σ χ hKL hc hp hn hV hL hsp
  obtain ⟨r, hr, -, polarization_condition, hloc⟩ :=
    hG d l ι σ χ hc hp hn fun P hP hl => (hsp P hP hl).trans (Gal_anti d.base.le)
  have hR := hU d.F d.K d.C d.Q hKL.alg d.two σ χ hc hp
  have hfd := hKL.fd
  refine ⟨r, hr, hKL.kp ▸ polarization_condition, fun P hP hl hns => ?_, fun P hP hl hgd => ?_⟩
  · have hw : Ov (d.placeUnder₈ P hP) P := (UnitaryDatumConstruction₂.liesOver_iff_exists _ _).2 ⟨hP, rfl⟩
    have hcw : conjPlace d.K (d.placeUnder₈ P hP) = d.placeUnder₈ P hP := by
      by_contra h; exact hns (((UnitaryDatumConstruction₂.dict d.K hfd).2.2.2.2.1 _ P hw).2 h)
    refine (hloc P hP hl).1 hcw (hR.2.2.2.2.2.2.2.2.2 _ hcw d.unr ?_)
    obtain ⟨Φ, h1, h2, h3⟩ := fix hfd 𝒟 hL hcw
    exact ⟨Φ, hV ▸ h1, h2, h3⟩
  · have hne := conjPlace_ne_of_good hfd hgd
    obtain ⟨τ, hτ⟩ := (hR.2.2.2.2.2.2.2.2.1 _ hne).1
    obtain ⟨hg, -, hi⟩ := (hR.2.2.2.2.2.2.2.2.1 _ hne).2 τ _ hτ (𝒟.hi _ hgd)
    have hnt : ∃ h : AutomorphicComparison.GLv (Fin 2) (PolarisedDeformation.pt d.K P hP).v, h.val.det = 1 ∧ τ.π h ≠ 1 := by
      obtain ⟨v, e, ρ, -, hl', rfl⟩ := hτ
      exact ntriv hO d.Q hc hn χ e hl'
    exact ⟨τ, hg, by show QuaternionJacquetLanglands.IsIsotypic₂ _ (𝒟.V x) τ; rw [hV]; exact hi, hnt, (hloc P hP hl).2 τ hne hτ⟩

end CrystallineLocalComponents
end RankTwoModularityLifting
end
end
section

open scoped Matrix Classical NumberField
open IsDedekindDomain CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing TameTaylorWilesSystems
open QuaternionJacquetLanglands (Quat U2 IntegralUnitaryLevel LocalUnitarySubgroup IsSplitPlaceEmbedding Const)
open HilbertGaloisRepresentation.A (CMQuaternionData)

noncomputable section
namespace RankTwoModularityLifting
namespace CrystallineLocalComponents

def mk {K L : Fld} [NumberField K] [NumberField L] [NumberField.IsCMField L] [Algebra K L] {Q : Quat K}
    {C : AdConj L} (𝒬 : QuaternionJacquetLanglands.UnitaryGroupTwoDatum Q C) : RankTwoUnitaryDatum Q C where
  D := 𝒬.D
  hp := 𝒬.hp
  hi w h := 𝒬.hi w ((𝒬.gd w).1 h)
  cls := 𝒬.cls
  fin := 𝒬.fin
  tors := 𝒬.tors
  X := QuaternionJacquetLanglands.ConstituentCharacterPairs L Q
  V x := QuaternionJacquetLanglands.Res C x.1.1 x.1.2
  stab := 𝒬.stab
  span := 𝒬.span

structure In : Prop where
  g1 : T.Gal1
  gn : T.GalN
  ou : T.OneDimRestrictionCharacters
  lc : T.UnitaryGaloisRepsOfDatum
  co : T.CrisOf
  gl : BaseChangeAndInduction.Glob
  eq : QuaternionJacquetLanglands.ExQ
  ud : QuaternionJacquetLanglands.UnitaryGroupTwoDatumExists
  us : QuaternionJacquetLanglands.UnitaryGroupLatticeProperties
  hl : QuaternionJacquetLanglands.AdelicHilbert90
  ur : QuaternionJacquetLanglands.RestrictionToUnitaryGroup
  on : QuaternionJacquetLanglands.One
  qd : QDec
  ki : HilbertGaloisRepresentation.A.AllAdelicUnitaryGroupFacts
  nd : HilbertGaloisRepresentation.A.NotDet
  gu : HilbertGaloisRepresentation.A.UnitaryGaloisCompatibilityAwayFromL
  cu : HilbertGaloisRepresentation.A.UnitaryGaloisRepCrystalline

variable (I : In) (d : CMQuaternionData) (hK : IsChainCMExtension d.F d.K) (𝒬 : QuaternionJacquetLanglands.UnitaryGroupTwoDatum d.Q d.C) {l : ℕ} [Fact l.Prime] (ι : Ql l ≃+* ℂ)
include I hK

theorem exR (hs : SplitsCompletelyAbove l d.K) (x : (mk 𝒬).uc.X) (hL : (mk 𝒬).uc.OccursAtTameParahoricLevel l x) :
    ∃ R, One (mk 𝒬).uc ι x R ∧ (QuaternionJacquetLanglands.FactorsThroughDet x.1.1 → ¬ Irr (Gal d.K) (gen R)) := by
  obtain ⟨⟨σ, χ⟩, hc, hp⟩ := x
  by_cases ho : QuaternionJacquetLanglands.FactorsThroughDet σ
  · obtain ⟨θ, h1, h2⟩ := I.ou I.hl I.ur I.on d.F d.K hK d.Q d.C σ χ hc hp ho
    obtain ⟨R, a, b⟩ := I.g1 I.hl I.us d.F d.K hK d.Q d.C (mk 𝒬) l ι ⟨(σ, χ), hc, hp⟩ θ
      (I.qd d.F d.K hK d.Q d.C).1 h1 h2 hL
    exact ⟨R, a, fun _ => b⟩
  · obtain ⟨R, hR⟩ := I.lc I.gu I.ur I.on I.us d (mk 𝒬) l ι ⟨(σ, χ), hc, hp⟩ σ χ hK hc hp ho rfl hL hs
    exact ⟨R, I.gn I.gl l d.K (mk 𝒬).uc ι _ R hR, fun h => (ho h).elim⟩

theorem cris (hl : 2 < l) (hs : SplitsCompletelyAbove l d.K) (x : (mk 𝒬).uc.X) (hL : (mk 𝒬).uc.OccursAtTameParahoricLevel l x) (R : Rep 2 (Ol l))
    (hO : One (mk 𝒬).uc ι x R) (hi : QuaternionJacquetLanglands.FactorsThroughDet x.1.1 → ¬ Irr (Gal d.K) (gen R)) (ρb : Rep 2 (kl l))
    (hB : PolarisedDeformation.Big d.K ρb) (hg : ∃ g ∈ Gal d.K, ‖eps l g + 1‖ < 1 ∧ (ρb g).val.trace = 0) (σ' : Rep 2 (Ol l))
    (hσ : σ' ∈ Lifts (Gal d.K) ρb) (hI : AutomorphyLiftingStatement.Iso (Gal d.K) (gen σ') (gen R)) (P : Ideal Zb)
    (hP : P.IsMaximal) (hlP : (l : Zb) ∈ P) : TameTaylorWilesSystems.Box 2 1 d.K P σ' := by
  have hρ : Irr (Gal d.K) ρb := PolarisedDeformation.hu.irr_mono inf_le_left hB.1
  have hr : Irr (Gal d.K) (red σ') := fun V hV => hρ V fun h hh v hv => by
    rw [← hσ.2 h hh]; exact hV h hh v hv
  have hn : ¬ QuaternionJacquetLanglands.FactorsThroughDet x.1.1 := fun ho => hi ho (PolarisedDeformation.hu.irr_iso hI (TensorProductLifting.irr_gen hr))
  obtain ⟨⟨σ, χ⟩, hc, hp⟩ := x
  have hR := I.ur d.F d.K d.C d.Q hK.alg d.two σ χ hc hp
  refine I.co I.cu I.us d (mk 𝒬) l ι ⟨(σ, χ), hc, hp⟩ R σ' (I.ki d) hK
    ⟨hR.2.2.2.2.1, hR.2.2.2.2.2.2.1, fun w i hw hi => ?_⟩ (I.nd d _ _ hc hp hn) hL hl.ne' hs hO hσ.1 hr hI ?_
    P hP hlP
  · obtain ⟨τ, hτ⟩ := (hR.2.2.2.2.2.2.2.2.1 w hw).1
    exact ⟨τ, (hR.2.2.2.2.2.2.2.2.1 w hw).2 τ i hτ hi⟩
  · obtain ⟨g, hg, h1, h2⟩ := hg
    exact ⟨g, hg, h1, by rw [hσ.2 g hg]; exact h2⟩

end CrystallineLocalComponents
end RankTwoModularityLifting
end
end
section

open scoped Matrix Classical NumberField
open IsDedekindDomain CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing TameTaylorWilesSystems
open QuaternionJacquetLanglands (Quat)
open HilbertGaloisRepresentation.A (CMQuaternionData)

noncomputable section
namespace RankTwoModularityLifting
namespace CrystallineLocalComponents

theorem core (I : In) (d : CMQuaternionData) (hK : IsChainCMExtension d.F d.K) : ∃ 𝒟 : RankTwoUnitaryDatum d.Q d.C, ∀ (l : ℕ) [Fact l.Prime]
    (ι : Ql l ≃+* ℂ), PolarisedDeformation.Lrg 2 l d.K → ∃ r : 𝒟.uc.X → Rep 2 (Ol l), IsGal 𝒟.uc ι r ∧ Det 𝒟.uc ι r ∧
      ∀ ρb : Rep 2 (kl l), PolarisedDeformation.Big d.K ρb →
        (∃ g ∈ Gal d.K, ‖eps l g + 1‖ < 1 ∧ (ρb g).val.trace = 0) → Cris 𝒟.uc r ρb := by
  obtain ⟨𝒬⟩ := I.ud d.F d.K d.C d.Q hK.alg d.two
  refine ⟨mk 𝒬, fun l _ ι hg => ?_⟩
  have hE : ∀ x, ∃ R, (mk 𝒬).uc.OccursAtTameParahoricLevel l x →
      One (mk 𝒬).uc ι x R ∧ (QuaternionJacquetLanglands.FactorsThroughDet x.1.1 → ¬ Irr (Gal d.K) (gen R)) := fun x => by
    by_cases h : (mk 𝒬).uc.OccursAtTameParahoricLevel l x
    · obtain ⟨R, a⟩ := exR I d hK 𝒬 ι hg.2 x h
      exact ⟨R, fun _ => a⟩
    · exact ⟨fun _ => 1, fun h' => (h h').elim⟩
  choose r hr using hE
  refine ⟨r, ⟨fun x h => (hr x h).1.cont, fun x h => (hr x h).1.pol,
    fun x P h hP hl hs => (hr x h).1.inert P hP hl hs,
    fun x w P h a b c e => ⟨((hr x h).1.sph w P a b c e).1, fun ϖ φ u v f m =>
      (((hr x h).1.sph w P a b c e).2 ϖ φ u v f m).1⟩,
    fun x w P ϖ b hb χ u h => (hr x h).1.ps w P ϖ b hb χ u⟩,
    fun x w P ϖ φ h a b c u v f m => ?_, fun ρb hB hq x h σ' hσ hI P hP hlP =>
    cris I d hK 𝒬 ι hg.1 hg.2 x h _ (hr x h).1 (hr x h).2 ρb hB hq σ' hσ hI P hP hlP⟩
  by_cases h0 : f = 0
  · subst h0; simp
  · exact (((hr x h).1.sph w P a b c (Submodule.ne_bot_iff _ |>.2 ⟨f, m, h0⟩)).2 ϖ φ u v f m).2

end CrystallineLocalComponents

theorem lCof : T.UnitaryGaloisRepsOfDatum := CrystallineLocalComponents.localComponents_holds

theorem uGalOf : T.UGalOf := by
  intro a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17
  have I : CrystallineLocalComponents.In := ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17⟩
  refine ⟨2, ?_⟩
  intro K L _ _ _ inst hK
  have hle : K ≤ L := fun x hx => by
    have h := (algebraMap K L ⟨x, hx⟩).2
    rwa [hK.alg ⟨x, hx⟩] at h
  have e : inst = (IntermediateField.inclusion hle).toRingHom.toAlgebra :=
    Algebra.algebra_ext _ _ fun r => Subtype.ext (hK.alg r)
  subst e
  letI : Algebra K L := (IntermediateField.inclusion hle).toRingHom.toAlgebra
  obtain ⟨ht, h2, hu⟩ := UnitaryAdelicDecomposition.kl_facts hK
  obtain ⟨C⟩ := AutomorphyLiftingStatement.adConjExists L
  obtain ⟨Q⟩ := I.eq K L h2 hu
  obtain ⟨-, ⟨E₀, i1, i2, n, δ, i3, i4, i5⟩, m, y, i6, i7, i8⟩ := hK.fd
  exact ⟨Q, C, CrystallineLocalComponents.core I ⟨K, L, E₀, hle, h2, ⟨i1, i2, ⟨m, y, i6, i7, i8⟩, ⟨n, δ, i3, i4, i5⟩⟩, hu, C, Q⟩ hK⟩

end RankTwoModularityLifting

end
end
section
open scoped Matrix Classical NumberField
open CharactersWithLocalConditions AutomorphyLiftingStatement Matrix
open QuaternionJacquetLanglands (U2 IntegralUnitaryLevel LocalUnitarySubgroup pw IsSplitPlaceEmbedding)
open AutomorphicRepresentationsGL (FiniteAdeles₄ Hecke)
set_option linter.unusedSectionVars false
noncomputable section
namespace RankTwoModularityLifting
namespace RankTwoDeterminant
def d2 {R : Type} [CommRing R] (a b : Rˣ) : GL (Fin 2) R :=
  ⟨diagonal ![a.val, b.val], diagonal ![a⁻¹.val, b⁻¹.val], by
    rw [diagonal_mul_diagonal, ← diagonal_one]; congr 1; ext i; fin_cases i <;> simp, by
    rw [diagonal_mul_diagonal, ← diagonal_one]; congr 1; ext i; fin_cases i <;> simp⟩
section
variable {R : Type} [CommRing R]
theorem d2_val (a b : Rˣ) : (d2 a b).val = diagonal ![a.val, b.val] := rfl
theorem d2_inv (a b : Rˣ) : (d2 a b)⁻¹.val = diagonal ![a⁻¹.val, b⁻¹.val] := rfl
theorem d2_mul (a b a' b' : Rˣ) : d2 a b * d2 a' b' = d2 (a * a') (b * b') := by
  refine Units.ext ?_
  simp only [Units.val_mul, d2_val, diagonal_mul_diagonal]; congr 1; ext i; fin_cases i <;> simp
theorem d2_one : d2 (1 : Rˣ) 1 = 1 := by
  refine Units.ext ?_
  simp only [d2_val, Units.val_one, ← diagonal_one]; congr 1; ext i; fin_cases i <;> simp
theorem det_d2 (a b : Rˣ) : Matrix.GeneralLinearGroup.det (d2 a b) = a * b := by
  refine Units.ext ?_
  simp [d2_val, det_diagonal, Fin.prod_univ_two]
theorem map_d2 {S : Type} [CommRing S] (f : R →+* S) (a b : Rˣ) :
    Matrix.GeneralLinearGroup.map f (d2 a b) = d2 (Units.map f.toMonoidHom a) (Units.map f.toMonoidHom b) := by
  refine Units.ext ?_
  show (diagonal ![a.val, b.val]).map f = diagonal _
  rw [diagonal_map (map_zero f)]; congr 1; ext i; fin_cases i <;> simp
theorem sc_d2 (z : Rˣ) : Matrix.GeneralLinearGroup.scalar (Fin 2) z = d2 z z := by
  refine Units.ext ?_
  simp only [d2_val]
  rw [show (Matrix.GeneralLinearGroup.scalar (Fin 2) z).val = scalar (Fin 2) z.val from rfl]
  ext i j; fin_cases i <;> fin_cases j <;> simp
end
end RankTwoDeterminant
end RankTwoModularityLifting
end
end
section
open scoped Matrix Classical NumberField ComplexConjugate
open CharactersWithLocalConditions AutomorphyLiftingStatement Matrix
open NumberField (IsCMField)
open QuaternionJacquetLanglands (U2 IntegralUnitaryLevel LocalUnitarySubgroup pw IsSplitPlaceEmbedding)
open AutomorphicRepresentationsGL (FiniteAdeles₄ Hecke)
set_option linter.unusedSectionVars false
noncomputable section
namespace RankTwoModularityLifting
namespace RankTwoDeterminant
section
variable {L : Fld} [NumberField L] [IsCMField L] (C : AdConj L)
theorem uu (y : (FiniteAdeles₄ L)ˣ) : C.u (C.u y) = y := Units.ext (C.invol y.val)
theorem th_d2 (a b : (FiniteAdeles₄ L)ˣ) : QuaternionJacquetLanglands.θ C (d2 a b) = d2 (C.u b)⁻¹ (C.u a)⁻¹ := by
  change GeneralLinearGroup.scalar _ (GeneralLinearGroup.det (GeneralLinearGroup.map C.c.toRingHom _))⁻¹ *
      GeneralLinearGroup.map C.c.toRingHom _ = _
  rw [map_d2, det_d2, sc_d2, d2_mul]
  change d2 ((C.u a * C.u b)⁻¹ * C.u a) ((C.u a * C.u b)⁻¹ * C.u b) = _
  congr 1 <;> simp [mul_comm]
def s0 : (FiniteAdeles₄ L)ˣ →* QuaternionJacquetLanglands.FiniteAdelicGL2 L where
  toFun y := d2 y (C.u y)⁻¹
  map_one' := by simp [d2_one]
  map_mul' a b := by rw [d2_mul, map_mul, mul_inv]
theorem s_mem (y : (FiniteAdeles₄ L)ˣ) : s0 C y ∈ U2 C := by
  show QuaternionJacquetLanglands.θ C (d2 y (C.u y)⁻¹) = d2 y (C.u y)⁻¹
  rw [th_d2, map_inv, uu, inv_inv]
def s : (FiniteAdeles₄ L)ˣ →* U2 C := (s0 C).codRestrict (U2 C) (s_mem C)
theorem s_val (y : (FiniteAdeles₄ L)ˣ) : ((s C y : U2 C) : QuaternionJacquetLanglands.FiniteAdelicGL2 L) = d2 y (C.u y)⁻¹ := rfl
theorem det_s (y : (FiniteAdeles₄ L)ˣ) : GeneralLinearGroup.det (s C y : QuaternionJacquetLanglands.FiniteAdelicGL2 L) = y * (C.u y)⁻¹ := det_d2 _ _
theorem cont_s (hc : Continuous C.c) : Continuous (s C) := by
  refine Continuous.subtype_mk ?_ _
  have h1 : Continuous fun y : (FiniteAdeles₄ L)ˣ => (y : FiniteAdeles₄ L) := Units.continuous_val
  have h2 : Continuous fun y : (FiniteAdeles₄ L)ˣ => ((y⁻¹ : (FiniteAdeles₄ L)ˣ) : FiniteAdeles₄ L) := Units.continuous_coe_inv
  refine Units.continuous_iff.2 ⟨?_, ?_⟩
  · show Continuous fun y : (FiniteAdeles₄ L)ˣ => diagonal ![(y : FiniteAdeles₄ L), C.c ((y⁻¹ : (FiniteAdeles₄ L)ˣ) : FiniteAdeles₄ L)]
    refine Continuous.matrix_diagonal (continuous_pi fun i => ?_)
    fin_cases i
    · exact h1
    · exact hc.comp h2
  · show Continuous fun y : (FiniteAdeles₄ L)ˣ => diagonal ![((y⁻¹ : (FiniteAdeles₄ L)ˣ) : FiniteAdeles₄ L), C.c (y : FiniteAdeles₄ L)]
    refine Continuous.matrix_diagonal (continuous_pi fun i => ?_)
    fin_cases i
    · exact h2
    · exact hc.comp h1
end
section
variable {K L : Fld} [NumberField K] [NumberField L] [IsCMField L] [Algebra K L]
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem nrm_pos (h : IsChainCMExtension K L) (a : L) (ha : a ≠ 0) :
    ∃ b : K, algebraMap K L b = a * star a ∧ b ≠ 0 ∧ ∀ φ : K →+* ℝ, 0 < φ b := by
  have hx : a * star a ∈ NumberField.maximalRealSubfield L := by
    rw [← NumberField.IsCMField.complexConj_eq_self_iff]
    show star (a * star a) = a * star a
    rw [star_mul, star_star, mul_comm]
  have hq := AutomorphicTensorProduct.GrunwaldSplitAuxiliaryPlaces.coe_maximalRealSubfield_mem L ⟨_, hx⟩
  rw [(PolarisedDeformation.kb.maximalReal_eq_maximalReal L).trans h.kp] at hq
  have hb : algebraMap K L ⟨_, hq⟩ = a * star a := Subtype.ext (h.alg _)
  refine ⟨⟨_, hq⟩, hb, fun h0 => ha ?_, fun φ => ?_⟩
  · rw [h0, map_zero] at hb
    rcases mul_eq_zero.1 hb.symm with e | e
    · exact e
    · exact star_eq_zero.1 e
  let _ := (Complex.ofRealHom.comp φ).toAlgebra
  have hd := (UnitaryAdelicDecomposition.kl_facts h).2.1
  have : Module.Finite K L := Module.finite_of_finrank_pos (by omega)
  have : Algebra.IsAlgebraic K L := Algebra.IsAlgebraic.of_finite K L
  let ψ : L →ₐ[K] ℂ := IsAlgClosed.lift
  have e1 : ψ (algebraMap K L ⟨_, hq⟩) = (φ ⟨_, hq⟩ : ℂ) := ψ.commutes _
  rw [hb, map_mul] at e1
  have e2 : ψ (star a) = conj (ψ a) := NumberField.IsCMField.complexEmbedding_complexConj L (ψ : L →+* ℂ) a
  rw [e2, Complex.mul_conj] at e1
  have hp : (0 : ℝ) < Complex.normSq (ψ a) :=
    Complex.normSq_pos.2 fun e => ha ((ψ : L →+* ℂ).injective (by simpa using e))
  have := Complex.ofReal_inj.1 e1
  rw [← this]; exact hp
end
end RankTwoDeterminant
end RankTwoModularityLifting
end
end
section
open scoped Matrix Classical NumberField
open CharactersWithLocalConditions AutomorphyLiftingStatement
open NumberField (IsCMField)
open QuaternionJacquetLanglands (Quat U2 IntegralUnitaryLevel LocalUnitarySubgroup pw IsSplitPlaceEmbedding bc bcI)
open QuaternionJacquetLanglands.HeckeCharacterExtension₃ (io)
open AutomorphicRepresentationsGL (FiniteAdeles₄ Hecke ev)
open Matrix.GeneralLinearGroup (det scalar)
set_option linter.unusedSectionVars false
noncomputable section
namespace RankTwoModularityLifting
namespace RankTwoDeterminant
section
variable {K L : Fld} [NumberField K] [NumberField L] [IsCMField L] [Algebra K L] {Q : Quat K} {C : AdConj L}
  {θ : U2 C →* ℂˣ}
theorem th_det (hθ : IsSmoothUnitaryGroupCharacter Q C θ) {g g' : U2 C} (h : det g.1 = det g'.1) : θ g = θ g' := by
  have e : θ (g'⁻¹ * g) = 1 := hθ.2.2 _ (by
    show (det ((g'⁻¹ * g : U2 C) : QuaternionJacquetLanglands.FiniteAdelicGL2 L)).val = 1
    rw [Subgroup.coe_mul, InvMemClass.coe_inv, map_mul, map_inv, h, inv_mul_cancel, Units.val_one])
  rw [map_mul, map_inv, inv_mul_eq_one] at e
  exact e.symm
theorem conj_principalIdele (C : AdConj L) (a b : Lˣ) (h : star a.val = b.val) : C.u (io L a) = io L b :=
  Units.ext ((C.ext a.val).trans (congrArg _ h))
theorem rat_triv [NumberField.IsTotallyReal K] (h : IsChainCMExtension K L) (hD : Dec Q C) (hθ : IsSmoothUnitaryGroupCharacter Q C θ) (a : Lˣ) :
    θ (s C (io L a)) = 1 := by
  obtain ⟨b, hb, b0, bp⟩ := nrm_pos h a.val a.ne_zero
  obtain ⟨d, hd⟩ := (hD.pos b).1 ⟨b0, bp⟩
  obtain ⟨ab, hab⟩ : ∃ ab : Lˣ, ab.val = star a.val := ⟨Units.mk0 _ (star_ne_zero.2 a.ne_zero), rfl⟩
  have c1 : C.u (io L a) = io L ab := conj_principalIdele C _ _ hab.symm
  have c2 : C.u (io L ab) = io L a := conj_principalIdele C _ _ (by rw [hab, star_star])
  have hbc : bcI K L (det (Q.u d)) = io L (a * ab) := Units.ext (by
    show UnitaryTraceComparison.CMClassFieldTheory.FiniteAdeleInclusion₃ K L (Q.u d).val.det = algebraMap L (FiniteAdeles₄ L) (a.val * ab.val)
    rw [hd, QuaternionJacquetLanglands.IdelicHilbertNinety.pa, hb, hab])
  have hm : bc K L (Q.u d) * scalar _ (io L ab⁻¹) ∈ U2 C := (QuaternionJacquetLanglands.IdelicHilbertNinety.c7 C _ _).2 (by
    rw [hbc, map_inv, map_inv, c2, map_mul]
    rw [mul_assoc, mul_inv_cancel_left, mul_inv_cancel])
  have hδ := (hD.rat ⟨_, hm⟩).2 ⟨d, ab⁻¹, rfl⟩
  rw [← hθ.2.1 _ hδ]
  refine th_det hθ ?_
  rw [det_s, c1]
  show _ = det (bc K L (Q.u d) * scalar _ (io L ab⁻¹))
  rw [map_mul, QuaternionJacquetLanglands.IdelicHilbertNinety.det_baseChange₃, QuaternionJacquetLanglands.IdelicHilbertNinety.det_sc, hbc, map_inv, map_mul]
  simp [sq, mul_assoc]
end
section
variable {L : Fld} [NumberField L] [IsCMField L] (C : AdConj L)
theorem c0 (x : FiniteAdeles₄ L) {u w : AdelicSymplecticBasics.Pl L} (h : conjPlace L w = u) (hx : ev w x = 0) : ev u (C.c x) = 0 := by
  subst h
  have e := C.val x w
  rw [show x w = 0 from hx, map_zero] at e
  exact (map_eq_zero _).1 e
theorem cu1 (y : (FiniteAdeles₄ L)ˣ) {u w : AdelicSymplecticBasics.Pl L} (h : conjPlace L w = u) (hy : ev w y.val = 1) : ev u (C.u y).val = 1 := by
  have e := c0 C (y.val - 1) h (by rw [map_sub, hy, map_one, sub_self])
  rw [map_sub, map_one, map_sub, map_one, sub_eq_zero] at e
  exact e
theorem localComponent_section_eq_diagonal (u : AdelicSymplecticBasics.Pl L) (y : (FiniteAdeles₄ L)ˣ) : pw C u (s C y) =
    d2 (Units.map (ev u).toMonoidHom y) (Units.map (ev u).toMonoidHom (C.u y))⁻¹ := by
  show Matrix.GeneralLinearGroup.map (ev u) (d2 y (C.u y)⁻¹) = _
  rw [map_d2, map_inv]
theorem det_loc (g : U2 C) (u : AdelicSymplecticBasics.Pl L) : ev u (det g.1).val = (pw C u g).val.det :=
  (ev u).map_det g.1.val
theorem det_mul_conj_det_eq_one (g : U2 C) : det g.1 * C.u (det g.1) = 1 := by
  have e : QuaternionJacquetLanglands.θ C g.1 = g.1 := g.2
  have e2 : det (Matrix.GeneralLinearGroup.map C.c.toRingHom g.1) = C.u (det g.1) :=
    Units.ext (C.c.toRingHom.map_det g.1.val).symm
  have e3 := congrArg det e
  change det (scalar _ (det (Matrix.GeneralLinearGroup.map C.c.toRingHom g.1))⁻¹ *
    Matrix.GeneralLinearGroup.map C.c.toRingHom g.1) = _ at e3
  rw [map_mul, QuaternionJacquetLanglands.IdelicHilbertNinety.det_sc, e2] at e3
  have e4 : det g.1 * C.u (det g.1) = (C.u (det g.1))⁻¹ ^ 2 * C.u (det g.1) * C.u (det g.1) := by rw [e3]
  rw [e4]; simp [sq, mul_assoc]
theorem one_of (X : (FiniteAdeles₄ L)ˣ) (hX : X * C.u X = 1) (w : AdelicSymplecticBasics.Pl L) (h : ∀ u, u ≠ conjPlace L w → ev u X.val = 1)
    (hw : conjPlace L w ≠ w) : X = 1 := by
  refine Units.ext (AutomorphicRepresentationsGL.ext_ev fun u => ?_)
  rw [Units.val_one, map_one]
  by_cases e : u = conjPlace L w
  · have e1 := cu1 C X e.symm (h w hw.symm)
    have e2 := congrArg (fun t : (FiniteAdeles₄ L)ˣ => ev u t.val) hX
    simpa [e1] using e2
  · exact h u e
abbrev J {w : AdelicSymplecticBasics.Pl L} (t : (AdelicSymplecticBasics.Fv L w)ˣ) : (FiniteAdeles₄ L)ˣ := (AutomorphicRepresentationsGL.localIdeleEmbedding₂ w t).2
theorem J_self {w : AdelicSymplecticBasics.Pl L} (t : (AdelicSymplecticBasics.Fv L w)ˣ) : ev w (J t).val = t.val := AutomorphicRepresentationsGL.ev_update_self _ _ _
theorem J_ne {w u : AdelicSymplecticBasics.Pl L} (t : (AdelicSymplecticBasics.Fv L w)ˣ) (h : u ≠ w) : ev u (J t).val = 1 :=
  (AutomorphicRepresentationsGL.ev_update_ne h _ _).trans (map_one _)
end
end RankTwoDeterminant
end RankTwoModularityLifting
end
end
section
open scoped Matrix Classical NumberField
open CharactersWithLocalConditions AutomorphyLiftingStatement
open NumberField (IsCMField)
open QuaternionJacquetLanglands (Quat U2 IntegralUnitaryLevel LocalUnitarySubgroup pw IsSplitPlaceEmbedding)
open AutomorphicRepresentationsGL (FiniteAdeles₄ Hecke ev)
open Matrix.GeneralLinearGroup (det scalar)
set_option linter.unusedSectionVars false
noncomputable section
namespace RankTwoModularityLifting
namespace RankTwoDeterminant
section
variable {K L : Fld} [NumberField K] [NumberField L] [IsCMField L] [Algebra K L] {Q : Quat K} {C : AdConj L}
  {θ : U2 C →* ℂˣ}
theorem fin_th (hθ : IsSmoothUnitaryGroupCharacter Q C θ)
    (hX : ∃ X : Finset (U2 C), ∀ x, ∃ δ ∈ Q.ΔU C, ∃ y ∈ X, ∃ k ∈ θ.ker, x = δ * y * k) :
    ∃ n, 0 < n ∧ ∀ g, θ g ^ n = 1 := by
  obtain ⟨X, hX⟩ := hX
  have hf : (Set.range θ).Finite := (X.finite_toSet.image θ).subset (by
    rintro _ ⟨x, rfl⟩
    obtain ⟨δ, hδ, y, hy, k, hk, rfl⟩ := hX x
    exact ⟨y, hy, by rw [map_mul, map_mul, hθ.2.1 δ hδ, MonoidHom.mem_ker.1 hk, one_mul, mul_one]⟩)
  have : Finite θ.range := by rw [← SetLike.coe_sort_coe, MonoidHom.coe_range]; exact hf.to_subtype
  refine ⟨Nat.card θ.range, Nat.card_pos, fun g => ?_⟩
  exact congrArg Subtype.val (pow_card_eq_one' (x := (⟨θ g, g, rfl⟩ : θ.range)))
theorem cJ (C : AdConj L) {w u : AdelicSymplecticBasics.Pl L} (t : (AdelicSymplecticBasics.Fv L w)ˣ) (hu : u ≠ conjPlace L w) :
    ev u (C.u (J t)).val = 1 :=
  cu1 C _ (cPl_cPl u) (J_ne t fun e => hu (by rw [← e, cPl_cPl]))
theorem loc_split (hθ : IsSmoothUnitaryGroupCharacter Q C θ) {w : AdelicSymplecticBasics.Pl L} (hw : conjPlace L w ≠ w) {i} (hi : IsSplitPlaceEmbedding C w i) (h) :
    θ (i h) = θ (s C (J (det h))) := by
  refine th_det hθ ?_
  have hX := one_of C _ (det_mul_conj_det_eq_one C (i h * (s C (J (det h)))⁻¹)) w (fun u hu => ?_) hw
  · rw [Subgroup.coe_mul, InvMemClass.coe_inv, map_mul, map_inv, mul_inv_eq_one] at hX
    exact hX
  rw [det_loc, map_mul, map_inv, localComponent_section_eq_diagonal]
  have e2 : Units.map (ev u).toMonoidHom (C.u (J (det h))) = 1 := Units.ext (cJ C _ hu)
  show (det (pw C u (i h) * (d2 _ _)⁻¹)).val = 1
  rw [e2, inv_one, map_mul, map_inv, det_d2, mul_one]
  by_cases e : u = w
  · subst e
    have e1 : Units.map (ev u).toMonoidHom (J (det h)) = det h := Units.ext (J_self _)
    rw [e1, (hi h).1, mul_inv_cancel, Units.val_one]
  · have e1 : Units.map (ev u).toMonoidHom (J (det h)) = 1 := Units.ext (J_ne _ e)
    rw [e1, (hi h).2 u e hu, map_one, inv_one, mul_one, Units.val_one]
theorem d2_K {w : AdelicSymplecticBasics.Pl L} (a b : (AdelicSymplecticBasics.Fv L w)ˣ) (ha : ‖a.val‖ = 1) (hb : ‖b.val‖ = 1) :
    d2 a b ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin 2) := by
  refine SymplecticTransfer.mem_integralGL_iff_norm_det.2 ⟨fun i j => ?_, ?_⟩
  · fin_cases i <;> fin_cases j <;> simp [d2_val, ha, hb]
  · simp [d2_val, Matrix.det_diagonal, Fin.prod_univ_two, ha, hb]
theorem cv1 (C : AdConj L) (y : (FiniteAdeles₄ L)ˣ) {u w : AdelicSymplecticBasics.Pl L} (h : conjPlace L w = u) (hy : Valued.v (y.val w) = 1) :
    Valued.v ((C.u y).val u) = 1 := by
  subst h; exact (C.val y.val w).trans hy
theorem loc_unit (C : AdConj L) (hK : ∀ g, g ∈ IntegralUnitaryLevel C ↔ ∀ w, pw C w g ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin 2)) {w : AdelicSymplecticBasics.Pl L}
    (t : (AdelicSymplecticBasics.Fv L w)ˣ) (ht : Valued.v t.val = 1) : s C (J t) ∈ IntegralUnitaryLevel C ⊓ LocalUnitarySubgroup C w := by
  have hv : ∀ u, Valued.v ((J t).val u) = 1 := fun u => by
    by_cases e : u = w
    · subst e; exact (congrArg Valued.v (J_self t)).trans ht
    · exact (congrArg Valued.v (J_ne t e)).trans (map_one _)
  refine ⟨(hK _).2 fun u => ?_, Subgroup.mem_iInf.2 fun u => Subgroup.mem_iInf.2 fun hu => MonoidHom.mem_ker.2 ?_⟩
  · rw [localComponent_section_eq_diagonal]
    refine d2_K _ _ (QuaternionJacquetLanglands.IdelicHilbertNinety.vn _ (hv u)) ?_
    rw [Units.val_inv_eq_inv_val, norm_inv, inv_eq_one]
    exact QuaternionJacquetLanglands.IdelicHilbertNinety.vn _ (cv1 C _ (cPl_cPl u) (hv _))
  · have e1 : Units.map (ev u).toMonoidHom (J t) = 1 := Units.ext (J_ne t hu.1)
    have e2 : Units.map (ev u).toMonoidHom (C.u (J t)) = 1 := Units.ext (cJ C t hu.2)
    rw [localComponent_section_eq_diagonal, e1, e2, inv_one, d2_one]
end
end RankTwoDeterminant
end RankTwoModularityLifting
end
end
section
open scoped Matrix Classical NumberField
open CharactersWithLocalConditions AutomorphyLiftingStatement
open NumberField (IsCMField)
open QuaternionJacquetLanglands (Quat U2 bc bcI chD Ext FormsOfLevel₃ FormsOfOpenLevel)
open AutomorphicRepresentationsGL (FiniteAdeles₄ Hecke)
open Matrix.GeneralLinearGroup (det scalar)
set_option linter.unusedSectionVars false
noncomputable section
namespace RankTwoModularityLifting
namespace RankTwoDeterminant
section
variable {K L : Fld} [NumberField K] [NumberField L] [IsCMField L] [Algebra K L] {Q : Quat K} {C : AdConj L}
  {μ : Hecke K} {χ : Hecke L} {Φ : U2 C → ℂ}
theorem detCharacter_mul₂ (μ : Hecke K) (a b : QuaternionJacquetLanglands.FiniteAdelicGL2 K) : chD μ (a * b) = chD μ a * chD μ b := by
  show ((μ.χ (1, det (a * b)) : ℂˣ) : ℂ) = (μ.χ (1, det a) : ℂˣ) * (μ.χ (1, det b) : ℂˣ)
  rw [← Units.val_mul, ← map_mul, Prod.mk_mul_mk, one_mul, map_mul]
theorem detCharacter_eq_one_of_det_eq_one (μ : Hecke K) {a : QuaternionJacquetLanglands.FiniteAdelicGL2 K} (h : det a = 1) : chD μ a = 1 := by
  show ((μ.χ (1, det a) : ℂˣ) : ℂ) = 1
  rw [h]; exact congrArg Units.val (map_one μ.χ)
theorem chi_mul (χ : Hecke L) (a b : (FiniteAdeles₄ L)ˣ) :
    ((χ.χ (1, a * b) : ℂˣ) : ℂ) = (χ.χ (1, a) : ℂˣ) * (χ.χ (1, b) : ℂˣ) := by
  rw [← Units.val_mul, ← map_mul, Prod.mk_mul_mk, one_mul]
theorem Phi_mul (hdec : ∀ g : U2 C, ∃ d z, g.1 = bc K L d * scalar _ z) (hE : Ext K C χ (chD μ) Φ) (g g' : U2 C) :
    Φ (g * g') = Φ g * Φ g' := by
  obtain ⟨d, z, e⟩ := hdec g
  obtain ⟨d', z', e'⟩ := hdec g'
  have e2 : (g * g' : U2 C).1 = bc K L (d * d') * scalar _ (z * z') := by
    rw [Subgroup.coe_mul, e, e', map_mul, map_mul, mul_assoc, mul_assoc, ← mul_assoc (scalar _ z),
      ← QuaternionJacquetLanglands.IdelicHilbertNinety.sc_comm, mul_assoc]
  have a := hE _ _ _ e2
  rw [detCharacter_mul₂, ← hE _ _ _ e, ← hE _ _ _ e', map_mul, chi_mul] at a
  refine mul_right_cancel₀ (mul_ne_zero (Units.ne_zero (χ.χ (1, C.u z))) (Units.ne_zero (χ.χ (1, C.u z')))) ?_
  rw [a]; ring
theorem Phi_ne (hdec : ∀ g : U2 C, ∃ d z, g.1 = bc K L d * scalar _ z) (hE : Ext K C χ (chD μ) Φ) (g : U2 C) :
    Φ g ≠ 0 := fun h0 => by
  obtain ⟨d, z, e⟩ := hdec g
  have := hE g d z e
  rw [h0, zero_mul] at this
  exact Units.ne_zero _ this.symm
def thOf (hdec : ∀ g : U2 C, ∃ d z, g.1 = bc K L d * scalar _ z) (hE : Ext K C χ (chD μ) Φ) : U2 C →* ℂˣ :=
  MonoidHom.mk' (fun g => Units.mk0 (Φ g) (Phi_ne hdec hE g)) fun a b => Units.ext (Phi_mul hdec hE a b)
theorem thOf_val (hdec) (hE : Ext K C χ (chD μ) Φ) (g : U2 C) : ((thOf hdec hE g : ℂˣ) : ℂ) = Φ g := rfl
theorem det_scalar_fin_two (t : (FiniteAdeles₄ K)ˣ) : det (scalar (Fin 2) t) = t ^ 2 := by
  refine Units.ext ?_
  simp [Matrix.GeneralLinearGroup.scalar]
theorem Phi_det [NumberField.IsTotallyReal K] (hinj : Function.Injective (UnitaryTraceComparison.CMClassFieldTheory.FiniteAdeleInclusion₃ K L))
    (hfix : ∀ x, C.c x = x ↔ x ∈ (UnitaryTraceComparison.CMClassFieldTheory.FiniteAdeleInclusion₃ K L).range)
    (hdec : ∀ g : U2 C, ∃ d z, g.1 = bc K L d * scalar _ z)
    (hχ : ∀ t : (FiniteAdeles₄ K)ˣ, ((χ.χ (1, bcI K L t) : ℂˣ) : ℂ) * chD μ (scalar _ t) = 1)
    (hE : Ext K C χ (chD μ) Φ) (g : U2 C) (hg : g.1.val.det = 1) : Φ g = 1 := by
  obtain ⟨d, z, e⟩ := hdec g
  have h1 : bcI K L (det d) * (z * C.u z) = 1 := (QuaternionJacquetLanglands.IdelicHilbertNinety.c7 C d z).1 (e ▸ g.2)
  have h2 : bcI K L (det d) * z ^ 2 = 1 := by
    have : det g.1 = 1 := Units.ext hg
    rwa [e, map_mul, QuaternionJacquetLanglands.IdelicHilbertNinety.det_baseChange₃, QuaternionJacquetLanglands.IdelicHilbertNinety.det_sc] at this
  have h3 : C.u z = z := by
    rw [sq] at h2
    exact mul_left_cancel (mul_left_cancel (h1.trans h2.symm))
  obtain ⟨t0, ht0⟩ := (hfix z.val).1 (congrArg Units.val h3)
  obtain ⟨t1, ht1⟩ := (hfix (z⁻¹).val).1 (congrArg Units.val (show C.u z⁻¹ = z⁻¹ by rw [map_inv, h3]))
  have e0 : t0 * t1 = 1 := hinj (by rw [map_mul, ht0, ht1, map_one, Units.mul_inv])
  obtain ⟨t, ht⟩ : ∃ t : (FiniteAdeles₄ K)ˣ, bcI K L t = z :=
    ⟨⟨t0, t1, e0, by rw [mul_comm]; exact e0⟩, Units.ext ht0⟩
  have h4 : det d * t ^ 2 = 1 := by
    have hi : Function.Injective (bcI K L) := fun a b h => Units.ext (hinj (congrArg Units.val h))
    exact hi (by rw [map_mul, map_pow, ht, h2, map_one])
  have a := hE g d z e
  rw [h3, ← ht] at a
  have b := hχ t
  have c : chD μ d * chD μ (scalar _ t) = 1 := by
    rw [← detCharacter_mul₂]; exact detCharacter_eq_one_of_det_eq_one μ (by rw [map_mul, det_scalar_fin_two, h4])
  rw [← a, mul_assoc, b, mul_one] at c
  exact c
theorem ch1_of [NumberField.IsTotallyReal K] (hinj : Function.Injective (UnitaryTraceComparison.CMClassFieldTheory.FiniteAdeleInclusion₃ K L))
    (hfix : ∀ x, C.c x = x ↔ x ∈ (UnitaryTraceComparison.CMClassFieldTheory.FiniteAdeleInclusion₃ K L).range)
    (hdec : ∀ g : U2 C, ∃ d z, g.1 = bc K L d * scalar _ z)
    (hχ : ∀ t : (FiniteAdeles₄ K)ˣ, ((χ.χ (1, bcI K L t) : ℂˣ) : ℂ) * chD μ (scalar _ t) = 1)
    (hE : Ext K C χ (chD μ) Φ) (hS : Φ ∈ FormsOfOpenLevel (Q.ΔU C) ℂ) : IsSmoothUnitaryGroupCharacter Q C (thOf hdec hE) := by
  obtain ⟨V, hV, hl, hr⟩ := (QuaternionJacquetLanglands.QuaternionInnerProduct.mem_formsOfOpenLevel_iff _).1 hS
  have h1 : Φ 1 = 1 := congrArg Units.val (map_one (thOf hdec hE))
  refine ⟨Subgroup.isOpen_mono (fun k hk => MonoidHom.mem_ker.2 (Units.ext ?_)) hV, fun δ hδ => Units.ext ?_,
    fun g hg => Units.ext (Phi_det hinj hfix hdec hχ hE g hg)⟩
  · have := hr k hk 1
    rw [one_mul, h1] at this
    exact this
  · have := hl δ hδ 1
    rw [mul_one, h1] at this
    exact this
end
end RankTwoDeterminant
end RankTwoModularityLifting
end
end
section
open scoped Matrix Classical NumberField
open CharactersWithLocalConditions AutomorphyLiftingStatement
open NumberField (IsCMField)
open QuaternionJacquetLanglands (Quat U2 IntegralUnitaryLevel LocalUnitarySubgroup pw IsSplitPlaceEmbedding bc bcI chD FormsOfOpenLevel)
open AutomorphicRepresentationsGL (FiniteAdeles₄ Hecke ev)
open Matrix.GeneralLinearGroup (det scalar)
set_option linter.unusedSectionVars false
noncomputable section
namespace RankTwoModularityLifting
open RankTwoDeterminant in
theorem oneDimConstituent_heckeCharacter : T.OneDimConstituentHeckeCharacter := fun hH hU K L _ _ _ _ h Q C θ hD hθ => by
  obtain ⟨tr, fd, -⟩ := UnitaryAdelicDecomposition.kl_facts h
  have hHil := hH K L C Q h.alg fd
  have hUS := hU K L C Q h.alg fd
  obtain ⟨χ, c1, c2, -⟩ := QuaternionJacquetLanglands.HeckeCharacterExtension₃.mkH (θ.comp (s C)) (hθ.1.preimage (cont_s C hHil.1)) (rat_triv h hD hθ)
  have hl : ∀ w (t : (AdelicSymplecticBasics.Fv L w)ˣ), χ.loc w t = θ (s C (J t)) := fun w t => by
    rw [AutomorphicRepresentationsGL.Hecke.loc_apply]; exact c2 _
  obtain ⟨n, n0, hn⟩ := fin_th hθ (hUS.2.2.2.2.2.2.1 _ hθ.1)
  refine ⟨χ, ⟨isOfFinOrder_iff_pow_eq_one.2 ⟨n, n0, MonoidHom.ext fun x => ?_⟩, c1, fun y => ?_⟩,
    fun w i hw hi h' => ?_, fun w hw t ht => ?_⟩
  · have e : x = (x.1, 1) * (1, x.2) := by simp
    rw [MonoidHom.pow_apply, e, map_mul, c1, one_mul, c2]
    exact hn _
  · rw [c2, c2]
    show θ (s C y) * θ (s C (C.u y)) = 1
    rw [← map_mul, ← map_mul]
    refine hθ.2.2 _ ?_
    show (det (s C (y * C.u y) : QuaternionJacquetLanglands.FiniteAdelicGL2 L)).val = 1
    rw [det_s, map_mul, uu, mul_comm (C.u y) y, mul_inv_cancel, Units.val_one]
  · rw [hl]; exact loc_split hθ hw hi h'
  · rw [hl]; exact hw _ (loc_unit C hUS.2.2.1 t ht)
open RankTwoDeterminant in
theorem oneDimRestriction_characters : T.OneDimRestrictionCharacters := fun hH hR hO K L _ _ _ _ h Q C σ χ hσ hP hD => by
  obtain ⟨tr, fd, -⟩ := UnitaryAdelicDecomposition.kl_facts h
  have hHil := hH K L C Q h.alg fd
  have hRes := hR K L C Q h.alg fd σ χ hσ hP
  obtain ⟨μ, -, rfl⟩ := ((hO K Q).2.2 σ hσ).1 hD
  have hm : chD μ ∈ Submodule.span ℂ {chD μ} := Submodule.subset_span rfl
  obtain ⟨Φ, hE, -⟩ := hRes.1 _ hm
  have hdec : ∀ g : U2 C, ∃ d z, g.1 = bc K L d * scalar _ z := fun g =>
    let ⟨d, z, e, _⟩ := hHil.2.2.2.2.2.2.2.1 g; ⟨d, z, e⟩
  have hS : Φ ∈ FormsOfOpenLevel (Q.ΔU C) ℂ := hRes.2.2.2.2.1 ((hRes.2.1 Φ).2 ⟨_, hm, hE⟩)
  have hχ : ∀ t : (FiniteAdeles₄ K)ˣ, ((χ.χ (1, bcI K L t) : ℂˣ) : ℂ) * chD μ (scalar _ t) = 1 := fun t => by
    have := hP.2 _ hm t 1
    rw [one_mul, detCharacter_eq_one_of_det_eq_one μ (a := 1) (map_one _)] at this
    exact this
  refine ⟨thOf hdec hE, ch1_of hHil.2.2.1 hHil.2.2.2.1 hdec hχ hE hS, Submodule.span_le.2 ?_⟩
  rintro Φ' ⟨f, hf, hE'⟩
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hf
  have e0 : Φ' = c • fun g => ((thOf hdec hE g : ℂˣ) : ℂ) := funext fun g => by
    obtain ⟨d, z, e⟩ := hdec g
    refine mul_right_cancel₀ (Units.ne_zero (χ.χ (1, C.u z))) ?_
    rw [hE' g d z e]
    show c * chD μ d = c * Φ g * _
    rw [← hE g d z e, mul_assoc]
  rw [e0]
  exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
end RankTwoModularityLifting
end
end
section

open scoped Matrix Classical NumberField
open IsDedekindDomain CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing TameTaylorWilesSystems Polynomial
open QuaternionJacquetLanglands (Quat FiniteAdelicGL2 localToFiniteAdelicGL2 productLevelSubgroup FormsOfLevel₃ FormsOfOpenLevel Const Loc IsIsotypic₂)
open AutomorphicRepresentationsGL (FiniteAdeles₄ Cusp)
set_option linter.unusedSectionVars false
noncomputable section
namespace RankTwoModularityLifting
namespace ScalarLocalData
variable {K : Fld} [NumberField K]

def eu (v : TameTaylorWilesSystems.Pl K) (z : (TameTaylorWilesSystems.Fv v)ˣ) : (FiniteAdeles₄ K)ˣ := (AutomorphicRepresentationsGL.localIdeleEmbedding₂ v z).2

theorem localEmbedding_scalar₂ (v : TameTaylorWilesSystems.Pl K) (z : (TameTaylorWilesSystems.Fv v)ˣ) :
    localToFiniteAdelicGL2 v (Matrix.GeneralLinearGroup.scalar (Fin 2) z) = sc (eu v z) := by
  refine Units.ext (Matrix.ext fun a b => AutomorphicRepresentationsGL.ext_ev fun w => ?_)
  by_cases h : w = v
  · subst h; by_cases hab : a = b
    · subst hab; simp [QuaternionJacquetLanglands.localToFiniteAdelicGL2, AutomorphicRepresentationsGL.jM, eu, AutomorphicRepresentationsGL.localIdeleEmbedding₂, AutomorphicRepresentationsGL.ev_update_self]
    · simp [QuaternionJacquetLanglands.localToFiniteAdelicGL2, AutomorphicRepresentationsGL.jM, eu, AutomorphicRepresentationsGL.localIdeleEmbedding₂, AutomorphicRepresentationsGL.ev_update_self, hab]
  · by_cases hab : a = b
    · subst hab; simp [QuaternionJacquetLanglands.localToFiniteAdelicGL2, AutomorphicRepresentationsGL.jM, eu, AutomorphicRepresentationsGL.localIdeleEmbedding₂, AutomorphicRepresentationsGL.ev_update_ne h]
    · simp [QuaternionJacquetLanglands.localToFiniteAdelicGL2, AutomorphicRepresentationsGL.jM, eu, AutomorphicRepresentationsGL.localIdeleEmbedding₂, AutomorphicRepresentationsGL.ev_update_ne h, hab]

theorem diagonalPowerOnSet_univ₂ {v : TameTaylorWilesSystems.Pl K} (ϖ : (Fv v)ˣ) : diagonalPowerOnSet ϖ (Finset.univ : Finset (Fin 2)) =
    Matrix.GeneralLinearGroup.scalar (Fin 2) ϖ := by
  refine Units.ext (Matrix.ext fun i j => ?_)
  fin_cases i <;> fin_cases j <;> simp [diagonalPowerOnSet, uniformiserDiagonal₂]

def sw (v : TameTaylorWilesSystems.Pl K) : Gv v 2 :=
  ⟨!![0, 1; 1, 0], !![0, 1; 1, 0], by simp [Matrix.one_fin_two], by simp [Matrix.one_fin_two]⟩

theorem swapMatrix_mem_maximalCompact (v : TameTaylorWilesSystems.Pl K) : sw v ∈ Kx v 2 := by
  refine ((TameTaylorWilesSystems.finIdx K v 2 (fun _ => 0) (fun _ => 0) 1).2.1 _).2 ⟨fun i j => ?_, fun i j h => absurd h (lt_irrefl _)⟩
  change Valued.v (!![(0 : Fv v), 1; 1, 0] i j) ≤ 1 ∧ Valued.v (!![(0 : Fv v), 1; 1, 0] i j) ≤ 1
  fin_cases i <;> fin_cases j <;> simp

theorem diagonalPowerOnSet_first_val₂ {v : TameTaylorWilesSystems.Pl K} (ϖ : (Fv v)ˣ) : (diagonalPowerOnSet ϖ (firstS 2 1)).val = !![(ϖ : Fv v), 0; 0, 1] :=
  Matrix.ext fun i j => by fin_cases i <;> fin_cases j <;> simp [diagonalPowerOnSet, uniformiserDiagonal₂, firstS]

theorem diagonalPowerOnSet_mul_swap_conj_eq_scalar {v : TameTaylorWilesSystems.Pl K} (ϖ : (Fv v)ˣ) : diagonalPowerOnSet ϖ (firstS 2 1) * (sw v * diagonalPowerOnSet ϖ (firstS 2 1) * (sw v)⁻¹) =
    Matrix.GeneralLinearGroup.scalar (Fin 2) ϖ := by
  refine Units.ext ?_
  change (diagonalPowerOnSet ϖ (firstS 2 1)).val * (!![(0 : Fv v), 1; 1, 0] * (diagonalPowerOnSet ϖ (firstS 2 1)).val * !![(0 : Fv v), 1; 1, 0]) = _
  rw [diagonalPowerOnSet_first_val₂]
  refine Matrix.ext fun i j => ?_
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_fin_two]

end ScalarLocalData
end RankTwoModularityLifting
end
end
section

open scoped Matrix Classical NumberField Pointwise
open IsDedekindDomain CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing TameTaylorWilesSystems Polynomial
open QuaternionJacquetLanglands (Quat FiniteAdelicGL2 localToFiniteAdelicGL2 productLevelSubgroup FormsOfLevel₃ FormsOfOpenLevel Const Loc IsIsotypic₂)
open AutomorphicRepresentationsGL (FiniteAdeles₄ Cusp)
set_option linter.unusedSectionVars false
noncomputable section
namespace RankTwoModularityLifting
namespace ScalarLocalData
variable {K : Fld} [NumberField K]

theorem hecke_eig₂ {v : TameTaylorWilesSystems.Pl K} {M : Type} [AddCommGroup M] [Module ℂ M] (ρ : Representation ℂ (Gv v 2) M)
    (U : Subgroup (Gv v 2)) (g : Gv v 2) [Finite (U ⧸ cap U U g)] {m : M} (h0 : m ∈ Iso ρ U 1) {c : ℂ}
    (hg : ρ g m = c • m) : hkR ρ U U 1 g m = ((Nat.card (U ⧸ cap U U g) : ℂ) * c) • m := by
  haveI := Fintype.ofFinite (U ⧸ cap U U g)
  have e : ∀ x : U ⧸ cap U U g, ((1 : Gv v 2 → ℂ) ((x.out : U)⁻¹).val • ρ ((x.out : U) * g)) m = c • m := fun x => by
    have := (IwahoriCharacters.mem_Iso ρ).1 h0 _ (x.out : U).2
    simp only [Pi.one_apply, one_smul, map_mul, Module.End.mul_apply, hg, map_smul] at this ⊢
    rw [this]
  simp only [hkR, finsum_eq_sum_of_fintype, LinearMap.sum_apply, e, Finset.sum_const, Finset.card_univ,
    Nat.card_eq_fintype_card]
  rw [mul_smul, Nat.cast_smul_eq_nsmul]

theorem eig_sq {v : TameTaylorWilesSystems.Pl K} {M : Type} [AddCommGroup M] [Module ℂ M] (ρ : Representation ℂ (Gv v 2) M)
    {m : M} (hm : m ≠ 0) (h0 : m ∈ Iso ρ (Kx v 2) 1) (ϖ : (Fv v)ˣ) {c : ℂ}
    (hg : ρ (diagonalPowerOnSet ϖ (firstS 2 1)) m = c • m)
    (hc : ρ (Matrix.GeneralLinearGroup.scalar (Fin 2) ϖ) m = m) : c ^ 2 = 1 := by
  have hw := (IwahoriCharacters.mem_Iso ρ).1 h0
  have e1 : ρ (sw v) m = m := by simpa using hw _ (swapMatrix_mem_maximalCompact v)
  have e2 : ρ (sw v)⁻¹ m = m := by simpa using hw _ (inv_mem (swapMatrix_mem_maximalCompact v))
  have h1 : ρ (sw v * diagonalPowerOnSet ϖ (firstS 2 1) * (sw v)⁻¹) m = c • m := by
    simp only [map_mul, Module.End.mul_apply]
    rw [e2, hg, map_smul, e1]
  rw [← diagonalPowerOnSet_mul_swap_conj_eq_scalar ϖ, map_mul, Module.End.mul_apply, h1, map_smul, hg, smul_smul] at hc
  have h2 : (c * c - 1) • m = 0 := by rw [sub_smul, hc, one_smul, sub_self]
  rcases smul_eq_zero.1 h2 with h | h
  · linear_combination h
  · exact absurd h hm

theorem projection_hecke_comm {v : TameTaylorWilesSystems.Pl K} (p : (FiniteAdelicGL2 K → ℂ) →ₗ[ℂ] (FiniteAdelicGL2 K → ℂ)) {f : FiniteAdelicGL2 K → ℂ}
    (hp : ∀ g, p (SymplecticTransfer.rt g f) = SymplecticTransfer.rt g (p f)) (U V : Subgroup (Gv v 2)) (ψ : Gv v 2 → ℂ) (g : Gv v 2)
    [Finite (U ⧸ cap U V g)] : p (hkR (jr v) U V ψ g f) = hkR (jr v) U V ψ g (p f) := by
  haveI := Fintype.ofFinite (U ⧸ cap U V g)
  simp only [hkR, finsum_eq_sum_of_fintype, LinearMap.sum_apply, map_sum, LinearMap.smul_apply, map_smul]
  exact Finset.sum_congr rfl fun c _ => congrArg _ (hp _)

theorem place_not_mem_placesUnder {U : Set (Ideal Zb)} (hU : ∀ P ∈ U, P.IsMaximal ∧ ∀ g ∈ Gal K, g • P ∈ U) {P : Ideal Zb}
    (hP : P.IsMaximal) (h : P ∉ U) : TotallyRealModularity.pl K P hP ∉ PlacesUnder K U := by
  rintro ⟨P', hP', ho⟩
  obtain ⟨g, hg, rfl⟩ := UnitaryFormTowers.same_place_of_liesOver ho (UnitaryFormTowers.liesOver_place₂ hP)
  exact h ((hU _ hP').2 g hg)

theorem isOpen_prod_iwahoriOrMaximalLevel {V : Set (TameTaylorWilesSystems.Pl K)} (hV : V.Finite) : IsOpen (productLevelSubgroup (IwahoriOrMaximalLevel V) : Set (FiniteAdelicGL2 K)) := by
  have ho : IsOpen ((productLevelSubgroup fun w : TameTaylorWilesSystems.Pl K => SymplecticTransfer.IntegralGLSubgroup w (Fin 2) : Set (FiniteAdelicGL2 K)) ∩
      ⋂ v ∈ V, (_root_.SimpleTraceFormula.cp v) ⁻¹' (TameTaylorWilesSystems.IwahoriSubgroup₃ v 2 : Set (Gv v 2))) :=
    QuaternionJacquetLanglands.UnitaryQuadraticExtension.isOpen_prod_integralGL2.inter (hV.isOpen_biInter fun v _ => (A2.par_open _).preimage (_root_.SimpleTraceFormula.Soft.cpC v))
  refine Subgroup.isOpen_of_mem_nhds _ (g := 1) (Filter.mem_of_superset (ho.mem_nhds ?_) ?_)
  · exact ⟨one_mem _, by simp [one_mem]⟩
  · rintro g ⟨h1, h2⟩
    have h1' := QuaternionJacquetLanglands.UnitaryQuadraticExtension.mem_prod_integralGL2_iff.1 h1
    refine Subgroup.mem_iInf.2 fun v => Subgroup.mem_comap.2 ⟨?_, h1' v⟩
    unfold IwahoriOrMaximalLevel; split_ifs with h
    · exact Set.mem_iInter₂.1 h2 v h
    · rw [UnitaryFormTowers.maximalCompact_eq_integralGL₃]; exact h1' v

theorem mem_smoothForms_of_mem_iwahoriOrMaximalLevel {Q : Quat K} {V : Set (TameTaylorWilesSystems.Pl K)} (hV : V.Finite) {f : FiniteAdelicGL2 K → ℂ}
    (h : f ∈ FormsOfLevel₃ Q.Γ ℂ (productLevelSubgroup (IwahoriOrMaximalLevel V))) : f ∈ FormsOfOpenLevel Q.Γ ℂ :=
  Submodule.mem_iSup_of_mem _ (Submodule.mem_iSup_of_mem (isOpen_prod_iwahoriOrMaximalLevel hV) h)

theorem pol {q t r : ℂ} {s : Multiset ℂ} (hc : s.card = 2) (hp : s.prod = 1) (hr : r ^ 2 = q) (ht : t = r * s.sum) :
    (s.map fun α : ℂ => X - C (r * α)).prod = X ^ 2 - C t * X + C q := by
  obtain ⟨a, b, rfl⟩ := Multiset.card_eq_two.1 hc
  simp only [Multiset.insert_eq_cons, Multiset.prod_cons, Multiset.prod_singleton, Multiset.sum_cons,
    Multiset.sum_singleton, Multiset.map_cons, Multiset.map_singleton] at hp ht ⊢
  have hq : (C q : ℂ[X]) = C (r * a) * C (r * b) := by
    rw [← C_mul]; congr 1; linear_combination -hr - r ^ 2 * hp
  have hC : (C t : ℂ[X]) = C (r * a) + C (r * b) := by rw [ht, mul_add, C_add]
  rw [hq, hC]; ring

end ScalarLocalData
end RankTwoModularityLifting
end
end
section

open scoped Matrix Classical NumberField Pointwise
open IsDedekindDomain CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing TameTaylorWilesSystems Polynomial
open QuaternionJacquetLanglands (Quat FiniteAdelicGL2 localToFiniteAdelicGL2 productLevelSubgroup FormsOfLevel₃ FormsOfOpenLevel Const Loc IsIsotypic₂)
open AutomorphicRepresentationsGL (FiniteAdeles₄ Cusp)
set_option linter.unusedSectionVars false
noncomputable section
namespace RankTwoModularityLifting
namespace ScalarLocalData
variable {K : Fld} [NumberField K]

theorem iwahoriOrMaximalLevel_le_integral (V : Set (TameTaylorWilesSystems.Pl K)) (v : TameTaylorWilesSystems.Pl K) : IwahoriOrMaximalLevel V v ≤ SymplecticTransfer.IntegralGLSubgroup v (Fin 2) := by
  intro x hx
  rw [← UnitaryFormTowers.maximalCompact_eq_integralGL₃]
  unfold IwahoriOrMaximalLevel at hx
  split_ifs at hx
  · exact ((TameTaylorWilesSystems.finIdx K v 2 (fun _ => 0) (fun _ => 0) 1).2.1 x).2
      ⟨(((TameTaylorWilesSystems.finIdx K v 2 (fun i => i.val) (fun _ => 0) 1).2.1 x).1 hx).1, fun i j h => absurd h (lt_irrefl _)⟩
  · exact hx

theorem localEmbedding_mem_prod_iwahoriOrMaximalLevel {V : Set (TameTaylorWilesSystems.Pl K)} {v : TameTaylorWilesSystems.Pl K} {u : Gv v 2} (hu : u ∈ IwahoriOrMaximalLevel V v) : localToFiniteAdelicGL2 v u ∈ productLevelSubgroup (IwahoriOrMaximalLevel V) := by
  refine Subgroup.mem_iInf.2 fun w => Subgroup.mem_comap.2 ?_
  by_cases e : w = v
  · subst e; rw [QuaternionJacquetLanglands.QuaternionStrongApproximation.localComponent_localEmbedding_self₂]; exact ⟨hu, iwahoriOrMaximalLevel_le_integral _ _ hu⟩
  · rw [QuaternionJacquetLanglands.QuaternionStrongApproximation.localComponent_localEmbedding_eq_one e]; exact one_mem _

structure ProjectionPreservedProperties (V : Set (TameTaylorWilesSystems.Pl K)) (σ : Submodule ℂ (FiniteAdelicGL2 K → ℂ)) (f f' : FiniteAdelicGL2 K → ℂ) : Prop where
  mem : f' ∈ σ
  ne : f' ≠ 0
  fix : ∀ v, f' ∈ Iso (jr v) (IwahoriOrMaximalLevel V v) 1
  cen : ∀ v (z : (Fv v)ˣ), jr v (Matrix.GeneralLinearGroup.scalar (Fin 2) z) f' = f'
  td : ∀ v t, IsHeckeEigenform₃ f v t → IsHeckeEigenform₃ f' v t

theorem projectionPreservedProperties_of_equivariant {Q : Quat K} {V : Set (TameTaylorWilesSystems.Pl K)} (hV : V.Finite) {σ : Submodule ℂ (FiniteAdelicGL2 K → ℂ)}
    {p : (FiniteAdelicGL2 K → ℂ) →ₗ[ℂ] (FiniteAdelicGL2 K → ℂ)} {f : FiniteAdelicGL2 K → ℂ} (hDF : IsQuaternionicFormOfLevel Q V f) (hp0 : p f ≠ 0)
    (hp : ∀ f' ∈ FormsOfOpenLevel Q.Γ ℂ, p f' ∈ σ ∧ ∀ g, p (SymplecticTransfer.rt g f') = SymplecticTransfer.rt g (p f')) : ProjectionPreservedProperties V σ f (p f) := by
  have hSF := mem_smoothForms_of_mem_iwahoriOrMaximalLevel hV hDF.1
  have hr := (hp f hSF).2
  have hfix : ∀ g ∈ productLevelSubgroup (IwahoriOrMaximalLevel V), SymplecticTransfer.rt g f = f := fun g hg => funext fun x => hDF.1.2 g hg x
  have descentField1 : ∀ t, SymplecticTransfer.rt (sc t) f = f := fun t => funext fun x => hDF.2 t x
  refine ⟨(hp f hSF).1, hp0, fun v => (IwahoriCharacters.mem_Iso _).2 fun u hu => ?_, fun v z => ?_, fun v t ht ϖ hϖ => ?_⟩
  · change SymplecticTransfer.rt (localToFiniteAdelicGL2 v u) (p f) = (1 : Gv v 2 → ℂ) u • p f
    rw [← hr, hfix _ (localEmbedding_mem_prod_iwahoriOrMaximalLevel hu), Pi.one_apply, one_smul]
  · change SymplecticTransfer.rt (localToFiniteAdelicGL2 v _) (p f) = p f
    rw [localEmbedding_scalar₂, ← hr, descentField1]
  · have : Finite (Kx v 2 ⧸ cap (Kx v 2) (Kx v 2) (diagonalPowerOnSet ϖ (firstS 2 1))) := (TameTaylorWilesSystems.finIdx K v 2 _ _ _).1
    rw [← projection_hecke_comm p hr, ht ϖ hϖ, map_smul]

theorem one_case (hc : T.Cnt) {Q : Quat K} {σ : Submodule ℂ (FiniteAdelicGL2 K → ℂ)} (hσ : Const Q.Γ σ) {μ : AutomorphicRepresentationsGL.Hecke K}
    (hμ : σ = Submodule.span ℂ {QuaternionJacquetLanglands.chD μ}) {V : Set (TameTaylorWilesSystems.Pl K)} {f f' : FiniteAdelicGL2 K → ℂ} (F : ProjectionPreservedProperties V σ f f')
    {v : TameTaylorWilesSystems.Pl K} (hv : v ∉ V) {t : ℂ} (ht : IsHeckeEigenform₃ f' v t) :
    t ^ 2 = ((Ideal.absNorm v.asIdeal : ℂ) + 1) ^ 2 := by
  obtain ⟨ϖ, hϖ⟩ := IntegralEigenvalues₂.exists_unif v
  have hK : f' ∈ Iso (jr v) (Kx v 2) 1 := by
    have := F.fix v
    rwa [IwahoriOrMaximalLevel, if_neg hv] at this
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 (hμ ▸ F.mem)
  obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.1 (hμ ▸ hσ.2.2.1 (localToFiniteAdelicGL2 v (diagonalPowerOnSet ϖ (firstS 2 1))) f' F.mem)
  have ha0 : a ≠ 0 := fun e => F.ne (by rw [← ha, e, zero_smul])
  have hcc : jr v (diagonalPowerOnSet ϖ (firstS 2 1)) f' = (b / a) • f' := by
    change SymplecticTransfer.rt _ f' = _
    rw [← hb, ← ha, smul_smul, div_mul_cancel₀ _ ha0]
  have hsq := eig_sq (jr v) F.ne hK ϖ hcc (F.cen v ϖ)
  have : Finite (Kx v 2 ⧸ cap (Kx v 2) (Kx v 2) (diagonalPowerOnSet ϖ (firstS 2 1))) := (TameTaylorWilesSystems.finIdx K v 2 _ _ _).1
  have e := hecke_eig₂ (jr v) (Kx v 2) _ hK hcc
  rw [ht ϖ hϖ, (hc K v ϖ hϖ).1] at e
  rw [smul_left_injective ℂ F.ne e]
  push_cast
  rw [mul_pow, hsq, mul_one]

theorem loc_data (h2 : T.LocalIsotypicFunctionSpaces) {Q : Quat K} (hS : Soft Q) {σ : Submodule ℂ (FiniteAdelicGL2 K → ℂ)} (hσ : Const Q.Γ σ)
    {π : Cusp K (Fin 2)} (hπ : QuaternionJacquetLanglands.IsJacquetLanglandsTransfer σ π) {V : Set (TameTaylorWilesSystems.Pl K)} {f f' : FiniteAdelicGL2 K → ℂ} (F : ProjectionPreservedProperties V σ f f') (v : TameTaylorWilesSystems.Pl K) :
    (v ∉ V → (π.loc v).Sph ∧ (AutomorphicTensorProduct.sat (π.loc v)).card = 2 ∧ (AutomorphicTensorProduct.sat (π.loc v)).prod = 1 ∧
      ∀ t, IsHeckeEigenform₃ f' v t → t = ((√(Ideal.absNorm v.asIdeal) : ℝ) : ℂ) * (AutomorphicTensorProduct.sat (π.loc v)).sum) ∧
    (v ∈ V → AutomorphicRepresentationsGL.Fixes (π.loc v) (AutomorphicRepresentationsGL.Iw v 2)) := by
  obtain ⟨-, -, hSph, hFix, hD⟩ := h2 K v (FiniteAdelicGL2 K) (localToFiniteAdelicGL2 v) (jr v) σ (π.loc v) (fun _ _ => rfl) (hπ.2 v).1
    (hS.isotypic₂ σ v _ hσ (hπ.2 v))
  have ne : ∀ J : Subgroup (Gv v 2), f' ∈ Iso (jr v) J 1 → σ ⊓ Iso (jr v) J 1 ≠ ⊥ := fun J h e =>
    F.ne ((Submodule.mem_bot ℂ).1 (e ▸ Submodule.mem_inf.2 ⟨F.mem, h⟩))
  refine ⟨fun hv => ?_, fun hv => hFix (ne _ ?_)⟩
  · have hK : f' ∈ Iso (jr v) (Kx v 2) 1 := by
      have := F.fix v
      rwa [IwahoriOrMaximalLevel, if_neg hv] at this
    have hs := hSph (ne _ hK)
    obtain ⟨hc, hd⟩ := hD hs
    obtain ⟨ϖ, hϖ⟩ := IntegralEigenvalues₂.exists_unif v
    obtain ⟨e1, e2⟩ := hd ϖ hϖ f' (Submodule.mem_inf.2 ⟨F.mem, hK⟩)
    refine ⟨hs, hc, ?_, fun t ht => smul_left_injective ℂ F.ne ((ht ϖ hϖ).symm.trans e1)⟩
    rw [diagonalPowerOnSet_univ₂, F.cen] at e2
    exact smul_left_injective ℂ F.ne (by simpa using e2.symm)
  · have := F.fix v
    rwa [IwahoriOrMaximalLevel, if_pos hv] at this

end ScalarLocalData

theorem d2 (h2 : T.LocalIsotypicFunctionSpaces) (hc : T.Cnt) : T.D2 := by
  intro _ hCC hGJ hOne K _ Q U f hTR hrk hS hfin hU hf0 hDF
  obtain ⟨σ, hσ, p, hp0, hp⟩ := hS.proj f (ScalarLocalData.mem_smoothForms_of_mem_iwahoriOrMaximalLevel hfin hDF.1) hf0
  have F := ScalarLocalData.projectionPreservedProperties_of_equivariant hfin hDF hp0 hp
  have nv : ∀ {P : Ideal Zb} (hP : P.IsMaximal), P ∉ U → TotallyRealModularity.pl K P hP ∉ PlacesUnder K U := fun hP h => ScalarLocalData.place_not_mem_placesUnder hU hP h
  have := hTR.2
  by_cases hO : QuaternionJacquetLanglands.FactorsThroughDet σ
  · right
    intro P hP t hPU ht
    obtain ⟨μ, -, hμ⟩ := ((hOne K Q).2.2 σ hσ).1 hO
    rw [← PolarisedDeformation.ka.absNorm_pt P hP]
    exact ScalarLocalData.one_case hc hσ hμ F (nv hP hPU) (F.td _ t ht)
  · left
    obtain ⟨π, hπ⟩ := hGJ K Q hrk σ hσ hO
    have L := fun v => ScalarLocalData.loc_data h2 hS hσ hπ F v
    refine ⟨π, ⟨⟨hπ.1, hCC K 2 π two_pos hπ.1.1 ?_⟩, fun P hP hPU => ⟨hP, ((L _).1 (nv hP hPU)).1⟩,
      fun P hPU => ⟨(hU P hPU).1, (L _).2 ⟨P, hPU, UnitaryFormTowers.liesOver_place₂ _⟩⟩⟩, fun P hP t hPU ht => ?_⟩
    · refine Filter.eventually_cofinite.2 (hfin.subset fun v hv => ?_)
      by_contra h
      exact hv ((L v).1 h).2.2.1
    · obtain ⟨-, h1, h3, h4⟩ := (L _).1 (nv hP hPU)
      have e := h4 t (F.td _ t ht)
      rw [show Ideal.absNorm (TotallyRealModularity.pl K P hP).asIdeal = GaloisComparison.qq K P from PolarisedDeformation.ka.absNorm_pt P hP] at e
      exact ScalarLocalData.pol h1 h3 (by rw [← Complex.ofReal_pow, Real.sq_sqrt (Nat.cast_nonneg _)]; simp) e

end RankTwoModularityLifting
end
end
