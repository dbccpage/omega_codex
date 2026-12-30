import Gln.AnabelianGeometry.TeichmullerForms.Hecke.Blocks
import Gln.AnabelianGeometry.TeichmullerForms.Siegel.Basic
import Gln.AnabelianGeometry.TeichmullerForms.Siegel.Theta.Metric

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Hecke
open SiegelZilberPink Filter Topology Matrix
open Siegel (HasPeriod IsSimilitude)

variable {p : ℕ} [Fact p.Prime] {g : ℕ}

variable (p) in
structure ThetaInputs : Prop where
  transformation : ∀ n, Siegel.Transformation p (Fin n)
  uniqueness : ∀ n, Siegel.Uniqueness p (Fin n)
  immersion : ∀ n, Siegel.Immersion p (Fin n)
  continuity : ∀ n, Siegel.Continuity p (Fin n)

namespace Markings
variable {u u' : Mat g ℤ_[p]} {n : ℕ}

def reduce (n : ℕ) : Mat g ℤ_[p] →+* Mat g (ZMod (p ^ n)) := (PadicInt.toZModPow n).mapMatrix

theorem reduce_eq_iff : reduce n u = reduce n u' ↔ ∀ i j, (p : ℤ_[p]) ^ n ∣ (u - u') i j := by
  simp only [← Ideal.mem_span_singleton, ← PadicInt.ker_toZModPow, Matrix.sub_apply, RingHom.sub_mem_ker_iff]
  exact Matrix.ext_iff.symm

theorem reduce_eq_iff_dist : reduce n u = reduce n u' ↔ ∀ i j, dist (u i j) (u' i j) ≤ (p : ℝ)⁻¹ ^ n := by
  simp [reduce_eq_iff, ← Ideal.mem_span_singleton, ← PadicInt.norm_le_pow_iff_mem_span_pow, dist_eq_norm]

theorem reduce_two (h : reduce (n + 2) u = reduce (n + 2) u') : reduce 2 u = reduce 2 u' :=
  reduce_eq_iff.2 fun i j => (pow_dvd_pow _ (by omega)).trans (reduce_eq_iff.1 h i j)

theorem eventually_reduce_eq (n : ℕ) (u : Mat g ℤ_[p]) : ∀ᶠ u' in 𝓝 u, reduce n u' = reduce n u := by
  have := (Fact.out : p.Prime).pos
  simp only [reduce_eq_iff_dist, eventually_all]
  exact fun i j => (continuous_id.matrix_elem i j).tendsto u (Metric.closedBall_mem_nhds _ (by positivity))

theorem tendsto_of_reduce {v : ℕ → Mat g ℤ_[p]} (h : ∀ n, reduce (n + 2) (v n) = reduce (n + 2) u) :
    Tendsto v atTop (𝓝 u) :=
  tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => tendsto_iff_dist_tendsto_zero.2 <|
    squeeze_zero (fun _ => dist_nonneg) (fun n => reduce_eq_iff_dist.1 (h n) i j) <|
      (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (p : ℝ)⁻¹) (by positivity)
        (inv_lt_one_of_one_lt₀ (mod_cast (Fact.out : p.Prime).one_lt))).comp (tendsto_add_atTop_nat 2)

theorem exists_one_add_smul_pow (c : ℤ_[p]) (N : Mat g ℤ_[p]) (m : ℕ) :
    ∃ R : Mat g ℤ_[p], (1 + c • N) ^ m = 1 + c • ((m : ℤ_[p]) • N + c • R) := by
  induction m with
  | zero => exact ⟨0, by simp⟩
  | succ m ih =>
    obtain ⟨R, e⟩ := ih
    refine ⟨R + (m : ℤ_[p]) • (N * N) + c • (R * N), ?_⟩
    simp only [pow_succ, e, mul_add, add_mul, one_mul, mul_one, Matrix.smul_mul, Matrix.mul_smul, Nat.cast_succ]
    module

theorem eq_one_of_pow_prime {ℓ : ℕ} (hℓ : ℓ.Prime) (h : u ^ ℓ = 1) (hu : reduce 2 u = 1) : u = 1 := by
  have hp : (p : ℤ_[p]) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  obtain ⟨d, hd⟩ : (ℓ : ℤ_[p]) ∣ p := by
    rcases eq_or_ne p ℓ with rfl | hne
    · rfl
    · exact (PadicInt.isUnit_iff.2 (PadicInt.norm_natCast_eq_one_iff.2 ((Nat.coprime_primes Fact.out hℓ).2 hne))).dvd
  refine tendsto_nhds_unique tendsto_const_nhds (tendsto_of_reduce fun n => ?_)
  induction n with
  | zero => exact hu.trans (map_one _).symm
  | succ n ih =>
    choose N hN using reduce_eq_iff.1 ih
    obtain ⟨R, e⟩ := exists_one_add_smul_pow (p ^ (n + 2)) (.of N) ℓ
    rw [← show u - 1 = (p : ℤ_[p]) ^ (n + 2) • Matrix.of N from Matrix.ext hN, add_sub_cancel, h, left_eq_add] at e
    refine reduce_eq_iff.2 fun i j => ⟨-(d * p ^ n * R i j), mul_left_cancel₀ hp ?_⟩
    have e : (p : ℤ_[p]) ^ (n + 2) * (ℓ * N i j + p ^ (n + 2) * R i j) = 0 := congr($e i j)
    linear_combination p * hN i j + d * e + p ^ (n + 2) * N i j * hd

theorem eq_one_of_isOfFinOrder (h : IsOfFinOrder u) (hu : reduce 2 u = 1) : u = 1 := by
  obtain ⟨m, hm, e⟩ := h.exists_pow_eq_one
  induction m using induction_on_primes with
  | zero => simp at hm
  | one => simpa using e
  | prime_mul ℓ m hℓ ih =>
    exact ih (Nat.pos_of_mul_pos_left hm) (eq_one_of_pow_prime hℓ (by rwa [← pow_mul']) (by simp [hu]))

variable (p) in
def toPadic : Sp g →* Mat g ℤ_[p] := (Int.castRingHom ℤ_[p]).mapMatrix.toMonoidHom.comp (Submonoid.subtype _)

theorem act_toPadic (γ : Sp g) (y : SymplecticIndex g → ℚ_[p]) : Siegel.act (toPadic p γ) y = γ.1.map (↑) *ᵥ y := rfl

theorem eq_one_of_act_eq {γ : Sp g} {τ : Pt g} (hτ : τ ∈ siegel g) (h : act γ.1 τ = τ)
    (hγ : reduce 2 (toPadic p γ) = 1) : γ = 1 :=
  Subtype.ext <| Matrix.map_injective (Int.cast_injective (α := ℤ_[p])) <|
    (eq_one_of_isOfFinOrder ((toPadic p).isOfFinOrder (isOfFinOrder_of_act_eq hτ h)) hγ).trans (toPadic p).map_one.symm

variable (g) in
def thetaGroup : Subgroup (Sp g) where
  carrier := {γ | IsSimilitude 1 γ.1}
  one_mem' := IsSimilitude.one
  mul_mem' h h' := IsSimilitude.mul h h'
  inv_mem' {γ} h := by simpa [SymplecticGroup.coe_inv'] using IsSimilitude.inv h

variable {ψ : ℚ_[p] → ℂ} {ϑ : (SymplecticIndex g → ℚ_[p]) → ℂ} {τ τ' : Pt g}

theorem isUnit_of_hasPeriod (h : HasPeriod ψ ϑ τ u) : IsUnit u := h.marking.elim fun _ h => h.1.isUnit

theorem act_surjective (h : IsUnit u) : Function.Surjective (Siegel.act u) :=
  mulVec_surjective_iff_isUnit.2 (h.map (PadicInt.Coe.ringHom (p := p)).mapMatrix)

theorem hasPeriod_comp (h : HasPeriod ψ ϑ τ u) (hu : IsSimilitude 1 u') :
    HasPeriod ψ (fun y => ϑ (Siegel.act u' y)) τ (u * u') :=
  ⟨h.mem, h.marking.imp fun ν hν => ⟨by simpa using hν.1.mul hu, hν.2⟩,
    h.eq.imp fun κ e y => by rw [e, Siegel.Theta.act_mul]⟩

theorem hasPeriod_act (H : ThetaInputs p) (h : HasPeriod ψ ϑ τ u) {γ : Sp g} (hγ : γ ∈ thetaGroup g) :
    HasPeriod ψ ϑ (act γ.1 τ) (toPadic p γ * u) := by
  obtain ⟨hm, c, hc, -, -, e⟩ := H.transformation g γ.1 hγ τ h.mem
  obtain ⟨κ, hκ⟩ := h.eq
  refine ⟨hm, h.marking.imp fun ν hν => ⟨?_, hν.2⟩, κ / c, fun y => ?_⟩
  · have := (IsSimilitude.map (Int.castRingHom ℤ_[p]) hγ).mul hν.1
    rwa [map_one, one_mul] at this
  · rw [Siegel.Theta.act_mul, act_toPadic, show act γ.1 τ = Siegel.moebius γ.1 τ from rfl, e, hκ]
    field_simp

theorem exists_act_of_hasPeriod (H : ThetaInputs p) (h₀ : ϑ ≠ 0) (h : HasPeriod ψ ϑ τ u)
    (h' : HasPeriod ψ ϑ τ' u') : ∃ γ ∈ thetaGroup g, τ' = act γ.1 τ ∧ u' = toPadic p γ * u := by
  have hu := isUnit_of_hasPeriod h
  obtain ⟨w, rfl⟩ : ∃ w, u' = w * u := ⟨u' * ↑hu.unit⁻¹, by rw [mul_assoc, hu.val_inv_mul, mul_one]⟩
  have hw := ((hu.unit.isUnit_mul_units w).1 (isUnit_of_hasPeriod h')).map (PadicInt.Coe.ringHom (p := p)).mapMatrix
  obtain ⟨κ, e⟩ := h.eq
  obtain ⟨κ', e'⟩ := h'.eq
  have hκ : κ' ≠ 0 := fun h => h₀ (funext fun y => by simp [e', h])
  obtain ⟨γ, hγ, e₁, e₂⟩ := H.uniqueness g τ h.mem τ' h'.mem _ (κ / κ') ((isUnit_iff_isUnit_det _).1 hw).ne_zero
    ((act_surjective hu).forall.2 fun y => by
      rw [div_mul_eq_mul_div, ← e, e', Siegel.Theta.act_mul, mul_div_cancel_left₀ _ hκ]
      rfl)
  exact ⟨⟨γ, Siegel.Theta.mem_symplecticGroup hγ⟩, hγ, e₂,
    congrArg (· * u) (Matrix.ext fun i j => Subtype.ext congr($e₁ i j))⟩

theorem exists_open_unique (H : ThetaInputs p) {τ₀ : Pt g} (h₀ : τ₀ ∈ siegel g) :
    ∃ V, IsOpen V ∧ τ₀ ∈ V ∧ ∀ τ ∈ V, ∀ τ' ∈ V, ∀ ψ ϑ (u u' : Mat g ℤ_[p]), ϑ ≠ 0 → HasPeriod ψ ϑ τ u →
      HasPeriod ψ ϑ τ' u' → reduce 2 u' = reduce 2 u → τ' = τ ∧ u' = u := by
  obtain ⟨V, hV, hV₀, hs⟩ := exists_nhds_square (eventually_act_eq h₀ h₀)
  refine ⟨V, hV, hV₀, fun τ hτ τ' hτ' ψ ϑ u u' hϑ h h' e => ?_⟩
  obtain ⟨γ, -, rfl, rfl⟩ := exists_act_of_hasPeriod H hϑ h h'
  rw [map_mul, ((isUnit_of_hasPeriod h).map (reduce 2)).mul_eq_right] at e
  obtain rfl := eq_one_of_act_eq h₀ (hs (Set.mk_mem_prod hτ hτ') h.mem γ rfl) e
  exact ⟨act_one τ, by simp⟩

end Markings
end MainClauses.AnabelianReciprocity.Forms.Hecke
