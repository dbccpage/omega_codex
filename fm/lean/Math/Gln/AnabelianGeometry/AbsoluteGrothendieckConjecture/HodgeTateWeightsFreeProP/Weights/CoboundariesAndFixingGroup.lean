import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.Weights.RestrictionIsomorphism
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorRankOne.GammaModules.Action

namespace AbsoluteGrothendieck.FreeProPHodgeTateWeights.CrossedHomWeights

open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt

noncomputable section

variable {p : ℕ} [Fact p.Prime]

theorem B_of_crossed {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
    [CompactSpace F] {V U : Subgroup F} (hV : IsOpen (V : Set F))
    (hU : IsOpen (U : Set F)) (ψ : V →* ℂ_[p]ˣ) (φ : V → ℂ_[p])
    (hφ : ∀ v w, φ (v * w) = φ v + (ψ v : ℂ_[p]) * φ w)
    (h0 : ∀ v : V, (v : F) ∈ U → φ v = 0) : φ ∈ coboundarySubmodule p V ψ := by
  classical
  have : CompactSpace V :=
    isCompact_iff_compactSpace.mp (Subgroup.isClosed_of_isOpen V hV).isCompact
  have hNo : IsOpen ((U.subgroupOf V : Subgroup V) : Set V) := hU.preimage continuous_subtype_val
  have : Finite (V ⧸ U.subgroupOf V) := Subgroup.quotient_finite_of_isOpen _ hNo
  let _ : Fintype (V ⧸ U.subgroupOf V) := Fintype.ofFinite _
  obtain ⟨c, hc⟩ := crossedHom_coboundary_of_vanish_finiteIndex (U.subgroupOf V) ψ φ hφ
    (fun n hn => h0 n (Subgroup.mem_subgroupOf.mp hn))
  exact Submodule.mem_span_singleton.mpr ⟨c, funext fun v => by simp [hc v]⟩

variable (p)

def cyclotomicCongruenceSubgroupSucc (n : ℕ) : Subgroup (padicInertiaSubgroup p) where
  carrier := {σ | (p : ℤ_[p]) ^ (n + 1) ∣ ((inertiaCyclotomicChar p σ : ℤ_[p]ˣ) : ℤ_[p]) - 1}
  mul_mem' := by
    intro a b ha hb
    simp only [Set.mem_ofPred_eq, map_mul, Units.val_mul] at ha hb ⊢
    have e : ((inertiaCyclotomicChar p a : ℤ_[p]ˣ) : ℤ_[p]) * (inertiaCyclotomicChar p b : ℤ_[p]ˣ) - 1 =
        (((inertiaCyclotomicChar p a : ℤ_[p]ˣ) : ℤ_[p]) - 1) * (inertiaCyclotomicChar p b : ℤ_[p]ˣ) +
          (((inertiaCyclotomicChar p b : ℤ_[p]ˣ) : ℤ_[p]) - 1) := by ring
    rw [e]
    exact (dvd_mul_of_dvd_left ha _).add hb
  one_mem' := by simp
  inv_mem' := by
    intro a ha
    simp only [Set.mem_ofPred_eq, map_inv] at ha ⊢
    have h1 : ((inertiaCyclotomicChar p a : ℤ_[p]ˣ) : ℤ_[p]) * (((inertiaCyclotomicChar p a)⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) = 1 :=
      Units.mul_inv _
    have e : (((inertiaCyclotomicChar p a)⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) - 1 =
        -((((inertiaCyclotomicChar p a : ℤ_[p]ˣ) : ℤ_[p]) - 1) * (((inertiaCyclotomicChar p a)⁻¹ : ℤ_[p]ˣ) : ℤ_[p])) := by
      linear_combination h1
    rw [e]
    exact (dvd_mul_of_dvd_left ha _).neg_right

theorem cyclotomicCongruenceSubgroupSucc_open (n : ℕ) : IsOpen (cyclotomicCongruenceSubgroupSucc p n : Set (padicInertiaSubgroup p)) := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have h := (IsUltrametricDist.isOpen_closedBall (1 : ℤ_[p])
    (zpow_pos hp (-((n + 1 : ℕ) : ℤ))).ne').preimage (inertiaCyclotomicChar_cont (p := p))
  convert h using 1
  ext σ
  exact AbsoluteGrothendieck.SenOperatorRankOne.A.isOneModPow_iff_mem_closedBall p (n + 1) _

theorem cyclotomicCongruenceSubgroupSucc_fix (n : ℕ) (σ : padicInertiaSubgroup p) (hσ : σ ∈ cyclotomicCongruenceSubgroupSucc p n) (ζ : ℂ_[p])
    (hζ : ζ ^ (p ^ n) = 1) : σ • ζ = ζ := by
  have hζ' : ζ ^ (p ^ (n + 1)) = 1 := by rw [pow_succ, pow_mul, hζ, one_pow]
  have hm : PadicInt.toZModPow (n + 1) ((inertiaCyclotomicChar p σ : ℤ_[p]ˣ) : ℤ_[p]) = 1 := by
    have hk : ((inertiaCyclotomicChar p σ : ℤ_[p]ˣ) : ℤ_[p]) - 1 ∈
        RingHom.ker (PadicInt.toZModPow (p := p) (n + 1)) := by
      rw [PadicInt.ker_toZModPow, Ideal.mem_span_singleton]
      exact hσ
    rw [RingHom.mem_ker, map_sub, map_one, sub_eq_zero] at hk
    exact hk
  have : Fact (1 < p ^ (n + 1)) := ⟨Nat.one_lt_pow (Nat.succ_ne_zero n) (Fact.out : p.Prime).one_lt⟩
  rw [inertiaCyclotomicChar_cyc (n + 1) ζ hζ' σ, hm, ZMod.val_one, pow_one]

end

end AbsoluteGrothendieck.FreeProPHodgeTateWeights.CrossedHomWeights
