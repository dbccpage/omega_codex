import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.Towers.KummerCocycle
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.GaussFieldsAbelConverse.TwistedCohomology.CohomologyVanishing
import Gln.AnabelianGeometry.AtEveryPrime.ProPGrothendieckConjecture.SurfaceGroupActions.TraceOneStatements


noncomputable section

namespace ProPGrothendieck.SenTheoryCharts
open NormedSpace IntermediateField Polynomial AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal Filter
open scoped Pointwise Topology

section
variable {p : ℕ} [Fact p.Prime]

private theorem padicGalois_mul_smul₄ (s t : padicAbsGaloisGroup p) (y : ℂ_[p]) : (s * t) • y = s • t • y := mul_smul s t y

private theorem padicGalois_smul_sub (s : padicAbsGaloisGroup p) (x y : ℂ_[p]) : s • (x - y) = s • x - s • y := smul_sub s x y

private theorem padicGalois_smul_mul₃ (s : padicAbsGaloisGroup p) (x y : ℂ_[p]) : s • (x * y) = s • x * s • y := smul_mul' s x y

private theorem padicGalois_smul_neg (s : padicAbsGaloisGroup p) (x : ℂ_[p]) : s • (-x) = -(s • x) := smul_neg s x

private theorem padicGalois_smul_zero₃ (s : padicAbsGaloisGroup p) : s • (0 : ℂ_[p]) = 0 := smul_zero s

theorem tateTwist_cocycle_isCoboundary_atEveryPrime (hp : 2 ≤ p) (R : Subgroup (padicAbsGaloisGroup p)) (hR : IsOpen (R : Set (padicAbsGaloisGroup p))) (k : padicAbsGaloisGroup p → ℂ_[p]) (hc : ContinuousOn k R)
    (co : ∀ s ∈ R, ∀ t ∈ R, k (s * t) = k s + zC p (padicCyclotomicChar s : ℤ_[p]ˣ) * s • k t) :
    ∃ β : ℂ_[p], ∀ s ∈ R, k s + zC p (padicCyclotomicChar s : ℤ_[p]ˣ) * s • β = β := by
  have h3 : 2 ≤ p := by have := (Fact.out : p.Prime).two_le; omega
  have hV : IsOpen (R.comap (padicInertiaSubgroup p).subtype : Set (padicInertiaSubgroup p)) := hR.preimage continuous_subtype_val
  obtain ⟨y, hy⟩ := AbsoluteGrothendieck.GaussFieldAbelConverse.Ch.tate_twist_h1_cp_vanishes_atEveryPrime p (R.comap (padicInertiaSubgroup p).subtype) 1 (fun u => k u) h3 hV one_ne_zero
    (hc.comp continuous_subtype_val.continuousOn fun _ h => h) fun u hu t ht => by rw [zpow_one]; exact co _ hu _ ht
  obtain ⟨γ, hγ, C, -, hC⟩ := AbsoluteGrothendieck.GaussFieldAbelConverse.Ch.tate_bound_twisted_operator_atEveryPrime h3 _ hV (m := 1) one_ne_zero
  let e : padicAbsGaloisGroup p → ℂ_[p] := fun s => k s - (zC p (padicCyclotomicChar s : ℤ_[p]ˣ) * s • y - y)
  have e0 : ∀ u ∈ R, u ∈ padicInertiaSubgroup p → e u = 0 := fun u h h' => sub_eq_zero.2 (by have := hy ⟨u, h'⟩ h; rw [zpow_one] at this; exact this)
  have ec : ∀ s ∈ R, ∀ t ∈ R, e (s * t) = e s + zC p (padicCyclotomicChar s : ℤ_[p]ˣ) * s • e t := fun s hs t ht => by
    simp only [e, co s hs t ht, map_mul, Units.val_mul, padicGalois_smul_sub, padicGalois_smul_mul₃, galois_smul_zC, padicGalois_mul_smul₄]; ring
  refine ⟨-y, fun s hs => ?_⟩
  have inv : ∀ u ∈ R, u ∈ padicInertiaSubgroup p → zC p (padicCyclotomicChar u : ℤ_[p]ˣ) * u • e s = e s := fun u h h' => by
    have m : s⁻¹ * u * s ∈ R := mul_mem (mul_mem (inv_mem hs) h) hs
    have a := ec u h s hs
    have b := ec s hs _ m
    rw [e0 _ m (conj_mem_padicInertiaSubgroup₄ s h'), padicGalois_smul_zero₃, mul_zero, add_zero, mul_assoc, mul_inv_cancel_left, a, e0 u h h', zero_add] at b
    exact b
  have z := hC (e s) fun h hh => by
    have a := inv h hh.1 h.2
    rw [show padicCyclotomicChar h.1 = 1 from hh.2, Units.val_one, map_one, one_mul] at a
    exact a
  have z' : AbsoluteGrothendieck.GaussFieldAbelConverse.Ch.cyclotomicCharZPow₂ 1 γ * γ • e s - e s = 0 := by
    rw [AbsoluteGrothendieck.GaussFieldAbelConverse.Ch.cyclotomicCharZPow₂, zpow_one]; exact sub_eq_zero.2 (inv γ hγ γ.2)
  rw [z', norm_zero, mul_zero, norm_le_zero_iff] at z
  rw [padicGalois_smul_neg]
  linear_combination z

end

theorem kummerCocycle_of_EV_KU_LP_atEveryPrime : PlaceValuesAndConjugacyAtEveryPrime → KummerTowerGroupAtEveryPrime → LaurentPolynomialChartBoundAtEveryPrime → KummerCocyclesCoboundaryAtEveryPrime := by
  intro ev ku _ p _ X hp c V hV
  have v := hV.1
  have p0 : ∀ m, p ^ m ≠ 0 := fun m => pow_ne_zero _ (Fact.out : p.Prime).ne_zero
  have tp : ∀ m, c.τ m ^ p ^ m = c.τ 0 := fun m => by simpa using tau_add_pow_prime_pow_eq_tau c 0 m
  have tm : ∀ m, c.τ m ∈ V := fun m => by
    rw [← V.valuation_le_one_iff, ← pow_le_one_iff (p0 m), ← map_pow, tp, V.valuation_le_one_iff]; exact hV.2.1
  have z0 : ∀ m, X.ev V (c.τ m) ≠ 0 := fun m h => hV.2.2.2 (by rw [← tp m, place_ev_pow v (tm m), h, zero_pow (p0 m)]; rfl)
  let D : Subgroup X.Au := c.G ⊓ MulAction.stabilizer X.Au V
  have km : ∀ s ∈ D, ∀ m, X.res s (X.ev V (c.τ m)) = X.ζ m ^ (PadicInt.toZModPow m (c.κ s)).val * X.ev V (c.τ m) := fun s hs m => by
    rw [← ev_smul_apply_eq_res_ev v s (tm m), show s • V = V from hs.2, ((ku p X hp c).1 s hs.1).1 m, ← map_pow, place_ev_c_mul v _ (tm m)]
  choose! l lD lr using fun σ (h : σ ∈ D.map X.res) => Subgroup.mem_map.1 h
  have kl : ∀ s ∈ D, c.κ (l (X.res s)) = c.κ s := fun s hs => PadicInt.ext_of_toZModPow.1 fun m =>
    toZModPow_eq_of_primitiveRoot_pow_mul_eq (X.ep m).1 (z0 m) (by rw [← km s hs, ← km _ (lD _ ⟨s, hs, rfl⟩), lr _ ⟨s, hs, rfl⟩])
  obtain ⟨U, hU⟩ := ((ev p X hp).1 V v).2.2.2 _ (Set.finite_singleton (c.τ 0))
  have o : IsOpen (D.map X.res : Set (padicAbsGaloisGroup p)) := Subgroup.isOpen_mono (H₁ := U.1) (fun σ h => by
    obtain ⟨s, a, b, e⟩ := hU σ h; exact ⟨s, ⟨a, b⟩, e⟩) U.isOpen
  have ct := kummerCocycle_continuousOn X.ζ _ (fun m => (X.ep m).1) z0 (D.map X.res) (fun σ => c.κ (l σ)) fun σ h m => by rw [← km _ (lD σ h), lr σ h]
  have cz : Continuous (zC p) := (AddMonoidHomClass.isometry_of_norm _ norm_zC₂).continuous
  obtain ⟨β, hβ⟩ := tateTwist_cocycle_isCoboundary_atEveryPrime hp _ o _ (cz.comp_continuousOn ct) (by
    rintro _ ⟨s, hs, rfl⟩ _ ⟨t, ht, rfl⟩
    simp only [Function.comp]
    rw [← map_mul, kl _ (mul_mem hs ht), kl s hs, kl t ht, ((ku p X hp c).1 s hs.1).2.2.2 t ht.1, map_add, map_mul, galois_smul_zC]; rfl)
  refine ⟨β, fun s a b => ?_⟩
  have := hβ _ ⟨s, ⟨a, b⟩, rfl⟩
  simp only [Function.comp] at this
  rw [kl s ⟨a, b⟩] at this
  exact this

end ProPGrothendieck.SenTheoryCharts
