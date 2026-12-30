import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AnnihilatingDirectionStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.DualClassStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.PairingFamilies.Divisors.IntegralSeries

noncomputable section
namespace ProPGrothendieck.SO.U
open ProPGrothendieck.IR ProPGrothendieck.VirtuallySolubleAction ProPGrothendieck.SO.C MvPowerSeries Module Submodule Multiplicative
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open MulAut (conj)
open scoped MvPowerSeries.WithPiTopology PowerSeries.WithPiTopology Classical
variable {p : ℕ} [Fact p.Prime] {Y : SurfaceActionWeightCriterion.ClosedProPSurfaceGroup p} {U F : Subgroup Y.Q} {h : ℕ} {x : Fin h ⊕ Fin h → U} {χ χ' : U →* SurfacePowerSeriesRing p h} {y : U}
variable (u : IsUniversalSurfaceCharacter x χ)
include u
theorem g2_d {l : U →* Multiplicative ℤ_[p]} (c : Continuous l) : ∃ d : SurfacePowerSeriesRing p h →+ SurfacePowerSeriesRing p h, Continuous d ∧ (∀ g, dvD g (fun i => (l (x i)).toAdd) = d g) ∧ (∀ a b, d (a * b) = d a * b + a * d b) ∧ (∀ a, d (C a) = 0) ∧ ∀ s, d (χ s) = C (l s).toAdd * χ s := by
  obtain ⟨τ, t⟩ := exists_isTranslationAlong fun i => (l (x i)).toAdd
  let d := (PowerSeries.coeff 1).toAddMonoidHom.comp τ.toAddMonoidHom
  have cd : Continuous d := (PowerSeries.WithPiTopology.continuous_coeff _ 1).comp t.1
  have lb : ∀ a b, d (a * b) = d a * b + a * d b := fun a b => by simp [d, PowerSeries.coeff_one_mul, constantCoeff_translation t, mul_comm]
  have d0 : ∀ a, d (C a) = 0 := fun a => by simp [d, t.2.1]
  refine ⟨d, cd, fun g => .symm (by simpa [d, constantCoeff_translation t, ← PowerSeries.coeff_zero_eq_constantCoeff_apply (PowerSeries.derivative (R := _) _), PowerSeries.coeff_derivative] using congrArg PowerSeries.constantCoeff (one_add_X_mul_derivative_translation t g)), lb, d0,
    mem_closed_subgroup_of_generators_mem₄ (ub_of_uv (proP_surfaceGroup Y) u) ⟨⟨⟨{s | d (χ s) = C (l s).toAdd * χ s}, fun a b => by rw [Set.mem_ofPred, map_mul, lb, a, b, map_mul, toAdd_mul, map_add]; ring⟩, by simpa using d0 1⟩, fun {s} a => ?_⟩
      (isClosed_eq (cd.comp u.2.2.1) ((WithPiTopology.continuous_C.comp (continuous_toAdd.comp c)).mul u.2.2.1)) fun i => show PowerSeries.coeff 1 (τ _) = _ by simp [u.2.2.2, t.2.2, dvB, smul_eq_C_mul, mul_comm, -map_add]⟩
  have := lb (χ s) (χ s⁻¹)
  have e : χ s * χ s⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
  rw [e, show d 1 = 0 from d0 1, a] at this
  rw [Set.mem_ofPred, map_inv l, toAdd_inv, map_neg]
  linear_combination -χ s⁻¹ * this - (d (χ s⁻¹) + C (l s).toAdd * χ s⁻¹) * e
omit u
set_option maxHeartbeats 400000 in
theorem g2_of (kp : PrimitivesFromValuesAndPairing) (ks : SaturatedFamilies₂) (k0 : K0) (e4 : E4) (df : ExistsDualClass) (on : PrimitiveForms) : G2 := by
  intro p _ Y G a1 a2 a3 a4 U₀ lo xz U le o F v S po y l m dz
  obtain ⟨I, pa, df⟩ := df p Y G a1 a2 a3 a4
  obtain ⟨h, x, χ, u⟩ := u_as' universalStatement_holds Y U o
  have ub := ub_of_uv (proP_surfaceGroup Y) u
  have := ub.1
  have : IsDomain (SurfacePowerSeriesRing p h) := NoZeroDivisors.to_isDomain _
  have ct : ∀ ψ ∈ S, Continuous ψ := fun ψ w => let ⟨_, _, e⟩ := po.1.1; (e.le w).1
  by_cases n : χ y = 1
  · obtain ⟨E, hE⟩ := exists_evaluation_universalCharacter ub
    exact .inl fun ψ w => by rw [← (hE ψ (ct ψ w)).2, n, map_one]
  by_cases l1 : l = 1
  · exact .inr fun s _ k ψ w => by rwa [show s = 1 from MonoidHom.ext fun z => k (DFunLike.congr_fun l1 z), mul_one]
  obtain ⟨c, hc⟩ := (isPairingDual_iff pa o y.2 l).1 dz
  obtain ⟨μ, a, cμ, a0, ha, on⟩ := on p Y U l o ((continuous_const.mul ((u_ho pa o y.2).1.comp continuous_subtype_val)).congr fun z => (hc z).symm) l1
  obtain ⟨d, cd, d1, d2, d3, d4⟩ := g2_d u cμ
  obtain ⟨D, D1, -, D3, D4⟩ := df F U h y v o m
  replace D1 : ∀ g, D g 1 = C (c⁻¹.1 * a * (μ g).toAdd) := fun g => by rw [mul_assoc, ← ha, hc, c.inv_mul_cancel_left, ← D1 U le_rfl o y.2 g g.2]; exact congrArg _ (funext fun s => (if_pos s.2).symm)
  obtain ⟨e, χ', ce, he, ie, k, c', z, Φ, -, -, -, w1, w2⟩ := exists_smul_mem_boundariesOnSubmodule_sup u kp ks m n (k0 p Y F U o).1 (holdsOffThinSubset_mono ((e4 p Y G a1 a2 a3 a4 U₀ lo xz U le o).2 F v) fun _ _ _ => And.left)
  replace k : ∀ s, χ' s * χ s = 1 := DFunLike.congr_fun k
  obtain ⟨η, hη⟩ : ∃ η, η = C (c⁻¹.1 * a) * (χ y - 1) := ⟨_, rfl⟩
  obtain ⟨N, hN⟩ : ∃ N : (U → SurfacePowerSeriesRing p h) →+ U → SurfacePowerSeriesRing p h, ∀ φ g, N φ g = η * d (φ g) - D g fun s => φ (s * y * s⁻¹ * g) - φ g := ⟨.mk' (fun φ g => η * d (φ g) - D g fun s => φ (s * y * s⁻¹ * g) - φ g) fun φ φ' => funext fun g => by
    simp only [Pi.add_apply, map_add, mul_add, add_sub_add_comm]; rw [← add_sub_add_comm, ← map_add (D g)]; rfl, fun _ _ => rfl⟩
  have iv : ∀ s, s * y * y * (s * y)⁻¹ = s * y * s⁻¹ := fun s => by group
  have n1 : ∀ φ, Continuous φ → Continuous (N φ) := fun φ q => ((continuous_const.mul (cd.comp q)).sub (D3 (fun g s => φ (s * y * s⁻¹ * g) - φ g) (by fun_prop) fun g s => by rw [iv])).congr fun g => (hN φ g).symm
  have n2 : ∀ (r : SurfacePowerSeriesRing p h) φ, N (r • φ) = (η * d r) • φ + r • N φ := fun r φ => funext fun g => by
    simp only [hN, Pi.add_apply, Pi.smul_apply, smul_eq_mul, d2, ← mul_sub]
    rw [show (D g fun s => r * (φ (s * y * s⁻¹ * g) - φ g)) = r * D g fun s => φ (s * y * s⁻¹ * g) - φ g from (D g).map_smul r _]; ring
  have n3 : N 1 = 0 := funext fun g => by simp [hN, show d 1 = 0 from d3 1, ← Pi.zero_def]
  have n4 : N χ = 0 := funext fun g => by
    rw [hN, d4, show (fun s => χ (s * y * s⁻¹ * g) - χ g) = ((χ y - 1) * χ g) • 1 from funext fun s => by
      have : χ s * χ s⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
      simp only [map_mul, Pi.smul_apply, Pi.one_apply, smul_eq_mul]; linear_combination χ y * χ g * this, map_smul, D1, hη, map_mul C (_ * a), smul_eq_mul, Pi.zero_apply]
    ring
  have n5 : ∀ φ, Continuous φ → ∀ s t, N φ (s * t) = N (φ ∘ (· * t)) s + N (φ ∘ (s * ·)) t - η * d (φ (s * t)) := fun φ q s t => by
    simp only [hN, Function.comp_apply]
    rw [(D4 (fun r => φ (r * y * r⁻¹ * (s * t)) - φ (s * t)) (by fun_prop) (fun r => by rw [iv]) s).1 t]
    simp only [Function.comp_def, mul_assoc, mul_inv_rev, inv_mul_cancel_left]; ring
  have n6 : ∀ b f g : U → SurfacePowerSeriesRing p h, Continuous b → ∀ r r' : ℕ, (∀ s t, b (s * t) = r • b s + r' • b t + f s * g t) → ∀ s t, N b (s * t) = r • N b s + r' • N b t + N f s * g t + f s * N g t := fun b f g q r r' w s t => by
    rw [n5 b q, show b ∘ (· * t) = r • b + (r' • b t) • 1 + g t • f from funext fun s => by simp [w, mul_comm], show b ∘ (s * ·) = (r • b s) • 1 + r' • b + f s • g from funext fun s => by simp [w], w]
    simp only [map_add, map_nsmul, n2, n3, d2, Pi.add_apply, Pi.smul_apply, Pi.one_apply, Pi.zero_apply, smul_eq_mul]
    simp only [nsmul_eq_mul]; ring
  have nz : ∀ c ∈ ContinuousTwistedCocycles χ, N c ∈ ContinuousTwistedCocycles χ := fun c q => mem_Zc_iff_continuous_cocycle.2 ⟨n1 c (mem_Zc_iff_continuous_cocycle.1 q).1, by simpa [n4] using n6 c χ c (mem_Zc_iff_continuous_cocycle.1 q).1 1 0 (by simpa using (mem_Zc_iff_continuous_cocycle.1 q).2)⟩
  have ny : ∀ φ, Continuous φ → φ ∈ LinearMap.ker (divisorLinearMap (F.subgroupOf U) y χ) → N φ ∈ LinearMap.ker (divisorLinearMap (F.subgroupOf U) y χ) := fun φ q w => by
    replace w := g2_t.1 w
    have t0 : ∀ f ∈ F.subgroupOf U, ((χ y - 1) • φ - φ y • (⇑χ - 1)) f = 0 := fun f b => sub_eq_zero.2 ((w f b).trans (mul_comm _ _))
    have t : ∀ f ∈ F.subgroupOf U, N ((χ y - 1) • φ - φ y • (⇑χ - 1)) f = 0 := fun f b => by
      have := u.2.2.1
      rw [hN, t0 f b, map_zero, (D4 _ (by fun_prop) (fun r => by rw [iv]) f).2 b fun s i => by rw [t0 _ (mul_mem (mul_mem (mul_mem i m) (inv_mem i)) b), sub_zero], mul_zero, sub_zero]
    simp only [map_sub N, n2, n3, n4, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.one_apply, Pi.zero_apply, smul_eq_mul] at t
    exact g2_t.2 fun f b => mul_left_cancel₀ (sub_ne_zero.2 n) (by linear_combination (χ y - 1) * t f b - (χ f - 1) * t y m - η * d (χ y - 1) * w f b)
  have nm : ∀ c ∈ boundariesOrthogonal (F.subgroupOf U) y χ χ', N c ∈ boundariesOrthogonal (F.subgroupOf U) y χ χ' := fun c q => ⟨nz c q.1, fun s w => by
    obtain ⟨s1, s2⟩ := mem_Zc_iff_continuous_cocycle.1 w.1
    have cu := s1.mul u.2.2.1
    have t := n6 (s * χ) (s * χ) χ cu 0 1 fun r t => by simp only [Pi.mul_apply, s2, map_mul, zero_smul, one_smul]; linear_combination s t * χ t * k r
    have t' := g2_t.1 (ny (s * χ) cu (g2_t.2 fun f b => by simp only [Pi.mul_apply]; linear_combination -χ f * χ y * g2_t.1 w.2 f b + χ f * s f * k y - χ y * s y * k f))
    obtain ⟨b, b1, b2⟩ := q.2 s w
    obtain ⟨b', b3, b4⟩ := q.2 (N (s * χ) * χ') ⟨mem_Zc_iff_continuous_cocycle.2 ⟨(n1 _ cu).mul c', fun r j => by
      simp only [Pi.mul_apply, t, n4, map_mul, zero_smul, one_smul, Pi.zero_apply]; linear_combination N (s * χ) r * χ' r * k j⟩, g2_t.2 fun f b => by
        simp only [Pi.mul_apply]; linear_combination -χ' f * χ' y * t' f b + χ' f * N (s * χ) f * k y - χ' y * N (s * χ) y * k f⟩
    exact ⟨N b - b', (n1 b b1).sub b3, fun r j => by
      simp only [Pi.sub_apply, Pi.mul_apply, n6 b (s * χ) c b1 1 1 (by simpa using b2), b4, one_smul]; linear_combination -N (s * χ) r * c j * k r⟩⟩
  obtain ⟨a', q0, q1⟩ := w2 _ inf_le_left w1
  refine (divisor_mul_comp_mem_of_subset_zeros ub ce he cμ (η := η) (A := {a | ∀ c ∈ ContinuousTwistedCocycles χ, a • c ∈ boundariesOnSubmodule (F.subgroupOf U) y χ ⊔ boundariesOrthogonal (F.subgroupOf U) y χ χ'}) (fun g w c q => ?_) ⟨a', q1, (map_ne_zero_iff _ ie).2 q0⟩ po.1 (z S po)).imp (fun w ψ q => ?_)
    fun w s cs q => let ⟨κ, b, e⟩ := on s cs q; e ▸ w κ b
  · obtain ⟨s, s1, t, t1, b⟩ := mem_sup.1 (w c q)
    rw [d1, ← sub_eq_iff_eq_add.2 (n2 g c), ← b, map_add]
    exact sub_mem (add_mem_sup ⟨nz s s1.1, ny s (mem_Zc_iff_continuous_cocycle.1 s1.1).1 s1.2⟩ (nm t t1)) (w _ (nz c q))
  have := w ⟨ψ, ct ψ q⟩ q
  rw [hη, map_mul, map_mul, show vl _ (e (C _)) = _ from continuous_ringHom_apply_C (e := (vl _).comp e) ((continuous_boundedFunctionRing_value _).comp ce) _, map_sub, show e (χ y) = _ from DFunLike.congr_fun he y, map_one, map_sub, map_one] at this
  exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left ((map_ne_zero_iff _ zC_injective).2 (mul_ne_zero c⁻¹.ne_zero a0)))
end ProPGrothendieck.SO.U
