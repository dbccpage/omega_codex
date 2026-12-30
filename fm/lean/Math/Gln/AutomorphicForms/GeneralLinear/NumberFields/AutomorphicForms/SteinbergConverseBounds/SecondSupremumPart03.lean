import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SteinbergConverseBounds.SecondSupremumPart02

noncomputable section
namespace GeneralLinearForms.Steinberg.SecondSupremumBound
open GeneralLinearForms.Arcs NumberField GaussianFoundations.Ideles RamanujanBound.Statement RamanujanBound.Cusp Automorphic.Tate Matrix Topology Grand.Cusp
open MeasureTheory hiding integral
open RamanujanBound.Change hiding act
open Filter hiding ker
open Grand.Edge (Mat power)
open Grand.Jacquet (RealMat realMat cellTest)
open scoped Classical ENNReal ComplexConjugate ContDiff Pointwise
open ActionOperators KernelSupportBounds
variable {E : Type} [Field E] [NumberField E] {r n : ℕ} {S : Finset (Place E)} {o : GA r E →* GA r E}
variable {b : Place E → Fin r → ℝ} {t : ∀ v : Place E, Fin r → Loc v} {d : Place E → E}

def AuxiliaryPlaceCondition (S : Finset (Place E)) (t : ∀ v : Place E, Fin r → Loc v) (F : GA r E → ℂ) : Prop :=
  ∀ x, compArch x = 1 → (∀ v ∉ S, comp v x = 1) → (∀ v ∈ S, comp v x ∈ cell₃ (t v)) → ∀ g, F (g * x) = F g

structure Radii (S : Finset (Place E)) (t : ∀ v : Place E, Fin r → Loc v) (d : Place E → E) (b : Place E → Fin r → ℝ) : Prop where
  dual (v) : SelfDual (localAdditiveCharacter₂ (d v) v)
  ne (v i) : t v i ≠ 0
  le (v i) : ‖t v i‖ ≤ 1
  det (v) (x : Mv r v) : (∀ i j, ‖(of x - 1) i j‖ ≤ ‖t v i‖) → ‖(of x).det‖ = 1
  big : ∀ v ∈ S, ∀ i, ‖ev v (algebraMap E _ (d v))‖ * ‖(t v i)⁻¹‖ ≤ b v i
  pos (v i) : 0 ≤ b v i

variable {a : ℕ → Place E → ℂ} {φ : RealMat r r E → ℂ} {w : ℂ} {c : Place E → ℂ}

theorem drop (ho : IsOff S o) (h : Radii S t d b) (hk : Integrable (ker c φ w 0) .haar) (hc : ∀ v ∈ S, c v = 0) {F : GA r E → ℂ} (hF : Bc F)
    (hx : AuxiliaryPlaceCondition S t F) {ε : ℝ} (H : ∀ ξ ∈ SupremumMatrixSet b, ‖∫ y, ker c φ w ξ y * F y ∂.haar‖ ≤ ε) :
    ‖∫ y, ker c φ w 0 y * F (o y) ∂.haar‖ ≤ (∏ v ∈ S, ∏ i, ‖t v i‖ ^ r)⁻¹ * ε := by
  obtain ⟨c1, C, c2⟩ := hF
  have i1 : Integrable (fun y => ker c φ w 0 y * F y) .haar := hk.mul_bdd c1.aestronglyMeasurable (.of_forall c2)
  have i2 : Integrable (fun y => ker c φ w 0 y * F (o y)) .haar := hk.mul_bdd (c1.comp ho.cont).aestronglyMeasurable (.of_forall fun _ => c2 _)
  have h1 := entries h.dual h.ne h.big i1 (ε := ε) (fun ξ hξ => by simpa only [ker_eq_ker_zero_mul_psi_trace ξ, mul_right_comm] using H ξ hξ) (S ×ˢ Finset.univ)
    (fun p hp => (Finset.mem_product.1 hp).1) 0 ⟨by simp, by simpa using fun v i _ => h.pos v i⟩
  have h2 := cut_all (S := S) i2 (U := fun v => cell₃ (t v)) (fun _ => meas_cell) (fun v => cell_K (h.le v) (h.det v))
    (fun v hv y hy => ker_K (hc v hv) (left_ne_zero_of_mul hy)) fun v hv y x hx => by rw [ker_right (at_one hx), map_mul, ho.at hv, mul_one]
  have h3 : ‖∫ y, {y | ∀ v ∈ S, comp v y ∈ cell₃ (t v)}.indicator (fun y => ker c φ w 0 y * F (o y)) y ∂.haar‖ ≤ ε := by
    convert h1 using 4 with y
    have : {y : GA r E | ∀ p ∈ S ×ˢ (Finset.univ : Finset (Fin r × Fin r)), ‖((comp p.1 y).1 - 1) p.2.1 p.2.2‖ ≤ ‖t p.1 p.2.1‖} =
        {y | ∀ v ∈ S, comp v y ∈ cell₃ (t v)} := Set.ext fun y =>
      ⟨fun h v hv i j => h (v, i, j) (by simp [hv]), fun h p hp => h _ (Finset.mem_product.1 hp).1 _ _⟩
    rw [this, zero_mul, trace_zero, AddChar.map_zero_eq_one, Circle.coe_one, mul_one]
    refine congrFun (Set.indicator_congr fun y hy => ?_) y
    have := hx ((o y)⁻¹ * y) (by simp [ho.arch]) (fun v hv => by simp [ho.fin, hv]) (fun v hv => by simpa [ho.fin, hv] using hy v hv) (o y)
    rw [mul_inv_cancel_left] at this
    simp only [this]
  rw [h2, norm_mul, Complex.norm_real] at h3
  rw [le_inv_mul_iff₀ (Finset.prod_pos fun v _ => Finset.prod_pos fun i _ => pow_pos (norm_pos_iff.2 (h.ne v i)) _)]
  refine le_trans (mul_le_mul_of_nonneg_right (le_trans ?_ (le_abs_self _)) (norm_nonneg _)) h3
  exact Finset.prod_le_prod₀ (fun v _ => by positivity) fun v _ => mu_cell (h.le v) (h.det v) (h.ne v)

theorem drops (ho : IsOff S o) (h : Radii S t d b) (hk : ∀ i ξ, Integrable (ker (a i) φ w ξ) .haar) (hc : ∀ i, ∀ v ∈ S, a i v = 0) :
    ∀ n F (ε : ℝ), Bc F → AuxiliaryPlaceCondition S t F → (∀ ξ : ℕ → _, (∀ i, ξ i ∈ SupremumMatrixSet b) → ‖ops a φ w ξ n F 1‖ ≤ ε) →
      ‖ops a φ w 0 n (fun y => F (o y)) 1‖ ≤ (∏ v ∈ S, ∏ i, ‖t v i‖ ^ r)⁻¹ ^ n * ε
  | 0, F, ε, _, _, H => by simpa [ops] using H 0 fun _ => ⟨by simp, by simpa using fun v i _ => h.pos v i⟩
  | n + 1, F, ε, ⟨c1, C, c2⟩, hx, H => by
    have c3 : Continuous (Function.uncurry fun y g => F (g * o y)) := c1.comp (continuous_snd.mul (ho.cont.comp continuous_fst))
    have c4 : Continuous (Function.uncurry fun y g => F (g * y)) := c1.comp (continuous_snd.mul continuous_fst)
    have := drops ho h hk hc n (fun g => ∫ y, ker (a n) φ w 0 y * F (g * o y) ∂.haar) ((∏ v ∈ S, ∏ i, ‖t v i‖ ^ r)⁻¹ * ε)
      (boundedContinuous_integral_mul_kernel (hk _ _) c3 fun _ _ => c2 _) (fun x h1 h2 h3 g => by simp only [mul_assoc, ho.comm h1 h2]; simp only [← mul_assoc, hx x h1 h2 h3])
      fun ξ hξ => by
        have s := ops_swap (fun i => hk i (ξ i)) c4 (fun _ _ => c2 _) n
        rw [(ops_swap (fun i => hk i (ξ i)) c3 (fun _ _ => c2 _) n).2 _ (hk _ _)]
        refine drop ho h (hk _ _) (hc n) s.1 (fun x h1 h2 h3 g => by simp only [← mul_assoc, hx x h1 h2 h3]) fun ζ hζ => ?_
        have := H (Function.update ξ n ζ) fun i => by
          rw [Function.update_apply]; split_ifs; exacts [hζ, hξ i]
        rw [ops, Function.update_self, ops_congr (ξ' := ξ) n _ fun i hi => Function.update_of_ne hi.ne _ _] at this
        rw [← s.2 _ (hk _ _)]
        exact this
    rw [pow_succ, mul_assoc, ops]
    convert this using 4
    simp only [act, map_mul, Pi.zero_apply]

theorem exists_radii (S : Finset (Place E)) (M : ∀ v : Place E, Loc v) (hM : ∀ v, M v ≠ 0 ∧ ‖M v‖ ≤ 1) (u : Place E) (l : Fin r) :
    ∃ K ≥ (1 : ℝ), ∀ τ : Loc u, τ ≠ 0 → ‖τ‖ ≤ 1 → ∃ t d b, Radii S t d b ∧ (∀ v i, ‖t v i‖ ≤ ‖M v‖) ∧ ‖t u l‖ ≤ ‖τ‖ ∧
      (∏ v ∈ S, ∏ i, ‖t v i‖ ^ r)⁻¹ ≤ (K * ‖τ‖⁻¹) ^ r ∧ ∀ ξ ∈ SupremumMatrixSet b, ht ξ ≤ K * ‖τ‖⁻¹ := by
  choose p p0 p1 hp using exists_small (E := E) r
  choose d _ hd using exists_selfDual (E := E)
  set D := fun v => max 1 ‖ev v (algebraMap E _ (d v))‖
  have n0 (v) : 0 < ‖p v * M v‖ := norm_pos_iff.2 (mul_ne_zero (p0 v) (hM v).1)
  have n1 (v) : ‖p v * M v‖ ≤ ‖p v‖ := by rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) (hM v).2
  have n2 (v) : ‖p v * M v‖ ≤ ‖M v‖ := by rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) (p1 v)
  have i0 := AdelicMatrixHeights.one_le_htInf (0 : Mat r r E)
  have k1 : 1 ≤ ∏ v ∈ S, ∏ _i : Fin r, D v * ‖p v * M v‖⁻¹ := Finset.one_le_prod₀ fun v _ => Finset.one_le_prod₀ fun _ _ =>
    one_le_mul_of_one_le_of_one_le (le_max_left _ _) ((one_le_inv₀ (n0 v)).2 ((n1 v).trans (p1 v)))
  refine ⟨_, one_le_mul_of_one_le_of_one_le i0 k1, fun τ τ0 τ1 => ?_⟩
  let s : ∀ v : Place E, Fin r → Loc v := Function.update 1 u (Function.update 1 l τ)
  have hs (v i) : ‖s v i‖ = if v = u then if i = l then ‖τ‖ else 1 else 1 := by
    split_ifs with e e'
    · subst e e'; simp [s]
    · subst e; simp [s, e']
    · simp [s, e]
  have τp := norm_pos_iff.2 τ0
  have s1 (v i) : 0 < ‖s v i‖ ∧ ‖s v i‖ ≤ 1 := by rw [hs]; split_ifs <;> simp [τp, τ1]
  have t1 (v i) : ‖p v * M v * s v i‖ ≤ ‖p v * M v‖ := by rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) (s1 v i).2
  have t0 (v i) : 0 < ‖p v * M v * s v i‖ := by rw [norm_mul]; exact mul_pos (n0 v) (s1 v i).1
  have t2 (v i) : 1 ≤ ‖p v * M v * s v i‖⁻¹ := (one_le_inv₀ (t0 v i)).2 ((t1 v i).trans ((n1 v).trans (p1 v)))
  have key : ∏ v ∈ S, ∏ i, D v * ‖p v * M v * s v i‖⁻¹ ≤ (∏ v ∈ S, ∏ _i : Fin r, D v * ‖p v * M v‖⁻¹) * ‖τ‖⁻¹ := by
    have : ∏ v ∈ S, ∏ i, ‖s v i‖⁻¹ ≤ ‖τ‖⁻¹ := by
      have e (v) : ∏ i, ‖s v i‖⁻¹ = if v = u then ‖τ‖⁻¹ else 1 := by
        simp only [hs]; split_ifs <;> simp [Finset.prod_inv_distrib]
      simp only [e, Finset.prod_ite_eq']
      split_ifs; exacts [le_rfl, (one_le_inv₀ τp).2 τ1]
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left this (zero_le_one.trans k1))
    simp only [← Finset.prod_mul_distrib, norm_mul, mul_inv, mul_assoc]
  have b1 (v i) : 1 ≤ if v ∈ S then D v * ‖p v * M v * s v i‖⁻¹ else 1 := by
    split_ifs; exacts [one_le_mul_of_one_le_of_one_le (le_max_left _ _) (t2 v i), le_rfl]
  refine ⟨fun v i => p v * M v * s v i, d, fun v i => if v ∈ S then D v * ‖p v * M v * s v i‖⁻¹ else 1,
    ⟨hd, fun v i => norm_pos_iff.1 (t0 v i), fun v i => (t1 v i).trans ((n1 v).trans (p1 v)),
      fun v x hx => hp v x fun i j => (hx i j).trans ((t1 v i).trans (n1 v)), fun v hv i => ?_, fun v i => zero_le_one.trans (b1 v i)⟩,
    fun v i => (t1 v i).trans (n2 v), ?_, ?_, fun ξ hξ => ?_⟩
  · rw [ite_eq_left hv, norm_inv]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (zero_le_one.trans (t2 v i))
  · rw [norm_mul, hs, ite_eq_left rfl, ite_eq_left rfl]
    exact mul_le_of_le_one_left τp.le ((n1 u).trans (p1 u))
  · simp only [Finset.prod_pow, ← inv_pow, ← Finset.prod_inv_distrib]
    have z (v i) := zero_le_one.trans (t2 v i)
    refine pow_le_pow_left₀ (Finset.prod_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => z _ _) (le_trans ?_ (key.trans ?_)) _
    · exact Finset.prod_le_prod₀ (fun _ _ => Finset.prod_nonneg fun _ _ => z _ _) fun v _ => Finset.prod_le_prod₀ (fun _ _ => z _ _) fun i _ =>
        le_mul_of_one_le_left (z _ _) (le_max_left _ _)
    · rw [mul_assoc]; exact le_mul_of_one_le_left (mul_nonneg (zero_le_one.trans k1) (inv_pos.2 τp).le) i0
  · refine (ht_le (S := S) b1 (fun v hv i => ite_eq_right hv) hξ).trans ?_
    rw [mul_assoc, Finset.prod_congr rfl fun v hv => Finset.prod_congr rfl fun i _ => ite_eq_left hv]
    exact mul_le_mul_of_nonneg_left key (zero_le_one.trans i0)

end GeneralLinearForms.Steinberg.SecondSupremumBound
