import Gln.GaussianModel.AllRanks.Theta.Line
import Gln.GaussianModel.AllRanks.Theta.Multiplication
import Gln.GaussianModel.AllRanks.Theta.GeneralPointsExtension
import Gln.GaussianModel.AllRanks.Theta.AdelicHeights
import Gln.GaussianModel.AllRanks.Theta.SmoothProfiles
noncomputable section
namespace Grand
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology 𝔸 Far Function Pointwise
variable {n N : ℕ} [HasField n] {u : Fin n → 𝔸}

namespace Theta

def den (u : Fin n → 𝔸) : ℕ := sInf {N | N ≠ 0 ∧ finite u ∈ lattice (Fin n) (N : ℚ)⁻¹}

theorem den_spec (u : Fin n → 𝔸) : den u ≠ 0 ∧ finite u ∈ lattice (Fin n) (den u : ℚ)⁻¹ :=
  Nat.sInf_mem (divisible_ne_zero.and (eventually_mem_lattice (finite u))).exists

theorem den_le (z : N ≠ 0) (m : finite u ∈ lattice (Fin n) (N : ℚ)⁻¹) : den u ≤ N := Nat.sInf_le ⟨z, m⟩

theorem add_mem_lattice {M : ℕ} {x} (z : N ≠ 0) (z' : M ≠ 0) (a : finite u ∈ lattice (Fin n) (N : ℚ)⁻¹) (b : finite x ∈ lattice (Fin n) (M : ℚ)⁻¹) :
    finite (u + x) ∈ lattice (Fin n) ((N * M : ℕ) : ℚ)⁻¹ :=
  map_add finite u x ▸ add_mem (lattice_inv_le (dvd_mul_right ..) (mul_ne_zero z z') a) (lattice_inv_le (dvd_mul_left ..) (mul_ne_zero z z') b)

def reach (u : Fin n → 𝔸) : ℝ := (1 + ‖real u‖) * den u

theorem one_le_reach (u : Fin n → 𝔸) : 1 ≤ reach u := one_le_mul_of_one_le_of_one_le (by simp) (Nat.one_le_cast_iff_ne_zero.2 (den_spec u).1)

theorem reach_add_le (u x : Fin n → 𝔸) : reach (u + x) ≤ reach u * reach x := by
  have ⟨z, a⟩ := den_spec u; have ⟨z', b⟩ := den_spec x
  grw [reach, den_le (mul_ne_zero z z') (add_mem_lattice z z' a b), reach, reach, mul_mul_mul_comm, Nat.cast_mul, map_add, norm_add_le]
  gcongr; nlinarith [norm_nonneg (real u), norm_nonneg (real x)]

theorem reach_neg_le (u : Fin n → 𝔸) : reach (-u) ≤ reach u := by
  grw [reach, den_le (den_spec u).1 (by simpa using (den_spec u).2), map_neg, norm_neg, reach]

def burden (y : Pts n) : ℝ := max 1 (length (toOffsets.symm y.2)) * reach y.1 ^ (n + 1)

theorem one_le_burden (y : Pts n) : 1 ≤ burden y := one_le_mul_of_one_le_of_one_le (by simp) (one_le_pow₀ (one_le_reach _))

theorem burden_add_le (y z : Pts n) : burden (y + z) ≤ 2 * burden y * burden z := by
  have := one_le_reach (y.1 + z.1); have := one_le_reach y.1; have := one_le_reach z.1
  have l (a b : ℝ) : max 1 (a + b) ≤ 2 * max 1 a * max 1 b :=
    max_le (by nlinarith [le_max_left 1 a, le_max_left 1 b]) (by nlinarith [le_max_left 1 a, le_max_left 1 b, le_max_right 1 a, le_max_right 1 b])
  grw [burden, Prod.fst_add, reach_add_le, Prod.snd_add, map_add, length_add_le, l]
  exact le_of_eq (by unfold burden; ring)

theorem burden_neg_le (y : Pts n) : burden (-y) ≤ burden y := by
  have := one_le_reach (-y.1)
  grw [burden, Prod.fst_neg, reach_neg_le, Prod.snd_neg, map_neg, length_neg, burden]

theorem burden_le (z : N ≠ 0) (m : finite u ∈ lattice (Fin n) (N : ℚ)⁻¹) : burden (u, 0) ≤ N ^ (n + 1) * (1 + ‖real u‖) ^ (n + 1) := by
  grw [burden, reach, den_le z m]; simp [length, mul_pow, mul_comm]

theorem le_burden (y : Pts n) : (1 + (2 + length (toOffsets.symm y.2))) * reach y.1 ^ (n + 1) ≤ 4 * burden y := by
  have := one_le_reach y.1
  rw [burden, ← mul_assoc]; gcongr; grind

variable (n) in
def offsetMean : Mean (Pts n) := .ofWeight (comap Prod.snd cofinite) burden <|
  Tendsto.frequently (f := fun j : ℕ => (0, toOffsets (.single j 1))) (tendsto_comap_iff.2 (Finsupp.single_left_injective one_ne_zero).tendsto_cofinite) <|
    .of_forall fun j => by grw [burden, reach, den_le one_ne_zero (by simp)]; simp [length]

theorem offsetMean_le {f : Pts n → ℝ} {s : ℝ} (p : 0 ≤ s) (h : ∀ y, y.2 ≠ 0 → f y ≤ s * burden y) : (offsetMean n).Le f (2 * s) :=
  fun _ q => ⟨0, s, p, by linarith, ((eventually_cofinite_ne 0).comap Prod.snd).mono (by simpa only [zero_add])⟩

theorem absorbs_add (y : Pts n) {c} (l : burden y ≤ c) : (offsetMean n).Absorbs (y + ·) (2 * (2 * c)) :=
  Mean.absorbs_ofWeight (tendsto_comap_iff.2 ((add_right_injective y.2).tendsto_cofinite.comp tendsto_comap)) (by linarith [one_le_burden y])
    fun z => (burden_add_le y z).trans (by have := one_le_burden z; gcongr)

theorem offsetMean_le_far : (offsetMean n).filter ≤ far (FarGroup n) (Pts n) := fun _ ⟨_, F, _, f, l⟩ =>
  ⟨_, (f.image Prod.snd).compl_mem_cofinite, fun _ h => by_contra fun m => have ⟨_, _, z, a, e⟩ := l m; h ⟨z, a, (congrArg Prod.snd e :)⟩⟩

theorem level_translate_neg {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {σ : Test (Fin n) E} (d : σ.level ∣ N)
    (m : finite u ∈ lattice (Fin n) (N : ℚ)⁻¹) : (Test.translate (-u) σ).level ∣ N := Test.level_translate_dvd d (by simpa using m)

theorem mem_den (z : N ≠ 0) (u : Fin n → 𝔸) : finite u ∈ lattice (Fin n) ((N * den u : ℕ) : ℚ)⁻¹ :=
  lattice_inv_le (dvd_mul_left ..) (mul_ne_zero z (den_spec u).1) (den_spec u).2

theorem exists_profile {χ : (Fin n → 𝔸) → ℝ} (p : ∀ x, 0 ≤ χ x) (c : Continuous χ) (s : HasCompactSupport χ) :
    ∃ ψ : Profile (FarGroup n), ∀ g, ψ g = χ (shift.symm g) :=
  ⟨.ofFun (fun g => χ (shift.symm g)) (fun _ => p _) (by fun_prop) (s.comp_homeomorph _), fun _ => rfl⟩

end Theta

namespace FarHeight
open Theta
variable {τ : Scale} {L : Lin} [World L] [Integers.Large L] [IsRich L] {W : AllFields τ L} [NeZero n] (H : FarHeight W n) {ψ ψ' : Profile (FarGroup n)}
  {σ : Test (Fin n) ℝ} {ε : ℝ}

variable (σ) in
def scalarAt (y : Pts n) : Auto H.world := H.scalar (-H.offsetOf (toOffsets.symm y.2)) (Test.translate (-y.1) σ)

theorem thin_ratioRel (smooth : ∃ χ : Test (Fin n) ℝ, ∀ x, χ x = max ((ψ.about 0).divisorProfile x) 0)
    (smooth' : ∃ χ : Test (Fin n) ℝ, ∀ x, χ x = max ((ψ'.about 0).divisorProfile x) 0)
    (e : ∀ x, σ x = ψ (shift x) - ψ' (shift x)) (m : ψ.mass = ψ'.mass) (p : 0 < ε) : ∀ᶠ α in thin (FarGroup n), ∀ w : Pos,
    ψ.mass + α.mass = w → ∀ y, HasSize (ratioRel ((H.lineFrame w).K (α.about y)) (H.polys w α.mass) (H.mul w (ψ.about 0).divisorProfile)
      (H.mul w (ψ'.about 0).divisorProfile * H.scalarAt σ y)) (α.mass / w * (ε * burden y)) 0 := by
  obtain ⟨K, k, nhd⟩ := exists_compact_mem_nhds (0 : Fin n → 𝔸)
  obtain ⟨R, r, N, z, s⟩ := Height.exists_box (((ψ.about 0).divisorProfile.hasCompactSupport.union (ψ'.about 0).divisorProfile.hasCompactSupport).union k)
  wlog d : σ.level ∣ N generalizing N
  · exact this (N * σ.level) (by simpa) (fun x m => ⟨(s m).1, lattice_inv_le (by simp) (by simpa) (s m).2⟩) (by simp)
  have A := ratioConst_pos n; have B := chebConst_pos n
  obtain ⟨η, q, lt⟩ := exists_pos_mul_lt p (4 * (ratioConst n * (R * N) ^ (n + 1) * 2 + chebConst n * N ^ (n + 1)))
  have near := ((Test.tendsto_cheb_translate σ (-0)).comp (tendsto_neg 0)).eventually_le_const q
  filter_upwards [thin_mass_pos, thin_le q, tendsto_mass_thin.eventually_le_const q, thin_support (G := FarGroup n) (near.and nhd)]
    with α pos low small supp w width y
  have z' := mul_ne_zero z (den_spec y.1).1
  have n0 := norm_nonneg (real y.1)
  have box : Scalar.box n R N ⊆ Scalar.box n (R * (1 + ‖real y.1‖)) (N * den y.1) :=
    fun x h => ⟨h.1.trans (le_mul_of_one_le_right (by linarith) (by simp)), lattice_inv_le (by simp) z' h.2⟩
  have mem {x} (h : (α.about y.1).divisorProfile x ≠ 0) : Test.cheb (Test.translate (-(x - y.1)) σ - Test.translate (-0) σ) ≤ η ∧ x - y.1 ∈ K :=
    @supp (shift (x - y.1)) (subset_tsupport _ (by simpa using h))
  have sα : support (α.about y.1).divisorProfile ⊆ Scalar.box n (R * (1 + ‖real y.1‖)) (N * den y.1) := fun x h => by
    have ⟨a, b⟩ := s (.inr (mem h).2)
    rw [← sub_add_cancel x y.1]
    exact ⟨by grw [map_add, norm_add_le, a, mul_one_add, ← le_mul_of_one_le_left n0 r], add_mem_lattice z (den_spec _).1 b (den_spec _).2⟩
  rw [lineFrame_K]
  refine ((H.isOffset_offsetOf _).hasSize_ratioRel (σ := σ) (δ := (1 + ‖real y.1‖) ^ (n + 1) * η) ⟨smooth, by rw [integral_posPart_prof_eq_mass]; simpa [← width]⟩
    ⟨smooth', by rw [integral_posPart_prof_eq_mass]; simpa [← width, m]⟩ (by simpa) (one_le_mul_of_one_le_of_one_le r (by simp)) z'
    (fun x h => box (s (.inl (.inl (subset_tsupport _ h))))) (fun x h => box (s (.inl (.inr (subset_tsupport _ h))))) sα q (by simp [low]) pos z'
    fun x h => ⟨Test.level_sub_dvd (level_translate_neg (d.mul_right _) (sα h).2) (level_translate_neg (d.mul_right _) (mem_den z _)), ?_⟩).mono ?_ le_rfl
  · grw [← (mem h).1, ← norm_neg, ← map_neg, ← Test.cheb_translate_le]
    exact le_of_eq (congrArg _ (Test.ext fun a => by simp only [Test.sub_apply, Test.translate_apply]; abel_nf))
  rw [integral_posPart_prof_eq_mass, Divisor.mass_about, mul_comm]
  refine mul_le_mul_of_nonneg_left ?_ (div_pos pos w.2).le
  have := one_le_burden y; have := length_nonneg (toOffsets.symm y.2)
  grw [small]
  calc _ = (1 + (2 + length (toOffsets.symm y.2))) * reach y.1 ^ (n + 1) *
        ((ratioConst n * (R * N) ^ (n + 1) * 2 + chebConst n * N ^ (n + 1)) * η) := by simp only [reach, Nat.cast_mul, mul_pow]; ring
    _ ≤ _ := by grw [le_burden, ← lt]; exact le_of_eq (by ring)

variable (σ) in
omit [Integers.Large L] [IsRich L] [NeZero n] in
theorem size_scalarAt : ∃ s ≥ 0, ∀ t > (0 : ℝ), ∀ y, (matrixClass (H.scalarAt (t • σ) y)).Size (t * s * burden y) 0 := by
  have B := chebConst_pos n
  refine ⟨4 * (chebConst n * σ.level ^ (n + 1) * Test.cheb σ), by positivity, fun t p y => ((H.isOffset_offsetOf _).neg.size_rho_le _
    (mul_ne_zero σ.level_ne_zero (den_spec y.1).1) (level_translate_neg ((Test.level_smul_dvd t σ).mul_right _) (mem_den σ.level_ne_zero _))).mono ?_ le_rfl⟩
  have := length_nonneg (toOffsets.symm y.2)
  grw [Test.cheb_translate_le, map_smul_eq_mul, map_neg, norm_neg, Real.norm_of_nonneg p.le]
  calc _ = (1 + (2 + length (toOffsets.symm y.2))) * reach y.1 ^ (n + 1) * (t * (chebConst n * σ.level ^ (n + 1) * Test.cheb σ)) := by
        simp only [reach, Nat.cast_mul, mul_pow]; ring
    _ ≤ _ := by grw [le_burden]; exact le_of_eq (by ring)

variable {Ω : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] {P : Type} [MulAction (FarGroup n) P] [Points (FarGroup n) P] {C : Maass.Curve Ω (FarGroup n) P}
  {H} {e : H.line.Ext C} {v : C.Var} (h : e.IsGround v)

abbrev general : General v H.world := .ofExt h (offsetMean n) offsetMean_le_far

theorem exists_nearTheta (base : v.base = e.pt 0) (c : HasCompactSupport σ) (z : ∫ x, σ x = 0) {K : Set (FarGroup n)} (k : IsCompact K)
    (d : Disjoint K (tsupport fun g => σ (shift.symm g))) (p : 0 < ε) : ∃ F, (general h).NearTheta (fun g => σ (shift.symm g))
      (extend e.pt (fun y => matrixClass (H.scalarAt σ y)) 1) K ε F := by
  obtain ⟨V, one, sub⟩ := compact_open_separated_mul_left k (isClosed_tsupport _).isOpen_compl d.subset_compl_right
  obtain ⟨V, one, le, cV⟩ := local_compact_nhds one
  replace sub := (Set.mul_subset_mul_right le).trans sub
  obtain ⟨χ, pos, cs, off⟩ := exists_majorant c ((cV.mul k).isClosed.isOpen_compl.preimage shift.continuous) fun x m i => sub i m
  obtain ⟨ψ, a⟩ := Theta.exists_profile (χ := σ + χ) (fun x => (pos x).2) (by fun_prop) (c.add cs)
  obtain ⟨ψ', a'⟩ := Theta.exists_profile (fun x => (pos x).1) χ.continuous cs
  have m : ψ.mass = ψ'.mass := by simp [Divisor.mass_eq_integral, ← integral_shift, a, a', MeasureTheory.integral_add σ.integrable χ.integrable, z]
  obtain ⟨R, r, N, N0, box⟩ := Height.exists_box (k.image shift.symm.continuous)
  obtain ⟨η, q, lt⟩ := exists_pos_mul_lt p (N ^ (n + 1) * (1 + R) ^ (n + 1) + 2)
  have big : 0 ≤ (N ^ (n + 1) * (1 + R) ^ (n + 1)) * η := by positivity
  obtain ⟨α, thin, size, mass, supp⟩ := (((general h).exists_thin H.rich_farHeight_constants m p).and <|
    (H.thin_ratioRel (σ := σ) ⟨σ + χ, by simp [a, pos]⟩ ⟨χ, by simp [a', pos]⟩ (by simp [a, a']) m q).and <| thin_mass_pos.and (thin_support one)).exists
  let w : Pos := ⟨ψ.mass + α.mass, add_pos_of_nonneg_of_pos ψ.mass_nonneg mass⟩
  have T := H.lineFrame_mem w
  have rank := H.rk_polys w mass.le (by simp [w])
  have image {φ : Profile (FarGroup n)} (χ : Test (Fin n) ℝ) (a : ∀ g, φ g = χ (shift.symm g)) (m : ψ.mass = φ.mass) :
      (general h).incl ((H.mul w (φ.about 0).divisorProfile).image (H.polys w α.mass)) = (e.frame (H.lineFrame w)).K (φ.about v.base) := by
    rw [General.ofExt_incl, base, e.K_about T, lineFrame_K_zero, image_mul ⟨⟨χ, fun x => by simpa using (a (shift x)).symm⟩,
      by rw [integral_posPart_prof_eq_mass]; simpa [w, m]⟩ mass.le, integral_posPart_prof_eq_mass, Divisor.mass_about, ← m, add_comm]
  obtain ⟨F, f, div, val⟩ := thin _ (h.frame_mem T) (by simp [e.width_eq T, w]) _ _ _ (H.neutral_polys w α.mass)
    (by rw [rank, e.unit_eq T, lineFrame_unit, inv_mul_eq_div]) (image (σ + χ) a rfl) (image χ a' m)
  have gap (y : Pts n) (o : y.2 = 0 → shift y.1 ∈ K) : (general h).gap F (extend e.pt (fun y => matrixClass (H.scalarAt σ y)) 1) (e.pt y) ≤ η * burden y := by
    have dis (φ : Profile (FarGroup n)) (z : ∀ g ∈ V * K, φ g = 0) : Disjoint (φ.about v.base) (α.about (e.pt y)) := by
      suffices Disjoint (φ.about 0) (α.about y) by
        rw [base, ← Divisor.push_about _ e.injective, ← Divisor.push_about _ e.injective, disjoint_iff, ← Divisor.push_inf, this.eq_bot]
        exact Divisor.push_zero ..
      classical
      refine Divisor.disjoint_def.2 fun x => by_contra fun n => ?_
      simp only [about_offsets, about_shift, not_or, ite_eq_right_iff, Classical.not_imp] at n
      exact n.1.2 (z _ ⟨_, supp (subset_tsupport _ n.2.2), _, o (n.2.1.symm.trans n.1.1), by simp⟩)
    have zero (g) (i : g ∈ V * K) : σ (shift.symm g) = 0 ∧ χ (shift.symm g) = 0 :=
      ⟨image_eq_zero_of_notMem_tsupport (f := fun g => σ (shift.symm g)) (sub i), image_eq_zero_of_notMem_tsupport fun m => off m i⟩
    rw [General.gap, e.injective.extend_apply]
    exact val _ _ _ _ (by rw [General.ofExt_incl, e.K_about T]) (dis _ fun g i => by simp [a, zero g i]) (dis _ fun g i => by simp [a', zero g i])
      ((H.isOffset_offsetOf _).neg.on_scalar _) (rank ▸ size w rfl y)
  refine ⟨F, f, by convert div; simp [a, a'], fun g i => ?_, (offsetMean_le q.le fun y n => gap y fun e => (n e).elim).trans (by linarith)⟩
  have b := box ⟨g, i, rfl⟩
  grw [base, ← map_smul, show g • (0 : Pts n) = (shift.symm g, 0) from Prod.ext (add_zero (shift.symm g)) rfl, gap (shift.symm g, 0) fun _ => i,
    burden_le N0 b.2, b.1]
  linarith

theorem hasThetas (base : v.base = e.pt 0) : (general h).HasThetas (H.rho 0) where
  shifts := General.ofExt_hasShifts h _ _ base (c := fun y => 2 * (2 * burden y))
    (offsetMean_le (s := 4) (by norm_num) fun _ _ => by linarith)
    (.of_forall fun y => by simpa only [neg_add_eq_sub] using absorbs_add (-y) (burden_neg_le y))
  absorbs {N} z := ⟨2 * (2 * N ^ (n + 1)), n + 1, fun u m => General.ofExt_absorbs h _ _ <| by
    convert absorbs_add _ (burden_le z m) using 1
    exacts [funext fun y => Prod.ext rfl (zero_add y.2).symm, by ring]⟩
  theta {σ} c z := by
    obtain ⟨s, s0, size⟩ := H.size_scalarAt σ
    refine ⟨2 * s, fun t p => ?_⟩
    obtain ⟨Θ, k⟩ := General.exists_isTheta (H := general h) (f := extend e.pt (fun y => t * s * burden y) 0)
      (fun K k d ε => exists_nearTheta h (σ := t • σ) base (c.mul_left (f := fun _ => t)) (by simp [MeasureTheory.integral_const_mul, z]) k d)
      (offsetMean_le (mul_nonneg p.le s0) fun y _ => (e.injective.extend_apply ..).le)
      (eventually_map.2 (.of_forall fun y => by simpa only [e.injective.extend_apply] using size t p y))
    refine ⟨Θ, ?_⟩
    convert k using 1
    · ext1 g
      rw [base, ← map_smul e.pt, e.injective.extend_apply, show g • (0 : Pts n) = (shift.symm g, 0) from Prod.ext (add_zero (shift.symm g)) rfl]
      simp [scalarAt, rho]
    · ring

end FarHeight
end Grand
