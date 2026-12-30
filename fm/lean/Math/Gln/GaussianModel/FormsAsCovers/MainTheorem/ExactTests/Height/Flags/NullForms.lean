import Gln.GaussianModel.FormsAsCovers.MainTheorem.ExactTests.Height.Flags.LeviPluriharmonic
import Gln.GaussianModel.FormsAsCovers.MainTheorem.ExactTests.Height.NegligibleClasses.Main

noncomputable section
namespace FormsAsCovers.Summit.Height
open Filter Topology Finset FormsAsCovers.Infinity TensorProduct
open FormsAsCovers.Near.Copy (whole)
open Grand.Limit (Divisors IsConvex)
variable {P I : Type} [Divisors P] {k : ℕ} {S : Scope P I} {G : P → ℝ} {f g h : I → P → ℂ}

def valueAt (f : I → P → ℂ) (i : I) (U : Ultrafilter P) : ℂ := limUnder U.1 (f i)

theorem tendsto_valueAt (h : f ∈ S.coords) (i) (U : Ultrafilter P) : Tendsto (f i) U (𝓝 (valueAt f i U)) :=
  have bound {f} (h : f ∈ S.reals) : ∃ k : ℕ, ∀ i p, |f i p| ≤ (S.l i + 2) ^ k := by simpa [Slow] using h.1
  let ⟨⟨_, a⟩, _, b⟩ := And.intro (bound h.1) (bound h.2)
  tendsto_nhds_limUnder <| ((isCompact_closedBall (0 : ℂ) _).ultrafilter_le_nhds' (U.map (f i))
    (univ_mem' (f := U.1) fun p => mem_closedBall_zero_iff.2 ((Complex.norm_le_abs_re_add_abs_im _).trans (add_le_add (a i p) (b i p))))).imp fun _ => And.right

theorem valueAt_mul (a : f ∈ S.coords) (b : g ∈ S.coords) (i U) : valueAt (f * g) i U = valueAt f i U * valueAt g i U := ((tendsto_valueAt a i U).mul (tendsto_valueAt b i U)).limUnder_eq

omit [Divisors P] in
@[simp] theorem valueAt_one (i : I) (U : Ultrafilter P) : valueAt 1 i U = 1 := tendsto_const_nhds.limUnder_eq

variable (S) in
def frozen : Submodule ℂ (S.A ⊗[ℂ] S.C × (I → Ultrafilter P → P → ℂ)) := .span ℂ {x | ∃ f ∈ S.coords, ∃ u : I → P → ℂ,
  ((fun i p => (u i p).re) ∈ moderate P S.l ∧ (fun i p => (u i p).im) ∈ moderate P S.l) ∧ x = (S.clC u ⊗ₜ S.co f, fun i U p => valueAt f i U * u i p)}

theorem frozen_a (a : f ∈ S.coords) (b : g ∈ S.coords) : (S.greens.a (S.co g) ⊗ₜ S.co f, fun i U p => valueAt f i U * (S.z p * g i p)) ∈ frozen S :=
  Submodule.subset_span ⟨f, a, fun i p => S.z p * g i p, ⟨by simp only [Complex.re_ofReal_mul]; exact b.1.2.1, by simp only [Complex.im_ofReal_mul]; exact b.2.2.1⟩, by rw [S.a_co b]⟩

theorem frozen_cl {x} (a : f ∈ S.coords) (b : x ∈ moderate P S.l) : (S.cl x ⊗ₜ S.co f, fun i U p => valueAt f i U * x i p) ∈ frozen S :=
  Submodule.subset_span ⟨f, a, fun i p => x i p, ⟨b, zero_mem _⟩, by rw [show S.clC (fun i p => x i p) = S.cl x + Complex.I • S.cl 0 from rfl]; simp⟩

theorem frozen_bracket (c : h ∈ S.coords) (a : f ∈ S.coords) (b : g ∈ S.coords) :
    (1 ⊗ₜ S.co h * S.greens.bracket (S.co f) (S.co g), fun i U p => valueAt h i U * S.z p * (f i p * g i p - valueAt g i U * f i p - valueAt f i U * g i p)) ∈ frozen S := by
  convert sub_mem (sub_mem (frozen_a c (mul_mem a b)) (frozen_a (mul_mem c b) a)) (frozen_a (mul_mem c a) b) using 1
  exact Prod.ext (by simp [GreenClassMap.bracket, mul_sub, S.co_mul, a, b, c]) (by ext; simp [valueAt_mul c a, valueAt_mul c b]; ring)

theorem sum_hess {σ : Type} [Fintype σ] {F : Norm.Setup (whole P)} {U : Ultrafilter P} {u : σ → P → ℂ} (v : σ → ℂ) (tame : ∀ s, (fun p => (u s p).re) ∈ F.Tame ∧ (fun p => (u s p).im) ∈ F.Tame)
    (semi : ∀ c : ℂ, F.Semi (F.near F.z U) fun p => (c * ∑ s, v s * u s p).re) : ∑ s, v s • hess F U (u s) = 0 := by
  let L : F.Tame →ₗ[ℝ] F.Local (F.near F.z U) := ⟨⟨fun u => F.cls _ (.X u.1), fun a b => F.cls_add a.2 b.2⟩, fun c a => F.cls_smul a.2 c⟩
  let w (c : ℂ) : F.Tame := ∑ s, ((c * v s).re • ⟨_, (tame s).1⟩ - (c * v s).im • ⟨_, (tame s).2⟩)
  have eq c : (w c).1 = fun p => (c * ∑ s, v s * u s p).re := by ext; simp [w, mul_sum, ← mul_assoc, -sum_sub_distrib]
  have zero c : L (w c) = 0 := Norm.Setup.Flat.cls ⟨eq c ▸ semi c, by simpa only [eq, neg_mul, Complex.neg_re, Pi.neg_def] using semi (-c)⟩ (w c).2
  refine Eq.trans (b := 1 ⊗ₜ L (w 1) + Complex.I ⊗ₜ L (w (-.I))) ?_ (by rw [zero, zero, ← add_tmul, tmul_zero])
  simp only [w, map_sum, tmul_sum, ← sum_add_distrib, map_sub, map_smul]
  refine sum_congr rfl fun s _ => ?_
  have split (c : ℂ) (x : F.Local (F.near F.z U)) : c ⊗ₜ[ℝ] x = 1 ⊗ₜ (c.re • x) + Complex.I ⊗ₜ (c.im • x) := by rw [← smul_tmul, ← smul_tmul, ← add_tmul]; simp
  rw [hess, smul_add, smul_tmul', smul_tmul', split (v s • 1), split (v s • .I)]
  simp [L, tmul_sub, tmul_add, tmul_neg]; abel

set_option maxHeartbeats 800000 in
theorem null_of_leaf {pt : P → Point k} (leaf : IsLeaf S.z S.W {q | 0 < G q} pt) (d : G ∈ (whole P).Div) (on : ∀ n q, 0 < S.Δ n q → S.z q ≤ G q) {x} (mem : x ∈ frozen S)
    (h : ∀ i (U : Ultrafilter P) (y : Point k), y.2.1 ≠ 0 ∧ (∀ j, y.2.2 j ≠ 0) →
      (∀ (f : I → P → ℂ) φ, IsUnitScalingInvariant φ → ContinuousAt φ y → (∀ q, 0 < G q → 0 < S.z q → f i q = φ (pt q)) → valueAt f i U = φ y) →
      ∃ φ, IsPluriharmonicAt y φ ∧ (∀ c : ℂ, ∃ w, HasWeight w fun y => (c * φ y).re) ∧ ∀ q, 0 < G q → 0 < S.z q → x.2 i U q = S.z q * φ (pt q)) : x.1 ∈ S.greens.null := by
  obtain ⟨n, c, g, rfl⟩ := Submodule.mem_span_set'.1 mem
  obtain ⟨τ, dτ, L, H, cH, leaf⟩ := leaf
  choose f hf u hu eq using fun s => (g s).2
  simp only [eq, Prod.fst_sum, Prod.snd_sum, Prod.smul_mk, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ← mul_assoc] at h ⊢
  simp only [← tmul_smul, ← map_smul S.co]
  refine S.null_of_points (fun s => S.coords.smul_mem (hf s) (c s)) hu fun i => ⟨τ, dτ, L, Eventually.frequently ?_⟩
  filter_upwards [eventually_all.2 fun s => (Scope.eventually_mem (moderate_div (hu s).1 i)).and (Scope.eventually_mem (moderate_div (hu s).2 i)), show ∀ᶠ H' in Polar.large P, IsConvex fun p => H' p - H p from ⟨H, cH, fun _ => id⟩]
    with H' tame big F ez eH U ⟨pos, l, finite⟩ deep v lim
  have all : ∀ᶠ q in U, 0 < G q ∧ 0 < S.z q ∧ L * S.z q < S.W q ∧ τ q ≤ l * S.z q := by
    filter_upwards [ez ▸ pos, ez ▸ finite, deep] with q z lt deep using ⟨z.trans_le (on _ q deep.1), z, deep.2, lt.le⟩
  obtain ⟨y, hp, hα, tends, flat⟩ := leaf U l all
  obtain ⟨φ, pluri, weight, same⟩ := h i U y ⟨hp, hα⟩ fun f φ ph cont e => ((tends φ ph cont).congr' (all.mono fun q h => (e q h.1 h.2.1).symm)).limUnder_eq
  obtain rfl : v = fun s => c s * valueAt (f s) i U := funext fun s => tendsto_nhds_unique (lim s) ((tendsto_valueAt (hf s) i U).const_mul (c s))
  refine sum_hess _ (fun s => ⟨(tame s).1 F eH, (tame s).2 F eH⟩) fun a ε pε => ?_
  obtain ⟨E, dE, le, w, cw, ew⟩ := flat _ _ (weight (a / ε)).choose_spec (pluri.flatAt _)
  refine ⟨{q | 0 < S.z q ∧ 0 < min (G q) (E q)}, ⟨_, Tests.Space.inf_div d dE, ez ▸ (deep.and le).mono fun q h => le_min (on _ q h.1.1) h.2, fun _ z _ p => ⟨ez ▸ z, p⟩⟩,
    _, (big.add cw).const_mul pε.le, fun q ⟨z, p⟩ => ?_⟩
  obtain ⟨pG, pE⟩ := lt_min_iff.1 p
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, ew q pG z pE, same q pG z, eH]; simp; field_simp; ring

end FormsAsCovers.Summit.Height
