import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.Norm.ChainRule
import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.Norm.EvenFormsSpan

noncomputable section

namespace FormsAsCovers.Infinity.Norm

open Tests Filter Topology TensorProduct
open MvPolynomial (X)

variable {P : Type} {Y : Space P} {n m : ℕ}

theorem jet_monomial (h : Fn n) (k : Fin m → Fn n) (x) : jet (monomial h k) x = (h.1 x • hessProd k x,
    by₁ (derivLinearMap x false h) (hessProd k x), by₁ (derivLinearMap x true h) (hessProd k x), by₂ (hessianLinearMap x h) (hessProd k x)) := by
  unfold jet monomial
  rw [(closed_hessProd k).D₁_D₂ (smooth h), D₁_eq, D₂_eq]
  simp only [(closed_hessProd k).Dif_smul (smooth h)]
  exact Prod.ext (Complex.coe_smul ..) rfl

attribute [-instance] Module.complexToReal Algebra.complexToReal in
theorem exists_real {A : Type} [NormedCommRing A] [NormedAlgebra ℝ A] {x : Point n} {i j} (hi : x.2.1 i ≠ 0) (hj : x.2.2 j ≠ 0) (cl L : Fn n →ₗ[ℝ] A)
    (flat : ∀ h, hessianLinearMap x h = 0 → cl h = 0) (still : ∀ h, derivLinearMap x false h = 0 → L h = 0)
    (sq : ∀ h, ∃ q, hessianLinearMap x q = cross (derivLinearMap x false h) (derivLinearMap x true h) ∧ cl q ^ 2 = 0 ∧ L h * cl q = 0)
    (S : ℕ → Set (Idx n → ℂ)) {K : ℝ} (one : 1 ≤ K) (unit : ‖(1 : A)‖ ≤ 1) (mem : ∀ j, ∀ a ∈ S j, a ∈ horizontal x ∧ quat a ∈ S j)
    (comb : ∀ j, ∀ a ∈ S j, ∀ b ∈ S j, ∀ c d : ℂ, ‖c‖ ≤ 1 → ‖d‖ ≤ 1 → c • a + d • b ∈ S (j + 1))
    (hcl : ∀ a ∈ S 1, ∃ q, hessianLinearMap x q = cross a (quat a) ∧ ‖cl q‖ ≤ K) (hL : ∀ f, derivLinearMap x false f ∈ S 2 → ‖L f‖ ≤ K) :
    ∃ Φ Ψ₁ Ψ₂ : ExteriorFockSpace (Idx n) →ₗ[ℝ] A, (∀ {m} (c : ℂ) (k : Fin m → Fn n), Φ (c • hessProd k x) = c.re • ∏ i, cl (k i)) ∧
      (∀ {m} (c : ℂ) (k : Fin (m + 1) → Fn n) h, Ψ₁ (c • by₁ (derivLinearMap x false h) (hessProd k x)) + Ψ₂ (c • by₁ (derivLinearMap x true h) (hessProd k x)) =
        c.re • (L h * ∏ i, cl (k i))) ∧ ∀ m w c, (Size (S 0) (2 * m) w c → ‖Φ w‖ ≤ c * (2 * K) ^ m) ∧
      (Size (S 0) (2 * m + 3) w c → ‖Ψ₁ w‖ ≤ c * (2 * K) ^ (m + 2) ∧ ‖Ψ₂ w‖ ≤ c * (2 * K) ^ (m + 2)) := by
  let J : A →ₐ[ℝ] ℂ ⊗[ℝ] A := Algebra.TensorProduct.includeRight
  have J0 {a} (h : a = 0) : J a = 0 := by rw [h, map_zero]
  obtain ⟨M⟩ : Nonempty ((symbols hi hj).Maps (fun h => (1 : ℂ) ⊗ₜ[ℝ] cl h) fun h => 1 ⊗ₜ L h) :=
    (symbols hi hj).nonempty_maps (J.toLinearMap ∘ₗ cl) (J.toLinearMap ∘ₗ L) (fun h z => J0 (flat h z)) (fun h z => J0 (still h z)) fun h =>
      (sq h).imp fun q ⟨a, b, c⟩ => ⟨a, (map_pow J (cl q) 2).symm.trans (J0 b), (map_mul J (L h) (cl q)).symm.trans (J0 c)⟩
  have prod {m} (k : Fin m → Fn n) : ((List.ofFn k).map fun h => (1 : ℂ) ⊗ₜ[ℝ] cl h).prod = 1 ⊗ₜ ∏ i, cl (k i) := by
    rw [List.map_ofFn, List.prod_ofFn]; exact (map_prod J ..).symm
  let re (Φ : ExteriorFockSpace (Idx n) →ₗ[ℂ] ℂ ⊗[ℝ] A) := realOf ∘ₗ Φ.restrictScalars ℝ
  have re_apply (Φ w) : re Φ w = realOf (Φ w) := rfl
  refine ⟨re M.Φ, re M.Ψ₁, re M.Ψ₂, fun c k => ?_, fun c k h => ?_, M.size_le hi hj S one unit mem comb hcl hL⟩
  · have r : M.Φ (hessProd k x) = _ := M.even (.ofFn k)
    rw [re_apply, map_smul, r, prod, smul_tmul', realOf_tmul, smul_eq_mul, mul_one]
  · have r : M.Ψ₁ (by₁ (derivLinearMap x false h) (hessProd k x)) + M.Ψ₂ (by₁ (derivLinearMap x true h) (hessProd k x)) = _ := M.odd (.ofFn k) (by simp) h
    rw [re_apply, re_apply, M.Ψ₁.map_smul, M.Ψ₂.map_smul, ← map_add, ← smul_add, r, prod]; simp [smul_tmul']

namespace Setup

variable (F : Setup Y) (l : Filter P) (pt : P → Point n)

structure LeafAt (x : Point n) : Prop where
  p_ne : x.2.1 ≠ 0
  α_ne : x.2.2 ≠ 0
  tendsto (h : Fn n) : Tendsto (h.1 ∘ pt) l (𝓝 (h.1 x))
  coord (h : Fn n) : ∃ f : F.coords, f.1 =ᶠ[l] h.1 ∘ pt
  flat (h : Fn n) : hessian (cx h) x = 0 → F.Flat l (F.z * h.1 ∘ pt)

structure Reads (u : P → ℝ) (h : Fn n) : Prop where
  tame : u ∈ F.Tame
  flat : F.Flat l (u - F.z * h.1 ∘ pt)

def short (x : Point n) : Set (Idx n → ℂ) :=
  {a | ∃ (s : Bool) (f : Fn n), (F.Above l 1 fun p => -(F.z p * (f.1 (pt p) - f.1 x) ^ 2)) ∧ derivLinearMap x s f = a}

structure Maps (x : Point n) (g : F.coords) (K : ℝ) where
  Φ : ExteriorFockSpace (Idx n) →ₗ[ℝ] F.Local l
  Ψ : ExteriorFockSpace (Idx n) × ExteriorFockSpace (Idx n) × ExteriorFockSpace (Idx n) →ₗ[ℝ] F.Local l
  even {m : ℕ} {u : Fin m → P → ℝ} {k : Fin m → Fn n} (c : ℂ) : (∀ i, F.Reads l pt (u i) (k i)) → Φ (c • hessProd k x) = c.re • F.cls l (∏ i, X (u i))
  odd {m : ℕ} {u : Fin (m + 1) → P → ℝ} {k : Fin (m + 1) → Fn n} {f : F.coords} {h : Fn n} (c : ℂ) : (∀ i, F.Reads l pt (u i) (k i)) → f.1 =ᶠ[l] h.1 ∘ pt →
    F.co l g * Φ (c • jet (monomial h k) x).1 + Ψ (c • jet (monomial h k) x).2 = c.re • (F.co l (g * f) * F.cls l (∏ i, X (u i)))
  even_le {m : ℕ} {w c} : Size (F.short l pt x) (2 * m) w c → ‖Φ w‖ ≤ c * K ^ m
  odd_le {m : ℕ} {w : _ × _ × _} {c} : Size (F.short l pt x) (2 * m + 3) w.1 c → Size (F.short l pt x) (2 * m + 3) w.2.1 c →
    Size (F.short l pt x) (2 * m + 4) w.2.2 c → ‖Ψ w‖ ≤ 3 * (c * K ^ (m + 2))

variable {F l pt} {x : Point n}

theorem LeafAt.flat_of (a : F.LeafAt l pt x) {h} (z : hessianLinearMap x h = 0) : F.Flat l (F.z * h.1 ∘ pt) :=
  a.flat h (by rw [hessian_eq (smooth h), show hessianMatrix (cx h) x = 0 from z]; simp [by₂])

variable (F l pt x) in
def AtLeast (H : Idx n → Idx n → ℂ) (c : ℝ) : Prop := ∃ q : Fn n, hessianLinearMap x q = H ∧ F.Above l c (F.z * q.1 ∘ pt)

theorem AtLeast.add {H H' c d} : F.AtLeast l pt x H c → F.AtLeast l pt x H' d → F.AtLeast l pt x (H + H') (c + d) := fun ⟨q, a, b⟩ ⟨r, c, d⟩ =>
  ⟨q + r, by rw [(hessianLinearMap x).map_add, a, c], (b.add d).congr (.of_forall fun p => by simp [mul_add]) le_rfl⟩

theorem AtLeast.smul {H c} (h : F.AtLeast l pt x H c) (s : ℝ) (p : 0 ≤ s := by positivity) : F.AtLeast l pt x (s • H) (s * c) :=
  let ⟨q, a, b⟩ := h; ⟨s • q, by rw [(hessianLinearMap x).map_smul, a], (b.smul p).congr (.of_forall fun p => by simp [mul_left_comm]) le_rfl⟩

theorem LeafAt.above (a : F.LeafAt l pt x) {q c} : F.AtLeast l pt x (-hessianLinearMap x q) c → F.Above l (c + 1) (-(F.z * q.1 ∘ pt)) := fun ⟨r, e, b⟩ =>
  (b.add ((a.flat_of (h := q + r) (by rw [(hessianLinearMap x).map_add, e, add_neg_cancel])).2 1 one_pos)).congr (.of_forall fun p => by simp; ring) le_rfl

theorem LeafAt.pos (a : F.LeafAt l pt x) {v} (m : v ∈ horizontal x) : F.AtLeast l pt x (cross v (quat v)) 1 := by
  obtain ⟨⟨i, hi⟩, j, hj⟩ := And.intro (Function.ne_iff.1 a.p_ne) (Function.ne_iff.1 a.α_ne)
  obtain ⟨h, k⟩ := exists_square hi hj m
  obtain ⟨f, e⟩ := a.coord (centre x h)
  exact ⟨_, (hessL_sq h).trans k, ((semi_sq (by simpa only [centre_apply, sub_self] using (a.tendsto _).congr' e.symm)).smul (c := 2⁻¹)
    (by simp) 1 one_pos).congr (e.mono fun p e => by simp [e]; ring) le_rfl⟩

variable (F l pt x) in
def shorts (j : ℕ) := {a | a ∈ horizontal x ∧ F.AtLeast l pt x (-cross a (quat a)) (5 ^ j)}

theorem quat_shorts {j a} (m : a ∈ F.shorts l pt x j) : quat a ∈ F.shorts l pt x j := ⟨quat_mem m.1, by
  rw [show cross (quat a) (quat (quat a)) = cross a (quat a) by ext; simp [cross]; ring]; exact m.2⟩

theorem short_subset : F.short l pt x ⊆ F.shorts l pt x 0 := by
  rintro _ ⟨s, f, h, rfl⟩
  have : derivLinearMap x false f ∈ F.shorts l pt x 0 := ⟨der_mem (smooth f) (phase_invariant f) _, -((2⁻¹ : ℝ) • (centre x f * centre x f)),
    by rw [(hessianLinearMap x).map_neg, hessL_sq, derL_true_eq_quat], (h.smul (c := 2⁻¹) (by simp)).congr (.of_forall fun p => by simp [centre_apply]; ring) (by norm_num)⟩
  cases s
  exacts [this, derL_true_eq_quat f ▸ quat_shorts this]

theorem LeafAt.comb (h : F.LeafAt l pt x) (j) (a) (p : a ∈ F.shorts l pt x j) (b) (q : b ∈ F.shorts l pt x j) (c d : ℂ) (hc : ‖c‖ ≤ 1) (hd : ‖d‖ ≤ 1) :
    c • a + d • b ∈ F.shorts l pt x (j + 1) := by
  have m := Submodule.smul_mem _ c p.1
  have n := Submodule.smul_mem _ d q.1
  obtain ⟨r, e, k⟩ := ((p.2.smul (2 * ‖c‖ ^ 2)).add (q.2.smul (2 * ‖d‖ ^ 2))).add (h.pos (sub_mem m n))
  refine ⟨add_mem m n, r, ?_, k.congr .rfl (by grw [hc, hd]; linarith [one_le_pow₀ (n := j) (a := (5 : ℝ)) (by simp), pow_succ (5 : ℝ) j])⟩
  simp only [e, mul_smul, smul_neg, ← cross_smul, map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply]
  module

set_option maxHeartbeats 800000 in
theorem LeafAt.nonempty_maps (a : F.LeafAt l pt x) {g : F.coords} {t G} (lim : Tendsto g.1 l (𝓝 t)) (ht : |t| ≤ 1) (hG : 0 ≤ G)
    (dom : F.Above l G (-(F.z * (g - t • 1).1 ^ 2))) : Nonempty (F.Maps l pt x g (2 * ((27 + G) * F.K + 1))) := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 a.p_ne
  obtain ⟨j, hj⟩ := Function.ne_iff.1 a.α_ne
  choose rep e using a.coord
  obtain ⟨cl, hcl⟩ : ∃ cl : F.coords → Fn n →ₗ[ℝ] F.Local l, ∀ k h, cl k h = F.co l (k * rep h) := ⟨fun k =>
    { toFun h := F.co l (k * rep h)
      map_add' h h' := (co_congr (by filter_upwards [e h, e h', e (h + h')] with p a b c; simp [a, b, c, mul_add])).trans ((F.co l).map_add ..)
      map_smul' c h := (co_congr (by filter_upwards [e h, e (c • h)] with p a b; simp [a, b, mul_left_comm])).trans ((F.co l).map_smul ..) }, fun _ _ => rfl⟩
  obtain ⟨cen, val, hess⟩ : ∃ cen : Fn n →ₗ[ℝ] Fn n, (∀ h y, (cen h).1 y = h.1 y - h.1 x) ∧
    ∀ h, hessianLinearMap x ((2⁻¹ : ℝ) • (cen h * cen h)) = cross (derivLinearMap x false h) (derivLinearMap x true h) := ⟨centre x, centre_apply, hessL_sq⟩
  have zero (h) : Tendsto (rep (cen h)).1 l (𝓝 0) := by simpa only [val, sub_self] using (a.tendsto (cen h)).congr' (e _).symm
  have lim' : Tendsto (g - t • 1).1 l (𝓝 0) := (tendsto_sub_nhds_zero_iff.2 lim).congr (by simp)
  have sq (h) : cl 1 ((2⁻¹ : ℝ) • (cen h * cen h)) = (2⁻¹ : ℝ) • F.co l (rep (cen h) * rep (cen h)) := by
    rw [(cl 1).map_smul, hcl]
    exact congrArg _ (co_congr (by filter_upwards [e (cen h), e (cen h * cen h)] with p a b; simp [a, b]))
  have K := F.K_pos
  obtain ⟨Φ, Ψ₁, Ψ₂, even, odd, size⟩ := exists_real hi hj (cl 1) (cl (g - t • 1) ∘ₗ cen)
    (fun h z => (hcl ..).trans (((a.flat_of z).congr ((e h).mono fun p e => by simp [e])).cls (1 * rep h).2.one))
    (fun h z => (hcl _ (cen h)).trans (co_mul (zero h) lim' (((a.flat_of ((hess h).trans (by simp [z]))).2.smul zero_le_two).congr
      ((e (cen h)).mono fun p e => by simp [e]; ring))))
    (fun h => ⟨_, hess h, by rw [sq, smul_pow, co_sq (zero h), smul_zero], by
      rw [sq, LinearMap.comp_apply, hcl, mul_smul_comm, co_mixed (zero h) lim', smul_zero]⟩)
    (F.shorts l pt x) (K := (27 + G) * F.K + 1) (le_add_of_nonneg_left (by positivity))
    (by simpa using norm_cls_le (l := l) (one_mem _) univ_mem (F.bound_const 1)) (fun j a m => ⟨m.1, quat_shorts m⟩) a.comb
    (fun v m => by
      obtain ⟨q, r, k⟩ := a.pos m.1
      refine ⟨q, r, ?_⟩
      rw [hcl]
      exact (norm_X_le (c := 27 + G) (1 * rep q).2.one (by positivity) (k.congr ((e q).mono fun p e => by simp [e]) (by linarith))
        ((a.above (r ▸ m.2)).congr ((e q).mono fun p e => by simp [e]) (by linarith))).trans (by simp))
    (fun f m => by
      have b := (a.above (q := (2⁻¹ : ℝ) • (cen f * cen f)) (by rw [hess, derL_true_eq_quat]; exact m.2)).add (dom.smul (c := 2⁻¹) (by simp))
      have s (c : ℝ) := b.add ((semi_sq (l := l) (f := g - t • 1 + c • rep (cen f))
        ((lim'.add ((zero f).const_mul c)).mono_right (by simp))).smul (c := 2⁻¹) (by simp) 1 one_pos)
      rw [LinearMap.comp_apply, hcl]
      exact (norm_X_le (c := 27 + G) ((g - t • 1) * rep (cen f)).2.one (by positivity)
        ((s 1).congr ((e (cen f)).mono fun p e => by simp [e]; ring) (by linarith))
        ((s (-1)).congr ((e (cen f)).mono fun p e => by simp [e]; ring) (by linarith))).trans (by simp))
  have prod {m} {u : Fin m → P → ℝ} {k : Fin m → Fn n} (h : ∀ i, F.Reads l pt (u i) (k i)) : ∏ i, cl 1 (k i) = F.cls l (∏ i, X (u i)) := by
    rw [map_prod]
    exact Finset.prod_congr rfl fun i _ => (hcl ..).trans (((h i).2.congr ((e (k i)).mono fun p e => by simp [e])).cls_eq (h i).1 (1 * rep (k i)).2.one).symm
  refine ⟨Φ, Ψ₁.coprod (Ψ₂.coprod (t • Φ)), fun c h => by rw [even, prod h], fun {m u k f h} c read eq => ?_,
    fun s => (size ..).1 (s.mono short_subset), fun {m w c} p q r => ?_⟩
  · have r := even c (Fin.cons h k)
    rw [Fin.prod_univ_succ, hessProd_succ] at r
    simp only [Fin.cons_zero, Fin.cons_succ, prod read] at r
    have s : F.co l (g * f) = h.1 x • F.co l g + cl (g - t • 1) (cen h) + t • cl 1 h := by
      trans F.co l (g * f + (t * h.1 x) • 1)
      · rw [(F.co l).map_add, (F.co l).map_smul, co_one, smul_zero, add_zero]
      rw [hcl, hcl, ← (F.co l).map_smul, ← (F.co l).map_smul, ← (F.co l).map_add, ← (F.co l).map_add]
      exact co_congr (by filter_upwards [e h, e (cen h), eq] with p a b c; simp [a, b, c, val]; ring)
    simp only [jet_monomial, Prod.smul_mk, smul_comm c (h.1 x), LinearMap.coprod_apply, LinearMap.smul_apply]
    rw [← add_assoc (Ψ₁ _), odd, Φ.map_smul, even, show hessianLinearMap x h = hessianMatrix (cx h) x from rfl, r, s, prod read, LinearMap.comp_apply]
    simp only [Algebra.smul_def (A := F.Local l)]; ring
  · refine (norm_add_le_of_le ((size ..).2 (p.mono short_subset)).1 (norm_add_le_of_le ((size ..).2 (q.mono short_subset)).2
      (((norm_smul t _).trans_le (mul_le_of_le_one_left (norm_nonneg _) ht)).trans ((size (m + 2) ..).1 (r.mono short_subset))))).trans_eq (by ring)

theorem Maps.computes {g K} {u : Fin m → P → ℝ} {k : Fin m → Fn n} (M : F.Maps l pt x g K) (h : ∀ i, F.Reads l pt (u i) (k i)) :
    M.Φ (hessProd k x) = F.cls l (∏ i, X (u i)) := by simpa using M.even 1 h

variable (F l pt) in
inductive Length (x : Point n) (m : ℕ) : ExteriorFockSpace (Idx n) → ℝ → Prop
  | zero : Length x m 0 0
  | prod {u : Fin m → P → ℝ} {k : Fin m → Fn n} (a : ℝ) : (∀ i, F.Reads l pt (u i) (k i)) → (∀ i, F.Above l 1 (u i) ∧ F.Above l 1 (-u i)) →
    Length x m (a • hessProd k x) |a|
  | add {v w a b c} : Length x m v a → Length x m w b → a + b ≤ c → Length x m (v + w) c

theorem Length.norm_le {g K w c} (h : F.Length l pt x (m + 1) w c) (M : F.Maps l pt x g K) : ‖M.Φ w‖ ≤ c * F.K ^ (m + 1) := by
  induction h with
  | zero => simp
  | prod a r d =>
    rw [map_smul, M.computes r, norm_smul, map_prod]
    refine mul_le_mul_of_nonneg_left ((Finset.norm_prod_le' _ Finset.univ_nonempty _).trans ?_) (abs_nonneg a)
    rw [← Fin.prod_const]
    gcongr with i
    simpa using norm_X_le (r i).1 one_pos (d i).1 (d i).2
  | add _ _ le p q =>
    rw [map_add]
    exact (norm_add_le_of_le p q).trans (by rw [← add_mul]; exact mul_le_mul_of_nonneg_right le (pow_pos F.K_pos _).le)

theorem Concave.norm_le_length {Z} (z : F.Concave Z) {ι} [Fintype ι] (a : ι → ℝ) (u : ι → Fin (m + 1) → P → ℝ) {c} (p : 0 ≤ c)
    (tame : ∀ j i, u j i ∈ F.Tame) (h : ∀ U : Ultrafilter P, (∀ᶠ p in U, 0 < Z p) → ∃ (pt : P → Point n) (x : _) (k : ι → Fin (m + 1) → Fn n),
      F.LeafAt (F.near Z U) pt x ∧ (∀ j i, F.Reads (F.near Z U) pt (u j i) (k j i)) ∧
      F.Length (F.near Z U) pt x (m + 1) (∑ j, a j • hessProd (k j) x) c) :
    ∀ᶠ T in F.theories, ∀ b χ, T.IsTest (T.LiesOn Z) b χ →
      T.IsTest (T.LiesOn Z) (c * F.K ^ (m + 1) * b * 4 ^ F.C) (T.op (∑ j, a j • ∏ i, X (u j i)) χ) := by
  refine z.norm_le (sum_mem fun j _ => F.polys.smul_mem (prod_mem fun i _ => X_mem (tame j i)) _) (mul_nonneg p (pow_pos F.K_pos _).le) fun U m => ?_
  obtain ⟨pt, x, k, leaf, r, len⟩ := h U m
  obtain ⟨M⟩ := leaf.nonempty_maps (g := 0) (t := 0) tendsto_const_nhds (by simp) zero_le_one (by simpa using semi_zero 1 one_pos)
  simpa only [map_sum, map_smul, M.computes (r _)] using len.norm_le M

end Setup

end FormsAsCovers.Infinity.Norm
