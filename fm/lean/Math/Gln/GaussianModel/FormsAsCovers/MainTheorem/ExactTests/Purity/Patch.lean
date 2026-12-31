import Gln.GaussianModel.FormsAsCovers.MainTheorem.ExactTests.Purity.LabelExtension
import Gln.GaussianModel.FormsAsCovers.MainTheorem.ExactTests.Height.Statement
import Gln.GaussianModel.FormsAsCovers.MainTheorem.ExactTests.GroupContinuity.SlopeBound

noncomputable section
namespace FormsAsCovers.Summit.Exact.Pure
open Filter Topology FormsAsCovers.Near FormsAsCovers.Tests FormsAsCovers.Tests.Space FormsAsCovers.Tests.Sheaves
open FormsAsCovers.Near.Copy (whole)
open FormsAsCovers.Tests.Flat (Label)
open FormsAsCovers.Infinity.True.Wall (Data)
open Grand.Limit (Divisors IsConvex)
open MvPolynomial (X)
variable {P ι : Type} [Divisors P] {n m i : ℕ} {κ : TheoryConstantsCost} {z W e u v E D : P → ℝ} {g : P → Label n} {Θ : Tests.Poly P} {T : Sheaves P} {K : ℝ}

variable (κ z W E Θ T) in
structure Tidy : Prop where
  fit : Fit κ T
  dom : T.Dom 1 z
  edge : ∀ η > 0, ∃ l : ℕ, NormOn T (fun M => (T.LiesOn z M ∧ KilledByDominatedDivisor T 1 E M) ∧ T.LiesOn (W - (l : ℝ) • z) M) Θ η

theorem slight_low {𝓘 : Filter ι} {F} (band : IsBand (whole P) z W) (dz : z ∈ (whole P).Div) (pz : 0 ≤ z) (dv : v ∈ (whole P).Div) (pv : 0 ≤ v) (pK : 0 < K) (low : v ≤ K • z) (le : v ≤ K • E) :
    ∀ᶠ T in (whole P).rich, Tidy κ z W E Θ T → (fun _ => X v * Θ) ∈ slight z W T 𝓘 F := by
  have d (l : ℕ) := Space.inf_div dv (Submodule.smul_mem _ K (Space.sup_div (band.deep l) (zero_mem _)))
  filter_upwards [eventually_div dz, eventually_countable_forall.2 fun l => (eventually_div (d l)).and <| (Times.of (Θ := Θ) dv).op_eq (.of (d l)) (band.deep (l + 1 : ℕ))
    fun p (x : 0 < W p - (l + 1 : ℕ) * z p) => (min_eq_left ((low p).trans (mul_le_mul_of_nonneg_left (le_max_of_le_left (show z p ≤ W p - l * z p by push_cast at x; linarith)) pK.le))).symm]
    with T mz each tidy ε pε
  obtain ⟨η, pη, small⟩ := exists_pos_mul_lt pε (K / 2 * Slope.slopeBoundConstant T)
  obtain ⟨l, edge⟩ := tidy.edge η pη
  have pos : 0 ≤ v ⊓ K • ((W - (l : ℝ) • z) ⊔ 0) := le_inf pv (smul_nonneg pK.le le_sup_right)
  obtain ⟨R, one, dom⟩ := Sheaves.exists_dom (each l).1
  have pR := inv_pos.2 (one_pos.trans_le one)
  have lies {u N} (k : ∀ p, 0 < min (v p) (K * max (W p - l * z p) 0) → min (v p) (K * max (W p - l * z p) 0) ≤ K * u p) (on : T.LiesOn (R⁻¹ • (v ⊓ K • ((W - (l : ℝ) • z) ⊔ 0))) N) :
      T.LiesOn u N := (on.of_smul pR.le).of_le K k
  have firm {u M} k (kills : T.Kills _ M) : KilledByDominatedDivisor T 1 u M := ⟨_, smul_nonneg pR.le pos, (dom.smul (abs_of_pos pR).le).mono inv_mul_le_one, kills, fun _ => lies k⟩
  have slants := Slope.NormThin.isBoundedBySlope_of_normThin (Θ := Θ) ⟨R⁻¹, pR, fun _ _ t _ k => edge t ⟨⟨(firm (fun p _ => min_le_of_left_le (low p)) k).liesOn, firm (fun p _ => min_le_of_left_le (le p)) k⟩,
    (firm (fun p x => min_le_of_right_le (congrArg (K * ·) (max_eq_left (le_of_lt (by simpa [pK] using (lt_min_iff.1 x).2)))).le) k).liesOn⟩⟩
    tidy.fit ⟨(each l).1, pos⟩ ⟨mz, pz⟩ pη.le pK fun p => min_le_of_left_le (low p)
  refine eventually_curry_iff.2 <| .of_forall fun a => eventually_curry_iff.2 <| (eventually_ge_atTop (l + 1)).mono fun k big => Eventually.mono slants fun δ h χ M t on => ?_
  have := T.mass_nonneg M; have := slope_nonneg (T := T) (δ := δ) (M := M) (z := z)
  grw [(each l).2 t (on.mono fun p _ => min_le_of_right_le (sub_le_sub_left (mul_le_mul_of_nonneg_right (Nat.cast_le.2 big) (pz p)) _)), h χ M t]
  nlinarith

variable {S : Data (whole P)} {G : Grid S.F.z S.W} {𝓘 : Filter (Sigma G.J)} {o : Sigma G.J → Label n}

theorem cls_fibre (dv : v ∈ (whole P).Div) (off : ∀ p, S.F.z p = 0 → v p = 0) : (whole P).cls D v * (whole P).cls D S.F.z = 0 := by
  obtain ⟨u, up, dn, eq⟩ := S.F.unit
  have du : u ∈ (whole P).Div := Space.mem_div up
  have e p : S.F.z p = max (u p) 0 := (congrFun eq p).symm
  have flat : (whole P).cls D u = 0 := cls_flat ⟨⟨u, up, fun _ _ => rfl⟩, -u, dn, fun _ _ => rfl⟩ du
  rw [← sub_zero ((whole P).cls D S.F.z), ← flat, ← cls_sub S.F.dom.div du, flat]
  exact cls_mul (fun p _ => (le_total (u p) 0).imp (fun l => off p ((e p).trans (max_eq_right l))) fun l => sub_eq_zero.2 ((e p).trans (max_eq_left l))) dv (sub_mem S.F.dom.div du)

theorem slight_edge {w : Wide S.F.z S.W e g} {Q} (h : IsHeight S.F.z S.W E g Θ Q) (follows : w.Follows G) (sub : E ≤ e) (fine : 𝓘 ≤ G.fine)
    (base : ∀ᶠ a in 𝓘, ∃ p, 0 < G.F a p ∧ 0 < E p ∧ g p = o a) (du : u ∈ (whole P).Div) (pu : 0 ≤ u) (pK : 0 < K) (le : u ≤ K • E) :
    ∀ᶠ T in (whole P).rich, Tidy κ S.F.z S.W E Θ T → (fun a => X u * (Θ - X S.F.z * Q (o a))) ∈ slight S.F.z S.W T 𝓘 G.F := by
  have dv := Space.inf_div du (Submodule.smul_mem _ K S.F.dom.div)
  obtain ⟨H, cH, h⟩ := h κ _ (sub_mem du dv) (sub_nonneg.2 inf_le_left) ⟨K, fun p => show u p - min (u p) (K * S.F.z p) ≤ K * max (E p - S.F.z p) 0 by
    rw [mul_max_of_nonneg _ _ pK.le, mul_sub, mul_zero, ← max_sub_sub_left, sub_self, max_comm]; gcongr; exact le p⟩
  choose r tames pr using fun k : ℕ × ℕ => ((h (k.1 + 1) (by simp) _ (Nat.one_div_pos_of_nat (n := k.2))).and self_mem_nhdsWithin).exists
  choose! p fp ep same using fun a (x : ∃ p, 0 < G.F a p ∧ 0 < E p ∧ g p = o a) => x
  filter_upwards [eventually_div (mem_div (Y := whole P) cH), slight_low (κ := κ) (Θ := Θ) (𝓘 := 𝓘) (F := G.F) S.band S.F.dom.div S.F.nonneg dv (le_inf pu (smul_nonneg pK.le S.F.nonneg)) pK inf_le_right (inf_le_left.trans le),
    eventually_countable_forall.2 fun k => eventually_countable_forall.2 fun a => eventually_all.2 fun x => eventually_imp_distrib_left.2 (tames k _ (ep a x) _ (G.div a)),
    eventually_slight (z := S.F.z) (W := S.W) (𝓘 := 𝓘) (θ := fun a => X u * (Θ - X S.F.z * Q (o a)))
      (ξ := (fun a => X (u - u ⊓ K • S.F.z) * (Θ - X S.F.z * Q (o a))) + fun _ => X (u ⊓ K • S.F.z) * Θ) G.div (.of_forall fun a => by
      simp only [Pi.add_apply, map_add, map_mul, map_sub, mk_X, cls_sub du dv]
      linear_combination -(whole P).toChow (G.F a) (Q (o a)) * cls_fibre (S := S) (D := G.F a) dv fun p e => by simpa [e] using pu p)] with T mem low tames eq tidy
  refine eq (add_mem (fun ε pε => ?_) (low tidy))
  obtain ⟨⟨R, -, dom⟩, k, small⟩ := And.intro (Sheaves.exists_dom mem) (exists_nat_one_div_lt pε)
  refine (deeper_pos (T := T) (z := S.F.z)).mp (eventually_curry_iff.2 ?_)
  filter_upwards [fine (follows _ (pr (⌊R⌋₊, k))), base] with a near x
  refine eventually_curry_iff.2 <| (tames (⌊R⌋₊, k) a x (fun q f e => (w.same q (e.trans_le (sub q))).1 ▸ (near _ q (fp a x) ((ep a x).trans_le (sub _)) f).2) tidy.fit
    (dom.mono (Nat.lt_floor_add_one R).le).2).mono fun l h => h.mono fun δ h pos χ M t on => ?_
  rw [same a x] at h
  exact (h χ M t on).trans (mul_le_mul_of_nonneg_right small.le (pos M))

variable {π : Arch.Patches P} [Fintype ι] {ω : Label n → ℝ} {φ : ι → Label n → ℝ} {Q : ι → Tests.Poly P}

set_option maxHeartbeats 400000 in
theorem exists_slight (h : IsPatch S π m i) {w : Wide S.F.z S.W (π.e i) g} (follows : w.Follows G) (narrow : G.Narrows (π.e i)) (sub : π.G i ≤ π.e i)
    (height : IsHeight S.F.z S.W (π.G i) g (π.Θ i) fun y => ∑ d, φ d y • Q d) (eq : π.w i = ω ∘ g) (mild : IsMild ω ∧ ∀ d, IsMild (ω * φ d) ∧ ∀ y, |φ d y| ≤ 1)
    (dD : D ∈ (whole P).Div) (pD : 0 ≤ D) (half : ∀ p, 2 * D p ≤ max (S.W p) 0) (dw : ω ∘ g * (D ⊓ π.e i) ∈ (whole P).Div) (dφ : ∀ d, (ω * φ d) ∘ g * (D ⊓ π.e i) ∈ (whole P).Div) :
    ∃ (o : Sigma G.J → Label n) (c : _ → ℝ), (∀ a, |c a| ≤ 1) ∧ ∀ᶠ T in (whole P).rich, Tidy κ S.F.z S.W (π.G i) (π.Θ i) T →
      (fun a => π.cycle D i - X S.F.z * ∑ d, X ((ω * φ d) ∘ g * (D ⊓ π.e i)) * Q d - c a • (X D * (π.Θ i - X S.F.z * ∑ d, φ d (o a) • Q d))) ∈ slight S.F.z S.W T G.fine G.F := by
  classical
  let tube : Set _ := {a | ∃ p, 0 < G.F a p ∧ 0 < π.e i p}; let edge : Set _ := {a | ∃ p, 0 < G.F a p ∧ 0 < π.G i p}; let core : Set _ := {a | ∀ p, 0 < G.F a p → D p ≤ π.e i p}
  have pick a : ∃ y, (a ∈ tube → ∃ p, 0 < G.F a p ∧ 0 < π.e i p ∧ g p = y) ∧ (a ∈ edge → ∃ p, 0 < G.F a p ∧ 0 < π.G i p ∧ g p = y) := by
    by_cases x : a ∈ edge
    · exact x.elim fun p k => ⟨_, fun _ => ⟨p, k.1, k.2.trans_le (sub p), rfl⟩, fun _ => ⟨p, k.1, k.2, rfl⟩⟩
    by_cases y : a ∈ tube
    exacts [y.elim fun p k => ⟨_, fun _ => ⟨p, k.1, k.2, rfl⟩, (absurd · x)⟩, ⟨0, (absurd · y), (absurd · x)⟩]
  choose o inside rim using pick
  refine ⟨o, fun a => if a ∈ core then ω (o a) else 0, fun a => by dsimp only; split_ifs; exacts [mild.1.le _, by simp], ?_⟩
  have pe : 0 ≤ π.e i := h.edge.nonneg.trans sub
  have du : D ⊓ π.e i ∈ (whole P).Div := Space.inf_div dD h.valid.3.1
  have freeze {ψ} (mild : IsMild ψ) (d : ψ ∘ g * (D ⊓ π.e i) ∈ (whole P).Div) : ∀ᶠ T in (whole P).rich, Tidy κ S.F.z S.W (π.G i) (π.Θ i) T →
      (fun a => X (ψ ∘ g * (D ⊓ π.e i)) - ψ (o a) • X (D ⊓ π.e i)) ∈ slight S.F.z S.W T G.fine G.F := by
    filter_upwards [follows.freeze κ S.band mild du (le_inf pD pe) (le_inf inf_le_right (inf_le_left.trans fun p => (le_mul_of_one_le_left (pD p) one_le_two).trans (half p))) d
      (inf_le_left (b := 𝓟 tube)) (eventually_inf_principal.2 (.of_forall inside)),
      eventually_slight (z := S.F.z) (W := S.W) (𝓘 := G.fine ⊓ 𝓟 tubeᶜ) (θ := fun a => X (ψ ∘ g * (D ⊓ π.e i)) - ψ (o a) • X (D ⊓ π.e i)) (ξ := 0) G.div <|
        eventually_inf_principal.2 <| .of_forall fun a off => by
          have zero p (f : 0 < G.F a p) : (D ⊓ π.e i) p = (0 : P → ℝ) p := le_antisymm (min_le_of_right_le (not_lt.1 fun x => off ⟨p, f, x⟩)) (le_inf pD pe p)
          simp [cls_congr zero du (zero_mem _), cls_congr (u := ψ ∘ g * (D ⊓ π.e i)) (v := 0) (fun p f => mul_eq_zero_of_right _ (zero p f)) d (zero_mem _), Algebra.smul_def]] with T x y tidy
    exact slight_cases tube (x tidy.1 tidy.2) (y (zero_mem _))
  let θ a := π.Θ i - X S.F.z * ∑ d, φ d (o a) • Q d
  have dv {u} (d : u ∈ (whole P).Div) := Space.inf_div (Space.sup_div d (zero_mem _)) (Submodule.smul_mem _ (2 : ℝ) (Infinity.Norm.Setup.tame_div h.edge.tame))
  have pv (u : P → ℝ) := le_inf (le_sup_right (a := u)) (smul_nonneg (zero_le_two (α := ℝ)) h.edge.nonneg)
  have outer {u} (d : u ∈ (whole P).Div) : ∀ᶠ T in (whole P).rich, Tidy κ S.F.z S.W (π.G i) (π.Θ i) T → (X ((u ⊔ 0) ⊓ (2 : ℝ) • π.G i) * θ ·) ∈ slight S.F.z S.W T G.fine G.F := by
    filter_upwards [slight_edge (κ := κ) height follows sub (inf_le_left (b := 𝓟 edge)) (eventually_inf_principal.2 (.of_forall rim)) (dv d) (pv u) two_pos inf_le_right,
      eventually_slight (z := S.F.z) (W := S.W) (𝓘 := G.fine ⊓ 𝓟 edgeᶜ) (θ := (X ((u ⊔ 0) ⊓ (2 : ℝ) • π.G i) * θ ·)) (ξ := 0) G.div <| eventually_inf_principal.2 <| .of_forall fun a off => by
        rw [map_mul, mk_X, cls_congr (v := 0) (fun p f => (pv u p).antisymm' (min_le_of_right_le (mul_nonpos_of_nonneg_of_nonpos zero_le_two (not_lt.1 fun x => off ⟨p, f, x⟩)))) (dv d) (zero_mem _)]
        simp] with T x y tidy
    exact slight_cases edge (x tidy) (y (zero_mem _))
  filter_upwards [freeze mild.1 dw, eventually_all.2 fun d => freeze (mild.2 d).1 (dφ d), outer dw, outer (neg_mem dw),
    eventually_slight (z := S.F.z) (W := S.W) (𝓘 := G.fine) (θ := fun a => if a ∈ core then ω (o a) • ((X (D ⊓ π.e i) - X D) * θ a) else X (ω ∘ g * (D ⊓ π.e i)) * θ a)
      (ξ := fun a => (if a ∈ core then 0 else 1 : ℝ) • (X ((ω ∘ g * (D ⊓ π.e i) ⊔ 0) ⊓ (2 : ℝ) • π.G i) * θ a - X ((-(ω ∘ g * (D ⊓ π.e i)) ⊔ 0) ⊓ (2 : ℝ) • π.G i) * θ a)) G.div <| by
      filter_upwards [narrow 4⁻¹ (by simp), G.deep S.F.nonneg 0] with a narrow deep
      split_ifs with x
      · simp [Algebra.smul_def, cls_congr (u := D ⊓ π.e i) (v := D) (fun p f => min_eq_left (x p f)) du dD]
      obtain ⟨q, fq, lt⟩ : ∃ q, 0 < G.F a q ∧ π.e i q < D q := by simpa [core] using x
      rw [one_smul, ← sub_mul, map_mul, map_mul, map_sub _ (X _), mk_X, mk_X, mk_X, ← cls_sub (dv dw) (dv (neg_mem dw)), cls_congr (fun p f => ?_) dw (sub_mem (dv dw) (dv (neg_mem dw)))]
      refine (by clear * -; grind : ∀ a b : ℝ, |a| ≤ b → a = min (max a 0) b - min (max (-a) 0) b) _ _ ?_
      have pW {p} (f : 0 < G.F a p) := f.trans_le (deep p f).1
      have top {p} (f : 0 < G.F a p) := (half p).trans_eq (max_eq_left (pW f).le)
      have le : π.e i p ≤ 3 / 4 * S.W p := (div_le_iff₀ (pW f)).1 <| (by clear * -; unfold clip; grind : ∀ a b, |clip a - clip b| ≤ 4⁻¹ → b ≤ 2⁻¹ → a ≤ 3 / 4) _ _ (narrow p q f fq)
        ((div_le_iff₀ (pW fq)).2 (by linarith [top fq]))
      have pos : 0 ≤ min (D p) (π.e i p) := le_inf pD pe p
      have := h.abs_le (p := p) (a := min (D p) (π.e i p) / 2) (by rw [abs_of_nonneg (by positivity)]; linarith [min_le_right (D p) (π.e i p)])
        fun _ => by rw [abs_of_nonneg (by positivity)]; linarith [min_le_left (D p) (π.e i p), top f]
      rwa [← mul_div_assoc, abs_div, abs_two, div_le_iff₀' two_pos, eq] at this] with T first each plus minus main tidy
  have times := sub_mem (slight_mul (first tidy) (π.Θ i)) (sum_mem (t := .univ) fun d _ => slight_smul (slight_mul (first tidy) (X S.F.z * Q d)) fun a => (mild.2 d).2 (o a))
  convert add_mem (sub_mem (sub_mem (slight_mul (first tidy) (π.Θ i)) (sum_mem (t := .univ) fun d _ => slight_mul (each d tidy) (X S.F.z * Q d)))
    (slight_smul (c := fun a => if a ∈ core then 0 else 1) (B := 1) times fun _ => by split_ifs <;> simp))
    (main (slight_smul (B := 1) (sub_mem (plus tidy) (minus tidy)) fun _ => by split_ifs <;> simp)) using 1
  funext a
  have x (u v : Tests.Poly P) : ∑ d, φ d (o a) • (u * (v * Q d)) = u * v * ∑ d, φ d (o a) • Q d := by simp only [Finset.mul_sum, mul_smul_comm, mul_assoc]
  have y (u : ι → Tests.Poly P) (v t : Tests.Poly P) : ∑ d, (u d - (ω * φ d) (o a) • v) * (t * Q d) = t * ∑ d, u d * Q d - ω (o a) • (v * t * ∑ d, φ d (o a) • Q d) := by
    simp only [Algebra.smul_def, Finset.mul_sum, ← Finset.sum_sub_distrib, Pi.mul_apply, map_mul]; exact Finset.sum_congr rfl fun _ _ => by ring
  simp only [Pi.add_apply, Pi.sub_apply, Finset.sum_apply, x, y, θ, Arch.Patches.cycle, eq]
  split_ifs <;> simp only [Algebra.smul_def, map_zero, map_one] <;> ring

end FormsAsCovers.Summit.Exact.Pure
