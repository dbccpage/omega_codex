import Gln.GaussianModel.Arakelov.Transfer.SplitProducts

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000
noncomputable section
namespace Arakelov.Transfer
open GaussianCohomology Matrix Filter Topology GaussianVarieties GaussianFoundations.Laurent RamanujanBound
open Fintype (card)
open Maass (Scale)
open GaussianFoundations (Site)
open RankTwoForms.Planes (Adm)
open MvPolynomial (monomial rename)
variable {τ : Scale} {U : Ruler} {𝔽 F R σ α : Type} [Ring 𝔽] [Norm 𝔽] [Neumann 𝔽] [OpField F] [OpField R] [Algebra Qbar F] [Algebra Qbar R] {γ : Germs F R}
  [Fintype σ] [DecidableEq σ] {b w K d : ℕ} (ι : Link τ U b) (ρ : Realisation τ γ 𝔽) (l : Spare ⊕ σ ↪ Site) {S : Blocks} {X : Variety Qbar} [e : Embedded X S]
  (E : Expansion σ S K) (𝔉 : Digit.Frame X d) {u : U → ℕ} {g g' : U → X.G} {h : U → S.ι → ℕ} {a : S.ι → ℝ}

theorem unit_add (p q : S.ι → ℕ) : e.unit (p + q) = e.unit p + e.unit q := by simp only [Embedded.unit, ← map_add]; rfl
theorem mon_mem (j p) : Jets.mon e j p ∈ X.deg (e.unit p) := (S.axis_surjective j).elim fun c h => by simpa [Blocks.axes, Jets.mon, h] using! e.reduce_mem (S.axes_mem Qbar p c)

theorem forms_add_le {p q : S.ι → ℕ} (le : ∀ k, card (S.factor k).Var * (p k - 1) ≤ q k) {Y}
    (h : ∀ j : ∀ _, _, ∀ f ∈ S.forms Qbar (q ·), (∏ k, .X ⟨k, j k⟩ ^ p k) * f ∈ Y) : S.forms Qbar ((p + q) ·) ≤ Y := by
  refine forms_le fun m deg => ?_
  replace deg (k) : blockDegree₃ k m = p k + q k := mod_cast deg k
  choose j big using fun k => show ∃ j, p k ≤ m ⟨k, j⟩ by
    by_contra! n
    have := n 0; have := le k; have := deg k
    have : blockDegree₃ k m ≤ card (S.factor k).Var * (p k - 1) := Finset.sum_le_card_nsmul .univ _ _ fun j _ => Nat.le_sub_one_of_lt (n j)
    omega
  have app (k s) : (∑ k, Finsupp.single (⟨k, j k⟩ : S.Var) (p k)) ⟨k, s⟩ = if j k = s then p k else 0 := by
    rw [Finsupp.finsetSum_apply, Fintype.sum_eq_single k] <;> simp +contextual [Finsupp.single_apply]
  obtain ⟨n, rfl⟩ := exists_add_of_le (show ∑ k, Finsupp.single (⟨k, j k⟩ : S.Var) (p k) ≤ m from fun ⟨k, s⟩ => by rw [app]; split_ifs with x; exacts [x ▸ big k, by simp])
  convert h j _ (monomial_mem_forms (m := n) 1 fun k => congrArg _ (by simpa only [map_add, affineChart_bdeg_apply, app, Fintype.sum_ite_eq, add_right_inj] using deg k)) using 0
  rw [← one_mul (1 : Qbar), ← MvPolynomial.monomial_mul_monomial, MvPolynomial.monomial_sum_one]
  simp [← MvPolynomial.X_pow_eq_monomial]

theorem forms_le_prod {T : ℕ} (p : Fin T → S.ι → ℕ) {q : S.ι → ℕ} (le : ∀ t k, card (S.factor k).Var * (p t k - 1) ≤ q k) {Y}
    (h : ∀ j : Fin T → ∀ _, _, ∀ f ∈ S.forms Qbar (q ·), (∏ t, ∏ k, .X ⟨k, j t k⟩ ^ p t k) * f ∈ Y) : S.forms Qbar ((∑ t, p t + q) ·) ≤ Y := by
  induction T generalizing Y with
  | zero => simpa using! h default
  | succ T ih =>
    rw [Fin.sum_univ_succ, add_assoc]
    exact forms_add_le (fun k => le_add_left (le 0 k)) fun j => ih _ (le ·.succ) (Y := Y.comap (.mulLeft _ _)) fun j' => by simpa [Fin.prod_univ_succ, mul_assoc] using h (Fin.cons j j')

theorem deg_le_prod {T : ℕ} (p : Fin T → S.ι → ℕ) {q : S.ι → ℕ} (le : ∀ t k, card (S.factor k).Var * (p t k - 1) ≤ q k) {Y}
    (h : ∀ j : Fin T → _, ∀ f ∈ X.deg (e.unit q), (∏ t, Jets.mon e (j t) (p t)) * f ∈ Y) : X.deg (e.unit (∑ t, p t + q)) ≤ Y := by
  rw [Embedded.unit, e.deg_eq, Submodule.map_le_iff_le_comap]
  exact forms_le_prod p le fun j f m => by simpa using! h j _ (e.reduce_mem m)

namespace Ruler.HasRateOrEventuallyConst
variable {m : Bool} {n n' : U → ℕ}

theorem short (p : U.HasRateOrEventuallyConst m n) : RankTwoForms.Planes.Short (n <| ι ·) := by
  cases m
  exacts [p.elim fun c h => (RankTwoForms.Planes.Short.const c).mono (ι.tendsto.eventually (h.mono fun _ => le_of_eq)), p.elim fun _ h => ι.short_of_rate h.2]

theorem sub (p : U.HasRateOrEventuallyConst m n) (q : U.HasRateOrEventuallyConst m n') : U.HasRateOrEventuallyConst m fun i => n i - n' i := by
  cases m <;> obtain ⟨⟨s, p⟩, t, q⟩ := And.intro p q
  · exact ⟨s - t, (p.and q).mono (by simp +contextual)⟩
  · exact ⟨max (s - t) 0, by simp, ((Tendsto.sub p.2 q.2).max tendsto_const_nhds).congr fun i => by
      rw [← sub_div, ← zero_div (U.w i : ℝ), max_div_div_right (by simp)]; obtain l | l := le_total (n i) (n' i) <;> simp [l]⟩

theorem map (p : U.HasRateOrEventuallyConst m n) (f : ℕ → ℕ) {c : ℝ} (pos : 0 ≤ c) (h : ∀ n : ℕ, |c * n - f n| ≤ 1) : U.HasRateOrEventuallyConst m (f <| n ·) := by
  cases m <;> obtain ⟨s, p⟩ := p
  · exact ⟨f s, p.mono fun _ => congrArg f⟩
  · exact ⟨_, mul_nonneg pos p.1, (p.2.const_mul c).congr_dist (squeeze_zero (fun _ => dist_nonneg) (fun i => by
      grw [Real.dist_eq, ← mul_div_assoc, ← sub_div, abs_div, h, Nat.abs_cast]) (U.big.const_div_atTop 1))⟩

theorem mul (p : U.HasRateOrEventuallyConst m n) (c : ℕ) : U.HasRateOrEventuallyConst m (c * n ·) := p.map (c * ·) c.cast_nonneg (by simp)
theorem ite {t} (r : U.Rate n t) (p : 0 ≤ t) (c : ℕ) : U.HasRateOrEventuallyConst m fun i => if m then n i else c := by cases m; exacts [⟨c, by simp⟩, ⟨t, p, r⟩]
end Ruler.HasRateOrEventuallyConst

variable (U) in
structure Ruler.Close (b : ℕ) (u : U → ℕ) (g : U → X.G) (h : U → S.ι → ℕ) (a : S.ι → ℝ) : Prop where
  unit (i) : U.w i = b * u i
  eq : ∀ᶠ i in U.l, g i = e.unit (h i)
  pos (k) : 0 < a k
  rate (k) : if S.moving k then Tendsto (fun i => (h i k / u i : ℝ)) U.l (𝓝 (a k)) else ∀ᶠ i in U.l, h i k = ⌈a k⌉

namespace Ruler.Close
variable (c : U.Close b u g h a)
include c

theorem big : Tendsto u U.l atTop := .atTop_of_const_mul₀ b.succ_pos (tendsto_atTop_mono (fun i => by rw [c.unit]; gcongr; simp) U.tendsto)
theorem of_tendsto {n : U → ℕ} {t} (r : Tendsto (fun i => (n i / u i : ℝ)) U.l (𝓝 t)) : U.Rate n (t / b) := (r.div_const _).congr (by simp [c.unit, div_div, mul_comm])
theorem ceil {δ : ℝ} (p : 0 ≤ δ) (m) : U.HasRateOrEventuallyConst m fun i => if m then ⌈δ * u i⌉₊ else 1 :=
  .ite (c.of_tendsto ((tendsto_nat_ceil_mul_div_atTop p).comp (tendsto_natCast_atTop_atTop.comp c.big))) (by positivity) 1
theorem units (k) : U.HasRateOrEventuallyConst (S.moving k) fun i => S.units (u i) k := by simpa using! c.ceil zero_le_one (S.moving k)
theorem paced (k) : U.HasRateOrEventuallyConst (S.moving k) (h · k) := by
  have r := c.rate k; have := c.pos k
  unfold HasRateOrEventuallyConst; split_ifs at r ⊢
  exacts [⟨_, by positivity, c.of_tendsto r⟩, ⟨⌈a k⌉.toNat, r.mono (by beta_reduce; omega)⟩]

theorem near {η} (p : 0 < η) : ∀ᶠ i in U.l, ∀ k, if S.moving k then |h i k - a k * u i| ≤ η * u i else h i k = ⌈a k⌉ := eventually_all.2 fun k => by
  have r := c.rate k
  split_ifs at r ⊢
  · filter_upwards [Metric.tendsto_nhds.1 r η p, c.big.eventually_gt_atTop 0] with i d z
    rw [Real.dist_eq, div_sub' (by positivity), abs_div, div_lt_iff₀ (by positivity), Nat.abs_cast, mul_comm] at d; exact d.le
  · exact r

theorem short : ∃ g₀, Digit.ShortDeg τ.N g₀ ∧ ∀ᶠ i in τ.𝒰, g (ι i) = g₀ i := by
  choose C s using fun k => (c.paced k).short ι
  exact ⟨fun i => e.unit fun k => min (h (ι i) k) (C k * τ.N i), (Digit.ShortDeg.pi fun k => (Short.times (C k)).mono fun _ => (Int.natAbs_natCast _).trans_le (min_le_right ..)).map e.degree.toAddMonoidHom,
    ((ι.tendsto.eventually c.eq).and (eventually_all.2 s)).mono fun _ h => by simp [h]⟩

theorem each_vec : Each Admissible fun i => 𝔉.vec (g (ι i)) := fun _ m => (c.short ι).elim fun g₀ ⟨s, q⟩ =>
  DigitsOn.admissible ((digits₁_iff (f := fun i => 𝔉.vec (g₀ i))).2 (𝔉.vec_digits _ (s.comp _))) .refl ((q.and m).mono fun _ h => by beta_reduce; exact h.1 ▸ h.2)

theorem adm_cov {V : τ → Type} {f : ∀ i, V i → X.A} (h : Each Admissible f) : Entries Adm fun i => of fun v p => 𝔉.cov (g (ι i)) p (f i v) := fun x m => by
  obtain ⟨g₀, s, q⟩ := c.short ι
  obtain ⟨y, m⟩ := (skolem (P := fun i y => (∃ v, f i v = y) ∧ ∃ p, 𝔉.cov (g₀ i) p y = x i)).1 ((q.and m).mono fun i ⟨q, v, p⟩ => ⟨_, ⟨v, rfl⟩, q ▸ p⟩)
  obtain ⟨y', d, k⟩ := h y (m.mono fun _ => And.left)
  exact admissible_iff_adm.1 (DigitsOn.admissible ((digits₁_iff (f := fun i p => 𝔉.cov (g₀ i) p (y' i))).2 (𝔉.cov_digits _ (s.comp _) (d.comp _))) .refl
    ((k.and m).mono fun _ h => by simpa [h.1] using h.2.2))
end Ruler.Close

theorem _root_.Arakelov.Each.map {A B : Type} [Nonempty A] {V : τ → Type} {P : (τ → A) → Prop} {Q : (τ → B) → Prop} {f : ∀ i, V i → A} (h : Each P f) (φ : τ → A → B)
    (k : ∀ x y, P x → (∀ᶠ i in τ.𝒰, φ i (x i) = y i) → Q y) : Each Q fun i v => φ i (f i v) := fun y m =>
  have ⟨x, m⟩ := (skolem (P := fun i x => (∃ v, f i v = x) ∧ φ i x = y i)).1 (m.mono (by simp))
  k x y (h x (m.mono fun _ => And.left)) (m.mono fun _ => And.right)

include e in
theorem each_mul {V : τ → Type} {f : ∀ i, V i → X.A} {x} (h : Each Admissible f) (k : Admissible x) : Each Admissible fun i v => f i v * x i :=
  h.map (fun i y => y * x i) fun _ _ h => SumClosed.congr (RingClosed.mul h k)

namespace Expansion
variable {z : Germ Qbar σ (E.Φ × E.ν)} {p q : X.G}

def hom : X.A →ₐ[Qbar] Germ Qbar σ (E.Φ × E.ν) := e.desc E.map E.kills
@[simp] theorem hom_reduce (f) : E.hom (e.reduce f) = E.map f := AlgHom.liftOfSurjective_apply ..
theorem hom_mon (j n) : E.hom (Jets.mon e j n) = ∏ k, E.map (.X ⟨k, j k⟩) ^ n k := by simp [Jets.mon, Embedded.system]

def ex (z : Germ Qbar σ (E.Φ × E.ν)) (w : ℕ) : X.A →ₗ[Qbar] (E.Φ × E.ν) × (σ → Fin w) → Qbar := jet w ∘ₗ .mulLeft _ z ∘ₗ E.hom.toLinearMap
def mat (z) (w : ℕ) (p : X.G) := of fun v => E.ex z w (𝔉.vec p v)

theorem ex_mul (f f' : X.A) : E.ex z w (f' * f) = E.ex (z * E.hom f) w f' := congrArg (jet w) (by simp; ring)
theorem vecMul_mat (x) : x ᵥ* E.mat 𝔉 z w p = E.ex z w (∑ v, x v • 𝔉.vec p v) := by simp [vecMul_eq_sum]; rfl
theorem cov_mul {V : Type} {f : V → X.A} (h : ∀ v, f v ∈ X.deg p) : (of fun v r => 𝔉.cov p r (f v)) * E.mat 𝔉 z w p = of (E.ex z w <| f ·) :=
  funext fun v => (E.vecMul_mat 𝔉 _).trans (congrArg _ (𝔉.sum (h v)))
theorem range_mat : (E.mat 𝔉 z w p).vecMulLinear.range = (X.deg p).map (E.ex z w) := le_antisymm
  (by rintro _ ⟨x, rfl⟩; exact ⟨_, Submodule.sum_smul_mem _ _ fun _ _ => 𝔉.vec_mem .., (E.vecMul_mat 𝔉 x).symm⟩)
  (by rintro _ ⟨f, m, rfl⟩; exact ⟨_, (E.vecMul_mat 𝔉 _).trans (congrArg _ (𝔉.sum m))⟩)

theorem hom_tame (f : X.A) : E.hom f ∈ tame _ σ := by
  obtain ⟨f, rfl⟩ := e.surjective f
  rw [hom_reduce]
  induction f using MvPolynomial.induction_on with
  | C a => rw [MvPolynomial.algHom_C, MvPowerSeries.algebraMap_apply]; exact isTame_monomial ..
  | add _ _ x y => simpa using add_mem x y
  | mul_X _ v x =>
    rw [map_mul]; refine mul_mem x ((Submonoid.closure_le (S := (tame _ σ).toSubmonoid)).2 (fun z h => ?_) (E.coord v).1)
    split_ifs at h
    · obtain ⟨a, -, u, m, -, rfl⟩ := h; exact IsTame.map (Subring.mul_mem _ (isTame_monomial 0 a) (E.fibre.tame m)) _
    · obtain ⟨a, rfl⟩ := h; exact isTame_monomial ..

variable {z : U → Germ Qbar σ (E.Φ × E.ν)}

theorem adm_mat (hz : z ∈ E.fibre.powers U E.Φ) (c : U.Close b u g h a) : Entries Adm fun i => E.mat 𝔉 (z (ι i)) (U.w (ι i)) (g (ι i)) :=
  adm_jets (f := fun i v q => branch q (z (ι i) * E.hom (𝔉.vec _ v))) ι.short fun q => (c.each_vec ι 𝔉).map (fun i x => branch q (z (ι i) * E.hom x)) fun x _ m k =>
    have ⟨_, n, r⟩ := E.fibre.powers_mild ι hz q
    ⟨_, mul_mem n (branch_mem_mild q ⟨_, m.map (E.hom.toRingHom.codRestrict _ E.hom_tame), rfl⟩), (r.and k).mono fun _ h => by rw [← h.2, map_mul, ← h.1]; rfl⟩

theorem mat_mul (hz : z ∈ E.fibre.powers U E.Φ) (c : U.Close b u g h a) {h' a'} (c' : U.Close b u g' h' a') {f} (adm : Admissible f)
    (deg : ∀ᶠ i in τ.𝒰, f i ∈ X.deg (g' (ι i) - g (ι i))) (l : σ ↪ Site) (P Q) :
    ρ.legs.mat l P Q (fun i => 𝔉.mat (g (ι i)) (g' (ι i)) (f i)) * ρ.legs.mat l Q (ι.place σ _) (fun i => E.mat 𝔉 (z (ι i)) _ _) =
      ρ.legs.mat l P (ι.place σ _) fun i => E.mat 𝔉 (z (ι i) * E.hom (f i)) _ _ :=
  (ρ.legs.mat_mul _ _ _ (c'.adm_cov ι 𝔉 (each_mul (c.each_vec ι 𝔉) adm)) (E.adm_mat ι 𝔉 hz c')).trans <| ρ.legs.mat_congr _ _ <| deg.mono fun _ h =>
    (E.cov_mul 𝔉 fun _ => X.mul_mem (𝔉.vec_mem ..) h (by simp)).trans (funext fun _ => E.ex_mul ..)

variable (X) in
def terms : Submonoid (U → X.A) := (E.fibre.powers U E.Φ).comap (E.hom.toMonoidHom.compLeft U) ⊓ (admissibleSubmonoid τ X.A).comap (MonoidHom.pi fun i => Pi.evalMonoidHom (fun _ => X.A) (ι i))

variable [U.Allows S]

theorem pow_mem_terms {f : X.A} {k n} (h : E.hom f ∈ E.fibre.simple E.Φ (S.moving k)) (p : U.HasRateOrEventuallyConst (S.moving k) n) (pos : IsUnit (E.hom f) ∨ ∀ᶠ i in U.l, n i ≠ 0) : (f ^ n ·) ∈ E.terms ι X :=
  ⟨by simpa [MonoidHom.compLeft, Function.comp_def] using Fibre.pow_mem_powers h (Ruler.Allows.free k) p pos, (Digits.power (u := id) f .refl).germ (p.short ι)⟩

theorem mon_mem_terms (p : ∀ k, U.HasRateOrEventuallyConst (S.moving k) (h · k)) (j) : (Jets.mon e j <| h ·) ∈ E.terms ι X := by
  simpa [Finset.prod_fn] using! prod_mem (t := .univ) fun k _ => E.pow_mem_terms ι (f := e.reduce (.X ⟨k, j k⟩)) (by simpa using (E.coord ⟨k, j k⟩).1) (p k)
    (.inl ((E.coord ⟨k, j k⟩).2.elim fun _ h => by simpa using .of_mul_eq_one _ h.2))

omit [U.Allows S] in
theorem _root_.Arakelov.Transfer.exists_pieces (p : ∀ k, U.HasRateOrEventuallyConst (S.moving k) (h · k)) {δ : ℝ} (pos : 0 < δ) : ∃ (T : ℕ) (n : U → Fin T → S.ι → ℕ), (∀ t k, U.HasRateOrEventuallyConst (S.moving k) (n · t k)) ∧
    (∀ i, ∑ t, n i t = h i) ∧ ∀ᶠ i in U.l, ∀ q : S.ι → ℕ, (∀ k, S.moving k → U.part δ i ≤ q k) → ∀ t k, card (S.factor k).Var * (n i t k - 1) ≤ q k := by
  have fine (k) : ∀ᶠ T : ℕ in atTop, ∀ᶠ i in U.l, card (S.factor k).Var * (h i k / T) ≤ if S.moving k then U.part δ i else 0 := by
    specialize p k; unfold Ruler.HasRateOrEventuallyConst at p; split_ifs at p ⊢ <;> obtain ⟨t, p⟩ := p
    · exact ((tendsto_natCast_atTop_atTop.atTop_mul_const pos).eventually_gt_atTop _).mono fun T l => ((p.2.mul _).lt ((Ruler.Rate.part pos.le).mul T) l).mono fun i l =>
        (Nat.mul_div_le_mul_div_assoc ..).trans (Nat.div_le_of_le_mul l.le)
    · exact (eventually_gt_atTop t).mono fun T l => p.mono (by simp +contextual [l])
  obtain ⟨T, small, pos⟩ := ((eventually_all.2 fine).and (eventually_gt_atTop 0)).exists
  let n (i) (t : Fin T) (k) := h i k / T + if t < h i k % T then 1 else 0
  have sum (i) : ∑ t, n i t = h i := by ext k; simp [n, Finset.sum_add_distrib, Fin.card_filter_val_lt, (Nat.mod_lt _ pos).le, Nat.div_add_mod]
  refine ⟨T, n, fun t k => (p k).map (fun h => h / T + if t < h % T then 1 else 0) (c := (T : ℝ)⁻¹) (by simp) fun h => ?_, sum, (eventually_all.2 small).mono fun i l q le t k =>
    le_trans (by gcongr; dsimp [n]; split_ifs <;> simp) ((l k).trans (by split_ifs <;> simp [*]))⟩
  have := Nat.floor_le (a := (h / T : ℝ)) (by positivity); have := Nat.lt_floor_add_one (h / T : ℝ)
  rw [← Nat.floor_div_eq_div (K := ℝ), inv_mul_eq_div, abs_le]; split_ifs <;> push_cast <;> constructor <;> linarith

variable (X) in
theorem exists_cover (p : ∀ k, U.HasRateOrEventuallyConst (S.moving k) (h · k)) {δ : ℝ} (pos : 0 < δ) : ∃ (α : Type) (_ : Fintype α) (x : α → U → X.A),
    (∀ a, x a ∈ E.terms ι X ∧ ∀ i, x a i ∈ X.deg (e.unit (h i))) ∧ ∀ᶠ i in U.l, ∀ q Y, (∀ k, S.moving k → U.part δ i ≤ q k) →
      (∀ a, ∀ f ∈ X.deg (e.unit q), f * x a i ∈ Y) → X.deg (e.unit (h i + q)) ≤ Y := by
  obtain ⟨T, n, paced, sum, small⟩ := exists_pieces p pos
  refine ⟨Fin T → _, inferInstance, fun j i => ∏ t, Jets.mon e (j t) (n i t), fun j => ⟨?_, fun i => ?_⟩, small.mono fun i l q Y le mem =>
    sum i ▸ deg_le_prod _ (l q le) (by simpa only [mul_comm] using mem)⟩
  · beta_reduce; rw [← Finset.prod_fn]; exact prod_mem fun t _ => E.mon_mem_terms ι (paced t) _
  · rw [← sum i]; beta_reduce
    induction (Finset.univ : Finset (Fin T)) using Finset.cons_induction with
    | empty => simpa [Jets.mon] using mon_mem (X := X) 0 0
    | cons _ _ _ ih => rw [Finset.prod_cons, Finset.sum_cons]; exact X.mul_mem (mon_mem ..) ih (unit_add ..).symm

end Expansion
end Arakelov.Transfer
