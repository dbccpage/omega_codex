import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.IntegralModel.ValuationRing
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.IntegralModel.IntegralThetaNorm
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.PolarisedTorus
noncomputable section
open Filter Topology IsLocalRing
open scoped Real ComplexOrder
namespace ArtinSoluble.Z.K.Model
variable {J : Type} [Fintype J] {p : ℕ} [hp : Fact p.Prime] {ι : ℂ →+* ℂ_[p]} {L : Submodule ℤ (J → ℂ)}
  {H H' : Matrix J J ℂ} {θ f f' g G : (J → ℂ) → ℂ} {x y z t : J → ℂ} {m n N : ℕ}

variable (ι L) in
structure IsGood : Prop where
  alg : ResAlg ι
  max : ∀ {H f}, IsPol L H → f ∈ theta L H → ∃ x ∈ tors L, ∀ y ∈ tors L, ‖ι (normalisedValue H f y)‖ ≤ ‖ι (normalisedValue H f x)‖
  basis : ∀ {H}, IsPol L H → ∃ (r : ℕ) (x : Fin r → J → ℂ) (b : Fin r → (J → ℂ) → ℂ), (∀ i, x i ∈ tors L) ∧
    (∀ i, IsInt ι L H (b i)) ∧ ∀ f ∈ theta L H, f = ∑ i, normalisedValue H f (x i) • b i
  unit : ∀ {H x}, IsPol L H → x ∈ tors L → ∃ f, IsInt ι L (2 • H) f ∧ ‖ι (normalisedValue (2 • H) f x)‖ = 1
  inter : ∀ c c' : Chart ι L, c.tube.Nonempty → c'.tube.Nonempty → (c.tube ∩ c'.tube).Nonempty
  normal : ∀ {H f}, IsPol L H → IsInt ι L (16 • H) f →
    f ∈ AddSubmonoid.closure {f | ∃ a b, IsInt ι L (8 • H) a ∧ IsInt ι L (8 • H) b ∧ f = a * b}

section
variable {A A' Q : Type} [CommRing A] [Algebra (complexPadicIntegers ι) A] [CommRing A'] [Algebra (complexPadicIntegers ι) A']
  {v : ℕ → ((J → ℂ) → ℂ) → A} {u : Q → (J → ℂ) → ℂ}

variable (ι L H) in
structure IsPt (v : ℕ → ((J → ℂ) → ℂ) → A) : Prop where
  one : v 0 1 = 1
  add : ∀ {m : ℕ} {f g}, IsInt ι L (m • H) f → IsInt ι L (m • H) g → v m (f + g) = v m f + v m g
  mul : ∀ {m n : ℕ} {f g}, IsInt ι L (m • H) f → IsInt ι L (n • H) g → v (m + n) (f * g) = v m f * v n g
  smul : ∀ {m : ℕ} {f} (a : complexPadicIntegers ι), IsInt ι L (m • H) f → v m (a.1 • f) = algebraMap _ _ a * v m f

theorem isInt_sum (h : ∀ q, IsInt ι L H (u q)) (s : Finset Q) : IsInt ι L H (∑ q ∈ s, u q) :=
  Finset.sum_induction _ _ (fun _ _ => .add) isInt_zero fun q _ => h q
theorem isInt_pow (h : IsInt ι L (m • H) f) (n : ℕ) : IsInt ι L ((n * m) • H) (f ^ n) := mul_smul n m H ▸ h.pow n
theorem isInt_sc' (h : IsInt ι L (m • H) f) (N : ℕ) : IsInt ι L ((N ^ 2 * m) • H) (sc N f) :=
  mul_smul _ m H ▸ isInt_sc h N

theorem IsPt.sum (h : IsPt ι L H v) (hu : ∀ q, IsInt ι L (m • H) (u q)) (s : Finset Q) :
    v m (∑ q ∈ s, u q) = ∑ q ∈ s, v m (u q) := by
  induction s using Finset.cons_induction with
  | empty => simpa using h.add (m := m) isInt_zero isInt_zero
  | cons a s _ ih => rw [Finset.sum_cons, Finset.sum_cons, h.add (hu a) (isInt_sum hu s), ih]

theorem IsPt.prod (h : IsPt ι L H v) (hu : ∀ q, IsInt ι L (m • H) (u q)) (s : Finset Q) :
    v (s.card * m) (∏ q ∈ s, u q) = ∏ q ∈ s, v m (u q) := by
  induction s using Finset.cons_induction with
  | empty => simpa using h.one
  | cons a s _ ih =>
    rw [Finset.prod_cons, Finset.prod_cons, Finset.card_cons, Nat.succ_mul, add_comm,
      h.mul (hu a) (by rw [mul_smul]; exact isInt_prod hu s), ih]

theorem IsPt.pow (h : IsPt ι L H v) (hf : IsInt ι L (m • H) f) (n : ℕ) : v (n * m) (f ^ n) = v m f ^ n := by
  simpa using h.prod (fun _ => hf) (.range n)

theorem IsPt.map (h : IsPt ι L H v) (φ : A →ₐ[complexPadicIntegers ι] A') : IsPt ι L H fun m f => φ (v m f) :=
  ⟨by rw [h.one, map_one], fun a b => by rw [h.add a b, map_add], fun a b => by rw [h.mul a b, map_mul],
    fun a b => by rw [h.smul a b, map_mul, φ.commutes]⟩

def times (v : ℕ → ((J → ℂ) → ℂ) → A) (N m : ℕ) (f : (J → ℂ) → ℂ) : A := v (N ^ 2 * m) (sc N f)

theorem IsPt.times (h : IsPt ι L H v) (N : ℕ) : IsPt ι L H (times v N) :=
  ⟨h.one, fun a b => h.add (isInt_sc' a N) (isInt_sc' b N),
    fun a b => by rw [Model.times, mul_add]; exact h.mul (isInt_sc' a N) (isInt_sc' b N), fun a b => h.smul a (isInt_sc' b N)⟩

variable (A) in
theorem IsGood.exists_gens (hL : IsGood ι L) (h : IsPol L H) : ∃ (r : ℕ) (b : Fin r → (J → ℂ) → ℂ),
    (∀ i, IsInt ι L (8 • H) (b i)) ∧ ∀ (k : ℕ) f, IsInt ι L ((8 * 2 ^ k) • H) f → ∃ Φ : MvPolynomial (Fin r) (complexPadicIntegers ι),
      ∀ v : ℕ → _ → A, IsPt ι L H v → v (8 * 2 ^ k) f = MvPolynomial.aeval (fun i => v 8 (b i)) Φ := by
  obtain ⟨r, x, b, hx, hb, e⟩ := hL.basis (h.nsmul (m := 8) (by simp))
  refine ⟨r, b, hb, fun k => ?_⟩
  induction k with
  | zero =>
    intro f (hf : IsInt ι L (8 • H) f)
    let a i : complexPadicIntegers ι := ⟨_, hf.le _ (hx i)⟩
    refine ⟨∑ i, .C (a i) * .X i, fun v hv => (congrArg (v 8) (e f hf.mem)).trans ?_⟩
    rw [hv.sum fun i => (hb i).smul (hf.le _ (hx i)), map_sum]
    exact Finset.sum_congr rfl fun i _ => (hv.smul (a i) (hb i)).trans (by simp)
  | succ k ih =>
    rw [show 8 * 2 ^ (k + 1) = 8 * 2 ^ k + 8 * 2 ^ k by ring]
    intro f hf
    have := hL.normal (f := f) (h.nsmul (m := 2 ^ k) (by simp)) (by rwa [← add_mul, mul_smul] at hf)
    refine And.right (a := IsInt ι L ((8 * 2 ^ k + 8 * 2 ^ k) • H) f) ?_
    clear hf
    induction this using AddSubmonoid.closure_induction with
    | mem f hf =>
      obtain ⟨f, g, hf, hg, rfl⟩ := hf
      rw [← mul_smul] at hf hg
      obtain ⟨⟨Φ, e⟩, Ψ, e'⟩ := And.intro (ih f hf) (ih g hg)
      exact ⟨isInt_mul hf hg, Φ * Ψ, fun v hv => by rw [hv.mul hf hg, e v hv, e' v hv, map_mul]⟩
    | zero => exact ⟨isInt_zero, 0, fun v hv => by simpa using hv.add (m := 8 * 2 ^ k + 8 * 2 ^ k) isInt_zero isInt_zero⟩
    | add f g _ _ a b =>
      obtain ⟨⟨hf, Φ, e⟩, hg, Ψ, e'⟩ := And.intro a b
      exact ⟨hf.add hg, Φ + Ψ, fun v hv => by rw [hv.add hf hg, e v hv, e' v hv, map_add]⟩
end

variable {c : Chart ι L}

def elt (h : c.IsFn G) : c.ring := ⟨fun z => G z, Algebra.subset_adjoin ⟨G, h, rfl⟩⟩
@[simp] theorem chartElement_apply (h : c.IsFn G) (z) : (elt h).1 z = G z := rfl
theorem ring_ext {a b : c.ring} (h : ∀ z : c.gen, c.θ z ≠ 0 → a.1 z = b.1 z) : a = b := Subtype.ext (funext fun z => h z z.2)

theorem exists_eq_chartElement (g : c.ring) : ∃ (G : _) (h : c.IsFn G), g = elt h := by
  obtain ⟨g, hg⟩ := g
  suffices ∃ G, c.IsFn G ∧ g = fun z => G z.1 from let ⟨G, h, e⟩ := this; ⟨G, h, Subtype.ext e⟩
  induction hg using Algebra.adjoin_induction with
  | mem _ h => obtain ⟨G, h, rfl⟩ := h; exact ⟨G, h, rfl⟩
  | algebraMap a => exact ⟨_, c.isFn_const a.2, rfl⟩
  | add _ _ _ _ a b => obtain ⟨_, a, rfl⟩ := a; obtain ⟨_, b, rfl⟩ := b; exact ⟨_, a.add b, rfl⟩
  | mul _ _ _ _ a b => obtain ⟨_, a, rfl⟩ := a; obtain ⟨_, b, rfl⟩ := b; exact ⟨_, a.mul b, rfl⟩

theorem isFn_div (h : IsInt ι L (m • c.H) f) : c.IsFn fun z => f z / c.θ z ^ m := ⟨m, f, h, fun _ _ => rfl⟩

theorem eventually_frac (h : c.IsFn G) :
    ∀ᶠ m : ℕ in atTop, m ≠ 0 ∧ ∃ f, IsInt ι L (m • c.H) f ∧ ∀ z ∈ c.gen, G z = f z / c.θ z ^ m := by
  obtain ⟨m, f, hf, e⟩ := h
  refine (eventually_ne_atTop 0).and ((eventually_ge_atTop m).mono fun n hn => ?_)
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hn
  exact ⟨_, isInt_mul hf (c.int.pow n), fun z hz => by
    rw [e z hz, pow_add]; exact (mul_div_mul_right _ _ (pow_ne_zero n hz)).symm⟩

open Classical in
variable (c) in
def fr (m : ℕ) (f : (J → ℂ) → ℂ) : c.ring := if h : IsInt ι L (m • c.H) f then elt (isFn_div h) else 0
theorem fr_apply (h : IsInt ι L (m • c.H) f) (z) : (fr c m f).1 z = f z / c.θ z ^ m := by rw [fr, dif_pos h]; rfl

theorem exists_fr (g : c.ring) : ∀ᶠ m : ℕ in atTop, m ≠ 0 ∧ ∃ f, IsInt ι L (m • c.H) f ∧ g = fr c m f := by
  obtain ⟨G, h, rfl⟩ := exists_eq_chartElement g
  exact (eventually_frac h).mono fun m ⟨hm, f, hf, e⟩ => ⟨hm, f, hf, ring_ext fun z hz => (e z hz).trans (fr_apply hf z).symm⟩

variable (c) in
theorem isPt_fr : IsPt ι L c.H (fr c) where
  one := ring_ext fun z _ => by simp [fr_apply isInt_one]
  add a b := ring_ext fun z _ => by simp [fr_apply (a.add b), fr_apply a, fr_apply b, add_div]
  mul a b := ring_ext fun z _ => by simp [fr_apply (isInt_mul a b), fr_apply a, fr_apply b, div_mul_div_comm, pow_add]
  smul a b := ring_ext fun z _ => by
    rw [fr_apply (b.smul a.2), Subalgebra.coe_mul, Pi.mul_apply, fr_apply b]; exact mul_div_assoc _ _ _

theorem IsGood.finiteType (hL : IsGood ι L) (c : Chart ι L) : Algebra.FiniteType (complexPadicIntegers ι) c.ring := by
  obtain ⟨r, b, -, h⟩ := hL.exists_gens c.ring c.pol
  refine .of_surjective (MvPolynomial.aeval fun i => fr c 8 (b i)) fun g => ?_
  obtain ⟨k, hk⟩ := eventually_atTop.1 (exists_fr g)
  obtain ⟨-, f, hf, rfl⟩ := hk (8 * 2 ^ k) (by have := k.lt_two_pow_self; omega)
  exact (h k f hf).imp fun Φ e => (e _ (isPt_fr c)).symm

theorem norm_frac (hx : x ∈ c.tube) : ‖ι (f x / c.θ x ^ m)‖ = ‖ι (normalisedValue (m • c.H) f x)‖ := by
  rw [← Pi.pow_apply, ← normalizedValue_div (H := m • c.H), normalisedValue_pow]; simp [hx.2]

theorem isFn_le (h : c.IsFn G) (hx : x ∈ c.tube) : ‖ι (G x)‖ ≤ 1 := by
  obtain ⟨m, f, hf, e⟩ := h
  rw [e x (c.tube_subset_gen hx), norm_frac hx]; exact hf.le x hx.1

theorem IsGood.exists_tube_point_attaining_size (hL : IsGood ι L) (hc : c.tube.Nonempty) (h : IsPol L H) (hf : f ∈ theta L H) :
    ∃ x ∈ c.tube, ∃ g, IsInt ι L H g ∧ f = normalisedValue H f x • g := by
  obtain ⟨y, hy, k⟩ := hL.max h hf
  by_cases h0 : normalisedValue H f y = 0
  · obtain ⟨r, x, b, hx, -, e⟩ := hL.basis h
    have this i : normalisedValue H f (x i) = 0 := by simpa [h0] using k _ (hx i)
    exact ⟨_, hc.some_mem, 0, isInt_zero, (e f hf).trans (by simp [this])⟩
  have I a (ha : ‖ι (normalisedValue H f y)‖ = ‖ι a‖) : IsInt ι L H (a⁻¹ • f) := ⟨Submodule.smul_mem _ _ hf, fun x hx => by
    simpa [normalisedValue_smul, ha] using inv_mul_le_one_of_le₀ (k x hx) (norm_nonneg _)⟩
  obtain ⟨x, hx, -, e⟩ := hL.inter c ⟨H, _, h, I _ rfl⟩ hc ⟨y, hy, by simp [normalisedValue_smul, h0]⟩
  have e : ‖ι (normalisedValue H f y)‖ = ‖ι (normalisedValue H f x)‖ := eq_of_inv_mul_eq_one (by simpa [normalisedValue_smul] using e)
  exact ⟨x, hx, _, I _ e, (smul_inv_smul₀ (fun k => h0 (by simpa [k] using e)) f).symm⟩

theorem IsGood.small (hL : IsGood ι L) (h : IsPol L H) (hf : f ∈ theta L H) {a : ℂ} (ha : ‖ι a‖ < 1) :
    ∀ᶠ n : ℕ in atTop, ∀ x ∈ tors L, ‖ι a‖ ^ n * ‖ι (normalisedValue H f x)‖ ≤ 1 := by
  obtain ⟨y, -, k⟩ := hL.max h hf
  filter_upwards [((tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) ha).mul_const ‖ι (normalisedValue H f y)‖).eventually
    (ge_mem_nhds (by simp : _ < (1 : ℝ)))] with n hn x hx
  grw [k x hx, hn]

theorem IsGood.scale (hL : IsGood ι L) (h : IsPol L H) (hf : f ∈ theta L H) :
    ∀ᶠ n : ℕ in atTop, IsInt ι L H ((p : ℂ) ^ n • f) :=
  (hL.small h hf norm_p).mono fun n hn => ⟨Submodule.smul_mem _ _ hf, by simpa [normalisedValue_smul] using hn⟩

theorem IsGood.isFn_iff (hL : IsGood ι L) (c : Chart ι L) : c.IsFn G ↔ IsReg L c.gen G ∧ ∀ x ∈ c.tube, ‖ι (G x)‖ ≤ 1 := by
  refine ⟨fun h => ⟨?_, fun x => isFn_le h⟩, fun ⟨h, k⟩ => ?_⟩
  · obtain ⟨m, hm, f, hf, e⟩ := (eventually_frac h).exists
    exact ⟨_, c.pol.nsmul hm, _, (c.int.pow m).mem, f, hf.mem, fun z hz => ⟨pow_ne_zero m hz, e z hz⟩⟩
  obtain ⟨m, hm, f, hf, e⟩ : ∃ m : ℕ, m ≠ 0 ∧ ∃ f ∈ theta L (m • c.H), ∀ z ∈ c.gen, G z = f z / c.θ z ^ m := by
    obtain ⟨m, f, hf, e⟩ := (c.pol.isReg_iff c.int.mem).1 h
    exact ⟨m + 1, by simp, f * c.θ, by rw [succ_nsmul]; exact mul_mem_theta hf c.int.mem,
      fun z hz => (e z hz).trans (mul_div_mul_right _ _ hz).symm⟩
  by_cases hc : c.tube.Nonempty
  · obtain ⟨x, hx, g, hg, eg⟩ := hL.exists_tube_point_attaining_size hc (c.pol.nsmul hm) hf
    refine ⟨m, f, ?_, e⟩
    rw [eg]; apply hg.smul
    rw [← norm_frac hx, ← e x (c.tube_subset_gen hx)]; exact k x hx
  · obtain ⟨y, hy, k⟩ := hL.max c.pol c.int.mem
    obtain ⟨n, hn⟩ := (hL.small (c.pol.nsmul hm) hf ((c.int.le y hy).lt_of_ne fun h => hc ⟨y, hy, h⟩)).exists
    refine ⟨n + m, c.θ ^ n * f, ?_, fun z hz => ?_⟩
    · rw [add_smul]
      refine ⟨mul_mem_theta (c.int.pow n).mem hf, fun x hx => ?_⟩
      rw [normalisedValue_mul, normalisedValue_pow, map_mul, map_pow, norm_mul, norm_pow]
      grw [k x hx, hn x hx]
    · rw [e z hz, pow_add]; exact (mul_div_mul_left _ _ (pow_ne_zero n hz)).symm

theorem ring_le (g : c.ring) (x : c.gen) (hx : x.1 ∈ c.tube) : ‖ι (g.1 x)‖ ≤ 1 := by
  obtain ⟨G, h, rfl⟩ := exists_eq_chartElement g; exact isFn_le h hx

def evalAt (x : c.gen) (hx : x.1 ∈ c.tube) : c.ring →ₐ[complexPadicIntegers ι] complexPadicIntegers ι where
  toFun g := ⟨_, ring_le g x hx⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

def idealAt (x : c.gen) (hx : x.1 ∈ c.tube) : Ideal c.ring := (maximalIdeal _).comap (evalAt x hx)
theorem mem_idealAt {x : c.gen} {hx g} : g ∈ idealAt x hx ↔ ‖ι (g.1 x)‖ < 1 := mem_max

variable (c) in
abbrev special : Ideal c.ring := (maximalIdeal (complexPadicIntegers ι)).map (algebraMap _ _)

theorem special_le (x : c.gen) (hx) : special c ≤ idealAt x hx := Ideal.map_le_iff_le_comap.2 fun _ h => h

theorem IsGood.notMem_special (hL : IsGood ι L) (hc : c.tube.Nonempty) {g : c.ring} :
    g ∉ special c ↔ ∃ x : c.gen, x.1 ∈ c.tube ∧ ‖ι (g.1 x)‖ = 1 := by
  refine ⟨fun h => ?_, fun ⟨x, hx, e⟩ h => (mem_idealAt.1 (special_le x hx h)).ne e⟩
  obtain ⟨m, hm, f, hf, rfl⟩ := (exists_fr g).exists
  obtain ⟨x, hx, g, hg, e⟩ := hL.exists_tube_point_attaining_size hc (c.pol.nsmul hm) hf.mem
  refine ⟨⟨x, c.tube_subset_gen hx⟩, hx, ?_⟩
  rw [fr_apply hf, norm_frac hx]
  refine (hf.le x hx.1).eq_of_not_lt fun k => h ?_
  rw [(congrArg (fr c m) e).trans ((isPt_fr c).smul ⟨_, k.le⟩ hg)]
  exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ (mem_max.2 k))

theorem IsGood.isPrime (hL : IsGood ι L) (hc : c.tube.Nonempty) : (special c).IsPrime := by
  refine ⟨(Ideal.ne_top_iff_one _).2 ((hL.notMem_special hc).2 ⟨⟨_, c.tube_subset_gen hc.some_mem⟩, hc.some_mem, by simp⟩), ?_⟩
  have key g (h : g ∉ special c) :
      ∃ c' : Chart ι L, c'.tube.Nonempty ∧ ∀ x : c.gen, x.1 ∈ c.tube → x.1 ∈ c'.tube → ‖ι (g.1 x)‖ = 1 := by
    obtain ⟨x, hx, e⟩ := (hL.notMem_special hc).1 h
    obtain ⟨m, hm, f, hf, rfl⟩ := (exists_fr g).exists
    rw [fr_apply hf, norm_frac hx] at e
    exact ⟨⟨_, f, c.pol.nsmul hm, hf⟩, ⟨x, hx.1, e⟩, fun x hx h => by rw [fr_apply hf, norm_frac hx]; exact h.2⟩
  intro a b h
  by_contra! k
  obtain ⟨⟨c₁, h₁, e₁⟩, c₂, h₂, e₂⟩ := k.imp (key a) (key b)
  obtain ⟨x, hx, e⟩ := hL.inter c (c₁.mul c₂) hc (by simpa using hL.inter _ _ h₁ h₂)
  rw [Chart.tube_mul] at e
  have g := c.tube_subset_gen hx
  exact (hL.notMem_special hc).2 ⟨⟨x, g⟩, hx, by simp [e₁ ⟨x, g⟩ hx e.1, e₂ ⟨x, g⟩ hx e.2]⟩ h

end ArtinSoluble.Z.K.Model
