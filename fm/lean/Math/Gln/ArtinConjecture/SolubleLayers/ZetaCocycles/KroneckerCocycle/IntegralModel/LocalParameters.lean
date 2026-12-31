import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.IntegralModel.LocalParametersAlgebra
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.GoodReduction
noncomputable section
open Matrix
open scoped ComplexOrder
namespace ArtinSoluble.Z.K.Model.Params
variable {p : ℕ} [Fact p.Prime]

section
variable {J : Type} [Fintype J] {ι : ℂ →+* ℂ_[p]} {L : Submodule ℤ (J → ℂ)} {H H' : Matrix J J ℂ} {θ θ' G : (J → ℂ) → ℂ} {x : J → ℂ}

theorem exists_pol (h : IsPol L H) (h' : IsPol L H') : ∃ m : ℕ, IsPol L (m • H - H') := by
  let q := fun (H : Matrix J J ℂ) (x : J → ℂ) => (star x ⬝ᵥ H *ᵥ x).re
  have pos : ∀ {x}, x ≠ 0 → 0 < q H x := h.pos.re_dotProduct_pos
  obtain ⟨b, hb⟩ := (isCompact_sphere (0 : J → ℂ) 1).bddAbove_image (f := fun x => q H' x / q H x)
    (.div₀ (by fun_prop) (by fun_prop) fun x m => (pos (Metric.ne_of_mem_sphere m one_ne_zero)).ne')
  obtain ⟨m, hm⟩ := exists_nat_gt b
  have he : (m • H - H').IsHermitian := .sub (by rw [IsHermitian, conjTranspose_nsmul, h.pos.1.eq]) h'.pos.1
  refine ⟨m, h.1, .of_dotProduct_mulVec_pos he fun x n => Complex.pos_iff.2 ⟨?_, (he.im_star_dotProduct_mulVec_self x).symm⟩, fun a x b y => ?_⟩
  · have e : ∀ H (r : ℝ), q H (r • x) = r * r * q H x := fun H r => by simp [q, mulVec_smul, mul_assoc]
    have := (hb ⟨‖x‖⁻¹ • x, by simp [norm_smul, n], rfl⟩).trans_lt hm
    simp only [e] at this
    rw [mul_div_mul_left _ _ (by simpa), div_lt_iff₀ (pos n)] at this
    rw [sub_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul]
    simpa using this
  · obtain ⟨i, hi⟩ := h.3 a x b y
    obtain ⟨j, hj⟩ := h'.3 a x b y
    rw [herm] at hi hj ⊢
    exact ⟨m * i - j, by rw [sub_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul]; simp [hi, hj]; ring⟩

theorem herm_add (a b : J → ℂ) : herm (H + H') a b = herm H a b + herm H' a b := by simp [herm, add_mulVec]

theorem normalisedValue_add_mul : normalisedValue (H + H') (θ * θ') x = normalisedValue H θ x * normalisedValue H' θ' x := by
  rw [normalisedValue, normalisedValue, normalisedValue, mul_mul_mul_comm, ← Complex.exp_add, herm_add]; congr 2; ring

theorem normalisedValue_nsmul_pow (m : ℕ) : normalisedValue (m • H) (θ ^ m) x = normalisedValue H θ x ^ m := by
  induction m with
  | zero => simp [normalisedValue, herm]
  | succ m ih => rw [succ_nsmul, pow_succ, normalisedValue_add_mul, ih, pow_succ]

theorem normalisedValue_const_smul (s : ℂ) : normalisedValue H (s • θ) x = s * normalisedValue H θ x := mul_left_comm _ _ _

theorem theta_mul (h : θ ∈ theta L H) (h' : θ' ∈ theta L H') : θ * θ' ∈ theta L (H + H') :=
  ⟨fun z => (h.1 z).mul (h'.1 z), fun a m => .trans (funext fun z => by
    simp only [shift, LinearMap.coe_mk, AddHom.coe_mk, Pi.mul_apply]
    rw [mul_mul_mul_comm, ← Complex.exp_add, herm_add, herm_add]; congr 2; ring) (congrArg₂ (· * ·) (h.2 a m) (h'.2 a m))⟩

theorem int_mul (h : IsInt ι L H θ) (h' : IsInt ι L H' θ') : IsInt ι L (H + H') (θ * θ') :=
  ⟨theta_mul h.1 h'.1, fun x m => by rw [normalisedValue_add_mul]; exact (complexPadicIntegers ι).mul_mem (h.2 x m) (h'.2 x m)⟩

theorem int_const {s : ℂ} (h : ‖ι s‖ ≤ 1) : IsInt ι L 0 fun _ => s :=
  ⟨⟨fun _ => analyticAt_const, fun _ _ => by simp [shift, herm]⟩, fun _ _ => by simpa [normalisedValue, herm]⟩

theorem int_pow (h : IsInt ι L H θ) : ∀ m : ℕ, IsInt ι L (m • H) (θ ^ m)
  | 0 => by rw [zero_smul]; exact int_const (complexPadicIntegers ι).one_mem
  | m + 1 => by rw [succ_nsmul]; exact int_mul (int_pow h m) h

theorem pol_add (h : IsPol L H) : ∀ m : ℕ, IsPol L (m • H + H)
  | 0 => by simpa
  | m + 1 => succ_nsmul H m ▸ ⟨h.1, (pol_add h m).2.add h.2, fun a x b y => by
    obtain ⟨i, hi⟩ := (pol_add h m).3 a x b y
    obtain ⟨j, hj⟩ := h.3 a x b y
    exact ⟨i + j, by rw [herm_add, Complex.add_im, hi, hj]; push_cast; ring⟩⟩

def fns (c : Chart ι L) : Subalgebra (complexPadicIntegers ι) ((J → ℂ) → ℂ) where
  carrier := {G | c.IsFn G}
  algebraMap_mem' s := ⟨0, _, by rw [zero_smul]; exact int_const s.2, fun _ _ => (div_one s.1).symm⟩
  mul_mem' := fun ⟨m, a, h, e⟩ ⟨m', a', h', e'⟩ => ⟨m + m', a * a', by rw [add_smul]; exact int_mul h h',
    fun z n => by simp [e z n, e' z n, pow_add, div_mul_div_comm]⟩
  add_mem' := fun ⟨m, a, h, e⟩ ⟨m', a', h', e'⟩ => ⟨m + m', a * c.θ ^ m' + c.θ ^ m * a', by
    have i := int_mul h (int_pow c.int m')
    have j := int_mul (int_pow c.int m) h'
    rw [add_smul]
    exact ⟨add_mem i.1 j.1, fun x t => by rw [normalisedValue, Pi.add_apply, mul_add]; exact (complexPadicIntegers ι).add_mem (i.2 x t) (j.2 x t)⟩,
    fun z n => by simp [e z n, e' z n, pow_add, div_add_div _ _ (pow_ne_zero m n) (pow_ne_zero m' n)]⟩

theorem exists_fn (c : Chart ι L) (a : c.ring) : ∃ G, c.IsFn G ∧ ∀ z : c.gen, G z = a.1 z :=
  (Algebra.adjoin_le (S := (fns c).map (AlgHom.pi fun z : c.gen => Pi.evalAlgHom _ _ z.1)) (fun _ => id) a.2).imp
    fun _ h => ⟨h.1, congrFun h.2⟩

theorem mem_gen {c : Chart ι L} (h : x ∈ c.tube) : x ∈ c.gen := fun e => by simpa [normalisedValue, e] using h.2

theorem norm_frac {c : Chart ι L} (h : x ∈ c.tube) (m : ℕ) : ‖ι (θ x / c.θ x ^ m)‖ = ‖ι (normalisedValue (m • c.H) θ x)‖ := by
  rw [← show normalisedValue (m • c.H) θ x / normalisedValue (m • c.H) (c.θ ^ m) x = θ x / c.θ x ^ m from mul_div_mul_left _ _ (Complex.exp_ne_zero _), normalisedValue_nsmul_pow]
  simp [h.2]

theorem exists_inv {c : Chart ι L} (hx : x ∈ c.tube) (h : c.IsFn G) (h1 : G x = 1) :
    ∃ c' : Chart ι L, c'.gen ⊆ c.gen ∧ c'.tube ⊆ c.tube ∧ x ∈ c'.tube ∧ ∃ G', c'.IsFn G' ∧ ∀ z ∈ c'.gen, G' z * G z = 1 := by
  obtain ⟨m, a, h, e⟩ := h
  refine ⟨⟨_, _, pol_add c.pol m, int_mul h c.int⟩, fun _ => right_ne_zero_of_mul, fun z t => ⟨t.1, (c.int.2 z t.1).antisymm (t.2.ge.trans ?_)⟩,
    ⟨hx.1, ?_⟩, _, ⟨1, c.θ ^ m * c.θ, by rw [one_smul]; exact int_mul (int_pow c.int m) c.int, fun _ _ => rfl⟩, fun z n => ?_⟩
  · simpa only [normalisedValue_add_mul, map_mul, norm_mul] using mul_le_of_le_one_left (norm_nonneg _) (h.2 z t.1)
  · simp only [normalisedValue_add_mul, map_mul, norm_mul, ← norm_frac hx, ← e x (mem_gen hx), h1, hx.2]; simp
  · obtain ⟨n, n'⟩ := mul_ne_zero_iff.1 n
    simp only [e z n', Pi.mul_apply, Pi.pow_apply]; field_simp

variable (ι) in
def valRing : ValuationSubring ℂ := ⟨complexPadicIntegers ι, fun z => (le_total ‖ι z‖ 1).imp_right fun h =>
  show ‖ι z⁻¹‖ ≤ 1 by simpa using inv_le_one_of_one_le₀ h⟩
end

variable {k : Type} [Field k] [NumberField k] (X : CMTypeData k p) {n : Type} [Fintype n] {L : Submodule ℤ (n × X.Φ → ℂ)}
  {G : (n × X.Φ → ℂ) → ℂ} {x : n × X.Φ → ℂ} (hL : tors L = X.M n)
include hL

theorem exists_smul_mem (c : Chart X.ι L) {g} (h : g ∈ regRing L c.gen) : ∃ s : complexPadicIntegers X.ι, s ≠ 0 ∧ s • g ∈ c.ring := by
  have fr : ∀ z : ℂ, ∃ s : complexPadicIntegers X.ι, s ≠ 0 ∧ ‖X.ι (s * z)‖ ≤ 1 := fun z => by
    obtain ⟨s, a, e⟩ := IsLocalization.exists_integer_multiple (nonZeroDivisors (valRing X.ι)) z
    exact ⟨s.1, nonZeroDivisors.coe_ne_zero s, (congrArg (‖X.ι ·‖) e).ge.trans a.2⟩
  induction h using Algebra.adjoin_induction with
  | mem g h =>
    obtain ⟨G, h, rfl⟩ := h
    obtain ⟨m, θ, h, e⟩ := (c.pol.isReg_iff c.int.1).1 h
    have h := theta_mul h c.int.1
    obtain ⟨x, -, hx⟩ := X.exists_max hL (pol_add c.pol m) h
    rw [← succ_nsmul] at h hx
    obtain ⟨s, n, le⟩ := fr (normalisedValue ((m + 1) • c.H) (θ * c.θ) x)
    refine ⟨s, n, Algebra.subset_adjoin ⟨s.1 • G, ⟨m + 1, _, ⟨Submodule.smul_mem _ s.1 h, fun y t => .trans ?_ le⟩, fun z (n : _ ≠ _) => ?_⟩, rfl⟩⟩
    · simpa only [normalisedValue_const_smul, map_mul, norm_mul] using mul_le_mul_of_nonneg_left (hx y (hL ▸ t)) (norm_nonneg _)
    · simp only [Pi.smul_apply, smul_eq_mul, e z n, Pi.mul_apply, pow_succ]; field_simp
  | algebraMap z => exact (fr z).imp fun s h => ⟨h.1, c.ring.algebraMap_mem ⟨s * z, h.2⟩⟩
  | add a b _ _ h h' =>
    obtain ⟨⟨s, n, h⟩, s', n', h'⟩ := And.intro h h'
    exact ⟨_, mul_ne_zero n n', by simpa only [smul_smul, mul_comm s', smul_add] using add_mem (c.ring.smul_mem h s') (c.ring.smul_mem h' s)⟩
  | mul a b _ _ h h' =>
    obtain ⟨⟨s, n, h⟩, s', n', h'⟩ := And.intro h h'
    exact ⟨_, mul_ne_zero n n', smul_mul_smul_comm s a s' b ▸ mul_mem h h'⟩

theorem exists_frac {c c' : Chart X.ι L} (h : x ∈ c.tube) (h' : x ∈ c'.tube) (hG : c'.IsFn G) :
    ∃ a v, c.IsFn a ∧ c.IsFn v ∧ ‖X.ι (v x)‖ = 1 ∧ ∀ z ∈ c'.gen, a z = v z * G z := by
  obtain ⟨m, θ, i, e⟩ := hG
  obtain ⟨r, pol⟩ := exists_pol c.pol c'.pol
  obtain ⟨y, hy⟩ := hL.le h.1
  obtain ⟨d, hd, t⟩ := X.exists_unit_two hL pol {y}
  replace t : x ∈ d.tube := hy ▸ t y (by simp)
  have eq : (m * (2 * r)) • c.H = m • c'.H + m • (c'.H + d.H) := by rw [hd]; module
  have fn : ∀ {θ}, IsInt X.ι L (m • c'.H) θ → c.IsFn fun z => (θ * (c'.θ * d.θ) ^ m) z / c.θ z ^ (m * (2 * r)) := fun i =>
    ⟨m * (2 * r), _, by rw [eq]; exact int_mul i (int_pow (int_mul c'.int d.int) m), fun _ _ => rfl⟩
  refine ⟨_, _, fn i, fn (int_pow c'.int m), ?_, fun z (n : _ ≠ _) => ?_⟩
  · rw [norm_frac h, eq, normalisedValue_add_mul, normalisedValue_nsmul_pow, normalisedValue_nsmul_pow, normalisedValue_add_mul]; simp [t.2, h'.2]
  · simp only [e z n, Pi.mul_apply, Pi.pow_apply]; field_simp

theorem exists_params (fn : ∀ (c : Chart X.ι L) G, c.IsFn G ↔ IsReg L c.gen G ∧ ∀ x ∈ c.tube, ‖X.ι (G x)‖ ≤ 1)
    (c₀ : Chart X.ι L) (sm : Algebra.Smooth (complexPadicIntegers X.ι) c₀.ring) (hx : x ∈ c₀.tube) :
    ∃ (c : Chart X.ι L) (t : n × X.Φ → (n × X.Φ → ℂ) → ℂ), x ∈ c.tube ∧ (∀ a, c.IsFn (t a) ∧ t a x = 0) ∧
      LinearIndependent ℂ (fun a => fderiv ℂ (t a) x) ∧
      ∀ c' : Chart X.ι L, c'.gen ⊆ c.gen → c'.tube ⊆ c.tube → x ∈ c'.tube → ∀ G, c'.IsFn G →
        ∃ g : n × X.Φ → _, (∀ a, c'.IsFn (g a)) ∧ ∀ z ∈ c'.gen, G z = G x + ∑ a, g a z * t a z := by
  have : ValuationRing (complexPadicIntegers X.ι) := inferInstanceAs (ValuationRing (valRing X.ι))
  have : IsFractionRing (complexPadicIntegers X.ι) ℂ := inferInstanceAs (IsFractionRing (valRing X.ι) ℂ)
  have mono : ∀ {c c' : Chart X.ι L} {G}, c'.gen ⊆ c.gen → c'.tube ⊆ c.tube → c.IsFn G → G ∈ fns c' := fun s s' h => by
    obtain ⟨⟨H, a, θ, b, θ', c, e⟩, le⟩ := (fn _ _).1 h
    exact (fn _ _).2 ⟨⟨H, a, θ, b, θ', c, fun z m => e z (s m)⟩, fun z m => le z (s' m)⟩
  choose f f1 f2 using exists_fn c₀
  lift x to c₀.gen using mem_gen hx
  obtain ⟨ε, hε⟩ : ∃ ε : c₀.ring →ₐ[complexPadicIntegers X.ι] complexPadicIntegers X.ι, ∀ a, a.1 x = ε a :=
    ⟨⟨((Pi.evalRingHom _ x).comp c₀.ring.val.toRingHom).codRestrict (complexPadicIntegers X.ι)
      fun a => (congrArg (‖X.ι ·‖) (f2 a x)).ge.trans (((fn _ _).1 (f1 a)).2 x hx), fun _ => rfl⟩, fun _ => rfl⟩
  obtain ⟨t, u, t0, li, u1, gen⟩ := exists_params_ring (L := L) (U := c₀.gen) ⟨_, c₀.pol, _, c₀.int.1, rfl⟩ c₀.ring.val Subtype.val_injective
    (fun a => Algebra.subset_adjoin ⟨f a, ((fn _ _).1 (f1 a)).1, funext (f2 a)⟩)
    (fun g h => (exists_smul_mem X hL c₀ h).imp fun _ h => ⟨h.1, ⟨_, h.2⟩, rfl⟩) x ε hε f f2 fun a => ((fn _ _).1 (f1 a)).1
  have gen : ∀ {G}, c₀.IsFn G → ∃ g : n × X.Φ → c₀.ring, ∀ z : c₀.gen, ∑ i, f (g i) z * f (t i) z = f u z * (G z - G x) := fun {G} h => by
    obtain ⟨a, ha⟩ : ∃ a : c₀.ring, ∀ z, a.1 z = G z - G x :=
      ⟨⟨_, Algebra.subset_adjoin ⟨G, h, rfl⟩⟩ - algebraMap (complexPadicIntegers X.ι) _ ⟨_, ((fn _ _).1 h).2 x hx⟩, fun _ => rfl⟩
    exact (gen a (Subtype.ext (by simp [← hε, ha]))).imp fun g e z => by simpa [f2, ha] using congrArg (·.1 z) e
  obtain ⟨c, s1, s2, hc, w, w1, w2⟩ := exists_inv hx (f1 u) (by simp [f2, hε, u1])
  refine ⟨c, fun i => f (t i), hc, fun i => ⟨mono s1 s2 (f1 _), by simp [f2, hε, t0]⟩, li, fun c' r1 r2 hc' G hG => ?_⟩
  obtain ⟨a, v, ha, hv, un, e⟩ := exists_frac X hL hx hc' hG
  obtain ⟨α, hα⟩ := gen ha
  obtain ⟨β, hβ⟩ := gen hv
  have m := fun a => mono r1 r2 (mono s1 s2 (f1 a))
  refine ⟨fun i z => (v x)⁻¹ * (w z * (f (α i) z - G z * f (β i) z)), fun i => (fns c').smul_mem
    (mul_mem (mono r1 r2 w1) (sub_mem (m _) ((fns c').mul_mem hG (m _)))) ⟨(v x)⁻¹, show ‖X.ι _‖ ≤ 1 by simp [un]⟩, fun z hz => ?_⟩
  lift z to c₀.gen using s1 (r1 hz)
  have : v x ≠ 0 := fun h => by simp [h] at un
  simp only [mul_assoc, ← Finset.mul_sum, sub_mul, Finset.sum_sub_distrib, hα, hβ, e z hz, e x (mem_gen hc')]
  field_simp
  linear_combination v x * (G x - G z) * w2 z (r1 hz)

end ArtinSoluble.Z.K.Model.Params
