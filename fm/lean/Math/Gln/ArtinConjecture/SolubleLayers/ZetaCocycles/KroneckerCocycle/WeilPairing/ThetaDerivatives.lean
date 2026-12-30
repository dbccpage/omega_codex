import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.Basic

noncomputable section
open Matrix NumberField Filter Topology Set
open scoped Real ComplexOrder
namespace ArtinSoluble.Z.K.WeilPairingLegendre
variable {J J' : Type} [Fintype J] [Fintype J'] {L L₁ : Submodule ℤ (J → ℂ)} {L' : Submodule ℤ (J' → ℂ)} {H H' : Matrix J J ℂ}
  {θ φ G G' : (J → ℂ) → ℂ} {A B : Set (J → ℂ)} {a v x z : J → ℂ}

abbrev der (v : J → ℂ) (G : (J → ℂ) → ℂ) (z : J → ℂ) : ℂ := fderiv ℂ G z v

theorem line (h : AnalyticAt ℂ G z) (v) : HasDerivAt (fun t : ℂ => G (z + t • v)) (der v G z) 0 :=
  h.differentiableAt.hasFDerivAt.hasLineDerivAt v

theorem analyticAt_directionalDeriv₃ (h : AnalyticAt ℂ G z) (v) : AnalyticAt ℂ (der v G) z := ((ContinuousLinearMap.apply ℂ ℂ v).analyticAt _).comp h.fderiv

theorem analyticAt_shift₂ (h : ∀ z, AnalyticAt ℂ θ z) (H a z) : AnalyticAt ℂ (shift H a θ) z :=
  have : AnalyticAt ℂ (herm H · a) z := (LinearMap.toContinuousLinearMap (𝕜 := ℂ) ⟨⟨(herm H · a), by simp⟩, by simp⟩).analyticAt z
  ((analyticAt_const.mul this).add analyticAt_const).neg.cexp.mul ((h _).comp (analyticAt_id.add analyticAt_const))

theorem der_shift (h : ∀ z, AnalyticAt ℂ θ z) : der v (shift H a θ) z = shift H a (der v θ) z - π * herm H v a * shift H a θ z := by
  refine (line (analyticAt_shift₂ h H a z) v).unique ?_
  simp only [shift_apply, herm_add_left, herm_smul_left, add_right_comm z _ a]
  exact (((((hasDerivAt_mul_const _).const_add _).const_mul _).add_const _).neg.cexp.mul (line (h _) v)).congr_deriv (by simp; ring)

theorem der_div (h : AnalyticAt ℂ θ z) (h' : AnalyticAt ℂ φ z) (n : φ z ≠ 0) : der v (θ / φ) z = (der v θ z * φ z - θ z * der v φ z) / φ z ^ 2 :=
  ((line (h.div h' n) v).unique ((line h v).div (line h' v) (by simpa))).trans (by simp)

theorem der_comp (f : (J' → ℂ) →ₗ[ℂ] J → ℂ) {z v} (h : AnalyticAt ℂ G (f z)) : der v (G ∘ f) z = der (f v) G (f z) :=
  (line (G := G ∘ f) (h.comp (f.toContinuousLinearMap.analyticAt z)) v).unique (by simpa using line h (f v))

theorem shift_der (h : θ ∈ theta L H) (ha : a ∈ L) : shift H a (der v θ) = der v θ + (π * herm H v a) • θ := funext fun z => by
  have := der_shift h.1 (H := H) (a := a) (v := v) (z := z)
  rw [h.2 a ha] at this
  exact eq_add_of_sub_eq this.symm

theorem wronskian {s : ℂ} (h : θ ∈ theta L H) (h' : φ ∈ theta L (s • H)) (v) : s • (der v θ * φ) - θ * der v φ ∈ theta L (H + s • H) :=
  ⟨fun z => (analyticAt_const.mul ((analyticAt_directionalDeriv₃ (h.1 z) v).mul (h'.1 z))).sub ((h.1 z).mul (analyticAt_directionalDeriv₃ (h'.1 z) v)), fun a ha => by
    rw [map_sub, map_smul, shift_mul, shift_mul, shift_der h ha, shift_der h' ha, h.2 a ha, h'.2 a ha]
    ext; simp; ring⟩

theorem reg_der (h : IsReg L A G) (o : IsOpen A) (v) : IsReg L A (der v G) := by
  obtain ⟨H, h, a, ha, b, hb, e⟩ := h
  have := wronskian (s := 1) (φ := a) hb (by rwa [one_smul]) v
  simp only [one_smul] at this
  refine ⟨_, h.add h, _, mul_mem_theta ha ha, _, this, fun z hz => ⟨mul_self_ne_zero.2 (e z hz).1, ?_⟩⟩
  rw [der, EventuallyEq.fderiv_eq (f := b / a) (mem_of_superset (o.mem_nhds hz) fun w hw => (e w hw).2)]
  exact (der_div (hb.1 z) (ha.1 z) (e z hz).1).trans (by simp [sq])

theorem form_ext (h : ∀ z w, herm H z w = herm H' z w) : H = H' := by
  classical
  ext i j; simpa [herm] using h (Pi.single i 1) (star (Pi.single j 1))

def ex (x : ℂ) : ℂ := Complex.exp (2 * π * Complex.I * x)

theorem ex_add (x y : ℂ) : ex (x + y) = ex x * ex y := by simp [ex, mul_add, Complex.exp_add]
@[simp] theorem ex_zero : ex 0 = 1 := by simp [ex]

theorem ex_eq_one {x : ℂ} : ex x = 1 ↔ ∃ m : ℤ, x = m := by
  rw [ex, Complex.exp_eq_one_iff, mul_comm _ x]; simp

theorem shift_comm (hH : H.IsHermitian) (h : θ ∈ theta L H) (ha : a ∈ L) (x) : shift H a (shift H x θ) = ex (-(herm H a x).im) • shift H x θ := by
  conv_rhs => rw [← h.2 a ha]
  rw [shift_shift hH, shift_shift hH, smul_smul, add_comm, phase, phase, ex, ← Complex.exp_add, herm_swap hH a x]
  congr 2; simp; ring

variable {p : ℕ} [Fact p.Prime] {ι : ℂ →+* ℂ_[p]}

theorem norm_shift (h : IsPol L H) (hx : x ∈ tors L) (hz : z ∈ tors L) : ‖ι (normalisedValue H (shift H x θ) z)‖ = ‖ι (normalisedValue H θ (z + x))‖ := by
  rw [normalizedValue_shift h.pos.1, map_mul, norm_mul, h.norm_phase hz hx, one_mul]

theorem int_square (h : IsPol L H) (i : IsInt ι L H θ) (j : IsInt ι L H φ) (hx : x ∈ tors L) :
    IsInt ι L (H + H) (shift H x θ * shift H (-x) φ) := by
  refine ⟨⟨fun z => (analyticAt_shift₂ i.mem.1 ..).mul (analyticAt_shift₂ j.mem.1 ..), fun a ha => ?_⟩, fun z hz => ?_⟩
  · rw [shift_mul, shift_comm h.pos.1 i.mem ha, shift_comm h.pos.1 j.mem ha, smul_mul_smul_comm, ← ex_add]; simp
  · rw [normalisedValue_mul, map_mul, norm_mul, norm_shift h hx hz, norm_shift h (neg_mem_tors hx) hz]
    exact mul_le_one₀ (i.le _ (add_mem_tors hz hx)) (norm_nonneg _) (j.le _ (add_mem_tors hz (neg_mem_tors hx)))

theorem exists_pull (c₀ : Chart ι L') (c : Chart ι L) (f : (J' → ℂ) →ₗ[ℂ] J → ℂ) (hf : ∀ a ∈ L', f a ∈ L) : ∃ d : Chart ι L',
    d.θ = c₀.θ * c.θ ∘ f ∧ (∀ z w, herm d.H z w = herm c₀.H z w + herm c.H (f z) (f w)) ∧ (∀ z ∈ c₀.tube, f z ∈ c.tube → z ∈ d.tube) ∧
      ∀ {L₁ θ}, IsInt ι L₁ c.H θ → (∀ a ∈ L', f a ∈ L₁) → IsInt ι L' d.H (c₀.θ * θ ∘ f) := by
  classical
  obtain ⟨M, rfl⟩ := Matrix.toLin'.surjective f
  refine ⟨⟨c₀.H + pullbackHermitianForm M c.H, _, ⟨c₀.pol.lat, c₀.pol.pos.add_posSemidef (c.pol.pos.posSemidef.mul_mul_conjTranspose_same _), fun a ha b hb => ?_⟩,
    c₀.int.mul (c.int.comp M hf)⟩, rfl, by simp, fun z h (h' : M *ᵥ z ∈ _) => ⟨h.1, by simp [normalisedValue_mul, normalizedValue_comp_mulVec, h.2, h'.2]⟩,
    fun i h => c₀.int.mul (i.comp M h)⟩
  obtain ⟨m, e⟩ := c₀.pol.even a ha b hb
  obtain ⟨m', e'⟩ := c.pol.even (M *ᵥ a) (hf a ha) (M *ᵥ b) (hf b hb)
  exact ⟨m + m', by simp [e, e', mul_add]⟩

def Fn (ι : ℂ →+* ℂ_[p]) (L : Submodule ℤ (J → ℂ)) (A : Set (J → ℂ)) (G : (J → ℂ) → ℂ) : Prop :=
  ∃ (c : Chart ι L) (θ : _), A ⊆ c.tube ∧ IsInt ι L c.H θ ∧ ∀ z, c.θ z ≠ 0 → G z = θ z / c.θ z

namespace Fn

theorem of_isFn {c : Chart ι L} (h : c.IsFn G) (s : A ⊆ c.tube) : Fn ι L A G :=
  let ⟨m, a, h, e⟩ := h
  ⟨⟨(m + 1) • c.H, _, c.pol.nsmul m.succ_ne_zero, c.int.pow _⟩, a * c.θ, fun z hz => ⟨(s hz).1, by rw [normalisedValue_pow]; simp [(s hz).2]⟩,
    by simpa only [succ_nsmul] using h.mul c.int, fun z hz => by
      have hz : c.θ z ≠ 0 := by simpa using hz
      simp [e z hz, pow_succ, mul_div_mul_right _ _ hz]⟩

theorem isFn : Fn ι L A G → ∃ c : Chart ι L, A ⊆ c.tube ∧ c.IsFn G := fun ⟨c, θ, s, i, e⟩ =>
  ⟨c, s, 1, θ, by rwa [one_smul], fun z hz => by rw [pow_one, e z hz]⟩

theorem mono (h : Fn ι L A G) (s : B ⊆ A) : Fn ι L B G := let ⟨c, θ, a, b⟩ := h; ⟨c, θ, s.trans a, b⟩

theorem mul : Fn ι L A G → Fn ι L A G' → Fn ι L A (G * G') := fun ⟨c, _, s, i, e⟩ ⟨c', _, s', i', e'⟩ =>
  ⟨c.mul c', _, by simp [s, s'], i.mul i', fun z hz => by
    obtain ⟨a, b⟩ := mul_ne_zero_iff.1 hz
    rw [Pi.mul_apply, e z a, e' z b, div_mul_div_comm]; rfl⟩

theorem add : Fn ι L A G → Fn ι L A G' → Fn ι L A (G + G') := fun ⟨c, _, s, i, e⟩ ⟨c', _, s', i', e'⟩ =>
  ⟨c.mul c', _, by simp [s, s'], (i.mul c'.int).add (c.int.mul i'), fun z hz => by
    obtain ⟨a, b⟩ := mul_ne_zero_iff.1 hz
    rw [Pi.add_apply, e z a, e' z b, div_add_div _ _ a b]; rfl⟩

theorem smul (h : Fn ι L A G) {u : ℂ} (hu : ‖ι u‖ ≤ 1) : Fn ι L A (u • G) :=
  let ⟨c, s, h⟩ := h.isFn; of_isFn ((c.isFn_const hu).mul h) s

theorem an (h : Fn ι L A G) (hz : z ∈ A) : AnalyticAt ℂ G z :=
  let ⟨c, s, h⟩ := h.isFn; h.isReg.analyticAt (c.isAff.isOpen.mem_nhds (c.tube_subset_gen (s hz)))

theorem norm_le (h : Fn ι L A G) (hz : z ∈ A) : ‖ι (G z)‖ ≤ 1 := let ⟨_, s, h⟩ := h.isFn; h.norm_le (s hz)

theorem comp {A'} (h : Fn ι L A G) (one : Fn ι L' A' 1) (f : (J' → ℂ) →ₗ[ℂ] J → ℂ) (hf : ∀ a ∈ L', f a ∈ L) (hA : ∀ a ∈ A', f a ∈ A) :
    Fn ι L' A' (G ∘ f) := by
  obtain ⟨c₀, s₀, -⟩ := one.isFn
  obtain ⟨c, θ, s, i, e⟩ := h
  obtain ⟨d, h1, -, h2, h3⟩ := exists_pull c₀ c f hf
  refine ⟨d, _, fun z hz => h2 z (s₀ hz) (s (hA z hz)), h3 i hf, h1 ▸ fun z hz => ?_⟩
  exact (e _ (right_ne_zero_of_mul hz)).trans (mul_div_mul_left _ _ (left_ne_zero_of_mul hz)).symm

theorem translate (h : Fn ι L B G) (hx : x ∈ tors L) (hA : ∀ z ∈ A, z + x ∈ B ∧ z + -x ∈ B) : Fn ι L A fun z => G (z + x) := by
  obtain ⟨c, θ, s, i, e⟩ := h
  refine ⟨⟨_, _, c.pol.add c.pol, int_square c.pol c.int c.int hx⟩, _, fun z hz => ?_, int_square c.pol i c.int hx, fun z hz => ?_⟩
  · have t : z ∈ tors L := by simpa using add_mem_tors (s (hA z hz).2).1 hx
    exact ⟨t, by rw [normalisedValue_mul, map_mul, norm_mul, norm_shift c.pol hx t, norm_shift c.pol (neg_mem_tors hx) t, (s (hA z hz).1).2,
      (s (hA z hz).2).2, one_mul]⟩
  · obtain ⟨a, b⟩ := mul_ne_zero_iff.1 hz
    exact (e _ (right_ne_zero_of_mul a)).trans ((mul_div_mul_right _ _ b).trans (mul_div_mul_left _ _ (Complex.exp_ne_zero _))).symm

end Fn

theorem finite_quot {V : Type} [AddCommGroup V] [IsAddTorsionFree V] {N T : Submodule ℤ V} (fg : N.FG) {q : ℕ} (hq : q ≠ 0)
    (h : ∀ x ∈ T, q • x ∈ N) : Finite (T ⧸ N.comap T.subtype) := by
  have := Module.Finite.iff_fg.2 fg
  have : Module.Finite ℤ T := .of_injective ((q • LinearMap.id : V →ₗ[ℤ] V).restrict h)
    fun a b e => Subtype.ext (nsmul_right_injective hq (congrArg Subtype.val e))
  refine Module.finite_of_fg_torsion _ ((Submodule.mkQ_surjective _).forall.2 fun x => ⟨⟨q, by simpa⟩, ?_⟩)
  exact (Submodule.Quotient.mk_eq_zero (N.comap T.subtype) (x := (q : ℤ) • x)).2 (by simpa using h x x.2)

end ArtinSoluble.Z.K.WeilPairingLegendre
