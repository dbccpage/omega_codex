import Gln.ArtinConjecture.SolubleLayers.Lagrangians.Hermitian
set_option linter.unusedSectionVars false
noncomputable section
namespace ArtinSoluble.T.Weil
open Finset Module
open scoped Classical

lemma sum_mem_of_free (G : Type) {X M : Type} [Group G] [Fintype G] [MulAction G X] [AddCommGroup M] (N : AddSubgroup M) (f : X → M)
    (s : Finset X) (hs : ∀ x ∈ s, ∀ g : G, g • x ∈ s) (hf : ∀ x ∈ s, ∀ g : G, g • x = x → g = 1)
    (h : ∀ x ∈ s, ∑ g : G, f (g • x) ∈ N) : ∑ x ∈ s, f x ∈ N := by
  induction s using Finset.strongInduction with
  | H s ih =>
  rcases s.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
  · simp
  have ho : univ.image (fun g : G => g • x) ⊆ s := image_subset_iff.2 fun g _ => hs x hx g
  rw [← sum_sdiff ho, sum_image fun a _ b _ e => inv_mul_eq_one.1 (hf x hx _ (by rw [mul_smul, ← e, inv_smul_smul]))]
  refine N.add_mem (ih _ (sdiff_ssubset ho (by simp)) (fun y hy g => ?_) (fun y hy => hf y (sdiff_subset hy))
    fun y hy => h y (sdiff_subset hy)) (h x hx)
  simp only [mem_sdiff, mem_image, mem_univ, true_and, not_exists] at hy ⊢
  exact ⟨hs y hy.1 g, fun a e => hy.2 (g⁻¹ * a) (by rw [mul_smul, e, inv_smul_smul])⟩

variable {F R V E Ω : Type} [Field F] [StarRing F] [Fintype F] [Quad F] [CommRing R]
  [AddCommGroup V] [Module F V] [Herm F V] [Fintype V] [AddCommGroup E] [Module F E] [Fintype E] [AddCommGroup Ω] [Module R Ω]

lemma sum_sub_mem {M : Type} [AddCommGroup M] (N : AddSubgroup M) (f : E → M) (h : ∀ x, ∑ t : unitary F, f (t.1 • x) ∈ N) :
    ∑ x, f x - f 0 ∈ N := by
  rw [← sum_erase_eq_sub (mem_univ _)]
  exact sum_mem_of_free (unitary F) N f _ (fun x hx g => by simpa [smul_eq_zero_iff_eq] using hx)
    (fun x hx g e => Subtype.ext (smul_left_injective F (ne_of_mem_erase hx) (e.trans (one_smul F x).symm))) fun x _ => h x

variable (F R) in
structure Psi where
  χ : AddChar F R
  real : ∀ a, star a = a → χ a = 1
  unit : ∃ a, IsUnit (χ a - 1)
  card : (Nat.card (unitary F) : R) = 0

namespace Psi
variable (ψ : Psi F R)
lemma congr {a b : F} (h : a - star a = b - star b) : ψ.χ a = ψ.χ b := by
  rw [← sub_add_cancel a b, AddChar.map_add_eq_mul, ψ.real (a - b) (by rw [star_sub]; linear_combination -h), one_mul]
include ψ in
lemma sum_unitary (φ : Ω) : ∑ _t : unitary F, φ = 0 := by
  rw [sum_const, card_univ, ← Nat.card_eq_fintype_card, ← Nat.cast_smul_eq_nsmul R, ψ.card, zero_smul]
include ψ in
lemma sum_const (φ : Ω) : ∑ _x : E, φ = φ := sub_eq_zero.1 (sum_sub_mem (F := F) ⊥ (fun _ : E => φ) fun _ => ψ.sum_unitary φ)
lemma eq_zero {φ : Ω} {b : F} (hb : b ≠ 0) (h : ∀ c, ψ.χ (c * b) • φ = φ) : φ = 0 := by
  obtain ⟨a, ha⟩ := ψ.unit
  rw [← ha.smul_eq_zero, sub_smul, one_smul, sub_eq_zero]; simpa [hb] using h (a / b)
end Psi

variable (V Ω) in
structure Heis (ψ : Psi F R) where
  ρ : V → End R Ω
  zero : ρ 0 = 1
  mul : ∀ x y, ρ x * ρ y = ψ.χ ⟪x, y⟫ • ρ (x + y)
attribute [simp] Heis.zero

namespace Heis
variable {ψ : Psi F R} (H : Heis V Ω ψ) {L L' : Submodule F V} {a b : End R Ω}
lemma congr {s t : F} {x y : V} (e : x = y) (h : s - star s = t - star t) : ψ.χ s • H.ρ x = ψ.χ t • H.ρ y := by rw [e, ψ.congr h]
lemma comm (x y : V) : H.ρ x * H.ρ y = ψ.χ (2 * ⟪x, y⟫) • (H.ρ y * H.ρ x) := by
  rw [H.mul, H.mul, smul_smul, ← AddChar.map_add_eq_mul]; exact H.congr (add_comm _ _) (by simp; ring)
lemma add {x y : V} (h : ⟪x, y⟫ = 0) : H.ρ (x + y) = H.ρ x * H.ρ y := by simp [H.mul, h]
lemma commute {x y : V} (h : ⟪x, y⟫ = 0) : Commute (H.ρ x) (H.ρ y) := by simpa [h, commute_iff_eq] using H.comm x y
lemma mul_neg (x : V) : H.ρ x * H.ρ (-x) = 1 := by rw [H.mul, ψ.real _ (by simp)]; simp

def traces : Submodule R (End R Ω) := Submodule.span R (Set.range fun x => ∑ t : unitary F, H.ρ (t.1 • x))
def Normal (a : End R Ω) : Prop := a - 1 ∈ H.traces

lemma normal_sum (l : E →ₗ[F] V) (f : E → F) (h0 : f 0 = 0) (h : ∀ (t : unitary F) x, f (t.1 • x) = f x) :
    H.Normal (∑ x, ψ.χ (f x) • H.ρ (l x)) := by
  have := sum_sub_mem (F := F) H.traces.toAddSubgroup (fun x => ψ.χ (f x) • H.ρ (l x)) fun x => by
    simp only [h, map_smul, ← smul_sum]; exact H.traces.smul_mem _ (Submodule.subset_span ⟨_, rfl⟩)
  simpa [h0, Normal] using this

variable {H} in
lemma Normal.mul (ha : H.Normal a) (hb : H.Normal b) : H.Normal (a * b) := by
  have h : H.traces * H.traces ≤ H.traces := by
    rw [traces, Submodule.span_mul_span, Submodule.span_le]
    rintro _ ⟨_, ⟨x, rfl⟩, _, ⟨y, rfl⟩, rfl⟩
    have e : ∀ t : unitary F, H.ρ (t.1 • x) * ∑ s : unitary F, H.ρ (s.1 • y) =
        ∑ s : unitary F, ψ.χ ⟪x, s.1 • y⟫ • H.ρ (t.1 • (x + s.1 • y)) := fun t => by
      rw [mul_sum, ← Equiv.sum_comp (Equiv.mulLeft t)]
      simp only [H.mul, Equiv.coe_mulLeft, Submonoid.coe_mul, mul_smul, form_unit, smul_add]
    simp only [sum_mul, e]; rw [sum_comm]; simp only [← smul_sum]
    exact Submodule.sum_mem _ fun s _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)
  rw [Normal, show a * b - 1 = (a - 1) * (b - 1) + (a - 1) + (b - 1) by noncomm_ring]
  exact add_mem (add_mem (h (Submodule.mul_mem_mul ha hb)) ha) hb

lemma avg_ρ {x : V} (hx : x ≠ 0) : ∑ y, H.ρ y * H.ρ x * H.ρ (-y) = 0 := by
  obtain ⟨z, hz⟩ : ∃ z, ⟪z, x⟫ ≠ 0 := by
    by_contra! h; exact hx (Herm.nondeg (F := F) x fun y => orth_symm (h y))
  have e : ∀ y, H.ρ y * H.ρ x * H.ρ (-y) = ψ.χ (2 * ⟪y, x⟫) • H.ρ x := fun y => by
    rw [H.comm, smul_mul_assoc, mul_assoc, H.mul_neg, mul_one]
  refine ψ.eq_zero (mul_ne_zero Quad.two hz) fun c => ?_
  simp only [e, smul_sum, smul_smul, ← AddChar.map_add_eq_mul]
  exact Fintype.sum_equiv (Equiv.addLeft (c • z)) _ _ fun y => by congr 2; simp; ring

lemma _root_.ArtinSoluble.T.Weil.unit_ne_zero (t : unitary F) : t.1 ≠ 0 := right_ne_zero_of_mul_eq_one t.2.1

variable {H} in
lemma Normal.avg (ha : H.Normal a) : ∑ y, H.ρ y * a * H.ρ (-y) = 1 := by
  have h : ∀ b ∈ H.traces, ∑ y, H.ρ y * b * H.ρ (-y) = 0 := fun b hb => by
    induction hb using Submodule.span_induction with
    | mem _ h =>
      obtain ⟨x, rfl⟩ := h
      rcases eq_or_ne x 0 with rfl | hx
      · simp only [smul_zero, ψ.sum_unitary]; simp
      simp only [mul_sum, sum_mul]; rw [sum_comm]
      exact sum_eq_zero fun t _ => H.avg_ρ (smul_ne_zero (unit_ne_zero t) hx)
    | zero => simp
    | add _ _ _ _ h k => simp [mul_add, add_mul, sum_add_distrib, h, k]
    | smul _ _ _ h => simp [← smul_sum, h]
  simpa only [mul_sub, sub_mul, mul_one, H.mul_neg, sum_sub_distrib, ψ.sum_const, sub_eq_zero] using h _ ha

structure IsWeil (g : Uni F V) (a : End R Ω) : Prop where
  normal : H.Normal a
  conj : ∀ x, a * H.ρ x = H.ρ (g.1 x) * a

lemma isWeil_sum (g : Uni F V) : H.IsWeil g (∑ x, H.ρ (g.1 x) * H.ρ (-x)) := by
  constructor
  · have h := H.normal_sum (g.1.toLinearMap - LinearMap.id : V →ₗ[F] V) (fun x => -⟪g.1 x, x⟫) (by simp)
      fun t x => by rw [map_smul, form_unit]
    simp only [LinearMap.sub_apply, LinearEquiv.coe_coe, LinearMap.id_apply] at h
    simp only [H.mul, neg_right, ← sub_eq_add_neg]; exact h
  · intro y
    simp only [sum_mul, mul_sum, H.mul, smul_mul_assoc, mul_smul_comm, smul_smul, ← AddChar.map_add_eq_mul]
    exact Fintype.sum_equiv (Equiv.subRight y) _ _ fun x => H.congr (by simp; abel) (by simp; ring)

variable {H} in
lemma IsWeil.mul {g g' : Uni F V} (h : H.IsWeil g a) (k : H.IsWeil g' b) : H.IsWeil (g * g') (a * b) :=
  ⟨h.1.mul k.1, fun x => by rw [mul_assoc, k.2, ← mul_assoc, h.2]; rfl⟩
variable {H} in
lemma IsWeil.eq_one (h : H.IsWeil 1 a) : a = 1 := by
  have e : ∀ x, H.ρ x * a = a * H.ρ x := fun x => (h.2 x).symm
  simpa only [e, mul_assoc, H.mul_neg, mul_one, ψ.sum_const] using h.1.avg
variable {H} in
lemma IsWeil.unique {g : Uni F V} (h : H.IsWeil g a) (k : H.IsWeil g b) : a = b :=
  left_inv_eq_right_inv (mul_inv_cancel g ▸ h.mul (H.isWeil_sum g⁻¹)).eq_one (inv_mul_cancel g ▸ (H.isWeil_sum g⁻¹).mul k).eq_one

def weil : Representation R (Uni F V) Ω where
  toFun g := ∑ x, H.ρ (g.1 x) * H.ρ (-x)
  map_one' := (H.isWeil_sum 1).eq_one
  map_mul' g g' := (H.isWeil_sum _).unique ((H.isWeil_sum g).mul (H.isWeil_sum g'))
lemma isWeil (g : Uni F V) : H.IsWeil g (H.weil g) := H.isWeil_sum g
lemma weil_ρ (g : Uni F V) (x : V) (φ : Ω) : H.weil g (H.ρ x φ) = H.ρ (g.1 x) (H.weil g φ) := congr($((H.isWeil g).2 x) φ)

def S : Representation R (unitary F) Ω := H.weil.comp (scal V)
lemma S_ρ (t : unitary F) (x : V) (φ : Ω) : H.S t (H.ρ x φ) = H.ρ (t.1 • x) (H.S t φ) := H.weil_ρ _ _ _
def Inv (v : Ω) : Prop := ∀ t, H.S t v = v

variable {H} in
lemma Normal.exists_trace (ha : H.Normal a) : ∃ b : End R Ω, ∀ φ, a φ = φ + ∑ t, H.S t (b (H.S t⁻¹ φ)) := by
  have h : ∀ a ∈ H.traces, ∃ b : End R Ω, ∀ φ, a φ = ∑ t, H.S t (b (H.S t⁻¹ φ)) := fun a ha => by
    induction ha using Submodule.span_induction with
    | mem _ h => obtain ⟨x, rfl⟩ := h; exact ⟨H.ρ x, fun φ => by simp [S_ρ]⟩
    | zero => exact ⟨0, by simp⟩
    | add _ _ _ _ h k => obtain ⟨b, h⟩ := h; obtain ⟨c, k⟩ := k; exact ⟨b + c, by simp [h, k, sum_add_distrib]⟩
    | smul r _ _ h => obtain ⟨b, h⟩ := h; exact ⟨r • b, by simp [h, smul_sum]⟩
  obtain ⟨b, hb⟩ := h _ ha
  exact ⟨b, fun φ => by simp [← hb]⟩
variable {H} in
lemma Normal.exists_norm (ha : H.Normal a) {v : Ω} (hv : H.Inv v) : ∃ y, a v = v + ∑ t, H.S t y :=
  let ⟨b, hb⟩ := ha.exists_trace; ⟨b v, by simp only [hb, hv _]⟩

def proj (L : Submodule F V) : End R Ω := ∑ x : L, H.ρ x
lemma proj_apply (φ : Ω) : H.proj L φ = ∑ x : L, H.ρ x φ := by simp [proj]
def Fixed (L : Submodule F V) (φ : Ω) : Prop := ∀ x ∈ L, H.ρ x φ = φ
lemma normal_proj (L : Submodule F V) : H.Normal (H.proj L) := by simpa [proj] using H.normal_sum L.subtype 0 rfl fun _ _ => rfl
lemma proj_comm {x : V} (hx : x ∈ perp L) (φ : Ω) : H.proj L (H.ρ x φ) = H.ρ x (H.proj L φ) := by
  simp only [proj_apply, map_sum]; exact sum_congr rfl fun y _ => congr($((H.commute (hx y y.2)).eq.symm) φ)
lemma fixed_proj (hL : L ≤ perp L) (φ : Ω) : H.Fixed L (H.proj L φ) := fun x hx => by
  simp only [proj_apply, map_sum]
  exact Fintype.sum_equiv (Equiv.addLeft ⟨x, hx⟩) _ _ fun y => by simp [H.add (hL hx y y.2)]
lemma proj_ρ (hL : L ≤ perp L) {x : V} (hx : x ∈ L) (φ : Ω) : H.proj L (H.ρ x φ) = H.proj L φ := by
  rw [H.proj_comm (hL hx), H.fixed_proj hL φ x hx]
variable {H} in
lemma Fixed.proj_eq {φ : Ω} (h : H.Fixed L φ) : H.proj L φ = φ := by
  rw [proj_apply, sum_congr rfl fun (x : L) _ => h x x.2, ψ.sum_const]
lemma proj_eq_zero (hL : L ≤ perp L) {φ : Ω} (h : H.Fixed L' φ) {x z : V} (hx : x ∈ L) (hx' : x ∈ L') (hz : ⟪z, x⟫ ≠ 0) :
    H.proj L (H.ρ z φ) = 0 := by
  refine ψ.eq_zero (mul_ne_zero Quad.two (mt orth_symm hz)) fun c => ?_
  conv_rhs => rw [← H.proj_ρ hL (L.smul_mem c hx), ← End.mul_apply (H.ρ _), H.comm]
  simp [h _ (L'.smul_mem c hx'), mul_left_comm]
lemma weil_proj (g : Uni F V) (φ : Ω) : H.weil g (H.proj L φ) = H.proj (L.map g.1.toLinearMap) (H.weil g φ) := by
  simp only [proj_apply, map_sum, weil_ρ]; exact Fintype.sum_equiv (g.1.submoduleMap L).toEquiv _ _ fun _ => rfl
end Heis

lemma cayley_ne (c : skewAdjoint F) : 2 * c.1 - 1 ≠ 0 := fun h => Quad.two (F := F) (by
  have k := congrArg star h; simp at k; linear_combination -h - k)
def cayley (c : skewAdjoint F) : unitary F := ⟨(2 * c + 1) / (2 * c - 1), Unitary.mem_iff_star_mul_self.2 (by
  have h := cayley_ne c
  rw [star_div₀, div_mul_div_comm, div_eq_one_iff_eq (mul_ne_zero (star_ne_zero.2 h) h)]; simp; ring)⟩
lemma cayley_mul (c : skewAdjoint F) : (cayley c).1 * (2 * c - 1) = 2 * c + 1 := div_mul_cancel₀ _ (cayley_ne c)
lemma sum_cayley {M : Type} [AddCommGroup M] (f : unitary F → M) : ∑ t, f t = f 1 + ∑ c, f (cayley c) := by
  have h2 := Quad.two (F := F)
  have h1 : ∀ c : skewAdjoint F, (cayley c).1 - 1 ≠ 0 := fun c h => h2 (by linear_combination (2 * c.1 - 1) * h - cayley_mul c)
  rw [← add_sum_erase _ _ (mem_univ 1)]; congr 1; symm
  refine sum_bij (fun c _ => cayley c) (fun c _ => mem_erase.2 ⟨fun h => h1 c (by simp [h]), mem_univ _⟩) (fun c _ d _ e => ?_) (fun t ht => ?_) fun _ _ => rfl
  · have k := cayley_mul d; rw [← e] at k
    exact Subtype.ext (mul_left_cancel₀ (mul_ne_zero h2 (h1 c)) (by linear_combination cayley_mul c - k))
  · have h : 2 * (t.1 - 1) ≠ 0 := mul_ne_zero h2 (sub_ne_zero.2 fun h => ne_of_mem_erase ht (Subtype.ext h))
    let c : skewAdjoint F := ⟨(t.1 + 1) / (2 * (t.1 - 1)), by
      rw [skewAdjoint.mem_iff, star_div₀, ← neg_div, div_eq_div_iff (star_ne_zero.2 h) h]; simp; linear_combination 4 * t.2.1⟩
    have e : c.1 * (2 * (t.1 - 1)) = t.1 + 1 := div_mul_cancel₀ _ h
    exact ⟨c, mem_univ _, Subtype.ext (mul_right_cancel₀ (cayley_ne c) (by linear_combination cayley_mul c - e))⟩
lemma Psi.sum_skew (ψ : Psi F R) (φ : Ω) : ∑ _c : skewAdjoint F, φ = -φ :=
  eq_neg_of_add_eq_zero_right ((sum_cayley fun _ => φ).symm.trans (ψ.sum_unitary φ))
lemma Psi.sum_skew_mul (ψ : Psi F R) {b : F} (hb : star b = b) (h0 : b ≠ 0) : ∑ c : skewAdjoint F, ψ.χ (c * b) = 0 := by
  refine ψ.eq_zero (mul_ne_zero Quad.two h0) fun a => ?_
  simp only [smul_eq_mul, mul_sum, ← AddChar.map_add_eq_mul]
  exact Fintype.sum_equiv (Equiv.addLeft ⟨a - star a, by simp [skewAdjoint.mem_iff]⟩) _ _ fun c => ψ.congr (by simp [hb]; ring)
lemma Psi.sum_gauss (ψ : Psi F R) {A : Submodule F V} (hA : MaxIso A) (G : V → Ω) (φ : Ω) (h1 : ∀ x ∈ A, G x = φ)
    (h0 : ∀ x, ∀ y ∈ A, ⟪x, y⟫ ≠ 0 → G x = 0) : ∑ c : skewAdjoint F, ∑ x, ψ.χ (c * ⟪x, x⟫) • G x = -φ := by
  rw [sum_comm, ← ψ.sum_const (E := A) (-φ)]; symm
  refine Fintype.sum_of_injective Subtype.val Subtype.val_injective _ _ (fun x hx => ?_) fun x => ?_
  · by_cases! h : ∀ y ∈ A, ⟪x, y⟫ = 0
    · rw [← sum_smul, ψ.sum_skew_mul (by simp) fun k => hx ⟨⟨x, hA.max x h k⟩, rfl⟩, zero_smul]
    · obtain ⟨y, hy, h⟩ := h; simp [h0 x y hy h]
  · simp only [hA.iso x.2 x x.2, h1 x x.2, mul_zero, AddChar.map_zero_eq_one, one_smul, ψ.sum_skew]

namespace Heis
variable {ψ : Psi F R} (H : Heis V Ω ψ) {L L' : Submodule F V} {a : End R Ω} {v : Ω}
lemma S_cayley (c : skewAdjoint F) : H.S (cayley c) = ∑ x, ψ.χ (c * ⟪x, x⟫) • H.ρ x := by
  have h2 := Quad.two (F := F)
  symm; refine Fintype.sum_equiv (Equiv.smulRight (div_ne_zero (cayley_ne c) h2)) _ _ fun x => ?_
  rw [H.mul, scal_apply, Equiv.smulRight_apply, smul_smul, ← mul_div_assoc, cayley_mul]
  exact H.congr (by match_scalars; field_simp; ring) (by simp; field_simp; ring)

theorem proj_norm (hL : MaxIso L) (φ : Ω) : H.proj L (∑ t, H.S t φ) = 0 := by
  have e : ∀ t, H.proj L (H.S t φ) = H.proj L (H.S t (H.proj L φ)) := fun t => by
    rw [H.proj_apply φ, map_sum, map_sum, sum_congr rfl fun (x : L) _ => by rw [H.S_ρ, H.proj_ρ hL.iso (L.smul_mem _ x.2)], ψ.sum_const]
  have hf := H.fixed_proj hL.iso φ
  rw [map_sum, sum_congr rfl fun t _ => e t, sum_cayley]
  generalize H.proj L φ = φ at hf
  simp only [S_cayley, LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul]
  rw [ψ.sum_gauss hL _ (H.proj L φ) (fun x hx => H.proj_ρ hL.iso hx φ) fun x y hy h => H.proj_eq_zero hL.iso hf hy hy h]; simp

lemma proj_normal (hL : MaxIso L) (hv : H.Inv v) (ha : H.Normal a) : H.proj L (a v) = H.proj L v := by
  obtain ⟨y, hy⟩ := ha.exists_norm hv; rw [hy, map_add, H.proj_norm hL, add_zero]
lemma proj_proj (hL : MaxIso L) (hv : H.Inv v) : H.proj L (H.proj L' v) = H.proj L v := H.proj_normal hL hv (H.normal_proj _)
end Heis
end ArtinSoluble.T.Weil
