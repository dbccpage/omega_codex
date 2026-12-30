import Gln.GaussianModel.FormsAsCovers.MainTheorem.ExactTests.Height.ChernClass.CurvatureDeterminant
import Gln.GaussianModel.FormsAsCovers.MainTheorem.ExactTests.Height.ChernClass.Jet

noncomputable section
namespace FormsAsCovers.Summit.Height
open scoped PowerSeries Ring TensorProduct
open PowerSeries (X coeff)
open Finset
open Matrix
variable {R V ι : Type} [CommRing R] [AddCommGroup V] [Module R V] [Fintype ι]

namespace Pairing
variable (P : Pairing R V) (α a p q : ι → R) (γ γ' β β' : ι → V) (ξ η : R)

abbrev Jet := Height.Jet (P.B.compl₁₂ (.fst R V V) (.snd R V V))

def ray : Matrix ι ι P.Jet := of fun i j => ⟨a i * α j, (a i • γ j, α j • γ' i), P.B (γ j) (γ' i) - ξ * (a i * α j)⟩

theorem trace_ray : (P.ray α a γ γ' ξ).trace = ⟨α ⬝ᵥ a, (dot a γ, dot α γ'), ∑ i, P.B (γ i) (γ' i) - ξ * (α ⬝ᵥ a)⟩ := by
  rw [dotProduct_comm]; ext <;> simp [trace, ray, dot, dotProduct, Prod.fst_sum, Prod.snd_sum, mul_sum]

def contract (x y : P.Jet) : V ⊗[R] V × V × V × R → V ⊗[R] V × V × V × R → R
  | (ω, r, s, t), (ω', r', s', t') =>
    P.Q ((x.v * y.v) • ω + x.v • r ⊗ₜ y.d.1 + y.v • x.d.1 ⊗ₜ s + t • x.d.1 ⊗ₜ y.d.1) ω' + P.Q (x.v • ω + x.d.1 ⊗ₜ s) (r' ⊗ₜ y.d.2) + P.Q (y.v • ω + r ⊗ₜ y.d.1) (x.d.2 ⊗ₜ s') +
      t' * P.Q ω (x.d.2 ⊗ₜ y.d.2) + (x.D - x.v * ξ) * (P.B (y.v • s + t • y.d.1) s' + t' * P.B s y.d.2) +
      (y.D - y.v * η) * (P.B (x.v • r + t • x.d.1) r' + t' * P.B r x.d.2 + (x.D - x.v * ξ) * t * t')

theorem mixed_ray (x y : P.Jet) : mixed Jet.D (x • P.ray α a γ γ' ξ) (y • (P.ray p q β β' η)ᵀ) =
    P.contract ξ η x y (∑ i, γ i ⊗ₜ β i, dot p γ, dot α β, α ⬝ᵥ p) (∑ i, γ' i ⊗ₜ β' i, dot q γ', dot a β', a ⬝ᵥ q) := by
  let F : _ →+ _ →+ R := .mk' (fun u => .mk' (P.contract ξ η x y u) fun _ _ => by simp [contract, TensorProduct.add_tmul, TensorProduct.tmul_add]; ring) fun _ _ => by
    ext : 1; simp [contract, TensorProduct.add_tmul, TensorProduct.tmul_add]; ring
  rw [show ∀ u v, P.contract ξ η x y u v = F u v from fun _ _ => rfl]
  simp only [dot, dotProduct, prod_mk_sum, map_sum, AddMonoidHom.finsetSum_apply, mixed]
  congr! 2; simp [F, contract, ray]; ring

end Pairing

section
variable (r c x q c' x' q' : R)

def sorted := c + x + q
def wedge : LinearMap.BilinForm R R := .mul R R

@[simp high] theorem sorted_add : sorted c x q + sorted c' x' q' = sorted (c + c') (x + x') (q + q') := by unfold sorted; ring
@[simp high] theorem sorted_sub : sorted c x q - sorted c' x' q' = sorted (c - c') (x - x') (q - q') := by unfold sorted; ring
@[simp high] theorem sorted_mul : sorted c x 0 * sorted c' x' 0 = sorted (c * c') (c • x' + c' • x) (wedge x x') := by simp [sorted, wedge]; ring

@[simp] theorem sorted_neg : -sorted c x q = sorted (-c) (-x) (-q) := by unfold sorted; ring
@[simp] theorem sorted_one : r + sorted c x q = sorted (r + c) x q ∧ sorted c x q + r = sorted (c + r) x q ∧ r - sorted c x q = sorted (r - c) (-x) (-q) ∧
    sorted c x q - r = sorted (c - r) x q ∧ r * sorted c x q = sorted (r * c) (r • x) (r • q) ∧
    sorted c x q * r = sorted (r * c) (r • x) (r • q) := by simp [sorted]; grind

end

macro "sort_forms " P:term ", " a:ident b:ident c:ident a':ident b':ident c':ident : tactic => `(tactic| (
  have left x ω : Pairing.Q $P (x ⊗ₜ x) ω = 0 := self_eq_neg.1 (Pairing.Q_left ..)
  have right x ω : Pairing.Q $P ω (x ⊗ₜ x) = 0 := self_eq_neg.1 (Pairing.Q_right ..)
  have first ω := And.intro (Pairing.Q_left $P $a $b ω) (And.intro (Pairing.Q_left $P $a $c ω) (Pairing.Q_left $P $b $c ω))
  have second ω := And.intro (Pairing.Q_right $P $a' $b' ω) (And.intro (Pairing.Q_right $P $a' $c' ω) (Pairing.Q_right $P $b' $c' ω))
  simp [Pairing.contract, Jet.log, sq, TensorProduct.add_tmul, TensorProduct.tmul_add, TensorProduct.sub_tmul, TensorProduct.tmul_sub, TensorProduct.neg_tmul, TensorProduct.tmul_neg,
    ← TensorProduct.smul_tmul', left, right, first, second]
  obtain ⟨B, Q, eB, eQ, back⟩ : ∃ (B : _ → _ → _) (Q : _ → _ → _), (∀ x y, Pairing.B $P x y = sorted 0 (B x y) 0) ∧ (∀ x y, Pairing.Q $P x y = sorted 0 0 (Q x y)) ∧
    (∀ x y, Q x y = Pairing.Q $P x y) ∧ ∀ x y x' y', wedge (B x x') (B y y') = Pairing.Q $P (x ⊗ₜ y) (x' ⊗ₜ y') :=
    ⟨fun x y => Pairing.B $P x y, fun x y => Pairing.Q $P x y, by simp [sorted, wedge]⟩
  simp only [eB, eQ]
  simp (maxSteps := 1000000) [-smul_eq_mul, -Pairing.Q_tmul, back, left, right, first, second]
  refine congr (congr (congrArg _ ?_) ?x) ?y
  case' x | y => match_scalars))

namespace Model
variable (m : Model R V (Option ι))

structure Fits (u : Monad m.Jet ι) (ξ η n : R) : Prop where
  A : u.A = m.ray (m.α ∘ some) (m.a ∘ some) (m.γ ∘ some) (m.γ' ∘ some) ξ
  B : u.B = (m.ray (m.p ∘ some) (m.q ∘ some) (m.β ∘ some) (m.β' ∘ some) η)ᵀ
  log : m.γ none = m.α none • u.l.d.1 ∧ m.γ' none = m.a none • u.l.d.2 ∧ u.l.D = n - ξ
  left : ∑ i, m.B (m.γ i) (m.γ' i) = ξ - n * (m.a none * m.α none)
  right : ∑ i, m.B (m.β i) (m.β' i) = η + n * (m.q none * m.p none)

theorem dot_some (w : Option ι → R) (γ : Option ι → V) : dot (w ∘ some) (γ ∘ some) = dot w γ - w none • γ none := by simp [dot]
theorem dotProduct_some (v w : Option ι → R) : (v ∘ some) ⬝ᵥ (w ∘ some) = v ⬝ᵥ w - v none * w none := dot_some v w

variable {m} {u : Monad m.Jet ι} {ξ η n : R} (h : m.Fits u ξ η n)
include h

theorem Fits.a : u.a = m.ray m.α m.a m.γ m.γ' (ξ - n) none none := by
  have := h.left
  rw [Monad.a, h.A, Pairing.trace_ray]
  ext <;> simp [Pairing.ray, dot_some, dotProduct_some, m.half.unit, m.half.dot, m.half'.dot] at this ⊢ <;> grind

theorem Fits.b : u.b = m.ray m.p m.q m.β m.β' (η + n) none none := by
  have := h.right
  rw [Monad.b, h.B, trace_transpose, Pairing.trace_ray]
  ext <;> simp [Pairing.ray, dot_some, dotProduct_some, m.half.unit, m.half.dot, m.half'.dot] at this ⊢ <;> grind

variable [Algebra ℂ R]

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
theorem Fits.gram_eq [DecidableEq ι] {g k : m.Jet} (hg : (1 + .const n * (1 - u.a - u.b)) * g = 1) (hk : (1 + .const n * (1 - u.a)) * k = 1) :
    (1 + ξ + (1 + Jet.const n * (1 - u.a)).log k.v) * (1 - η - (1 + Jet.const n * (1 - u.a - u.b)).log g.v + (1 + Jet.const n * (1 - u.a)).log k.v) -
      (1 + n) * u.green Jet.D ξ n g (1 - .const n * k) = (1 + n) * g.v * m.gram (Pi.single none 1) (Pi.single none 1) (n * g.v) := by
  have : IsAddTorsionFree R := .of_isTorsionFree ℂ R
  have eg := Jet.eq_inv hg; have ek := Jet.eq_inv hk
  replace hg := congr(($hg).v); replace hk := congr(($hk).v)
  generalize g.v = j, k.v = i at *
  have single (γ : Option ι → V) : dot (Pi.single none 1 : _ → R) γ = γ none := by simp [dot]
  have sum (γ β : Option ι → V) : ∑ i, (γ ∘ some) i ⊗ₜ[R] (β ∘ some) i = ∑ i, γ i ⊗ₜ β i - γ none ⊗ₜ β none := by simp
  have one y := one_smul m.Jet (m.ray _ _ _ _ ξ) ▸ m.mixed_ray (m.α ∘ some) (m.a ∘ some) (m.p ∘ some) (m.q ∘ some) (m.γ ∘ some) (m.γ' ∘ some) (m.β ∘ some) (m.β' ∘ some) ξ η 1 y
  simp only [Monad.green, h.A, h.B, Pairing.mixed_ray, one, gram, single, dotProduct_single_one, single_one_dotProduct, sum, dot_some, dotProduct_some, m.half.unit, m.half.dot,
    m.half'.unit, m.half'.dot, h.left, h.right, h.a, h.b] at eg ek hg hk ⊢
  obtain ⟨e₁, e₂, e₃⟩ := h.log
  simp only [Pairing.ray, of_apply, e₁, e₂] at eg ek hg hk ⊢
  generalize ∑ i, m.γ i ⊗ₜ[R] m.β i = ω, ∑ i, m.γ' i ⊗ₜ[R] m.β' i = ω', m.α none = α, m.a none = a, m.p none = p, m.q none = q, m.β none = β, m.β' none = β', m.θ = θ, m.θ' = θ',
    u.l = l at eg ek hg hk e₃ ⊢
  obtain ⟨v, ⟨l, l'⟩, _⟩ := l
  subst eg ek e₃
  clear * - hg hk this
  simp at hg hk
  sort_forms m.toPairing, θ l β θ' l' β' <;> clear * - hg hk <;> grobner

end Model
end FormsAsCovers.Summit.Height
