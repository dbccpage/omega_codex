import Gln.GaussianModel.FormsAsCovers.MainTheorem.ExactTests.Height.ChernClass.Curvature
import Gln.GaussianModel.FormsAsCovers.MainTheorem.ExactTests.Height.ChernClass.RayCoordinates

noncomputable section
namespace FormsAsCovers.Summit.Height
open scoped PowerSeries Ring TensorProduct
open PowerSeries (X coeff)
open Finset
open Matrix
variable {R U V ι : Type} [CommRing R] [Algebra ℂ R] [AddCommGroup U] [Module R U] [AddCommGroup V] [Module R V] [Fintype ι] {B : LinearMap.BilinForm R U} {H H' : Submodule R U}

variable (B) in
structure Splitting (P : Pairing R V) where
  graph : Submodule R (U × V × V)
  same {x} : x ∈ graph → P.B x.2.1 x.2.2 = B x.1 x.1

def Splitting.jets {P : Pairing R V} (S : Splitting B P) : Subalgebra ℂ (Jet B × P.Jet) where
  carrier := {x | x.2.v = x.1.v ∧ x.2.D = x.1.D ∧ (x.1.d, x.2.d) ∈ S.graph}
  algebraMap_mem' _ := ⟨rfl, rfl, zero_mem _⟩
  add_mem' x y := ⟨congr($(x.1) + $(y.1)), congr($(x.2.1) + $(y.2.1)), add_mem x.2.2 y.2.2⟩
  mul_mem' {a b} x y := ⟨congr($(x.1) * $(y.1)), by
    have := S.same (add_mem x.2.2 y.2.2)
    simp [x.1, y.1, x.2.1, y.2.1] at this ⊢; linear_combination this - S.same x.2.2 - S.same y.2.2,
    by simpa [x.1, y.1] using add_mem (S.graph.smul_mem a.1.v y.2.2) (S.graph.smul_mem b.1.v x.2.2)⟩

theorem IsBracket.exists_splitting (b : IsBracket B) (h : IsNull B H) (k : IsNull B H') (r : U) : ∃ (V : Type) (_ : AddCommGroup V) (_ : Module R V) (P : Pairing R V)
    (S : Splitting B P) (u : H →ₗ[R] V) (v : H' →ₗ[R] V) (E : V), (∀ x : H, (x.1, u x, 0) ∈ S.graph) ∧ (∀ x : H', (x.1, 0, v x) ∈ S.graph) ∧ (r, E, E) ∈ S.graph := by
  have : IsAddTorsionFree R := .of_isTorsionFree ℂ R
  let P : Pairing R (H × H' × R) := ⟨.mk₂ R (fun x y => 2 * (B x.1 y.2.1 + x.2.2 * B r y.2.1 + y.2.2 * B x.1 r) + x.2.2 * y.2.2 * B r r) (by intros; simp; ring) (by intros; simp; ring)
    (by intros; simp; ring) (by intros; simp; ring), fun (x, _, c) (_, y, d) (x', _, c') (_, y', d') => (smul_right_inj (three_ne_zero' ℕ)).1 <| by
      linear_combination (norm := (simp only [LinearMap.mk₂_apply, h _ x.2 _ x'.2, k _ y.2 _ y'.2]; ring1))
        12 * (b.four x x' y y' + c * b.four x' r y y' + c' * b.four x r y y' + d * b.four x x' r y' + d' * b.four x x' r y + c * c' * b.four r r y y' + d * d' * b.four x x' r r) +
        6 * (c * d * b.four x' r r y' + c * d' * b.four x' r r y + c' * d * b.four x r r y' + c' * d' * b.four x r r y) +
        4 * (c * c' * (d * b.four r r r y' + d' * b.four r r r y) + d * d' * (c * b.four x' r r r + c' * b.four x r r r)) + 2 * c * c' * d * d' * b.four r r r r⟩
  refine ⟨_, _, _, P, ⟨((H.subtype.coprod (H'.subtype.coprod (.toSpanSingleton R U r))).prod ((LinearMap.id.prodMap (.prodMap 0 .id)).prod (.prodMap 0 .id))).range, ?_⟩,
    .inl .., .inr .. ∘ₗ .inl .., (0, 0, 1), fun x => ⟨(x, 0), by simp⟩, fun x => ⟨(0, x, 0), by simp⟩, (0, 0, 1), by simp⟩
  rintro _ ⟨⟨x, y, c⟩, rfl⟩
  simp [P, h _ x.2 _ x.2, k _ y.2 _ y.2, b.symm y x, b.symm y r, b.symm r x]; ring

theorem Splitting.exists_ray {P : Pairing R V} (S : Splitting B P) {ρ α a : ι → Jet B} {u v E : ι → V} {r : ι → U} {δ} (hu : ∀ i, ((α i).d, u i, 0) ∈ S.graph ∧ (α i).D = 0)
    (hv : ∀ i, ((a i).d, 0, v i) ∈ S.graph ∧ (a i).D = 0) (hr : ∀ i, (r i, E i, E i) ∈ S.graph) (log : ∀ i, (ρ i).d = (ρ i).v • (δ + r i)) (one : ∑ i, ρ i * a i * α i = 1) :
    ∃ ω ω', letI γ i := u i + (α i).v • (ω + E i); letI γ' i := (ρ i).v • (v i + (a i).v • (ω' + E i))
      (δ, ω, ω') ∈ S.graph ∧ (fun i => (α i).v) ⬝ᵥ (fun i => (ρ i * a i).v) = 1 ∧ dot (fun i => (ρ i * a i).v) γ = 0 ∧ dot (fun i => (α i).v) γ' = 0 ∧
      ∀ i j c, E j = E i → IsUnit (ρ i) → (ρ i).Flat c → (ρ i * a i * α j, P.ray (fun i => (α i).v) (fun i => (ρ i * a i).v) γ γ' c i j) ∈ S.jets := by
  have val : ∑ i, (ρ i).v * (a i).v * (α i).v = 1 := by simpa using congr(($one).v)
  have mean {W : Type} [AddCommGroup W] [Module R W] (f g : ι → W) (w) (e : ∀ i, g i = f i + ((ρ i).v * (a i).v * (α i).v) • w) : ∑ i, g i = 0 ↔ -∑ i, f i = w := by
    simp [e, sum_add_distrib, ← sum_smul, val, neg_eq_iff_add_eq_zero]
  have mem := neg_mem (sum_mem (t := univ) fun i _ => S.graph.smul_mem (ρ i).v <|
    add_mem (add_mem (S.graph.smul_mem (a i).v (hu i).1) (S.graph.smul_mem (α i).v (hv i).1)) (S.graph.smul_mem ((a i).v * (α i).v) (hr i)))
  generalize e : (-∑ i : ι, _ : U × V × V) = Z at mem
  obtain ⟨δ', ω, ω'⟩ := Z
  simp only [Prod.ext_iff, Prod.fst_neg, Prod.snd_neg, Prod.fst_sum, Prod.snd_sum] at e
  obtain rfl : δ' = δ := e.1.symm.trans ((mean _ _ δ fun i => by simp [log]; module).1 ((Jet.sum_d ..).symm.trans congr(($one).d)))
  refine ⟨ω, ω', mem, (dotProduct_comm ..).trans val, (mean _ _ ω fun i => by simp; module).2 e.2.1, (mean _ _ ω' fun i => by simp; module).2 e.2.2, fun i j c same unit flat => ?_⟩
  have D : (ρ i).D = (ρ i).v * (P.B (ω + E i) (ω' + E i) - c) := (Jet.isUnit_v unit).mul_left_cancel <| by
    have := S.same (add_mem mem (hr i))
    simp only [Jet.Flat, log, map_smul, LinearMap.smul_apply, smul_eq_mul, Prod.mk_add_mk] at flat this; linear_combination flat - (ρ i).v ^ 2 * this
  convert S.jets.mul_mem (y := (α j, ⟨(α j).v, (u j, 0), 0⟩)) (S.jets.mul_mem (x := (ρ i, ⟨(ρ i).v, (ρ i).v • (ω + E i, ω' + E i), (ρ i).D⟩)) (y := (a i, ⟨(a i).v, (0, v i), 0⟩))
    ⟨rfl, rfl, by simpa [log] using S.graph.smul_mem (ρ i).v (add_mem mem (hr i))⟩ ⟨rfl, (hv i).2.symm, (hv i).1⟩) ⟨rfl, (hu j).2.symm, (hu j).1⟩ using 1
  refine Prod.ext rfl ?_
  ext <;> simp [Pairing.ray, same, D] <;> first | ring1 | module

theorem IsBracket.exists_model (b : IsBracket B) {h : IsNull B H} {k : IsNull B H'} {α a p q : ι → Jet B} (x : ∀ i, α i ∈ Jet.hol B h ∧ p i ∈ Jet.hol B h)
    (y : ∀ i, a i ∈ Jet.hol B k ∧ q i ∈ Jet.hol B k) (zero : α ⬝ᵥ p = 0 ∧ a ⬝ᵥ q = 0) (ρ σ e : (Jet B)ˣ) (s : ι → Bool)
    (one : ∑ i, (ρ * cond (s i) e 1).1 * a i * α i = 1) (two : ∑ i, (σ * cond (s i) e⁻¹ 1).1 * q i * p i = 1) :
    ∃ (V : Type) (_ : AddCommGroup V) (_ : Module R V) (m : Model R V ι) (S : Splitting B m.toPairing),
      (∀ i j c, s j = s i → (ρ * cond (s i) e 1).1.Flat c → ((ρ * cond (s i) e 1).1 * a i * α j, m.ray m.α m.a m.γ m.γ' c i j) ∈ S.jets) ∧
      (∀ i j c, s j = s i → (σ * cond (s i) e⁻¹ 1).1.Flat c → ((σ * cond (s i) e⁻¹ 1).1 * q i * p j, m.ray m.p m.q m.β m.β' c i j) ∈ S.jets) ∧
      ∀ i, (α i).d = 0 → (a i).d = 0 → ∃ l ∈ S.graph, (ρ * cond (s i) e 1).1.d = (ρ * cond (s i) e 1).1.v • l.1 ∧ m.γ i = m.α i • l.2.1 ∧ m.γ' i = m.a i • l.2.2 := by
  have log (u : (Jet B)ˣ) : ∃ δ, u.1.d = u.1.v • δ := ⟨u⁻¹.1.v • u.1.d, by rw [smul_smul, ← Jet.mul_v]; simp⟩
  choose δ log using log
  have unit : e.1.v * e⁻¹.1.v = 1 := congr(($e.mul_inv).v)
  have inv : e⁻¹.1.d = -e⁻¹.1.v • δ e := congr(($(Jet.eq_inv e.mul_inv)).d).trans (by dsimp only; rw [log]; linear_combination (norm := module) (-e⁻¹.1.v * unit) • δ e)
  obtain ⟨V, _, _, P, S, u, v, E, hu, hv, hE⟩ := b.exists_splitting h k (δ e)
  have left i : (ρ * cond (s i) e 1).1.d = (ρ * cond (s i) e 1).1.v • (δ ρ + cond (s i) (1 : R) 0 • δ e) := by cases s i <;> simp [log]; module
  obtain ⟨ω, ω', mem, a₁, a₂, a₃, a₄⟩ := S.exists_ray (fun i => ⟨hu ⟨_, (x i).1.1⟩, (x i).1.2⟩) (fun i => ⟨hv ⟨_, (y i).1.1⟩, (y i).1.2⟩)
    (E := fun i => cond (s i) (1 : R) 0 • E) (fun i => S.graph.smul_mem (cond (s i) 1 0) hE) left one
  obtain ⟨π, π', -, b₁, b₂, b₃, b₄⟩ := S.exists_ray (δ := δ σ) (fun i => ⟨hu ⟨_, (x i).2.1⟩, (x i).2.2⟩) (fun i => ⟨hv ⟨_, (y i).2.1⟩, (y i).2.2⟩)
    (E := fun i => -cond (s i) (1 : R) 0 • E) (fun i => S.graph.smul_mem (-cond (s i) 1 0) hE) (fun i => by cases s i <;> simp [log σ, inv]; module) two
  have derive {H : Submodule R U} (u : H →ₗ[R] V) {α p : ι → Jet B} (x : ∀ i, (α i).d ∈ H) (y : ∀ i, (p i).d ∈ H) (zero : α ⬝ᵥ p = 0) (c : R) (w : V) {f g : ι → V}
      (e : ∀ i, f i + g i = c • (u ((α i).v • ⟨_, y i⟩ + (p i).v • ⟨_, x i⟩) + (α i * p i).v • w)) : ∑ i, f i = -∑ i, g i := by
    rw [eq_neg_iff_add_eq_zero, ← sum_add_distrib]
    simp only [e, ← Finset.smul_sum]
    rw [sum_add_distrib, ← map_sum, ← sum_smul, ← Jet.sum_v, ← dotProduct, zero, show ∑ i, ((α i).v • ⟨_, y i⟩ + (p i).v • ⟨_, x i⟩ : H) = 0 by
      ext; simpa [dotProduct] using congr(($zero).d)]
    simp
  have weight i : (ρ * cond (s i) e 1).1.v * (σ * cond (s i) e⁻¹ 1).1.v = ρ.1.v * σ.1.v := by cases s i <;> simp; linear_combination ρ.1.v * σ.1.v * unit
  refine ⟨V, _, _, ⟨P, _, _, _, _, _, _, _, _, _, _, ⟨⟨a₁, b₁, by simpa [dotProduct] using congr(($(zero.1)).v)⟩, a₂, b₂, rfl, ?_⟩,
    ⟨⟨(dotProduct_comm ..).trans a₁, (dotProduct_comm ..).trans b₁, ?_⟩, a₃, b₃, rfl, ?_⟩⟩, S, fun i j c e => a₄ i j c (by rw [e]) (Units.isUnit _),
    fun i j c e => b₄ i j c (by rw [e]) (Units.isUnit _), fun i z z' => ⟨_, add_mem mem (S.graph.smul_mem (cond (s i) 1 0) hE), left i, ?_⟩⟩
  · exact derive u (x · |>.1.1) (x · |>.2.1) zero.1 1 (ω + π) fun i => by simp only [map_add, map_smul, Jet.mul_v]; module
  · simp only [dotProduct, Jet.mul_v, mul_mul_mul_comm _ (a _).v, weight, ← mul_sum]
    exact mul_eq_zero_of_right _ (by simpa [dotProduct] using congr(($(zero.2)).v))
  · exact derive v (y · |>.1.1) (y · |>.2.1) zero.2 (ρ.1.v * σ.1.v) (ω' + π') fun i => by simp only [map_add, map_smul, Jet.mul_v, ← weight i]; module
  · dsimp only
    rw [show (⟨_, (x i).1.1⟩ : H) = 0 from Subtype.ext z, show (⟨_, (y i).1.1⟩ : H') = 0 from Subtype.ext z']
    simp only [map_zero, zero_add, Jet.mul_v, mul_smul]; exact ⟨rfl, rfl⟩

end FormsAsCovers.Summit.Height
