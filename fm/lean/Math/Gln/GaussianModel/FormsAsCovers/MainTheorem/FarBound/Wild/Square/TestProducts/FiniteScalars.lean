import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Wild.Square.TestProducts.FlandersDefects
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.LatticeTests.PascalMatrices

noncomputable section

namespace FormsAsCovers.Summit.Far.Halves.Kept

open GaussianFoundations GaussianFoundations.Laurent Set Diagonal
open Grand.Variety (emb Consts ev od commute_evenEmbedding_oddEmbedding)
open Matrix (single)

variable {K F₀ F E : Type} [OpField K] [OpField F₀] [OpField F] [Consts K F₀] [AddCommGroup E] [Module ℚ E] (u : E → ℕ → F₀)

theorem map_odd₂ (f : F₀ →ₒ F) (a) : f (od a) = od (f a) := PartialClassEmbedding.op_move ..

theorem hom_ev (f : F₀ →ₒ F) (a) : f (ev a) = ev (f a) := PartialClassEmbedding.op_move ..

variable (K) in
def unitProductAddClosure (ψ : E) : AddSubmonoid (ℕ → F₀) := .closure {z | ∃ (φ : E) (k : K), z = fun j => ev (u (ψ + φ) j * u (-φ) j) * emb K F₀ k}

theorem exists_unitProductAddClosure [Algebra ℚ K] (unit : ∀ φ j, IsUnit (u φ j))
    (f : F₀ →ₒ F) (x : AddChar E F) (scalar : ∀ (g : Laurent.Sym) ψ, g • x ψ = x ψ) (A : Finset E) {S : Set (F →+* F)} {ε : ℝ} (pos : 0 < ε)
    (twists : ∀ c : AddChar E K, ∃ θ ∈ S, ∀ ψ ∈ A, θ (x ψ) = x ψ * od (f (emb K F₀ (c ψ)))) :
    ∃ z : E → ℕ → F₀, (∀ ψ, z ψ ∈ unitProductAddClosure K u ψ) ∧ ∃ θ : F →+* F, θ ∈ S ∧
      ∀ j, ∃ p q : Fˣ, ∀ ψ ∈ A, ∃ e, od p.1 * θ (x ψ) * od q.1 = od e ∧ ‖e - f (z ψ j)‖ ≤ ε := by
  obtain ⟨k, _, c, σ, φ, bad, -, few, good⟩ := PartialClassEmbedding.exists_pascal A pos
  obtain ⟨κ⟩ := Transport.Toeplitz.nonempty_units K (Fin k)
  obtain ⟨θ, old, new⟩ := twists ((RingHom.comp od κ).toMonoidHom.compAddChar c)
  obtain ⟨e₀, const⟩ : ∃ e₀ : _ →+* F, ∀ a, f (emb K F₀ (od (κ a))) = e₀ a := ⟨(f.comp (emb K F₀)).toRingHom.comp (.comp od κ), fun _ => rfl⟩
  have comm (s a) : Commute (ev s) (e₀ a) := by rw [← const, map_odd₂, map_odd₂]; exact commute_evenEmbedding_oddEmbedding ..
  have central (ψ) (s : F) : Commute (x ψ) s := (Apart.of_fixed (scalar · ψ)).commute
  refine ⟨fun ψ => ∑ i ∈ badᶜ, fun j => ev (u (ψ + φ i) j * u (-φ i) j) * emb K F₀ (od (κ (c ψ * σ (single i i 1)))),
    fun _ => sum_mem fun _ _ => AddSubmonoid.subset_closure ⟨_, _, rfl⟩, θ, old, fun j => ?_⟩
  let diag (q : Fin k → F) := ∑ i, ev (q i) * e₀ (σ (single i i 1))
  have on (q i j) : diag q * e₀ (σ (single i j 1)) = ev (q i) * e₀ (σ (single i j 1)) := by
    simp only [diag, Finset.sum_mul, mul_assoc, ← map_mul e₀, ← map_mul σ]
    rw [Fintype.sum_eq_single i fun k n => by simp [n], Matrix.single_mul_single_same, one_mul]
  have one : ∑ i, e₀ (σ (single i i 1)) = 1 := by simp only [← map_sum, Matrix.sum_single_one, map_one]
  have inv {p q} (h : ∀ i, p i * q i = 1) : diag p * diag q = 1 := (Finset.mul_sum ..).trans <| .trans (Finset.sum_congr rfl fun i _ => by
    rw [comm, ← mul_assoc, on, comm, mul_assoc, ← map_mul, h]; simp) one
  have mul (a b) (s t : F₀) : x a * f s * (x b * f t) = x (a + b) * f (s * t) := by rw [(central b _).symm.mul_mul_mul_comm, x.map_add_eq_mul, map_mul]
  let U (φ : Fin k → E) : Fˣ := ⟨diag fun i => x (-φ i) * f (u (φ i) j), diag fun i => x (φ i) * f (unit (φ i) j).unit⁻¹.1,
    inv fun _ => by rw [mul]; simp, inv fun _ => by rw [mul]; simp⟩
  refine ⟨U φ, U (-φ), fun ψ m => ?_⟩
  let g := U φ * (x ψ * e₀ (c ψ)) * (U (-φ)).1
  refine ⟨g * ∑ i, e₀ (σ (single i i 1)), ?_, ?_⟩
  · rw [one, new ψ m]; simp only [mul_one, g, map_mul, show od (x ψ) = _ from scalar .., ← const]; rfl
  dsimp only
  rw [Finset.sum_apply, map_sum, Finset.sum_congr (s₁ := badᶜ) (g := fun i => g * e₀ (σ (single i i 1))) rfl fun i o => ?_]
  · grw [← Finset.mul_sum, ← mul_sub, OpField.rank_mul_le_right, ← bad.sum_add_sum_compl, add_sub_cancel_right, norm_sum_le,
      Finset.sum_le_card_nsmul _ (fun i => ‖e₀ (σ (single i i 1))‖) _ fun i _ => (eq_inv_of_mul_eq_one_right (Transport.Toeplitz.norm_single (e₀.comp σ) i)).le,
      Fintype.card_fin, nsmul_eq_mul, few, mul_inv_cancel_right₀ (NeZero.ne _)]
  obtain ⟨l, sum, shift⟩ := good ψ m i (Finset.mem_compl.1 o)
  change _ = diag _ * _ * diag _ * _
  rw [mul_assoc (diag _ * _), on, comm, ← (central ψ _).left_comm, ← mul_assoc, mul_assoc (x ψ), mul_assoc (diag _), ← map_mul e₀, shift, on, map_mul f, const, hom_ev f,
    mul_assoc (x ψ), ← (comm ..).right_comm, ← map_mul ev, mul, ← mul_assoc, ← show ev (x ψ) = x ψ from scalar .., ← map_mul ev, ← mul_assoc, ← x.map_add_eq_mul, sum]
  simp

end FormsAsCovers.Summit.Far.Halves.Kept
