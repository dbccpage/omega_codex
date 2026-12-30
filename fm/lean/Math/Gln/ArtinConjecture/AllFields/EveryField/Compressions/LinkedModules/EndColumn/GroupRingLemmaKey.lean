import Gln.ArtinConjecture.AllFields.EveryField.Compressions.LinkedModules.EndColumn.NilpotentIdeal
namespace ArtinAllFields.EF.Rat.LinkedModules.EndColumn
open Gal Gal.Det Polynomial
variable (p : ℕ) [Fact p.Prime] (odd : p ≠ 2) {n c k : ℕ} {R K : Type} [Ring R] [Field K] [CharP K p] [Algebra K R] {h : c + k ≤ n} {i m : Fin (n + 1)} (x : R →ₐ[K] MatrixVectorAlgebra n K)
  {φ : R} (ind : Function.Injective fun a : Fin (n + 1) → ℕ => ∏ j, ch j (x φ) ^ a j)

def Cubic {T : Type} (F : R → T) : Prop := ∀ v a b c, (x a).y = 0 → (x b).y = 0 → (x c).y = 0 → F (v + a * b * c) = F v

theorem cubic : Cubic x x := fun _ _ _ _ a b _ => by simp [mul_nil a b]

include odd ind

variable (m) in
theorem exists_limit : ∃ e : R, x e * x e = x e ∧ (∀ j, ch j (x e) = (Pi.single m 1 : _ → K) j) ∧ ∀ F : R → K, Cubic x F →
    (∀ (𝒜 : Subalgebra K ((Fin (n + 1) → K) → K)) u, HasCoordinatesIn 𝒜 u → (fun t => F (u t)) ∈ 𝒜) → ∀ g, (∀ r : ℕ, F (φ ^ r * g * φ ^ r) = 0) → F (e * g * e) = 0 := by
  obtain ⟨μ, hμ⟩ : ∃ μ : _ → K, ∀ j, ch j (x φ) ^ p = μ j := ⟨_, fun _ => rfl⟩
  replace ind : Function.Injective fun a : Fin (n + 1) → ℕ => ∏ j, μ j ^ a j := by
    simp only [← hμ, pow_right_comm _ p, Finset.prod_pow]; exact (frobenius_inj K p).comp ind
  have inj : Function.Injective μ := fun i j e => by
    simpa [Pi.single_apply] using congrFun (@ind (Pi.single i 1) (Pi.single j 1) (by simpa [Pi.single_apply])) i
  have cong {T : Type} {F : R → T} (H : Cubic x F) (f g : K[X]) (e : ∀ j, f.eval (μ j) = g.eval (μ j)) (u v) : F (u * aeval (φ ^ p) f * v) = F (u * aeval (φ ^ p) g * v) := by
    obtain ⟨d, e⟩ : ∏ j, (X - C (μ j)) ∣ f - g := Fintype.prod_dvd_of_coprime (pairwise_coprime_X_sub_C inj) fun j => dvd_iff_isRoot.2 (by simp [e])
    obtain ⟨N, z, q⟩ : ∃ N, (x N).y = 0 ∧ aeval (φ ^ p) (∏ j, (X - C (μ j))) = N ^ p := by
      refine ⟨aeval φ (pol (x φ) .univ), by rw [← aeval_algHom_apply, cayley], ?_⟩
      rw [← expand_aeval, ← map_pow]; simp [pol, ← Finset.prod_pow, sub_pow_char, ← hμ]
    obtain ⟨r, hr⟩ : ∃ r, p = r + 3 := ⟨p - 3, by have := (Fact.out : p.Prime).two_le; omega⟩
    rw [← H (u * aeval (φ ^ p) g * v) (u * N) N (N * N ^ r * aeval (φ ^ p) d * v) (by simp [z]) z (by simp [z]), eq_add_of_sub_eq' e, map_add, map_mul, q,
      show N ^ p = N ^ (r + 3) by rw [hr]]
    simp only [pow_succ', mul_add, add_mul, mul_assoc]
  obtain ⟨L, hL⟩ : ∃ L : (Fin (n + 1) → K) →ₗ[K] K[X], ∀ s j, (L s).eval (μ j) = s j := ⟨_, fun s j => Lagrange.eval_interpolate_at_node s inj.injOn (Finset.mem_univ j)⟩
  obtain ⟨e, he⟩ : ∃ e : (Fin (n + 1) → K) →ₗ[K] R, ∀ s, aeval (φ ^ p) (L s) = e s := ⟨(aeval (φ ^ p)).toLinearMap ∘ₗ L, fun _ => rfl⟩
  refine ⟨e (Pi.single m 1), ?_, fun j => by rw [← he, ← aeval_algHom_apply, ch_aeval_eq_eval, map_pow, map_pow, hμ, hL], fun F H P g z => ?_⟩
  · simpa [he] using cong (cubic x) (L (Pi.single m 1) * L (Pi.single m 1)) (L (Pi.single m 1)) (by simp +contextual [hL, Pi.single_apply]) 1 1
  obtain ⟨𝒜, lin, dense⟩ := exists_dense ind
  refine congrFun (dense _ (P 𝒜 (fun s => e s * g * e s) fun ψ => lin.pair (fun s => ψ ∘ₗ .mulLeft K (e s * g) ∘ₗ e) fun v =>
    lin (ψ ∘ₗ .mulRight K (e v) ∘ₗ .mulRight K g ∘ₗ e)) fun r => ?_) (Pi.single m 1)
  have k := cong H (L (μ ^ r)) (X ^ r) (by simp [hL])
  rw [he, aeval_X_pow, ← pow_mul] at k
  exact (by simpa using k (e (μ ^ r) * g) 1 : _ = F (e (μ ^ r) * g * φ ^ (p * r))).trans (.trans (by simpa [mul_assoc] using k 1 (g * φ ^ (p * r))) (z (p * r)))

theorem key (en : IsEnd c k m) (ne : i ≠ m) (D : R →ₗ[K] MatrixVectorAlgebra n K →ₗ[K] K) (θ β γ : R →ₗ[K] K) (hD : ∀ u v b, cut h b = 0 → D (u * v) b = D u (x v * b) + D v (b * x u))
    (hz : ∀ u b, cut h b = 0 → b.y = 0 → D u b = 0) (hβ : ∀ u v, β (u * v) = (x u).y i i * β v + β u * (x v).y m m) (hγ : ∀ u v, γ (u * v) = (x u).y m m * γ v + γ u * (x v).y i i)
    (hθ : ∀ u v, (x u).y = 0 → (x v).y = 0 → θ (u * v) = γ u * β v + β u * γ v) {Γ : Submonoid R} (sp : ∀ G : R →ₗ[K] K, (∀ g ∈ Γ, G g = 0) → ∀ g, G g = 0) (un : ∀ g ∈ Γ, IsUnit g)
    (mem : φ ∈ Γ) (hF : ∀ g ∈ Γ, D g (pp m (x g)) + om i m (x g) * θ g = 0) {a b} (a0 : (x a).y = 0) (b0 : (x b).y = 0) : γ a * β b = 0 := by
  obtain ⟨e, id, d, H⟩ := exists_limit p odd m x ind
  have E0 := (corner h en id d id id).1
  have G : D (e * (a * b) * e) (x e) + θ (e * (a * b) * e) = 0 := by
    refine sp ((D.flip (x e) + θ) ∘ₗ .mulRight K e ∘ₗ .mulLeft K e) (fun g hg => show D (e * g * e) (x e) + θ (e * g * e) = 0 from ?_) (a * b)
    have F := H (fun g => D g (pp m (x g)) + om i m (x g) * θ g) (fun v a b c a0 b0 c0 => by
        have P := truncation_productPolynomial_eq_zero h (x v) en
        beta_reduce
        rw [cubic x v a b c a0 b0 c0, D.map_add, θ.map_add, LinearMap.add_apply, hD _ _ _ P, hz (a * b) _ (by simp [P]) (by simp [c0]), hz c _ (by simp [P]) (by simp [a0]),
          hθ _ _ (by simp [a0]) c0]
        simp [hβ, hγ, a0, b0])
      (fun 𝒜 u I => have J : HasCoordinatesIn 𝒜 fun t => x (u t) := fun ψ => I (ψ ∘ₗ x.toLinearMap)
        𝒜.add_mem (J.pp.pair (fun t => D (u t)) fun v => I (D.flip v)) (𝒜.mul_mem J.om (I θ))) g fun r => hF _ (mul_mem (mul_mem (pow_mem mem r) hg) (pow_mem mem r))
    have l : x e * x (e * g * e) = x (e * g * e) := by simp only [map_mul, ← mul_assoc, id]
    have r : x (e * g * e) * x e = x (e * g * e) := by simp only [map_mul, mul_assoc, id]
    have o (j) (h : j ≠ m) : ch j (x (e * g * e)) = 0 := by simp [d, h]
    have u : ch m (x (e * g * e)) ≠ 0 := by simpa [d] using (((un g hg).map x).map (ch m)).ne_zero
    beta_reduce at F
    generalize x (e * g * e) = w at F l r o u
    obtain ⟨f, q⟩ : X ∣ pol w {m}ᶜ ^ 2 := dvd_pow (dvd_trans (by simp [o i ne]) (Finset.dvd_prod_of_mem (fun j => X - C (ch j w)) (a := i) (by simpa))) two_ne_zero
    have z := hz (e * g * e) _ (by simp [E0, truncation_productPolynomial_eq_zero h w en]) (corner h en (a := pp m w) id d (by rw [pp, q, map_mul, aeval_X, ← mul_assoc, l])
      (by rw [pp, q, mul_comm X, map_mul, aeval_X, mul_assoc, r])).2
    rw [map_sub, map_smul, ch_pp_eq_prod_sub_sq w ne, o i ne, smul_eq_mul] at z
    rw [om, o i ne] at F
    have v : ∏ j ∈ Finset.erase {m}ᶜ i, (ch m w - ch j w) ≠ 0 := Finset.prod_ne_zero_iff.2 (by simp +contextual [o, u])
    exact mul_left_cancel₀ (pow_ne_zero 2 (mul_ne_zero u v)) (by linear_combination F - z)
  rw [← mul_assoc, mul_assoc _ b, hD _ _ _ E0, hz _ _ (by simp [E0]) (by simp [b0]), hz _ _ (by simp [E0]) (by simp [a0]), hθ _ _ (by simp [a0]) (by simp [b0])] at G
  simp only [← ch_eq] at d
  simpa [hβ, hγ, a0, b0, d, ne] using G

end ArtinAllFields.EF.Rat.LinkedModules.EndColumn
