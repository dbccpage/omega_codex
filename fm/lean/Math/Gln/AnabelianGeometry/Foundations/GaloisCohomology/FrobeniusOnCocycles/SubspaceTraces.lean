import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.TameInertia.TopologicallyUnipotent
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.TameInertia.TraceIdentity
noncomputable section
open Classical Matrix
namespace PadicSections.G.FunctionFieldLanglands.ProductFormulaTraceTheory.SubspaceTraces
section
variable {k A B C : Type} [Field k] [AddCommGroup A] [Module k A] [AddCommGroup B] [Module k B] [AddCommGroup C] [Module k C]
  [Module.Finite k A] [Module.Finite k B] [Module.Finite k C] (ι : A →ₗ[k] B) (e : B →ₗ[k] C) (hι : Function.Injective ι) (he : Function.Surjective e)
  (h0 : ∀ a, e (ι a) = 0) (S : A →ₗ[k] A) (T : B →ₗ[k] B) (U : C →ₗ[k] C) (h1 : ∀ a, T (ι a) = ι (S a)) (h2 : ∀ b, e (T b) = U (e b))
include hι he h0 h1 h2
theorem cp (hk : ∀ b, e b = 0 → ∃ a, ι a = b) : T.charpoly = S.charpoly * U.charpoly := by
  obtain ⟨σ, hσ⟩ := e.exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 he)
  have hs : ∀ c, e (σ c) = c := fun c => congrArg (· c) hσ
  let E : (A × C) ≃ₗ[k] B := .ofBijective (ι.coprod σ) ⟨(injective_iff_map_eq_zero _).2 fun x hx => by
    have h : x.2 = 0 := by simpa [h0, hs] using congrArg e hx
    exact Prod.ext (hι (by simpa [h] using hx)) h, fun b => by
    obtain ⟨a, ha⟩ := hk (b - σ (e b)) (by simp [hs])
    exact ⟨(a, e b), by simp [ha]⟩⟩
  have e0 : ∀ x, E x = ι x.1 + σ x.2 := fun _ => rfl
  have e1 : ∀ a, E.symm (ι a) = (a, 0) := fun a => E.symm_apply_eq.2 (by simp [e0])
  have e2 : ∀ b, (E.symm b).2 = e b := fun b => by
    obtain ⟨x, rfl⟩ := E.surjective b
    rw [E.symm_apply_apply]; simp [e0, h0, hs]
  let a := Module.finBasis k A
  let c := Module.finBasis k C
  rw [← E.symm.charpoly_conj, ← LinearMap.charpoly_toMatrix _ (a.prod c), ← S.charpoly_toMatrix a, ← U.charpoly_toMatrix c,
    ← charpoly_fromBlocks_zero₂₁ _ (LinearMap.toMatrix (a.prod c) (a.prod c) (E.symm.conj T)).toBlocks₁₂]
  congr 1
  ext (i | i) (j | j)
  · simp [LinearMap.toMatrix_apply, e0, h1, e1]
  · rfl
  · simp [LinearMap.toMatrix_apply, e0, h1, e1]
  · simp [LinearMap.toMatrix_apply, e0, e2, h2, hs]
theorem cd : S.charpoly * U.charpoly ∣ T.charpoly := by
  have m : ∀ b ∈ LinearMap.ker e, T b ∈ LinearMap.ker e := fun b hb => by rw [LinearMap.mem_ker, h2, hb, map_zero]
  let ι' := ι.codRestrict (LinearMap.ker e) h0
  have h : ∀ a, T.restrict m (ι' a) = ι' (S a) := fun a => Subtype.ext (h1 a)
  rw [cp (LinearMap.ker e).subtype e Subtype.val_injective he (fun a => a.2) (T.restrict m) T U (fun _ => rfl) h2 fun b hb => ⟨⟨b, hb⟩, rfl⟩,
    cp ι' (LinearMap.range ι').mkQ (fun a b h => hι (congrArg Subtype.val h)) (Submodule.mkQ_surjective _)
      (fun a => (Submodule.Quotient.mk_eq_zero _).2 ⟨a, rfl⟩) S (T.restrict m)
      ((LinearMap.range ι').mapQ _ (T.restrict m) (by rintro _ ⟨a, rfl⟩; exact ⟨_, (h a).symm⟩)) h (fun _ => rfl)
      fun b hb => (Submodule.Quotient.mk_eq_zero _).1 hb]
  exact mul_dvd_mul_right (dvd_mul_right _ _) _
end
theorem trace_pi_eq_sum_trace_blocks {k : Type} [Field k] {n : ℕ} {e : Fin n → ℕ} (T : (∀ i, Fin (e i) → k) →ₗ[k] (∀ i, Fin (e i) → k)) :
    LinearMap.trace k _ T = ∑ i, LinearMap.trace k _ (LinearMap.proj i ∘ₗ T ∘ₗ LinearMap.single k (fun i => Fin (e i) → k) i) := by
  have : T = ∑ i, (T ∘ₗ LinearMap.single k (fun i => Fin (e i) → k) i) ∘ₗ LinearMap.proj i := LinearMap.ext fun v => by
    simp [← map_sum, Finset.univ_sum_single]
  conv_lhs => rw [this]
  rw [map_sum]
  exact Finset.sum_congr rfl fun i _ => LinearMap.trace_comp_comm' _ _
theorem ptr {l : ℕ} [Fact l.Prime] {V : Type} [AddCommGroup V] [Module (PadicAlgClosure₃ l) V] [Module.Finite (PadicAlgClosure₃ l) V] (T : V →ₗ[PadicAlgClosure₃ l] V) {j : ℕ} (hj : 1 ≤ j) :
    psm T.charpoly.roots j = LinearMap.trace _ _ (T ^ j) := by
  let a := Module.finBasis (PadicAlgClosure₃ l) V
  rw [← T.charpoly_toMatrix a, TopologicallyUnipotent.psm_charpoly_roots_eq_trace_pow _ j hj, LinearMap.trace_eq_matrix_trace _ a, LinearMap.toMatrix_pow]
variable {k : Type} [Field k] {d e e' : ℕ}
theorem li {b : Matrix (Fin d) (Fin e) k} (hb : Function.Injective b.mulVec) : ∃ L : Matrix (Fin e) (Fin d) k, L * b = 1 := by
  obtain ⟨L, h⟩ := (toLin' b).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 hb)
  exact ⟨LinearMap.toMatrix' L, by simpa [LinearMap.toMatrix'_comp] using congrArg LinearMap.toMatrix' h⟩
theorem fac {b : Matrix (Fin d) (Fin e) k} {b' : Matrix (Fin d) (Fin e') k} (h : ∀ v, b' *ᵥ v ∈ Set.range b.mulVec) : ∃ c : Matrix (Fin e) (Fin e') k, b' = b * c := by
  choose c hc using h
  refine ⟨of fun i j => c (Pi.single j 1) i, ?_⟩
  ext i j
  have := congrFun (hc (Pi.single j 1)) i
  rw [mulVec_single_one] at this
  exact this.symm
theorem trace_eq_of_intertwining_bases {b : Matrix (Fin d) (Fin e) k} {b' : Matrix (Fin d) (Fin e') k} (hb : Function.Injective b.mulVec) (hb' : Function.Injective b'.mulVec)
    (h : ∀ v, b' *ᵥ v ∈ Set.range b.mulVec) (h' : ∀ v, b *ᵥ v ∈ Set.range b'.mulVec) {F : Matrix (Fin d) (Fin d) k} {A : Matrix (Fin e) (Fin e) k} {A' : Matrix (Fin e') (Fin e') k} (a : F * b = b * A) (a' : F * b' = b' * A') :
    A'.trace = A.trace := by
  obtain ⟨c, hc⟩ := fac h
  obtain ⟨c', hc'⟩ := fac h'
  have x : c * c' = 1 := TraceIdentity.cancel hb (by rw [← Matrix.mul_assoc, ← hc, ← hc', Matrix.mul_one])
  have y : A' = c' * (A * c) := TraceIdentity.cancel hb' (by rw [← Matrix.mul_assoc, ← hc', ← Matrix.mul_assoc, ← a, Matrix.mul_assoc, ← hc, a'])
  rw [y, trace_mul_comm, Matrix.mul_assoc, x, Matrix.mul_one]
end PadicSections.G.FunctionFieldLanglands.ProductFormulaTraceTheory.SubspaceTraces
