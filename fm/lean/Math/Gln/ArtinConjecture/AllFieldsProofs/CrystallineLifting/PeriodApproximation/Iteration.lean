import Gln.Functoriality.SmallRank.PadicHodgeTheory.PotentialDiagonalisability.GaloisActionSpecialisation
set_option autoImplicit false
open scoped TensorProduct Matrix
open Ideal PadicHodge
noncomputable section
namespace ArtinAllFieldsProofs.SuccessiveApproximationLemma
theorem exists_N' {B D : Type} [CommRing B] [CommRing D] {S : Ab B D} {n : ℕ} {h c : ℕ}
    (hc : ∀ a, ∀ y ∈ S.G h a, ∃ x ∈ S.F (a - c), S.φ x = S.π ^ h * x ∧ S.ξ ^ h ∣ S.ι x - y)
    (P Q y₀ : Matrix (Fin n) (Fin n) D) (hQP : Q * P = S.ξ ^ h • 1) {bP bQ b0 : ℤ}
    (hP : S.HasEntriesInLattice h bP P) (hQ : S.HasEntriesInLattice (2 * h) bQ Q) (h0 : S.HasEntriesInLattice h b0 y₀) (s : ℤ)
    (η : Matrix (Fin n) (Fin n) D) (hη1 : S.HasEntriesInLattice h (c + 2 * h - bQ - bP + 1) η) (hη2 : S.HasEntriesInLattice h (s + c - bP - b0) η) :
    ∃ (N : Matrix (Fin n) (Fin n) B) (z v : Matrix (Fin n) (Fin n) D),
      S.HasEntriesInFiltration s N ∧ N.map S.φ = S.π ^ h • N ∧ Q * N.map S.ι = S.ξ ^ h • z ∧
      N.map S.ι + P * η * (y₀ + z) = S.ξ ^ h • v := by
  have hq : ∀ z, Q * (P * η * z) = S.ξ ^ h • (η * z) := fun z => by
    rw [Matrix.mul_assoc P, ← Matrix.mul_assoc, hQP, Matrix.smul_mul, Matrix.one_mul]
  let St : ℕ → Matrix (Fin n) (Fin n) B × Matrix (Fin n) (Fin n) D → Prop := fun k x =>
    x.1.map S.φ = S.π ^ h • x.1 ∧ Q * x.1.map S.ι = S.ξ ^ h • x.2 ∧
      S.HasEntriesInLattice h (s + c + k) (x.1.map S.ι + P * η * (y₀ + x.2))
  have st0 : St 0 (0, 0) := ⟨by simp, by simp, by
    simpa using ((hP.mul hη2).mul h0).mono le_rfl (by omega)⟩
  have nxt : ∀ k x, St k x → ∃ x', St (k + 1) x' ∧ S.HasEntriesInFiltration (s + k) (x'.1 - x.1) := by
    rintro k ⟨N, z⟩ ⟨a1, a2, a3⟩
    obtain ⟨N', z', v, b1, b2, b3, b4, b5⟩ := Ab.step hc hQ _ _ (z + η * (y₀ + z)) a3
      (by rw [Matrix.mul_add, a2, hq, smul_add])
    refine ⟨(N + N', z + z'), ⟨?_, ?_, ?_⟩, fun i j => ?_⟩
    · simp only [Matrix.map_add _ (map_add _), a1, b2, smul_add]
    · simp only [Matrix.map_add _ (map_add _), Matrix.mul_add, a2, b4, smul_add]
    · have : (N + N').map S.ι + P * η * (y₀ + (z + z')) = S.ξ ^ h • v + P * η * z' := by
        rw [← b3, Matrix.map_add _ (map_add _)]; simp only [Matrix.mul_add]; abel
      simp only [this]
      exact (Ab.HasEntriesInLattice.xi _ _ _).add (((hP.mul hη1).mul b5).mono le_rfl (by push_cast; omega))
    · simpa using S.Fmono (by omega) (b1 i j)
  choose! f hf1 hf2 using nxt
  let x : ℕ → Matrix (Fin n) (Fin n) B × Matrix (Fin n) (Fin n) D := fun k =>
    Nat.rec (motive := fun _ => _ × _) (0, 0) (fun k y => f k y) k
  have hx : ∀ k, St k (x k) := fun k => Nat.rec st0 (fun k ih => hf1 k _ ih) k
  choose L hL using fun i j => S.complete s (fun k => (x k).1 i j) fun k => hf2 k _ (hx k) i j
  have hL' : ∀ k : ℕ, S.HasEntriesInFiltration (s + k) (Matrix.of L - (x k).1) := fun k i j => hL i j k
  have hι : ∀ k, (Matrix.of L).map S.ι = (x k).1.map S.ι + (Matrix.of L - (x k).1).map S.ι :=
    fun k => by rw [← Matrix.map_add _ (map_add _), add_sub_cancel]
  obtain ⟨z, hz⟩ := Ab.eq_xi_pow_smul_of_hasEntriesInLattice (S := S) h (bQ + (s - h)) (Q * (Matrix.of L).map S.ι) fun k => by
    rw [hι k, Matrix.mul_add, (hx k).2.1]
    exact (Ab.HasEntriesInLattice.xi _ _ _).add (((hQ.mono (by omega) le_rfl).mul ((hL' k).iota h)).mono le_rfl (by omega))
  have hz' : ∀ k : ℕ, S.HasEntriesInLattice h (bQ + (s + k - (2 * h : ℕ))) (z - (x k).2) := fun k i j => by
    have := hQ.mul ((hL' k).iota (2 * h)) i j
    rw [Matrix.map_sub _ (map_sub _), Matrix.mul_sub, hz, (hx k).2.1, ← smul_sub] at this
    exact S.div h _ _ this
  obtain ⟨v, hv⟩ := Ab.eq_xi_pow_smul_of_hasEntriesInLattice (S := S) h (s - h) ((Matrix.of L).map S.ι + P * η * (y₀ + z)) fun k => by
    have : (Matrix.of L).map S.ι + P * η * (y₀ + z) = ((x k).1.map S.ι + P * η * (y₀ + (x k).2)) +
        ((Matrix.of L - (x k).1).map S.ι + P * η * (z - (x k).2)) := by
      rw [hι k]; simp only [Matrix.mul_add, Matrix.mul_sub, ← hι k]; rw [hι k]; abel
    rw [this]
    exact ((hx k).2.2.mono le_rfl (by omega)).add ((((hL' k).iota h).mono le_rfl (by omega)).add
      (((hP.mul hη1).mul (hz' k)).mono le_rfl (by push_cast; omega)))
  refine ⟨Matrix.of L, z, v, fun i j => by simpa [x] using hL i j 0, Matrix.ext fun i j => ?_, hz, hv⟩
  refine sub_eq_zero.1 (S.sepB s _ fun k => ?_)
  have e := congrFun (congrFun (hx k).1 i) j
  have hp : ∀ (m : ℕ) y, y ∈ S.F (s + k) → S.π ^ m * y ∈ S.F (s + k) := fun m y hy => by
    induction m with
    | zero => simpa using hy
    | succ m ih => rw [pow_succ', mul_assoc]; exact S.πF ih
  have := sub_mem (S.φF (hL i j k)) (hp h _ (hL i j k))
  simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply] at e ⊢
  convert this using 1
  rw [map_sub, e]; ring
end ArtinAllFieldsProofs.SuccessiveApproximationLemma
