import Gln.ArtinConjecture.GaloisFields.Statements.LocalZetaIntegrals.ShellPartition
import Gln.ArtinConjecture.GaloisFields.LFunctions.ElementaryZetaIntegral.WhittakerModelMembership
import Gln.ArtinConjecture.GaloisFields.LFunctions.WhittakerUnipotentIntegral.UniformBound
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Matrix Complex LocalCorrespondence ArtinGalois.AutZ ArtinGalois.Z ArtinGalois.LocalZetaUnfolding
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.WhittakerSupport
variable {x : LF}

def rh {n : ℕ} (ρ : Fin (n - 1) → x.K) (c : Fin n) : x.K :=
  if h : c.val = 0 then 1 else ρ ⟨c.val - 1, by have := c.isLt; omega⟩

def GmE {n : ℕ} (θ : x.K) (ρ : Fin (n - 1) → x.K) : Matrix (Fin n) (Fin n) x.K := of fun a b =>
  if a.val + 1 < n then (if b.val = a.val + 1 then 1 else 0) else θ⁻¹ * rh ρ b

def ShiftMatrixInverse {n : ℕ} (θ : x.K) (ρ : Fin (n - 1) → x.K) : Matrix (Fin n) (Fin n) x.K := of fun a b =>
  if h : b.val + 1 < n then (if a.val = b.val + 1 then 1 else if a.val = 0 then -ρ ⟨b.val, by omega⟩ else 0)
  else (if a.val = 0 then θ else 0)

theorem shiftMatrix_mul_shiftMatrixInverse {n : ℕ} (hn : 2 ≤ n) (θ : x.K) (hθ : θ ≠ 0) (ρ : Fin (n - 1) → x.K) :
    GmE θ ρ * ShiftMatrixInverse θ ρ = 1 := by
  ext a c
  rw [Matrix.mul_apply, Matrix.one_apply]
  by_cases ha : a.val + 1 < n
  · rw [Finset.sum_eq_single ⟨a.val + 1, ha⟩]
    · simp only [GmE, ShiftMatrixInverse, of_apply, ha, if_true]
      by_cases hc : c.val + 1 < n
      · simp only [hc, dif_pos, if_true]
        by_cases e : a = c
        · subst e; simp
        · have : ¬ (a.val = c.val) := fun h => e (Fin.ext h)
          simp [this, e]
      · have : a ≠ c := fun e => hc (e ▸ ha)
        simp [hc, this]
    · intro b _ hb
      have : ¬ (b.val = a.val + 1) := fun h => hb (Fin.ext h)
      simp [GmE, ha, this]
    · simp
  · have han : a.val = n - 1 := by have := a.isLt; omega
    simp only [GmE, ShiftMatrixInverse, of_apply, ha, if_false]
    by_cases hc : c.val + 1 < n
    · have hac : a ≠ c := fun e => by rw [← e] at hc; exact ha hc
      simp only [hc, dif_pos, hac, if_false]
      have h0 : (0 : ℕ) < n := by omega
      rw [Finset.sum_eq_add (⟨c.val + 1, hc⟩ : Fin n) (⟨0, h0⟩ : Fin n) (by simp [Fin.ext_iff])]
      · simp [rh]
      · intro b _ hb
        have h1 : ¬ b.val = c.val + 1 := fun h => hb.1 (Fin.ext h)
        have h2 : ¬ b.val = 0 := fun h => hb.2 (Fin.ext h)
        simp [h1, h2]
      · simp
      · simp
    · have hac : a = c := Fin.ext (by have := c.isLt; omega)
      subst hac
      simp only [hc, dif_neg, not_false_eq_true, if_true]
      rw [Finset.sum_eq_single (⟨0, by omega⟩ : Fin n)]
      · simp [rh, hθ]
      · intro b _ hb
        have h2 : ¬ b.val = 0 := fun h => hb (Fin.ext h)
        simp [h2]
      · simp

theorem cm_GmE {n : ℕ} (hn : 2 ≤ n) (θ : x.K) (ρ : Fin (n - 1) → x.K) :
    cm (n := n) (fun i => if i.val = 0 then (1 : x.K) else 0) * GmE θ ρ = dg θ⁻¹ * uR ρ := by
  ext a b
  rw [Matrix.mul_apply, dg, diagonal_mul]
  by_cases ha : a.val = 0
  · rw [Finset.sum_eq_single (⟨n - 1, by omega⟩ : Fin n)]
    · have h1 : ¬ (n - 1 + 1 < n) := by omega
      simp only [cm, GmE, of_apply, ha, h1, if_false, if_true, show n - 1 + 1 = n by omega, one_mul]
      simp only [uR, of_apply, rh]
      by_cases hb : b.val = 0
      · have : a = b := Fin.ext (by omega)
        simp [hb, this]
      · have : a ≠ b := fun e => hb (e ▸ ha)
        have hb' : 0 < b.val := Nat.pos_of_ne_zero hb
        simp [hb, this, ha, hb']
    · intro c _ hc
      have h1 : ¬ (c.val + 1 = n) := fun h => hc (Fin.ext (by simp; omega))
      simp [cm, h1, ha]
    · simp
  · have ha1 : 1 ≤ a.val := Nat.one_le_iff_ne_zero.2 ha
    rw [Finset.sum_eq_single (⟨a.val - 1, by omega⟩ : Fin n)]
    · have h1 : ¬ (a.val - 1 + 1 = n) := by have := a.isLt; omega
      have h2 : a.val - 1 + 1 < n := by have := a.isLt; omega
      have h3 : a.val = a.val - 1 + 1 := by omega
      simp only [cm, GmE, of_apply, h1, h2, if_false, if_true, ← h3, one_mul, ha]
      simp only [uR, of_apply]
      by_cases e : a = b
      · subst e
        have hne : a.val ≠ n := by have := a.isLt; omega
        simp [hne]
      · have : ¬ (b.val = a.val) := fun h => e (Fin.ext h.symm)
        simp [e, this, ha]
    · intro c _ hc
      have h1 : ¬ (a.val = c.val + 1) := fun h => hc (Fin.ext (by simp; omega))
      by_cases hcn : c.val + 1 = n
      · simp [cm, hcn, ha]
      · simp [cm, hcn, h1]
    · simp

theorem Gm_eq {n : ℕ} (hn : 2 ≤ n) (θ : x.K) (ρ : Fin (n - 1) → x.K) : CompanionTorusMatrix θ ρ = GmE θ ρ := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have hd : IsUnit (cm (n := k + 1) (fun i => if i.val = 0 then (1 : x.K) else 0)).det := by
    rw [isUnit_iff_ne_zero, ← norm_ne_zero_iff, ArtinGaloisProofs.z6int2.cm_det]; simp
  unfold CompanionTorusMatrix
  rw [Matrix.mul_assoc, ← cm_GmE hn, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hd, Matrix.one_mul]

theorem kill {n m : ℕ} (D : Ms x) (W : x.G n → ℂ) (heq : ∀ v g, W (unipotentGL₂ v * g) = psiN D v * W g)
    (hinv : ∀ g j : x.G n, InPrincipalCongruenceSubgroup m j.val → W (g * j) = W g) (g : x.G n) (v : UnipotentIndex n → x.K)
    (hK : InPrincipalCongruenceSubgroup m ((g⁻¹).val * unip v * g.val)) (hψ : psiN D v ≠ 1) : W g = 0 := by
  have h1 := hinv g (g⁻¹ * unipotentGL₂ v * g) (by simpa [Units.val_mul, val_unipotentGL] using hK)
  have h2 : g * (g⁻¹ * unipotentGL₂ v * g) = unipotentGL₂ v * g := by group
  rw [h2, heq] at h1
  have : (psiN D v - 1) * W g = 0 := by rw [sub_mul, h1]; ring
  rcases mul_eq_zero.1 this with h | h
  · exact absurd (sub_eq_zero.1 h) hψ
  · exact h

def scaledRowCoordinates {n : ℕ} (i : Fin n) (z : x.K) (Q : Fin n → x.K) : UnipotentIndex n → x.K := fun p => if p.1.1 = i then z * Q p.1.2 else 0

theorem unipotent_single_row {n : ℕ} (i : Fin n) (z : x.K) (Q : Fin n → x.K) (hQ : ∀ b : Fin n, b.val ≤ i.val → Q b = 0) :
    unip (scaledRowCoordinates i z Q) = 1 + of (fun a b => if a = i then z * Q b else 0) := by
  ext a b
  simp only [unip, scaledRowCoordinates, of_apply, Matrix.add_apply, Matrix.one_apply]
  by_cases e : a = b
  · subst e
    by_cases h : a = i
    · subst h; simp [hQ a le_rfl]
    · simp [h]
  · by_cases h : a < b
    · simp [e, h]
    · have hba : b.val ≤ a.val := by rw [Fin.lt_def] at h; omega
      by_cases h' : a = i
      · subst h'; simp [e, h, hQ b hba]
      · simp [e, h, h']

theorem conj_entry {n : ℕ} (gi g : Matrix (Fin n) (Fin n) x.K) (hgg : gi * g = 1) (i : Fin n) (z : x.K) (Q : Fin n → x.K)
    (hQ : ∀ b : Fin n, b.val ≤ i.val → Q b = 0) (a c : Fin n) :
    (gi * unip (scaledRowCoordinates i z Q) * g - 1) a c = z * gi a i * (Q ᵥ* g) c := by
  rw [unipotent_single_row i z Q hQ, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, hgg, add_sub_cancel_left]
  simp only [Matrix.mul_apply, of_apply, vecMul, dotProduct, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    if_true, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  ring

theorem unipotentCharacter_single_row {n : ℕ} (D : Ms x) (i j : Fin n) (hj : j.val = i.val + 1) (z : x.K) (Q : Fin n → x.K) :
    psiN D (scaledRowCoordinates i z Q) = (D.ψ (z * Q j) : ℂ) := by
  unfold psiN
  congr 2
  rw [Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single j]
    · have hij : i ≠ j := fun e => by rw [e] at hj; omega
      have hlt : i < j := by rw [Fin.lt_def]; omega
      simp [unip, scaledRowCoordinates, hj, hij, hlt]
    · intro b _ hb
      have : ¬ (i.val + 1 = b.val) := fun h => hb (Fin.ext (by omega))
      simp [this]
    · simp
  · intro a _ ha
    refine Finset.sum_eq_zero fun b _ => ?_
    by_cases h : a.val + 1 = b.val
    · have hab : a ≠ b := fun e => by rw [e] at h; omega
      have hlt : a < b := by rw [Fin.lt_def]; omega
      simp [unip, scaledRowCoordinates, h, hab, hlt, ha]
    · simp [h]
  · simp

theorem vecMul_shiftMatrix {n : ℕ} (hn : 2 ≤ n) (θ : x.K) (ρ : Fin (n - 1) → x.K) (Q : Fin n → x.K) (c : Fin n) :
    (Q ᵥ* GmE θ ρ) c = (if h : c.val = 0 then 0 else Q ⟨c.val - 1, by omega⟩) + Q ⟨n - 1, by omega⟩ * (θ⁻¹ * rh ρ c) := by
  simp only [vecMul, dotProduct]
  have hl : ¬ (n - 1 + 1 < n) := by omega
  by_cases hc : c.val = 0
  · rw [Finset.sum_eq_single (⟨n - 1, by omega⟩ : Fin n)]
    · simp [GmE, hl, hc]
    · intro b _ hb
      have h1 : b.val + 1 < n := by
        have : b.val ≠ n - 1 := fun h => hb (Fin.ext h)
        have := b.isLt; omega
      have h2 : ¬ (c.val = b.val + 1) := by omega
      simp [GmE, h1, h2]
    · simp
  · have hne : (⟨c.val - 1, by omega⟩ : Fin n) ≠ ⟨n - 1, by omega⟩ := by
      intro e; simp [Fin.ext_iff] at e; have := c.isLt; omega
    rw [Finset.sum_eq_add _ _ hne]
    · have h1 : c.val - 1 + 1 < n := by have := c.isLt; omega
      have h2 : c.val = c.val - 1 + 1 := by omega
      simp [GmE, hl, hc, h1, ← h2]
    · intro b _ hb
      have h1 : b.val + 1 < n := by
        have : b.val ≠ n - 1 := fun h => hb.2 (Fin.ext h)
        have := b.isLt; omega
      have h2 : ¬ (c.val = b.val + 1) := fun h => hb.1 (Fin.ext (by simp; omega))
      simp [GmE, h1, h2]
    · simp
    · simp

end ArtinGaloisProofs.WhittakerSupport
