import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.Breaks.FrobeniusScalarNorm
import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.ExteriorPowers.Main

set_option autoImplicit false
noncomputable section
namespace ArtinGaloisProofs.IrreducibleNoBreak
open PadicHodge
open scoped Matrix
variable {p : ℕ} [Fact p.Prime]

theorem roots_scalar {m : ℕ} (ν : Qp p) :
    (ν • (1 : Matrix (Fin m) (Fin m) (Qp p))).charpoly.roots = Multiset.replicate m ν := by
  rw [Matrix.smul_one_eq_diagonal, Matrix.charpoly_diagonal, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, Polynomial.roots_pow, Polynomial.roots_X_sub_C, Multiset.nsmul_singleton]

theorem lam_scalar {n : ℕ} (i : ℕ) (μ : Qp p) :
    ArtinGalois.AutomorphyLiftingGlobalData.lam i (μ • (1 : Matrix (Fin n) (Fin n) (Qp p))) = μ ^ i • (1 : Matrix _ _ (Qp p)) := by
  rw [ArtinGalois.AutomorphyLiftingGlobalData.lam, Matrix.smul_one_eq_diagonal, ArtinGaloisProofs.ExteriorTwistWeilDeligneProof.exteriorPowerMatrix_diagonal, Matrix.submatrix_diagonal_equiv,
    Matrix.smul_one_eq_diagonal]
  congr 1; funext I
  simp only [Function.comp_apply, Finset.prod_const]
  rw [((Fintype.equivFin _).symm I).2]

theorem e_pos {b κ i : ℕ} (hκ : 0 < κ) (hi0 : 0 < i) (hin : i < 2 * b + 1) :
    0 < κ * i * (2 * b + 1 - i) / 2 := by
  have h2 : 2 ≤ i * (2 * b + 1 - i) := by
    rcases Nat.lt_or_ge i 2 with h | h
    · have : i = 1 := by omega
      subst this; omega
    · have : 1 ≤ 2 * b + 1 - i := by omega
      nlinarith
  have : 2 ≤ κ * i * (2 * b + 1 - i) := by rw [mul_assoc]; nlinarith
  omega

theorem norm_natCast_prime₂ : ‖((p : ℕ) : Qp p)‖ = (p : ℝ)⁻¹ := by
  rw [show ((p : ℕ) : Qp p) = algebraMap ℚ_[p] (Qp p) (p : ℚ_[p]) by simp, PadicAlgCl.norm_extends,
    Padic.norm_p]

theorem main {b κ : ℕ} {H : Subgroup (Γ p)} {U : LRep p (2 * b + 1)}
    {r : Γ p → Matrix (Fin (2 * b + 1)) (Fin (2 * b + 1)) (Qp p)}
    {N : Matrix (Fin (2 * b + 1)) (Fin (2 * b + 1)) (Qp p)}
    (hκ : 0 < κ) (hht : ∀ γ, HasHT H U γ (ArtinGalois.Data.stepWeights b κ)) (hWD : IsWeilDeligneRepOf H U r N)
    (hirr : ∀ V : Submodule (Qp p) (Fin (2 * b + 1) → Qp p),
      (∀ g ∈ H, (∃ a c, Deg g a c) → ∀ v ∈ V, (r g) *ᵥ v ∈ V) → (∀ v ∈ V, N *ᵥ v ∈ V) → V = ⊥ ∨ V = ⊤)
    (i : ℕ) : ¬ ArtinGalois.Data.Break H U κ i := by
  rintro ⟨hi0, hin, s, ⟨r', N', hWD', hs⟩, h0⟩
  have hn : 0 < 2 * b + 1 := by omega
  have hN := n_zero hn hWD hirr
  subst hN
  obtain ⟨-, -, hmul, -, U₀, hU₀, hU₀1⟩ := SemistableCompatibility.wd_str _ H U r 0 hWD
  have hHo : IsOpen (H : Set (Γ p)) := hWD.1.1
  have hH₀o : IsOpen ((H ⊓ U₀ : Subgroup (Γ p)) : Set (Γ p)) := hHo.inter hU₀
  have hle : H ⊓ U₀ ≤ H := inf_le_left
  have h1 : ∀ g ∈ H ⊓ U₀, Deg g 0 0 → r g = 1 := fun g hg hd => hU₀1 g hg.2 hg.1 hd
  obtain ⟨γ, hγ, F, hF, hd, hcomm⟩ := frob_central hH₀o hle hmul h1
  obtain ⟨μ, hμ⟩ := schur hn rfl hirr (r γ) hcomm
  have res := (local_admissibility_laws p).res (2 * b + 1) H (H ⊓ U₀) U U 1 1 hH₀o (fun g hg => by simpa using hle hg)
    (fun g _ => by simp)
  have hWD₀ : IsWeilDeligneRepOf (H ⊓ U₀) U r 0 := by simpa using res.2.2.2.2 r 0 hWD
  have hc : Crys (H ⊓ U₀) U := ((PadicHodge.weilDeligneProperties_holds p).cris _ H U r 0 hWD).2.2 rfl _ hle hH₀o h1
  have hL : IsHodgeTateLocal H U := ⟨hWD.1, fun γ => ⟨_, stepWeights_card_eq b κ, hht γ⟩⟩
  have hht₀ : ∀ δ, HasHT (H ⊓ U₀) U δ (ArtinGalois.Data.stepWeights b κ) := fun δ =>
    ((res.2.2.2.1 hL).2 δ _).1 (by rw [mul_one]; exact hht δ)
  have hnorm := norm_one hH₀o hc hht₀ hWD₀ hγ hF hd hμ
  obtain ⟨-, -, -, hW⟩ := ArtinGalois.AutomorphyLiftingGlobalData.exteriorTwistWeilDeligne_holds p b κ i (H ⊓ U₀) U hκ hi0 hin hc hht₀
  obtain ⟨r'', hr'', hr''γ⟩ := hW r hWD₀
  have resW := (local_admissibility_laws p).res _ H (H ⊓ U₀) (ArtinGalois.Data.TwistedExteriorPower κ i U) (ArtinGalois.Data.TwistedExteriorPower κ i U) 1 1 hH₀o
    (fun g hg => by simpa using hle hg) (fun g _ => by simp)
  have hWD'₀ : IsWeilDeligneRepOf (H ⊓ U₀) (ArtinGalois.Data.TwistedExteriorPower κ i U) r' N' := by simpa using resW.2.2.2.2 r' N' hWD'
  obtain ⟨Y, -, hY⟩ := SemistableCompatibility.weilDeligne_unique_up_to_conjugacy _ (H ⊓ U₀) (ArtinGalois.Data.TwistedExteriorPower κ i U) r'' 0 r' N' hr'' hWD'₀
  set e := κ * i * (2 * b + 1 - i) / 2 with he
  set ν : Qp p := ((p : Qp p) ^ (F * e))⁻¹ * μ ^ i with hν
  have hr''s : r'' γ = ν • 1 := by
    rw [hr''γ γ hγ F hd, hμ, lam_scalar, smul_smul]
  have hr's : r' γ = ν • 1 := by
    have e1 := hY γ hγ ⟨0, F, hd⟩
    rw [hr''s, Matrix.mul_smul, Matrix.mul_one] at e1
    calc r' γ = r' γ * Y.val * Y⁻¹.val := by rw [Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]
      _ = ν • 1 := by rw [e1, Matrix.smul_mul, Units.mul_inv]
  rw [hs γ (hle hγ) F hF hd, hr's, roots_scalar] at h0
  obtain ⟨α, hα, h0'⟩ := Multiset.mem_map.1 h0
  rw [Multiset.eq_of_mem_replicate hα] at h0'
  have hFr : (F : ℝ) ≠ 0 := by exact_mod_cast hF.ne'
  have hlog : Real.logb p ‖ν‖ = 0 := by
    rcases div_eq_zero_iff.1 h0' with h | h
    · exact h
    · exact absurd h hFr
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hνn : ‖ν‖ = (p : ℝ) ^ (F * e) := by
    rw [hν, norm_mul, norm_inv, norm_pow, norm_pow, hnorm, one_pow, mul_one, norm_natCast_prime₂, inv_pow, inv_inv]
  rw [hνn, Real.logb_pow, Real.logb_self_eq_one hp1, mul_one] at hlog
  have : 0 < F * e := Nat.mul_pos hF (e_pos hκ hi0 hin)
  have : (0 : ℝ) < ((F * e : ℕ) : ℝ) := by exact_mod_cast this
  linarith

end ArtinGaloisProofs.IrreducibleNoBreak
