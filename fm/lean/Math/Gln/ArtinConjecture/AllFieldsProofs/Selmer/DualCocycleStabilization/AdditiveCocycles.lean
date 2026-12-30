import Mathlib
import Gln.ArtinConjecture.AllFields.GaloisPoints.FramedLifting.TateDual
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
namespace ArtinAllFieldsProofs.TorsionSubmoduleDescendingChain
open Matrix ArtinAllFields.Gal.Framed
variable {G R ι : Type} [Group G] [CommRing R] [Fintype ι] [DecidableEq ι]

theorem add_cob [Nonempty ι] {A : Type} [AddCommGroup A] (ρ : G →* Matrix ι ι R) (Γ : Subgroup G)
    (hΓ : ∀ g : G, ∀ x ∈ Γ, g * x * g⁻¹ ∈ Γ) {t : R}
    (hs : ∀ m : Matrix ι ι R, t • m ∈ Submodule.span R (ρ '' (Γ : Set G)))
    (hA : ∀ a : A, Fintype.card ι • a = 0 → a = 0)
    (z : G → Matrix ι ι R →+ A) (hz : ∀ g h m, z (g * h) m = z g m + z h (ρ g⁻¹ * m * ρ g))
    (h1 : ∀ g (l : R), z g (l • 1) = 0) (h0 : ∀ g ∈ Γ, ∀ l : R, z g (l • ρ g) = 0) :
    ∃ Z : Matrix ι ι R →+ A, ∀ g m, z g (t ^ 3 • m) = Z m - Z (ρ g⁻¹ * m * ρ g) := by
  classical
  obtain ⟨o⟩ := ‹Nonempty ι›
  have hco : IsCo ρ (1 : G →* R) z := fun g h m => by simp [act, hz]
  obtain ⟨Z₁, hZ₁⟩ := hco.exists_on (Γ := Γ) (fun _ _ => rfl) hs h0
  have hZ₁' : ∀ g ∈ Γ, ∀ m, z g (t • t • m) = Z₁ m - Z₁ (ρ g⁻¹ * m * ρ g) := fun g hg m => by
    simpa [act] using hZ₁ g hg m
  have rinv : ∀ g (X : Matrix ι ι R), ρ g⁻¹ * (ρ g * X) = X := fun g X => by
    rw [← mul_assoc, ← map_mul, inv_mul_cancel, map_one, one_mul]
  let z' : G → Matrix ι ι R →+ A := fun g => AddMonoidHom.mk' (fun m => z g (t • t • m) - Z₁ m + Z₁ (ρ g⁻¹ * m * ρ g))
    (fun a b => by simp only [smul_add, map_add, mul_add, add_mul]; abel)
  have hz'a : ∀ g m, z' g m = z g (t • t • m) - Z₁ m + Z₁ (ρ g⁻¹ * m * ρ g) := fun _ _ => rfl
  have ea : ∀ g m, ρ g⁻¹ * (t • t • m) * ρ g = t • t • (ρ g⁻¹ * m * ρ g) := fun g m => by
    simp [smul_mul_assoc, mul_smul_comm]
  have eb : ∀ g h m, ρ (g * h)⁻¹ * m * ρ (g * h) = ρ h⁻¹ * (ρ g⁻¹ * m * ρ g) * ρ h := fun g h m => by
    simp [_root_.mul_inv_rev, MonoidHom.map_mul, mul_assoc]
  have zc : ∀ g h m, z' (g * h) m = z' g m + z' h (ρ g⁻¹ * m * ρ g) := fun g h m => by
    rw [hz'a, hz'a, hz'a, hz g h, ea, eb]; abel
  have zΓ : ∀ γ ∈ Γ, ∀ m, z' γ m = 0 := fun γ hγ m => by
    rw [hz'a, hZ₁' γ hγ m]; abel
  have zone : ∀ g (l : R), z' g (l • 1) = 0 := fun g l => by
    rw [hz'a, smul_smul, smul_smul, h1, mul_smul_comm, smul_mul_assoc, mul_one, ← MonoidHom.map_mul, inv_mul_cancel,
      MonoidHom.map_one]
    abel
  have inv : ∀ g, ∀ γ ∈ Γ, ∀ m, z' g (ρ γ⁻¹ * m * ρ γ) = z' g m := fun g γ hγ m => by
    have e1 := zc γ g m
    have hc : g⁻¹ * γ * g ∈ Γ := by simpa using hΓ g⁻¹ γ hγ
    have e2 := zc g (g⁻¹ * γ * g) m
    rw [zΓ γ hγ, zero_add] at e1
    rw [zΓ _ hc, add_zero, show g * (g⁻¹ * γ * g) = γ * g by group] at e2
    rw [← e1, e2]
  have kill : ∀ g M, z' g (t • M) = 0 := by
    intro g
    set f := z' g
    have tr : ∀ b ∈ Submodule.span R (ρ '' (Γ : Set G)), ∀ m, f (b * m) = f (m * b) := by
      intro b hb
      induction hb using Submodule.span_induction with
      | mem b hb =>
        obtain ⟨γ, hγ, rfl⟩ := hb
        intro m
        have := inv g γ hγ (ρ γ * m)
        simp only [mul_assoc, rinv] at this
        exact this.symm
      | zero => intro m; simp
      | add a b _ _ ha hb => intro m; simp only [add_mul, mul_add, map_add, ha, hb]
      | smul c b _ hb =>
        intro m
        rw [smul_mul_assoc, mul_smul_comm, ← mul_smul_comm, hb, ← smul_mul_assoc, smul_mul_assoc]
    have comm : ∀ X Y : Matrix ι ι R, f (t • (X * Y - Y * X)) = 0 := fun X Y => by
      rw [smul_sub, map_sub, ← mul_smul_comm, ← smul_mul_assoc, tr _ (hs Y), sub_self]
    have sc : ∀ c : R, f (t • (c • (1 : Matrix ι ι R))) = 0 := fun c => by rw [smul_smul]; exact zone g _
    have off : ∀ i j, i ≠ j → ∀ c : R, f (t • single i j c) = 0 := fun i j hij c => by
      have e : single i j c = single i i c * single i j 1 - single i j 1 * single i i c := by
        rw [single_mul_single_same, mul_one, single_mul_single_of_ne (1 : R) i j i hij.symm, sub_zero]
      rw [e]; exact comm _ _
    have dif : ∀ i, ∀ c : R, f (t • (single i i c - single o o c)) = 0 := fun i c => by
      have e : single i i c - single o o c = single i o c * single o i 1 - single o i 1 * single i o c := by
        rw [single_mul_single_same, single_mul_single_same, mul_one, one_mul]
      rw [e]; exact comm _ _
    have oo : ∀ c : R, f (t • single o o c) = 0 := fun c => by
      have hsum : ∑ i, single i i c = c • (1 : Matrix ι ι R) := by
        rw [← sum_single_one, Finset.smul_sum]; simp [smul_single]
      have e : Fintype.card ι • (t • single o o c) = t • (c • (1 : Matrix ι ι R)) - ∑ i, t • (single i i c - single o o c) := by
        rw [← Finset.smul_sum, Finset.sum_sub_distrib, hsum, Finset.sum_const, Finset.card_univ, smul_sub,
          sub_sub_cancel, smul_comm]
      apply hA
      rw [← map_nsmul, e, map_sub, sc, map_sum, Finset.sum_eq_zero fun i _ => dif i c, sub_zero]
    intro M
    conv_lhs => rw [matrix_eq_sum_single M]
    rw [Finset.smul_sum, map_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [Finset.smul_sum, map_sum]
    refine Finset.sum_eq_zero fun j _ => ?_
    by_cases hij : i = j
    · subst hij
      have : single i i (M i i) = (single i i (M i i) - single o o (M i i)) + single o o (M i i) := by abel
      rw [this, smul_add, map_add, dif, oo, add_zero]
    · exact off i j hij _
  refine ⟨Z₁.comp (DistribSMul.toAddMonoidHom _ t), fun g m => ?_⟩
  have e := kill g m
  rw [hz'a] at e
  simp only [AddMonoidHom.comp_apply, DistribSMul.toAddMonoidHom_apply]
  rw [show t ^ 3 • m = t • t • t • m by rw [pow_succ, pow_two, mul_smul, mul_smul]]
  simp only [mul_smul_comm, smul_mul_assoc] at e ⊢
  rw [sub_add_eq_add_sub, sub_eq_zero] at e
  exact eq_sub_of_add_eq e

end ArtinAllFieldsProofs.TorsionSubmoduleDescendingChain
