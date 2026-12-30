import Gln.ArtinConjecture.GaloisFields.RealGroups.KTypeHighestWeight.TwoRhoCharacter
set_option autoImplicit false
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.KTypeHighestWeight
open ArtinGalois.HarmonicFormComparison ArtinGalois.Fam

theorem prod_pairs {n : ℕ} (d : Fin n → ℂ) (hd : ∀ a, d a ≠ 0) :
    ∏ a, ∏ b ∈ Finset.Ioi a, d a * (d b)⁻¹ = ∏ a, d a ^ ((n : ℤ) - 1 - 2 * (a : ℤ)) := by
  have e : ∏ a, ∏ b ∈ Finset.Ioi a, (d b)⁻¹ = ∏ b, ∏ _a ∈ Finset.Iio b, (d b)⁻¹ :=
    Finset.prod_comm' (by intro x y; simp)
  simp only [Finset.prod_mul_distrib]
  rw [e, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl (fun a _ => ?_)
  rw [Finset.prod_const, Finset.prod_const, Fin.card_Ioi, Fin.card_Iio, ← zpow_natCast (d a),
    ← zpow_natCast (d a)⁻¹, inv_zpow', ← zpow_add₀ (hd a)]
  congr 1
  have := a.isLt
  omega

theorem chi_eq {B : Base} (D : Datum B) (j : DworkFamily.St.Qb →+* ℂ) (k : (D.K →+* ℂ) → GL (Fin D.N) ℂ) (hk : InCompactTorus D k) :
    chi D j k = CompactTorusCharacter D j (SumPositiveRoots D) k := by
  have hinv : ∀ ι x, (((k ι)⁻¹ : GL (Fin D.N) ℂ) : Matrix (Fin D.N) (Fin D.N) ℂ) x x =
      ((k ι : Matrix (Fin D.N) (Fin D.N) ℂ) x x)⁻¹ :=
    fun ι x => eq_inv_of_mul_eq_one_right (torus_entry_mul_inv_entry D k hk ι x)
  have hne : ∀ ι x, (k ι : Matrix (Fin D.N) (Fin D.N) ℂ) x x ≠ 0 :=
    fun ι x => left_ne_zero_of_mul (by rw [torus_entry_mul_inv_entry D k hk ι x]; exact one_ne_zero)
  unfold chi CompactTorusCharacter SumPositiveRoots
  simp only [hinv]
  let s : Finset ((D.K →+* ℂ) × Fin D.N × Fin D.N) :=
    Finset.univ.filter (fun p => Phi D j p.1 ∧ p.2.1 < p.2.2)
  let g : (D.K →+* ℂ) × Fin D.N × Fin D.N → ℂ := fun p =>
    (k p.1 : Matrix (Fin D.N) (Fin D.N) ℂ) p.2.1 p.2.1 * ((k p.1 : Matrix (Fin D.N) (Fin D.N) ℂ) p.2.2 p.2.2)⁻¹
  have h1 : ∏ p : PositiveRootIndex₂ D j, g p.1 = ∏ x ∈ s, g x := by
    refine Finset.prod_bij (fun p _ => p.1) ?_ ?_ ?_ ?_
    · intro p _; simp [s, p.2.1, p.2.2]
    · intro p _ q _ h; exact Subtype.ext h
    · intro x hx; exact ⟨⟨x, by simpa [s] using hx⟩, Finset.mem_univ _, rfl⟩
    · intro p _; rfl
  refine h1.trans ?_
  simp only [← prod_pairs _ (hne _)]
  rw [Finset.prod_sigma', Finset.prod_sigma']
  refine Finset.prod_bij' (fun x _ => ⟨⟨x.1, x.2.1⟩, x.2.2⟩) (fun y _ => (y.1.1, y.1.2, y.2)) ?_ ?_ ?_ ?_ ?_
  · intro x hx; simpa [s] using hx
  · intro y hy; simpa [s] using hy
  · intro x _; rfl
  · intro y _; rfl
  · intro x _; rfl

end ArtinGaloisProofs.KTypeHighestWeight
