import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.NonspecialDivisorExpansions.LocalData

noncomputable section

namespace PadicSections
namespace G
namespace SingleVariableSeries

variable {k : Type} [Field k] {g : ℕ}

def emb (m : Fin g) : Unit ↪ Fin g := ⟨fun _ => m, fun a b _ => Subsingleton.elim a b⟩

def NoVar (m : Fin g) (A : MvPowerSeries (Fin g) k) : Prop :=
  ∀ ν : Fin g →₀ ℕ, ν m ≠ 0 → MvPowerSeries.coeff ν A = 0

theorem emb_single (m : Fin g) (n : ℕ) :
    Finsupp.embDomain (emb m) (Finsupp.single () n) = Finsupp.single m n := by
  rw [Finsupp.embDomain_single]; rfl

theorem range_single {m : Fin g} {ν : Fin g →₀ ℕ}
    (h : ν ∈ Set.range (Finsupp.mapDomain (emb m))) : ν = Finsupp.single m (ν m) := by
  obtain ⟨x, rfl⟩ := h
  have hx : x = Finsupp.single () (x ()) := Finsupp.unique_single x
  rw [hx, Finsupp.mapDomain_single]
  show Finsupp.single m (x ()) = Finsupp.single m ((Finsupp.single m (x ())) m)
  simp

theorem ps_rename (m : Fin g) (a : ℕ → k) :
    HPsEnt 1 m 0 a = MvPowerSeries.rename (emb m) (PowerSeries.mk a) := by
  ext ν
  by_cases h : ν = Finsupp.single m (ν m)
  · have e1 : MvPowerSeries.coeff ν (HPsEnt 1 m 0 a) = a (ν m) := by
      change (if ν = Finsupp.single m (ν m) then a (1 * ν m + 0) else 0) = a (ν m)
      rw [if_pos h, one_mul, add_zero]
    rw [e1]
    obtain ⟨n, hn⟩ : ∃ n, ν m = n := ⟨_, rfl⟩
    rw [hn] at h ⊢
    rw [h, ← emb_single, MvPowerSeries.coeff_embDomain_rename]
    exact (PowerSeries.coeff_mk _ _).symm
  · have e1 : MvPowerSeries.coeff ν (HPsEnt 1 m 0 a) = 0 := by
      change (if ν = Finsupp.single m (ν m) then a (1 * ν m + 0) else 0) = 0
      rw [if_neg h]
    rw [e1, MvPowerSeries.coeff_rename_eq_zero]
    exact fun h' => h (range_single h')

theorem noVar_C (m : Fin g) (c : k) : NoVar m (MvPowerSeries.C c) := by
  intro ν hν
  rw [MvPowerSeries.coeff_C, if_neg]
  rintro rfl; exact hν rfl

theorem noVar_mul {m : Fin g} {A B : MvPowerSeries (Fin g) k} (hA : NoVar m A) (hB : NoVar m B) :
    NoVar m (A * B) := by
  intro ν hν
  rw [MvPowerSeries.coeff_mul]
  refine Finset.sum_eq_zero fun p hp => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
  by_cases h1 : p.1 m = 0
  · have h2 : p.2 m ≠ 0 := by
      intro h2; apply hν; rw [← hp, Finsupp.add_apply, h1, h2]
    rw [hB _ h2, mul_zero]
  · rw [hA _ h1, zero_mul]

theorem noVar_prod {ι : Type} (s : Finset ι) {m : Fin g} (A : ι → MvPowerSeries (Fin g) k)
    (h : ∀ i ∈ s, NoVar m (A i)) : NoVar m (∏ i ∈ s, A i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using noVar_C m (1 : k)
  | @insert x s hx ih =>
    rw [Finset.prod_insert hx]
    exact noVar_mul (h x (Finset.mem_insert_self _ _)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem noVar_ps {m j : Fin g} (hj : j ≠ m) (a : ℕ → k) : NoVar m (HPsEnt 1 j 0 a) := by
  intro ν hν
  change (if ν = Finsupp.single j (ν j) then a (1 * ν j + 0) else 0) = 0
  rw [if_neg]
  intro h; apply hν; rw [h, Finsupp.single_eq_of_ne hj.symm]

theorem noVar_int (m : Fin g) (n : ℤ) : NoVar m (n : MvPowerSeries (Fin g) k) := by
  have : (n : MvPowerSeries (Fin g) k) = MvPowerSeries.C (n : k) := by simp
  rw [this]; exact noVar_C m _

theorem coeff_mul_rename {m : Fin g} {A : MvPowerSeries (Fin g) k} (hA : NoVar m A)
    (P : PowerSeries k) (μ : Fin g →₀ ℕ) :
    MvPowerSeries.coeff μ (A * MvPowerSeries.rename (emb m) P) =
      MvPowerSeries.coeff (μ.erase m) A * PowerSeries.coeff (μ m) P := by
  classical
  rw [MvPowerSeries.coeff_mul, Finset.sum_eq_single (μ.erase m, Finsupp.single m (μ m))]
  · rw [← emb_single, MvPowerSeries.coeff_embDomain_rename]; rfl
  · rintro ⟨p1, p2⟩ hp hne
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
    by_cases h1 : p1 m = 0
    · by_cases h2 : p2 ∈ Set.range (Finsupp.mapDomain (emb m))
      · exfalso; apply hne
        have hs := range_single h2
        have hm : p2 m = μ m := by rw [← hp, Finsupp.add_apply, h1, zero_add]
        have e2 : p2 = Finsupp.single m (μ m) := by rw [hs, hm]
        refine Prod.ext ?_ e2
        ext i
        by_cases hi : i = m
        · subst hi; simp [h1]
        · have := congrArg (fun f => f i) hp
          simp only [Finsupp.add_apply] at this
          rw [e2, Finsupp.single_eq_of_ne hi, add_zero] at this
          simp [Finsupp.erase_ne hi, this]
      · rw [MvPowerSeries.coeff_rename_eq_zero _ _ h2, mul_zero]
    · rw [hA _ h1, zero_mul]
  · intro h; exfalso; apply h
    rw [Finset.HasAntidiagonal.mem_antidiagonal, Finsupp.erase_add_single]

end SingleVariableSeries
end G
end PadicSections

end
