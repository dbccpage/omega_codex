import Gln.ArtinConjecture.GaloisFields.LFunctions.RankinSelbergBounds.Statement
import Gln.ForMathlib.Compatibility.MemLp
set_option autoImplicit false
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.a4a

theorem q_ge_one {F : Type} [Field F] [NumberField F] (v : RamanujanSelberg.Pl F) : (1 : ℝ) ≤ RamanujanSelberg.q v := by
  unfold RamanujanSelberg.q
  have h : Ideal.absNorm v.asIdeal ≠ 0 := by
    rw [Ne, Ideal.absNorm_eq_zero_iff]
    exact v.ne_bot
  exact_mod_cast Nat.one_le_iff_ne_zero.mpr h

theorem mprod_ge_one (s : Multiset ℂ) : (1 : ℝ) ≤ (s.map fun z => 1 + ‖z‖).prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons]
    exact one_le_mul_of_one_le_of_one_le (by linarith [norm_nonneg a]) ih

theorem fprod_ge_one {ι : Type} (g : ι → ℝ) (hg : ∀ i, 1 ≤ g i) : 1 ≤ ∏ᶠ i, g i := by
  rw [finprod_def]
  split_ifs with h
  · calc (1 : ℝ) = ∏ _i ∈ h.toFinset, (1 : ℝ) := by simp
      _ ≤ ∏ i ∈ h.toFinset, g i :=
        Finset.prod_le_prod₀ (fun _ _ => zero_le_one) (fun i _ => hg i)
  · exact le_rfl

theorem cond_ge_one {F : Type} [Field F] [NumberField F] (f : RamanujanSelberg.Form F) : 1 ≤ ArtinGalois.AutomorphicAnalyticInputs.cond f := by
  unfold ArtinGalois.AutomorphicAnalyticInputs.cond
  refine one_le_mul_of_one_le_of_one_le (fprod_ge_one _ fun v => one_le_pow₀ (q_ge_one v)) ?_
  calc (1 : ℝ) = ∏ _τ : F →+* ℂ, (1 : ℝ) := by simp
    _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ => zero_le_one) (fun τ _ => mprod_ge_one _)

end ArtinGaloisProofs.a4a

namespace ArtinGaloisProofs.a4a

theorem count (hB : ArtinGalois.AutomorphicAnalyticInputs.BrumleyThornerZaman) (k : DworkFamily.St.Fld) [NumberField k] [NumberField.IsCMField k] (R : ℕ) :
    ∃ C c : ℝ, ∀ Q : ℝ, 1 ≤ Q →
      {π : ArtinGalois.PW.Form k | π.out.1.n ≤ R ∧ ArtinGalois.AutomorphicAnalyticInputs.cond π.out.1 ≤ Q}.Finite ∧
      (({π : ArtinGalois.PW.Form k | π.out.1.n ≤ R ∧ ArtinGalois.AutomorphicAnalyticInputs.cond π.out.1 ≤ Q}.ncard : ℕ) : ℝ) ≤ c * Q ^ C := by
  obtain ⟨C, c, h⟩ := hB k R
  refine ⟨C, c, fun Q hQ => ?_⟩
  set S := {π : ArtinGalois.PW.Form k | π.out.1.n ≤ R ∧ ArtinGalois.AutomorphicAnalyticInputs.cond π.out.1 ≤ Q} with hS
  have key : ∀ s : Finset (ArtinGalois.PW.Form k), (↑s : Set (ArtinGalois.PW.Form k)) ⊆ S → (s.card : ℝ) ≤ c * Q ^ C := by
    intro s hs
    let e := s.equivFin.symm
    refine h Q s.card (fun i => (e i).1.out.1) hQ (fun i => ?_) (fun i j hij => ?_)
    · have hi := hs (e i).2
      exact ⟨(e i).1.out.2, hi.1, hi.2⟩
    · have h2 : (e i).1 = (e j).1 := by
        rw [← Quotient.out_eq (e i).1, ← Quotient.out_eq (e j).1]
        exact Quotient.sound hij
      exact e.injective (Subtype.ext h2)
  have hfin : S.Finite := by
    by_contra hinf
    obtain ⟨s, hs, hcard⟩ := Set.Infinite.exists_subset_card_eq hinf (⌈c * Q ^ C⌉₊ + 1)
    have h1 := key s hs
    rw [hcard] at h1
    push_cast at h1
    linarith [Nat.le_ceil (c * Q ^ C)]
  refine ⟨hfin, ?_⟩
  rw [Set.ncard_eq_toFinset_card S hfin]
  exact key _ (by simp)

end ArtinGaloisProofs.a4a
