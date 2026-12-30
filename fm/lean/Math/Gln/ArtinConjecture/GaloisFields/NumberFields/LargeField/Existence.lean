import Gln.ArtinConjecture.GaloisFields.Statements.GlobalData.EvenSurjective
import Gln.ArtinConjecture.GaloisFields.NumberFields.LargeField.Criterion

set_option autoImplicit false
set_option maxHeartbeats 800000
open scoped Classical Pointwise NumberField
open DworkFamily.St RegularReciprocity.PadicHodgeComparison NumberField
open ArtinGalois.Data (LieOverSamePlace Over sqrtF I1 I2 I3 I4 I5 I6 I7 I8 Kf Large LargeExist LemmaB2_1)
noncomputable section
namespace ArtinGaloisProofs.LargeFieldExistence

section main
variable {p : ℕ} [Fact p.Prime] {d1 : I1} {d2 : I2 d1} {d3 : I3 p d1 d2} {d4 : I4 d3} {d5 : I5 d4} {d6 : I6 d5}
  {d7 : I7 d6}

theorem main (d8 : I8 d7) (hL : LemmaB2_1 p d5.T d5.T' (d1.L ⊔ d2.k' ⊔ d6.Mt ⊔ d7.kk)) : LargeExist d8 := by
  have hp : p.Prime := Fact.out
  have fMt := dihedralField_finiteDimensional d6
  have fkk := finiteDimensional_kk₂ d7
  have fkkp := finiteDimensional_kkp₂ d7
  have fL := d1.fdL
  have fQ := d1.fdQ
  have fcyc := fd_cyc p hp.pos
  obtain ⟨Xc, fXc, hMXc, hXc⟩ := crys_all d8
  obtain ⟨Kψ, fKψ, hKψ⟩ := near_one (finiteDimensional_kM d7) d8.hψ.1 (r := (p : ℝ)⁻¹) (inv_pos.2 (by exact_mod_cast hp.pos))
  obtain ⟨LT, fLT, hLT⟩ := lt_field p (p ^ Module.finrank ℚ d7.kk)
  have fF0 : FiniteDimensional ℚ (d7.frakKPlus ⊔ d1.Q' : Fld) := inferInstance
  obtain ⟨N, fN, nN, hLN, hkN, hcN, hMN, hFN, hXN, hKN, hLTN⟩ :=
    big_normal d1.L d2.k' (cyc p) d6.Mt (d7.frakKPlus ⊔ d1.Q') Xc Kψ LT
  obtain ⟨BN, hBN⟩ := SolubleTowers.FrobeniusMatching.unram N fN
  obtain ⟨S, hS⟩ : ∃ S : Finset ℕ, S = (insert p BN).filter (fun l => l.Prime ∧ l ∉ d5.T) := ⟨_, rfl⟩
  have pS : p ∈ S := by rw [hS]; exact Finset.mem_filter.2 ⟨Finset.mem_insert_self _ _, hp, d5.pT⟩
  have Spr : ∀ l ∈ S, l.Prime ∧ l ∉ d5.T := fun l hl => by
    rw [hS] at hl; exact (Finset.mem_filter.1 hl).2
  have inS : ∀ l ∈ BN, l.Prime → l ∉ d5.T → l ∈ S := fun l hl lp hT => by
    rw [hS]; exact Finset.mem_filter.2 ⟨Finset.mem_insert_of_mem hl, lp, hT⟩
  obtain ⟨Z, hZ1, hZ2, hZ3⟩ := places_Z (d7.frakKPlus ⊔ d1.Q') S (fun l hl => (Spr l hl).1)
  have fs : FiniteDimensional ℚ (d1.L ⊔ d2.k' ⊔ d6.Mt ⊔ d7.kk : Fld) := inferInstance
  have hZT : ∀ P ∈ Z, P.IsMaximal ∧ ∀ l ∈ d5.T, (l : Zb) ∉ P := fun P hP => by
    obtain ⟨hm, l', hl', hl'P⟩ := hZ1 P hP
    refine ⟨hm, fun l hl hlP => ?_⟩
    have e := ArtinSoluble.FrobeniusInertiaGalois₂.prime_unique hm.ne_top (d5.prime l (Finset.mem_union_left _ hl)) (Spr l' hl').1 hlP hl'P
    exact (Spr l' hl').2 (e ▸ hl)
  obtain ⟨m, t, ht, htH⟩ := (hL fs _ fF0 (totReal_F0 d7) Z hZT hZ2).2
    (fun P => DecompositionGroupAt P ⊓ Gal ((d7.frakKPlus ⊔ d1.Q') ⊔ N))
    (fun P _ => ⟨inf_le_inf_left _ (gal_anti le_sup_left), ⟨(d7.frakKPlus ⊔ d1.Q') ⊔ N, inferInstance, le_rfl⟩,
      fun g hg h hh => by
        obtain ⟨hg1, hg2⟩ := Subgroup.mem_inf.1 hg
        obtain ⟨hh1, hh2⟩ := Subgroup.mem_inf.1 hh
        obtain ⟨hh3, hh4⟩ := mem_gal_sup_iff.1 hh2
        exact Subgroup.mem_inf.2 ⟨(DecompositionGroupAt P).mul_mem ((DecompositionGroupAt P).mul_mem hg1 hh1) ((DecompositionGroupAt P).inv_mem hg1),
          mem_gal_sup_iff.2 ⟨(Gal _).mul_mem ((Gal _).mul_mem hg2 hh3) ((Gal _).inv_mem hg2), conj_mem_gal_of_normal nN g hh4⟩⟩⟩)
  obtain ⟨hF0t, fFt⟩ := tower_top fF0 ht m le_rfl
  have key : ∀ Q : Ideal Zb, Q.IsMaximal → (∃ l ∈ S, (l : Zb) ∈ Q) → ∀ g ∈ DecompositionGroupAt Q, g ∈ Gal (t m) →
      g ∈ Gal N := by
    intro Q hQ hl g hgD hgF
    obtain ⟨P, hPZ, hsame⟩ := hZ3 Q hQ hl
    haveI := (hZ1 P hPZ).1.isPrime
    haveI := hQ.isPrime
    obtain ⟨σ, hσ, e⟩ := ArtinSoluble.FrobeniusInertiaGalois₂.trans_primes (d7.frakKPlus ⊔ d1.Q') P Q hsame
    subst e
    have h1 := htH P hPZ σ hσ g ⟨hgD, hgF⟩
    have h2 := conj_mem_gal_of_normal nN σ (mem_gal_sup_iff.1 h1.2).2
    have e2 : σ * (σ⁻¹ * g * σ) * σ⁻¹ = g := by group
    rwa [e2] at h2
  have kpF : d2.kp ≤ t m := ((field_le_largerField d7).trans le_sup_left).trans hF0t
  exact ⟨m, t, ht, large_of (d8 := d8) (F := t m) ⟨fFt, kpF, nN, hLN, hkN, hcN, hMN, pS, key,
    fun P hP o => hBN P hP o, inS⟩ hXN hKN hLTN hMXc (hXc N nN hXN) hKψ hLT⟩

end main
end ArtinGaloisProofs.LargeFieldExistence

theorem ArtinGalois.BNodes6.largeEx_holds : ArtinGalois.BNodes6.LargeEx := by
  unfold ArtinGalois.BNodes6.LargeEx
  intro hB p _ d1 d2 d3 d4 d5 d6 d7 d8
  exact ArtinGaloisProofs.LargeFieldExistence.main d8 (hB p d5.T d5.T' _ fun l hl => d5.prime l (Finset.mem_union_left _ hl))
