import Gln.ArtinConjecture.GaloisFields.Statements.RamifiedPlaces.FieldConstruction
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.Towers.FieldLemmas
set_option autoImplicit false
set_option linter.style.haveILetI false
open NumberField IsDedekindDomain DworkFamily.St
noncomputable section
namespace ArtinGaloisProofs.tower

theorem galoisStep_of_cyclicStep {F F' : Fld} [FiniteDimensional ℚ F] (hs : ArtinGalois.Data.CycStep F F') : ArtinGalois.GaloisTowerLayers.IsPrimeDegreeGaloisStep F F' := by
  refine ⟨hs.1, hs.2.1, ?_⟩
  haveI : FiniteDimensional ℚ F' := hs.2.1
  obtain ⟨l, hl, hd⟩ := hs.2.2.2.2.1
  exact ⟨isGalois_of_stable hs.1 hs.2.2.2.2.2.1, by rw [finrank_eq hs.1 hd]; exact hl⟩

theorem chain {m : ℕ} {t : ℕ → Fld} (ht : ArtinGalois.Data.Tower 2 ∅ ∅ ⊥ ⊥ m t) :
    ∀ i ≤ m, FiniteDimensional ℚ (t i) ∧ ArtinGalois.Data.TotReal (t i) ∧ Relation.ReflTransGen ArtinGalois.GaloisTowerLayers.IsPrimeDegreeGaloisStep ⊥ (t i) := by
  intro i
  induction i with
  | zero => intro _; rw [ht.1]; exact ⟨inferInstance, totReal_bot, Relation.ReflTransGen.refl⟩
  | succ i ih =>
    intro hi
    obtain ⟨h1, -, h3⟩ := ih (by omega)
    have hs := (ht.2 i (by omega)).1
    haveI := h1
    exact ⟨hs.2.1, hs.2.2.2.1, h3.tail (galoisStep_of_cyclicStep hs)⟩

theorem main : ArtinGalois.GaloisTowerLayers.Tower := by
  unfold ArtinGalois.GaloisTowerLayers.Tower
  intro k _ Z N hN hn
  classical
  let cP : Ideal ℤ → Ideal Zb := fun I => if h : ∃ P : Ideal Zb, P.IsMaximal ∧ P.under ℤ = I then h.choose else ⊥
  have hcP : ∀ w : RamanujanSelberg.Pl k, (cP (w.asIdeal.under ℤ)).IsMaximal ∧
      (cP (w.asIdeal.under ℤ)).under ℤ = w.asIdeal.under ℤ := by
    intro w
    have h := exists_over w
    simp only [cP, dif_pos h]
    exact h.choose_spec
  let Z' : Finset (Ideal Zb) := Z.image (fun w => cP (w.asIdeal.under ℤ))
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h1 : ∀ P ∈ Z', P.IsMaximal ∧ ∀ l ∈ (∅ : Finset ℕ), (l : Zb) ∉ P := by
    intro P hP
    obtain ⟨w, -, rfl⟩ := Finset.mem_image.1 hP
    exact ⟨(hcP w).1, by simp⟩
  have h2 : ∀ P ∈ Z', ∀ P' ∈ Z', ArtinGalois.Data.LieOverSamePlace ⊥ P P' → P = P' := by
    intro P hP P' hP' hs
    obtain ⟨w, -, rfl⟩ := Finset.mem_image.1 hP
    obtain ⟨w', -, rfl⟩ := Finset.mem_image.1 hP'
    have e : w.asIdeal.under ℤ = w'.asIdeal.under ℤ := by
      rw [← (hcP w).2, ← (hcP w').2, ← under_under ⊥, ← under_under ⊥ (cP (w'.asIdeal.under ℤ))]
      exact congrArg (Ideal.under ℤ) hs
    simp only [e]
  have hB := (tower_field_exists 2 ∅ ∅ ⊥ (by simp) inferInstance ⊥ inferInstance totReal_bot Z' h1 h2).2
    (fun P => DecompositionGroupAt P ⊓ Gal N) (by
      intro P _
      refine ⟨fun x hx => Subgroup.mem_inf.2 ⟨(Subgroup.mem_inf.1 hx).1, mem_gal_bot x⟩, ⟨N, hN, le_rfl⟩, ?_⟩
      intro g hg h hh
      have hg' := Subgroup.mem_inf.1 hg
      have hh' := Subgroup.mem_inf.1 hh
      exact Subgroup.mem_inf.2 ⟨(DecompositionGroupAt P).mul_mem ((DecompositionGroupAt P).mul_mem hg'.1 hh'.1) ((DecompositionGroupAt P).inv_mem hg'.1),
        gal_conj hn g h hh'.2⟩)
  obtain ⟨m, t, ht, hdec⟩ := hB
  obtain ⟨f1, f2, f3⟩ := chain ht m le_rfl
  refine ⟨t m, f1, f2, f3, ?_⟩
  rintro Q hQ ⟨w, hw, hQw⟩ g hg
  have hP : cP (w.asIdeal.under ℤ) ∈ Z' := Finset.mem_image.2 ⟨w, hw, rfl⟩
  have hPQ : (cP (w.asIdeal.under ℤ)).under ℤ = Q.under ℤ := by
    rw [(hcP w).2, ← hQw, under_under]
  haveI := (hcP w).1.isPrime
  haveI := hQ.isPrime
  obtain ⟨σ, hσ⟩ := AutomorphyLifting.SplitPrimesAndLiftingRestatement.trans_G _ Q hPQ
  have hx := hdec _ hP σ (mem_gal_bot σ) g (by rw [← hσ]; exact hg)
  have hx' := gal_conj hn σ _ (Subgroup.mem_inf.1 hx).2
  have e : σ * (σ⁻¹ * g * σ) * σ⁻¹ = g := by group
  rwa [e] at hx'

end ArtinGaloisProofs.tower

theorem ArtinGalois.GaloisTowerLayers.tower_holds : ArtinGalois.GaloisTowerLayers.Tower := ArtinGaloisProofs.tower.main
