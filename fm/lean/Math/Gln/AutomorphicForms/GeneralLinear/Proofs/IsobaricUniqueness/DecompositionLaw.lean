import Gln.AutomorphicForms.GeneralLinear.IsobaricUniqueness.IsobaricSums
import Gln.AutomorphicForms.GeneralLinear.Proofs.AlgebraicNumberTheory.DecompositionDegree
import Gln.AutomorphicForms.GeneralLinear.Proofs.AlgebraicNumberTheory.FrobeniusExistence

open NumberField IsDedekindDomain RamanujanSelberg

noncomputable section
namespace GeneralLinearForms.Proofs₂.QuadraticDecompositionLaw
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.IsobaricUniqueness

section
variable {k k' : Type} [Field k] [NumberField k] [Field k'] [NumberField k'] [Algebra k k'] [IsGalois k k']

theorem ncard_mul_ramificationIdxIn_mul_inertiaDegIn_eq_two (hd : Module.finrank k k' = 2) (v : Pl k) :
    {x : Pl k' | x.under (𝓞 k) = v}.ncard *
      (v.asIdeal.ramificationIdxIn (𝓞 k') * v.asIdeal.inertiaDegIn (𝓞 k')) = 2 := by
  have : v.asIdeal.IsPrime := v.isPrime
  have h := Ideal.ncard_primesOver_mul_ramificationIdxIn_mul_inertiaDegIn v.asIdeal (𝓞 k') Gal(k'/k)
  rw [IsGalois.card_aut_eq_finrank, hd] at h
  rw [GeneralLinearForms.Proofs₂.DecompositionDegree.ncard_fiber]
  exact h

theorem e_eq (v : Pl k) (w : Pl k') (hw : w.under (𝓞 k) = v) :
    w.asIdeal.ramificationIdx (𝓞 k) = v.asIdeal.ramificationIdxIn (𝓞 k') := by
  have : w.asIdeal.LiesOver v.asIdeal := ⟨congrArg HeightOneSpectrum.asIdeal hw.symm⟩
  have : w.asIdeal.IsPrime := w.isPrime
  have : v.asIdeal.IsPrime := v.isPrime
  exact (Ideal.ramificationIdxIn_eq_ramificationIdx v.asIdeal w.asIdeal Gal(k'/k)).symm

theorem f_eq (v : Pl k) (w : Pl k') (hw : w.under (𝓞 k) = v) :
    w.asIdeal.inertiaDeg (𝓞 k) = v.asIdeal.inertiaDegIn (𝓞 k') := by
  have : w.asIdeal.LiesOver v.asIdeal := ⟨congrArg HeightOneSpectrum.asIdeal hw.symm⟩
  have : w.asIdeal.IsPrime := w.isPrime
  have : v.asIdeal.IsPrime := v.isPrime
  exact (Ideal.inertiaDegIn_eq_inertiaDeg v.asIdeal w.asIdeal Gal(k'/k)).symm

theorem law_at (hup : GeneralLinearForms.NumberFieldPlaces.St_up) (hd : Module.finrank k k' = 2) (v : Pl k) :
    (Split k' v ∨ Inert k' v) ↔ ∀ w : Pl k', w.under (𝓞 k) = v → w.asIdeal.ramificationIdx (𝓞 k) = 1 := by
  have hf := ncard_mul_ramificationIdxIn_mul_inertiaDegIn_eq_two hd v
  have hfin : {x : Pl k' | x.under (𝓞 k) = v}.Finite := Set.finite_of_ncard_ne_zero (by
    intro h0; rw [h0, zero_mul] at hf; exact absurd hf (by norm_num))
  constructor
  · rintro (⟨w1, w2, hne, hx, -, -⟩ | ⟨W, hW, hW2⟩) w hw
    · rw [e_eq v w hw]
      have hg2 : 2 ≤ {x : Pl k' | x.under (𝓞 k) = v}.ncard := by
        have hsub : ({w1, w2} : Set (Pl k')) ⊆ {x | x.under (𝓞 k) = v} := by
          intro x hx'
          rcases hx' with rfl | rfl
          · exact (hx x).mpr (Or.inl rfl)
          · exact (hx x).mpr (Or.inr rfl)
        calc 2 = ({w1, w2} : Set (Pl k')).ncard := (Set.ncard_pair hne).symm
          _ ≤ _ := Set.ncard_le_ncard hsub hfin
      have h0 : v.asIdeal.ramificationIdxIn (𝓞 k') * v.asIdeal.inertiaDegIn (𝓞 k') ≠ 0 := by
        intro h; rw [h, mul_zero] at hf; exact absurd hf (by norm_num)
      have h1 : v.asIdeal.ramificationIdxIn (𝓞 k') * v.asIdeal.inertiaDegIn (𝓞 k') = 1 := by
        by_contra hc
        have : 2 ≤ v.asIdeal.ramificationIdxIn (𝓞 k') * v.asIdeal.inertiaDegIn (𝓞 k') := by omega
        nlinarith
      exact Nat.eq_one_of_mul_eq_one_right h1
    · rw [e_eq v w hw]
      have hF2 : v.asIdeal.inertiaDegIn (𝓞 k') = 2 := (f_eq v W ((hW W).mpr rfl)).symm.trans hW2
      rw [hF2] at hf
      have h1 : {x : Pl k' | x.under (𝓞 k) = v}.ncard * v.asIdeal.ramificationIdxIn (𝓞 k') = 1 :=
        Nat.eq_of_mul_eq_mul_right (by norm_num : 0 < 2) (by linarith)
      exact Nat.eq_one_of_mul_eq_one_left h1
  · intro he
    obtain ⟨w0, hw0⟩ := (hup k k').2.1 v
    have hE : v.asIdeal.ramificationIdxIn (𝓞 k') = 1 := (e_eq v w0 hw0).symm.trans (he w0 hw0)
    rw [hE, one_mul] at hf
    have hFd : v.asIdeal.inertiaDegIn (𝓞 k') ∣ 2 := Dvd.intro_left _ hf
    rcases (Nat.dvd_prime Nat.prime_two).mp hFd with hF | hF
    · left
      rw [hF, mul_one] at hf
      obtain ⟨a, b, hab, hT⟩ := Set.ncard_eq_two.mp hf
      have ha : a.under (𝓞 k) = v := by
        have : a ∈ ({a, b} : Set (Pl k')) := by simp
        rw [← hT] at this; exact this
      have hb : b.under (𝓞 k) = v := by
        have : b ∈ ({a, b} : Set (Pl k')) := by simp
        rw [← hT] at this; exact this
      refine ⟨a, b, hab, fun x => ?_, (f_eq v a ha).trans hF, (f_eq v b hb).trans hF⟩
      have := Set.ext_iff.mp hT x
      simpa using this
    · right
      rw [hF] at hf
      have hn : {x : Pl k' | x.under (𝓞 k) = v}.ncard = 1 := by omega
      obtain ⟨a, ha⟩ := Set.ncard_eq_one.mp hn
      have hav : a.under (𝓞 k) = v := by
        have : a ∈ ({a} : Set (Pl k')) := rfl
        rw [← ha] at this; exact this
      refine ⟨a, fun x => ?_, (f_eq v a hav).trans hF⟩
      have := Set.ext_iff.mp ha x
      simpa using this

end

theorem main : GeneralLinearForms.NumberFieldPlaces.St_up → GeneralLinearForms.NumberFieldPlaces.St_unr → GeneralLinearForms.NumberFieldPlaces.QuadraticSplittingByFrobenius → St_law := by
  intro hup hunr hqg k k' _ _ _ _ _ hd
  have : Algebra.IsQuadraticExtension k k' := ⟨hd⟩
  have : IsGalois k k' := inferInstance
  refine ⟨fun v => law_at hup hd v, ?_⟩
  obtain ⟨T, hT⟩ := hunr k k'
  rw [Filter.eventually_cofinite]
  refine T.finite_toSet.subset fun v hv => ?_
  by_contra hvT
  apply hv
  obtain ⟨W, hW⟩ := (hup k k').2.1 v
  have hI := hT W (by rw [hW]; exact hvT)
  obtain ⟨σ, hσ⟩ := GeneralLinearForms.Proofs₂.LegendreFrobeniusExistence.frob_exists (k := k) W
  have h := hqg k k' hd W σ hI hσ
  rw [hW] at h
  by_cases h1 : σ = 1
  · exact Or.inl (h.1 h1)
  · exact Or.inr (h.2 h1)

end GeneralLinearForms.Proofs₂.QuadraticDecompositionLaw
