import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.WeakBaseChange.GoodPlace
import Gln.ArtinConjecture.GaloisFields.NumberFields.AuxiliaryData.QuadraticFieldsExistence
import Gln.ArtinConjecture.GaloisFields.LFunctions.RankinSelbergLogarithm.UnramifiedFromSatake
set_option autoImplicit false
set_option linter.style.haveILetI false
noncomputable section
open NumberField DworkFamily.St ArtinGalois.Data

theorem ArtinGalois.BNodes32.baseChangeSatake_holds : ArtinGalois.BNodes32.WeakBaseChangeSatake := by
  unfold ArtinGalois.BNodes32.WeakBaseChangeSatake ArtinGaloisProofs.DataTransportSubfield.WeakBaseChangeSatakeOfRep
  intro hSR hLE hLS p _ d1 d2 d3 d4 K _ hk S hM Tw e t hmem
  letI := d4.cm
  have hbel : ArtinGalois.Aut.Belongs d3.ι d4.f d4.r := d4.linked.bel
  have hsph : ArtinGalois.Aut.Sph d4.f.φ := hbel.1
  have : FiniteDimensional ℚ d1.L := d1.fdL
  let Good : ℕ → Prop := fun l => l ≠ p ∧ UnrIn (d1.L ⊔ d2.k') l ∧
    ∀ u : RamanujanSelberg.Pl d2.k, (l : 𝓞 d2.k) ∈ u.asIdeal → ArtinGalois.Aut.Unr u d4.f.φ
  let BadL : Set ℕ := {l | l.Prime ∧ ¬ Good l}
  have hBadL : BadL.Finite := by
    refine (((Set.finite_singleton p).union (ArtinGaloisProofs.FinitelyManyRamified.finite_ramified (d1.L ⊔ d2.k') inferInstance)).union
      (ArtinGaloisProofs.BaseChangeSatake.finite_primes_in _ (ArtinGaloisProofs.i6.ram_finite d4.f hsph))).subset ?_
    rintro l ⟨hl, hg⟩
    by_cases h1 : l = p
    · exact Or.inl (Or.inl h1)
    by_cases h2 : UnrIn (d1.L ⊔ d2.k') l
    · refine Or.inr ⟨hl, ?_⟩
      by_contra h3
      push Not at h3
      exact hg ⟨h1, h2, fun u hu => by_contra fun h => h3 u h hu⟩
    · exact Or.inl (Or.inr ⟨hl, h2⟩)
  let Wbad : Set (RamanujanSelberg.Pl K) := {w | ∃ l ∈ BadL, (l : 𝓞 K) ∈ w.asIdeal}
  have hWbad : Wbad.Finite :=
    ArtinGaloisProofs.BaseChangeSatake.finite_places_over K BadL hBadL fun l hl => hl.1.ne_zero
  have hgood : ∀ w : RamanujanSelberg.Pl K, w ∉ Wbad → ∃ P : Ideal Zb, P.IsMaximal ∧ P.under (𝓞 K) = w.asIdeal ∧
      (p : Zb) ∉ P ∧ ArtinGalois.Aut.Matches d3.ι S d4.r P w := by
    intro w hw
    obtain ⟨P, hP, hPw⟩ := ArtinGaloisProofs.BaseChangeSatake.exists_max_over K w
    have hg : ∀ l : ℕ, l.Prime → (l : Zb) ∈ P → Good l := by
      intro l hl hlP
      by_contra hn
      refine hw ⟨l, ⟨hl, hn⟩, ?_⟩
      rw [← hPw, Ideal.under, Ideal.mem_comap, map_natCast]
      exact hlP
    have hp : (p : Zb) ∉ P := fun h => (hg p (Fact.out) h).1 rfl
    exact ⟨P, hP, hPw, hp, hM P w hP hp hPw.symm fun l hl hlP => ⟨(hg l hl hlP).2.1, (hg l hl hlP).2.2⟩⟩
  have hcof : ∀ᶠ w in Filter.cofinite, w ∉ Wbad :=
    Filter.eventually_cofinite.2 (hWbad.subset fun w hw => not_not.1 hw)
  have hSS : ∀ᶠ w in Filter.cofinite, ∃ a, ArtinGalois.Aut.IsobaricHasSatakeParameter S w a := by
    filter_upwards [hcof] with w hw
    obtain ⟨P, -, -, -, hm⟩ := hgood w hw
    obtain ⟨-, -, -, -, b, hb, -⟩ := hm
    exact ⟨b, hb⟩
  have hS : ∀ i, ArtinGalois.Aut.Sph (S.f i).φ := fun i => ArtinGaloisProofs.b1_b91.spherical_of_eventually_sumSatake hSS i
  have hSw : ∀ᶠ w in Filter.cofinite, ∀ i, ∃ c, RamanujanSelberg.Sat w (S.f i).φ c :=
    Filter.eventually_all.2 fun i => hS i
  refine ⟨S, ?_⟩
  filter_upwards [hSw, hcof] with w hw1 hw2
  intro v hv
  obtain ⟨P, hP, hPw, hp, hm⟩ := hgood w hw2
  exact ArtinGaloisProofs.BaseChangeSatake.sat_at hSR hLE hLS.1 hk hbel S hS hw1 hP hPw hp hm v.1 hv (hmem.2.2.1 v)
