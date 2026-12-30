import Gln.ArtinConjecture.GaloisFields.ClassFieldTheory.PadicHomomorphisms.VanishingAtP
import Gln.ArtinConjecture.GaloisFields.Statements.ResidualImage.PadicRank
set_option autoImplicit false
open scoped NumberField Topology
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField IsDedekindDomain WeilDeligneTheory WeilDeligneTheory.F WeilDeligneTheory.R WeilDeligneTheory.A Filter
noncomputable section
namespace ArtinGaloisProofs.RationalGaloisHomLine

theorem cyc_one {p : ℕ} [Fact p.Prime] (m1 m2 : G → ℚ_[p]) (h1 : ∀ x y, m1 (x * y) = m1 x + m1 y)
    (h2 : ∀ x y, m2 (x * y) = m2 x + m2 y) (c1 : Continuous m1) (c2 : Continuous m2) :
    ∃ r1 r2 : ℚ_[p], (r1 ≠ 0 ∨ r2 ≠ 0) ∧ ∀ g, r1 * m1 g + r2 * m2 g = 0 := by
  have add : ∀ r1 r2 : ℚ_[p], ∀ x y : G,
      r1 * m1 (x * y) + r2 * m2 (x * y) = (r1 * m1 x + r2 * m2 x) + (r1 * m1 y + r2 * m2 y) :=
    fun r1 r2 x y => by rw [h1, h2]; ring
  have cont : ∀ r1 r2 : ℚ_[p], Continuous fun x : G => r1 * m1 x + r2 * m2 x :=
    fun r1 r2 => (continuous_const.mul c1).add (continuous_const.mul c2)
  have comb : ∀ r1 r2 : ℚ_[p], (∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P → ∀ g ∈ Ine P, r1 * m1 g + r2 * m2 g = 0) →
      ∀ g, r1 * m1 g + r2 * m2 g = 0 := fun r1 r2 h => zero_of_p _ (add r1 r2) (cont r1 r2) h
  by_cases hex : ∃ P : Ideal Zb, P.IsMaximal ∧ (p : Zb) ∈ P
  · obtain ⟨P0, hP0, hpP0⟩ := hex
    obtain ⟨v0, ho0⟩ : ∃ v : HeightOneSpectrum (𝓞 K0), P0.under (𝓞 K0) = v.asIdeal :=
      ⟨(ptP K0 inferInstance P0 hP0).v, rfl⟩
    have hv0 := (WeilDeligneTheory.R.mem_over ho0).1 hpP0
    obtain ⟨b0, hb0⟩ := p_line v0 hv0
    obtain ⟨g0, hg0, eg0⟩ := ArtinSoluble.CFT.inertiaReciprocity_surjective v0 P0 hP0 ho0 b0
    have key : ∀ r1 r2 : ℚ_[p], r1 * m1 g0.1 + r2 * m2 g0.1 = 0 → ∀ g, r1 * m1 g + r2 * m2 g = 0 :=
      fun r1 r2 h0 => comb r1 r2 fun P hP hpP g hg => by
        set θ := thetaOf (fun x : G => r1 * m1 x + r2 * m2 x) (add r1 r2)
        have hθ : Continuous θ := thetaOf_cont _ (add r1 r2) (cont r1 r2)
        obtain ⟨v, ho⟩ : ∃ v : HeightOneSpectrum (𝓞 K0), P.under (𝓞 K0) = v.asIdeal :=
          ⟨(ptP K0 inferInstance P hP).v, rfl⟩
        have hv := (WeilDeligneTheory.R.mem_over ho).1 hpP
        obtain rfl := place_unique v v0 hv hv0
        have t := hb0 (localUnitComponent θ v) (continuous_locv θ hθ v) (by
          rw [← eg0, locv_recI_eq_apply θ hθ v P0 hP0 ho0 g0 hg0, thetaOf_apply]
          exact ofAdd_eq_one.2 h0)
        have := t (ArtinSoluble.CFT.recI v P hP ho ⟨g, mem_gal g⟩ hg)
        rw [locv_recI_eq_apply θ hθ v P hP ho _ hg, thetaOf_apply] at this
        exact ofAdd_eq_one.1 this
    by_cases ha : m1 g0.1 = 0
    · exact ⟨1, 0, Or.inl one_ne_zero, key 1 0 (by simp [ha])⟩
    · exact ⟨m2 g0.1, -m1 g0.1, Or.inr (neg_ne_zero.2 ha), key _ _ (by ring)⟩
  · push Not at hex
    exact ⟨1, 0, Or.inl one_ne_zero, comb 1 0 fun P hP hpP => absurd hpP (hex P hP)⟩

end ArtinGaloisProofs.RationalGaloisHomLine

theorem ArtinGalois.BNodes21.cycOne_holds : ArtinGalois.BNodes21.CycOne := by
  unfold ArtinGalois.BNodes21.CycOne
  intro p _ m1 m2 h1 h2 c1 c2
  exact ArtinGaloisProofs.RationalGaloisHomLine.cyc_one m1 m2 h1 h2 c1 c2
