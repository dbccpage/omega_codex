import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasOne.SectionFour.Part05

noncomputable section
namespace ProPGrothendieck.ProPGrothendieckLemmas
open Module Function Filter PadicSections.B PadicSections.G.SectionDatumSenTheory PadicSections.G.LocalCurveModels ProPGrothendieck.AbsoluteGenusZero.N ProPGrothendieck.AbsoluteGenusZero.N.Pf
open scoped Classical
variable {l : ℕ} [Fact l.Prime] {Ω κ : Type} [Field Ω] [Field κ] {b : ConstantFieldWithResidueMap l Ω κ} {a : κ} {ε : ℤˣ} {k : FinitePadicSubfield l} {ρ : ℝ} {f : ℕ} {R : Type} [NormedCommRing R] {P : PadicSections.G.LocalCurveModels.HeightTwoPeriodRing k ρ f R} (E : El P b a ε)
  {B : Type} [NormedField B] [Algebra κ B] (Y : TiltedEllipticCover E B)
theorem sectionFour_lemma2 (P : PadicSections.G.LocalCurveModels.HeightTwoPeriodRing k ρ f R) {d : k.1} (hd : d ≠ 0) {y : R} (h : P.al d * y = 0) : y = 0 := by
  have := (P.cs d).2.2.1 y
  rw [h, norm_zero] at this
  exact norm_eq_zero.1 ((mul_eq_zero.1 this.symm).resolve_left (norm_ne_zero_iff.2 fun z => hd (Subtype.ext z)))
theorem p0_rel (n1 : ∀ e : Fin 3 → E.toSv.Z, (∀ i, lg0 _ (e i) = 0) → ¬ LinearIndependent ℚ_[l] e) (w : Fin 3 → E.toSv.Z →+ R) (hw : ∀ i, P.IsPeriod₂ E.V.g (w i)) :
    ∃ c : Fin 3 → k.1, c ≠ 0 ∧ ∀ v, p0L E v = 0 → P.al (c 0) * w 0 v + P.al (c 1) * w 1 v + P.al (c 2) * w 2 v = 0 := by
  have key : ∀ (M : Type) [AddCommGroup M] [Module ℚ_[l] M] (g : Au l → M →ₗ[ℚ_[l]] M) (w : Fin 3 → M →+ R) (L : M →ₗ[ℚ_[l]] ℂ_[l]),
      (∀ i, P.IsPeriod₂ g (w i)) → Module.rank ℚ_[l] (LinearMap.ker L) ≤ (2 : ℕ) → (∀ σ : Au l, IsIsometryFixingField k σ → ∀ e, L (g σ e) = σ (L e)) →
      (∀ σ : Au l, IsIsometryFixingField k σ → ∀ x, g σ⁻¹ (g σ x) = x) →
      ∃ c : Fin 3 → k.1, c ≠ 0 ∧ ∀ v, L v = 0 → P.al (c 0) * w 0 v + P.al (c 1) * w 1 v + P.al (c 2) * w 2 v = 0 := by
    clear hw w n1
    intro M _ _ g w L hw rk hL hgi
    obtain ⟨V, hV⟩ : ∃ V, V = LinearMap.ker L := ⟨_, rfl⟩
    rw [← hV] at rk
    have memV : ∀ e, e ∈ V ↔ L e = 0 := fun e => by rw [hV]; exact LinearMap.mem_ker
    haveI : Module.Finite ℚ_[l] V := Module.rank_lt_aleph0_iff.1 (rk.trans_lt Cardinal.natCast_lt_aleph0)
    have fr : finrank ℚ_[l] V ≤ 2 := finrank_le_of_rank_le rk
    have hst : ∀ σ, IsIsometryFixingField k σ → ∀ v ∈ V, g σ v ∈ V := fun σ hσ v hv => by
      rw [memV, hL σ hσ, (memV v).1 hv, map_zero]
    have ex : ∀ σ, ∃ G : V →ₗ[ℚ_[l]] V, IsIsometryFixingField k σ → ∀ v, (G v).1 = g σ v := fun σ => by
      by_cases hσ : IsIsometryFixingField k σ
      · exact ⟨(g σ).restrict (hst σ hσ), fun _ v => rfl⟩
      · exact ⟨0, fun h => absurd h hσ⟩
    choose gV hgV using ex
    have hbij : ∀ σ, IsIsometryFixingField k σ → Function.Bijective (gV σ) := fun σ hσ => by
      have hσ' : IsIsometryFixingField k σ⁻¹ := galoisSubgroup_inv_mem hσ
      refine ⟨fun x y h => Subtype.ext ?_, fun y => ⟨gV σ⁻¹ y, Subtype.ext ?_⟩⟩
      · have := congrArg (fun z : V => g σ⁻¹ z.1) h
        simp only [hgV σ hσ] at this
        rwa [hgi σ hσ, hgi σ hσ] at this
      · rw [hgV σ hσ, hgV σ⁻¹ hσ']
        have := hgi σ⁻¹ hσ' y.1
        rwa [inv_inv] at this
    have hPe : ∀ i, P.IsPeriod₂ gV ((w i).comp V.subtype.toAddMonoidHom) := fun i y => by
      refine ⟨(hw i y.1).1, fun c => (hw i y.1).2.1 c, fun σ hσ => ?_⟩
      show w i (gV σ y).1 = _
      rw [hgV σ hσ y]
      exact (hw i y.1).2.2 σ hσ
    by_contra hh
    push Not at hh
    have hLi : P.PeriodsIndependent fun i => (w i).comp V.subtype.toAddMonoidHom := fun c hc => by
      by_contra c0
      obtain ⟨v, hv, hne⟩ := hh c c0
      have := hc ⟨v, (memV v).2 hv⟩
      rw [Fin.sum_univ_three] at this
      exact hne this
    have := (hBd l f k ρ R V (Fin 3) P gV _ hbij hPe hLi).1
    rw [Fintype.card_fin] at this
    omega
  exact @key E.toSv.Z _ E.toSv.md E.V.g w (p0L E) hw (p0_fin E n1) (fun _ hσ => p0L_g E hσ) (fun _ hσ => p0_gi E.toSv hσ)
end ProPGrothendieck.ProPGrothendieckLemmas
