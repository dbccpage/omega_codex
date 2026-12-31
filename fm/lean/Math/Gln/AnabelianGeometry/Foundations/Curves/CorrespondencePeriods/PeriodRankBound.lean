import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.CorrespondencePeriods.LinearIndependence
noncomputable section
open Classical Filter Matrix
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory

theorem exists_half_subfamily_li_lg_comp (hC3 : C3) (hG3 : G3) (hG4 : G4) {l f r : ℕ} [Fact l.Prime] {k : FinitePadicSubfield l} {ρ : ℝ} {R Ω κ : Type}
    [NormedCommRing R] [Field Ω] [Field κ] {P : HeightTwoPeriodRing k ρ f R} {b : ConstantFieldWithResidueMap l Ω κ} {a : κ} {ε : ℤˣ} (E : El P b a ε) (S : Sv P r)
    (V : Submodule ℚ_[l] S.Z) [FiniteDimensional ℚ_[l] V] (g : ℕ) (gV : Au l → V →ₗ[ℚ_[l]] V) (j : Fin (4 * g) → CoverHom E S)
    (hli : LinearIndependent ℚ_[l] fun i => j i ∘ₗ V.subtype) :
    ∃ J : Finset (Fin (4 * g)), Fintype.card (Fin (4 * g)) ≤ 2 * J.card ∧ P.PeriodsIndependent fun i : J => (E.V.lg (0, 0)).comp (j i.1 ∘ₗ V.subtype).toAddMonoidHom := by
  obtain ⟨hlk, hlp, hΓ, hDa⟩ := legendre_parameter_rationality E
  obtain ⟨k₀, hk⟩ := hG3 l Ω κ b a ε E.ok.1 E.ok.2.1
  obtain ⟨B, iB, iA, ⟨Y⟩⟩ := (hk k ρ f R P).2 E
  have hLf := (hG4 l f 0 k ρ R Ω κ Ω B P b a ε E Y).1
  exact (hC3 l f k ρ R E.K V (Fin (4 * g)) P E.D E.C E.V (E.la : ℂ_[l]) ε
    (fun i => j i ∘ₗ V.subtype) hΓ hlk hlp hDa hLf hli).2

theorem le_finrank_span_theta_lg_comp (hBd : Bd) {l f r : ℕ} [Fact l.Prime] {k : FinitePadicSubfield l} {ρ : ℝ} {R Ω κ : Type}
    [NormedCommRing R] [Field Ω] [Field κ] {P : HeightTwoPeriodRing k ρ f R} {b : ConstantFieldWithResidueMap l Ω κ} {a : κ} {ε : ℤˣ} (E : El P b a ε) (S : Sv P r)
    (V : Submodule ℚ_[l] S.Z) [FiniteDimensional ℚ_[l] V] (g : ℕ) (gV : Au l → V →ₗ[ℚ_[l]] V) (j : Fin (4 * g) → CoverHom E S)
    (hr : Module.finrank ℚ_[l] V = 2 * g)
    (hgV : ∀ σ, IsIsometryFixingField k σ → (∀ z, (gV σ z).1 = S.V.g σ z) ∧ algebraMap _ ℂ_[l] (LinearMap.det (gV σ)) = chi σ ^ g)
    (hj : ∀ i σ, IsIsometryFixingField k σ → j i ∘ₗ S.V.g σ = E.V.g σ ∘ₗ j i) (J : Finset (Fin (4 * g)))
    (hJ : Fintype.card (Fin (4 * g)) ≤ 2 * J.card) (hLi : P.PeriodsIndependent fun i : J => (E.V.lg (0, 0)).comp (j i.1 ∘ₗ V.subtype).toAddMonoidHom) :
    Fintype.card J = 2 * g ∧ Fintype.card J ≤ g + Module.finrank ℂ_[l] (Submodule.span ℂ_[l] (Set.range fun (t : J) (x : V) => P.θ ((E.V.lg (0, 0)).comp (j t.1 ∘ₗ V.subtype).toAddMonoidHom x))) := by
  have key : ∀ (M : Type) [AddCommGroup M] [Module ℚ_[l] M] [FiniteDimensional ℚ_[l] M] (gM : Au l → M →ₗ[ℚ_[l]] M)
      (w : J → M →+ R), P.PeriodsIndependent w → (∀ t, P.IsPeriod₂ gM (w t)) →
      (∀ σ, IsIsometryFixingField k σ → algebraMap _ ℂ_[l] (LinearMap.det (gM σ)) = chi σ ^ g) → Module.finrank ℚ_[l] M = 2 * g →
      Fintype.card J = 2 * g ∧ Fintype.card J ≤ g + Module.finrank ℂ_[l] (Submodule.span ℂ_[l] (Set.range fun (t : J) (x : M) => P.θ (w t x))) := by
    clear hLi hj hgV hr
    intro M _ _ _ gM w hLi hPe hd hr
    obtain ⟨hc1, hc2⟩ := hBd l f k ρ R M J P gM w (fun σ hσ => bijective_of_det_eq_chi_pow g (gM σ) σ (hd σ hσ)) hPe hLi
    have hcard : Fintype.card J = 2 * g := by
      have h1 : Fintype.card J = J.card := Fintype.card_coe J
      simp only [Fintype.card_fin] at hJ
      rw [hr] at hc1
      omega
    exact ⟨hcard, (hc2 g (by rw [hcard, hr]) hd).1⟩
  exact key V gV _ hLi (fun t => isPeriod_lg_comp_of_equivariant E S V gV (j t.1) (fun σ hσ => (hgV σ hσ).1) (hj t.1))
    (fun σ hσ => (hgV σ hσ).2) hr

theorem le_finrank_span_theta_reindex {l f : ℕ} [Fact l.Prime] {k : FinitePadicSubfield l} {ρ : ℝ} {R : Type} [NormedCommRing R] (P : HeightTwoPeriodRing k ρ f R)
    {V I I' : Type} [AddCommGroup V] (e : I ≃ I') (w : I → V →+ R) (n : ℕ)
    (h : n ≤ Module.finrank ℂ_[l] (Submodule.span ℂ_[l] (Set.range fun t (x : V) => P.θ (w t x)))) :
    n ≤ Module.finrank ℂ_[l] (Submodule.span ℂ_[l] (Set.range fun i (x : V) => P.θ (w (e.symm i) x))) := by
  have hs : (Set.range fun i (x : V) => P.θ (w (e.symm i) x)) = Set.range fun t (x : V) => P.θ (w t x) :=
    e.symm.surjective.range_comp (fun t (x : V) => P.θ (w t x))
  rw [hs]; exact h


theorem exists_fin_family_le_finrank_span_theta {l f r : ℕ} [Fact l.Prime] {k : FinitePadicSubfield l} {ρ : ℝ} {R Ω κ : Type}
    [NormedCommRing R] [Field Ω] [Field κ] {P : HeightTwoPeriodRing k ρ f R} {b : ConstantFieldWithResidueMap l Ω κ} {a : κ} {ε : ℤˣ} (E : El P b a ε) (S : Sv P r)
    (V : Submodule ℚ_[l] S.Z) [FiniteDimensional ℚ_[l] V] (g : ℕ) (gV : Au l → V →ₗ[ℚ_[l]] V) (j : Fin (4 * g) → CoverHom E S) (J : Finset (Fin (4 * g))) (wJ : J → V →+ R) (hPe : ∀ t, P.IsPeriod₂ gV (wJ t)) (hLi : P.PeriodsIndependent wJ)
    (hwj : ∀ t (v : V), wJ t v = E.V.lg (0, 0) (j t.1 v.1)) (hcard : Fintype.card J = 2 * g)
    (hrk : Fintype.card J ≤ g + Module.finrank ℂ_[l] (Submodule.span ℂ_[l] (Set.range fun t (x : V) => P.θ (wJ t x)))) :
    ∃ w : Fin (2 * g) → V →+ R, (∀ i, P.IsPeriod₂ gV (w i)) ∧ P.PeriodsIndependent w ∧ (∀ i, ∃ i' : Fin (4 * g), ∀ v : V, w i v = E.V.lg (0, 0) (j i' v.1)) ∧
      g ≤ Module.finrank ℂ_[l] (Submodule.span ℂ_[l] (Set.range fun i (x : V) => P.θ (w i x))) := by
  have e : J ≃ Fin (2 * g) := Fintype.equivFinOfCardEq hcard
  have hg := Nat.le_of_add_le_add_left ((Nat.two_mul g).symm.le.trans (hcard.symm.le.trans hrk))
  exact ⟨fun i => wJ (e.symm i), fun i => hPe _, periods_li_reindex e wJ hLi, fun i => ⟨(e.symm i).1, fun v => hwj _ v⟩,
    le_finrank_span_theta_reindex P e wJ g hg⟩

theorem exists_lg_family_le_finrank_span_theta (hC3 : C3) (hG3 : G3) (hG4 : G4) (hBd : Bd) {l f r : ℕ} [Fact l.Prime] {k : FinitePadicSubfield l} {ρ : ℝ} {R Ω κ : Type}
    [NormedCommRing R] [Field Ω] [Field κ] {P : HeightTwoPeriodRing k ρ f R} {b : ConstantFieldWithResidueMap l Ω κ} {a : κ} {ε : ℤˣ} (E : El P b a ε) (S : Sv P r)
    (V : Submodule ℚ_[l] S.Z) [FiniteDimensional ℚ_[l] V] (g : ℕ) (gV : Au l → V →ₗ[ℚ_[l]] V) (j : Fin (4 * g) → CoverHom E S)
    (hr : Module.finrank ℚ_[l] V = 2 * g)
    (hgV : ∀ σ, IsIsometryFixingField k σ → (∀ z, (gV σ z).1 = S.V.g σ z) ∧ algebraMap _ ℂ_[l] (LinearMap.det (gV σ)) = chi σ ^ g)
    (hj : ∀ i σ, IsIsometryFixingField k σ → j i ∘ₗ S.V.g σ = E.V.g σ ∘ₗ j i)
    (hli : LinearIndependent ℚ_[l] fun i => j i ∘ₗ V.subtype) :
    ∃ w : Fin (2 * g) → V →+ R, (∀ i, P.IsPeriod₂ gV (w i)) ∧ P.PeriodsIndependent w ∧ (∀ i, ∃ i' : Fin (4 * g), ∀ v : V, w i v = E.V.lg (0, 0) (j i' v.1)) ∧
      g ≤ Module.finrank ℂ_[l] (Submodule.span ℂ_[l] (Set.range fun i (x : V) => P.θ (w i x))) := by
  have h1 := exists_half_subfamily_li_lg_comp hC3 hG3 hG4 E S V g gV j hli
  obtain ⟨J, hJ, hLi⟩ := h1
  have h2 := le_finrank_span_theta_lg_comp hBd E S V g gV j hr hgV hj J hJ hLi
  have h3 : ∀ t : J, P.IsPeriod₂ gV ((E.V.lg (0, 0)).comp (j t.1 ∘ₗ V.subtype).toAddMonoidHom) :=
    fun t => isPeriod_lg_comp_of_equivariant E S V gV (j t.1) (fun σ hσ => (hgV σ hσ).1) (hj t.1)
  have h4 : ∀ (t : J) (v : V), (E.V.lg (0, 0)).comp (j t.1 ∘ₗ V.subtype).toAddMonoidHom v = E.V.lg (0, 0) (j t.1 v.1) := by
    intro t v
    simp only [AddMonoidHom.coe_comp, Function.comp_apply, LinearMap.toAddMonoidHom_coe, LinearMap.coe_comp, Submodule.coe_subtype]
  exact exists_fin_family_le_finrank_span_theta E S V g gV j J _ h3 hLi h4 h2.1 h2.2
end PadicSections.G.LocalCurveModels
