import Gln.Functoriality.Statements.Statements.AutomorphicRepresentations.CuspidalityStatements
import Gln.Functoriality.SmallRank.AutomorphicForms.SatakeForm.UnramifiedInduction
import Gln.Functoriality.SmallRank.AutomorphicForms.SatakeForm.UnramifiedRestriction
import Gln.Functoriality.SmallRank.AutomorphicForms.FieldTransport.RamificationResidueDegree
open NumberField IsDedekindDomain Filter
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicRepComparison
open AdmissibleField.In (IndFin ResFin)
open SymmetricPowerDeduction.Loc (Unr sat)
namespace SatakeInductionRestriction
section places
variable {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K]

theorem fib_finite (v : RamanujanSelberg.Pl F) : {w : RamanujanSelberg.Pl K | w.under (𝓞 F) = v}.Finite := by
  refine Set.Finite.of_injOn (f := fun w : RamanujanSelberg.Pl K => w.asIdeal) ?_ ?_ (IsDedekindDomain.primesOver_finite v.asIdeal (𝓞 K))
  · intro w hw
    have : w.asIdeal.LiesOver v.asIdeal := ⟨by rw [← show w.under (𝓞 F) = v from hw]; rfl⟩
    exact ⟨w.isPrime, this⟩
  · intro w _ w' _ e
    exact HeightOneSpectrum.ext e

theorem up_ev (p : RamanujanSelberg.Pl F → Prop) (h : ∀ᶠ v in cofinite, p v) : ∀ᶠ w : RamanujanSelberg.Pl K in cofinite, p (w.under (𝓞 F)) := by
  rw [eventually_cofinite] at h ⊢
  have : {w : RamanujanSelberg.Pl K | ¬ p (w.under (𝓞 F))} ⊆ ⋃ v ∈ {v | ¬ p v}, {w : RamanujanSelberg.Pl K | w.under (𝓞 F) = v} := by
    intro w hw
    simp only [Set.mem_iUnion]
    exact ⟨_, hw, rfl⟩
  exact (h.biUnion fun v _ => fib_finite v).subset this

theorem down_ev (p : RamanujanSelberg.Pl K → Prop) (h : ∀ᶠ w in cofinite, p w) :
    ∀ᶠ v : RamanujanSelberg.Pl F in cofinite, ∀ w : RamanujanSelberg.Pl K, w.under (𝓞 F) = v → p w := by
  rw [eventually_cofinite] at h ⊢
  have : {v : RamanujanSelberg.Pl F | ¬ ∀ w : RamanujanSelberg.Pl K, w.under (𝓞 F) = v → p w} ⊆ (fun w : RamanujanSelberg.Pl K => w.under (𝓞 F)) '' {w | ¬ p w} := by
    intro v hv
    simp only [Set.mem_ofPred_eq, not_forall] at hv
    obtain ⟨w, e, hw⟩ := hv
    exact ⟨w, hw, e⟩
  exact (h.image _).subset this

theorem unr_ev : ∀ᶠ v : RamanujanSelberg.Pl F in cofinite, ∀ w : RamanujanSelberg.Pl K, w.under (𝓞 F) = v → w.asIdeal.ramificationIdx (𝓞 F) = 1 := by
  apply down_ev
  filter_upwards [(Ideal.finite_factors (differentIdeal_ne_bot (A := 𝓞 F) (B := 𝓞 K))).compl_mem_cofinite] with w hw
  exact Ideal.ramificationIdx_eq_one_iff.2 (not_dvd_differentIdeal_iff.1 hw)
end places
section
variable {f k : CharactersWithLocalConditions.Fld} [NumberField f] [NumberField k] {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K]
  [Algebra F K] [Algebra f k] (s : f ≃+* F) (σ : k ≃+* K) (hc : ∀ x, σ (algebraMap f k x) = algebraMap F K (s x))

theorem plE_asIdeal_eq_comap {k K : Type} [Field k] [NumberField k] [Field K] [NumberField K] (σ : k ≃+* K) (v : RamanujanSelberg.Pl K) :
    (AutomorphicRepresentationsGL.plE σ v).asIdeal = v.asIdeal.comap (RamanujanSelberg.RamificationInertiaTransport.oi σ : 𝓞 k →+* 𝓞 K) :=
  Ideal.ext fun a => AutomorphicRepresentationsGL.over_placeTransport σ v a

include hc
theorem plE_under_eq_plE_under (w : RamanujanSelberg.Pl K) : (AutomorphicRepresentationsGL.plE σ w).under (𝓞 f) = AutomorphicRepresentationsGL.plE s (w.under (𝓞 F)) :=
  RamanujanSelberg.RamificationInertiaTransport.under_placeTransport s σ hc (AutomorphicRepresentationsGL.plE s) (AutomorphicRepresentationsGL.plE σ) (plE_asIdeal_eq_comap s) (plE_asIdeal_eq_comap σ) w

theorem place_lies_over (v : RamanujanSelberg.Pl F) (w : RamanujanSelberg.Pl K) : (AutomorphicRepresentationsGL.plE σ w).under (𝓞 f) = AutomorphicRepresentationsGL.plE s v ↔ w.under (𝓞 F) = v := by
  rw [plE_under_eq_plE_under s σ hc]; exact (AutomorphicRepresentationsGL.plE s).injective.eq_iff

theorem ramificationIdx_plE (w : RamanujanSelberg.Pl K) : (AutomorphicRepresentationsGL.plE σ w).asIdeal.ramificationIdx (𝓞 f) = w.asIdeal.ramificationIdx (𝓞 F) := by
  rw [plE_asIdeal_eq_comap]; exact RamanujanSelberg.RamificationInertiaTransport.e_eq s σ hc w

theorem inertiaDeg_plE (w : RamanujanSelberg.Pl K) : (AutomorphicRepresentationsGL.plE σ w).asIdeal.inertiaDeg (𝓞 f) = w.asIdeal.inertiaDeg (𝓞 F) := by
  rw [plE_asIdeal_eq_comap]; exact RamanujanSelberg.RamificationInertiaTransport.f_eq s σ hc w

theorem ind_sat (h : f ≤ k) (hi : RamanujanSelberg.Inc f k) (φ : TotallyRealAndCMFunctoriality.Fam k) (ψ : TotallyRealAndCMFunctoriality.Fam f) (b : RamanujanSelberg.Pl K → Multiset ℂ)
    (H : IndFin h φ ψ) (S : IsSatakeFrobeniusEigenvalueFamily σ φ b) : IsSatakeFrobeniusEigenvalueFamily s ψ (TransferCuspidality.automorphicInductionSatake F b) := by
  have e1 := down_ev (F := F) (K := K) _ S
  have e2 := unr_ev (F := F) (K := K)
  unfold IsSatakeFrobeniusEigenvalueFamily
  filter_upwards [e1, e2] with v g r
  have h1 := RamanujanSelberg.unramifiedParameterInduction_holds f k h hi φ.fin (AutomorphicRepresentationsGL.plE s v) (fun w0 h0 => by
    obtain ⟨w, rfl⟩ := (AutomorphicRepresentationsGL.plE σ).surjective w0
    have h2 := (place_lies_over s σ hc v w).1 h0
    exact ⟨by rw [ramificationIdx_plE s σ hc]; exact r w h2, (g w h2).1⟩)
  rw [H (AutomorphicRepresentationsGL.plE s v)]
  refine ⟨h1.1, h1.2.trans ?_⟩
  unfold TransferCuspidality.automorphicInductionSatake
  refine (finsum_mem_eq_of_bijOn (AutomorphicRepresentationsGL.plE σ) ⟨fun w hw => (place_lies_over s σ hc v w).2 hw, (AutomorphicRepresentationsGL.plE σ).injective.injOn, fun w0 h0 => ?_⟩
    fun w hw => ?_).symm
  · obtain ⟨w, rfl⟩ := (AutomorphicRepresentationsGL.plE σ).surjective w0
    exact ⟨w, (place_lies_over s σ hc v w).1 h0, rfl⟩
  · rw [(g w hw).2, inertiaDeg_plE s σ hc]

theorem res_sat (h : f ≤ k) (hi : RamanujanSelberg.Inc f k) (φ : TotallyRealAndCMFunctoriality.Fam f) (ψ : TotallyRealAndCMFunctoriality.Fam k) (a : RamanujanSelberg.Pl F → Multiset ℂ)
    (H : ResFin h φ ψ) (S : IsSatakeFrobeniusEigenvalueFamily s φ a) : IsSatakeFrobeniusEigenvalueFamily σ ψ (TransferCuspidality.bc K a) := by
  have e1 := up_ev (F := F) (K := K) _ S
  unfold IsSatakeFrobeniusEigenvalueFamily
  filter_upwards [e1] with w g
  obtain ⟨ov, h2⟩ := RamanujanSelberg.unramifiedParameterRestriction_holds f k h hi (AutomorphicRepresentationsGL.plE σ w)
  have hu := plE_under_eq_plE_under s σ hc w
  have g1 : Unr (φ.fin ((AutomorphicRepresentationsGL.plE σ w).under (𝓞 f))) := by rw [hu]; exact g.1
  have g2 : sat (φ.fin ((AutomorphicRepresentationsGL.plE σ w).under (𝓞 f))) = a (w.under (𝓞 F)) := by rw [hu]; exact g.2
  have h3 := h2 _ g1
  rw [H _ _ ov]
  refine ⟨h3.1, h3.2.trans ?_⟩
  rw [g2, inertiaDeg_plE s σ hc]
  rfl
end
end SatakeInductionRestriction

theorem satakeInductionBaseChange_holds : SatakeInductionBaseChange := by
  intro f k _ _ F K _ _ _ _ _ h s σ c
  let _ : Algebra f k := (AutomorphicRepresentationsGL.incl h).toAlgebra
  have hi : RamanujanSelberg.Inc f k := fun x => rfl
  exact ⟨fun φ ψ b H S => SatakeInductionRestriction.ind_sat s σ c h hi φ ψ b H S, fun φ ψ a H S => SatakeInductionRestriction.res_sat s σ c h hi φ ψ a H S⟩
end AutomorphicRepComparison
