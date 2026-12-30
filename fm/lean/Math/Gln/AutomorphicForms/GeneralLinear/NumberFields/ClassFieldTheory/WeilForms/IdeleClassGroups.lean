import Gln.AutomorphicForms.GeneralLinear.NumberFields.ClassFieldTheory.WeilForms.HeckeCharacters
import Gln.AutomorphicForms.GeneralLinear.Proofs.SelbergMembership.InducedConstituents
import Mathlib.RepresentationTheory.Homological.GroupCohomology.Hilbert90
open NumberField Filter RamanujanSelberg
open GaussianFoundations.Motives (Qbar GalQ)
open GaussianFoundations.Ideles (primeClass atFin)
open scoped Classical
noncomputable section
namespace GeneralLinearForms.WeilForms
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Local GeneralLinearForms.Twisted
open GeneralLinearForms.Cuspidal (IsCuspidalSystem Extra)
open GaussianFoundations.Ideles (Adele Idele diag ev)
open Maass.Legs.ReciprocityClassField.ClassField (adeleMap₃ both adeleMap_both₂ both_self ext_both adeleMap_algebraMap₆ continuous_adeleMap₄ exists_class)
open IsDedekindDomain (HeightOneSpectrum)
namespace Ideles
variable {K N E : Type} [Field K] [NumberField K] [Field N] [NumberField N] [Field E] [NumberField E]

def im (f : K →+* N) : Idele K →* Idele N := Units.map (adeleMap₃ f : Adele K →* Adele N)
theorem im_val (f : K →+* N) (x : Idele K) : (im f x).val = adeleMap₃ f x.val := rfl
theorem diag_val (a : Kˣ) : (diag a : Idele K).val = algebraMap K (Adele K) a := rfl
theorem inc_mk (f : K →+* N) (x : Idele K) : inc f (x : IC K) = (im f x : IC N) := (exists_class f).choose_spec.1 x
theorem mk_eq {x y : Idele K} : (x : IC K) = y ↔ ∃ a, diag a = x⁻¹ * y := QuotientGroup.eq
theorem adeleMap_id₂ (x : Adele K) : adeleMap₃ (.id K) x = x :=
  ext_both (f := adeleMap₃ (.id K)) (g := id) (fun _ _ => adeleMap_both₂ _ _) (continuous_adeleMap₄ _) continuous_id x
theorem im_comp (f : K →+* N) (g : N →+* E) (x : Idele K) : im (g.comp f) x = im g (im f x) := Units.ext (SteinbergRankThree.adeleMap_comp₂ f g _)
theorem diag_inj : Function.Injective (diag : Kˣ → Idele K) := fun _ _ h =>
  Units.ext (AdeleRing.algebraMap_injective (𝓞 K) K (congrArg Units.val h))

variable [Algebra K N]
theorem exists_mean : ∃ Φ : Adele N → Adele K, (∀ x, Φ (adeleMap₃ (algebraMap K N) x) = x) ∧ (∀ a : N, ∃ b : K, Φ (algebraMap N _ a) = algebraMap K _ b) ∧
    (IsGalois K N → ∀ x, (∀ σ : Gal(N/K), adeleMap₃ (σ : N →+* N) x = x) → adeleMap₃ (algebraMap K N) (Φ x) = x) := by
  have : Module.Finite K N := Module.Finite.of_restrictScalars_finite ℚ K N
  have n0 : (Module.finrank K N : K) ≠ 0 := Nat.cast_ne_zero.2 Module.finrank_pos.ne'
  have n1 : (Module.finrank K N : N) ≠ 0 := Nat.cast_ne_zero.2 Module.finrank_pos.ne'
  obtain ⟨Φ, c, h⟩ := SteinbergRankThree.exists_adeleLinear (((Module.finrank K N : K)⁻¹ • Algebra.trace K N).restrictScalars ℚ)
  refine ⟨Φ, ext_both (f := fun x => Φ (adeleMap₃ (algebraMap K N) x)) (g := id) (fun a b => ?_) (c.comp (continuous_adeleMap₄ _)) continuous_id,
    fun a => ⟨_, by rw [← both_self, h, both_self]⟩, fun _ x hx => ?_⟩
  · simp [adeleMap_both₂, h, Algebra.trace_algebraMap, n0]
  · have := ext_both (f := fun x => adeleMap₃ (algebraMap K N) (Φ x)) (g := fun x => algebraMap N (Adele N) (Module.finrank K N : N)⁻¹ * ∑ σ : Gal(N/K), adeleMap₃ (σ : N →+* N) x)
      (fun a b => by
        simp only [adeleMap_both₂, h, ← both_self, ← map_sum, ← map_mul]
        congr 1
        ext <;> simp [Prod.fst_sum, Prod.snd_sum, trace_eq_sum_automorphisms])
      ((continuous_adeleMap₄ _).comp c) (continuous_const.mul (continuous_finsetSum _ fun σ _ => continuous_adeleMap₄ _)) x
    rw [this]
    simp only [hx, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank, ← map_natCast (algebraMap N (Adele N)), ← mul_assoc, ← map_mul, inv_mul_cancel₀ n1, map_one, one_mul]

theorem inj : Function.Injective (inc (algebraMap K N)) := by
  refine (injective_iff_map_eq_one _).2 fun c h => ?_
  obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective c
  obtain ⟨Φ, h1, h2, -⟩ := exists_mean (K := K) (N := N)
  rw [inc_mk] at h
  obtain ⟨a, ha⟩ := mk_eq.1 (h.symm : ((1 : Idele N) : IC N) = _)
  rw [inv_one, one_mul] at ha
  obtain ⟨b, hb⟩ := h2 a
  rw [← diag_val, ha, im_val, h1] at hb
  have b0 : b ≠ 0 := by
    rintro rfl
    have := (AdeleRing.algebraMap_injective (𝓞 K) K).nontrivial
    exact x.ne_zero (hb.trans (map_zero _))
  exact (mk_eq (x := 1).2 ⟨Units.mk0 b b0, by rw [inv_one, one_mul]; exact Units.ext hb.symm⟩).symm

theorem fixed [IsGalois K N] (c : IC N) (h : ∀ σ : Gal(N/K), inc (σ : N →+* N) c = c) : ∃ c', inc (algebraMap K N) c' = c := by
  have : Module.Finite K N := Module.Finite.of_restrictScalars_finite ℚ K N
  obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective c
  obtain ⟨Φ, h1, -, h3⟩ := exists_mean (K := K) (N := N)
  choose f hf using fun σ : Gal(N/K) => mk_eq.1 ((inc_mk _ x).symm.trans (h σ)).symm
  have sm : ∀ (σ : Gal(N/K)) (a : Nˣ), diag (σ • a) = im (σ : N →+* N) (diag a) := fun σ a => Units.ext (adeleMap_algebraMap₆ (σ : N →+* N) a).symm
  obtain ⟨β, hβ⟩ := groupCohomology.isMulCoboundary₁_of_isMulCocycle₁_of_aut_to_units f fun σ τ => diag_inj (by
    rw [map_mul, sm, hf, hf, hf, map_mul, map_inv, ← im_comp, mul_comm (_ * _), mul_assoc, mul_inv_cancel_left]; rfl)
  have fx : ∀ σ : Gal(N/K), im (σ : N →+* N) (x / diag β) = x / diag β := fun σ => by
    have := hf σ
    rw [← hβ, map_div, sm, div_eq_iff_eq_mul] at this
    rw [map_div, this, div_eq_div_iff_mul_eq_mul, mul_assoc, mul_inv_cancel_left]
  set y := x / diag β with hy
  have a := h3 inferInstance y.val fun σ => congrArg Units.val (fx σ)
  have b := h3 inferInstance (y⁻¹).val fun σ => congrArg Units.val ((map_inv _ _).trans (congrArg _ (fx σ)))
  have ab : Φ y.val * Φ (y⁻¹).val = 1 := by
    rw [← h1 (_ * _), map_mul, a, b, Units.mul_inv, ← map_one (adeleMap₃ (algebraMap K N)), h1]
  refine ⟨((Units.mkOfMulEqOne _ _ ab : Idele K) : IC K), ?_⟩
  rw [inc_mk, show im (algebraMap K N) (Units.mkOfMulEqOne _ _ ab) = y from Units.ext a]
  exact mk_eq.2 ⟨β, by rw [hy, inv_div, div_mul_cancel]⟩

theorem primes (χ : IC N →ₜ* Circle) : ∀ᶠ v : Pl K in cofinite, χ (inc (algebraMap K N) (primeClass v)) = ∏ᶠ w ∈ {w : Pl N | w.under (𝓞 K) = v}, χ (primeClass w) := by
  have hu : ∀ᶠ w : Pl N in cofinite, w.asIdeal.ramificationIdx (𝓞 K) = 1 := GeneralLinearForms.Proofs₂.SelbergMembership_all.unr GeneralLinearForms.Main.Top.places_over_level_properties
  filter_upwards [((eventually_cofinite.1 (hu.and (Hecke.unram_ae χ))).image fun w => w.under (𝓞 K)).eventually_cofinite_notMem] with v hv
  have un : ∀ w : Pl N, SteinbergRankThree.primeUnder (algebraMap K N) w = w.under (𝓞 K) := fun w => by
    rw [SteinbergRankThree.primeUnder_eq_below]; exact HeightOneSpectrum.ext rfl
  set x := im (algebraMap K N) (GaussianFoundations.Ideles.primeIdele v)
  have e : χ (inc (algebraMap K N) (primeClass v)) = Hecke.up χ x := congrArg χ (inc_mk _ _)
  have i := GaussianFoundations.Ideles.arch_eq_one_iff (x := x).1 (Maass.Legs.ReciprocityClassField.ClassField.arch_adeleMap_eq_one _ (GaussianFoundations.Ideles.arch_primeIdele v))
  rw [e, GaussianFoundations.Ideles.eq_prod]
  simp only [i, map_one, Finset.prod_const_one, one_mul]
  refine finprod_congr fun w => ?_
  by_cases hw : w.under (𝓞 K) = v
  · obtain ⟨r, u⟩ := not_not.1 fun e => hv ⟨w, e, hw⟩
    subst hw
    have lo : w.asIdeal.LiesOver (w.under (𝓞 K)).asIdeal := ⟨rfl⟩
    have val : Valued.v (GaussianFoundations.Ideles.fin w x).val = WithZero.exp (-(1 : ℤ)) := by
      rw [GaussianFoundations.Ideles.fin_eq_ev, im_val, (SteinbergRankThree.ev_adeleMap_eq_iff _ (y := algebraMap K _ (GaussianFoundations.Ideles.uniformiser (w.under (𝓞 K)) : K))).2
        (by rw [un, GaussianFoundations.Ideles.ev_primeIdele, GaussianFoundations.Ideles.ev_algebraMap]), adeleMap_algebraMap₆, GaussianFoundations.Ideles.ev_algebraMap]
      refine (HeightOneSpectrum.valuedAdicCompletion_eq_valuation' w _).trans ?_
      rw [Algebra.algebraMap_self_apply, ← HeightOneSpectrum.valuation_liesOver (K := K) N (w.under (𝓞 K)) w, Ideal.ramificationIdx'_eq_ramificationIdx _ _ (w.under (𝓞 K)).ne_bot, r, pow_one,
        ← GaussianFoundations.Ideles.intValuation_uniformiser (w.under (𝓞 K))]
      exact HeightOneSpectrum.valuation_of_algebraMap _ _
    have := (Hecke.characterAt_iff χ w _).2 ⟨u, rfl⟩ _ 1 val
    rw [det_jFin, zpow_one] at this
    exact (Circle.ext this).trans (finprod_eq_if.trans (ite_eq_left rfl)).symm
  · have : GaussianFoundations.Ideles.fin w x = 1 := Units.ext (by
      rw [GaussianFoundations.Ideles.fin_eq_ev, im_val, Units.val_one, Maass.Legs.ReciprocityClassField.ClassField.ev_adeleMap_eq_one_iff, ← SteinbergRankThree.primeUnder_eq_below, un]
      exact GaussianFoundations.Ideles.ev_primeIdele_ne hw)
    simp [this, hw]

end Ideles
open Ideles

theorem s_ideles : St_ideles := by
  refine fun K N _ _ _ _ _ => ⟨inj, fun c => ?_, fun E _ _ f g c => ?_, fun _ => fixed, primes⟩
  · obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective c
    rw [inc_mk, show im _ x = x from Units.ext (adeleMap_id₂ _)]
  · obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective c
    rw [inc_mk, inc_mk, inc_mk, im_comp]

end GeneralLinearForms.WeilForms
