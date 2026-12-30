import Gln.AutomorphicForms.GeneralLinear.InducedSystems.DegreeOneStatement
import Gln.AutomorphicForms.GeneralLinear.Proofs.QuadraticCharacters.ConjugateForms

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Proofs₂.DegreeOneTransport
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.RankinSelbergIntegrals GeneralLinearForms.Rq

variable {k K : Type} [Field k] [NumberField k] [Field K] [NumberField K] [Algebra k K]

theorem bijective_algebraMap_ringOfIntegers (hb : Function.Bijective (algebraMap k K)) : Function.Bijective (algebraMap (𝓞 k) (𝓞 K)) := by
  refine ⟨fun x y h => ?_, fun y => ?_⟩
  · apply RingOfIntegers.ext
    apply hb.1
    exact congrArg (fun z : 𝓞 K => (z : K)) h
  · obtain ⟨x, hx⟩ := hb.2 (y : K)
    have hi : IsIntegral ℤ x := by
      rw [← isIntegral_algebraMap_iff (B := K), hx]
      exact y.isIntegral_coe
    exact ⟨⟨x, hi⟩, RingOfIntegers.ext hx⟩

theorem q_eq (hb : Function.Bijective (algebraMap (𝓞 k) (𝓞 K))) (w : Pl K) : q w = q (w.under (𝓞 k)) := by
  let E : 𝓞 k ≃+* 𝓞 K := RingEquiv.ofBijective _ hb
  have h : w.asIdeal = (w.under (𝓞 k)).asIdeal.map (E : 𝓞 k →+* 𝓞 K) :=
    (Ideal.map_comap_of_surjective (algebraMap (𝓞 k) (𝓞 K)) hb.2 w.asIdeal).symm
  have e := Ideal.quotientEquiv (w.under (𝓞 k)).asIdeal w.asIdeal E h
  unfold q
  rw [Ideal.absNorm_apply, Ideal.absNorm_apply, Submodule.cardQuot_apply, Submodule.cardQuot_apply]
  exact congrArg _ (Nat.card_congr e.symm.toEquiv)

theorem f_one (hq : NumberFieldPlaces.St_q1) (hup : NumberFieldPlaces.St_up) (hb : Function.Bijective (algebraMap (𝓞 k) (𝓞 K))) (w : Pl K) :
    w.asIdeal.inertiaDeg (𝓞 k) = 1 := by
  have h := ((hup k K).2.2 w).2
  rw [q_eq hb w] at h
  have h2 : (1 : ℝ) < q (w.under (𝓞 k)) := by linarith [(hq k).1 (w.under (𝓞 k))]
  have h3 : q (w.under (𝓞 k)) ^ 1 = q (w.under (𝓞 k)) ^ w.asIdeal.inertiaDeg (𝓞 k) := by rw [pow_one]; exact h
  exact (pow_right_injective₀ (by linarith) (ne_of_gt h2) h3).symm

theorem res_eq (hq : NumberFieldPlaces.St_q1) (hup : NumberFieldPlaces.St_up) (hb : Function.Bijective (algebraMap (𝓞 k) (𝓞 K))) (a : Sys k) (w : Pl K) :
    res K a w = a (w.under (𝓞 k)) := by
  show (a (w.under (𝓞 k))).map (· ^ w.asIdeal.inertiaDeg (𝓞 k)) = _
  rw [f_one hq hup hb w]
  simp

theorem main : NumberFieldPlaces.St_q1 → NumberFieldPlaces.St_up → TwistsAndConjugates.UniformiserAndDetCompatibility → AdelicAnalysis.St_bas → AdelicAnalysis.St_box → AdelicAnalysis.AdelesLocallyCompact → AdelicAnalysis.St_cmp → AdelicAnalysis.St_sa → AdelicAnalysis.St_mu → AdelicAnalysis.St_avg →
    AdelicAnalysis.St_cusp → AdelicAnalysis.St_ext → ReductionTheory.St_mat → RankinSelbergIntegrals.ExtensionEmbeddingPropertiesHold → DegreeOneExtensions.St_iso := by
  intro hq hup _ hbas _ hadl hcmp _ _ _ _ hext hmat hapi k K _ _ _ _ _ h1 S S' a hS
  have hb : Function.Bijective (algebraMap k K) := Module.Free.bijective_algebraMap_of_finrank_eq_one h1
  have hbO := bijective_algebraMap_ringOfIntegers hb
  let e : k ≃+* K := RingEquiv.ofBijective _ hb
  let A2 : Algebra K k := (e.symm : K →+* k).toAlgebra
  obtain ⟨X⟩ := @hext k K _ _ _ _ _ (hadl k) (hadl K)
  obtain ⟨Y⟩ := @hext K k _ _ _ _ A2 (hadl K) (hadl k)
  have e1 : ∀ x : k, algebraMap K k (algebraMap k K x) = x := fun x => e.symm_apply_apply x
  have e2 : ∀ x : K, algebraMap k K (algebraMap K k x) = x := fun x => e.apply_symm_apply x
  constructor
  · rintro ⟨f, hf⟩
    obtain ⟨f', hf'⟩ := QuadraticConjugateForms.gen hmat hbas hcmp hapi Y X e2 e1 f
    refine ⟨f', fun w hw => ?_⟩
    rw [res_eq hq hup hbO]
    refine hf' (w.under (𝓞 k)) w _ (fun x y hy => ?_) (hf _ (fun h => hw ((hS w).2 h)))
    have hx : x = algebraMap (𝓞 k) (𝓞 K) y := by
      apply RingOfIntegers.ext
      show (x : K) = algebraMap k K (y : k)
      rw [hy, e2]
    rw [hx]
    exact Iff.rfl
  · rintro ⟨f, hf⟩
    obtain ⟨f', hf'⟩ := QuadraticConjugateForms.gen hmat hbas hcmp hapi X Y e1 e2 f
    refine ⟨f', fun v hv => ?_⟩
    obtain ⟨w, rfl⟩ := (hup k K).2.1 v
    have hw := hf w (fun h => hv ((hS w).1 h))
    rw [res_eq hq hup hbO] at hw
    refine hf' w _ _ (fun x y hy => ?_) hw
    have hx : y = algebraMap (𝓞 k) (𝓞 K) x := RingOfIntegers.ext hy
    rw [hx]
    exact Iff.rfl

end GeneralLinearForms.Proofs₂.DegreeOneTransport
