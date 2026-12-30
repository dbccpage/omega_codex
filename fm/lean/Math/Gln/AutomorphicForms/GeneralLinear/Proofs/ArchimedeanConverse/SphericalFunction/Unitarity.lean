import Gln.AutomorphicForms.GeneralLinear.ArchimedeanConverse.FourierWhittakerDifference
import Gln.AutomorphicForms.GeneralLinear.Proofs.EigenvectorFromZeros.SatakeParameters.Extension

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.HeckePolynomialVanishing
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.WhittakerRays GeneralLinearForms.EigenvectorFromZeros GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.ArchimedeanRankinSelberg GeneralLinearForms.ArchimedeanConverse GeneralLinearForms.Proofs₂.EigenvectorSatakeParameters

variable {k : Type} [Field k] [NumberField k] {m : ℕ}

theorem one_lt_q (w : Pl k) : 1 < q w := by
  have h0 : Ideal.absNorm w.asIdeal ≠ 0 := fun e => w.ne_bot (Ideal.absNorm_eq_zero_iff.1 e)
  have h1 : Ideal.absNorm w.asIdeal ≠ 1 := fun e => w.isPrime.ne_top (Ideal.absNorm_eq_one_iff.1 e)
  have : 1 < Ideal.absNorm w.asIdeal := by omega
  unfold q
  exact_mod_cast this

theorem main : NumberFieldPlaces.St_q3 → SatakeSystems.St_Hts → RankinSelbergIntegrals.St_herm → HeckePolynomialVanishesAtSatake := by
  intro _ Hts herm k _ _ m S u u' ϖ ϖ' p f f' P d g b hT hP hn hPar hnt
  subst hn
  have H := Hts k S hP g b hPar
  have n0 : ∀ w a, Sat w g.φ a → (0 : ℂ) ∉ a := fun w a h => sat_ne g.cusp.ne h
  have uS := hT.off.1
  have uS' := hT.off.2.1
  have hex : ∃ h : ℝ, h ≠ 0 ∧ h ∈ (b u).map (ht u) := by
    by_contra hc
    push Not at hc
    apply hnt
    refine Filter.mem_of_superset (S.finite_toSet.compl_mem_cofinite) fun w hw => ?_
    have hwS : w ∉ S := hw
    refine ⟨b w, hPar w hwS, fun z hz => ht_zero (one_lt_q w) (fun e => n0 _ _ (hPar w hwS) (e ▸ hz)) ?_⟩
    by_contra hne
    exact hc _ hne (H w hwS u uS ▸ Multiset.mem_map_of_mem _ hz)
  obtain ⟨h, hh, hm2⟩ := hex
  have hm3 : h ∈ (b u').map (ht u') := H u uS u' uS' ▸ hm2
  obtain ⟨b2, hb2⟩ := ex_fn (hPar u uS).1
  obtain ⟨b3, hb3⟩ := ex_fn (hPar u' uS').1
  have p2 := pair (b := b2) (one_lt_q u) hT.q.1.pos hT.q.2.2.2.1 (by rw [hb2]; exact n0 _ _ (hPar u uS))
    (by rw [hb2]; exact herm k g u _ (hPar u uS)) hh (by rw [hb2]; exact hm2)
  have p3 := pair (b := b3) (one_lt_q u') hT.q.1.pos hT.q.2.2.2.2 (by rw [hb3]; exact n0 _ _ (hPar u' uS'))
    (by rw [hb3]; exact herm k g u' _ (hPar u' uS')) hh (by rw [hb3]; exact hm3)
  have := hT.van b2 b3 _ p2 p3
  rwa [hb2, hb3] at this

end GeneralLinearForms.Proofs₂.HeckePolynomialVanishing
