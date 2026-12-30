import Gln.AutomorphicForms.UnramifiedPlaces.PotentialAutomorphy.Parameters.LFunctionLemmas
import Gln.AutomorphicForms.UnramifiedPlaces.PotentialAutomorphy.Parameters.HeckeCharacters
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.ParameterConductorBound.SizeOnLeftLines
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.ParameterConductorBound.Conductor
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.ParameterConductorBound.GrowthOverRationals
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.ParameterConductorBound.NoPole
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.CircleMethodConverse.Main
import Gln.AutomorphicForms.GeneralLinear.Assembly.Towers.CuspidalSumLemmas
import Gln.GaussianModel.LanglandsGroup.Main
import Gln.GaussianModel.LanglandsGroup.PrimeLabels.Transfer

open NumberField Filter Complex RamanujanSelberg
open GaussianFoundations GaussianFoundations.Integers LanglandsGroupTheory
open Automorphic (IsChar)

noncomputable section
namespace UnramifiedPlaces.PotentialAutomorphy.RankOneParameters
open GeneralLinearForms GeneralLinearForms.B GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Local GeneralLinearForms.Main.Top
open GeneralLinearForms.LanglandsGroupStatements.FunctorialLifts₂ (ps)

theorem onZ (U : Main.Unramified ℚ) (gr : Grows) (np : IrreducibleProductNonzeroMean) (cv : Arcs.St_converse ℚ) : ConverseTheoremOnGroup := by
  intro Z θ X A an n φ ir cov
  have api := s_lr ℚ U
  obtain ⟨n1, cφ⟩ := ParameterLFunctionLemmas.isChar_of_irr ir
  obtain ⟨a, bd, un, -, g⟩ := gr Z θ X A an n φ n1 cφ
  by_contra no
  have n0 : (0 : ℝ) < n := by exact_mod_cast n1
  have := (numberFieldPlaces_residueCard_holds ℚ).2.1
  obtain ⟨v, v1, v2⟩ := ((RamanujanBound.Change.eventually_selfDual (E := ℚ) one_ne_zero).and un).exists
  refine cv a n (1 + 1 / (2 * n)) bd n1 (by simp) (by field_simp; linarith) ⟨v, v1, fun i hi z => by simpa [z] using v2 i hi⟩
    ((g n (1 + 1 / (2 * n)) (by simpa using n0)).mono fun k ⟨C, hC⟩ => ⟨C, fun f β fn ef hr => ?_⟩)
  obtain ⟨ψ, iψ, mψ⟩ := cov f ef fn
  obtain ⟨wa, rfl⟩ := ParameterLFunctionLemmas.hasRoots api f β ef hr
  have cψ := (ParameterLFunctionLemmas.isChar_of_irr iψ).2
  refine hC f.n ψ _ f.pos fn cψ (fun v => (hr v).1) (ParameterLFunctionLemmas.exact U an cψ wa mψ) (by_contra fun h => no ?_)
  · obtain ⟨τ, hτ⟩ := np Z _ _ φ ψ ir iψ h
    obtain ⟨f', h'⟩ := twists_and_conjugates_conjugation ℚ f
    obtain ⟨f'', -, h'', -⟩ := s_NormTwist_St_twInf ℚ f' (eventually_cofinite.1 ef).toFinset (cj (FunctorialLifts₂.sat f)) (-τ)
      fun v hv => h' v _ (FunctorialLifts₂.HasSatakeParameterAt.sat (by simpa [FunctorialLifts₂.HasSatakeParameterAt] using hv))
    refine ⟨f'', _, _, h'', mψ.mono fun p hp j => ?_⟩
    obtain ⟨e, he⟩ := Cmp.rat_places
    obtain ⟨v, rfl⟩ := e.surjective p
    have pw : ∀ k : ℕ, Z.pos (θ (e v) ^ k) = k * Real.log (e v) := fun k => by
      induction k with
      | zero => simp
      | succ k ih => rw [pow_succ, Z.pos_mul, ih, an.frob]; push_cast; ring
    rw [hτ, hp, (he v).2, (he v).2, pw, ← FunctorialLifts₂.ps_conj]
    simp only [tw, cj, FunctorialLifts₂.ps, Multiset.map_map, Function.comp, mul_pow, Multiset.sum_map_mul_right]
    congr 1
    rw [qs, (he v).1, cpow_def_of_ne_zero (by exact_mod_cast (e v).2.ne_zero), ← exp_nat_mul]
    congr 1; push_cast; ring

theorem schur_one {H : Type} [Group H] [TopologicalSpace H] (σ : Param H 1) : Schur σ :=
  ⟨one_pos, fun M _ => ⟨M 0 0, Matrix.ext fun i j => by rw [Subsingleton.elim i 0, Subsingleton.elim j 0]; simp⟩⟩

variable {L : Lin} [World L] [Large L] {Θ : Theta L}

theorem forms (hE : Equipped L) (f : RamanujanSelberg.Form ℚ) (hn : f.n = 1) (ef : Eigen f) : LanglandsGroupTheory.Represents Θ (FunctorialLifts₂.sat f) := by
  obtain ⟨η, a, -, hv⟩ := (adelic_analysis_character_statement ℚ).1 f
  obtain ⟨χ, hχ⟩ := Hecke.idele a
  have h : LanglandsGroupTheory.Represents Θ fun v : RamanujanSelberg.Pl ℚ => ({charAt v χ} : Multiset ℂ) := hE.character Θ ⟨χ, rfl⟩
  refine h.congr (Filter.Eventually.mono ef fun v hu => ?_)
  have s := FunctorialLifts₂.HasSatakeParameterAt.sat hu
  obtain ⟨z, hz⟩ := Multiset.card_eq_one.1 (s.1.trans hn)
  rw [hχ v _ (hv v _ s).1, hz, Multiset.prod_singleton]

theorem irr {Z : Flow} {N : Cover Θ Z} (hA : IsAbsolute N) {γ : Sys ℚ} (h : LanglandsGroupTheory.Represents Θ γ) (c : ∀ᶠ v in cofinite, (γ v).card = 1) :
    (∀ᶠ v in cofinite, 0 ∉ γ v) ∧ ∃ ψ : C(Z, ℂ), IsIrr 1 ψ ∧ HasFrobeniusEigenvalues₂ (frob N) ψ γ := by
  obtain ⟨⟨Λ⟩, h⟩ := h.absolute hA
  obtain ⟨d, σ, hσ⟩ := h Λ
  have un : ∀ᶠ w in cofinite, (γ w).card = d ∧ ∀ z ∈ γ w, ‖z‖ = 1 :=
    (Λ.eventually_exists.and hσ).mono fun w ⟨⟨u, hu⟩, h⟩ => h u hu ▸ ⟨uni_card _, s_uni _ _⟩
  have := (numberFieldPlaces_residueCard_holds ℚ).2.1
  obtain rfl : d = 1 := let ⟨_, a, b⟩ := (un.and c).exists; a.1.symm.trans b
  obtain ⟨ψ, -, ir, -, -, m⟩ := ParameterLFunctionLemmas.exists_character_matching_parameter Λ σ hσ
  exact ⟨un.mono fun w h z => by simpa using h.2 0 z, ψ, ir (schur_one σ), m⟩

end UnramifiedPlaces.PotentialAutomorphy.RankOneParameters

namespace UnramifiedPlaces.PotentialAutomorphy
open GeneralLinearForms GeneralLinearForms.B GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Main.Top

theorem s_chars (one : B.One) : St_chars := by
  intro U L _ _ Θ hE
  refine ⟨fun f hn ef => RankOneParameters.forms hE f hn ef, fun e h => ?_⟩
  obtain ⟨Z, N, hA⟩ := LanglandsGroupTheory.CountablyMany.exists_absolute Θ
  obtain ⟨X, A, an⟩ := one L Z Θ N hE hA
  obtain ⟨e0, φ, ir, m⟩ := RankOneParameters.irr hA h (.of_forall fun _ => rfl)
  obtain ⟨f, S, a, pa, ma⟩ := RankOneParameters.onZ (U ℚ) (s_growth (s_size B.s_euler) B.s_cond) irreducible_product_nonzero_mean (Arcs.converse ℚ) Z _ X A an 1 φ ir fun f ef fn => by
    have hn : f.n = 1 := le_antisymm fn f.pos
    rw [hn]
    exact (RankOneParameters.irr hA (RankOneParameters.forms hE f hn ef) (Filter.Eventually.mono ef fun v hu => (FunctorialLifts₂.HasSatakeParameterAt.sat hu).1.trans hn)).2
  have un : ∀ v ∉ S, ∀ z ∈ a v, ‖z‖ = 1 := fun v hv => U ℚ f v _ (pa v hv)
  have eq : a =ᶠ[cofinite] ch e := ParameterLFunctionLemmas.eventuallyEq_of_matching_same_function ma m ((ev_notMem S).mono fun v hv z => by simpa using un v hv 0 z) e0
  refine ⟨(IsUnimodularCuspidalOff.wa ⟨⟨f, pa⟩, un⟩).congr eq, ?_⟩
  obtain ⟨η, c, -, hv⟩ := (adelic_analysis_character_statement ℚ).1 f
  obtain ⟨t, k, k0, H⟩ := Hecke.finite_order c
  refine ⟨t, k, k0, ?_⟩
  filter_upwards [ev_notMem S, eq] with v h1 h2
  have := (hv v _ (pa v h1)).1
  rw [h2, ch, Multiset.prod_singleton] at this
  exact H v _ this

end UnramifiedPlaces.PotentialAutomorphy
