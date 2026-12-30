import Gln.AutomorphicForms.GeneralLinear.AdditiveExponents.Statement
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanParameters.QuadraticInduction.RankOneForm

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate

noncomputable section
namespace GeneralLinearForms.Proofs₂.ExponentAdditivity
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.ArchimedeanConverse GeneralLinearForms.LevelCuts GeneralLinearForms.LevelFunctionalEquation GeneralLinearForms.AdditiveExponents
open GeneralLinearForms.Proofs₂.QuadraticInductionTheorem (cT exists_equiv_component_symm tr_law)

theorem multiset_map_finset_sum₂₆ {α β ι : Type} (f : α → β) (t : Finset ι) (g : ι → Multiset α) : (∑ i ∈ t, g i).map f = ∑ i ∈ t, (g i).map f :=
  map_sum (Multiset.mapAddMonoidHom f) g t

theorem ex_sh (l : List CharacterEntry) (c : ℂ) : ex (l.map fun y => y + ((0 : ℤ), c)) = (ex l).map (· + c) := by
  simp only [ex, ← Multiset.map_coe, Multiset.map_map, Function.comp, Prod.snd_add]

theorem tensor_map_mul_left (a b : Multiset ℂ) (e : ℂ) : ten (a.map (· * e)) b = (ten a b).map (· * e) := by
  simp only [ten, Multiset.bind_map, Multiset.map_bind, Multiset.map_map, Function.comp, mul_right_comm]

theorem bind_sh (a b : Multiset ℂ) (c : ℂ) : ((a.map (· + c)).bind fun z => b.map (z + ·)) = (a.bind fun z => b.map (z + ·)).map (· + c) := by
  simp only [Multiset.bind_map, Multiset.map_bind, Multiset.map_map, Function.comp, add_right_comm]

theorem main : NumberFieldPlaces.St_q1 → ConverseTheoremPreliminaries.St_base → ProductsFromTransfers.LebesgueMeasureSelfDual → GodementJacquet.ExistsUnramifiedHeckeCharacters → ConverseTheoremPreliminaries.IdeleClassCharacterIsCuspForm → ArchimedeanParameters.RankOneArchimedeanLists → ArchimedeanParameters.TwistedFormSatakeParameters → ArchimedeanParameters.ArchimedeanListsOfTwist → GodementJacquet.ImaginaryShiftsSeparateMultisets → AdditiveExponents.St_all → AdditiveExponents.St_add := by
  intro _ _ hμ hhk hchf hil1 htw hilW hsep hall k _ _ _ _ A c d W Lc Ld L hg hW hLc hLd hL
  obtain ⟨ρ, hρ⟩ := exists_equiv_component_symm A
  obtain ⟨t, ht, hN⟩ := hhk k
  refine hsep (k →+* ℂ) (fun i => t (ρ.symm i)) _ _ (ht.comp ρ.symm.injective) fun N => ?_
  obtain ⟨χ, κ, hχ, hA, hκ⟩ := hN N
  let θ : Form k := ⟨1, one_pos, fun g => χ (GeneralLinearGroup.det g), (hchf k χ hχ).1⟩
  have hS : ∀ v, Sat v θ.φ {κ v} := fun v => (hchf k χ hχ).2 v _ (hκ v)
  have hθL : IsArchimedeanParameterList volume A θ (fun i => [(0, I * (((N : ℝ) * t (ρ.symm i) : ℝ) : ℂ))]) := by
    refine hil1 k ℝ (k →+* ℂ) A volume θ (fun i => (0, I * (((N : ℝ) * t (ρ.symm i) : ℝ) : ℂ))) hμ rfl fun i x g => ?_
    show χ (GeneralLinearGroup.det (g * jA A i x)) = _ * χ (GeneralLinearGroup.det g)
    have := tr_law A ρ hρ _ χ hA (ρ.symm i) x
    rw [ρ.apply_symm_apply] at this
    rw [map_mul, map_mul, this, mul_comm]
  obtain ⟨c', -, hc'⟩ := htw k c θ rfl
  choose g _ hgS using fun j => htw k (W.f j) θ rfl
  have hLc' := hilW k ℝ (k →+* ℂ) A volume c c' θ Lc _ hμ hLc hθL (by
    filter_upwards [hW] with u hu
    obtain ⟨a, b, h1, -, -⟩ := hu
    exact ⟨_, _, h1, hS u, hc' u _ _ h1 (hS u)⟩)
  have hLg := fun j => hilW k ℝ (k →+* ℂ) A volume (W.f j) (g j) θ (L j) _ hμ (hL j) hθL (by
    filter_upwards [hW] with u hu
    obtain ⟨a, b, -, -, bb, h1, -⟩ := hu
    exact ⟨_, _, h1 j, hS u, hgS j u _ _ (h1 j) (hS u)⟩)
  have := hall k A c' d ⟨W.r, g, W.x⟩ _ Ld _ hg (by
    filter_upwards [hW] with u hu
    obtain ⟨a, b, h1, h2, bb, h3, h4⟩ := hu
    refine ⟨_, b, hc' u _ _ h1 (hS u), h2, fun i => (bb i).map (· * κ u), fun i => hgS i u _ _ (h3 i) (hS u), ?_⟩
    rw [tensor_map_mul_left, h4, multiset_map_finset_sum₂₆]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Multiset.map_map, Function.comp, mul_right_comm]) hLc' hLd hLg
  simp only [ex_sh, bind_sh] at this
  simp only [multiset_map_finset_sum₂₆, Multiset.map_map, Function.comp, add_right_comm] at this ⊢
  exact this

end GeneralLinearForms.Proofs₂.ExponentAdditivity
