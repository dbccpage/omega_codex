import Gln.Functoriality.SmallRank.AutomorphicForms.CyclicBaseChange.CentralCharacter
import Gln.Functoriality.SmallRank.AutomorphicForms.BaseChangeGL1.NormLift
open NumberField Filter Complex
open scoped Classical Topology
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace UnitaryConverseTheorem.SolubleBaseChangeInduction.ComplexPlaceBaseChange
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct BaseChangeAndInduction
open TotallyRealFunctoriality (MbX IsExactInductionWithConstants TpA ArchFE)
open BaseChangeAndInduction.Ar (wb φb)
open BaseChangeAndInduction.LocalBaseChange₃ (omI)
variable {k k' : Fld} [NumberField k] [NumberField k']
theorem isTotallyComplex_extension₂ (h : k ≤ k') (tc : IsTotallyComplex k) : IsTotallyComplex k' := by
  let _ := (incl h).toAlgebra
  exact isTotallyComplex_of_algebra k k'
variable [IsTotallyComplex k] [IsTotallyComplex k']
theorem ex_enum' {α : Type} {M : Multiset α} {n : ℕ} (e : Multiset.card M = n) : ∃ f : Fin n → α, M = Finset.univ.val.map f := by
  subst e; exact ex_enum M
theorem datum (h : k ≤ k') {A : Isob k} {n : ℕ} (uA : AutomorphicTensorProduct.Unit A) (hr : rank A = n + 1) :
    ∃ (E : CP k' → Fin (n + 1) → ℤ × ℂ) (α : ℝ), (∀ w, BaseChangeAndInduction.pE A (φb h w) = Finset.univ.val.map (E w)) ∧ 0 ≤ α ∧ α < 1 / 2 ∧
      ∀ w i, |(E w i).2.re| ≤ α := by
  have ex : ∀ w : CP k', ∃ f : Fin (n + 1) → ℤ × ℂ, BaseChangeAndInduction.pE A (φb h w) = Finset.univ.val.map f := fun w => by
    exact ex_enum' ((card_isobaricEmbeddingParameter A _).trans hr)
  choose E hE using ex
  have sm : ∀ p : CP k' × Fin (n + 1), |(E p.1 p.2).2.re| < 1 / 2 := fun p =>
    abs_re_isobaricEmbeddingParameter_lt_half uA _ _ (by rw [hE]; exact Multiset.mem_map_of_mem _ (Finset.mem_univ p.2))
  obtain ⟨α, a0, a1, aB⟩ := TotallyRealFunctoriality.InductionCentralCharacter.ex_alpha _ sm
  exact ⟨E, α, hE, a0, a1, fun w i => aB (w, i)⟩
theorem heckeCharCompNorm_centralCharacter_complex_component (h : k ≤ k') (A : Isob k) {n : ℕ} (E : CP k' → Fin n → ℤ × ℂ) (hE : ∀ w, BaseChangeAndInduction.pE A (φb h w) = Finset.univ.val.map (E w))
    (w : CP k') (x : ℂˣ) : ((LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm h (omI A)).co w x : ℂ) = chC (∑ i, (E w i).1) (∑ i, (E w i).2) x := by
  rw [LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm_complex_component₂, ← sum_fst, ← sum_snd, ← hE]
  exact isobaricCentralCharacter_at_embedding A _ x
theorem main (hx : MbX) (h : k ≤ k') {A X : Isob k} {n : ℕ} (hn : 0 < n) {τ : Cusp k' (Fin n)} {c : AutomorphicTensorProduct.Pl k → ℂ} {G : ℂ → ℂ} {g₀ : ℂ → ℂ}
    {𝒲 : Set (RankinSelbergTheory.ArchimedeanGL₃ k' (n + 1) → ℂ)} {α : ℝ} {κ : ℂ} (κ0 : κ ≠ 0) (uA : AutomorphicTensorProduct.Unit A) (E : CP k' → Fin (n + 1) → ℤ × ℂ)
    (hE : ∀ w, BaseChangeAndInduction.pE A (φb h w) = Finset.univ.val.map (E w)) (aB : ∀ w i, |(E w i).2.re| ≤ α)
    (hGI : IsExactInductionWithConstants h (cf τ hn) X c) (hT : TpA τ) (hG : IsIsobaricArchimedeanGamma X A G)
    (hi : ∀ φ, isobaricInfinitesimalCharacter X φ = ∑ φ' ∈ Finset.univ.filter (fun φ' : k' →+* ℂ => φ'.comp (incl h) = φ), isobaricInfinitesimalCharacter {cf τ hn} φ')
    (AT : CP k' → Fin n → ℤ × ℂ) (pT : ∀ w, τ.parC w = Finset.univ.val.map (AT w)) (fe : ArchFE 𝒲 τ α g₀)
    (eg : MeromorphicEq g₀ fun s => κ * ∏ w, ∏ i, ∏ j, gC ((E w i).1 + (AT w j).1) ((E w i).2 + (AT w j).2) s) :
    ∃ g, ArchFE 𝒲 τ α g ∧ (∀ s : ℂ, α < s.re → s.re < 1 - α → ContinuousAt g s) ∧
      MeromorphicEq G fun s => (∏ᶠ v, c v) ^ (n + 1) * (1 / κ) * g s := by
  have tmp : ∀ w i, (AT w i).2.re = 0 := fun w i => hT.2 w _ ((LocalHarmonicAnalysis.parC_jC_iff_eq τ w _).2 rfl) (AT w i) (by
    rw [pT]; exact Multiset.mem_map_of_mem _ (Finset.mem_univ i))
  let Γ : ℂ → ℂ := fun s => ∏ w, ∏ i, ∏ j, gC ((AT w i).1 + (E w j).1) ((AT w i).2 + (E w j).2) s
  have cΓ : ∀ s : ℂ, α < s.re → s.re < 1 - α → ContinuousAt Γ s := fun s h1 h2 =>
    TotallyRealFunctoriality.InductionCentralCharacter.G_cont (fun w i => (AT w i).1) (fun w i => (AT w i).2) (fun w i => (E w i).1) (fun w i => (E w i).2) tmp aB s h1 h2
  have sw : ∀ s, ∏ w, ∏ i, ∏ j, gC ((E w i).1 + (AT w j).1) ((E w i).2 + (AT w j).2) s = Γ s := fun s =>
    Finset.prod_congr rfl fun w _ => by
      rw [Finset.prod_comm]
      exact Finset.prod_congr rfl fun a _ => Finset.prod_congr rfl fun i _ => by rw [add_comm (E w i).1, add_comm (E w i).2]
  have cg : ∀ s : ℂ, α < s.re → s.re < 1 - α → ContinuousAt (fun s => κ * Γ s) s := fun s a b => continuousAt_const.mul (cΓ s a b)
  refine ⟨fun s => κ * Γ s, TotallyRealFunctoriality.InductionCentralCharacter.archFE_congr_of_meromorphic_eq fe cg (eg.trans (MeromorphicEq.of_eq fun s => by rw [sw])), cg, ?_⟩
  have P := prodc hx h hGI hi
  have e1 := pairs hx hGI.2.1 uA hG
  have e2 := reg h hi fun u => BaseChangeAndInduction.pE A u.1.embedding
  refine e1.trans (e2.trans ?_)
  have e3 : MeromorphicEq (fun s => ∏ w : CP k', PairExponentFunction (τ.parC w) (rd h (fun u => BaseChangeAndInduction.pE A u.1.embedding) w) s) Γ :=
    MeromorphicEq.prod _ fun w _ => by
      rw [rd_pE_embedding_eq, pT, hE]
      exact (Ps_map (AT w) (E w)).symm
  refine e3.trans (MeromorphicEq.of_eq fun s => ?_)
  rw [P, one_pow, one_mul]
  field_simp
end UnitaryConverseTheorem.SolubleBaseChangeInduction.ComplexPlaceBaseChange
namespace UnitaryConverseTheorem.SolubleBaseChangeInduction
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct BaseChangeAndInduction
theorem archBc (hx : TotallyRealFunctoriality.MbX) (hC : ArchimedeanWhittakerTheory.R.ComplexArchimedeanFactorCodiscrete) (hi : WeakBaseChangeInfinitesimalCharacter) : ArchBaseChangeComplex := by
  intro k k' _ _ d s σ η C hd tc A n hn uA hr
  have tc' : IsTotallyComplex k' := ComplexPlaceBaseChange.isTotallyComplex_extension₂ C.le tc
  obtain ⟨E, α, hE, a0, a1, aB⟩ := ComplexPlaceBaseChange.datum C.le uA hr
  obtain ⟨𝒲, c, c0, fam, H⟩ := hC k' n (fun w i => (E w i).1) (fun w i => (E w i).2) α (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm C.le (BaseChangeAndInduction.LocalBaseChange₃.omI A)) hn
    (ComplexPlaceBaseChange.UH_nmH C.le (ComplexPlaceBaseChange.unitary_isobaricCentralCharacter uA)) aB a1 (ComplexPlaceBaseChange.heckeCharCompNorm_centralCharacter_complex_component C.le A E hE)
  refine ⟨LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm C.le (BaseChangeAndInduction.LocalBaseChange₃.omI A), 𝒲, α, 1 / c, ComplexPlaceBaseChange.UH_nmH C.le (ComplexPlaceBaseChange.unitary_isobaricCentralCharacter uA), fam, a0, a1, one_div_ne_zero c0,
    fun w hg => ComplexPlaceBaseChange.cc_good C.le A w hg, fun τ X cc G hGI hT hG => ?_⟩
  obtain ⟨AT, iT, pT⟩ := BaseChangeAndInduction.Ar.ex_ind LocalHarmonicAnalysis.locAll.2.1 τ
  obtain ⟨g₀, fe, eg⟩ := H τ 0 0 _ _ hGI.1 hT iT
  have uB : AutomorphicTensorProduct.Unit {cf τ hn} := fun x m => by rw [Multiset.mem_singleton.1 m]; exact hGI.1
  exact ComplexPlaceBaseChange.main hx C.le hn c0 uA E hE aB hGI hT hG ((hi k k' d s σ η C hd (.inl tc) X {cf τ hn} hGI.2.1 uB).2 tc hGI.2.2.1) AT pT fe eg
end UnitaryConverseTheorem.SolubleBaseChangeInduction
