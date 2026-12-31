import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.PatchingDefs
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.ChartDefs
import Gln.ArtinConjecture.AllFieldsProofs.PatchedComplexes.ChartTensorProduct.DisjointUnion
import Gln.ArtinConjecture.AllFieldsProofs.PatchedComplexes.ChartModule.Main
import Gln.ArtinConjecture.AllFieldsProofs.PatchedComplexes.ChartBaseChange.BaseChange
import Gln.ArtinConjecture.AllFieldsProofs.PatchedComplexes.ChartTorusCommutation.SymmetricFunctionsCommute
import Gln.ArtinConjecture.AllFieldsProofs.PatchedComplexes.ChartSpecialFibre.LatticeIdentification
import Gln.ArtinConjecture.AllFieldsProofs.PatchedComplexes.ChartPrincipalSeries.ProjectionEigenvalues
import Gln.ArtinConjecture.AllFieldsProofs.PatchedComplexes.ChartPrincipalSeries.ProjectionSurjective
import Gln.ArtinConjecture.AllFieldsProofs.PatchedComplexes.ChartPrincipalSeries.ProjectionKernel
import Gln.ArtinConjecture.AllFieldsProofs.PatchedComplexes.ChartPrincipalSeries.DiscriminantAnnihilation
import Gln.ArtinConjecture.AllFieldsProofs.PatchedComplexes.ChartPrincipalSeries.AugmentedKoszul
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.Sh
open CategoryTheory MonoidalCategory _root_.ArtinAllFields.Cx
open Polynomial
variable {p N : ℕ} [Fact p.Prime] {K R R' ι : Type} [Fintype ι] [Field K] [NumberField K] [CommRing R] [CommRing R'] [IsSt p R]
  {g : ι → Gen K} {η : ι → R[X]} {I : Ideal R}

variable (p N g η) in
def chartOne : chart p N g η := Submodule.Quotient.mk (Finsupp.single (QuotientGroup.mk 1) 1)

namespace IsChart
variable (h : IsChart p g η I) (odd : p ≠ 2)
include h odd

theorem isMod : IsMod (Set.range fun j => (g j).w) (chart p N g η) := ArtinAllFieldsProofs.DiamondOperatorTwists.isMod h odd

theorem chartT_mk (j) (i : Fin N) (x : perm R (iwQ p N g)) : (chartT p N g η j i).hom (Submodule.Quotient.mk x) = Submodule.Quotient.mk
    (∑ s ∈ (Finset.univ : Finset (Fin N)).powersetCard (i + 1), (hk N R (iwQ p N g) (diag fun k => if k ∈ s then (g j).ϖ else 1)).hom x) :=
  ArtinAllFieldsProofs.ChartLocalHeckeOperators.chartT_hom h j i x

theorem comm (j j' i i') : chartT p N g η j i ≫ chartT p N g η j' i' = chartT p N g η j' i' ≫ chartT p N g η j i :=
  ArtinAllFieldsProofs.ChartTorusOperatorsCommute.chartT_comm h j j' i i'

theorem bc (φ : R →+* R') {η' : ι → R'[X]} (e : ∀ j, η' j = (η j).map φ) : ∃ w : Semi φ (chart p N g η) (chart p N g η'),
    IsBC w.f ∧ w.f (chartOne p N g η) = chartOne p N g η' ∧ ∀ j i x, w.f ((chartT p N g η j i).hom x) = (chartT p N g η' j i).hom (w.f x) := by
  have := (isMod (N := N) h odd).free
  obtain ⟨w, hw, hm, hT⟩ := ArtinAllFieldsProofs.ChartPermutationBaseChange.exists_chart_baseChange (N := N) h φ η' e
  refine ⟨w, hw, ?_, hT⟩
  exact (hm _).trans (congrArg Submodule.Quotient.mk ((ArtinAllFieldsProofs.ChartPermutationBaseChange.bas_single φ _ _ _).trans (by rw [map_one])))

theorem zero (z : η = 0) : ∃ e : chart p N g η ≅ lat N R (Set.range fun j => (g j).w), ∀ j, Carries e.hom (chartT p N g η j) (latticeHecke N R _ (g j).w) := by
  have two : IsUnit (2 : R) := by
    obtain ⟨a, b, e⟩ := ((Nat.coprime_primes Nat.prime_two (Fact.out : p.Prime)).2 odd.symm).isCoprime
    refine isUnit_of_mul_isUnit_right (x := (a : R)) ?_
    have e' := congrArg (Int.cast : ℤ → R) e
    push_cast at e'
    rw [show (a : R) * 2 = 1 - (b : R) * p by linear_combination e']
    exact ((Commute.all _ _).isNilpotent_mul_left (IsSt.nil (p := p) (R := R))).isUnit_one_sub
  obtain ⟨e, he⟩ := ArtinAllFieldsProofs.ChartModuleAtZeroLattices.zero' (N := N) h.valid (ArtinAllFieldsProofs.ChartLocalHeckeOperators.deep h) two η z fun j i x => h.chartT_mk odd j i x
  exact ⟨e, fun j i => he j i⟩

theorem drop {κ : Type} (f : κ ↪ ι) (z : ∀ j ∉ Set.range f, η j = 0) :
    ∃ e : chart p N g η ≅ chart p N (g ∘ f) (η ∘ f) ⊗ lat N R ((fun j => (g j).w) '' (Set.range f)ᶜ),
      (∀ j, Carries e.hom (chartT p N g η (f j)) fun i => chartT p N (g ∘ f) (η ∘ f) j i ▷ _) ∧
      ∀ j ∉ Set.range f, Carries e.hom (chartT p N g η j) fun i => _ ◁ latticeHecke N R _ (g j).w i := by
  let _ : Fintype κ := Fintype.ofInjective f f.injective
  let f' : {j // j ∉ Set.range f} → ι := Subtype.val
  have sub : ∀ {κ' : Type} (u : κ' → ι), Function.Injective u → IsChart p (g ∘ u) (η ∘ u) I := fun u hu =>
    ⟨h.inj.comp hu, fun j => h.valid _, h.p_mem, fun j => h.coeff _, fun j => h.deep _⟩
  have h₁ := sub f f.injective
  have h₂ := sub f' Subtype.val_injective
  obtain ⟨q, ql, qr⟩ := ArtinAllFieldsProofs.ChartTensorSplitting.split (N := N) (η := η) f f'
    (fun j => (Classical.em (j ∈ Set.range f)).imp_right fun n => ⟨⟨j, n⟩, rfl⟩)
    (fun k k' e => k'.2 ⟨k, h.inj e⟩) h.valid (h.chartT_mk odd) (h₁.chartT_mk odd) (h₂.chartT_mk odd)
  have hQ : (fun j => (g j).w) '' (Set.range f)ᶜ = Set.range fun k => ((g ∘ f') k).w :=
    (Set.image_eq_range _ _).trans rfl
  obtain ⟨e₂, he₂⟩ : ∃ e₂ : chart p N (g ∘ f') (η ∘ f') ≅ lat N R ((fun j => (g j).w) '' (Set.range f)ᶜ),
      ∀ k, Carries e₂.hom (chartT p N (g ∘ f') (η ∘ f') k) (latticeHecke N R _ (g (f' k)).w) := by
    rw [hQ]
    exact h₂.zero odd (funext fun k => z k.1 k.2)
  refine ⟨q ≪≫ whiskerLeftIso _ e₂, fun j i => ?_, fun j hj i => ?_⟩
  · simp only [Iso.trans_hom, whiskerLeftIso_hom, Category.assoc]
    rw [← Category.assoc, ql, Category.assoc, ← whisker_exchange]
  · simp only [Iso.trans_hom, whiskerLeftIso_hom, Category.assoc]
    rw [← Category.assoc, show chartT p N g η j i ≫ q.hom = q.hom ≫ (_ ◁ chartT p N (g ∘ f') (η ∘ f') ⟨j, hj⟩ i) from qr ⟨j, hj⟩ i,
      Category.assoc, ← MonoidalCategory.whiskerLeft_comp, he₂ ⟨j, hj⟩ i, MonoidalCategory.whiskerLeft_comp]
end IsChart

theorem chart_ps (N n : ℕ) : ∃ k : ℕ, ∀ (X : Side p K) (R ι : Type) [CommRing R] [IsSt p R] [Algebra ℤ_[p] R] [Fintype ι] (g : ι → Gen K) (η : ι → R[X]) I,
    Fintype.card ι ≤ n → IsChart p g η I → ∀ δ : Fin N → (Af K)ˣ →* Rˣ, (∀ i a, (δ i a : R) - 1 ∈ I) →
    (∀ j i, (δ i (g j).τ : R) = 1 + (η j).eval ((δ i (g j).ϖ : R) - 1)) →
    ∃ f : chartComplex p N g η (fun j => esym fun i => (δ i (g j).ϖ : R)) ⟶ one.obj (ps X (Set.range fun j => (g j).w) δ),
      IsIsogenyQuasiIsoUpToScalar (disc (fun j i => (δ i (g j).ϖ : R)) ^ k) f := by
  obtain ⟨k₁, h₁⟩ := ArtinAllFieldsProofs.ChartPrincipalSeriesMap.pi_surj (p := p) (K := K) N n
  obtain ⟨k₂, h₂⟩ := ArtinAllFieldsProofs.ChartPrincipalSeriesMap.pi_inj (p := p) (K := K) N n
  obtain ⟨k₃, h₃⟩ := ArtinAllFieldsProofs.ChartPrincipalSeriesMap.kill (p := p) (K := K) N n
  refine ⟨k₁ + k₂ + k₃, ?_⟩
  intro X R ι _ _ _ _ g η I hn h δ hI hδ
  set d := disc (fun j i => (δ i (g j).ϖ : R))
  have hk := ArtinAllFieldsProofs.ChartPrincipalSeriesMap.pi_kill (p := p) (K := K) N n X R ι g η I hn h δ hI hδ
  have comm : ∀ a b, ArtinAllFieldsProofs.ChartPrincipalSeriesMap.chartKoszulOperator (p := p) (N := N) g η δ a ≫ ArtinAllFieldsProofs.ChartPrincipalSeriesMap.chartKoszulOperator (p := p) (N := N) g η δ b =
      ArtinAllFieldsProofs.ChartPrincipalSeriesMap.chartKoszulOperator (p := p) (N := N) g η δ b ≫ ArtinAllFieldsProofs.ChartPrincipalSeriesMap.chartKoszulOperator (p := p) (N := N) g η δ a := by
    intro a b
    simp only [ArtinAllFieldsProofs.ChartPrincipalSeriesMap.chartKoszulOperator, Preadditive.sub_comp, Preadditive.comp_sub, Linear.smul_comp, Linear.comp_smul,
      Category.id_comp, Category.comp_id, IsChart.comm (N := N) (η := η) h X.odd a.1 b.1 a.2 b.2]
    module
  have up : ∀ (k : ℕ) {y : chart p N g η} {s : Finset (ι × Fin N)}, k ≤ k₁ + k₂ + k₃ →
      d ^ k • y ∈ ArtinAllFieldsProofs.ChartPrincipalSeriesMap.S (ArtinAllFieldsProofs.ChartPrincipalSeriesMap.chartKoszulOperator (p := p) (N := N) g η δ) s → d ^ (k₁ + k₂ + k₃) • y ∈ ArtinAllFieldsProofs.ChartPrincipalSeriesMap.S (ArtinAllFieldsProofs.ChartPrincipalSeriesMap.chartKoszulOperator (p := p) (N := N) g η δ) s := by
    intro k y s hk' hy
    rw [← Nat.sub_add_cancel hk', pow_add, mul_smul]
    exact Submodule.smul_mem _ _ hy
  exact ArtinAllFieldsProofs.ChartPrincipalSeriesMap.koszul_of_module_exists_quasiIsogeny_of_annihilates (ArtinAllFieldsProofs.ChartPrincipalSeriesMap.chartKoszulOperator (p := p) (N := N) g η δ) comm (ArtinAllFieldsProofs.ChartPrincipalSeriesMap.piMap X g η δ) hk.2 (d ^ (k₁ + k₂ + k₃))
    (fun l hl hl' i hi => by
      rw [pow_add]
      exact (h₃ X R ι g η I hn h δ hI hδ l hl hl' i hi).mul (d ^ (k₁ + k₂)))
    (fun y hy => up k₂ (by omega) (h₂ X R ι g η I hn h δ hI hδ y hy))
    (fun w => by
      obtain ⟨y, hy⟩ := h₁ X R ι g η I hn h δ hI hδ w
      refine ⟨d ^ (k₂ + k₃) • y, ?_⟩
      rw [map_smul, ← hy, smul_smul, ← pow_add]
      congr 2; omega)

end ArtinAllFields.EF.Sh
