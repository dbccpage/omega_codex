import Gln.Functoriality.SmallRank.AutomorphicForms.CMBaseChange.UnramifiedHeckeCharacters
import Gln.Functoriality.SmallRank.AutomorphicForms.CMBaseChange.Statement
import Gln.Functoriality.SmallRank.Parts.Part01
import Gln.Functoriality.SmallRank.AutomorphicForms.AutomorphicInduction.GenericClasses
open NumberField Polynomial
open scoped Classical Pointwise
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace CMBaseChange
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction AutomorphicTensorProduct
open LocalLanglandsCorrespondence (UnitaryHeckeCharacterOver)

theorem prod_map_sum_replicate₂ {I α M : Type} [Fintype I] [CommMonoid M] (m : I → ℕ) (c : I → α) (f : α → M) :
    ((∑ i, Multiset.replicate (m i) (c i)).map f).prod = ∏ i, f (c i) ^ m i := by
  rw [← Multiset.mapAddMonoidHom_apply, map_sum, Multiset.prod_sum]
  exact Finset.prod_congr rfl fun i _ => by simp

theorem sum_map_sum_nsmul_multiset {I : Type} [Fintype I] (m : I → ℕ) (t : I → Multiset ℂ) (F : ℂ → ℂ) :
    ((∑ i, m i • t i).map F).sum = ∑ i, (m i : ℂ) * ((t i).map F).sum := by
  rw [LocalLanglandsCorrespondence.ml.sum_map_finset_sum]
  exact Finset.sum_congr rfl fun i _ => by simp [Multiset.map_nsmul, Multiset.sum_nsmul]

theorem sum_toNat_smul_eq_cons_of_power_sums {I : Type} [Fintype I] (n : I → ℤ) (t : I → Multiset ℂ)
    (h : ∀ m : ℕ, ∑ i, (n i : ℂ) * ((t i).map (· ^ m)).sum = 1) :
    ∑ i, (n i).toNat • t i = 1 ::ₘ ∑ i, (-n i).toNat • t i := by
  refine AutomorphicRepresentationsGL.psum_inj fun m => ?_
  rw [Multiset.map_cons, Multiset.sum_cons, sum_map_sum_nsmul_multiset, sum_map_sum_nsmul_multiset, one_pow, ← h m, ← sub_eq_iff_eq_add, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← sub_mul]
  congr 1
  exact_mod_cast Int.toNat_sub_toNat_neg (n i)

theorem eulerPolynomial_sum_nsmul {I : Type} [Fintype I] (m : I → ℕ) (t : I → Multiset ℂ) :
    eulerPolynomial₂ (∑ i, m i • t i) = ∏ i, eulerPolynomial₂ (t i) ^ m i := by
  rw [LocalLanglandsCorrespondence.ml.eulerPoly_finset_sum]
  exact Finset.prod_congr rfl fun i _ => by simp [eulerPolynomial₂, Multiset.map_nsmul, Multiset.prod_nsmul]

theorem exists_weil_neg_deg_eq (x : Pt) (m : ℕ) : ∃ g ∈ x.W, -deg x.k x.P g = m := by
  obtain ⟨h1, h2, -⟩ := WeilDeligneTheory.weil.phi x
  refine ⟨(⟨_, h1⟩ ^ m : x.W), Subtype.property _, ?_⟩
  have e := congrArg Multiplicative.toAdd (map_pow (LocalLanglandsCorrespondence.ml.weilDegreeHom₆ x) ⟨_, h1⟩ m)
  rw [toAdd_pow] at e
  change deg x.k x.P _ = m • deg x.k x.P (WeilDeligneTheory.Phi x.k x.P) at e
  rw [e, h2]; simp

theorem brauer_induction_heckeCharacters : BrG := by
  intro k L _ _ go un
  have hL := go.1
  let N := (Gal L).subgroupOf (Gal k)
  have : N.Normal := ⟨fun a ha g => go.2 g g.2 a ha⟩
  have := finiteIndex_gal_of_finiteDimensional L
  have : N.FiniteIndex := inferInstance
  have : Finite (Gal k ⧸ N) := Subgroup.finite_quotient_of_finiteIndex
  obtain ⟨I, hI, n, H, χ, hnil, hsum⟩ := brauer_induction_nilpotent (Gal k ⧸ N)
  let π := QuotientGroup.mk' N
  have hπ : Function.Surjective π := QuotientGroup.mk'_surjective N
  have k1 : ∀ g : Gal k, π g = 1 ↔ (g : G) ∈ Gal L := fun g => QuotientGroup.eq_one_iff (N := N) g
  choose E fd l1 l2 hE using fun i => _root_.ClassFieldsTheory.A.ex_E hL π k1 (H i)
  have nfE : ∀ i, NumberField (E i) := fun i => have := fd i; nf (E i)
  let p : ∀ i, Gal (E i) →* H i := fun i =>
    (π.comp (Subgroup.inclusion (Gal_anti (l1 i)))).codRestrict _ fun g => (hE i _).1 g.2
  let ψ : ∀ i, (Gal (E i)).subgroupOf (Gal k) →* ℂˣ := fun i =>
    (χ i).comp ((π.comp (Subgroup.subtype _)).codRestrict _ fun g => (hE i _).1 g.2)
  have pk : ∀ i (g : Gal (E i)), p i g = 1 ↔ (g : G) ∈ Gal L := fun i g =>
    Subtype.ext_iff.trans (k1 ⟨g, Gal_anti (l1 i) g.2⟩)
  have ps : ∀ i, Function.Surjective (p i) := fun i y => by
    obtain ⟨g, hg⟩ := hπ y
    exact ⟨⟨g, (hE i g).2 (hg ▸ y.2)⟩, Subtype.ext hg⟩
  have tr : ∀ i (g : Gal (E i)), (g : G) ∈ Gal L → ((χ i).comp (p i)) g = 1 := fun i g hg => by
    simp [(pk i g).2 hg]
  choose η uη cη aη using fun i => LocalLanglandsCorrespondence.virtualInductionSum_of_inputs.ex_h ((χ i).comp (p i)) (tr i)
  let c : I → UnitaryHeckeCharacterOver k := fun i => ⟨E i, l1 i, η i, uη i⟩
  have hU : ∀ i w, LocalCoefficients.BaseChangeRankOne.IsUnramifiedLocalChar ((c i).χ.loc w) := fun i w => hecke_unramified_of_inertia_le (cη i) (aη i) (tr i)
    (fun Q hQ g hg => un Q hQ ⟨hg.1, Gal_anti (l1 i) hg.2⟩) w
  have hIk : ∀ i (Q : Ideal Zb), Q.IsMaximal → LocalInertiaGroup k Q ≤ Gal (c i).K := fun i Q hQ =>
    (un Q hQ).trans (Gal_anti (l2 i))
  have hR : ∀ (P : Ideal Zb) (hP : P.IsMaximal) (g : G), g ∈ (PolarisedDeformation.pt k P hP).W → ∑ i, (n i : ℂ) * (c i).R P g = 1 := by
    intro P hP g hg
    have gk : g ∈ Gal k := (Subgroup.mem_inf.1 ((WeilDeligneTheory.weil.le (PolarisedDeformation.pt k P hP)).2 hg)).2
    refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) (hsum (π ⟨g, gk⟩))
    rw [LocalLanglandsCorrespondence.virtualInductionSum_of_inputs.R_eq_indChar (c i) (cη i) (aη i) (ψ i) (fun _ _ => rfl) hP hg gk]
    exact congrArg _ (SymmetricPowerDeduction.GlobalParameters₂.indChar_comap π hπ (H i) _ (fun g => hE i g) (χ i) (ψ i) (fun _ _ => rfl) ⟨g, gk⟩)
  refine ⟨∑ i, Multiset.replicate (n i).toNat (c i), ∑ i, Multiset.replicate (-n i).toNat (c i), ?_, ?_⟩
  · intro c' hc'
    obtain ⟨i, rfl⟩ : ∃ i, c' = c i := by
      rcases Multiset.mem_add.1 hc' with h | h <;>
      · obtain ⟨i, -, hi⟩ := Multiset.mem_sum.1 h
        exact ⟨i, Multiset.eq_of_mem_replicate hi⟩
    refine ⟨l2 i, fun E' a b => ?_, fun w => ?_⟩
    · have := hnil i
      have := fd i
      exact chain_of_nilpotent_galois_group (l2 i) (p i) (ps i) (pk i) E' a b
    · obtain ⟨z, hz⟩ := BaseChangeAndInduction.Ai.unr_nu (hU i w)
      refine ⟨z, hz, ?_⟩
      rw [satake_heckeCharIsobaric, PolarisedDeformation.quotientKrullDim.satake_heckeChar_eq_singleton _ (hU i w), show (((c i).χ.loc w (SymplecticTransfer.unif w) : ℂˣ) : ℂ) = _ from BaseChangeAndInduction.Ai.character_unif_eq_qv_cpow_neg hz]
  · intro v
    suffices key : ∀ (P : Ideal Zb) (hP : P.IsMaximal),
        ((∑ i, Multiset.replicate (n i).toNat (c i)).map fun c => inducedEulerFactor c.le (heckeCharIsobaric c.χ) (PolarisedDeformation.pt k P hP).v).prod =
        (1 - X) * ((∑ i, Multiset.replicate (-n i).toNat (c i)).map fun c => inducedEulerFactor c.le (heckeCharIsobaric c.χ) (PolarisedDeformation.pt k P hP).v).prod by
      have e0 : (PolarisedDeformation.pt k (ptV k v).P (ptV k v).max).v = v := IsDedekindDomain.HeightOneSpectrum.ext (ptV k v).ov
      have := key _ (ptV k v).max
      rwa [e0] at this
    intro P hP
    choose t t0 te tr' using fun i => exists_eulerPolynomial_eq_inducedEulerFactor (c i) (hU i) (hIk i) P hP
    have id := sum_toNat_smul_eq_cons_of_power_sums n t fun m => by
      obtain ⟨g, hg, e⟩ := exists_weil_neg_deg_eq (PolarisedDeformation.pt k P hP) m
      rw [← hR P hP g hg]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [tr' i g hg]
      have e' : -deg k P g = m := e
      simp only [e', zpow_natCast]
    have := congrArg eulerPolynomial₂ id
    rw [eulerPolynomial_sum_nsmul] at this
    rw [prod_map_sum_replicate₂, prod_map_sum_replicate₂]
    simp only [← te]
    rw [this]
    have e1 : eulerPolynomial₂ (1 ::ₘ ∑ i, (-n i).toNat • t i) = (1 - X) * eulerPolynomial₂ (∑ i, (-n i).toNat • t i) := by simp [eulerPolynomial₂]
    rw [e1, eulerPolynomial_sum_nsmul]

theorem brG (_ : F1) : BrG := brauer_induction_heckeCharacters
end CMBaseChange
