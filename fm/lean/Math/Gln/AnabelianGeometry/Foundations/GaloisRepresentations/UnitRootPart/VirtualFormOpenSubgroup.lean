import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.FunctionFieldLanglands.CharacterPowers
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.FiniteExtension.EigenvaluesOfPowers
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.FiniteExtension.FixedField
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.FiniteExtension.FunctionField
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.FiniteExtension.DecompositionGroup
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.FiniteExtension.Transport
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.FiniteExtension.FrobeniusPower
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.LevelTransport.Continuity
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.MobiusKummerClass.PlacesAboveFinite

noncomputable section

namespace PadicSections
namespace G
namespace FunctionFieldLanglands

open HR ResiduePowerAction InertiaFrobeniusResidue DecompositionGroupPowerMap ClosureIsoValuationTransport MatrixPowerEigenvalues FrobeniusPowerCharpolyReduction

open Polynomial in
private theorem card_deg {R : Type} [CommRing R] [Nontrivial R] (A : Multiset R) :
    (A.map fun a => X - C a).prod.natDegree = A.card := by
  rw [natDegree_multiset_prod_of_monic]
  · simp [Multiset.map_map]
  · intro f hf
    obtain ⟨a, -, rfl⟩ := Multiset.mem_map.1 hf
    exact monic_X_sub_C a

open Polynomial in
private theorem clause (hC : CharpolyFactorPow) (PP : ValuationSubring Qb) (p c : ℕ)
    [DecidablePred fun b : Qb => PP.valuation b = 1]
    (hp : PP.valuation (p : Qb) < 1) (hc : 1 ≤ c) {m m' : ℕ}
    (V : Matrix (Fin (m + m')) (Fin (m + m')) (PP ⧸ Ideal.span {((p : PP) ^ c)}))
    (V₂ : Matrix (Fin m') (Fin m') (PP ⧸ Ideal.span {((p : PP) ^ c)})) (B : Multiset Qb)
    (hV : V.charpoly = ((B.filter fun b => PP.valuation b = 1).map
      fun b => X - C (reduceModPrimePow₃ PP p c b)).prod * V₂.charpoly) {k : ℕ} (hk : 1 ≤ k) :
    (V ^ k).charpoly = (((B.map (· ^ k)).filter fun a => PP.valuation a = 1).map
      fun a => X - C (reduceModPrimePow₃ PP p c a)).prod * (V₂ ^ k).charpoly := by
  have := RootsOfUnityModPrimePower.nontriv PP p c hp hc
  have hV' : V.charpoly = (((B.filter fun b => PP.valuation b = 1).map (reduceModPrimePow₃ PP p c)).map
      fun b => X - C b).prod * V₂.charpoly := by rw [hV, Multiset.map_map]; rfl
  have hcard : ((B.filter fun b => PP.valuation b = 1).map (reduceModPrimePow₃ PP p c)).card = m := by
    have h := congrArg natDegree hV'
    rw [(monic_multiset_prod_of_monic _ _ fun a _ => monic_X_sub_C a).natDegree_mul
      V₂.charpoly_monic, card_deg, Matrix.charpoly_natDegree_eq_dim,
      Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin, Fintype.card_fin] at h
    omega
  rw [hC _ m m' k V V₂ _ hcard hV', Multiset.map_map, Multiset.filter_map,
    Multiset.map_map]
  have hf : (B.filter ((fun a => PP.valuation a = 1) ∘ fun b => b ^ k)) =
      B.filter fun b => PP.valuation b = 1 :=
    Multiset.filter_congr fun b _ => val_pow_eq_one PP (k := k) hk
  rw [hf]
  congr 2
  apply Multiset.map_congr rfl
  intro b hb
  have hb1 := (Multiset.mem_filter.1 hb).2
  have hbP : b ∈ PP := by rw [← PP.valuation_le_one_iff, hb1]
  simp only [Function.comp_apply]
  rw [reductionModPow_pow PP p c hbP]

theorem characterPowerOfUnitRoot_holds : CharacterPowerOfUnitRoot := by
  intro hC hUR l p _ hp hlp N _ _ _ _ _ ι PP hPP ka K _ _ _ _ _ hK H hHo n W hWc hWi S hS hSin hS0
  obtain ⟨M, hMfd, hMH⟩ := OpenSubgroupFixedField₃.exists_fixingSubgroup_eq_of_isOpen₂ H hHo
  obtain ⟨ka', _, _, _, _, hfun⟩ := FiniteExtensionFunctionField.funField p ka K hK M hMfd
  haveI : CharP M p := charP_of_injective_algebraMap (algebraMap ka' M).injective p
  obtain ⟨φ, hφ, Φ, hΦc, hΦc', hΦ⟩ := galois_group_transport K M M (RingEquiv.refl M)
  set Ψ : HE.GK M ≃* H := Φ.trans (MulEquiv.subgroupCongr hMH) with hΨ
  have hΨc : Continuous Ψ := by
    refine continuous_induced_rng.2 ?_
    exact (continuous_subtype_val.comp hΦc : Continuous fun σ => ((Φ σ : _) : HE.GK K))
  have hΨc' : Continuous Ψ.symm := hΦc'.comp (continuous_induced_rng.2 continuous_subtype_val)
  have hΨΦ : ∀ σ, ((Ψ σ : H) : HE.GK K) = (Φ σ : HE.GK K) := fun σ => rfl
  let W' : HE.GK M →* Matrix.GeneralLinearGroup (Fin n) N := W.comp Ψ.toMonoidHom
  have hW' : ∀ σ, W' σ = W (Ψ σ) := fun _ => rfl
  set SH : Set (ValuationSubring M) := {u | u.comap (algebraMap K M) ∈ S} with hSHdef
  have hSH : SH.Finite := finite_places_above K M hMfd S hS
  have hbel := below_tr M φ hφ
  have hact : ∀ (σ : HE.GK M) (s : ValuationSubring (HE.Cl K)) (e : ℕ),
      Acts σ (s.comap φ.toRingHom) e ↔ Acts (Φ σ : HE.GK K) s e :=
    fun σ s e => acts_tr φ σ (Φ σ) (hΦ σ) s e
  have hsym : ∀ g : H, ((Φ (Ψ.symm g)) : HE.GK K) = g := fun g => by
    rw [← hΨΦ, MulEquiv.apply_symm_apply]
  have hinH : ∀ s' : ValuationSubring (HE.Cl M), s' ≠ ⊤ → HE.below s' ∉ SH → ∀ σ,
      HE.InertAt σ s' → W' σ = 1 := by
    intro s' hs' hbs σ hσ
    have hss := comap_symm φ s'
    rw [hW']
    refine hSin (s'.comap φ.symm.toRingHom) (ne_top_tr φ.symm s' hs') ?_ (Ψ σ) ?_
    · intro hb
      apply hbs
      show (HE.below s').comap (algebraMap K M) ∈ S
      rw [← hss, hbel]; exact hb
    · rw [inert_iff, hΨΦ, ← hact, hss, ← inert_iff]; exact hσ
  have hbelS : ∀ s : ValuationSubring (HE.Cl K), HE.below s ∉ S →
      HE.below (s.comap φ.toRingHom) ∉ SH := by
    intro s hb h; apply hb; rw [← hbel s]; exact h
  have hdec : ∀ (s : ValuationSubring (HE.Cl K)) (g : H) (d : ℕ), HE.Fr p (g : HE.GK K) s d →
      ∃ (F j : HE.GK M) (d₀ k : ℕ), HE.FrobAt F (s.comap φ.toRingHom) ∧
        HE.InertAt j (s.comap φ.toRingHom) ∧ HE.DegIs p (s.comap φ.toRingHom) d₀ ∧ 1 ≤ k ∧
        d = d₀ * k ∧ Ψ.symm g = j⁻¹ * F ^ k := by
    intro s g d hFr
    obtain ⟨hd, hA⟩ := (fr_iff p _ s d).1 hFr
    exact decomp p hp (Ψ.symm g) _ d hd ((hact _ s _).2 (by rw [hsym]; exact hA))
  have hWpow : ∀ (g : H) (F j : HE.GK M) (k : ℕ), Ψ.symm g = j⁻¹ * F ^ k → W' j = 1 →
      W g = W' F ^ k := by
    intro g F j k he hj
    have e1 : g = Ψ (Ψ.symm g) := (MulEquiv.apply_symm_apply Ψ g).symm
    rw [e1, ← hW', he, map_mul, map_inv, hj, inv_one, one_mul, map_pow]
  have hWpowi : ∀ (g : H) (F j : HE.GK M) (k : ℕ), Ψ.symm g = j⁻¹ * F ^ k → W' j = 1 →
      W g⁻¹ = W' F⁻¹ ^ k := by
    intro g F j k he hj
    have e1 : g⁻¹ = Ψ ((Ψ.symm g)⁻¹) := by rw [map_inv, MulEquiv.apply_symm_apply]
    have e2 : (Ψ.symm g)⁻¹ = F⁻¹ ^ k * j := by rw [he]; group
    rw [e1, e2, ← hW', map_mul, hj, mul_one, map_pow]
  obtain ⟨s₀, hs₀, hbs₀, g₀, d₀, hFr₀, A₀, hA₀⟩ := hS0
  obtain ⟨F₀, j₀, e₀, k₀, hF₀, hj₀, -, hk₀, -, he₀⟩ := hdec s₀ g₀ d₀ hFr₀
  have hs₀' : s₀.comap φ.toRingHom ≠ ⊤ := ne_top_tr φ s₀ hs₀
  have hbs₀' := hbelS s₀ hbs₀
  have hWj₀ := hinH _ hs₀' hbs₀' j₀ hj₀
  have hA₀' : EigIs ι ((W' F₀ : Matrix (Fin n) (Fin n) N) ^ k₀) A₀ := by
    rw [← Units.val_pow_eq_pow_val, ← hWpow g₀ F₀ j₀ k₀ he₀ hWj₀]; exact hA₀
  obtain ⟨B₀, hB₀, -⟩ := eig_pow_back ι (by omega) hA₀'
  have hW'c : ∀ i j, Continuous fun σ : HE.GK M => (W' σ : Matrix (Fin n) (Fin n) N) i j :=
    fun i j => (hWc i j).comp hΨc
  have hW'i : ∀ σ i j, IsIntegralOverPadicInt l ((W' σ : Matrix (Fin n) (Fin n) N) i j) := fun σ i j => hWi _ i j
  obtain ⟨hP1, S'H, m, Ne, hS'H, hNe, hP2⟩ := hUR l p hp hlp N ι PP hPP ka' M hfun n W' hW'c hW'i
    SH hSH hinH ⟨_, hs₀', hbs₀', F₀, hF₀, B₀, hB₀⟩
  set S'K : Set (ValuationSubring K) := S ∪ (fun u => u.comap (algebraMap K M)) '' S'H with hS'Kdef
  have hS'K : S'K.Finite := hS.union (hS'H.image _)
  have hbelS' : ∀ s : ValuationSubring (HE.Cl K), HE.below s ∉ S'K →
      HE.below (s.comap φ.toRingHom) ∉ S'H := by
    intro s hb h; apply hb; right; exact ⟨_, h, hbel s⟩
  have hbelS'' : ∀ s : ValuationSubring (HE.Cl K), HE.below s ∉ S'K → HE.below s ∉ S :=
    fun s hb h => hb (Or.inl h)
  refine ⟨?_, S'K, m, Ne, hS'K, hNe, fun c hc => ?_⟩
  · intro s hs hbs g d hFr
    obtain ⟨F, j, e, k, hF, hj, -, hk, -, he⟩ := hdec s g d hFr
    have hs' := ne_top_tr φ s hs
    have hbs' := hbelS s hbs
    obtain ⟨B, hB⟩ := hP1 _ hs' hbs' F hF
    refine ⟨B.map (· ^ k), ?_⟩
    rw [hWpow g F j k he (hinH _ hs' hbs' j hj), Units.val_pow_eq_pow_val]
    exact eig_pow_fwd ι hB (by omega)
  · obtain ⟨NcH, m', UH, VH, hNo, hNn, hNU, hNi, hNF⟩ := hP2 c hc
    let eK : HE.GK M →* HE.GK K := H.subtype.comp Ψ.toMonoidHom
    have heK : ∀ σ, eK σ = (Ψ σ : HE.GK K) := fun _ => rfl
    refine ⟨NcH.map eK, m', UH.comp Ψ.symm.toMonoidHom, VH.comp Ψ.symm.toMonoidHom,
      ⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
    · rintro _ ⟨σ, _, rfl⟩; exact (Ψ σ).2
    · have h1 : IsOpen (Ψ.symm ⁻¹' (NcH : Set (HE.GK M))) := hNo.preimage hΨc'
      have h2 := hHo.isOpenMap_subtype_val _ h1
      convert h2 using 1
      ext x
      constructor
      · rintro ⟨σ, hσ, rfl⟩
        refine ⟨Ψ σ, ?_, rfl⟩
        show Ψ.symm (Ψ σ) ∈ NcH
        rw [MulEquiv.symm_apply_apply]; exact hσ
      · rintro ⟨y, hy, rfl⟩
        refine ⟨Ψ.symm y, hy, ?_⟩
        rw [heK, MulEquiv.apply_symm_apply]
    · rintro g hg _ ⟨σ, hσ, rfl⟩
      refine ⟨Ψ.symm ⟨g, hg⟩ * σ * (Ψ.symm ⟨g, hg⟩)⁻¹, hNn.conj_mem σ hσ _, ?_⟩
      rw [map_mul, map_mul, map_inv, heK (Ψ.symm _), MulEquiv.apply_symm_apply]
    · intro g hg
      obtain ⟨σ, hσ, hσe⟩ := hg
      have hgσ : g = Ψ σ := Subtype.ext hσe.symm
      show UH (Ψ.symm g) = 1 ∧ VH (Ψ.symm g) = 1
      rw [hgσ, MulEquiv.symm_apply_apply]; exact hNU σ hσ
    · intro s hs hbs g hg
      have hs' := ne_top_tr φ s hs
      have hbs' := hbelS' s hbs
      have hσ : HE.InertAt (Ψ.symm g) (s.comap φ.toRingHom) := by
        rw [inert_iff, hact, hsym, ← inert_iff]; exact hg
      refine ⟨Ψ.symm g, hNi _ hs' hbs' _ hσ, ?_⟩
      rw [heK, MulEquiv.apply_symm_apply]
    · intro s hs hbs g d hFr A hA
      obtain ⟨F, j, e₁, k, hF, hj, hdeg, hk, hde, hej⟩ := hdec s g d hFr
      have hs' := ne_top_tr φ s hs
      have hbs' := hbelS' s hbs
      have hbsS := hbelS s (hbelS'' s hbs)
      have hWj := hinH _ hs' hbsS j hj
      have hA' : EigIs ι ((W' F⁻¹ : Matrix (Fin n) (Fin n) N) ^ k) A := by
        rw [← Units.val_pow_eq_pow_val, ← hWpowi g F j k hej hWj]; exact hA
      obtain ⟨B, hB, hAB⟩ := eig_pow_back ι (by omega) hA'
      obtain ⟨hch, hbd⟩ := hNF _ hs' hbs' e₁ hdeg F hF B hB
      obtain ⟨hUj, hVj⟩ := hNU j (hNi _ hs' hbs' j hj)
      have hU : (UH.comp Ψ.symm.toMonoidHom) g⁻¹ = UH F⁻¹ ^ k := by
        show UH (Ψ.symm g⁻¹) = _
        rw [map_inv, hej, show (j⁻¹ * F ^ k)⁻¹ = F⁻¹ ^ k * j by group, map_mul, hUj, mul_one,
          map_pow]
      have hV : (VH.comp Ψ.symm.toMonoidHom) g⁻¹ = VH F⁻¹ ^ k := by
        show VH (Ψ.symm g⁻¹) = _
        rw [map_inv, hej, show (j⁻¹ * F ^ k)⁻¹ = F⁻¹ ^ k * j by group, map_mul, hVj, mul_one,
          map_pow]
      refine ⟨?_, ?_⟩
      · rw [hU, hV, Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val, hAB]
        exact clause hC PP p c hPP hc _ _ B hch hk
      · intro a ha hva
        rw [hAB] at ha
        obtain ⟨b, hb, rfl⟩ := Multiset.mem_map.1 ha
        have hvb : PP.valuation b ≠ 1 := fun h => hva ((val_pow_eq_one PP hk).2 h)
        rw [hde]
        exact bound_pow PP p (hbd b hb hvb)

end FunctionFieldLanglands
end G
end PadicSections
