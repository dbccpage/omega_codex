import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.ConstantCusps.TowerMatchGenusZero
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.LiftingAutomorphisms.Main
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.CompositeValuation.Conjugation
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.CompositeValuation.PullbackOverPoint
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.FrobeniusCharacters.Evaluation

noncomputable section

namespace PadicSections
namespace G
namespace HR

open B Polynomial IsDedekindDomain RatFuncValuations RatFuncFinitePlaces RatFuncPlaceDegree RatFuncGenusZero
open Pointwise

section Over

variable {k' : Type} [Field k'] {l n : ℕ} {a : Fin n → Option k'}

theorem comap_over_fixed_cusp (ph : MarkedLineTower l a ≃+* MarkedLineTower l a) (gt : k' ≃+* k') (hT : FixesLineCoordinate l a ph)
    (hc : ∀ c, ph (cM l a c) = cM l a (gt c)) (i : Fin n) (hfix : Option.map gt (a i) = a i)
    (W : ValuationSubring (MarkedLineTower l a)) (hW : twOverSet k' (RatFunc k') {V | OverPt (a i) V} _ W) :
    twOverSet k' (RatFunc k') {V | OverPt (a i) V} _ (W.comap ph.toRingHom) := by
  obtain ⟨V, hi, hV⟩ := hW
  have hmem : ∀ h : RatFunc k', h ∈ V.1 ↔ algebraMap _ (MarkedLineTower l a) h ∈ W := by
    intro h; rw [← hV]; rfl
  set V' := (W.comap ph.toRingHom).comap (algebraMap (RatFunc k') (MarkedLineTower l a))
  have hmem' : ∀ h : RatFunc k', h ∈ V' ↔ ph (algebraMap _ (MarkedLineTower l a) h) ∈ W := fun h => Iff.rfl
  have hconst : ∀ c : k', algebraMap k' (RatFunc k') c ∈ V' := by
    intro c; rw [hmem']; exact (hmem _).1 (V.2.1 (gt c)) |> fun h => by
      rw [show ph (algebraMap _ (MarkedLineTower l a) (algebraMap k' (RatFunc k') c)) = cM l a (gt c) from hc c]; exact h
  have htop : V' ≠ ⊤ := by
    intro htop
    apply V.2.2
    rw [eq_top_iff]
    intro h _
    have hT' : FixesLineCoordinate l a ph.symm := by
      unfold FixesLineCoordinate at hT ⊢; conv_lhs => rw [← hT]
      simp
    have hc' : ∀ c, ph.symm (cM l a c) = cM l a (gt.symm c) := by
      intro c; apply ph.injective; rw [hc]; simp
    obtain ⟨h', hh'⟩ := exists_aut_algebraMap_ratFunc_eq ph.symm gt.symm hT' hc' h
    have : h' ∈ V' := htop ▸ ValuationSubring.mem_top h'
    rw [hmem', ← hh', RingEquiv.apply_symm_apply] at this
    exact (hmem h).2 this
  refine ⟨⟨V', hconst, htop⟩, ?_, rfl⟩
  have hX : ph (algebraMap _ (MarkedLineTower l a) RatFunc.X) = algebraMap _ (MarkedLineTower l a) RatFunc.X := hT
  show OverPt (a i) _
  have hi' : OverPt (a i) V := hi
  unfold OverPt at hi' ⊢
  cases hai : a i with
  | none =>
    rw [hai] at hi'
    show 1 < V'.valuation RatFunc.X
    rw [one_lt_valuation_iff_notMem₂, hmem', hX, ← hmem, ← one_lt_valuation_iff_notMem₂]; exact hi'
  | some c =>
    rw [hai] at hi'
    have hgc : gt c = c := by rw [hai] at hfix; simpa using hfix
    have hne : RatFunc.X - algebraMap k' (RatFunc k') c ≠ 0 := by
      intro h0
      have : algebraMap (Polynomial k') (RatFunc k') (Polynomial.X - Polynomial.C c) = 0 := by
        simpa [RatFunc.algebraMap_X, RatFunc.algebraMap_C] using h0
      exact Polynomial.X_sub_C_ne_zero c ((map_eq_zero_iff _ (IsFractionRing.injective _ _)).1 this)
    have hph : ph (algebraMap _ (MarkedLineTower l a) (RatFunc.X - algebraMap k' (RatFunc k') c)) =
        algebraMap _ (MarkedLineTower l a) (RatFunc.X - algebraMap k' (RatFunc k') c) := by
      rw [map_sub, map_sub, hX, show ph (algebraMap _ (MarkedLineTower l a) (algebraMap k' (RatFunc k') c)) = cM l a (gt c)
        from hc c, hgc]; rfl
    have hph' : ph (algebraMap _ (MarkedLineTower l a) (RatFunc.X - algebraMap k' (RatFunc k') c)⁻¹) =
        algebraMap _ (MarkedLineTower l a) (RatFunc.X - algebraMap k' (RatFunc k') c)⁻¹ := by
      rw [map_inv₀, map_inv₀, hph]
    show V'.valuation _ < 1
    rw [valuation_lt_one_iff_mem_and_inv_notMem₇ _ hne, hmem', hmem', hph, hph', ← hmem, ← hmem, ← valuation_lt_one_iff_mem_and_inv_notMem₇ _ hne]
    exact hi'

theorem exists_conj_eq_conj_of_stabilizer_class {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E] {F : Subgroup E}
    (al : MarkedLineGaloisGroup l a ≃ₜ* F) (ψ : MarkedLineTower l a ≃+* MarkedLineTower l a)
    (hinv : ∀ x : RatFunc k', ∃ y : RatFunc k', ψ.symm (algebraMap _ _ x) = algebraMap _ _ y)
    (e : E) (hR : Rel F l a ψ al e)
    (W W₂ : towerPlace k' (RatFunc k') (AlgebraicClosure (RatFunc k')) l (ptS a))
    (hW₂ : ∀ x, x ∈ W₂.1 ↔ ψ.symm x ∈ W.1) (Z : Subgroup F) (fi y : F)
    (h1 : (twStab W).map al.toMulEquiv.toMonoidHom = MulAut.conj fi • Z)
    (h2 : (twStab W₂).map al.toMulEquiv.toMonoidHom = MulAut.conj y • Z) :
    ∀ z ∈ Z, ∃ z' ∈ Z, e * ((fi * z * fi⁻¹ : F) : E) * e⁻¹ = ((y * z' * y⁻¹ : F) : E) := by
  intro z hz
  have hm : fi * z * fi⁻¹ ∈ (twStab W).map al.toMulEquiv.toMonoidHom := by
    rw [h1, Subgroup.mem_smul_pointwise_iff_exists]
    exact ⟨z, hz, rfl⟩
  obtain ⟨σ, hσ, hσe⟩ := hm
  set σ' := deckConj₂ ψ hinv σ with hσ'
  have hst : σ' ∈ twStab W₂ := by
    intro x
    rw [hW₂, hW₂]
    have : ψ.symm (σ' x) = σ (ψ.symm x) := by
      show ψ.symm (ψ (σ (ψ.symm x))) = _
      rw [RingEquiv.symm_apply_apply]
    rw [this]
    exact hσ _
  have hr := hR σ σ' (deckConj₂_conj ψ hinv σ)
  have hm2 : al σ' ∈ MulAut.conj y • Z := by rw [← h2]; exact ⟨σ', hst, rfl⟩
  rw [Subgroup.mem_smul_pointwise_iff_exists] at hm2
  obtain ⟨z', hz', hz'e⟩ := hm2
  refine ⟨z', hz', ?_⟩
  have hσe' : (al σ : E) = ((fi * z * fi⁻¹ : F) : E) := by
    rw [← hσe]; rfl
  rw [← hσe', ← hr, ← hz'e]
  rfl

end Over

theorem exists_image_conj_eq_image_conj {E : Type} [Group E] {F : Subgroup E} (hN : F.Normal) (Z : Set F) (w e : E)
    (fi y : F) (hf0 : e⁻¹ * w ∈ F)
    (inc1 : ∀ z ∈ Z, ∃ z' ∈ Z, e⁻¹ * ((fi * z * fi⁻¹ : F) : E) * e⁻¹⁻¹ = ((y * z' * y⁻¹ : F) : E))
    (inc2 : ∀ z ∈ Z, ∃ z' ∈ Z, e * ((y * z * y⁻¹ : F) : E) * e⁻¹ = ((fi * z' * fi⁻¹ : F) : E)) :
    ∃ f : F, (fun z : F => w * (z : E) * w⁻¹) '' Z = (fun z : F => (f : E) * z * (f : E)⁻¹) '' Z := by
  set cc : E := e * (e⁻¹ * w) * (y : E)⁻¹ * e⁻¹ with hcc
  have hccF : cc ∈ F := by
    have := hN.conj_mem _ (F.mul_mem hf0 (F.inv_mem y.2)) e
    rw [hcc]; simpa [mul_assoc] using this
  refine ⟨⟨cc * fi, F.mul_mem hccF fi.2⟩, ?_⟩
  ext x
  simp only [Set.mem_image]
  constructor
  · rintro ⟨z, hz, rfl⟩
    obtain ⟨z', hz', hz'e⟩ := inc2 z hz
    refine ⟨z', hz', ?_⟩
    simp only [Subgroup.coe_mul, Subgroup.coe_inv] at hz'e ⊢
    have key : w * (z : E) * w⁻¹ = cc * (e * ((y : E) * z * (y : E)⁻¹) * e⁻¹) * cc⁻¹ := by
      rw [hcc]; group
    rw [key, hz'e]
    group
  · rintro ⟨z, hz, rfl⟩
    obtain ⟨z', hz', hz'e⟩ := inc1 z hz
    refine ⟨z', hz', ?_⟩
    simp only [Subgroup.coe_mul, Subgroup.coe_inv, inv_inv] at hz'e ⊢
    have key : (fi : E) * z * (fi : E)⁻¹ = e * ((y : E) * z' * (y : E)⁻¹) * e⁻¹ := by
      rw [← hz'e]; group
    have key2 : cc * fi * (z : E) * (cc * fi)⁻¹ = cc * ((fi : E) * z * (fi : E)⁻¹) * cc⁻¹ := by group
    rw [key2, key, hcc]
    group

set_option maxHeartbeats 1000000 in
theorem conj_preserves_cuspGroup_class : ConjugationKeepsInertiaClasses := by
  intro p l n ka K _ _ _ _ _ E _ _ _ _ _ _ π c S PL hy D aU t i0 al hDP hR hLB hK w i
  obtain ⟨hp, hl, hpl, -, -, -, -, -, -, -, -, -⟩ := hy
  have : CharP K p := charP_of_injective_algebraMap (algebraMap ka K).injective p
  have : CharP (HE.Cl K) p := charP_of_injective_algebraMap (algebraMap K (HE.Cl K)).injective p
  have : CharP D.Om p := HE.charP_of_evaluation (D := D) hp hR.1 hR.2.2.1
  have : CharP (AlgebraicClosure D.Om) p :=
    charP_of_injective_algebraMap (algebraMap D.Om (AlgebraicClosure D.Om)).injective p
  have hl0 : (l : AlgebraicClosure D.Om) ≠ 0 := by
    rw [Ne, CharP.cast_eq_zero_iff (AlgebraicClosure D.Om) p]
    intro hd
    rcases (Nat.dvd_prime hl).1 hd with h | h
    · exact hp.one_lt.ne' h
    · exact hpl h
  have hB : twBase (AlgebraicClosure D.Om) (RatFunc (AlgebraicClosure D.Om))
      (AlgebraicClosure (RatFunc (AlgebraicClosure D.Om))) l :=
    ⟨inferInstance, RatFuncLinearPrimes.isFunField, inferInstance, inferInstance, hl, hl0⟩
  have hN : π.ker.Normal := π.normal_ker
  let gO : D.Om ≃+* D.Om := MulSemiringAction.toRingEquiv (HE.GK K) D.Om (π w)
  let gt : AlgebraicClosure D.Om ≃+* AlgebraicClosure D.Om :=
    IsAlgClosure.equivOfEquiv (AlgebraicClosure D.Om) (AlgebraicClosure D.Om) gO
  have hgt : ∀ x : D.Om, gt (algebraMap D.Om _ x) = algebraMap D.Om _ (π w • x) := fun x =>
    IsAlgClosure.equivOfEquiv_algebraMap (AlgebraicClosure D.Om) (AlgebraicClosure D.Om) gO x
  have hfix : ∀ j, Option.map gt (aStar n t j) = aStar n t j := by
    intro j
    have h := hLB.2.2.1 (π w) j
    show Option.map gt (Option.map (algebraMap D.Om (AlgebraicClosure D.Om)) (t j)) =
      Option.map (algebraMap D.Om (AlgebraicClosure D.Om)) (t j)
    cases htj : t j with
    | none => rfl
    | some x =>
      rw [htj] at h
      simp only [Option.map_some, Option.some.injEq] at h ⊢
      rw [hgt, h]
  obtain ⟨gh, hT, hcg⟩ := constantAutLiftsToTower_holds (AlgebraicClosure D.Om) l n (aStar n t) gt hfix
  obtain ⟨e, he, hRel⟩ := hLB.2.2.2.2.2.2 (π w) gh hT (fun y => ⟨gt y, hcg y⟩)
    (fun x => by rw [hcg, hgt])
  have hT' : FixesLineCoordinate l (aStar n t) gh.symm := by
    unfold FixesLineCoordinate at hT ⊢; conv_lhs => rw [← hT]
    simp
  have hc' : ∀ c, gh.symm (cM l (aStar n t) c) = cM l (aStar n t) (gt.symm c) := by
    intro c; apply gh.injective; rw [hcg]; simp
  have hinvA := exists_aut_algebraMap_ratFunc_eq gh.symm gt.symm hT' hc'
  have hinvB : ∀ x : RatFunc (AlgebraicClosure D.Om), ∃ y : RatFunc (AlgebraicClosure D.Om),
      gh.symm.symm (algebraMap _ (MarkedLineTower l (aStar n t)) x) = algebraMap _ (MarkedLineTower l (aStar n t)) y := by
    intro x
    obtain ⟨y, hy⟩ := exists_aut_algebraMap_ratFunc_eq gh gt hT hcg x
    exact ⟨y, by rw [RingEquiv.symm_symm]; exact hy⟩
  have hRel' : Rel π.ker l (aStar n t) gh.symm al e⁻¹ := by
    intro σ σ' h
    have h2 : twIsConj gh σ' σ := by
      intro x
      have := h (gh.symm x)
      rw [RingEquiv.symm_symm, RingEquiv.apply_symm_apply] at this
      rw [this, RingEquiv.apply_symm_apply]
    rw [hRel σ' σ h2]
    group
  obtain ⟨W, hW, fi, hWi⟩ := hLB.2.2.2.2.2.1 i
  let W₂ : towerPlace (AlgebraicClosure D.Om) (RatFunc (AlgebraicClosure D.Om))
      (AlgebraicClosure (RatFunc (AlgebraicClosure D.Om))) l (ptS (aStar n t)) :=
    ⟨W.1.comap gh.toRingHom, fun h => W.2.1 (by
        rw [eq_top_iff]
        intro y _
        have : gh.symm y ∈ W.1.comap gh.toRingHom := by rw [h]; trivial
        rw [ValuationSubring.mem_comap] at this
        simpa using this),
      fun c => by
        rw [ValuationSubring.mem_comap]
        show gh (cM l (aStar n t) c) ∈ W.1
        rw [hcg]; exact W.2.2 _⟩
  have hW₂o := comap_over_fixed_cusp gh gt hT hcg i (hfix i) W.1 hW
  have hb : W₂.1.comap (algebraMap _ _) = W.1.comap (algebraMap _ _) :=
    (comap_eq_pointToPlace_of_over hW₂o).trans (comap_eq_pointToPlace_of_over hW).symm
  obtain ⟨y, hy⟩ := exists_map_twStab_eq_conj_smul hB al _ hWi hb
  have inc1 := exists_conj_eq_conj_of_stabilizer_class al gh.symm hinvB e⁻¹ hRel' W W₂
    (fun x => by
      show gh x ∈ W.1 ↔ gh.symm.symm x ∈ W.1
      rw [RingEquiv.symm_symm]) _ fi y hWi hy
  have inc2 := exists_conj_eq_conj_of_stabilizer_class al gh hinvA e hRel W₂ W
    (fun x => by
      show x ∈ W.1 ↔ gh (gh.symm x) ∈ W.1
      rw [RingEquiv.apply_symm_apply]) _ y fi hy hWi
  have hf0 : e⁻¹ * w ∈ π.ker := by
    rw [MonoidHom.mem_ker, map_mul, map_inv, he, inv_mul_cancel]
  exact exists_image_conj_eq_image_conj hN _ w e fi y hf0 inc1 inc2

end HR
end G
end PadicSections
