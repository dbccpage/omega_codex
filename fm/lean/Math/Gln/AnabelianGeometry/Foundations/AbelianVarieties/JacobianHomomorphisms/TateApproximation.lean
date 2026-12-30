import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.Models.DivisorStatements
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.JacobianHomomorphisms.TateApproximationStatement
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.JacobianHomomorphisms.CorrespondenceStatement
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.Homomorphisms.Basic

noncomputable section

open Classical

namespace PadicSections.G.TateMatrixClassEquality

open PadicSections.G.ThetaVarieties PadicSections.G.Mv Matrix

theorem clEq (hB1 : B1) {p : ℕ} {k Ω F' : Type} [Field k] [Field Ω] [Algebra k Ω] [Field F'] [Algebra k F']
    (hp : p.Prime) (hU : IsUniversalDomain p k k Ω) (M' : CurveModelData k Ω F') (hM' : M'.ok) (T' : ThetaVarietyData k Ω) (Φ' : M'.C.Frm)
    (d' : M'.C.Dv → Ω) (η' : ↥(B.DegreeZeroDivisors Ω M'.C.F) →+ Additive Ωˣ) (i' : T'.M ≃+ ↥(B.DegreeZeroDivisors Ω M'.C.F))
    (hJ' : M'.C.IsJacobianData (k0 k k Ω) T' Φ' d' η' i') {X' X'' : T'.M} {D' D'' : B.HDiv k F'}
    (h1 : (i' X' : M'.C.Dv) = M'.md D') (h2 : (i' X'' : M'.C.Dv) = M'.md D'')
    (h3 : (QuotientAddGroup.mk D' : B.Pic k F') = QuotientAddGroup.mk D'') :
    ZarhinThetaJacobians.cl T' X' = ZarhinThetaJacobians.cl T' X'' := by
  obtain ⟨f, hf0, hfD⟩ := QuotientAddGroup.eq.1 h3
  have hD := (hB1 p k Ω hp hU F' M' hM' f (-D' + D'') hf0).1 hfD
  have hmd : M'.md (-D' + D'') = -M'.md D' + M'.md D'' := by
    have hn : Finsupp.mapDomain M'.e (-D') = -Finsupp.mapDomain M'.e D' :=
      map_neg (Finsupp.mapDomain.addMonoidHom M'.e) D'
    simp only [CurveModelData.md, Finsupp.mapDomain_add, hn]
  apply QuotientAddGroup.eq.2
  apply (hJ'.2.2.2.2.1 _).2
  have : ((i' (-X' + X'') : ↥(B.DegreeZeroDivisors Ω M'.C.F)) : M'.C.Dv) = -M'.md D' + M'.md D'' := by
    rw [map_add, map_neg, AddSubgroup.coe_add, AddSubgroup.coe_neg, h1, h2]
  rw [this, ← hmd]
  exact ⟨M'.j f, (map_ne_zero _).2 hf0, hD⟩

theorem tateMatrixApproximable_of (hCR : PadicSections.G.CorrespondenceStatement.CorrespondenceGivesMap) (hBI : TateMapOnPicard) (hMX : MX) (hTlE : ZarhinThetaJacobians.ExistsTorsionBasisWithWeilPairing) (hMx1 : ZarhinThetaJacobians.TorsionMapsHaveIntegralMatrices)
    (hZK : ZarhinThetaJacobians.ZarhinJacobianStatement) (hPuE : ZarhinThetaJacobians.PuE) (hPhE : ZarhinThetaJacobians.PhE) (hB1 : B1) :
    PadicSections.G.TateBasisMatrixApproximation.TateMatrixApproximable := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU hUk hfg C C' hC hC' T Φ d η i hJ hT T' Φ' d' η' i' hJ' hT'
    F F' _ _ _ _ hF hF' g g' j e j' e' hL hL' F₀ F₀' hK hK' l _ ζ n _ ι₀ Ψ hlp hZ hTl φ hφ
  let M : CurveModelData k Ω F := ⟨C, j, e⟩
  let M' : CurveModelData k Ω F' := ⟨C', j', e'⟩
  have hM : M.ok := ⟨hF, hC, by obtain ⟨h1, h2, h3⟩ := hL; subst h2; exact ⟨h1, rfl, h3⟩⟩
  have hM' : M'.ok := ⟨hF', hC', by obtain ⟨h1, h2, h3⟩ := hL'; subst h2; exact ⟨h1, rfl, h3⟩⟩
  obtain ⟨κ, hκr, hκ0, hκe, hκu⟩ := hBI p l k Ω hp hUk F M hM T Φ d η i hJ hT ζ ι₀ Ψ hTl hlp
  obtain ⟨⟨ι', Ψ', hTl'⟩, -⟩ := hTlE p k k Ω hp hUk C'.g C'.g T' T' hT' hT' l ζ hlp hZ
  obtain ⟨κ', hκr', hκ0', hκe', -⟩ :=
    hBI p l k Ω hp hUk F' M' hM' T' Φ' d' η' i' hJ' hT' ζ ι' Ψ' hTl' hlp
  let φκ : κ.range →+ B.Pic k F' := φ.comp (AddSubgroup.inclusion (le_of_eq hκr))
  have hran : φκ.range ≤ κ'.range := by
    rintro _ ⟨y, rfl⟩
    rw [hκr']
    obtain ⟨m, hm⟩ := (AddSubgroup.inclusion (le_of_eq hκr) y).2
    refine ⟨m, ?_⟩
    have h0 : l ^ m • AddSubgroup.inclusion (le_of_eq hκr) y = 0 := Subtype.ext (by
      rw [AddSubgroup.coe_nsmul]; exact hm)
    show l ^ m • φ (AddSubgroup.inclusion (le_of_eq hκr) y) = 0
    rw [← map_nsmul, h0, map_zero]
  obtain ⟨Mt, hMt, -⟩ := hMX (B.Pic k F) (B.Pic k F') l n (Fin (2 * C'.g)) κ κ' φκ hκ0 hκ0' hran
  set Φm : Matrix (Fin (2 * C'.g)) n ℚ_[l] := Mt.map (fun x : ℤ_[l] => (x : ℚ_[l])) with hΦm
  have K1 : ∀ v (x : AddCommGroup.primaryComponent (B.Pic k F) l), x.1 = κ v →
      φ x = κ' (Φm *ᵥ v) := by
    intro v x hx
    have hxe : AddSubgroup.inclusion (le_of_eq hκr) ⟨κ v, v, rfl⟩ = x := Subtype.ext hx.symm
    rw [← hxe]; exact hMt v
  have K2 : ∀ (w' : Fin (2 * C'.g) → ℚ_[l]) (D' : B.HDiv k F') (X' : T'.M),
      κ' w' = QuotientAddGroup.mk D' → (i' X' : C'.Dv) = M'.md D' → ZarhinThetaJacobians.cl T' X' = ι' w' := by
    intro w' D' X' h1 h2
    obtain ⟨X'', D'', h3, h4, h5⟩ := hκe' w'
    rw [← h3]
    exact clEq hB1 hp hUk M' hM' T' Φ' d' η' i' hJ' h2 h4 (h1.symm.trans h5)
  have hi : ∀ (z : ℤ) (v : n → ℚ_[l]) (x : AddCommGroup.primaryComponent (B.Pic k F) l)
      (D : B.HDiv k F) (D' : B.HDiv k F') (X : T.M) (X' : T'.M),
      x.1 = QuotientAddGroup.mk D → (i X : C.Dv) = Finsupp.mapDomain e D → ZarhinThetaJacobians.cl T X = ι₀ v →
      z • φ x = QuotientAddGroup.mk D' → (i' X' : C'.Dv) = Finsupp.mapDomain e' D' →
      ZarhinThetaJacobians.cl T' X' = z • ι' (Φm *ᵥ v) := by
    intro z v x D D' X X' h1 h2 h3 h4 h5
    have hκv : κ v = QuotientAddGroup.mk D := hκu v X D h3 h2
    have hφx := K1 v x (h1.trans hκv.symm)
    rw [← map_zsmul]
    exact K2 _ D' X' (by rw [map_zsmul, ← hφx, h4]) h5
  refine ⟨2 * C'.g, ι', Φm, hi, ?_⟩
  intro N
  have : Fact p.Prime := ⟨hp⟩
  have : CharP K p := hU.1
  have : IsAlgClosure K k := hU.2.1
  obtain ⟨r, E, _, _, hE, a, b, c, hzk⟩ := hZK p l K k F F' F₀ F₀' hlp hfg hF hF' hK hK' φ hφ N
  have hw : ∀ t, ∃ w ∈ ZarhinThetaJacobians.Hom k T T', ∀ (D : B.HDiv k F) (D₁ : B.HDiv k (E t)) (D'' : B.HDiv k F')
      (X : T.M), ZarhinThetaJacobians.IsDivisorPullback₂ (a t) D D₁ → ZarhinThetaJacobians.IsDivisorPushforward (b t) D₁ D'' → (i X : C.Dv) = M.md D →
      ∃ X' : T'.M, (i' X' : C'.Dv) = M'.md D'' ∧ w (ZarhinThetaJacobians.cl T X) = ZarhinThetaJacobians.cl T' X' := fun t =>
    hCR p k Ω hp hUk F F' M M' hM hM' T Φ d η i hJ hT T' Φ' d' η' i' hJ' hT' (E t) (hE t) (a t) (b t)
  choose w hwH hwP using hw
  have hH := (PadicSections.G.HomClosureProperties.homClosedUnderOperations_holds p k k Ω hp hUk C.g C'.g C.g T T' T hT hT' hT).1
  obtain ⟨w₀, hw₀⟩ : ∃ w₀, w₀ ∈ ZarhinThetaJacobians.Hom k T T' :=
    ⟨_, PadicSections.G.HomClosureProperties.comp_mem_thetaHom (PadicSections.G.HomClosureProperties.jInl_mem_Hom (PadicSections.G.Stability₂.St_of_OK hT) (PadicSections.G.Stability₂.St_of_OK hT'))
      (PadicSections.G.HomClosureProperties.jSnd_mem_Hom (PadicSections.G.Stability₂.St_of_OK hT'))⟩
  let HG : AddSubgroup (ZarhinThetaJacobians.ThetaQuotientGroup T →+ ZarhinThetaJacobians.ThetaQuotientGroup T') :=
    { carrier := ZarhinThetaJacobians.Hom k T T', add_mem' := fun {u w} hu hw => (hH u hu w hw).1,
      zero_mem' := by have := (hH _ hw₀ _ (hH w₀ hw₀ w₀ hw₀).2).1; rwa [add_neg_cancel] at this,
      neg_mem' := fun {u} hu => (hH u hu u hu).2 }
  let W : ZarhinThetaJacobians.ThetaQuotientGroup T →+ ZarhinThetaJacobians.ThetaQuotientGroup T' := ∑ t, c t • w t
  have hWH : W ∈ ZarhinThetaJacobians.Hom k T T' := HG.sum_mem (fun t _ => HG.zsmul_mem (hwH t) _)
  obtain ⟨⟨a0, ha0, -⟩, -⟩ := hMx1 (ZarhinThetaJacobians.ThetaQuotientGroup T) (ZarhinThetaJacobians.ThetaQuotientGroup T') l n (Fin (2 * C'.g)) ι₀ ι'
    (W.comp ι₀.range.subtype) hTl.1 hTl'.1 hTl'.2.1
  refine ⟨W, hWH, a0, fun x => ha0 x, ?_⟩
  intro i0 j0
  let v : n → ℚ_[l] := Pi.single j0 (((l : ℚ_[l]) ^ N)⁻¹)
  have hl0 : ((l : ℚ_[l]) ^ N) ≠ 0 := pow_ne_zero _ (by exact_mod_cast (Fact.out : l.Prime).ne_zero)
  have hvN : κ (l ^ N • v) = 0 := by
    apply (hκ0 _).2
    intro q
    by_cases hq : q = j0
    · subst hq
      simp only [v, Pi.smul_apply, Pi.single_eq_same, nsmul_eq_mul]
      push_cast
      rw [mul_inv_cancel₀ hl0, norm_one]
    · simp [v, Pi.single_eq_of_ne hq]
  have hmem : κ v ∈ AddCommGroup.primaryComponent (B.Pic k F) l := hκr ▸ (⟨v, rfl⟩ : κ v ∈ κ.range)
  let x : AddCommGroup.primaryComponent (B.Pic k F) l := ⟨κ v, hmem⟩
  have hx : l ^ N • x = 0 := Subtype.ext (by
    rw [AddSubgroup.coe_nsmul]; show l ^ N • κ v = 0; rw [← map_nsmul]; exact hvN)
  obtain ⟨X, D, hX1, hX2, hX3⟩ := hκe v
  choose D₁ hD₁ using fun t => hPuE k F (E t) hF (hE t) (a t) D
  choose D'' hD'' using fun t => hPhE k F' (E t) hF' (hE t) (b t) (D₁ t)
  have hφx := hzk x D D₁ D'' hx hX3 (fun t => ⟨hD₁ t, hD'' t⟩)
  choose X' hX'1 hX'2 using fun t => hwP t D (D₁ t) (D'' t) X (hD₁ t) (hD'' t) hX2
  let XS : T'.M := ∑ t, c t • X' t
  have hXS : (i' XS : C'.Dv) = M'.md (∑ t, c t • D'' t) := by
    let f1 : T'.M →+ C'.Dv := (B.DegreeZeroDivisors Ω C'.F).subtype.comp i'.toAddMonoidHom
    let f2 : B.HDiv k F' →+ C'.Dv := Finsupp.mapDomain.addMonoidHom e'
    show f1 XS = f2 (∑ t, c t • D'' t)
    simp only [XS, map_sum, map_zsmul]
    refine Finset.sum_congr rfl (fun t _ => ?_)
    congr 1
    exact hX'1 t
  have hWX : W (ZarhinThetaJacobians.cl T X) = ZarhinThetaJacobians.cl T' XS := by
    simp only [W, XS, AddMonoidHom.finsetSum_apply, AddMonoidHom.smul_apply, hX'2]
    symm
    change QuotientAddGroup.mk' T'.Λ (∑ t, c t • X' t) = _
    rw [map_sum]
    refine Finset.sum_congr rfl (fun t _ => ?_)
    rw [map_zsmul]; rfl
  have hS : ZarhinThetaJacobians.cl T' XS = ι' (Φm *ᵥ v) := by
    have := hi 1 v x D _ X XS hX3 hX2 hX1 (by rw [one_smul]; exact hφx) hXS
    rwa [one_smul] at this
  have h0 : ι' ((a0 - Φm) *ᵥ v) = 0 := by
    rw [Matrix.sub_mulVec, map_sub, ← ha0 v, sub_eq_zero]
    show W (ι₀ v) = _
    rw [← hX1, hWX, hS]
  have hn := (hTl'.1 _).1 h0 i0
  have hc : ((a0 - Φm) *ᵥ v) i0 = (a0 - Φm) i0 j0 * ((l : ℚ_[l]) ^ N)⁻¹ := by
    simp only [v, Matrix.mulVec, dotProduct_single]
  rw [hc, norm_mul, norm_inv, norm_pow, Padic.norm_p, inv_pow, inv_inv, Matrix.sub_apply] at hn
  have hlp0 : (0 : ℝ) < (l : ℝ) ^ N := pow_pos (by exact_mod_cast (Fact.out : l.Prime).pos) N
  rw [← le_div_iff₀ hlp0, one_div] at hn
  exact hn

end PadicSections.G.TateMatrixClassEquality
