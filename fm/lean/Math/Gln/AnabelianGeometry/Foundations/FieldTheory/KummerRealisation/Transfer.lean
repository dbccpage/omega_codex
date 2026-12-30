import Mathlib
import Gln.AnabelianGeometry.Foundations.FieldTheory.KummerRealisation.RootRatios
import Gln.AnabelianGeometry.Foundations.Curves.CorrespondenceProL.TransferStatements
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.LevelTransport.Continuity
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.LevelZeroDatum.Characteristic

noncomputable section
namespace PadicSections
namespace G
open HE KummerTransferRootRatio

theorem inducedCharactersAsKummerSums_of (hG : InducedCharactersKummerRealization) (hP : ExponentActsAsOne) (hI : InducedCharacterMulEquivInvariant) : InducedCharactersAsKummerSums := by
  intro p l hpF hl hpl ka K _ _ _ _ _ hK D hRD io ch hKo m t ht htc e1 he1 m' b hm hb x hx M _ hMo
    ψ hψ
  have hQ := two_le_card_rootsField hKo b hb
  have hp0 := datum_natCast_char_eq_zero (ka := ka) D hRD
  have hk := levelConstantsEmbedding_mem_kSet (l := l) e1 he1 m' b hp0
  obtain ⟨φ, hφ, Φ, hΦc, -, hΦ⟩ := galois_group_transport (RatFunc (ZMod p))
    (RatFunc (levelConstantsSubfield₂ l D m' b hp0)) (IntermediateField.adjoin (RatFunc (ZMod p)) (e1 '' LevelConstants p l D m' b))
    (eqv (ek (l := l) e1 he1 m' b hp0) hk _ (range_ek e1 he1 m' b hp0))
  have hφR : ∀ r : Polynomial (levelConstantsSubfield₂ l D m' b hp0),
      φ (algebraMap (Polynomial (levelConstantsSubfield₂ l D m' b hp0)) (Cl (RatFunc (levelConstantsSubfield₂ l D m' b hp0))) r) =
        Polynomial.eval₂ (ek (l := l) e1 he1 m' b hp0) (cX p) r := by
    intro r
    rw [IsScalarTower.algebraMap_apply (Polynomial (levelConstantsSubfield₂ l D m' b hp0)) (RatFunc (levelConstantsSubfield₂ l D m' b hp0)),
      hφ, eqv_apply, ratFuncMap_algebraMap]
  have hcb : ∀ T : Polynomial (Polynomial (levelConstantsSubfield₂ l D m' b hp0)),
      bivariateTransport e1 (T.map (Polynomial.mapRingHom (levelConstantsSubfield₂ l D m' b hp0).subtype)) =
        (T.map (algebraMap (Polynomial (levelConstantsSubfield₂ l D m' b hp0)) (Cl (RatFunc (levelConstantsSubfield₂ l D m' b hp0))))).map
          (φ : Cl (RatFunc (levelConstantsSubfield₂ l D m' b hp0)) →+* RatFuncZModClosure p) := by
    intro T
    rw [bivariateTransport_map e1 he1 m' b hp0 T ((φ : Cl (RatFunc (levelConstantsSubfield₂ l D m' b hp0)) →+* RatFuncZModClosure p).comp
        (algebraMap _ _)) (fun r => by rw [RingHom.comp_apply]; exact hφR r),
      Polynomial.map_map]
  have hroot : ∀ (T : Polynomial (Polynomial (levelConstantsSubfield₂ l D m' b hp0))) (a : Cl (RatFunc (levelConstantsSubfield₂ l D m' b hp0))),
      (bivariateTransport e1 (T.map (Polynomial.mapRingHom (levelConstantsSubfield₂ l D m' b hp0).subtype))).eval (φ a) =
        φ ((T.map (algebraMap _ (Cl (RatFunc (levelConstantsSubfield₂ l D m' b hp0))))).eval a) := by
    intro T a
    rw [hcb, Polynomial.eval_map]
    exact Polynomial.eval₂_at_apply (φ : Cl (RatFunc (levelConstantsSubfield₂ l D m' b hp0)) →+* RatFuncZModClosure p) a
  have hcoef : ∀ (T : Polynomial (Polynomial (levelConstantsSubfield₂ l D m' b hp0))) n i,
      ((T.map (Polynomial.mapRingHom (levelConstantsSubfield₂ l D m' b hp0).subtype)).coeff n).coeff i ∈ LevelConstants p l D m' b := by
    intro T n i
    rw [Polynomial.coeff_map, Polynomial.coe_mapRingHom, Polynomial.coeff_map]
    exact ((T.coeff n).coeff i).2
  let ΦG : GK (RatFunc (levelConstantsSubfield₂ l D m' b hp0)) ≃* LevelConstantsFixingSubgroup p l D e1 m' b := Φ
  have hΦG : ∀ σ z, φ (σ z) = ((ΦG σ : LevelConstantsFixingSubgroup p l D e1 m' b) : RatFuncZModGaloisGroup p) (φ z) := hΦ
  have hΦGc : Continuous ΦG := hΦc
  let M' : Subgroup (GK (RatFunc (levelConstantsSubfield₂ l D m' b hp0))) :=
    M.comap (ΦG : GK (RatFunc (levelConstantsSubfield₂ l D m' b hp0)) →* LevelConstantsFixingSubgroup p l D e1 m' b)
  have hM'n : M'.Normal := Subgroup.Normal.comap inferInstance _
  have hM'o : IsOpen (M' : Set (GK (RatFunc (levelConstantsSubfield₂ l D m' b hp0)))) := hMo.preimage hΦGc
  have hmap : M'.map (ΦG : GK (RatFunc (levelConstantsSubfield₂ l D m' b hp0)) →* LevelConstantsFixingSubgroup p l D e1 m' b) = M :=
    Subgroup.map_comap_eq_self_of_surjective ΦG.surjective M
  let qe := QuotientGroup.congr M' M ΦG hmap
  obtain ⟨ψ', hψ'1, hψ'2⟩ := hI _ _ qe.symm (QuotientGroup.mk ⟨x, hx⟩) ψ
  have hfin := finite_rootsField_of_two_le_card D b hQ
  obtain ⟨g0, hg0⟩ := IsCyclic.exists_generator (α := (rootsField D.Om l b)ˣ)
  have hcard : Nat.card (rootsField D.Om l b)ˣ = Qb l D b - 1 := by
    classical
    let _ := Fintype.ofFinite (rootsField D.Om l b)
    rw [Nat.card_eq_fintype_card, Fintype.card_units, ← Nat.card_eq_fintype_card]; rfl
  let eqz := zmodMulEquivOfGenerator hg0 hcard
  have hg0k : ((g0 : rootsField D.Om l b) : D.Om) ∈ algebraicConstants p D := rootsField_mem_algebraicConstants D b hp0 hQ _
  have heqz : ∀ j, ((eqz j : rootsField D.Om l b) : D.Om) =
      ((g0 : rootsField D.Om l b) : D.Om) ^ (Multiplicative.toAdd j).val := by
    intro j
    have hj : j = Multiplicative.ofAdd (((Multiplicative.toAdd j).val : ℤ) : ZMod (Qb l D b - 1)) := by
      haveI : NeZero (Qb l D b - 1) := ⟨by omega⟩
      rw [Int.cast_natCast, ZMod.natCast_zmod_val]; rfl
    conv_lhs => rw [hj]
    rw [zmodMulEquivOfGenerator_apply_ofAdd_intCast, zpow_natCast]
    simp
  have hle : rootsField D.Om l b ≤ levelConstantsSubfield₂ l D m' b hp0 :=
    le_inf le_sup_right (fun z hz => rootsField_mem_algebraicConstants D b hp0 hQ ⟨z, hz⟩)
  let ζF : RatFunc (levelConstantsSubfield₂ l D m' b hp0) :=
    algebraMap (levelConstantsSubfield₂ l D m' b hp0) _ (Subfield.inclusion hle (g0 : rootsField D.Om l b))
  have hζ : IsPrimitiveRoot ζF (Qb l D b - 1) := by
    have h0 : IsPrimitiveRoot g0 (Qb l D b - 1) := by
      rw [← hcard, ← orderOf_eq_card_of_forall_mem_zpowers hg0]; exact IsPrimitiveRoot.orderOf g0
    have h1 := (IsPrimitiveRoot.coe_units_iff.mpr h0)
    exact (h1.map_of_injective (Subfield.inclusion hle).injective).map_of_injective
      (algebraMap (levelConstantsSubfield₂ l D m' b hp0) (RatFunc (levelConstantsSubfield₂ l D m' b hp0))).injective
  have hζφ : φ (algebraMap _ (Cl (RatFunc (levelConstantsSubfield₂ l D m' b hp0))) ζF) = e1 ((g0 : rootsField D.Om l b) : D.Om) := by
    rw [hφ, eqv_apply]
    show fl (ek (l := l) e1 he1 m' b hp0) hk (algebraMap (levelConstantsSubfield₂ l D m' b hp0) (RatFunc (levelConstantsSubfield₂ l D m' b hp0)) _) = _
    rw [IsScalarTower.algebraMap_apply (levelConstantsSubfield₂ l D m' b hp0) (Polynomial (levelConstantsSubfield₂ l D m' b hp0)),
      ratFuncMap_algebraMap, Polynomial.algebraMap_apply, Polynomial.eval₂_C]
    rfl
  have hn : 1 ≤ Qb l D b - 1 := by omega
  obtain ⟨P, Bq, hPm, hPs, hBq, hMf, ν, c, hsum⟩ := hG (RatFunc (levelConstantsSubfield₂ l D m' b hp0))
    (Cl (RatFunc (levelConstantsSubfield₂ l D m' b hp0))) (Polynomial (levelConstantsSubfield₂ l D m' b hp0)) (Qb l D b - 1) hn ζF hζ M' hM'o
    (ΦG.symm ⟨x, hx⟩) ψ' (hψ'1 _ hψ)
  have hBp : ∀ α, (bivariateTransport e1 (P.map (Polynomial.mapRingHom (levelConstantsSubfield₂ l D m' b hp0).subtype))).eval α = 0 →
      (bivariateTransport e1 (Bq.map (Polynomial.mapRingHom (levelConstantsSubfield₂ l D m' b hp0).subtype))).eval α ≠ 0 := by
    intro α hα
    rw [← φ.apply_symm_apply α, hroot] at hα ⊢
    rw [map_ne_zero_iff _ φ.injective]
    exact hBq _ ((map_eq_zero_iff _ φ.injective).mp hα)
  refine ⟨P.map (Polynomial.mapRingHom (levelConstantsSubfield₂ l D m' b hp0).subtype),
    Bq.map (Polynomial.mapRingHom (levelConstantsSubfield₂ l D m' b hp0).subtype), hPm.map _,
    fun n i => ⟨hcoef P n i, hcoef Bq n i⟩, ?_, hBp, ν.comp eqz.symm.toMonoidHom, c, ?_⟩
  · rw [hcb]; exact hPs.map
  intro y hy ⟨a0, ha0⟩ e hGood w hw zf hzf
  have hΦy : ∀ z, φ ((ΦG.symm ⟨y, hy⟩) z) = y (φ z) := by
    intro z; rw [hΦG, MulEquiv.apply_symm_apply]
  set P₀ := P.map (Polynomial.mapRingHom (levelConstantsSubfield₂ l D m' b hp0).subtype) with hP₀
  have hne : bivariateTransport e1 P₀ ≠ 0 := by rw [hcb]; exact ((hPm.map _).map _).ne_zero
  classical
  let S := (bivariateTransport e1 P₀).roots.toFinset
  have hmemS : ∀ α, α ∈ S ↔ (bivariateTransport e1 P₀).eval α = 0 := by
    intro α; simp [S, Polynomial.mem_roots hne]
  have hSst : ∀ α ∈ S, y α ∈ S := by
    intro α h
    rw [hmemS] at h ⊢
    rw [fix_eval e1 m' b y hy P₀ (fun n i => hcoef P n i) α, h, map_zero]
  have hpow : ∀ α ∈ S, (y ^ (l ^ a0)) α = α := by
    intro α h
    rw [hmemS, ← φ.apply_symm_apply α, hroot, map_eq_zero_iff _ φ.injective] at h
    have hm' : (ΦG.symm ⟨y, hy⟩) ^ (l ^ a0) ∈ M' := by
      show ΦG ((ΦG.symm ⟨y, hy⟩) ^ (l ^ a0)) ∈ M
      rw [map_pow, MulEquiv.apply_symm_apply]; exact ha0
    have hfx := hMf _ hm' _ h
    have h2 := hΦG ((ΦG.symm ⟨y, hy⟩) ^ (l ^ a0)) (φ.symm α)
    rw [hfx, map_pow, MulEquiv.apply_symm_apply, Subgroup.coe_pow, φ.apply_symm_apply] at h2
    exact h2.symm
  have hcardS : S.card ≤ P₀.natDegree := by
    refine (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans (le_of_eq ?_))
    rw [hcb, ((hPm.map _)).natDegree_map, hPm.natDegree_map, hP₀, hPm.natDegree_map]
  have hpQ : ¬ p ∣ Qb l D b - 1 := by
    obtain ⟨kk, hkk, hQk⟩ := exists_card_rootsField_eq_pow D b hp0 hQ
    intro hd
    have h1 : p ∣ Qb l D b := hQk ▸ dvd_pow_self p (by omega)
    have h2 := Nat.dvd_sub h1 hd
    rw [show Qb l D b - (Qb l D b - 1) = 1 by omega] at h2
    exact (Fact.out : p.Prime).one_lt.ne' (Nat.dvd_one.mp h2)
  have hwz : ∀ α ∈ S, y α = α → ∃ ζ : RatFuncZModClosure p, ζ ^ (Qb l D b - 1) = 1 ∧ y ζ = ζ ∧ y (w α) = ζ * w α := by
    intro α h hα
    have h' := (hmemS α).mp h
    exact (ratio_root e1 he1 m' b hp0 hQ y hy _ (fun n i => hcoef Bq n i) α hα (hBp α h') (w α)
      (hw α h')).2
  obtain ⟨hTe, hTw⟩ := hP p l (Fact.out : p.Prime) hl hpl (RatFunc (ZMod p)) (RatFuncZModClosure p) y S hSst a0 hpow
    P₀.natDegree (Qb l D b) e hcardS hQ hpQ hGood w hwz
  have hw' : ∀ a, (P.map (algebraMap _ (Cl (RatFunc (levelConstantsSubfield₂ l D m' b hp0))))).eval a = 0 →
      (φ.symm (w (φ a))) ^ (Qb l D b - 1) = (Bq.map (algebraMap _ (Cl (RatFunc (levelConstantsSubfield₂ l D m' b hp0))))).eval a := by
    intro a ha
    apply φ.injective
    rw [map_pow, φ.apply_symm_apply, ← hroot Bq a]
    exact hw (φ a) (by rw [hroot, ha, map_zero])
  have hk' : ∀ a, (P.map (algebraMap _ (Cl (RatFunc (levelConstantsSubfield₂ l D m' b hp0))))).eval a = 0 →
      (ΦG.symm ⟨y, hy⟩) a = a → (ΦG.symm ⟨y, hy⟩) (φ.symm (w (φ a))) =
        algebraMap (RatFunc (levelConstantsSubfield₂ l D m' b hp0)) (Cl (RatFunc (levelConstantsSubfield₂ l D m' b hp0))) ζF ^
          (Multiplicative.toAdd (eqz.symm (zf (φ a)))).val * φ.symm (w (φ a)) := by
    intro a ha hya
    have hr : (bivariateTransport e1 P₀).eval (φ a) = 0 := by rw [hroot, ha, map_zero]
    have hα : φ a ∈ S := (hmemS _).mpr hr
    have hyα : y (φ a) = φ a := by rw [← hΦy, hya]
    have h1 := hzf (φ a) hr ((hTe _ hα).mpr hyα)
    rw [hTw _ hα hyα] at h1
    have hw0 := (ratio_root e1 he1 m' b hp0 hQ y hy _ (fun n i => hcoef Bq n i) (φ a) hyα
      (hBp _ hr) (w (φ a)) (hw _ hr)).1
    apply φ.injective
    rw [hΦy, φ.apply_symm_apply, map_mul, map_pow, hζφ, φ.apply_symm_apply,
      ← (constantsEmbedding_pow e1 he1 _ hg0k _).2, ← heqz, MulEquiv.apply_symm_apply, h1,
      div_mul_cancel₀ _ hw0]
  have key := hsum (ΦG.symm ⟨y, hy⟩) (fun z => φ.symm (w (φ z))) hw'
    (fun z => eqz.symm (zf (φ z))) hk'
  rw [hψ'2 (QuotientGroup.mk ⟨y, hy⟩)]
  refine key.trans ?_
  congr 1
  have ht : {α | (bivariateTransport e1 P₀).eval α = 0 ∧ (y ^ e) α = α} =
      φ '' {a | (P.map (algebraMap _ (Cl (RatFunc (levelConstantsSubfield₂ l D m' b hp0))))).eval a = 0 ∧
        (ΦG.symm ⟨y, hy⟩) a = a} := by
    ext α
    constructor
    · rintro ⟨h1, h2⟩
      have hα : α ∈ S := (hmemS α).mpr h1
      refine ⟨φ.symm α, ⟨?_, ?_⟩, φ.apply_symm_apply α⟩
      · rw [← φ.apply_symm_apply α, hroot, map_eq_zero_iff _ φ.injective] at h1; exact h1
      · apply φ.injective; rw [hΦy, φ.apply_symm_apply]; exact (hTe α hα).mp h2
    · rintro ⟨a, ⟨h1, h2⟩, rfl⟩
      have h1' : (bivariateTransport e1 P₀).eval (φ a) = 0 := by rw [hroot, h1, map_zero]
      exact ⟨h1', (hTe _ ((hmemS _).mpr h1')).mpr (by rw [← hΦy, h2])⟩
  rw [ht, finsum_mem_image φ.injective.injOn]
  rfl

end G
end PadicSections
