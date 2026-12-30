import Gln.AutomorphicForms.GeneralLinear.Proofs.GodementJacquet.IwasawaDecomposition.RealPlaces

open NumberField IsDedekindDomain Matrix RamanujanSelberg

noncomputable section
namespace GeneralLinearForms.GodementJacquet.TotallyRealIwasawaDecomposition
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.GodementJacquet

section ad
variable {k : Type} [Field k] [NumberField k] {n : ℕ}

def uE : EE k →* Ad k where
  toFun x := ((InfiniteAdeleRing.ringEquiv_mixedSpace k).symm x, 1)
  map_one' := Prod.ext (map_one _) rfl
  map_mul' x y := Prod.ext (map_mul _ x y) (mul_one _).symm

theorem pinf_uE_eq (x : EE k) : pinf (uE x) = x := by
  show (InfiniteAdeleRing.ringEquiv_mixedSpace k) ((InfiniteAdeleRing.ringEquiv_mixedSpace k).symm x) = x
  exact RingEquiv.apply_symm_apply _ _

theorem ginf_dg_map_uE (t : Fin n → (EE k)ˣ) : glInfiniteComponent (dg fun j => Units.map uE (t j)) = dg t := by
  show GeneralLinearGroup.map pinf _ = _
  rw [generalLinearGroup_map_dg]; congr 1; funext j; apply Units.ext; exact pinf_uE_eq _

theorem gv_dg_map_uE_eq_one (v : Pl k) (t : Fin n → (EE k)ˣ) : gv v (dg fun j => Units.map uE (t j)) = 1 := by
  show GeneralLinearGroup.map (pv v) _ = _
  rw [generalLinearGroup_map_dg, ← dg_const_one]; congr 1

theorem uni_jE_of_uni {y : GL (Fin n) (EE k)} (hy : Uni y) : Uni (jE y) := by
  intro a b hab
  show (1 + (y.val - 1).map infiniteInclusion) a b = _
  rw [Matrix.add_apply, Matrix.map_apply, Matrix.sub_apply, hy a b hab]
  by_cases h : a = b
  · subst h; simp
  · simp [h, one_apply_ne h]

theorem pinf_det_eq_det_ginf₂ (g : G k n) : pinf (GeneralLinearGroup.det g).val = (glInfiniteComponent g).val.det := by
  rw [Matrix.GeneralLinearGroup.val_det_apply, RingHom.map_det]; rfl

theorem pv_det_eq_det_gv (v : Pl k) (g : G k n) : pv v (GeneralLinearGroup.det g).val = (gv v g).val.det := by
  rw [Matrix.GeneralLinearGroup.val_det_apply, RingHom.map_det]; rfl

theorem norm_det_eq_one_of_mem_KO₄ (hb : AdeleComponentProperties k) (v : Pl k) (κ : GL (Fin n) (v.adicCompletion k)) (h : κ ∈ KO v n) : ‖κ.val.det‖ = 1 := by
  obtain ⟨κ₀, rfl⟩ := h
  rw [← Matrix.GeneralLinearGroup.val_det_apply, GeneralLinearGroup.map_det]
  set u := GeneralLinearGroup.det κ₀
  have h1 : ‖((u : v.adicCompletionIntegers k) : v.adicCompletion k)‖ ≤ 1 := ((hb.nrm v _).1).2 u.val.2
  have h2 : ‖((u⁻¹ : (v.adicCompletionIntegers k)ˣ).val : v.adicCompletion k)‖ ≤ 1 := ((hb.nrm v _).1).2 (u⁻¹).val.2
  have h3 : ‖((u : v.adicCompletionIntegers k) : v.adicCompletion k)‖ *
      ‖((u⁻¹ : (v.adicCompletionIntegers k)ˣ).val : v.adicCompletion k)‖ = 1 := by
    rw [← norm_mul, ← Subring.coe_mul, Units.mul_inv]; simp
  show ‖((u : v.adicCompletionIntegers k) : v.adicCompletion k)‖ = 1
  nlinarith [norm_nonneg ((u : v.adicCompletionIntegers k) : v.adicCompletion k),
    norm_nonneg ((u⁻¹ : (v.adicCompletionIntegers k)ˣ).val : v.adicCompletion k)]

theorem logNormDet_eq_zero_of_mem_compact (hb : St_base) (hw : InverseTransposeLongWeylRules) {κ : G k n} (h : InAdelicMaximalCompact κ) : lnd κ = 0 := by
  have h1 : mixedEmbedding.norm (pinf (GeneralLinearGroup.det κ).val) = 1 := by
    rw [pinf_det_eq_det_ginf₂]
    have h2 := ((hw (EE k) n).1 (glInfiniteComponent κ) (glInfiniteComponent κ)).2.2
    rw [h.1] at h2
    have h3 : GeneralLinearGroup.det (glInfiniteComponent κ) * GeneralLinearGroup.det (glInfiniteComponent κ) = 1 := by
      nth_rewrite 1 [h2]; exact inv_mul_cancel _
    have h4 : (glInfiniteComponent κ).val.det * (glInfiniteComponent κ).val.det = 1 := congrArg Units.val h3
    have h5 : mixedEmbedding.norm ((glInfiniteComponent κ).val.det) * mixedEmbedding.norm ((glInfiniteComponent κ).val.det) = 1 := by
      rw [← map_mul, h4, map_one]
    nlinarith [mixedEmbedding.norm_nonneg ((glInfiniteComponent κ).val.det)]
  have h6 : ∀ v, ‖pv v (GeneralLinearGroup.det κ).val‖ = 1 := fun v => by
    rw [pv_det_eq_det_gv]; exact norm_det_eq_one_of_mem_KO₄ (hb.bas k) v _ (h.2 v)
  unfold lnd ln
  simp only [h1, h6, finprod_one, mul_one, Real.log_one]

theorem bl_one_mem_KO (hbl : AllBlockMatrixIdentities) (v : Pl k) (i : ℕ) {x : GL (Fin n) (v.adicCompletion k)} (hx : x ∈ KO v n) :
    bl (1 : GL (Fin i) _) x ∈ KO v (i + n) := by
  obtain ⟨u, rfl⟩ := hx
  refine ⟨bl 1 u, ?_⟩
  rw [((hbl (v.adicCompletionIntegers k) i n).map (v.adicCompletion k) 1 u).1, map_one]

theorem inAdelicMaximalCompact_one : InAdelicMaximalCompact (1 : G k n) := ⟨by rw [map_one]; exact tinv_one_eq_one, fun v => by rw [map_one]; exact one_mem _⟩

theorem inAdelicMaximalCompact_inv (hw : InverseTransposeLongWeylRules) {κ : G k n} (h : InAdelicMaximalCompact κ) : InAdelicMaximalCompact κ⁻¹ :=
  ⟨by rw [map_inv, tinv_inv_eq_inv_tinv₂ hw, h.1], fun v => by rw [map_inv]; exact inv_mem (h.2 v)⟩

theorem inAdelicMaximalCompact_mul (hw : InverseTransposeLongWeylRules) {κ κ' : G k n} (h : InAdelicMaximalCompact κ) (h' : InAdelicMaximalCompact κ') : InAdelicMaximalCompact (κ * κ') :=
  ⟨by rw [map_mul, ((hw _ n).1 _ _).1, h.1, h'.1], fun v => by rw [map_mul]; exact mul_mem (h.2 v) (h'.2 v)⟩

theorem inAdelicMaximalCompact_bl_one (hbl : AllBlockMatrixIdentities) (i : ℕ) {κ : G k n} (h : InAdelicMaximalCompact κ) : InAdelicMaximalCompact (bl (1 : G k i) κ) := by
  have e1 : glInfiniteComponent (bl (1 : G k i) κ) = bl 1 (glInfiniteComponent κ) := by
    show GeneralLinearGroup.map pinf _ = _
    rw [((hbl (Ad k) i n).map (EE k) 1 κ).1 pinf, map_one]; rfl
  refine ⟨?_, fun v => ?_⟩
  · rw [e1, ((hbl (EE k) i n).val 1 (glInfiniteComponent κ)).2.1, tinv_one_eq_one, h.1]
  · have e2 : gv v (bl (1 : G k i) κ) = bl 1 (gv v κ) := by
      show GeneralLinearGroup.map (pv v) _ = _
      rw [((hbl (Ad k) i n).map _ 1 κ).1 (pv v), map_one]; rfl
    rw [e2]; exact bl_one_mem_KO hbl v i (h.2 v)

end ad

theorem main : ConverseTheoremPreliminaries.St_base → ConverseTheoremPreliminaries.InverseTransposeLongWeylRules → ConverseTheoremPreliminaries.St_r2 → SymmetricFunctions.LocalIwasawaDecomposition₃ → AllBlockMatrixIdentities → AdelicIwasawaDecomposition₃ := by
  intro hb hw hr _ hbl k _ _ _ n
  have : IsEmpty {w : InfinitePlace k // w.IsComplex} :=
    ⟨fun w => (InfinitePlace.not_isReal_iff_isComplex.2 w.2) (IsTotallyReal.isReal _)⟩
  have C := hb.cmp k n
  refine ⟨inAdelicMaximalCompact_one, fun κ hκ => ⟨inAdelicMaximalCompact_inv hw hκ, logNormDet_eq_zero_of_mem_compact hb hw hκ, fun κ' hκ' => inAdelicMaximalCompact_mul hw hκ hκ', fun i => inAdelicMaximalCompact_bl_one hbl i hκ⟩,
    fun g => ?_⟩
  obtain ⟨C0, hC⟩ := (hb.iw k n).1
  obtain ⟨y, o, t, hy, ho, rfl⟩ := hC g
  obtain ⟨yE, tE, xE, hyE, hxE, he⟩ := exists_iwasawa_infinite_places hr hw (glInfiniteComponent o)
  refine ⟨y * (dg t * jE yE * (dg t)⁻¹), fun j => t j * Units.map uE (tE j),
    (jE yE * dg fun j => Units.map uE (tE j))⁻¹ * o, uni_mul (hb.mat _ _) hy (uni_conj t (uni_jE_of_uni hyE)), ⟨?_, fun v => ?_⟩, ?_⟩
  · rw [map_mul, map_inv, map_mul, (C.jE yE).1, ginf_dg_map_uE, he,
      show (yE * dg tE)⁻¹ * (yE * dg tE * xE) = xE by group]
    exact hxE
  · rw [map_mul, map_inv, map_mul, (C.jE yE).2 v, gv_dg_map_uE_eq_one, mul_one, inv_one, one_mul]
    exact (hb.om k n).ko C0 o ho v
  · rw [show dg (fun j => t j * Units.map uE (tE j)) = dg t * dg (fun j => Units.map uE (tE j)) from (dg_mul_dg₂ _ _).symm]
    group

end GeneralLinearForms.GodementJacquet.TotallyRealIwasawaDecomposition
