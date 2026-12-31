import Gln.Functoriality.SmallRank.PadicGroups.DepthZeroTypes.TowerScalarProduct
import Gln.Functoriality.SmallRank.PadicGroups.DepthZeroTypes.InertialCharacters
import Gln.Functoriality.SmallRank.AutomorphicForms.LocalBaseChange.CharacterClauses
import Gln.Functoriality.SmallRank.LFunctions.GammaFactors.ClassScalarProduct
import Gln.Functoriality.SmallRank.PadicGroups.DivisionAlgebraRepresentations.SupercuspidalConjugation
import Gln.Functoriality.SmallRank.Statements.BaseChangeAndInduction.DepthZeroTypes
import Gln.Functoriality.SmallRank.GaloisRepresentations.AttachedRepresentations.ClozelConjugation
import Gln.Functoriality.SmallRank.AutomorphicForms.LocalComponents.ConjugatePlace
import Gln.Functoriality.SmallRank.AutomorphicForms.LocalComponents.WeakTensorSupports
import Gln.Functoriality.SmallRank.AutomorphicForms.LocalComponents.TypesUnderTwists
import Gln.Functoriality.SmallRank.PadicGroups.DepthZeroTypes.DivisionAlgebraLayers
import Gln.Functoriality.SmallRank.AutomorphicForms.LocalBaseChange.SupportCounting
import Gln.Functoriality.SmallRank.PadicGroups.DepthZeroTypes.CharacterOrder
section
open scoped Classical Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField Filter
open AutomorphicRepresentationsGL (Cusp Hecke CycExt incl)
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm)
open AutomorphicTensorProduct (Isob WBC IsWeakAutomorphicInduction isobaricSupport satI SphI und fd cf localComponentClass)
open WeilDeligneTheory (ptV)
open PolarisedDeformation
open BaseChangeAndInduction.CharacterScalarProductTower (Hy uniq trans exists_weakBaseChange_tower₂ pull_inj unramified_lch_of_unramified_step unitary_singleton_of_unitary₃)
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace BaseChangeAndInduction.SelfTwistMultiplicities
variable {K K' : Fld} [NumberField K] [NumberField K']
theorem card_le_ip_self {x : WeilDeligneTheory.Pt} (S : Multiset (Cl x)) : Multiset.card S ≤ BaseChangeAndInduction.ip S S := by
  have := Multiset.sum_map_le_sum_map (s := S) (fun _ => 1) (fun a => S.count a)
    fun a m => Multiset.count_pos.2 m
  simpa [BaseChangeAndInduction.ip] using this
theorem isobaricSupport_singleton_cusp {n : ℕ} (π : Cusp K (Fin n)) (hn : 0 < n) (v : AutomorphicTensorProduct.Pl K) : isobaricSupport {cf π hn} v = supp (localComponentClass π v) := by
  simp [isobaricSupport]
variable (S : Hy)
include S
theorem self_twist (t : FieldTower₃ K K') (h : K ≤ K') (P : Ideal Zb) (hP : P.IsMaximal) (i : Ine P ⊓ Gal K ≤ Gal K') {n : ℕ}
    (hn : n.Prime) (π : Cusp K (Fin n)) (uπ : π.Unitary) {A' : Isob K'} (uA' : AutomorphicTensorProduct.Unit A') (b : WBC h {cf π hn.pos} A')
    {v : AutomorphicTensorProduct.Pl K} (hv : v = (pt K P hP).v) (cu : Cu (localComponentClass π v)) {Y : Multiset (BaseChangeAndInduction.Chr (ptV K' (pt K' P hP).v))}
    (ps : isobaricSupport A' (pt K' P hP).v = Y.map BaseChangeAndInduction.ch) (card : Multiset.card Y = n)
    (χ : BaseChangeAndInduction.Chr (ptV K v)) (u : BaseChangeAndInduction.QuadraticCharacterInduction.Unr χ) (pw : χ ^ n = 1) : BaseChangeAndInduction.tw χ (localComponentClass π v) = localComponentClass π v := by
  set a := localComponentClass π v with ha
  have dma : dm a = n := by
    exact (LocalHarmonicAnalysis.LinkedSegments.dm_class_eq_card (x := ptV K v) (BaseChangeAndInduction.CuspFormLocalComponents₂.loc_good π v)).trans (by simp)
  by_contra ne
  have key : ∀ z, a = BaseChangeAndInduction.tw (BaseChangeAndInduction.nu (ptV K v) z) a → BaseChangeAndInduction.nu (ptV K v) z = 1 := fun z e => by
    by_contra n1
    have c := BaseChangeAndInduction.cc_tw (BaseChangeAndInduction.nu_cont (x := ptV K v) z) (a := a) (by rw [dma]; exact hn.pos)
    rw [← e, dma] at c
    have p : BaseChangeAndInduction.nu (ptV K v) z ^ n = 1 := MonoidHom.ext fun b => by
      have e1 := DFunLike.congr_fun c b
      have e2 : (BaseChangeAndInduction.nu (ptV K v) z ^ n) b * BaseChangeAndInduction.cc a b = 1 * BaseChangeAndInduction.cc a b := by rw [one_mul]; exact e1.symm
      exact mul_right_cancel e2
    obtain ⟨j, hj⟩ := unr_gen hn p n1 u pw
    exact ne (by rw [hj]; exact BaseChangeAndInduction.LocalBaseChange₃.tw_pow_fix e.symm j)
  have base : Inv (isobaricSupport {cf π hn.pos} v) := by
    rw [isobaricSupport_singleton_cusp, cu.supp]
    refine ⟨fun z => ?_, fun z z' c c' => ?_⟩
    · rw [cz_singleton_eq_ite]; split_ifs <;> omega
    · rw [cz_singleton_eq_ite] at c c'
      rw [key z (by by_contra e; simp [e] at c), key z' (by by_contra e; simp [e] at c')]
  have top := (Inv_supI_of_tower S t h P hP i _ A' (unitary_singleton_of_unitary₃ hn.pos uπ) uA' b (hv ▸ base)).1 0
  have c0 : cz (Y.map BaseChangeAndInduction.ch) 0 = BaseChangeAndInduction.ip (Y.map BaseChangeAndInduction.ch) (Y.map BaseChangeAndInduction.ch) := by
    rw [cz, BaseChangeAndInduction.nu_zero]
    simp only [BaseChangeAndInduction.tw_one, Multiset.map_id']
  rw [ps, c0] at top
  have := card_le_ip_self (Y.map BaseChangeAndInduction.ch)
  have := hn.two_le
  simp only [Multiset.card_map, card] at *
  omega
omit S
theorem ex_M (a21 : AutomorphicTensorProduct.GrunwaldWangPrimeDegreeSplit) [IsCMField K] (u : AutomorphicTensorProduct.IsUnramifiedCMField K) {m : ℕ} (hm : m.Prime) {v v' : AutomorphicTensorProduct.Pl K} (hv : AutomorphicTensorProduct.Split v)
    (h1 : v' ≠ v) (h2 : v' ≠ AutomorphicTensorProduct.cv v) : ∃ (M : Fld) (_ : NumberField M) (_ : IsCMField M) (s : _) (σ : _) (ξ : _)
      (C : CycExt K M m s σ ξ), AutomorphicTensorProduct.Ok C.le ∧ ¬ AutomorphicTensorProduct.SplitIn C.le v ∧ BaseChangeAndInduction.QuadraticCharacterInduction.Unr (BaseChangeAndInduction.lch ξ v) ∧ AutomorphicTensorProduct.SplitIn C.le v' := by
  have := Fact.mk hm
  obtain ⟨z₀, hz⟩ := BaseChangeAndInduction.QuadraticCharacterInduction.exists_q (ptV K v) (c := Complex.exp (2 * Real.pi * Complex.I / m)) (Complex.exp_ne_zero _)
  have pr := Complex.isPrimitiveRoot_exp m hm.ne_zero
  rw [← hz] at pr
  let η : ∀ u : AutomorphicTensorProduct.Pl K, BaseChangeAndInduction.Chr (ptV K u) := fun u => if u = v then BaseChangeAndInduction.nu (ptV K u) z₀ else 1
  have ηv : η v = BaseChangeAndInduction.nu _ z₀ := if_pos rfl
  have η' : ∀ u, u ≠ v → η u = 1 := fun u e => if_neg e
  have pw : (BaseChangeAndInduction.nu (ptV K v) z₀) ^ m = 1 := MonoidHom.ext fun a => Units.ext (by
    show (((BaseChangeAndInduction.nu (ptV K v) z₀ a) ^ m : ℂˣ) : ℂ) = 1
    rw [Units.val_pow_eq_pow_val, BaseChangeAndInduction.QuadraticCharacterInduction.nu_apply, ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast,
      pr.pow_eq_one, one_zpow])
  have n1 : BaseChangeAndInduction.nu (ptV K v) z₀ ≠ 1 := fun c => pr.ne_one hm.one_lt (BaseChangeAndInduction.QuadraticCharacterInduction.nu_eq_one.1 c)
  obtain ⟨M, _, _, s, σ, ξ, C, ok, -, hξ⟩ := a21 K m K {v, v'} η u hm inferInstance
    ⟨le_rfl, fun g hg h hh => (Gal K).mul_mem ((Gal K).mul_mem hg hh) ((Gal K).inv_mem hg)⟩ fun w hw => by
      by_cases e : w = v
      · subst e
        refine ⟨by rw [ηv]; exact BaseChangeAndInduction.nu_cont _, by rw [ηv]; exact pw, fun _ => ⟨hv, fun c => ?_⟩⟩
        rcases Finset.mem_insert.1 c with c | c
        · exact hv c
        · exact h2 (Finset.mem_singleton.1 c).symm
      · rw [η' w e]
        exact ⟨continuous_const, one_pow (M := BaseChangeAndInduction.Chr (ptV K w)) _, fun c => absurd rfl c⟩
  have l1 : BaseChangeAndInduction.lch ξ v = BaseChangeAndInduction.nu _ z₀ := (hξ v (by simp)).trans ηv
  have l2 : BaseChangeAndInduction.lch ξ v' = 1 := (hξ v' (by simp)).trans (η' v' h1)
  exact ⟨M, _, _, s, σ, ξ, C, ok, fun c => n1 (by rw [← l1]; exact (BaseChangeAndInduction.splitIn_iff AutomorphicTensorProduct.places C hm v).1 c),
    ⟨z₀, l1⟩, (BaseChangeAndInduction.splitIn_iff AutomorphicTensorProduct.places C hm v').2 l2⟩
end BaseChangeAndInduction.SelfTwistMultiplicities
end
end
section
open NumberField Filter Matrix
open scoped Classical Topology TensorProduct
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace BaseChangeAndInduction.SelfTwistMultiplicities
open AutomorphicRepresentationsGL WeilDeligneTheory DefiniteUnitaryGroup
open AutomorphicComparison (Rp GLv)
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm cl_eq)
open LocalCoefficients (chr)
variable {x : Pt} {ι : Type} [Fintype ι] [DecidableEq ι]
def cjC (s : ℂ ≃+* ℂ) (χ : BaseChangeAndInduction.Chr x) : BaseChangeAndInduction.Chr x := (Units.map s.toRingHom.toMonoidHom).comp χ
theorem conjChar_val (s : ℂ ≃+* ℂ) (χ : BaseChangeAndInduction.Chr x) (a) : ((cjC s χ a : ℂˣ) : ℂ) = s (χ a) := rfl
theorem acts_by_det_char_of_class_eq {π : Rp (GLv ι x.v)} {χ : BaseChangeAndInduction.Chr x} (h : cl π = BaseChangeAndInduction.ch χ) :
    ∃ (c : π.Y ≃ₗ[ℂ] ℂ), ∀ g y, π.π g y = (χ (GeneralLinearGroup.det g) : ℂ) • y := by
  obtain ⟨e, E, hE⟩ := cl_eq.1 h.symm
  refine ⟨E.symm, fun g y => ?_⟩
  obtain ⟨u, rfl⟩ : ∃ u : ℂ, E u = y := E.surjective y
  rw [← hE]
  show E (((χ (GeneralLinearGroup.det _) : ℂˣ) : ℂ) * u) = _
  rw [show GeneralLinearGroup.det (Units.map (Matrix.reindexAlgEquiv x.K x.K e).toMulEquiv.toMonoidHom g) =
    GeneralLinearGroup.det g from Units.ext (AutomorphicRepresentationsGL.Lc.det_reindexGL₂ e g), ← smul_eq_mul, map_smul]
theorem cl_conj {π π' : Rp (GLv ι x.v)} {χ : BaseChangeAndInduction.Chr x} (h : cl π = BaseChangeAndInduction.ch χ) {s : ℂ ≃+* ℂ} (hs : IsConjugateRep s π π') :
    cl π' = BaseChangeAndInduction.ch (cjC s χ) := by
  obtain ⟨e, E, hE⟩ := cl_eq.1 h.symm
  obtain ⟨f, f1, f2⟩ := hs
  obtain ⟨c, hc⟩ := acts_by_det_char_of_class_eq h
  let E' : ℂ ≃ₗ[ℂ] π'.Y := AddEquiv.toLinearEquiv (s.symm.toAddEquiv.trans (E.toAddEquiv.trans f)) fun z u => by
    show f (E (s.symm (z • u))) = z • f (E (s.symm u))
    rw [smul_eq_mul, map_mul, ← smul_eq_mul, map_smul, f1]; simp
  have key : ∀ (g : GLv ι x.v) (y : ℂ), f (E (s.symm (((cjC s χ (GeneralLinearGroup.det
      (Units.map (Matrix.reindexAlgEquiv x.K x.K e).toMulEquiv.toMonoidHom g)) : ℂˣ) : ℂ) * y))) =
      π'.π g (f (E (s.symm y))) := fun g y => by
    rw [← f2, hc, f1, map_mul, ← smul_eq_mul, map_smul, f1, conjChar_val]
    rw [show GeneralLinearGroup.det (Units.map (Matrix.reindexAlgEquiv x.K x.K e).toMulEquiv.toMonoidHom g) =
      GeneralLinearGroup.det g from Units.ext (AutomorphicRepresentationsGL.Lc.det_reindexGL₂ e g)]
    simp
  exact (cl_eq.2 ⟨e, E', key⟩).symm
section
variable {I : Type} [Fintype I] {Y : I → Type} [∀ i, AddCommGroup (Y i)] [∀ i, Module ℂ (Y i)]
theorem lines (c : ∀ i, Y i ≃ₗ[ℂ] ℂ) : ∃ (τ : (⨂[ℂ] i, Y i) →ₗ[ℂ] ℂ) (ε : ⨂[ℂ] i, Y i), τ ε = 1 ∧ ∀ z, z = τ z • ε := by
  let τ : (⨂[ℂ] i, Y i) →ₗ[ℂ] ℂ := PiTensorProduct.lift
    ((MultilinearMap.mkPiAlgebra ℂ I ℂ).compLinearMap fun i => (c i).toLinearMap)
  have tt : ∀ f, τ (PiTensorProduct.tprod ℂ f) = ∏ i, c i (f i) := fun f => by
    simp [τ, PiTensorProduct.lift.tprod]
  refine ⟨τ, PiTensorProduct.tprod ℂ fun i => (c i).symm 1, by simp [tt], fun z => ?_⟩
  induction z using PiTensorProduct.induction_on with
  | smul_tprod r f =>
    rw [map_smul, tt, smul_eq_mul, mul_smul, ← MultilinearMap.map_smul_univ]
    congr 2
    ext i
    exact (c i).injective (by simp)
  | add a b ha hb => rw [map_add, add_smul, ← ha, ← hb]
theorem map_scal {A : ∀ i, Y i →ₗ[ℂ] Y i} (a : I → ℂ) (h : ∀ i y, A i y = a i • y) (z : ⨂[ℂ] i, Y i) :
    PiTensorProduct.map A z = (∏ i, a i) • z := by
  induction z using PiTensorProduct.induction_on with
  | smul_tprod r f =>
    rw [map_smul, PiTensorProduct.map_tprod, smul_comm, ← MultilinearMap.map_smul_univ]
    congr 2
    ext i
    exact h i _
  | add a b ha hb => rw [map_add, smul_add, ha, hb]
end
theorem rho_int {n : ℕ} (β : SymplecticTransfer.Blocks n) (ho : Odd n) (hc : ∀ i, Fintype.card (β.B i) = 1) (i : Fin β.r) :
    ∃ k : ℤ, β.rho i = k := by
  set A := (Finset.univ.filter fun a => i < β.blk a).card with hA
  set C := (Finset.univ.filter fun a => β.blk a < i).card with hC
  have e1 : (Finset.univ.filter fun a => β.blk a = i).card = 1 := by
    rw [← hc i, Fintype.card_subtype]
  have e2 : A + C + 1 = n := by
    have d : (Finset.univ.filter fun a => i < β.blk a) ∪ (Finset.univ.filter fun a => β.blk a < i) ∪
        (Finset.univ.filter fun a => β.blk a = i) = Finset.univ := by
      ext a
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      rcases lt_trichotomy i (β.blk a) with h | h | h
      · exact .inl (.inl h)
      · exact .inr h.symm
      · exact .inl (.inr h)
    have d1 : Disjoint (Finset.univ.filter fun a => i < β.blk a) (Finset.univ.filter fun a => β.blk a < i) :=
      Finset.disjoint_filter.2 fun a _ h h' => lt_asymm h h'
    have d2 : Disjoint ((Finset.univ.filter fun a => i < β.blk a) ∪ (Finset.univ.filter fun a => β.blk a < i))
        (Finset.univ.filter fun a => β.blk a = i) := by
      refine Finset.disjoint_left.2 fun a ha hb => ?_
      have hb' := (Finset.mem_filter.1 hb).2
      rcases Finset.mem_union.1 ha with h | h
      · exact (Finset.mem_filter.1 h).2.ne hb'.symm
      · exact (Finset.mem_filter.1 h).2.ne hb'
    have := congrArg Finset.card d
    rw [Finset.card_union_of_disjoint d2, Finset.card_union_of_disjoint d1, e1] at this
    simpa using this
  obtain ⟨m, hm⟩ := ho
  refine ⟨((A : ℤ) - C) / 2, ?_⟩
  have ev : (2 : ℤ) ∣ (A : ℤ) - C := ⟨(A : ℤ) - m, by omega⟩
  obtain ⟨k, hk⟩ := ev
  rw [hk, Int.mul_ediv_cancel_left _ (by norm_num)]
  have : ((A : ℂ) - C) = 2 * k := by exact_mod_cast hk
  rw [SymplecticTransfer.Blocks.rho, ← hA, ← hC, this]
  simp
theorem s_norm (s : ℂ ≃+* ℂ) {y : x.K} (hy : y ≠ 0) (k : ℤ) : s ((‖y‖ : ℂ) ^ (k : ℂ)) = (‖y‖ : ℂ) ^ (k : ℂ) := by
  have hv : Valued.v y ≠ 0 := (Valuation.ne_zero_iff _).2 hy
  have e := SymplecticTransfer.norm_of_val (v := x.v) (x := y) (WithZero.exp_log hv).symm
  have h2 : s ((‖y‖ : ℝ) : ℂ) = ((‖y‖ : ℝ) : ℂ) := by
    rw [e]; simp only [SymplecticTransfer.qv]; push_cast; rw [map_zpow₀, map_natCast]
  rw [Complex.cpow_intCast, map_zpow₀, h2]
end BaseChangeAndInduction.SelfTwistMultiplicities
end
end
section
open NumberField Filter Matrix
open scoped Classical Topology TensorProduct
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace BaseChangeAndInduction.SelfTwistMultiplicities
open AutomorphicRepresentationsGL WeilDeligneTheory DefiniteUnitaryGroup
open AutomorphicComparison (Rp GLv ParabolicInducedSpace)
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm cl_eq)
open LocalCoefficients (chr)
variable {x : Pt} {n : ℕ}
theorem conj_iso {H : Type} [Group H] {a b c : Rp H} {s : ℂ ≃+* ℂ} (h : IsConjugateRep s a b) (h' : IsConjugateRep s a c) : AutomorphicRepresentationsGL.IsIsomorphicRep b c := by
  obtain ⟨e, e1, e2⟩ := h
  obtain ⟨f, f1, f2⟩ := h'
  refine ⟨AddEquiv.toLinearEquiv (e.symm.trans f) fun z y => ?_, fun g y => ?_⟩
  · obtain ⟨u, rfl⟩ := e.surjective y
    show f (e.symm (z • e u)) = z • f (e.symm (e u))
    obtain ⟨z', rfl⟩ := s.surjective z
    rw [← e1, e.symm_apply_apply, e.symm_apply_apply, f1]
  · obtain ⟨u, rfl⟩ := e.surjective y
    show f (e.symm (b.π g (e u))) = c.π g (f (e.symm (e u)))
    rw [← e2, e.symm_apply_apply, e.symm_apply_apply, f2]
theorem conj_trans {H : Type} [Group H] {a b c : Rp H} {s : ℂ ≃+* ℂ} (h : AutomorphicRepresentationsGL.IsIsomorphicRep a b) (h' : IsConjugateRep s b c) : IsConjugateRep s a c := by
  obtain ⟨E, e1⟩ := h
  obtain ⟨f, f1, f2⟩ := h'
  exact ⟨E.toAddEquiv.trans f, fun z y => by simp [f1], fun g y => by simp [← f2, e1]⟩
theorem class_conjRep_eq_of_class_eq {k : ℕ} {τ : Rp (GLv (Fin k) x.v)} {ρ ρ' : Rp (GLv (Fin n) x.v)} (e : cl τ = cl ρ) {s : ℂ ≃+* ℂ}
    (hs : IsConjugateRep s ρ ρ') : cl (cjR s τ) = cl ρ' := by
  obtain ⟨f, i⟩ := cl_eq.1 e
  obtain rfl : k = n := by simpa using (Fintype.card_congr f).symm
  have iso : AutomorphicRepresentationsGL.IsIsomorphicRep τ ρ := AutomorphicRepresentationsGL.ZelevinskyClassification.tr (AutomorphicRepresentationsGL.ZelevinskyClassification.sy (AutomorphicRepresentationsGL.ZelevinskyClassification.reidx_perm_iso f τ)) i
  exact LocalHarmonicAnalysis.ClassTwistDual.class_eq_of_iso (conj_iso (isConjugateRep_conjugate s τ) (conj_trans iso hs))
theorem emb_conj (ho : Odd n) {s : ℂ ≃+* ℂ} {β : SymplecticTransfer.Blocks n} {π π' : ∀ i, Rp (GLv (β.B i) x.v)} {χ : Fin β.r → BaseChangeAndInduction.Chr x}
    (h1 : ∀ i, cl (π i) = BaseChangeAndInduction.ch (χ i)) (hcard : ∀ i, Fintype.card (β.B i) = 1) (hs : ∀ i, IsConjugateRep s (π i) (π' i))
    {ρ ρ' : Rp (GLv (Fin n) x.v)} (hρ : IsConjugateRep s ρ ρ') (em : AutomorphicRepresentationsGL.Lc.Emb (ParabolicInducedSpace β π 0) ρ) :
    AutomorphicRepresentationsGL.Lc.Emb (ParabolicInducedSpace β π' 0) ρ' := by
  obtain ⟨T, Ti, Tm, Te⟩ := em
  obtain ⟨f, f1, f2⟩ := hρ
  have h1' := fun i => cl_conj (h1 i) (hs i)
  choose c hc using fun i => acts_by_det_char_of_class_eq (h1 i)
  choose c' hc' using fun i => acts_by_det_char_of_class_eq (h1' i)
  obtain ⟨τ, ε, τ1, τε⟩ := lines c
  obtain ⟨τ', ε', τ1', τε'⟩ := lines c'
  have fi : ∀ (z : ℂ) y, f.symm (z • y) = s.symm z • f.symm y := fun z y => f.injective (by simp [f1])
  have fa : ∀ y y', f.symm (y + y') = f.symm y + f.symm y' := map_add f.symm
  let T' : ρ'.Y →ₗ[ℂ] (GLv (Fin n) x.v → ⨂[ℂ] i, (π' i).Y) :=
    { toFun := fun y g => s (τ (T (f.symm y) g)) • ε'
      map_add' := fun a b => by
        funext g
        simp only [fa, map_add, Pi.add_apply, add_smul]
      map_smul' := fun z a => by
        funext g
        simp only [fi, map_smul, Pi.smul_apply, smul_eq_mul, map_mul, RingEquiv.apply_symm_apply, RingHom.id_apply,
          mul_smul] }
  have T'a : ∀ y g, T' y g = s (τ (T (f.symm y) g)) • ε' := fun _ _ => rfl
  refine ⟨T', fun a b e => ?_, fun y => ?_, fun g y => ?_⟩
  · refine f.symm.injective (Ti (funext fun g => ?_))
    have e1 := congrFun e g
    rw [T'a, T'a] at e1
    have e2 := congrArg τ' e1
    simp only [map_smul, τ1', smul_eq_mul, mul_one] at e2
    have e3 := s.injective e2
    rw [τε (T (f.symm a) g), τε (T (f.symm b) g), e3]
  · have hf := AutomorphicRepresentationsGL.Lc.mem_I.1 (Tm (f.symm y))
    refine AutomorphicRepresentationsGL.Lc.mem_I.2 ⟨SymplecticTransfer.smooth_of_eventually_rightTranslate_eq ?_, fun l p g k => ?_⟩
    · filter_upwards [hf.1.mem_nhds (show SymplecticTransfer.rt 1 (T (f.symm y)) = T (f.symm y) from funext fun g => by simp [SymplecticTransfer.rt])] with h a
      funext g
      show T' y (g * h) = T' y g
      rw [T'a, T'a, show T (f.symm y) (g * h) = T (f.symm y) g from congrFun a g]
    · have sC : s (∏ i, (‖(l i).val.det‖ : ℂ) ^ ((0 : Fin β.r → ℂ) i + β.rho i)) =
          ∏ i, (‖(l i).val.det‖ : ℂ) ^ ((0 : Fin β.r → ℂ) i + β.rho i) := by
        rw [map_prod]
        refine Finset.prod_congr rfl fun i _ => ?_
        obtain ⟨k', hk⟩ := rho_int β ho hcard i
        rw [Pi.zero_apply, zero_add, hk]
        exact s_norm s (GeneralLinearGroup.det (l i)).ne_zero k'
      rw [T'a, T'a, hf.2 l p g k]
      simp only [AutomorphicRepresentationsGL.Lc.act, LinearMap.smul_apply]
      rw [map_scal (fun i => ((χ i (GeneralLinearGroup.det (l i)) : ℂˣ) : ℂ)) (fun i y => hc i (l i) y),
        map_scal (fun i => ((cjC s (χ i) (GeneralLinearGroup.det (l i)) : ℂˣ) : ℂ)) (fun i y => hc' i (l i) y)]
      simp only [map_smul, smul_eq_mul, map_mul, sC, conjChar_val, map_prod, smul_smul]
      congr 1
      ring
  · funext h
    have e : f.symm (ρ'.π g y) = ρ.π g (f.symm y) := f.injective (by simp [f2])
    show T' (ρ'.π g y) h = T' y (h * g)
    rw [T'a, T'a, e, Te]
    rfl
theorem supp_conj (ho : Odd n) {ρ ρ' : Rp (GLv (Fin n) x.v)} (g : ρ.Good) {s : ℂ ≃+* ℂ} (hs : IsConjugateRep s ρ ρ')
    {Y : Multiset (BaseChangeAndInduction.Chr x)} (hc : ∀ χ ∈ Y, Continuous χ) (e : supp (cl ρ) = Y.map BaseChangeAndInduction.ch) :
    supp (cl ρ') = Y.map (fun χ => BaseChangeAndInduction.ch (cjC s χ)) ∧ ∀ χ ∈ Y, Continuous (cjC s χ) := by
  have h0 : 0 < dm (cl ρ) := by rw [LocalHarmonicAnalysis.LinkedSegments.dm_class_eq_card g]; simpa using ho.pos
  obtain ⟨M, hM, hE⟩ := LocalHarmonicAnalysis.LinkedSegments.cs h0
  have sM := hE.sq.supp_eq_of_subquotient_supercuspidal hM
  obtain ⟨n₀, ρ₀, β, π, g₀, e₀, ⟨dg, dl⟩, em⟩ := hE
  obtain rfl : n₀ = n := by
    have := (LocalHarmonicAnalysis.LinkedSegments.dm_class_eq_card g₀).symm.trans ((congrArg dm e₀).trans (LocalHarmonicAnalysis.LinkedSegments.dm_class_eq_card g))
    simpa using this
  obtain ⟨f₀, i₀⟩ := cl_eq.1 e₀
  have iso : AutomorphicRepresentationsGL.IsIsomorphicRep ρ₀ ρ := AutomorphicRepresentationsGL.ZelevinskyClassification.tr (AutomorphicRepresentationsGL.ZelevinskyClassification.sy (AutomorphicRepresentationsGL.ZelevinskyClassification.reidx_perm_iso f₀ ρ₀)) i₀
  rw [e] at sM
  have mem : ∀ i, cl (π i) ∈ Y.map BaseChangeAndInduction.ch := fun i => by
    rw [sM, ← dl]; exact Multiset.mem_coe.2 (List.mem_ofFn.2 ⟨i, rfl⟩)
  have ex : ∀ i, ∃ χ ∈ Y, BaseChangeAndInduction.ch χ = cl (π i) := fun i => by simpa using mem i
  choose χ χY χe using ex
  have hcard : ∀ i, Fintype.card (β.B i) = 1 := fun i => by
    rw [← LocalHarmonicAnalysis.LinkedSegments.dm_class_eq_card (dg i), ← χe i]; exact BaseChangeAndInduction.dim_charClass (hc _ (χY i))
  let π' := fun i => cjR s (π i)
  have hs' := fun i => isConjugateRep_conjugate s (π i)
  have em' := emb_conj ho (fun i => (χe i).symm) hcard hs' (isConjugateRep_conjugate s ρ₀) em
  have gπ : ∀ i, (π' i).Good := fun i => good_aut (hs' i) (dg i)
  have g₀' : (cjR s ρ₀).Good := good_aut (isConjugateRep_conjugate s ρ₀) g₀
  have sq : LocalHarmonicAnalysis.LinkedSegments.ClassSubquotientOfProduct (cl (cjR s ρ₀)) (List.ofFn fun i => cl (π' i)) :=
    ⟨_, cjR s ρ₀, β, π', g₀', rfl, ⟨gπ, rfl⟩, AutomorphicRepresentationsGL.Lc.Emb.subquotient_of_embedding em'⟩
  have sp := sq.supp_eq_of_subquotient_supercuspidal fun c m => by
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 m
    exact BaseChangeAndInduction.cuspidal_of_rank_eq_one ((LocalHarmonicAnalysis.LinkedSegments.dm_class_eq_card (gπ i)).trans (hcard i))
  have e1 : cl ρ' = cl (cjR s ρ₀) := (class_conjRep_eq_of_class_eq e₀ hs).symm
  rw [e1, sp]
  have e2 : Y = Finset.univ.val.map χ := Multiset.map_injective BaseChangeAndInduction.charClass_injective (by
    rw [sM, ← dl, Multiset.map_map, Fin.univ_val_map]
    exact congrArg _ (congrArg List.ofFn (funext fun i => (χe i).symm)))
  refine ⟨?_, fun χ' m => ?_⟩
  · rw [e2, Multiset.map_map, Fin.univ_val_map]
    exact congrArg _ (congrArg List.ofFn (funext fun i => cl_conj (χe i).symm (hs' i)))
  · rw [e2] at m
    obtain ⟨i, -, rfl⟩ := Multiset.mem_map.1 m
    obtain ⟨χ₂, c₂, e₂⟩ := BaseChangeAndInduction.exists_charClass_of_dim_eq_one ((LocalHarmonicAnalysis.LinkedSegments.dm_class_eq_card (gπ i)).trans (hcard i))
    rw [BaseChangeAndInduction.charClass_injective (e₂.trans (cl_conj (χe i).symm (hs' i))) |>.symm]
    exact c₂
end BaseChangeAndInduction.SelfTwistMultiplicities
end
end
section
open scoped Classical Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField Filter
open AutomorphicRepresentationsGL (Cusp Hecke CycExt incl)
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm)
open AutomorphicTensorProduct (Isob WBC IsWeakAutomorphicInduction isobaricSupport satI SphI und fd cf localComponentClass)
open WeilDeligneTheory (ptV)
open PolarisedDeformation
open BaseChangeAndInduction.CharacterScalarProductTower (Hy uniq trans exists_weakBaseChange_tower₂ pull_inj unramified_lch_of_unramified_step unitary_singleton_of_unitary₃)
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace BaseChangeAndInduction.SelfTwistMultiplicities
variable {K K' : Fld} [NumberField K] [NumberField K'] {n : ℕ}
theorem clz [IsCMField K] (hC : UnitaryBaseChange.ClozelU) {π : Cusp K (Fin n)} {P₁ : Ideal Zb} (rg : Rg π) (spl : Spl K P₁) (sc : IsSupercuspidalAt₂ π P₁)
    (s : ℂ ≃+* ℂ) : ∃ π' : Cusp K (Fin n), π'.Unitary ∧ (∀ v, AutomorphyLiftingStatement.conjPlace K v ≠ v → DefiniteUnitaryGroup.IsConjugateRep s (π.loc v) (π'.loc v)) ∧
      ∀ v : AutomorphicTensorProduct.Pl K, ((π'.loc v).Sph ↔ (π.loc v).Sph) ∧ ((π.loc v).Sph → AutomorphicTensorProduct.sat (π'.loc v) = (AutomorphicTensorProduct.sat (π.loc v)).map s) := by
  obtain ⟨_, u⟩ := fd_cm K rg.fd
  obtain ⟨un, _, cs⟩ := rg.conjSelfDual₂
  obtain ⟨a, ha⟩ := rg.ra
  obtain ⟨hP₁, cu⟩ := sc
  have spv : ∀ v : AutomorphicTensorProduct.Pl K, AutomorphyLiftingStatement.conjPlace K v = v → (π.loc v).Sph := fun v hv => by
    have e := ka.place_point_of_place v
    rcases rg.gd _ (WeilDeligneTheory.ptV K v).max with h | ⟨_, h⟩
    · have := (ke.spl_iff K _ (WeilDeligneTheory.ptV K v).max).1 h
      rw [e] at this
      exact absurd ((UnitaryLift.tUnrE K).2 v |>.trans hv) this
    · rwa [e] at h
  obtain ⟨h1, -⟩ := hC K n π a ((UnitaryLift.tUnrE K).1 u) rg.odd rg.one un cs ha
    ⟨(pt K P₁ hP₁).v, by
      have : AutomorphicTensorProduct.cv _ ≠ _ := (ke.spl_iff K _ hP₁).1 spl
      exact fun h => this (((UnitaryLift.tUnrE K).2 _).trans h),
      ⟨by have := rg.one; omega, BaseChangeAndInduction.CuspFormLocalComponents₂.loc_good π _, LocalHarmonicAnalysis.LinkedSegments.Cu.sc cu⟩⟩ spv
  obtain ⟨π', un', cs', w', c1, c2⟩ := h1 s
  refine ⟨π', un', c1, fun v => ?_⟩
  by_cases hs : AutomorphyLiftingStatement.conjPlace K v = v
  · have s' := spv _ hs
    obtain ⟨α, hα⟩ := RankinSelbergTheory.hecke_ex (BaseChangeAndInduction.CuspFormLocalComponents₂.loc_good π _) s'
    have hβ := c2 _ hs α hα
    refine ⟨iff_of_true hβ.1 s', fun _ => ?_⟩
    rw [AutomorphicTensorProduct.sat_of_hecke hα, AutomorphicTensorProduct.sat_of_hecke hβ, Multiset.map_map]
  · have c := c1 _ hs
    refine ⟨⟨fun h => ?_, fun h => (kc.sat_conj s π π' rg.odd c h).1⟩, fun h => (kc.sat_conj s π π' rg.odd c h).2⟩
    obtain ⟨e, e1, e2⟩ := c
    obtain ⟨y, y0, hy⟩ := h
    refine ⟨e.symm y, fun z => y0 (by simpa using congrArg e z), fun k hk => e.injective ?_⟩
    rw [e2, e.apply_symm_apply, hy k hk]
theorem place_ne_and_ne_conj_of_not_same [IsCMField K] {P P' : Ideal Zb} (hP : P.IsMaximal) (hP' : P'.IsMaximal) (h : ¬ Same (kp K) P P') :
    ((pt K P' hP').v : AutomorphicTensorProduct.Pl K) ≠ (pt K P hP).v ∧ ((pt K P' hP').v : AutomorphicTensorProduct.Pl K) ≠ AutomorphicTensorProduct.cv (k := K) (pt K P hP).v := by
  have := hP
  have := hP'
  have le : Gal K ≤ Gal (kp K) := Gal_anti inf_le_left
  obtain ⟨s, hs, hk⟩ := AutomorphicTensorProduct.GrunwaldSplitAuxiliaryPlaces.exists_s K
  have hs' : s ∈ Gal (kp K) := by rw [← kb.maximalReal_eq_maximalReal K]; exact hs
  refine ⟨fun c => h ?_, fun c => h ?_⟩
  · obtain ⟨g, hg, e⟩ := trans_primes K P P' (congrArg IsDedekindDomain.HeightOneSpectrum.asIdeal c).symm
    exact ⟨g, le hg, e⟩
  · have hm := WeilDeligneTheory.max_smul s hP
    have e := kb.place_smul_eq_conj_of_not_mem_gal hs' hk P hP hm
    obtain ⟨g, hg, e2⟩ := trans_primes K (s • P) P' (congrArg IsDedekindDomain.HeightOneSpectrum.asIdeal (c.trans e.symm)).symm
    exact ⟨g * s, mul_mem (le hg) hs', by rw [mul_smul]; exact e2⟩
end BaseChangeAndInduction.SelfTwistMultiplicities
end
end
section
open scoped Classical Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField Filter
open AutomorphicRepresentationsGL (Cusp Hecke CycExt incl)
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm)
open AutomorphicTensorProduct (Isob WBC IsWeakAutomorphicInduction isobaricSupport satI SphI und fd cf localComponentClass)
open WeilDeligneTheory (ptV)
open PolarisedDeformation
open BaseChangeAndInduction.CharacterScalarProductTower (Hy uniq trans exists_weakBaseChange_tower₂ pull_inj unramified_lch_of_unramified_step unitary_singleton_of_unitary₃)
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace BaseChangeAndInduction.SelfTwistMultiplicities
variable {K K' : Fld} [NumberField K] [NumberField K'] {n m : ℕ}
theorem supercuspidal_localComponentClass₂ {π : Cusp K (Fin n)} {P : Ideal Zb} {hP : P.IsMaximal} (h0 : 0 < n) (c : Cu (clP π P hP)) : Cu (localComponentClass π (pt K P hP).v) := by
  have : Nonempty (Fin n) := ⟨⟨0, h0⟩⟩
  exact LocalHarmonicAnalysis.LinkedSegments.isSupercuspidalClass_of_supercuspidal (x := ptV K (pt K P hP).v) inferInstance (BaseChangeAndInduction.CuspFormLocalComponents₂.loc_good π _) (LocalHarmonicAnalysis.LinkedSegments.Cu.sc c)
theorem setup (S : Hy) (hUp : PolarisedDeformation.K.Up) (a21 : AutomorphicTensorProduct.GrunwaldWangPrimeDegreeSplit) [IsCMField K] (hm : m.Prime) (π : Cusp K (Fin m)) {P P' : Ideal Zb}
    (hP : P.IsMaximal) (rg : Rg π) (spl : Spl K P) (spl' : Spl K P') (sc' : IsSupercuspidalAt₂ π P') (far : ¬ Same (kp K) P P') :
    ∃ (M : Fld) (_ : NumberField M) (_ : IsCMField M) (s : G) (σ : M ≃+* M) (ξ : Hecke K) (C : CycExt K M m s σ ξ)
      (Φ : Cusp M (Fin m)), AutomorphicTensorProduct.IsUnramifiedCMField M ∧ Step m K M ∧ ¬ AutomorphicTensorProduct.SplitIn C.le (pt K P hP).v ∧ BaseChangeAndInduction.QuadraticCharacterInduction.Unr (BaseChangeAndInduction.lch ξ (pt K P hP).v) ∧
      Ine P ⊓ Gal K ≤ Gal M ∧ Φ.Unitary ∧ WBC C.le {cf π hm.pos} {cf Φ hm.pos} ∧ Rg Φ ∧ Spl M P ∧ Spl M P' ∧ IsSupercuspidalAt₂ Φ P' := by
  obtain ⟨hP', cu⟩ := id sc'
  have cu' := supercuspidal_localComponentClass₂ hm.pos cu
  obtain ⟨_, u⟩ := fd_cm K rg.fd
  have hv : AutomorphicTensorProduct.Split (k := K) (pt K P hP).v := (ke.spl_iff K P hP).1 spl
  obtain ⟨f1, f2⟩ := place_ne_and_ne_conj_of_not_same hP hP' far
  obtain ⟨M, _, _, s, σ, ξ, C, ok, ns, un, sp'⟩ := ex_M a21 u hm hv f1 f2
  have st := step_of_cyc C hm ok rg.fd
  have u' := ok.1
  have un0 := rg.conjSelfDual₂.1
  obtain ⟨A', uA', b, ex⟩ := S.bc K M m s σ ξ C hm u u' {cf π hm.pos} (unitary_singleton_of_unitary₃ hm.pos un0)
  have hw' : und C.le (pt M P' hP').v = (pt K P' hP').v := ka.under_place_point C.le P' hP'
  obtain ⟨ε, hε⟩ := BaseChangeAndInduction.exists_isSplitCompletionIso_of_splitIn AutomorphicTensorProduct.places C hm hw' sp'
  have e1 := ex _ _ ε hε
  rw [isobaricSupport_singleton_cusp, cu'.supp] at e1
  have c1 : Multiset.card (isobaricSupport A' (pt M P' hP').v) = 1 := by rw [e1]; simp
  have rk := ((S.wops K M C.le {cf π hm.pos} {cf π hm.pos} A' A').2 b).2.1
  have cle : Multiset.card A' ≤ 1 := by
    have e2 : Multiset.card (isobaricSupport A' (pt M P' hP').v) =
        (A'.map fun x => Multiset.card (supp (localComponentClass x.f (pt M P' hP').v))).sum := by
      simp [isobaricSupport, Multiset.card_bind]
    have := Multiset.sum_map_le_sum_map (s := A') (fun _ => 1)
      (fun x => Multiset.card (supp (localComponentClass x.f (pt M P' hP').v))) fun x _ => by
        have d0 : 0 < dm (localComponentClass x.f (pt M P' hP').v) := by
          rw [show dm (localComponentClass x.f (pt M P' hP').v) = x.rk from
            (LocalHarmonicAnalysis.LinkedSegments.dm_class_eq_card (x := ptV M (pt M P' hP').v) (BaseChangeAndInduction.CuspFormLocalComponents₂.loc_good x.f _)).trans (by simp)]
          exact x.2
        have := (LocalHarmonicAnalysis.LinkedSegments.ex_supp d0).2
        rcases Multiset.empty_or_exists_mem (supp (localComponentClass x.f (pt M P' hP').v)) with z | ⟨y, hy⟩
        · rw [z] at this; simp at this; omega
        · exact Multiset.card_pos_iff_exists_mem.2 ⟨y, hy⟩
    rw [← e2, c1] at this
    simpa using this
  have c0 : Multiset.card A' ≠ 0 := fun c => by
    rw [Multiset.card_eq_zero.1 c] at rk
    simp [AutomorphicTensorProduct.rank] at rk
    exact hm.ne_zero rk.symm
  obtain ⟨x, rfl⟩ := Multiset.card_eq_one.1 (by omega : Multiset.card A' = 1)
  obtain ⟨⟨k, Φ⟩, hk⟩ := x
  obtain rfl : k = m := by simpa [AutomorphicTensorProduct.rank] using rk
  have uΦ : Φ.Unitary := uA' _ (Multiset.mem_singleton_self _)
  obtain ⟨fdM, -, -, -, rgu, -, lc⟩ := hUp k K M π Φ rg.fd (Relation.ReflTransGen.single ⟨k, st⟩) un0 uΦ ⟨C.le, hm.pos, b⟩
  have hl : loc K P' ≤ Gal M := by
    have := (ke.splitIn_iff K M P' hP' C.le).1 sp' 1 (one_mem _)
    simpa using this
  have uI : AutomorphicTensorProduct.UnrIn C.le (pt K P hP).v := (AutomorphicTensorProduct.places K M k s σ ξ C hm (pt K P hP).v).2.2.2.1.2
    ((ClassFieldsTheory.D.cond_zero (AutomorphicRepresentationsGL.Hecke.loc_cont ξ _)).2 (BaseChangeAndInduction.QuadraticCharacterInduction.unr_iff.1 un))
  exact ⟨M, _, _, s, σ, ξ, C, Φ, u', st, ns, un, BaseChangeAndInduction.Q.inertia_inf_le_of_unramifiedIn C.le uI rfl, uΦ, b, rgu rg, (lc P).1 spl, (lc P').1 spl',
    (lc P').2.2.2.2.2.2.2.2 hl |>.2.1 sc'⟩
end BaseChangeAndInduction.SelfTwistMultiplicities
end
end
section
open scoped Classical Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField Filter
open AutomorphicRepresentationsGL (Cusp Hecke CycExt incl)
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm)
open AutomorphicTensorProduct (Isob WBC IsWeakAutomorphicInduction isobaricSupport satI SphI und fd cf localComponentClass)
open WeilDeligneTheory (ptV)
open PolarisedDeformation
open BaseChangeAndInduction.CharacterScalarProductTower (Hy uniq trans exists_weakBaseChange_tower₂ pull_inj unramified_lch_of_unramified_step unitary_singleton_of_unitary₃)
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace BaseChangeAndInduction.SelfTwistMultiplicities
variable {K M : Fld} [NumberField K] [NumberField M] [IsCMField K] [IsCMField M] {m : ℕ} {s : G} {σ : M ≃+* M} {ξ : Hecke K}
structure Cx (C : CycExt K M m s σ ξ) (P : Ideal Zb) (hP : P.IsMaximal) : Prop where
  hm : m.Prime
  u : AutomorphicTensorProduct.IsUnramifiedCMField K
  u' : AutomorphicTensorProduct.IsUnramifiedCMField M
  st : Step m K M
  ns : ¬ AutomorphicTensorProduct.SplitIn C.le (pt K P hP).v
  un : BaseChangeAndInduction.QuadraticCharacterInduction.Unr (BaseChangeAndInduction.lch ξ (pt K P hP).v)
variable {C : CycExt K M m s σ ξ} {P : Ideal Zb} {hP : P.IsMaximal}
theorem Cx.und (c : Cx C P hP) : und C.le (pt M P hP).v = (pt K P hP).v := ka.under_place_point C.le P hP
theorem Cx.ov (c : Cx C P hP) : BaseChangeAndInduction.ov C.le (pt K P hP).v = {(pt M P hP).v} := by
  obtain ⟨w', hw'⟩ := (BaseChangeAndInduction.not_splitIn_iff_placesOver_eq_singleton AutomorphicTensorProduct.places C c.hm _).1 c.ns
  have := Finset.mem_singleton.1 (hw' ▸ BaseChangeAndInduction.mem_placesOver₆.2 c.und)
  rw [hw', this]
theorem Cx.pw (c : Cx C P hP) : BaseChangeAndInduction.lch ξ (pt K P hP).v ^ m = 1 := BaseChangeAndInduction.localCharacter_pow_degree_eq_one AutomorphicTensorProduct.places C c.hm _
variable (S : Hy)
include S
theorem Cx.no_link (c : Cx C P hP) {π₁ : Cusp K (Fin m)} {Φ₁ : Cusp M (Fin m)} (u₁ : π₁.Unitary) (u₂ : Φ₁.Unitary)
    (b : WBC C.le {cf π₁ c.hm.pos} {cf Φ₁ c.hm.pos}) (cu : Cu (localComponentClass π₁ (pt K P hP).v)) {z : ℂ}
    (hz : BaseChangeAndInduction.nu (ptV K (pt K P hP).v) z ^ m ≠ 1) (μ : BaseChangeAndInduction.Chr (ptV M (pt M P hP).v)) (cμ : Continuous μ)
    (h1 : BaseChangeAndInduction.ch μ ∈ supp (localComponentClass Φ₁ (pt M P hP).v)) : BaseChangeAndInduction.ch (μ * BaseChangeAndInduction.nu _ z) ∉ supp (localComponentClass Φ₁ (pt M P hP).v) := fun h2 => by
  have k := (((S.locN K M m s σ ξ C c.hm _ _ c.ov).1 {cf π₁ c.hm.pos} {cf Φ₁ c.hm.pos} (unitary_singleton_of_unitary₃ _ u₁) (unitary_singleton_of_unitary₃ _ u₂) b).2.2
    {cf π₁ c.hm.pos} {cf Φ₁ c.hm.pos} (BaseChangeAndInduction.nu _ z) (unitary_singleton_of_unitary₃ _ u₁) (unitary_singleton_of_unitary₃ _ u₂) (BaseChangeAndInduction.nu_cont z) b).1
  rw [isobaricSupport_singleton_cusp, isobaricSupport_singleton_cusp, cu.supp, BaseChangeAndInduction.characterCompNorm_nu c.und] at k
  have ne : BaseChangeAndInduction.ip (supp (localComponentClass Φ₁ (pt M P hP).v)) ((supp (localComponentClass Φ₁ (pt M P hP).v)).map (BaseChangeAndInduction.tw (BaseChangeAndInduction.nu _ z))) ≠ 0 :=
    BaseChangeAndInduction.CharacterScalarProductTower.inner_ne_zero_iff.2 ⟨_, h2, Multiset.mem_map.2 ⟨_, h1, by
      rw [BaseChangeAndInduction.twist_charClass]; congr 1; exact MonoidHom.ext fun a => mul_comm _ _⟩⟩
  rw [k] at ne
  obtain ⟨j, hj, e⟩ := Finset.exists_ne_zero_of_sum_ne_zero ne
  obtain ⟨x, hx, hx'⟩ := BaseChangeAndInduction.CharacterScalarProductTower.inner_ne_zero_iff.1 e
  obtain rfl := Multiset.mem_singleton.1 hx
  have e2 : localComponentClass π₁ (pt K P hP).v = BaseChangeAndInduction.tw (BaseChangeAndInduction.nu _ z * BaseChangeAndInduction.lch ξ _ ^ j) (localComponentClass π₁ (pt K P hP).v) := by simpa using hx'
  have dma : dm (localComponentClass π₁ (pt K P hP).v) = m :=
    (LocalHarmonicAnalysis.LinkedSegments.dm_class_eq_card (x := ptV K (pt K P hP).v) (BaseChangeAndInduction.CuspFormLocalComponents₂.loc_good π₁ _)).trans (by simp)
  have cc := BaseChangeAndInduction.cc_tw (x := ptV K (pt K P hP).v) (χ := BaseChangeAndInduction.nu _ z * BaseChangeAndInduction.lch ξ _ ^ j)
    ((BaseChangeAndInduction.nu_cont z).mul ((AutomorphicRepresentationsGL.Hecke.loc_cont ξ _).pow j)) (a := localComponentClass π₁ (pt K P hP).v) (by rw [dma]; exact c.hm.pos)
  rw [← e2, dma] at cc
  refine hz (MonoidHom.ext fun b => ?_)
  have e3 := DFunLike.congr_fun cc b
  set χ₁ : BaseChangeAndInduction.Chr (ptV K (pt K P hP).v) := BaseChangeAndInduction.nu _ z * BaseChangeAndInduction.lch ξ (pt K P hP).v ^ j with hχ₁
  have e4 : (χ₁ ^ m) b * BaseChangeAndInduction.cc (localComponentClass π₁ (pt K P hP).v) b = 1 * BaseChangeAndInduction.cc (localComponentClass π₁ (pt K P hP).v) b := by
    rw [one_mul]; exact e3.symm
  have e5 : (χ₁ ^ m) b = 1 := mul_right_cancel e4
  have e6 : (BaseChangeAndInduction.lch ξ (pt K P hP).v b) ^ m = 1 := DFunLike.congr_fun c.pw b
  show (BaseChangeAndInduction.nu (ptV K (pt K P hP).v) z b) ^ m = 1
  have e7 : (χ₁ ^ m) b = (BaseChangeAndInduction.nu (ptV K (pt K P hP).v) z b) ^ m * ((BaseChangeAndInduction.lch ξ (pt K P hP).v b) ^ m) ^ j := by
    show ((BaseChangeAndInduction.nu (ptV K (pt K P hP).v) z b) * (BaseChangeAndInduction.lch ξ (pt K P hP).v b) ^ j) ^ m = _
    rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm j]
  rw [e7, e6, one_pow, mul_one] at e5
  exact e5
omit S in
theorem nu_ne {x : WeilDeligneTheory.Pt} {z : ℂ} (hz : z = 1 ∨ z = -1) (hm : 0 < m) : BaseChangeAndInduction.nu x z ^ m ≠ 1 := fun c => by
  have e := congrArg Units.val (DFunLike.congr_fun c (SymplecticTransfer.unif x.v))
  have e2 : (((SymplecticTransfer.qv x.v : ℝ) : ℂ) ^ (-z)) ^ m = 1 := by simpa [BaseChangeAndInduction.QuadraticCharacterInduction.nu_unif] using e
  have q1 := SymplecticTransfer.one_lt_residueCard₇ x.v
  have e3 : ‖(((SymplecticTransfer.qv x.v : ℝ) : ℂ) ^ (-z))‖ = 1 := Complex.norm_eq_one_of_pow_eq_one e2 hm.ne'
  rcases hz with rfl | rfl
  · rw [Complex.cpow_neg_one, norm_inv, Complex.norm_real, Real.norm_of_nonneg (by linarith)] at e3
    have := inv_eq_one.1 e3
    linarith
  · rw [neg_neg, Complex.cpow_one, Complex.norm_real, Real.norm_of_nonneg (by linarith)] at e3
    linarith
theorem Cx.exists_characters_lift_bounded (c : Cx C P hP) (gl : BaseChangeAndInduction.Glob) (exf : BaseChangeAndInduction.LocalExponentBounds) (dv : BaseChangeAndInduction.DivLoc) {π₁ : Cusp K (Fin m)} {Φ₁ : Cusp M (Fin m)}
    (u₁ : π₁.Unitary) (u₂ : Φ₁.Unitary) (b : WBC C.le {cf π₁ c.hm.pos} {cf Φ₁ c.hm.pos}) (cu : Cu (localComponentClass π₁ (pt K P hP).v))
    (dmb : ∀ y ∈ supp (localComponentClass Φ₁ (pt M P hP).v), ∃ χ : BaseChangeAndInduction.Chr (ptV M (pt M P hP).v), Continuous χ ∧ BaseChangeAndInduction.ch χ = y) :
    ∃ Y : Multiset (BaseChangeAndInduction.Chr (ptV M (pt M P hP).v)), supp (localComponentClass Φ₁ (pt M P hP).v) = Y.map BaseChangeAndInduction.ch ∧ Multiset.card Y = m ∧
      ∀ χ ∈ Y, Continuous χ ∧ ∃ z : ℂ, |z.re| < 1 / 2 ∧ ∀ a, ‖(χ a : ℂ)‖ = ‖(BaseChangeAndInduction.nu _ z a : ℂ)‖ := by
  choose! f hf using dmb
  have dma : dm (localComponentClass Φ₁ (pt M P hP).v) = m :=
    (LocalHarmonicAnalysis.LinkedSegments.dm_class_eq_card (x := ptV M (pt M P hP).v) (BaseChangeAndInduction.CuspFormLocalComponents₂.loc_good Φ₁ _)).trans (by simp)
  have e1 : (supp (localComponentClass Φ₁ (pt M P hP).v)).map (fun y => BaseChangeAndInduction.ch (f y)) = supp (localComponentClass Φ₁ (pt M P hP).v) := by
    conv_rhs => rw [← Multiset.map_id (supp (localComponentClass Φ₁ (pt M P hP).v))]
    exact Multiset.map_congr rfl fun y m => (hf y m).2
  refine ⟨(supp (localComponentClass Φ₁ (pt M P hP).v)).map f, by rw [Multiset.map_map]; exact e1.symm, ?_, fun χ m' => ?_⟩
  · have := (LocalHarmonicAnalysis.LinkedSegments.ex_supp (φ := localComponentClass Φ₁ (pt M P hP).v) (by rw [dma]; exact c.hm.pos)).2
    rw [dma, Multiset.map_congr rfl fun y m => (?_ : dm y = 1)] at this
    · simpa using this.symm
    · rw [← (hf y m).2]; exact BaseChangeAndInduction.dim_charClass (hf y m).1
  · obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.1 m'
    have cf' := (hf y hy).1
    have h1 : BaseChangeAndInduction.ch (f y) ∈ supp (localComponentClass Φ₁ (pt M P hP).v) := by rw [(hf y hy).2]; exact hy
    refine ⟨cf', kd2.exp_bd gl exf dv (π := cf Φ₁ c.hm.pos) u₂ cf' h1 ?_ ?_⟩
    · exact c.no_link S u₁ u₂ b cu (nu_ne (.inl rfl) c.hm.pos) _ cf' h1
    · exact c.no_link S u₁ u₂ b cu (nu_ne (.inr rfl) c.hm.pos) _ cf' h1
end BaseChangeAndInduction.SelfTwistMultiplicities
end
end
section
open scoped Classical Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField Filter
open AutomorphicRepresentationsGL (Cusp Hecke CycExt incl)
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm)
open AutomorphicTensorProduct (Isob WBC IsWeakAutomorphicInduction isobaricSupport satI SphI und fd cf localComponentClass)
open WeilDeligneTheory (ptV)
open PolarisedDeformation
open BaseChangeAndInduction.CharacterScalarProductTower (Hy uniq trans exists_weakBaseChange_tower₂ pull_inj unramified_lch_of_unramified_step unitary_singleton_of_unitary₃)
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace BaseChangeAndInduction.SelfTwistMultiplicities
variable {K M : Fld} [NumberField K] [NumberField M] [IsCMField K] [IsCMField M] {m : ℕ} {s : G} {σ : M ≃+* M} {ξ : Hecke K}
variable {C : CycExt K M m s σ ξ} {P : Ideal Zb} {hP : P.IsMaximal}
theorem weilChar_conjChar (x : WeilDeligneTheory.Pt) (s : ℂ ≃+* ℂ) (χ : BaseChangeAndInduction.Chr x) (g : G) : WeilDeligneTheory.chQ x (cjC s χ) g = s (WeilDeligneTheory.chQ x χ g) := by
  unfold WeilDeligneTheory.chQ WeilDeligneTheory.subgroupExtendByZero₃
  split_ifs
  · rfl
  · simp
variable (S : Hy)
include S
theorem Cx.eta_fix (c : Cx C P hP) {π : Cusp K (Fin m)} (u : π.Unitary) (cu : Cu (localComponentClass π (pt K P hP).v))
    {X : Multiset (G → ℂ)} (pot : IsPotentiallyPrincipalSeries π P X) (card : Multiset.card X = m) :
    BaseChangeAndInduction.tw (BaseChangeAndInduction.lch ξ (pt K P hP).v) (localComponentClass π (pt K P hP).v) = localComponentClass π (pt K P hP).v := by
  obtain ⟨K₁, _, h₁, hn, A₁, t₁, i₁, uA₁, b₁, ps⟩ := pot
  obtain ⟨hP₁, Y, e, -, rel⟩ := kb3.exists_principalSeriesAtPoint_of_unlinked ps
  exact self_twist S t₁ h₁ P hP₁ i₁ c.hm π u uA₁ b₁ rfl cu e ((Multiset.card_eq_card_of_rel rel).trans card) _ c.un c.pw
theorem Cx.ps_of (c : Cx C P hP) (loc2 : BaseChangeAndInduction.LocBC2) {π : Cusp K (Fin m)} {Φ : Cusp M (Fin m)} (u₁ : π.Unitary) (u₂ : Φ.Unitary)
    (b : WBC C.le {cf π c.hm.pos} {cf Φ c.hm.pos}) (cu : Cu (localComponentClass π (pt K P hP).v))
    (tw : BaseChangeAndInduction.tw (BaseChangeAndInduction.lch ξ (pt K P hP).v) (localComponentClass π (pt K P hP).v) = localComponentClass π (pt K P hP).v) :
    ∀ y ∈ supp (localComponentClass Φ (pt M P hP).v), ∃ χ : BaseChangeAndInduction.Chr (ptV M (pt M P hP).v), Continuous χ ∧ BaseChangeAndInduction.ch χ = y := fun y hy => by
  obtain ⟨B, b1, -, -, -, b5⟩ := loc2 K M m s σ ξ C c.hm c.u c.u' _ _ c.ov
  have e := b1 {cf π c.hm.pos} {cf Φ c.hm.pos} (unitary_singleton_of_unitary₃ _ u₁) (unitary_singleton_of_unitary₃ _ u₂) b
  rw [isobaricSupport_singleton_cusp, isobaricSupport_singleton_cusp, cu.supp, Multiset.singleton_bind] at e
  rw [e] at hy
  have k := (b5 _ cu).2.2 tw y hy
  have dma : dm (localComponentClass π (pt K P hP).v) = m :=
    (LocalHarmonicAnalysis.LinkedSegments.dm_class_eq_card (x := ptV K (pt K P hP).v) (BaseChangeAndInduction.CuspFormLocalComponents₂.loc_good π _)).trans (by simp)
  rw [dma] at k
  exact BaseChangeAndInduction.exists_charClass_of_dim_eq_one (Nat.eq_of_mul_eq_mul_left c.hm.pos (by rw [← k, mul_one]))
theorem Cx.rel (c : Cx C P hP) (loc2 : BaseChangeAndInduction.LocBC2) (gl : BaseChangeAndInduction.Glob) (exf : BaseChangeAndInduction.LocalExponentBounds) (dv : BaseChangeAndInduction.DivLoc) (hK : Fd K)
    {π : Cusp K (Fin m)} {Φ : Cusp M (Fin m)} (u₁ : π.Unitary) (u₂ : Φ.Unitary)
    (b : WBC C.le {cf π c.hm.pos} {cf Φ c.hm.pos}) (ine : Ine P ⊓ Gal K ≤ Gal M) (cu : Cu (localComponentClass π (pt K P hP).v))
    {X : Multiset (G → ℂ)} (pot : IsPotentiallyPrincipalSeries π P X) (card : Multiset.card X = m) :
    ∃ Y : Multiset (BaseChangeAndInduction.Chr (ptV M (pt M P hP).v)), supp (localComponentClass Φ (pt M P hP).v) = Y.map BaseChangeAndInduction.ch ∧ (∀ χ ∈ Y, Continuous χ) ∧
      Multiset.Rel (fun χ ξ' => ∀ g ∈ Ine P ⊓ Gal K, WeilDeligneTheory.chQ (pt M P hP) χ g = ξ' g) Y X := by
  obtain ⟨Y, e, cY, bd⟩ := c.exists_characters_lift_bounded S gl exf dv u₁ u₂ b cu (c.ps_of S loc2 u₁ u₂ b cu (c.eta_fix S u₁ cu pot card))
  refine ⟨Y, e, fun χ m => (bd χ m).1, ?_⟩
  have psv : kb3.IsobaricPrincipalSeriesAtPoint {cf Φ c.hm.pos} P hP (Y.map fun χ g => WeilDeligneTheory.chQ (pt M P hP) χ g) :=
    ⟨Y, by rw [isobaricSupport_singleton_cusp]; exact e, bd, Multiset.rel_map_right.2 (Multiset.rel_refl_of_refl_on fun _ _ _ _ => rfl)⟩
  have pot₀ : IsPotentiallyPrincipalSeries π P (Y.map fun χ g => WeilDeligneTheory.chQ (pt M P hP) χ g) :=
    ⟨M, _, C.le, c.hm.pos, {cf Φ c.hm.pos}, Relation.ReflTransGen.single ⟨m, c.st⟩, ine, unitary_singleton_of_unitary₃ _ u₂, b, kb3.unlinkedIsobaric_of_principalSeriesAtPoint psv⟩
  have r := BaseChangeAndInduction.CharacterScalarProductTower.inertialChars_potentialPrincipalSeries_unique S hK pot₀ pot
  exact Multiset.rel_map_left.1 r
end BaseChangeAndInduction.SelfTwistMultiplicities
end
end
section
open scoped Classical Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField Filter
open AutomorphicRepresentationsGL (Cusp Hecke CycExt incl)
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm)
open AutomorphicTensorProduct (Isob WBC IsWeakAutomorphicInduction isobaricSupport satI SphI und fd cf localComponentClass)
open WeilDeligneTheory (ptV)
open PolarisedDeformation
open BaseChangeAndInduction.CharacterScalarProductTower (Hy uniq trans exists_weakBaseChange_tower₂ pull_inj unramified_lch_of_unramified_step unitary_singleton_of_unitary₃)
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace BaseChangeAndInduction.SelfTwistMultiplicities
variable {K M : Fld} [NumberField K] [NumberField M] [IsCMField K] [IsCMField M] {m : ℕ} {s : G} {σ : M ≃+* M} {ξ : Hecke K}
variable {C : CycExt K M m s σ ξ} {P : Ideal Zb} {hP : P.IsMaximal}
theorem weakBaseChange_conjugate (gl : BaseChangeAndInduction.Glob) (hm : 0 < m) {h : K ≤ M} {π πs : Cusp K (Fin m)} {Φ Φs : Cusp M (Fin m)} (s : ℂ ≃+* ℂ)
    (b : WBC h {cf π hm} {cf Φ hm})
    (k1 : ∀ v : AutomorphicTensorProduct.Pl K, ((πs.loc v).Sph ↔ (π.loc v).Sph) ∧ ((π.loc v).Sph → AutomorphicTensorProduct.sat (πs.loc v) = (AutomorphicTensorProduct.sat (π.loc v)).map s))
    (k2 : ∀ v : AutomorphicTensorProduct.Pl M, ((Φs.loc v).Sph ↔ (Φ.loc v).Sph) ∧ ((Φ.loc v).Sph → AutomorphicTensorProduct.sat (Φs.loc v) = (AutomorphicTensorProduct.sat (Φ.loc v)).map s))
    (v₀ : AutomorphicTensorProduct.Pl K) (w₀ : AutomorphicTensorProduct.Pl M) : WBC h {cf πs hm} {cf Φs hm} := by
  have a1 := (gl K m π v₀ hm).2.2.2.2.2.2.2.2.2.2.2.2
  have a2 := (gl M m Φ w₀ hm).2.2.2.2.2.2.2.2.2.2.2.2
  filter_upwards [b, a2, BaseChangeAndInduction.eventually_placeUnder (h := h) a1] with w e s1 s2
  simp only [satI, Multiset.singleton_bind, cf] at e ⊢
  rw [(k2 w).2 s1, (k1 _).2 s2, e, Multiset.map_map, Multiset.map_map]
  exact Multiset.map_congr rfl fun x _ => by simp
variable (S : Hy)
include S
theorem Cx.conj (c : Cx C P hP) (loc2 : BaseChangeAndInduction.LocBC2) (gl : BaseChangeAndInduction.Glob) (exf : BaseChangeAndInduction.LocalExponentBounds) (dv : BaseChangeAndInduction.DivLoc) (hC : UnitaryBaseChange.ClozelU)
    (B3 : BaseChangeAndInduction.DepthZeroTypeSupercuspidal) {π : Cusp K (Fin m)} {Φ : Cusp M (Fin m)} {P' : Ideal Zb} {t : ℕ} {θ : G → ℂˣ} (rg : Rg π) (rgΦ : Rg Φ)
    (spl : Spl K P) (splM : Spl M P) (spl' : Spl K P') (splM' : Spl M P') (sc' : IsSupercuspidalAt₂ π P') (scΦ : IsSupercuspidalAt₂ Φ P')
    (ty : IsDepthZeroSupercuspidalType π P t θ) (uΦ : Φ.Unitary) (b : WBC C.le {cf π c.hm.pos} {cf Φ c.hm.pos}) (ine : Ine P ⊓ Gal K ≤ Gal M)
    (s₀ : ℂ ≃+* ℂ) (hs : ∀ z : ℂ, z ^ t = 1 → s₀ z = z) :
    ∃ z, cjA s₀ (clP π P hP) = BaseChangeAndInduction.tw (BaseChangeAndInduction.nu _ z) (clP π P hP) := by
  have hm := c.hm
  have un := rg.conjSelfDual₂.1
  obtain ⟨hP₂, cu₂⟩ := (B3 m K π P t θ hm rg.fd un ty).1
  have cu : Cu (localComponentClass π (pt K P hP).v) := supercuspidal_localComponentClass₂ hm.pos cu₂
  have card : Multiset.card (charPowerOrbit m (GaloisComparison.qq K P) θ) = m := by simp [charPowerOrbit]
  obtain ⟨Y, e, cY, rel⟩ := c.rel S loc2 gl exf dv rg.fd un uΦ b ine cu ty.2.2.2 card
  obtain ⟨πs, us, cj, k1⟩ := clz hC rg spl' sc' s₀
  obtain ⟨Φs, uΦs, cjΦ, k2⟩ := clz hC rgΦ splM' scΦ s₀
  have bs := weakBaseChange_conjugate gl hm.pos (h := C.le) s₀ b k1 k2 (pt K P hP).v (pt M P hP).v
  have hcv : AutomorphyLiftingStatement.conjPlace K (pt K P hP).v ≠ (pt K P hP).v := fun h =>
    (ke.spl_iff K P hP).1 spl (((UnitaryLift.tUnrE K).2 _).trans h)
  have hcw : AutomorphyLiftingStatement.conjPlace M (pt M P hP).v ≠ (pt M P hP).v := fun h =>
    (ke.spl_iff M P hP).1 splM (((UnitaryLift.tUnrE M).2 _).trans h)
  obtain ⟨e'', cont⟩ := supp_conj (x := ptV M (pt M P hP).v) rgΦ.odd (BaseChangeAndInduction.CuspFormLocalComponents₂.loc_good Φ _) (cjΦ _ hcw) cY e
  have e' : supp (localComponentClass Φs (pt M P hP).v) = Y.map fun χ => BaseChangeAndInduction.ch (cjC s₀ χ) := e''
  have cuspCondition₂ : Cu (localComponentClass πs (pt K P hP).v) := by
    have : Nonempty (Fin m) := ⟨⟨0, hm.pos⟩⟩
    exact LocalHarmonicAnalysis.LinkedSegments.isSupercuspidalClass_of_supercuspidal (x := ptV K (pt K P hP).v) inferInstance (BaseChangeAndInduction.CuspFormLocalComponents₂.loc_good πs _)
      (DefiniteUnitaryGroup.supercuspidal_of_isConjugateRep (cj _ hcv) (LocalHarmonicAnalysis.LinkedSegments.Cu.sc cu))
  obtain ⟨Y₂, e₂, -, bd⟩ := c.exists_characters_lift_bounded S gl exf dv us uΦs bs cuspCondition₂ fun y hy => by
    rw [e'] at hy
    obtain ⟨χ, hχ, rfl⟩ := Multiset.mem_map.1 hy
    exact ⟨_, cont χ hχ, rfl⟩
  have hY : Y₂ = Y.map (cjC s₀) := Multiset.map_injective BaseChangeAndInduction.charClass_injective (by
    rw [← e₂, e', Multiset.map_map]; rfl)
  have hX : ∀ ξ' ∈ charPowerOrbit m (GaloisComparison.qq K P) θ, ∀ g ∈ Ine P ⊓ Gal K, ξ' g ^ t = 1 := fun ξ' m' g hg => by
    obtain ⟨j, -, rfl⟩ := Multiset.mem_map.1 m'
    have := ty.1.2.2.1 g hg
    show ((θ g ^ GaloisComparison.qq K P ^ j : ℂˣ) : ℂ) ^ t = 1
    rw [← Units.val_pow_eq_pow_val, pow_right_comm, this, one_pow]; rfl
  have rel₂ : Multiset.Rel (fun χ ξ' => ∀ g ∈ Ine P ⊓ Gal M, WeilDeligneTheory.chQ (pt M P hP) χ g = ξ' g) Y₂ (charPowerOrbit m (GaloisComparison.qq K P) θ) := by
    rw [hY, Multiset.rel_map_left]
    refine rel.mono fun χ _ ξ' m' h g hg => ?_
    have g' : g ∈ Ine P ⊓ Gal K := ⟨hg.1, Gal_anti C.le hg.2⟩
    exact (weilChar_conjChar (pt M P hP) s₀ χ g).trans ((congrArg s₀ (h g g')).trans (hs _ (hX ξ' m' g g')))
  have psv : kb3.IsobaricPrincipalSeriesAtPoint {cf Φs hm.pos} P hP (charPowerOrbit m (GaloisComparison.qq K P) θ) := ⟨Y₂, by rw [isobaricSupport_singleton_cusp]; exact e₂, bd, rel₂⟩
  have pot : IsPotentiallyPrincipalSeries πs P (charPowerOrbit m (GaloisComparison.qq K P) θ) :=
    ⟨M, _, C.le, hm.pos, {cf Φs hm.pos}, Relation.ReflTransGen.single ⟨m, c.st⟩, ine, unitary_singleton_of_unitary₃ _ uΦs, bs, kb3.unlinkedIsobaric_of_principalSeriesAtPoint psv⟩
  obtain ⟨hP₃, z, ez⟩ := ((B3 m K π P t θ hm rg.fd un ty).2 πs us).1 ⟨ty.1, ty.2.1, ty.2.2.1, pot⟩
  refine ⟨z, ?_⟩
  have e3 : cjA s₀ (clP π P hP) = clP πs P hP := class_conjRep_eq_of_class_eq (LocalHarmonicAnalysis.LinkedSegments.cl_out _) (cj _ hcv)
  rw [e3]
  exact ez
end BaseChangeAndInduction.SelfTwistMultiplicities
end
end
section
open scoped Classical Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField Filter
open AutomorphicRepresentationsGL (Cusp Hecke CycExt incl)
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm)
open AutomorphicTensorProduct (Isob WBC IsWeakAutomorphicInduction isobaricSupport satI SphI und fd cf localComponentClass)
open WeilDeligneTheory (ptV)
open PolarisedDeformation
open BaseChangeAndInduction.CharacterScalarProductTower (Hy uniq trans exists_weakBaseChange_tower₂ pull_inj unramified_lch_of_unramified_step unitary_singleton_of_unitary₃)
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace BaseChangeAndInduction.SelfTwistMultiplicities
variable {K M : Fld} [NumberField K] [NumberField M] [IsCMField K] [IsCMField M] {m : ℕ} {s : G} {σ : M ≃+* M} {ξ : Hecke K}
variable {C : CycExt K M m s σ ξ} {P : Ideal Zb} {hP : P.IsMaximal}
theorem centralChar_map_chars {x : WeilDeligneTheory.Pt} {Y : Multiset (BaseChangeAndInduction.Chr x)} (c : ∀ χ ∈ Y, Continuous χ) : BaseChangeAndInduction.ccM (Y.map BaseChangeAndInduction.ch) = Y.prod := by
  rw [BaseChangeAndInduction.ccM, Multiset.map_map]
  conv_rhs => rw [← Multiset.map_id Y]
  exact congrArg _ (Multiset.map_congr rfl fun χ m => BaseChangeAndInduction.centralChar_charClass (c χ m))
theorem weilChar_prod (x : WeilDeligneTheory.Pt) (Y : Multiset (BaseChangeAndInduction.Chr x)) {g : G} (hg : g ∈ x.W) :
    WeilDeligneTheory.chQ x Y.prod g = (Y.map fun χ => WeilDeligneTheory.chQ x χ g).prod := by
  induction Y using Multiset.induction_on with
  | empty =>
    have := DefiniteUnitaryGroup.weilCharacter_apply (x := x) (1 : BaseChangeAndInduction.Chr x) ⟨g, hg⟩
    simpa using this
  | cons a Y ih => rw [Multiset.prod_cons, kd2.galoisChar_mul_apply, ih, Multiset.map_cons, Multiset.prod_cons]
theorem t_dvd {t q m : ℕ} (ht : t.Prime) (hm : m ≠ 1) (o : orderOf (q : ZMod t) = m) (hm0 : 0 < m) : t ∣ NormExponent₂ q m := by
  have := Fact.mk ht
  have q1 : (q : ZMod t) ≠ 1 := fun c => hm (by rw [← o, c, orderOf_one])
  have qm : (q : ZMod t) ^ m = 1 := by rw [← o]; exact pow_orderOf_eq_one _
  have e := congrArg (Nat.cast : ℕ → ZMod t) (Sx_mul_add_one_eq_add_pow q m)
  push_cast at e
  rw [qm] at e
  have e2 : (NormExponent₂ q m : ZMod t) * ((q : ZMod t) - 1) = 0 := by linear_combination e
  rcases mul_eq_zero.1 e2 with h | h
  · exact (ZMod.natCast_eq_zero_iff _ _).1 h
  · exact absurd (sub_eq_zero.1 h) q1
theorem prod_orb {t q : ℕ} {θ : G → ℂˣ} {g : G} (hm : m ≠ 1) (hm0 : 0 < m) (ht : t.Prime) (o : orderOf (q : ZMod t) = m) (h : θ g ^ t = 1) :
    ((charPowerOrbit m q θ).map fun ξ' => ξ' g).prod = 1 := by
  have e : ((charPowerOrbit m q θ).map fun ξ' => ξ' g) = (Finset.range m).val.map fun j => ((θ g : ℂˣ) : ℂ) ^ q ^ j := by
    simp [charPowerOrbit, Multiset.map_map]
  rw [e]
  show ∏ j ∈ Finset.range m, ((θ g : ℂˣ) : ℂ) ^ q ^ j = 1
  rw [Finset.prod_pow_eq_pow_sum]
  obtain ⟨c, hc⟩ := t_dvd ht hm o hm0
  rw [show ∑ i ∈ Finset.range m, q ^ i = NormExponent₂ q m from rfl, hc, pow_mul, ← Units.val_pow_eq_pow_val, h]
  simp
variable (S : Hy)
include S
theorem Cx.centralChar_pow_eq_one_on_units (c : Cx C P hP) (loc2 : BaseChangeAndInduction.LocBC2) (gl : BaseChangeAndInduction.Glob) (exf : BaseChangeAndInduction.LocalExponentBounds) (dv : BaseChangeAndInduction.DivLoc) (B3 : BaseChangeAndInduction.DepthZeroTypeSupercuspidal)
    {π : Cusp K (Fin m)} {Φ : Cusp M (Fin m)} {t : ℕ} {θ : G → ℂˣ} (rg : Rg π) (ht : t.Prime)
    (ty : IsDepthZeroSupercuspidalType π P t θ) (uΦ : Φ.Unitary) (b : WBC C.le {cf π c.hm.pos} {cf Φ c.hm.pos}) (ine : Ine P ⊓ Gal K ≤ Gal M)
    (u : (pt K P hP).Kˣ) (hu : Valued.v (u : (pt K P hP).K) = 1) : BaseChangeAndInduction.cc (clP π P hP) u ^ m = 1 := by
  have hm := c.hm
  have un := rg.conjSelfDual₂.1
  obtain ⟨hP₂, cu₂⟩ := (B3 m K π P t θ hm rg.fd un ty).1
  have cu : Cu (localComponentClass π (pt K P hP).v) := supercuspidal_localComponentClass₂ hm.pos cu₂
  have card : Multiset.card (charPowerOrbit m (GaloisComparison.qq K P) θ) = m := by simp [charPowerOrbit]
  obtain ⟨Y, e, cY, rel⟩ := c.rel S loc2 gl exf dv rg.fd un uΦ b ine cu ty.2.2.2 card
  have e1 := BaseChangeAndInduction.LocalBaseChange₃.centralCharacter_weakBaseChange gl b (pt M P hP).v
  rw [isobaricSupport_singleton_cusp, e, centralChar_map_chars cY, c.und, isobaricSupport_singleton_cusp, cu.supp, BaseChangeAndInduction.multisetCentralChar_singleton] at e1
  set χ₀ := BaseChangeAndInduction.cc (localComponentClass π (pt K P hP).v) with hχ₀
  have hψ : ∀ g ∈ Ine P ⊓ Gal M, WeilDeligneTheory.chQ (pt M P hP) Y.prod g = 1 := fun g hg => by
    have hW : g ∈ (pt M P hP).W := (LocalCoefficients.Loc.WeilGroupRankOne.weil.le (pt M P hP)).1 hg
    have g' : g ∈ Ine P ⊓ Gal K := ⟨hg.1, Gal_anti C.le hg.2⟩
    rw [weilChar_prod (pt M P hP) Y hW]
    have r2 : (Y.map fun χ => WeilDeligneTheory.chQ (pt M P hP) χ g) = (charPowerOrbit m (GaloisComparison.qq K P) θ).map fun ξ' => ξ' g :=
      Multiset.rel_eq.1 (Multiset.rel_map.2 (rel.mono fun χ _ ξ' _ h => h g g'))
    rw [r2]
    exact prod_orb hm.ne_one hm.pos ht ty.2.2.1 (ty.1.2.2.1 g g')
  obtain ⟨y, hy⟩ := kb.unr_ex (pt M P hP) Y.prod hψ
  have e2 : BaseChangeAndInduction.cN C.le (pt M P hP).v χ₀ = BaseChangeAndInduction.nu (ptV M (pt M P hP).v) y := by
    rw [← e1, hy, kb.nu_eq]
  have d0 : dm (localComponentClass π (pt K P hP).v) = m :=
    (LocalHarmonicAnalysis.LinkedSegments.dm_class_eq_card (x := ptV K (pt K P hP).v) (BaseChangeAndInduction.CuspFormLocalComponents₂.loc_good π _)).trans (by simp)
  have dma : 0 < dm (localComponentClass π (pt K P hP).v) := by rw [d0]; exact hm.pos
  let ρ : BaseChangeAndInduction.Chr (ptV K (pt K P hP).v) := χ₀ * (BaseChangeAndInduction.nu _ y)⁻¹
  have cρ : Continuous ρ := (BaseChangeAndInduction.cc_cont dma).mul (BaseChangeAndInduction.nu_cont y).inv
  have cρ1 : BaseChangeAndInduction.cN C.le (pt M P hP).v ρ = 1 := MonoidHom.ext fun x => by
    have a1 := DFunLike.congr_fun e2 x
    have a2 := DFunLike.congr_fun (BaseChangeAndInduction.characterCompNorm_nu c.und y) x
    show χ₀ _ * (BaseChangeAndInduction.nu _ y _)⁻¹ = 1
    rw [show χ₀ (LocalCoefficients.BaseChangeRankOne.nmP (ptV K (pt K P hP).v) (ptV M (pt M P hP).v) C.le x) = _ from a1,
      show BaseChangeAndInduction.nu _ y (LocalCoefficients.BaseChangeRankOne.nmP (ptV K (pt K P hP).v) (ptV M (pt M P hP).v) C.le x) = _ from a2, mul_inv_cancel]
  obtain ⟨i, hi⟩ := (((AutomorphicTensorProduct.places K M m s σ ξ C hm _).2.2.2.2.2.1 _ c.und).2.1 ρ cρ).1 cρ1
  have hO : u ∈ WeilDeligneTheory.F.CompletionUnits (pt K P hP).v := WeilDeligneTheory.F.mem_completionUnits_iff_ord.2 (WeilDeligneTheory.F.completion_ord_eq_iff.2 (by simpa using hu))
  have l1 : BaseChangeAndInduction.lch ξ (pt K P hP).v u = 1 := BaseChangeAndInduction.QuadraticCharacterInduction.unr_iff.1 c.un u hO
  have n1 : BaseChangeAndInduction.nu (ptV K (pt K P hP).v) y u = 1 := BaseChangeAndInduction.QuadraticCharacterInduction.nu_unit y hO
  have r1 : ρ u = 1 := by
    rw [hi]
    show (BaseChangeAndInduction.lch ξ (pt K P hP).v u) ^ i = 1
    rw [l1, one_pow]
  have χ1 : χ₀ u = 1 := by
    have : χ₀ u * (BaseChangeAndInduction.nu (ptV K (pt K P hP).v) y u)⁻¹ = 1 := r1
    rwa [n1, inv_one, mul_one] at this
  have e3 : BaseChangeAndInduction.cc (clP π P hP) = χ₀ := BaseChangeAndInduction.cc_cl (x := pt K P hP) (BaseChangeAndInduction.CuspFormLocalComponents₂.loc_good π _)
    (BaseChangeAndInduction.cc_spec (x := ptV K (pt K P hP).v) (BaseChangeAndInduction.CuspFormLocalComponents₂.loc_good π _))
  rw [show BaseChangeAndInduction.cc (clP π P hP) u = 1 from (DFunLike.congr_fun e3 u).trans χ1, one_pow]
end BaseChangeAndInduction.SelfTwistMultiplicities
end
end
section
open scoped Classical Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField Filter
open AutomorphicRepresentationsGL (Cusp Hecke CycExt incl)
open PolarisedDeformation
open BaseChangeAndInduction.CharacterScalarProductTower (Hy)
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace BaseChangeAndInduction
theorem b3l (S : Hy) (hUp : PolarisedDeformation.K.Up) (a21 : AutomorphicTensorProduct.GrunwaldWangPrimeDegreeSplit) (loc2 : LocBC2) (gl : Glob) (exf : LocalExponentBounds) (dv : DivLoc) (hC : UnitaryBaseChange.ClozelU)
    (B3 : DepthZeroTypeSupercuspidal) : B3l := by
  intro m K _ _ π P P' hP t θ hm rg spl hD ht tb qb ty spl' sc' far
  obtain ⟨M, _, _, s, σ, ξ, C, Φ, u', st, ns, un, ine, uΦ, b, rgΦ, splM, splM', scΦ⟩ :=
    SelfTwistMultiplicities.setup S hUp a21 hm π hP rg spl spl' sc' far
  obtain ⟨_, u⟩ := fd_cm K rg.fd
  have c : SelfTwistMultiplicities.Cx C P hP := ⟨hm, u, u', st, ns, un⟩
  exact ⟨fun s₀ hs => c.conj S loc2 gl exf dv hC B3 rg rgΦ spl splM spl' splM' sc' scΦ ty uΦ b ine s₀ hs,
    fun x hx => c.centralChar_pow_eq_one_on_units S loc2 gl exf dv B3 rg ht ty uΦ b ine x hx⟩
end BaseChangeAndInduction
end
end
