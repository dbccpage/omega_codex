import Gln.ArtinConjecture.GaloisFields.Statements.Hypotheses.UnitaryBaseChange
import Gln.Functoriality.SmallRank.Assembly.CuspForms.FunctionsAndRepresentations
import Gln.Functoriality.SmallRank.AutomorphicForms.UnitaryDefinitions.ConjugatePlace
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitary.StandardFrame
noncomputable section
open Filter Topology NumberField Matrix
set_option linter.unusedSectionVars false
namespace ArtinSoluble.X.A12.DefiniteUnitaryTraceFormula
open RamanujanSelberg.AdelicModelIsomorphism ArtinGalois.AutomorphicAnalyticInputs
open AutomorphicRepresentationsGL (FiniteAdeles₄ CP RP)
open UnitaryBaseChange (UnitarySubgroupOfUnits)

theorem isClosedEmbedding_unitary_val (A : Type) [Ring A] [StarRing A] [TopologicalSpace A] [T2Space A] [ContinuousMul A] [ContinuousStar A] :
    IsClosedEmbedding fun g : UnitarySubgroupOfUnits A => g.1.val := by
  let e : UnitarySubgroupOfUnits A ≃ₜ unitary A :=
    { toFun g := ⟨g.1, congrArg Units.val g.2, congrArg Units.val (mul_eq_one_comm.1 g.2)⟩
      invFun g := ⟨Unitary.toUnits g, Units.ext g.2.1⟩
      left_inv _ := Subtype.ext (Units.ext rfl)
      continuous_toFun := (Units.continuous_val.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := .subtype_mk (Units.continuous_iff.2 ⟨continuous_subtype_val, continuous_subtype_val.star⟩) _ }
  exact isClosed_unitary.isClosedEmbedding_subtypeVal.comp e.isClosedEmbedding

variable {k : Type} [Field k] [NumberField k] [IsCMField k] {N : ℕ}
abbrev UnitarySubgroup₂ (N : ℕ) (R : Type) [CommRing R] [StarRing R] : Subgroup (GL (Fin N) R) := UnitarySubgroupOfUnits _

instance : CompactSpace (UnitarySubgroup₂ N ℂ) := ⟨((isClosedEmbedding_unitary_val _).isCompact_preimage (isCompact_closedBall (0 : ℂ) 1).matrix).of_isClosed_subset isClosed_univ
  fun g _ i j => mem_closedBall_zero_iff.2 (entry_norm_bound_of_unitary (mem_unitaryGroup_iff'.2 (congrArg Units.val g.2)) i j)⟩
instance instIsEmptyRP_artinConjecture : IsEmpty (RP k) := ⟨fun w => InfinitePlace.not_isReal_iff_isComplex.2 (IsTotallyComplex.isComplex w.1) w.2⟩
instance instTotallyDisconnectedSpaceAf : TotallyDisconnectedSpace (FiniteAdeles₄ k) := ⟨isTotallyDisconnected_of_image (continuous_pi AutomorphicRepresentationsGL.ev_cont).continuousOn
  (fun _ _ h => AutomorphicRepresentationsGL.ext_ev (congrFun h)) (isTotallyDisconnected_of_totallyDisconnectedSpace _)⟩
instance : TotallyDisconnectedSpace (UnitarySubgroup₂ N (FiniteAdeles₄ k)) :=
  (isClosedEmbedding_unitary_val _).isEmbedding.isTotallyDisconnected_range.1 (isTotallyDisconnected_of_totallyDisconnectedSpace (α := Fin N → Fin N → FiniteAdeles₄ k) _)
instance : LocallyCompactSpace (UnitarySubgroup₂ N (FiniteAdeles₄ k)) :=
  IsClosedEmbedding.locallyCompactSpace (Y := Fin N → Fin N → FiniteAdeles₄ k) (isClosedEmbedding_unitary_val (Matrix (Fin N) (Fin N) (FiniteAdeles₄ k)))

theorem ad_ext {x y : RamanujanSelberg.Ad k} (h : ∀ w, co w x = co w y) (h' : sn x = sn y) : x = y :=
  psi.injective (Prod.ext (Prod.ext (Subsingleton.elim _ _) (funext h)) h')

theorem star_finitePart_algebraMap (a : k) : star (sn (algebraMap k _ a)) = sn (algebraMap k (RamanujanSelberg.Ad k) (IsCMField.complexConj k a)) := (UnitaryLift.cA k).ext a
theorem co_star (w) (a : k) : star (co w (algebraMap k _ a)) = co w (algebraMap k (RamanujanSelberg.Ad k) (IsCMField.complexConj k a)) := by
  rw [co_alg, co_alg, IsCMField.complexEmbedding_complexConj]; rfl

section
variable {c : RamanujanSelberg.Ad k ≃+* RamanujanSelberg.Ad k} (hc : ArtinGalois.AutomorphicAnalyticInputs.IsConj c)
include hc

theorem sn_conj_eq_star (x) : sn (c x) = star (sn x) := by
  have C : Continuous fun y : B k => sn (c (psi.symm y)) := continuous_finiteAdelePart.comp (hc.1.comp psi_symm_cont)
  have key (x : RamanujanSelberg.Ad k) : sn (c (psi.symm (0, sn x))) = sn (c x) :=
    (TotallyDisconnectedSpace.eq_of_continuous _ (C.comp (.prodMk_left (sn x))) 0 (psi x).1).trans (congrArg (sn <| c ·) (psi.symm_apply_apply x))
  exact (key x).symm.trans (congrFun (AutomorphicRepresentationsGL.strongApproximation_finiteAdeles.equalizer (C.comp (.prodMk_right 0)) continuous_star
    (funext fun a => (key (algebraMap k _ a)).trans (by rw [hc.2, ← star_finitePart_algebraMap]; rfl))) (sn x))

theorem co_conj (w x) : co w (c x) = star (co w x) := by
  let j (y : InfiniteAdeleRing k) : RamanujanSelberg.Ad k := (y, 0)
  have C : Continuous j := Continuous.prodMk_left (0 : FiniteAdeles₄ k)
  obtain ⟨e, he⟩ := c.surjective (j 1)
  have z : sn e = 0 := star_eq_zero.1 (by rw [← sn_conj_eq_star hc, he]; rfl)
  have key (x : RamanujanSelberg.Ad k) : co w (c (j x.1)) = co w (c x) := by
    have : j x.1 * e = x * e := ad_ext (fun _ => rfl) (by simp only [map_mul, z, mul_zero])
    simpa only [map_mul, he, show co w (j 1) = 1 from map_one (co w), mul_one] using congrArg (co w <| c ·) this
  exact (key x).symm.trans (congrFun ((InfiniteAdeleRing.denseRange_algebraMap k).equalizer ((co_cont w).comp (hc.1.comp C)) ((co_cont w).comp C).star
    (funext fun a => (key (algebraMap k _ a)).trans (by rw [hc.2, ← co_star]; rfl))) x.1)

omit hc in
theorem map_mem_unitary_iff {R : Type} [CommRing R] [StarRing R] (f : RamanujanSelberg.Ad k →+* R) (h : ∀ x, f (c x) = star (f x)) (g : RamanujanSelberg.G k N) :
    GeneralLinearGroup.map f g ∈ UnitarySubgroup₂ N R ↔ f.mapMatrix (g.val * (g.val.map c)ᵀ) = f.mapMatrix 1 := by
  rw [map_mul, map_one, show f.mapMatrix (g.val.map c)ᵀ = star (f.mapMatrix g.val) from Matrix.ext fun _ _ => h _, mul_eq_one_comm]
  exact Units.ext_iff

theorem unitary_iff (g : RamanujanSelberg.G k N) : g.val * (g.val.map c)ᵀ = 1 ↔
    (∀ w, GeneralLinearGroup.map (co w) g ∈ UnitarySubgroup₂ N ℂ) ∧ GeneralLinearGroup.map sn g ∈ UnitarySubgroup₂ N (FiniteAdeles₄ k) := by
  simp only [map_mem_unitary_iff _ (sn_conj_eq_star hc), map_mem_unitary_iff _ (co_conj hc _)]
  exact ⟨fun h => by simp only [h, implies_true, and_self], fun h => Matrix.ext fun i j => ad_ext (fun w => congrFun₂ (h.1 w) i j) (congrFun₂ h.2 i j)⟩

theorem mem_adelicUnitaryGroup_iff (g : RamanujanSelberg.G k N) : g ∈ AdelicUnitarySubgroup c N ↔ (∀ w, GeneralLinearGroup.map (co w) g ∈ UnitarySubgroup₂ N ℂ) ∧ GeneralLinearGroup.map sn g ∈ UnitarySubgroup₂ N (FiniteAdeles₄ k) := by
  have : {g : RamanujanSelberg.G k N | g.val * (g.val.map c)ᵀ = 1} =
      ((⨅ w, (UnitarySubgroup₂ N ℂ).comap (GeneralLinearGroup.map (co w))) ⊓ (UnitarySubgroup₂ N (FiniteAdeles₄ k)).comap (GeneralLinearGroup.map sn) : Subgroup (RamanujanSelberg.G k N)) := by
    ext; simp only [Set.mem_setOf, unitary_iff hc, SetLike.mem_coe, Subgroup.mem_inf, Subgroup.mem_iInf, Subgroup.mem_comap]
  rw [AdelicUnitarySubgroup, this, Subgroup.closure_eq, Subgroup.mem_inf, Subgroup.mem_iInf]; rfl

variable (N) in
def model : AdelicUnitarySubgroup c N ≃ₜ* (CP k → UnitarySubgroup₂ N ℂ) × UnitarySubgroup₂ N (FiniteAdeles₄ k) :=
  have a (y : RamanujanSelberg.GK k N) (w) : GeneralLinearGroup.map (co w) (bw y) = y.1.2 w := congrArg (·.1.2 w) (productModel_rightInverse y)
  have b (y : RamanujanSelberg.GK k N) : GeneralLinearGroup.map sn (bw y) = y.2 := congrArg (·.2) (productModel_rightInverse y)
  { toFun g := (fun w => ⟨_, ((mem_adelicUnitaryGroup_iff hc _).1 g.2).1 w⟩, ⟨_, ((mem_adelicUnitaryGroup_iff hc _).1 g.2).2⟩)
    invFun y := ⟨bw ((1, fun w => y.1 w), y.2), (mem_adelicUnitaryGroup_iff hc _).2 (by simp only [a, b, SetLike.coe_mem, implies_true, and_self])⟩
    left_inv g := Subtype.ext (Eq.trans (congrArg bw (by exact Prod.ext (Prod.ext (Subsingleton.elim _ _) rfl) rfl)) (ofProductModel_toProductModel g.1))
    right_inv _ := Prod.ext (funext fun _ => Subtype.ext (a ..)) (Subtype.ext (b _))
    map_mul' _ _ := Prod.ext (funext fun _ => Subtype.ext (map_mul ..)) (Subtype.ext (map_mul ..))
    continuous_toFun := have C : Continuous fun g : AdelicUnitarySubgroup c N => fwd g.1 := fwd_cont.comp continuous_subtype_val
      (continuous_pi fun w => ((continuous_apply w).comp C.fst.snd).subtype_mk _).prodMk (C.snd.subtype_mk _)
    continuous_invFun := (continuous_ofProductModel.comp (by fun_prop)).subtype_mk _ }

variable (N) in
def fin : AdelicUnitarySubgroup c N →* UnitarySubgroup₂ N (FiniteAdeles₄ k) := (MonoidHom.snd ..).comp (model N hc).toMonoidHom

theorem fin_proper : IsProperMap (fin N hc) := isProperMap_snd_of_compactSpace.comp (model N hc).toHomeomorph.isProperMap

theorem rat_mem {γ : GL (Fin N) k} (h : γ ∈ UnitarySubgroup₂ N k) : GeneralLinearGroup.map (algebraMap k (RamanujanSelberg.Ad k)) γ ∈ AdelicUnitarySubgroup c N := by
  have := congrArg (fun g : GL (Fin N) k => (algebraMap k (RamanujanSelberg.Ad k)).mapMatrix g.val) (mul_eq_one_comm.1 h)
  simp only [Units.val_mul, Units.val_one, map_mul, map_one] at this
  exact Subgroup.subset_closure (Eq.trans (congrArg (_ * ·) (Matrix.ext fun i j => by exact hc.2 (γ j i))) this)

variable (N) in
open scoped UnitaryBaseChange in
theorem cocompact : ∃ C : Set (AdelicUnitarySubgroup c N), IsCompact C ∧ ∀ g : AdelicUnitarySubgroup c N, ∃ γ : UnitaryRationalPoints₂ c N, γ.1 * g ∈ C := by
  rcases N with _ | n
  · exact ⟨{1}, isCompact_singleton, fun _ => ⟨1, Subsingleton.elim _ _⟩⟩
  obtain ⟨-, q, -, α, -, x₀⟩ := UnitaryTraceFormula.fR0.1 k n
  obtain ⟨Q, cQ, h⟩ := UnitaryTraceFormula.CocompactUnitaryLattice.coc' (UnitaryTraceFormula.A0 k n) n.succ_pos (i₀ := ⟨Classical.arbitrary _, IsTotallyComplex.isComplex _⟩) fun _ => rfl
  have c₁ := (cQ.image continuous_snd).image continuous_subtype_val
  have c₂ := (c₁.image (map_continuous q.e)).image Units.continuous_val
  simp only [Set.image_image] at c₂
  refine ⟨_, (fin_proper hc).isCompact_preimage ((isClosedEmbedding_unitary_val _).isCompact_preimage c₂), fun g => ?_⟩
  obtain ⟨x, hx⟩ := q.e.surjective (fin _ hc g).1
  obtain ⟨γ, y, m, -, e⟩ := h (1, ⟨x, q.e.injective (by rw [map_mul, q.e_star, map_one, hx]; exact (fin _ hc g).2)⟩)
  refine ⟨⟨⟨_, rat_mem hc γ⁻¹.2⟩, _, rfl⟩, y, m, congrArg Units.val ?_⟩
  have e' : (UnitaryBaseChange.rationalUnitaryInclusion (E := k) γ)⁻¹.1 * x = y.2.1 := congrArg Subtype.val (inv_mul_eq_of_eq_mul e)
  rw [← map_inv] at e'
  rw [← e', map_mul q.e, map_mul (fin _ hc), Subgroup.coe_mul]
  refine congrArg₂ _ (Units.ext ?_) hx
  rw [q.e_val, x₀, α, inv_one, Units.val_one, one_mul, mul_one]
  exact (UnitaryBaseChange.MatrixLatticeDatum.Ph_tmul_eq_smul_map (E := k) AlgEquiv.refl (FiniteAdeles₄ k) 1 γ⁻¹.1.val).trans (one_smul _ _)
end

variable (k) in
theorem existsUnique_conj : ∃! c : RamanujanSelberg.Ad k ≃+* RamanujanSelberg.Ad k, ArtinGalois.AutomorphicAnalyticInputs.IsConj c := by
  refine existsUnique_of_exists_of_unique ⟨(psi.trans starRingAut).trans psi.symm, psi_symm_cont.comp
    (((continuous_pi re_cont).prodMk (continuous_pi co_cont)).prodMk continuous_finiteAdelePart).star, fun a => psi.symm_apply_eq.2 ?_⟩
    fun _ _ h h' => RingEquiv.ext fun x => ad_ext (fun w => by rw [co_conj h, co_conj h']) (by rw [sn_conj_eq_star h, sn_conj_eq_star h'])
  exact Prod.ext (Prod.ext (Subsingleton.elim _ _) (funext (co_star · a))) (star_finitePart_algebraMap a)

end ArtinSoluble.X.A12.DefiniteUnitaryTraceFormula
