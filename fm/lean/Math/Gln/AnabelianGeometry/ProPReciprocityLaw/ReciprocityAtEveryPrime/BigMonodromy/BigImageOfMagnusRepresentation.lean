import Gln.AnabelianGeometry.AtEveryPrime.ProPGrothendieckConjecture.BigImage.SimpleUnderOpenSubgroups
import Gln.AnabelianGeometry.AtEveryPrime.ProPGrothendieckConjecture.BigImage.MatricesAtTorsionPoint
import Gln.AnabelianGeometry.AtEveryPrime.ProPGrothendieckConjecture.BigImage.NoLineKeepsTraces
import Gln.AnabelianGeometry.AtEveryPrime.ProPGrothendieckConjecture.Monodromy.LemmasPart01.Part09
import Gln.AnabelianGeometry.AtEveryPrime.ProPGrothendieckConjecture.Monodromy.LemmasPart02.Part02
import Gln.AnabelianGeometry.AtEveryPrime.ProPGrothendieckConjecture.Monodromy.LemmasPart02.Part03
import Gln.AnabelianGeometry.AtEveryPrime.ProPGrothendieckConjecture.Monodromy.LemmasPart05.Part03
import Gln.AnabelianGeometry.AtEveryPrime.ProPGrothendieckConjecture.Monodromy.FiniteOrderPoints.Nilpotence
import Gln.AnabelianGeometry.AtEveryPrime.ProPGrothendieckConjecture.Monodromy.FiniteOrderPoints.TangentFormSimilitude
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.BigImage.BigOfFullLieAlgebra
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.BigImage.NormalMonoidLieAlgebra
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.BigImage.FrameOverFractionField
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.BigImage.ScalarNearOneByLogarithms
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.BigImage.SimpleUnderOpenSubgroups
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.BigImage.MatricesAtTorsionPoint
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.BigImage.NoLineKeepsTraces
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.BigImage.StableSubspaceTrichotomy
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.BigImage.LieAlgebraSpecialization
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.BigImage.CommutantOfTransvections
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Monodromy.LemmasPart01.Part09
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Monodromy.LemmasPart02.Part03
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Monodromy.LemmasPart05.Part03
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Monodromy.FiniteOrderPoints.Part01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Monodromy.FiniteOrderPoints.Nilpotence
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Monodromy.FiniteOrderPoints.TangentFormSimilitude
import Gln.AnabelianGeometry.ProPReciprocityLaw.ReciprocityAtEveryPrime.BigMonodromy.BilinearFormsOnAlexanderModule

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Dyadic.Big
open Filter Topology Matrix Multiplicative AbsoluteGrothendieck.MultivariableSenOperator.Stmt ProPGrothendieck ProPGrothendieck.MonodromyTensorLemmas ProPGrothendieck.MonodromyTensorLemmas.D
open ProPGrothendieck.IR (ContinuousTwistedCocycles TwistedCoboundaries)
open scoped MvPowerSeries.WithPiTopology Kronecker

section matrices
variable {F m I G : Type} [Field F] [Fintype m] [DecidableEq m] [Group G]

theorem lieAlgebra_eq_of_smul {ρ ρ' : I → Matrix m m F} {c : F} (ne : c ≠ 0) (h : ∀ i, c • ρ i = ρ' i) :
    BigImage₂.conjugationLieAlgebra (Set.range ρ') = BigImage₂.conjugationLieAlgebra (Set.range ρ) := by
  refine congrArg (Submodule.comap _) ?_
  simp only [← Set.range_comp, Function.comp_def, ← h, adjugate_smul, transpose_smul, smul_kronecker, kronecker_smul,
    smul_smul, Set.range_smul]
  exact Submodule.span_smul_eq_of_isUnit _ _ (by simp [ne])

theorem lieAlgebra_of_normal_subgroup [CharZero F] (card : 3 ≤ Fintype.card m) {γ : G → RingAut F × GL m F} (N : Subgroup G)
    [normal : N.Normal] (mul : ∀ g h, (γ (g * h)).2.1 = (γ g).2.1 * (γ h).2.1.map (γ g).1)
    (linear : ∀ n ∈ N, ⇑(γ n).1 = id) (reduces : BigImage₂.ReducesToTransvectionInvariants (.range γ)) (irreducible : BigImage₂.IsSemilinearIrreducible (.range γ)) :
    BigImage₂.conjugationLieAlgebra (.range fun n : N => (γ n).2.1) = F ∙ 1 ∨ BigImage₂.conjugationLieAlgebra (.range fun n : N => (γ n).2.1) = ⊤ ∨ BigImage₂.KeepsLineOfBilinearForms (.range γ) := by
  have left (n : N) (g) : (γ (n * g)).2.1 = (γ n).2.1 * (γ g).2.1 := by rw [mul, linear n n.2, Matrix.map_id]
  let ρ : N →* Matrix m m F := (Units.coeHom _).comp (.mk' (fun n => (γ n).2) fun n n' => Units.ext (left n n'))
  have conj (g n) : K.cj (γ g) (ρ n) = ρ (MulAut.conjNormal g n) :=
    show (γ g).2.1 * (γ n).2.1.map (γ g).1 * (γ g).2⁻¹.1 = (γ (MulAut.conjNormal g n)).2.1 by
      rw [Units.mul_inv_eq_iff_eq_mul, ← mul, ← left, MulAut.conjNormal_apply, inv_mul_cancel_right]
  refine BigImage₂.normalMonoidLieAlgebraTrichotomy_of_stableSubspaceTrichotomy (BigImage₂.stableSubspaceTrichotomy_of_commutantOfTransvections BigImage₂.commutantOfTransvections_holds) F m card _ (MonoidHom.mrange ρ) reduces irreducible ?_
  rintro _ ⟨g, rfl⟩ a
  exact (MulAut.conjNormal g : MulAut N).surjective.exists.trans <| exists_congr fun n => by
    rw [← conj, (K.cj (γ g)).injective.eq_iff]

end matrices

variable {p r : ℕ} [Fact p.Prime] {G : Type} [Group G] [TopologicalSpace G] [MeasureValuedCocycles.Pf G] {W : GermWeightData p G} (X : FdAtEveryPrime p W)

theorem exists_walls {h : ℕ} {f : padicIntMvPowerSeries p h} (hf : f ≠ 0) : ∃ T : Finset (Fin h → ℤ_[p]), (∀ a ∈ T, a ≠ 0) ∧
    ∀ ev, CharacterVariety.Tq ev → (∀ a ∈ T, ev (AbsoluteGrothendieck.IwasawaAlgebraModules.th p a) ≠ 1) → ev f ≠ 0 := by
  classical
  obtain ⟨D, hD, -⟩ := CharacterVariety.exists_dr_proj_eq_klD (p := p) (h := h)
  obtain ⟨T, cover, -, dense⟩ := flatsOfSet_holds p h {ev | ev ∘ (fun _ : Unit => f) = 0}
  have wall (w) (hw : w ∈ T) : ∃ a ≠ 0, a ∈ w.1 ∧ w.2 (AbsoluteGrothendieck.IwasawaAlgebraModules.th p a) = 1 := by
    obtain ⟨n, -, order⟩ := (dense w hw).1.2.1
    obtain ⟨b, mem, ne⟩ := w.1.exists_mem_ne_zero_of_ne_bot fun bot => hf <| (CharacterVariety.iwasawaAlgebraBasics_holds p h).2.2.1 f fun ev torsion =>
      congrFun (((boundedOrderPrimitiveZeros_holds p h _ _ D hD).2 w (dense w hw).1).1 ev ⟨torsion, by simp [bot, CharacterVariety.groupElement_zero]⟩) ()
    have power (k : ℕ) : AbsoluteGrothendieck.IwasawaAlgebraModules.th p (k • b) = AbsoluteGrothendieck.IwasawaAlgebraModules.th p b ^ k := by
      induction k with
      | zero => simp [CharacterVariety.groupElement_zero]
      | succ k ih => rw [succ_nsmul, CharacterVariety.groupElement_add, ih, pow_succ]
    exact ⟨p ^ n • b, smul_ne_zero (NeZero.ne _) ne, nsmul_mem mem _, by rw [power, map_pow, order]⟩
  choose! a ne mem one using wall
  refine ⟨T.image a, Finset.forall_mem_image.2 ne, fun ev torsion off zero => ?_⟩
  obtain ⟨w, hw, -, flat⟩ := cover ev (funext fun _ => zero) torsion
  exact off _ (T.mem_image_of_mem a hw) ((flat _ (mem w hw)).trans (one w hw))

theorem torelli_lieAlgebra_at_generic_point (F : Type) [Field F] [Algebra (padicIntMvPowerSeries p X.h) F] [IsFractionRing (padicIntMvPowerSeries p X.h) F] [CharZero F]
    (whole : X.h = 2 * X.U.g) (none : ¬KeepsForm X) (hr : 3 ≤ r) {c : Fin r → Fin X.U.g ⊕ Fin X.U.g} {i j}
    (chart : BigImage₂.IsComplementIndexing c i j) : X.ρ i * X.d j ≠ 0 ∧
      BigImage₂.conjugationLieAlgebra (.range fun n : X.g.ker => (BigImage₂.subquotientMatrix X.ρ X.d c i j (X.J n).1).map (algebraMap _ F)) ∈
        ({F ∙ 1, ⊤} : Set _) := by
  have large := M.ni_of_genus_lt_atEveryPrime X coneFrameCocycles_holds_atEveryPrime (by have := X.U.sf.1; omega)
  obtain ⟨ne, γ, induced, irreducible, reduces, form⟩ :=
    X.ak BigImage₂.frameOverFractionField_holds large F (Fin r) G c i j X.σ X.J X.u (by simp [whole, two_mul]) chart X.ke
  have unit := (map_ne_zero_iff _ (IsFractionRing.injective _ F)).2 ne
  let A := K.SelectionMatrix₃ (padicIntMvPowerSeries p X.h) c i * K.WedgeMatrix₂ X.ρ
  let B := K.SelectionMatrix₃ (padicIntMvPowerSeries p X.h) c j * K.WedgeMatrix₂ X.d
  let q (w) : Fin r → F := (algebraMap _ F (X.ρ i * X.d j))⁻¹ • algebraMap _ F ∘ (A *ᵥ w)
  have closed (l) : X.d ⬝ᵥ B l = 0 := (dotProduct_comm ..).trans <|
    congrFun (show B *ᵥ X.d = 0 by rw [← mulVec_mulVec, K.wm_mulVec_self, mulVec_zero]) l
  have basis (l) : q (B l) = Pi.single l 1 := funext fun k => by
    have : (A *ᵥ B l) k = X.ρ i * X.d j * (1 : Matrix _ _ _) k l :=
      congrFun₂ (K.transpose_mul_eq_smul_one_sub_vecMulVec chart.1 chart.2.1 chart.2.2 (BigImage₂.frame_covector_dotProduct_vector_eq_zero_atEveryPrime X)).1 k l
    show _ * algebraMap _ F ((A *ᵥ B l) k) = _
    rw [this, map_mul _ (_ * _), inv_mul_cancel_left₀ unit]
    simp [one_apply, Pi.single_apply]
  have entry (e k l) : q ((X.J e).1 *ᵥ (X.σ e ∘ B l)) k = (γ e).2.1 k l := by
    rw [(induced e).2 _ (closed l) q rfl, basis]
    simp [mulVec, dotProduct, Pi.single_apply]
  have mul (e e') : (γ (e * e')).2.1 = (γ e).2.1 * (γ e').2.1.map (γ e).1 := Matrix.ext fun k l => by
    have : X.d ⬝ᵥ (X.J e').1 *ᵥ (X.σ e' ∘ B l) = 0 :=
      M.dotProduct_mulVec_eq_zero_of_ke (σ := (X.σ e' : padicIntMvPowerSeries p X.h →+* padicIntMvPowerSeries p X.h)) (X.ke e') (closed l)
    rw [← entry, (X.l e e' (closed l)).2, (induced e).2 _ this q rfl, funext (entry e' · l)]
    rfl
  have linear (n) (hn : n ∈ X.g.ker) : ((γ n).1 : F →+* F) = .id F :=
    IsFractionRing.ringHom_ext (A := padicIntMvPowerSeries p X.h) fun x => ((induced n).1 x).trans (by rw [M.ringAction_eq_one_of_mem_ker_atEveryPrime X hn]; rfl)
  refine ⟨ne, ?_⟩
  rw [lieAlgebra_eq_of_smul (ρ := fun n : X.g.ker => (γ n).2.1) unit fun n => Matrix.ext fun k l => by
    rw [Matrix.smul_apply, ← entry, M.ringAction_eq_one_of_mem_ker_atEveryPrime X n.2]
    exact (mul_inv_cancel_left₀ unit _).trans (congrArg (algebraMap _ F) (congrFun (mulVec_mulVec ..) k))]
  replace reduces := reduces fun _ _ _ _ slots => slots ▸ M.order_le_four_and_order_eq_atEveryPrime X monodromy_lemma_holds_atEveryPrime large
  replace irreducible := irreducible (S.w6_of_atEveryPrime coneFrameCocycles_holds_atEveryPrime cl_holds_atEveryPrime S.decomposableVectorStatement_holds p G W X (by omega))
  exact (lieAlgebra_of_normal_subgroup (by simpa) X.g.ker mul (fun n hn => congrArg DFunLike.coe (linear n hn)) reduces
    irreducible).imp_right (·.resolve_right (none ∘ form))

theorem not_scalar {N : Subgroup G} {ψ : X.U.Q →* ℂ_[p]} (hψ : Continuous ψ) {ρ : N →* Matrix (Fin r) (Fin r) ℂ_[p]}
    (hr : 2 ≤ r) (action : BigImage₂.IsTwistedCohomologyAction X.α ψ ρ) (simple : ∀ O : OpenSubgroup G, M.IsSimpleUnder X.α ↑(N ⊓ O.toSubgroup) ψ) :
    ¬∀ᶠ n in 𝓝 1, ∃ c : ℂ_[p], ρ n = c • 1 := fun scalar => by
  obtain ⟨θ, onto, action⟩ := action
  obtain ⟨U, hU, scalar⟩ := (mem_nhds_induced Subtype.val (1 : N) _).1 scalar
  obtain ⟨O, hO⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one isOpen_interior
    (mem_interior_iff_mem_nhds.2 hU)
  obtain ⟨k, l, ne⟩ := (Fin.nontrivial_iff_two_le.2 hr).exists_pair_ne
  have le : TwistedCoboundaries ψ ≤ ContinuousTwistedCocycles ψ := (Submodule.span_singleton_le_iff_mem ..).2 (IR.character_sub_one_mem_Zc hψ)
  have lift (k) : ∃ c ∈ ContinuousTwistedCocycles ψ, θ c = Pi.single k 1 := onto.ge trivial
  refine (simple O.toOpenSubgroup (ContinuousTwistedCocycles ψ ⊓ LinearMap.ker (.proj k ∘ₗ θ))
    (fun c hc => ⟨le hc, congrFun ((action c (le hc)).1.2 hc) k⟩) inf_le_left ?_).elim (fun h => ?_) fun h => ?_
  · rintro e ⟨mem, near⟩ fixed c ⟨hc, zero : θ c k = 0⟩
    obtain ⟨s, hs⟩ := scalar (a := ⟨e⁻¹, inv_mem mem⟩) (interior_subset (s := U) (hO (O.toSubgroup.inv_mem near)))
    have ⟨cont, crossed⟩ := IR.mem_Zc_iff_continuous_cocycle.1 hc
    refine ⟨IR.mem_Zc_iff_continuous_cocycle.2 ⟨cont.comp (X.ca e), fun x y => ?_⟩, ?_⟩
    · simp [crossed, ← congrFun fixed x]
    · simpa [hs, smul_mulVec, zero] using congrFun ((action c hc).2 ⟨e⁻¹, inv_mem mem⟩) k
  · obtain ⟨c, hc, value⟩ := lift l
    simpa [value] using (action c hc).1.2 (h.le ⟨hc, by simp [value, ne]⟩)
  · obtain ⟨c, hc, value⟩ := lift k
    simpa [value] using (h.ge hc).2

theorem torelli_big_image_at_generic_characters (weights : Kw p X.α) (genus : 7 ≤ X.U.g) (whole : X.h = 2 * X.U.g) (none : ¬KeepsForm X) :
    VirtuallySolubleAction.HoldsOffFinitelyManyWalls X.τ.ker 1 fun ψ : X.U.Q →* ℂ_[p] => ∀ r (ρ : X.g.ker →* Matrix (Fin r) (Fin r) ℂ_[p]),
      BigImage₂.IsTwistedCohomologyAction X.α ψ ρ → BigImage₂.HasBigAdjointSpan (.range ρ) := by
  classical
  obtain ⟨r, hr, i, j, c, chart⟩ : ∃ r ≥ 3, ∃ (i j : _) (c : Fin r → Fin X.U.g ⊕ Fin X.U.g), BigImage₂.IsComplementIndexing c i j :=
    ⟨_, by simp; omega, .inl ⟨0, by omega⟩, .inr ⟨0, by omega⟩, BigImage₂.exists_isComplementIndexing_of_ne Sum.inl_ne_inr⟩
  have card : 3 ≤ Fintype.card (Fin r) := by simpa
  have : IsDomain (padicIntMvPowerSeries p X.h) := NoZeroDivisors.to_isDomain _
  have : CharZero (padicIntMvPowerSeries p X.h) := (MvPowerSeries.constantCoeff (R := ℤ_[p])).charZero
  obtain ⟨ne, cases⟩ := torelli_lieAlgebra_at_generic_point X (FractionRing (padicIntMvPowerSeries p X.h)) whole none hr chart
  obtain ⟨f, hf, special⟩ := BigImage₂.scalarOrFullLieAlgebraSpecializes_holds (FractionRing (padicIntMvPowerSeries p X.h)) _ card _
    (.range fun n : X.g.ker => BigImage₂.subquotientMatrix X.ρ X.d c i j (X.J n).1)
  obtain ⟨T, hT, monsky⟩ := exists_walls (mul_ne_zero hf ne)
  obtain ⟨T', hT', simple⟩ := BigImage₂.simpleUnderOpenSubgroups_of_premises_atEveryPrime coneFrameCocycles_holds_atEveryPrime (M.normalSubgroupSimpleOrScalar_of_lemmas_atEveryPrime coneFrameCocycles_holds_atEveryPrime monodromy_lemma_holds_atEveryPrime K.s1_holds)
    S.s2_holds_atEveryPrime A.exists_common_scalar_not_isOfFinOrder_atEveryPrime (S.w6_of_atEveryPrime coneFrameCocycles_holds_atEveryPrime cl_holds_atEveryPrime S.decomposableVectorStatement_holds) p G W X weights genus whole
  choose s hs using fun a => X.ok.2.2.1 (ofAdd a)
  refine ⟨T.image s ∪ T', Finset.forall_mem_union.2 ⟨by simpa [hs] using hT, hT'⟩,
    fun ψ hψ disc off r' ρ' action' => ?_⟩
  rw [Finset.forall_mem_union] at off
  obtain ⟨ev, torsion, rfl⟩ := ((coneFrameCocycles_holds_atEveryPrime p G W X).2.1 ψ).1 (M.exists_level_of_finite_order_character_atEveryPrime X hψ disc)
  have generic := monsky ev torsion (by simpa [X.k, hs] using off.1)
  rw [map_mul, mul_ne_zero_iff] at generic
  obtain ⟨ρ, cont, action, scaled, unique⟩ := BigImage₂.matricesAtTorsionPoint_holds_atEveryPrime p G W X X.g.ker r c i j ev le_rfl chart torsion generic.2
  replace special := special _ ev generic.1
  simp only [← Set.range_comp, Function.comp_def, lieAlgebra_eq_of_smul generic.2 scaled] at special
  refine (unique r' ρ' action').1 <| BigImage₂.hasBigAdjointSpan_of_conjugationLieAlgebra_eq_top _ _ card (MonoidHom.mrange ρ) <| special.2 <|
    cases.resolve_left fun h => ?_
  exact not_scalar X (IsLocallyConstant.continuous hψ) (by omega) action (simple _ hψ disc off.2)
    (BigImage₂.scalarNearOneByLogarithms_holds p _ _ ρ cont (special.1 h))

end MainClauses.AnabelianReciprocity.ProP.Dyadic.Big
