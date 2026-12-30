import Gln.ArtinConjecture.AllFields.EveryField.Operators.ConstantTermRatio.Defs
import Gln.ArtinConjecture.AllFields.EveryField.Operators.WittRing
import Gln.ArtinConjecture.AllFields.EveryField.Operators.Measure
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.BoundaryRing.Specialisation
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Characters.GlobalRankOne.ReciprocityComparison
import Gln.ArtinConjecture.AllFieldsProofs.Operators.KappaUniqueness.CyclotomicFactorContinuity
import Gln.ArtinConjecture.AllFieldsProofs.Operators.ConstantTermLift.BigCell
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical
open Matrix Filter Topology Function IsLocalRing
namespace ArtinAllFields.EF.Op.ConstantTermRatio.W
open ArtinSoluble (PComplete IsFiniteZpModule)
open ArtinSoluble.L ArtinSoluble.L.Loc ArtinSoluble.L.Vec ArtinAllFields.Cx.Lc
open ArtinSoluble.C.Rec (Pole)
variable {p : ℕ} [Fact p.Prime] [Fact (7 ≤ p)] {𝔈 : Curve p} {K : PField p} [FiniteDimensional ℚ_[p] K] (F : Model 𝔈 K) (s : Bool) {N a b : ℕ}
  [NeZero N] [NeZero a] [NeZero b] {G : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] {E : Edge p G} (S : Site K E) {Λ : Type} [CommRing Λ] [IsLocalRing Λ]
  [IsNoetherianRing Λ] [IsAdicComplete (maximalIdeal Λ) Λ] [PComplete p Λ] [Algebra (Z2 p) Λ]

section
variable {X Z Q A B : Type} [TopologicalSpace X] [CommRing A] [CommRing B]

theorem cc_comb [Fintype Q] (j : A →+* B) (w : Q → B) {f : Q → X → A} (h : ∀ q, IsCc (f q)) : IsCc fun x => ∑ q, w q * j (f q x) :=
  have := IsSch.sum (s := .univ) fun q _ => IsSch.comp (O := .univ) ⟨(h q).1, (h q).2, by simp⟩ (fun y => w q * j y) (by simp)
  ⟨this.1, this.2⟩

theorem cc_homeo {f : X → A} (h : IsCc f) (e : X ≃ₜ X) : IsCc fun x => f (e x) := ⟨h.1.comp_continuous e.continuous, h.2.comp_homeomorph e⟩

theorem cc_fixed [Group X] [IsTopologicalGroup X] [Group Z] [TopologicalSpace Z] [CompactSpace Z] {f : X → A} (h : IsCc f) (c : Z →* X) (hc : Continuous c) :
    ∀ᶠ z in 𝓝 1, ∀ x, f (x * c z) = f x := by
  have := (IsCompact.mul h.2 (isCompact_range hc)).eventually_forall_of_forall_eventually (x₀ := (1 : Z)) (P := fun z x => f (x * c z) = f x) fun x _ => by
    filter_upwards [(h.1.comp_continuous (continuous_snd.mul (hc.comp continuous_fst))).eventually_eq (1, x), (h.1.comp_continuous continuous_snd).eventually_eq ((1 : Z), x)] with y u v
    exact u.trans (.trans (by simp) v.symm)
  refine this.mono fun z k x => by_contra fun n => n (k x ?_)
  by_cases e : f x = 0
  · exact ⟨_, subset_tsupport f (e ▸ n : f (x * c z) ≠ 0), _, ⟨z⁻¹, rfl⟩, by simp⟩
  · exact ⟨_, subset_tsupport f e, _, ⟨1, rfl⟩, by simp⟩

open ArtinAllFieldsProofs.BigCellConstantTerm in
theorem finite_parabolicConstantTerm {f : GL (Fin (a + b)) K → A} (h : IsCc f) (l) :
    (support fun y : _ ⧸ AddSubgroup.closure (radInt K a b) => f (rad y.out * levi l)).Finite := by
  have := QuotientAddGroup.discreteTopology (N := .closure (radInt K a b)) (by rw [closure_radInt]; exact (isClopen_radInt a b).2)
  refine (IsCompact.image h.2 ((QuotientAddGroup.continuous_mk (N := .closure (radInt K a b))).comp (continuous_blockB.comp (continuous_mul_const (levi l)⁻¹)))).finite_of_discrete.subset
    fun y n => ⟨_, subset_tsupport f n, ?_⟩
  simp only [Function.comp_apply, mul_inv_cancel_right]
  simp [bB, rad, tri]

theorem parabolicConstantTerm_comb [Fintype Q] (j : A →+* B) (w : Q → B) {f : Q → GL (Fin (a + b)) K → A} (h : ∀ q, IsCc (f q)) (l) :
    parabolicConstantTerm (fun x => ∑ q, w q * j (f q x)) l = ∑ q, w q * j (parabolicConstantTerm (f q) l) :=
  (finsum_sum_comm _ _ fun q _ => (finite_parabolicConstantTerm (h q) l).subset fun y n e => n (by simp only at e; simp [e])).trans <|
    Finset.sum_congr rfl fun q _ => (((AddMonoidHom.mulLeft (w q)).comp j.toAddMonoidHom).map_finsum (finite_parabolicConstantTerm (h q) l)).symm
end

theorem cen_comm (z) (g : GL (Fin N) K) : cen N F z * g = g * cen N F z := Units.ext (by simp [GroupRingFactorisation.coe_cen])

theorem levi_cen (z) : levi (cen a F z, cen b F z) = cen (a + b) F z := Units.ext <| by
  rw [GroupRingFactorisation.coe_cen, ← map_one (blk (a := a) (b := b) (B := K)), ← map_smul, ← fromBlocks_one, fromBlocks_smul, smul_zero, smul_zero, ← GroupRingFactorisation.coe_cen, ← GroupRingFactorisation.coe_cen]; rfl

theorem isCont_cyc (n : ℕ) {f : GL (Fin N) K → Λ} (h : IsCc f) : IsCont (maximalIdeal Λ) fun g => toUnramifiedQuadraticIntegers (cyc g.val.det ^ n) • f g := by
  simp only [Algebra.smul_def]
  exact (IsCont.of_cc h).mul_left fun e => LocalMeasure.smooth_iff.2 fun g => (KappaUniqueness.cyc_det_near g e).mono fun _ k =>
    KappaUniqueness.map_toQuadraticIntegers_sub_mem_pow _ (PComplete.mem_maximalIdeal p Λ) (KappaUniqueness.pow_dvd_pow_sub k n)

theorem mv_unit (n : ℕ) {f : GL (Fin N) K → Λ} (h : IsCc f) (su : support f ⊆ cpt K N) (u : IsUnit (f 1)) : ∃ α, IsUnit (mv F s S n f α) :=
  mu_unit F s S Λ (isCont_cyc n h) (fun g k => su (right_ne_zero_of_smul k)) (g := 1) (by simpa [KappaUniqueness.cyc_one] using u)

theorem mv_comb [Algebra (Witt p) Λ] [Agree p Λ] {Q : Type} [Fintype Q] (w : Q → Λ) {f : Q → GL (Fin N) K → Witt p} (h : ∀ q, IsCc (f q)) (n α) :
    mv F s S n (fun x => ∑ q, w q * algebraMap _ Λ (f q x)) α = ∑ q, w q • E.spec (algebraMap (Witt p) Λ) (mv F s S n (f q) α) := by
  have d := (isMeas F s N S Λ).dist α
  have le : E.𝕀 (Witt p) ≤ (E.𝕀 Λ).comap (E.spec (algebraMap (Witt p) Λ)) := Ideal.map_le_iff_le_comap.2 fun x k => by
    rw [Ideal.mem_comap, Ideal.mem_comap, Edge.map_algebraMap]; exact Ideal.mem_map_of_mem _ (E.isHom_id.I_le (algebraMap (Witt p) Λ) k)
  have c (q) := (isCont_cyc n (h q)).map _ (Weak.max_le (Witt p) E)
  refine .trans (congrArg (adic _ _) (funext fun g => ?_)) ((adic_sum d (s := .univ) fun q _ => ((c q).map _ le).const_mul (algebraMap Λ _ (w q))).trans (Finset.sum_congr rfl fun q _ => ?_))
  · simp only [Edge.spec_algebraMap, Algebra.smul_def, Finset.mul_sum, map_sum, map_mul, WittRing.alg_alg]
    exact Finset.sum_congr rfl fun _ _ => mul_left_comm ..
  · rw [adic_const_mul d ((c q).map _ le), Algebra.smul_def, mv, mu, map_adic ((isMeas F s N S _).dist α) (c q) _ le]
    congr 2; ext1 U
    exact (meas_map F s S _ S E.isHom_id _ (fun _ _ => rfl) (WittRing.alg_alg Λ) (fun _ _ => rfl) α).symm

variable (p) in
theorem exists_ring (n : ℕ) [NeZero n] : ∃ (Λ : Type) (_ : CommRing Λ) (_ : IsLocalRing Λ) (_ : IsNoetherianRing Λ) (_ : IsAdicComplete (maximalIdeal Λ) Λ)
    (_ : PComplete p Λ) (_ : Algebra (Z2 p) Λ) (_ : Algebra (Witt p) Λ) (ι : Λ →+* ℂ_[p]), IsEmb ι ∧ (∀ z : Witt p, ι (algebraMap _ Λ z) = z) ∧ ∃ ζ : Λ, IsPrimitiveRoot ζ n := by
  obtain ⟨ζ, h⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (PadicAlgCl p) n
  obtain ⟨L, _, a, b⟩ : ∃ L : PField p, FiniteDimensional ℚ_[p] L ∧ Q2 p ≤ L ∧ ζ ∈ L :=
    have := IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral (R := ℚ_[p]) ζ)
    ⟨Q2 p ⊔ .adjoin _ {ζ}, inferInstance, le_sup_left, le_sup_right (a := Q2 p) (IntermediateField.mem_adjoin_simple_self _ ζ)⟩
  let al := (inc.codRestrict (ArtinSoluble.C.Rec.CompletedUnramifiedIntegers p L) fun z => unramifiedQuadratic_integers_le a ⟨z, z.2, rfl⟩).toAlgebra
  refine ⟨ArtinSoluble.C.Rec.CompletedUnramifiedIntegers p L, inferInstance, inferInstance, inferInstance, CharacterCase.PluckerOverconvergence.complete _, ⟨ArtinSoluble.C.Rec.LF.isAdicComplete ?_⟩,
    al, (Subring.inclusion (CharacterCase.GlobalRankOne.witt_le L)).toAlgebra, Subring.subtype _,
    ⟨CharacterCase.PluckerOverconvergence.isPoint _, Subtype.val_injective, fun _ => rfl⟩, fun _ => rfl,
    ⟨algebraMap _ ℂ_[p] ζ, subset_closure (Subring.subset_closure (.inl ⟨cEmb L.val, ⟨ζ, b⟩, rfl⟩)), (norm_algebraMap' ℂ_[p] ζ).trans_le (h.isOfFinOrder (NeZero.ne _)).norm_eq_one.le⟩,
    IsPrimitiveRoot.coe_submonoidClass_iff.1 (h.map_of_injective (algebraMap (PadicAlgCl p) ℂ_[p]).injective)⟩
  rw [Subring.coe_natCast, ← map_natCast (algebraMap ℚ_[p] ℂ_[p]), norm_algebraMap']; exact Padic.norm_p_lt_one

end ArtinAllFields.EF.Op.ConstantTermRatio.W
