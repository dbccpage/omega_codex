import Gln.AnabelianGeometry.PadicSection.RationalPoint.ConfigurationModel
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.PuncturedLine.ImageOverPadicClosure
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPCurveGroup.LocalEquivalence
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.TreeAndVertexCurves
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SmoothCurveNoNode.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HomologyCharacter.CompleteCurves

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.PadicSection.Point.Config
open Multiplicative AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal ProPGrothendieck.CuspidalExtension
open AbsoluteGrothendieck.L0 (Qb)
open AbsoluteGrothendieck.ResiduesAndForms.C.Res (Place)
open AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch (gen)
open AbsoluteGrothendieck.CurveSurfaceGroup (Grp IsCuspGeneratorFamily Eps NuO Ine FixesMaxProPUnramifiedExtension)
open ProPGrothendieck.MeasureValuedCocycles (Pf cy)
open scoped Pointwise

section Transport
variable {p : ℕ} {k M Ω Ω' : Type} [Field k] [Field M] [Algebra k M] [Field Ω] [Algebra M Ω]
  [Algebra.IsAlgebraic M Ω] [Field Ω'] [Algebra M Ω'] [Algebra.IsAlgebraic M Ω'] (e : Ω ≃ₐ[M] Ω')

theorem continuous_autCongr : Continuous e.autCongr :=
  AbsoluteGrothendieck.CurveSurfaceGroup.continuous_algEquiv_of_eventually_eq _ fun γ z => Filter.mem_of_superset
    ((AbsoluteGrothendieck.CurveSurfaceGroup.isOpen_setOf_algEquiv_apply_eq (e.symm z) (γ (e.symm z))).mem_nhds rfl) fun _ hδ => congrArg e hδ

theorem mem_ker_proP_autCongr {S : Finset (Place k M)} {γ : Ω ≃ₐ[M] Ω} (h : FixesMaxProPUnramifiedExtension p S γ) :
    FixesMaxProPUnramifiedExtension p S (e.autCongr γ) := by
  intro N hN hopen hindex hinertia
  refine h (N.comap e.autCongr.toMonoidHom) (hN.comap _) (hopen.preimage (continuous_autCongr e))
    (by rwa [Subgroup.index_comap_of_surjective _ e.autCongr.surjective]) fun V O δ hV hδ =>
      hinertia V (O.comap (e.symm : Ω' →+* Ω)) _ hV ⟨?_, fun z => ?_⟩
  · ext z
    simp [← hδ.1]
  · simpa using hδ.2 (e.symm z)

end Transport

variable {p : ℕ} [Fact p.Prime] {M Ω L : Type} [Field M] [Algebra (RatFunc (Qb p)) M]
  [FiniteDimensional (RatFunc (Qb p)) M] [Algebra (Qb p) M] [IsScalarTower (Qb p) (RatFunc (Qb p)) M]
  [Field Ω] [Algebra M Ω] [IsAlgClosure M Ω] [Field L] [Algebra L M] [Algebra L Ω]
  [IsScalarTower L M Ω] [IsGalois L Ω] [Normal L M] {res : (Ω ≃ₐ[L] Ω) →* padicAbsGaloisGroup p}
  {Γ : Subgroup (padicAbsGaloisGroup p)} {Δ E P E₂ : Type} [Group Δ] [TopologicalSpace Δ] [Group E]
  [TopologicalSpace E] [Pf E] [Group P] [TopologicalSpace P] [Pf P] [Group E₂] [TopologicalSpace E₂]
  [Pf E₂]

theorem IsModel.isCurveE (h : IsModel M res) {pr : E →* Γ} (hprc : Continuous pr)
    (hprs : Function.Surjective pr) {i : (Ω ≃ₐ[L] Ω) →* E} (hc : Continuous i)
    (hs : Function.Surjective i) (hres : ∀ γ, (pr (i γ)).1 = res γ) {S : Finset (Place (Qb p) M)}
    (hker : ∀ δ : Ω ≃ₐ[M] Ω, i (δ.restrictScalars L) = 1 ↔ FixesMaxProPUnramifiedExtension p S δ) {n : ℕ}
    {b : Fin n → Place (Qb p) M} (hb : Function.Injective b) (hS : ∀ V, V ∈ S ↔ ∃ c, b c = V)
    (hfix : ∀ (γ : Ω ≃ₐ[L] Ω) c, FixesPlace γ (b c)) :
    (∃ π : AbsoluteGrothendieck.ClassGroupPTorsion.GaM M →* pr.ker, Grp p S π) ∧
      ∃ x : Fin n → pr.ker, AbsoluteGrothendieck.CrossedProductExtension.IsCurveE p pr.ker.subtype pr x (gen (Qb p) M) := by
  have : Pf pr.ker := profinite_of_isClosed (isClosed_eq hprc continuous_const)
  obtain ⟨e⟩ : Nonempty (AlgebraicClosure M ≃ₐ[M] Ω) := ⟨IsAlgClosure.equiv ..⟩
  have : IsGalois L (AlgebraicClosure M) := .of_algEquiv (e.restrictScalars L).symm
  let c := (e.restrictScalars L).autCongr
  have happly (γ) (z z' : M) : c γ (algebraMap M Ω z) = algebraMap M Ω z' ↔
      γ (algebraMap M _ z) = algebraMap M _ z' := by
    change e (γ (e.symm _)) = _ ↔ _
    rw [e.symm.commutes, ← e.commutes, e.injective.eq_iff]
  have hone (γ) : pr (i γ) = 1 ↔ ∃ δ : Ω ≃ₐ[M] Ω, δ.restrictScalars L = γ := by
    rw [← h.eq_one_iff, ← hres, OneMemClass.coe_eq_one]
  let π : AbsoluteGrothendieck.ClassGroupPTorsion.GaM M →* pr.ker :=
    ((i.comp (geometricGaloisInclusion₃ h.fields)).comp e.autCongr.toMonoidHom).codRestrict _
      fun δ => (hone _).2 ⟨e.autCongr δ, rfl⟩
  have hπ : Grp p S π := by
    refine ⟨((hc.comp (continuous_puncturedCurve_res h.fields)).comp (continuous_autCongr e)).subtype_mk _, ?_,
      fun δ => Subtype.ext_iff.trans ((hker (e.autCongr δ)).trans ⟨fun hδ => ?_, mem_ker_proP_autCongr e⟩)⟩
    · rintro ⟨y, hy⟩
      obtain ⟨γ, rfl⟩ := hs y
      obtain ⟨δ, rfl⟩ := (hone γ).1 hy
      obtain ⟨δ, rfl⟩ := e.autCongr.surjective δ
      exact ⟨δ, rfl⟩
    · exact e.autCongr.symm_apply_apply δ ▸ mem_ker_proP_autCongr e.symm hδ
  obtain ⟨⟨ε, hε⟩, -, hgen⟩ := AbsoluteGrothendieck.CurveSurfaceGroup.curveGroupExists_holds p (Qb p) M (AlgebraicClosure M) S
  choose O hO using fun a => (AbsoluteGrothendieck.CurveSurfaceGroup.inertia_image_finite_pGroup_holds p (Qb p) M (AlgebraicClosure M) ε (b a) hε).1
  choose ν hν using fun a => (hgen _ π hπ).2 ε hε (b a) (O a) (hO a)
  refine ⟨⟨π, hπ⟩, fun a => π (ν a), image_curve_group_padicClosure p _ pr hprs Subtype.val_injective _ M L
    (i.comp c.toMonoidHom) (hc.comp (continuous_autCongr _)) (hs.comp c.surjective)
    (fun γ a => (happly ..).1 ?_) (fun γ hγ z => (happly ..).1 ?_) S b ε π hε hπ
    ⟨hb, hS, fun a => ⟨ν a, ⟨O a, hν a⟩, .refl _⟩⟩ (fun _ => rfl)
    fun γ a z z' hz => hfix (c γ) a z z' ((happly ..).2 hz)⟩
  · rw [h.apply_const, ← hres]
    rfl
  · obtain ⟨δ, hδ⟩ := (hone (c γ)).1 hγ
    exact hδ ▸ δ.commutes z

theorem IsModel.noNode (h : IsModel M res) (hp : p ≠ 2) (hg : 2 ≤ gen (Qb p) M)
    (N : Mx (cyclotomic Γ) (gen (Qb p) M) 0 Δ E) {i : (Ω ≃ₐ[L] Ω) →* E} {π : (Ω ≃ₐ[M] Ω) →* Δ}
    (hc : Continuous i) (hs : Function.Surjective i) (hres : ∀ γ, (N.π (i γ)).1 = res γ)
    (hπ : Grp p (∅ : Finset (Place (Qb p) M)) π) (hi : ∀ δ, i (δ.restrictScalars L) = N.j (π δ)) :
    AbsoluteGrothendieck.ClosedSurfaceGroups.NoStableNoncuspidalClassInExtension p N.π.toMonoidHom Fin.elim0 := by
  have hΓ : IsOpen (Γ : Set (padicAbsGaloisGroup p)) :=
    Subgroup.isOpen_mono (by rintro _ ⟨γ, rfl⟩; exact hres γ ▸ (N.π (i γ)).2) h.isOpen
  obtain ⟨⟨ρ, hρ⟩, x, hx⟩ := h.isCurveE (pr := N.π.toMonoidHom) N.π.continuous N.surj hc hs hres
    (S := ∅) (fun δ => by rw [hi, map_eq_one_iff _ N.inj, hπ.2.2]) (b := Fin.elim0)
    (fun a => a.elim0) (by simp) fun _ a => a.elim0
  obtain rfl : x = Fin.elim0 := Subsingleton.elim ..
  have : Pf N.π.toMonoidHom.ker := profinite_of_isClosed (isClosed_eq N.π.continuous continuous_const)
  have : Pf (⊤ : Subgroup N.π.toMonoidHom.ker) := profinite_of_isClosed isClosed_univ
  obtain ⟨⟨ε, hε⟩, -, hpro⟩ := AbsoluteGrothendieck.CurveSurfaceGroup.curveGroupExists_holds p (Qb p) M (AlgebraicClosure M) ∅
  obtain ⟨-, α, β, x, -, ⟨hrel, huniv⟩, -⟩ := AbsoluteGrothendieck.CurveSurfaceGroup.curveGroupMarkedType_holds p hp M (AlgebraicClosure M) _
    (ρ.codRestrict (⊤ : Subgroup N.π.toMonoidHom.ker) fun _ => trivial) ∅ ε 0 Fin.elim0 Fin.elim0
    ⟨hρ.1.subtype_mk _, fun y => (hρ.2.1 y).imp fun _ hy => Subtype.ext hy,
      fun δ => Subtype.ext_iff.trans (hρ.2.2 δ)⟩ hε ⟨fun a => a.elim0, by simp, fun a => a.elim0⟩
  refine ((AbsoluteGrothendieck.CharacterOnH2FromWeights.completeCurveLocalTheorem_holds p hp Γ E N.π.toMonoidHom _ α β hΓ N.π.continuous N.surj
    (hpro _ ρ hρ).1 ⟨hg, ?_, fun D _ _ hD a b hab => ?_⟩).2 hx).2.2
  · simpa only [AbsoluteGrothendieck.CuspedSurfaceGroupWeights.rel, List.ofFn_zero, List.prod_nil, mul_one] using hrel
  · simpa only [IsEmpty.forall_iff, and_true] using
      huniv D hD a b Fin.elim0 (by simpa [AbsoluteGrothendieck.CuspedSurfaceGroupWeights.rel] using hab)

omit [Pf E] in
theorem isHodgeTateOver_of_fibre {g : ℕ} {N : Mx (cyclotomic Γ) g 0 Δ E}
    (U : AddedCusp N (MonoidHom.id E) P E₂) {T : Subgroup E} {A : Subgroup E₂}
    (hA : ∀ e, U.N.π e ∈ T → e ∈ A) {Γ' : Subgroup (padicAbsGaloisGroup p)} {pr : A →* Γ'}
    (hpr : ∀ e, (pr e).1 = N.π (U.N.π e)) (hker : ∀ e, pr e = 1 → ∃ q, U.N.j q = e)
    (hW : AbsoluteGrothendieck.CrossedProductExtension.KernelHomologyHodgeTateZeroOne p pr) : IsHodgeTateOver U T := by
  have hj (q) : U.N.π (U.N.j q) = 1 := (U.N.ex _).2 ⟨q, rfl⟩
  obtain ⟨θ, hθ⟩ : ∃ θ : P ≃ₜ* pr.ker, ∀ q, (θ q).1.1 = U.N.j q := by
    let j : P →* pr.ker := (U.N.j.toMonoidHom.codRestrict A fun q =>
      hA (U.N.j q) (hj q ▸ T.one_mem)).codRestrict _ fun q => Subtype.ext ((hpr _).trans (by simp [hj]))
    let θ : P ≃* pr.ker := .ofBijective j ⟨fun a b hab => U.N.inj (congrArg (·.1.1) hab),
      fun e => (hker e.1 e.2).imp fun _ hq => Subtype.ext (Subtype.ext hq)⟩
    have hθ : Continuous θ.toEquiv := (U.N.j.continuous.subtype_mk _).subtype_mk _
    exact ⟨⟨θ, hθ, hθ.continuous_symm_of_equiv_compact_to_t2⟩, fun _ => rfl⟩
  intro V hV φ hφ
  let V' := V.comap θ.symm.toMulEquiv.toMonoidHom
  have hmem (q) : θ q ∈ V' ↔ q ∈ V := by
    change θ.symm (θ q) ∈ V ↔ _
    rw [θ.symm_apply_apply]
  let f : V →* V' := (θ.toMulEquiv.toMonoidHom.comp V.subtype).codRestrict _ fun q => (hmem q).2 q.2
  let f' : V' →* V := θ.symm.toMulEquiv.toMonoidHom.subgroupComap V
  have hf : Continuous f := (θ.continuous.comp continuous_subtype_val).subtype_mk _
  have hf' : Continuous f' := (θ.symm.continuous.comp continuous_subtype_val).subtype_mk _
  have hspan := Submodule.apply_mem_span_image_of_mem_span (LinearMap.funLeft ℂ_[p] ℂ_[p] f)
    (hW V' (hV.preimage θ.symm.continuous) (φ ∘ f')
      ⟨hφ.1.comp hf', fun u v => (congrArg φ (map_mul f' u v)).trans (hφ.2 _ _)⟩)
  rw [show LinearMap.funLeft ℂ_[p] ℂ_[p] f (φ ∘ f') = φ from
    funext fun q => congrArg φ (Subtype.ext (θ.symm_apply_apply q))] at hspan
  refine Submodule.span_mono ?_ hspan
  rintro _ ⟨ψ, ⟨hψ, k, O, hk, ⟨W, hWopen, hWO⟩, heigen⟩, rfl⟩
  obtain ⟨O', hO'⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one hWopen
    (hWO.ge O.one_mem)
  refine ⟨⟨hψ.1.comp hf, fun u v => (congrArg ψ (map_mul f u v)).trans (hψ.2 _ _)⟩, k, O'.toSubgroup,
    hk, O'.isOpen, fun e he heT u y hy => ?_⟩
  obtain ⟨hyV, heq⟩ := heigen ⟨e, hA e heT⟩ (hWO.le (hO' he)) (f u) (θ y)
    (Subtype.ext (by rwa [← hθ, ← hθ] at hy))
  rw [hpr] at heq
  exact ⟨(hmem y).1 hyV, heq⟩

omit [Pf E] in
theorem IsModel.isHodgeTateOver (h : IsModel M res) (hp : p ≠ 2) (hg : 2 ≤ gen (Qb p) M)
    {N : Mx (cyclotomic Γ) (gen (Qb p) M) 0 Δ E} (U : AddedCusp N (MonoidHom.id E) P E₂) {T : Subgroup E}
    {η : Place (Qb p) M} (hη : ∀ γ : Ω ≃ₐ[L] Ω, FixesPlace γ η) {Θ : (Ω ≃ₐ[L] Ω) →* E₂}
    {π : (Ω ≃ₐ[M] Ω) →* P} (hc : Continuous Θ) (hT : Θ.range = T.comap U.N.π.toMonoidHom)
    (hres : ∀ γ, (N.π (U.N.π (Θ γ))).1 = res γ) (hπ : Grp p {η} π)
    (hΘ : ∀ δ, Θ (δ.restrictScalars L) = U.N.j (π δ)) : IsHodgeTateOver U T := by
  have : Pf Θ.range := profinite_of_isClosed (isCompact_range hc).isClosed
  let pr : Θ.range →* res.range :=
    (Γ.subtype.comp ((N.π.comp U.N.π).toMonoidHom.comp Θ.range.subtype)).codRestrict _ (by
      rintro ⟨_, γ, rfl⟩
      exact ⟨γ, (hres γ).symm⟩)
  have hprc : Continuous pr :=
    (continuous_subtype_val.comp ((N.π.comp U.N.π).continuous.comp continuous_subtype_val)).subtype_mk _
  have hprs : Function.Surjective pr := by
    rintro ⟨_, γ, rfl⟩
    exact ⟨Θ.rangeRestrict γ, Subtype.ext (hres γ)⟩
  obtain ⟨-, x, hx⟩ := h.isCurveE hprc hprs (i := Θ.rangeRestrict) (hc.subtype_mk _)
    Θ.rangeRestrict_surjective hres (S := {η})
    (fun δ => by rw [← hπ.2.2, ← map_eq_one_iff _ U.N.inj, ← hΘ]; exact Subtype.ext_iff)
    (b := fun _ : Fin 1 => η) (Function.injective_of_subsingleton _) (by simp [eq_comm]) fun γ _ => hη γ
  refine isHodgeTateOver_of_fibre U (pr := pr) (fun _ he => hT.ge he) (fun _ => rfl) ?_
    (AbsoluteGrothendieck.SmoothCurveNoNode.curveGroupIsMarkedExtension_holds p (AbsoluteGrothendieck.MarkedGraphOfGroups.nodeGivesBranchPoint_holds₂ p) hp _ _ pr _ 1 x h.isOpen hprc hprs le_rfl (by omega)
      hx).2.2.2.1
  rintro ⟨_, γ, rfl⟩ hγ
  obtain ⟨δ, rfl⟩ := (h.eq_one_iff γ).1 ((hres γ).symm.trans (congrArg Subtype.val hγ))
  exact ⟨_, (hΘ δ).symm⟩

end MainClauses.AnabelianReciprocity.PadicSection.Point.Config
