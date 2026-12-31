import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Reduction.Part05
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part01.Part05.Part03

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.E
open Filter Topology IntermediateField ProPGrothendieck.CurveTowers ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.SurfaceActionLimitTower.C Module
open AbsoluteGrothendieck.L0 (Qb)
open ProPGrothendieck.CurveTowers.M (ciF ci_rk ci_res)
open ProPGrothendieck.CurveTowers.A (actsAsExtensionElement actsAsExtensionElement_mul actsAsExtensionElement_galois injective_projection_prod_conj actsAsExtensionElement_unique exists_action_openSubgroup_preserving_character)
variable {p : ℕ} [Fact p.Prime] {K κ Ω E Q : Type} [Field K] [Field κ] [Algebra K κ] [Field Ω] [Algebra (Qb p) Ω] [Group E] [Group Q] [IsAlgClosed Ω]
theorem ci_lo {M : IntermediateField (Qb p) Ω} {h : Ge M →* Q} {ι : κ →+* Qb p} {j : Q →* E} {π : E →* (κ ≃ₐ[K] κ)} (cv : Cv M ∅) (pk : π.ker = j.range) (lo : Lo ι h j π) :
    ∃ B : Finset Ω, adjoin (Qb p) (B : Set Ω) = M ∧ ∀ γ : RingAut Ω, (∀ z ∈ B, γ z = z) →
      (∀ c : ℚ_[p], γ (algebraMap (Qb p) Ω (algebraMap _ _ c)) = algebraMap (Qb p) Ω (algebraMap _ _ c)) → ∃ e, actsAsExtensionElement ι h j π γ e := by
  classical
  obtain ⟨S₀, rfl⟩ := cv.1
  have := cv.2.2.2.1
  obtain ⟨S, lo⟩ := lo
  obtain ⟨_, _, bs⟩ := e1_top Ω
  have lk : ∀ z, IsLocallyConstant fun γ : RingAut Ω => γ z := fun z => e1_loc z (bs.eventually_iff.2 ⟨{z}, trivial, fun γ o => o z (by simp)⟩)
  obtain ⟨D, d1, d2⟩ := e1_cpt (p := p) bs S₀
  obtain ⟨F, hF⟩ := CompatibilityTheory.IsCompact.elim_finite_subfamily_closed ((d1.diff (isOpen_iUnion fun u : Ge (adjoin (Qb p) (S₀ : Set Ω)) => isOpen_biInter_finset fun z (_ : z ∈ S) => (lk z).isOpen_fiber (u.1 z))))
    (fun z : adjoin (Qb p) (S₀ : Set Ω) => {γ | γ z = z}) (fun z => (lk _).isClosed_fiber _) (Set.eq_empty_of_forall_notMem fun γ m => m.1.2
      (Set.mem_iUnion.2 ⟨⟨.ofRingEquiv (f := γ) (Set.mem_iInter.1 m.2), AbsoluteGenusZero.algEquiv_mem_geometricGroup _⟩, Set.mem_iInter₂.2 fun _ _ => rfl⟩))
  refine ⟨S₀ ∪ F.image (↑), le_antisymm (adjoin_le_iff.2 fun z m => ?_) (adjoin.mono _ _ _ fun z m => by simp [show z ∈ S₀ from m]), fun γ a b => ?_⟩
  · simp only [Finset.coe_union, Finset.coe_image] at m
    obtain m | ⟨z, -, rfl⟩ := m
    exacts [subset_adjoin _ _ m, z.2]
  obtain ⟨u, m⟩ : ∃ u : Ge (adjoin (Qb p) (S₀ : Set Ω)), ∀ z ∈ S, γ z = u.1 z := by_contra fun n => (hF.le ⟨⟨d2 γ (fun z m => a z (by simp [show z ∈ S₀ from m])) b, fun o =>
    n ((Set.mem_iUnion.1 o).imp fun _ => Set.mem_iInter₂.1)⟩, Set.mem_iInter₂.2 fun z m => a z (Finset.mem_union_right _ (Finset.mem_image_of_mem _ m))⟩ :)
  let s : RingAut Ω := u.1.toRingEquiv
  obtain ⟨e, r⟩ := lo (s⁻¹ * γ) (fun z o => u.1.symm_apply_eq.2 (m z o)) fun c => u.1.symm_apply_eq.2 ((b c).trans ((mem_Ge_iff_fixes_algebraic _ _).1 u.2 _ (isAlgebraic_algebraMap _)).symm)
  exact ⟨_, mul_inv_cancel_left s γ ▸ actsAsExtensionElement_mul (actsAsExtensionElement_galois pk u) r⟩
omit [IsAlgClosed Ω] in
theorem ci_alg {B : Finset Ω} [al : Algebra.IsAlgebraic (adjoin (Qb p) (B : Set Ω)) Ω] (L : Subfield Ω) (b : ∀ z ∈ B, z ∈ L)
    (c : ∀ c : ℚ_[p], algebraMap (Qb p) Ω (algebraMap _ _ c) ∈ L) : Algebra.IsAlgebraic L Ω := by
  let _ := ((algebraMap (Qb p) Ω).comp (algebraMap ℚ_[p] _)).toAlgebra
  have : IsScalarTower ℚ_[p] (Qb p) Ω := .of_algebraMap_eq fun _ => rfl
  let F := L.toIntermediateField (K := ℚ_[p]) c
  let N := (algebraicClosure F Ω).toSubfield.toIntermediateField (K := Qb p) fun c =>
    mem_algebraicClosure_iff.2 (((Algebra.IsAlgebraic.isAlgebraic (R := ℚ_[p]) c).algHom (IsScalarTower.toAlgHom ℚ_[p] (Qb p) Ω)).tower_top F)
  have l : adjoin (Qb p) (B : Set Ω) ≤ N := adjoin_le_iff.2 fun z o => (algebraicClosure F Ω).algebraMap_mem ⟨z, b z o⟩
  have : Algebra.IsAlgebraic (algebraicClosure F Ω) Ω := ⟨fun z => (al.1 z).tower_top_of_subalgebra_le (A := (adjoin (Qb p) (B : Set Ω)).toSubalgebra) (B := N.toSubalgebra) l⟩
  have : Algebra.IsAlgebraic F Ω := .trans _ (algebraicClosure F Ω) _
  exact this
variable [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [TotallyDisconnectedSpace Q]
theorem ci_rank (pc : ProPQuotientCocyclesPass) (hp : p ≠ 2) {g} {a b : Fin g → Q} (sf : IsProPSurfaceGroup p a b) (ψ : Q →* ℂ_[p]) (o : IsOpen (ψ.ker : Set Q)) {m : ℕ} (pq : ∀ x, ψ x ^ p ^ m = 1) (d : Q) (n : ψ d ≠ 1)
    (H : Submodule ℂ_[p] (ψ.ker → ℂ_[p])) (hH : ∀ l, l ∈ H ↔ l ∈ AbsoluteGenusZero.PadicComplexHoms p ∅ ∧ ∀ (d : Q) x, l (MulAut.conjNormal d x) = ψ d * l x) : finrank ℂ_[p] H ≤ 2 * g - 2 := by
  obtain ⟨Y, r, rfl, rc, rs, rk, co, -⟩ := pc p Q g a b hp sf
  have := ψ.ker.quotient_finite_of_isOpen o
  have le : r.ker ≤ ψ.ker := rk ▸ sInf_le ⟨inferInstance, o, IsPGroup.iff_card.1 (QuotientGroup.mk_surjective.forall.2 fun x => ⟨m, by
    rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff, MonoidHom.mem_ker, map_pow, pq]⟩)⟩
  obtain ⟨χ, rfl⟩ : ∃ χ : Y.Q →* ℂ_[p], χ.comp r = ψ := ⟨(Units.coeHom _).comp (r.liftOfSurjective rs ⟨ψ.toHomUnits, fun x m => Units.ext (le m)⟩),
    MonoidHom.ext fun x => congrArg Units.val (r.liftOfRightInverse_comp_apply _ _ _ x)⟩
  have o' : IsOpen (χ.ker : Set Y.Q) := (rc.isClosedMap.isQuotientMap rc rs).isOpen_preimage.1 o
  have l₀ : IsLocallyConstant χ := (IsLocallyConstant.iff_eventually_eq _).2 fun t =>
    ((o'.preimage (continuous_const_mul t⁻¹)).eventually_mem (by simp)).mono fun s => χ.eq_iff.2
  let χ' : (⊤ : OpenSubgroup Y.Q).toSubgroup →* ℂ_[p] := χ.comp (Subgroup.subtype _)
  let H' : Submodule ℂ_[p] (χ'.ker → ℂ_[p]) :=
    { carrier := {l | l ∈ AbsoluteGenusZero.continuousAdditiveSubmodule p ∅ ∧ ∀ d x, l (MulAut.conjNormal d x) = χ' d * l x}
      zero_mem' := ⟨zero_mem _, fun _ _ => by simp⟩
      add_mem' := fun u v => ⟨add_mem u.1 v.1, fun d x => by simp only [Pi.add_apply, u.2, v.2, mul_add]⟩
      smul_mem' := fun a l u => ⟨Submodule.smul_mem _ a u.1, fun d x => by simp only [Pi.smul_apply, u.2, smul_eq_mul]; ring⟩ }
  let s : (χ.comp r).ker → χ'.ker := fun x => ⟨⟨r x, trivial⟩, x.2⟩
  have sc : Continuous s := ((rc.comp continuous_subtype_val).subtype_mk _).subtype_mk _
  have ss : Function.Surjective s := fun ⟨⟨y, _⟩, m⟩ => by
    obtain ⟨x, rfl⟩ := rs y
    exact ⟨⟨x, m⟩, rfl⟩
  let F : H' →ₗ[ℂ_[p]] H := (LinearMap.funLeft _ _ s).restrict fun l m => (hH _).2 ⟨⟨m.1.1.comp sc, fun x y =>
    (congrArg l (Subtype.ext (Subtype.ext (map_mul r x.1 y.1)))).trans (m.1.2.1 (s x) (s y)), by simp⟩, fun d x =>
      (congrArg l (Subtype.ext (Subtype.ext (by simp [s])))).trans (m.2 ⟨r d, trivial⟩ (s x))⟩
  let k : Q → (χ.comp r).ker := fun y => ⟨y * d * y⁻¹ * d⁻¹, by
    rw [MonoidHom.mem_ker, map_mul, map_mul, map_mul, mul_right_comm (χ.comp r _), ← map_mul, mul_assoc, ← map_mul]; simp⟩
  have kc : Continuous k := Continuous.subtype_mk (by fun_prop) _
  have i : Function.Bijective F := ⟨fun l l' e => Subtype.ext (ss.injective_comp_right (congrArg Subtype.val e)), fun ⟨l, m⟩ => by
    obtain ⟨⟨l1, l2, -⟩, l4⟩ := (hH l).1 m
    obtain ⟨c, c1, c2⟩ := co χ l₀ (l ∘ k) (Submodule.subset_span ⟨l1.comp kc, fun u v => by
      change l (k _) = l (k u) + χ.comp r u * l (k v)
      rw [← l4, add_comm, ← l2]
      exact congrArg l (Subtype.ext (by simp [k, mul_assoc]))⟩)
    refine ⟨(1 - χ.comp r d)⁻¹ • ⟨_, ci_res (H := H') (fun _ => .rfl) (comp_mem_Zc_of_continuous (ψ := χ') (f := Subgroup.subtype _) continuous_subtype_val (fun _ => rfl) c1)⟩, Subtype.ext (funext fun x => ?_)⟩
    have := l2 (k x) (MulAut.conjNormal d x)
    rw [l4, show k x * MulAut.conjNormal d x = x from Subtype.ext (by simp [k, mul_assoc]), show l (k x) = c (r x) from congrFun c2 x] at this
    change _ * c (r x) = l x
    rw [inv_mul_eq_iff_eq_mul₀ (sub_ne_zero.2 n.symm)]
    linear_combination -this⟩
  rw [← (LinearEquiv.ofBijective F i).finrank_eq]
  simpa using ci_rk Y ⊤ χ' (l₀.continuous.comp continuous_subtype_val) ⟨r d, trivial⟩ n H' fun _ => .rfl
variable {B : Finset Ω} {h : Ge (adjoin (Qb p) (B : Set Ω)) →* Q} {𝓘} (gh : SurfaceActionLimitTower.IsHyperbolicCurveProGroup p Set.univ 𝓘 _ ∅ h)
include gh
omit [CompactSpace Q] in
theorem ci_act {A : Type} [Group A] [TopologicalSpace A] [IsTopologicalGroup A] (φ : A →* RingAut Ω) (h1 : ∀ a, ∀ z ∈ B, φ a z = z)
    (h2 : ∀ a, ∃ g : RingAut (Qb p), ∀ c, φ a (algebraMap _ Ω c) = algebraMap _ Ω (g c)) (h3 : ∀ z, IsLocallyConstant (φ · z)) : ∃ (g : A →* RingAut (Qb p)) (ρ : A →* MulAut Q),
      (∀ a c, φ a (algebraMap _ Ω c) = algebraMap _ Ω (g a c)) ∧ (∀ z, IsOpen {a | g a z = z}) ∧ (Continuous fun z : A × Q => ρ z.1 z.2) ∧ ∀ a c, ActsByRelation h (φ a) c ↔ ∀ y, c y (ρ a y) := by
  choose g c using h2
  have i := (algebraMap (Qb p) Ω).injective
  obtain ⟨cv, hc, hs, hk, -⟩ := gh
  have := cv.2.2.2.1
  have := compactSpace_Ge (adjoin (Qb p) (B : Set Ω))
  have h2 : ∀ a z, IsAlgebraic (Qb p) z → IsAlgebraic (Qb p) (φ a z) := fun x z o => by obtain ⟨w, rfl⟩ := e1_alg.1 o; exact c x w ▸ isAlgebraic_algebraMap _
  obtain ⟨r, e⟩ := exists_conj_action _ φ (fun x z o => (adjoin_le_iff (T := ((adjoin (Qb p) (B : Set Ω)).toSubfield.comap (φ x : Ω →+* Ω)).toIntermediateField
      fun c' => show φ x _ ∈ adjoin (Qb p) (B : Set Ω) from (c x c').symm ▸ IntermediateField.algebraMap_mem _ _)).2
      (fun z o => show φ x z ∈ adjoin (Qb p) (B : Set Ω) from (h1 x z o).symm ▸ subset_adjoin _ _ o) o) h2
  have c' : ∀ a z, φ a⁻¹ (φ a z) = z := fun a z => by rw [map_inv]; exact (φ a).symm_apply_apply z
  have rc : Continuous fun z : A × Ge _ => r z.1 z.2 := by
    refine continuous_induced_rng.2 (e1_cont _ fun t z => ?_)
    filter_upwards [((h3 z).comp_continuous continuous_fst.inv).eventually_eq t,
      ((e1_gal (φ t.1⁻¹ z)).comp_continuous (continuous_subtype_val.comp continuous_snd)).eventually_eq t,
      ((h3 (t.2.1 (φ t.1⁻¹ z))).comp_continuous continuous_fst).eventually_eq t] with s a b c
    simp only [Function.comp, e, Pi.inv_apply] at a b c ⊢
    rw [a, b, c]
  obtain ⟨ρ, hρ⟩ := e1_desc h hs r fun a u hu => by
    rw [hk, NuS, Subgroup.mem_sInf] at hu ⊢
    rintro U ⟨k1, k2, -, k4⟩
    refine hu (U.comap (r a).toMonoidHom) ⟨k1.comap _, k2.preimage (rc.comp (Continuous.prodMk_right a)), fun _ _ _ => trivial, fun V hV _ s hs => ?_⟩
    have hm : ∀ x, x ∈ V.comap (φ a⁻¹ : Ω →+* Ω) ↔ φ a⁻¹ x ∈ V := fun _ => Iff.rfl
    refine k4 (V.comap (φ a⁻¹ : Ω →+* Ω)) ⟨fun o => hV.1 (eq_top_iff.2 fun x _ => ?_), fun x hx => hV.2 _ (h2 _ _ hx)⟩ (by simp) (r a s) fun x hx => ?_
    · have : φ a x ∈ V.comap (φ a⁻¹ : Ω →+* Ω) := o ▸ trivial
      rwa [hm, c'] at this
    · have := hs _ ((hm x).1 hx)
      rw [← ValuationSubring.mem_nonunits_iff, ValuationSubring.mem_nonunits_iff_or] at this ⊢
      rwa [hm, map_inv₀, ← map_eq_zero_iff _ (φ a⁻¹).injective, map_sub, e, c']
  refine ⟨.mk' g fun a b => RingEquiv.ext fun z => i (by rw [← c, map_mul, RingAut.mul_apply, c, c]; rfl), ρ, c, fun z => ?_, ?_,
    fun a k => ⟨fun x => hs.forall.2 fun u => ?_, fun x u => ⟨r a u, fun z => by rw [e, c'], hρ a u ▸ x _⟩⟩⟩
  · convert (h3 (algebraMap _ Ω z)).isOpen_fiber (algebraMap _ Ω z) using 1
    exact Set.ext fun a => i.eq_iff.symm.trans (Eq.congr_left (c a z).symm)
  · have q := MonoidHom.isOpenQuotientMap_of_isQuotientMap (hc.isClosedMap.isQuotientMap hc hs)
    rw [← ((IsOpenQuotientMap.id (X := A)).prodMap q).continuous_comp_iff]
    convert hc.comp rc using 1
    exact funext fun z => hρ _ _
  · obtain ⟨v, o, x⟩ := x u
    rwa [hρ, show r a u = v from Subtype.ext (AlgEquiv.ext ((φ a).surjective.forall.2 fun z => by rw [e, c', o]))]
omit [CompactSpace Q] in
theorem ci_loc [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E] [IsAlgClosure K κ] {ι : κ →+* Qb p} {j : Q →* E} {π : E →* (κ ≃ₐ[K] κ)}
    (jc : Continuous j) (ji : Function.Injective j) (pc : Continuous π) (pk : π.ker = j.range) (zc : ∀ c : Q, (∀ s, s * c = c * s) → c = 1)
    (L : Type) [Field L] [Algebra L Ω] [Algebra.IsAlgebraic L Ω] (h1 : ∀ γ : Ω ≃ₐ[L] Ω, (∀ z ∈ B, γ z = z) ∧ ∃ e, actsAsExtensionElement ι h j π γ.toRingEquiv e) :
    ∃ f : (Ω ≃ₐ[L] Ω) →* E, Continuous f ∧ ∀ γ, actsAsExtensionElement ι h j π γ.toRingEquiv (f γ) := by
  choose h1 f hf using h1
  obtain ⟨-, ρ, -, -, c, r⟩ := ci_act gh (ciF L Ω) h1 (fun a => (hf a).1.imp fun _ o => o.1) e1_gal
  have : Algebra.IsAlgebraic K κ := IsAlgClosure.isAlgebraic
  have := krullTopology_t2 (K := K) (L := κ)
  refine ⟨.mk' f fun a b => actsAsExtensionElement_unique ji pk zc gh.2.2.1 (hf _) (actsAsExtensionElement_mul (hf a) (hf b)), (Continuous.isClosedEmbedding (pc.prodMk (continuous_pi fun y => by fun_prop)) (injective_projection_prod_conj ji pk zc)).isInducing.continuous_iff.2
    (Continuous.prodMk (e1_cont _ fun t z => ((e1_gal (algebraMap _ Ω (ι z))).eventually_eq t).mono fun s o => ι.injective ((algebraMap _ Ω).injective ?_)) (continuous_pi fun y => ?_)), hf⟩
  · exact (((compatible_iff_isAlgebraic_eq_and_algebraMap_eq ι π _ _).1 (hf s).1).2 z).trans (o.trans (((compatible_iff_isAlgebraic_eq_and_algebraMap_eq ι π _ _).1 (hf t).1).2 z).symm)
  · exact (jc.comp (c.comp (Continuous.prodMk_left y))).congr fun a => (r a _).1 (hf a).2 y
omit [CompactSpace Q] in
theorem ci_psi {N : Type} [Group N] [TopologicalSpace N] (i : N →* Q) (ie : IsOpenEmbedding i) (Y : IntermediateField (Qb p) Ω) (le : adjoin (Qb p) (B : Set Ω) ≤ Y)
    (hy : ∀ s, h s ∈ i.range ↔ ∀ z ∈ Y, s.1 z = z) : Cv Y ∅ ∧ ∃ f : Ge Y →* N, (∀ (s : Ge Y) s', (∀ z, s.1 z = s'.1 z) → i (f s) = h s') ∧
      Set.BijOn (· ∘ f) (AbsoluteGenusZero.PadicComplexHoms p ∅) (AbsoluteGenusZero.PadicComplexHoms p (MaxProPUnramifiedKernel Y ∅ p : Set (Ge Y))) := by
  obtain ⟨cv, hc, hs, hk, -⟩ := gh
  have oj : IsOpen (SetLike.coe (i.range.comap h)) := ie.isOpen_range.preimage hc
  have cy : Cv Y ∅ := AbsoluteGenusZero.cv_of_isOpen_fixing cv le (by convert oj using 1; exact Set.ext fun s => (hy s).symm)
  have := cv.2.2.2.1
  have := cy.2.2.2.1
  have := AbsoluteGenusZero.compactSpace_geometricGroup₂ (M := Y)
  have := compactSpace_Ge (adjoin (Qb p) (B : Set Ω))
  obtain ⟨j, jc, je, jr⟩ := AbsoluteGenusZero.exists_continuous_inclusion_geometricGroup le
  have ji : Function.Injective j := fun s t e => Subtype.ext (AlgEquiv.ext fun x => by rw [← je, e, je])
  have rg : j.range = i.range.comap h := le_antisymm (by rintro _ ⟨s, rfl⟩; exact (hy _).2 fun z m => (je s z).trans (s.1.commutes ⟨z, m⟩)) fun s m => jr s ((hy s).1 m)
  have jo : IsOpenEmbedding j := ⟨(jc.isClosedEmbedding ji).isEmbedding, by convert oj using 1; exact congrArg SetLike.coe rg⟩
  let f : Ge Y →* N := (MonoidHom.ofInjective ie.injective).symm.toMonoidHom.comp ((h.comp j).codRestrict _ fun s => rg.le ⟨s, rfl⟩)
  have fe : ∀ s, i (f s) = h (j s) := fun s => MonoidHom.apply_ofInjective_symm ie.injective _
  have fs : Function.Surjective f := fun x => by
    obtain ⟨s, e⟩ := hs (i x)
    obtain ⟨t, rfl⟩ := rg.ge (show h s ∈ i.range from ⟨x, e.symm⟩)
    exact ⟨t, ie.injective ((fe t).trans e)⟩
  have fc : Continuous f := ie.isInducing.continuous_iff.2 (by convert hc.comp jc using 1; exact funext fe)
  have := ie.isEmbedding.t2Space
  have iz : ∀ V, IsPlaceTrivialOnConstants (Qb p) V → ∀ s, (∀ x ∈ V, V.valuation (s.1 x - x) < 1) → h s = 1 := fun V v s w => hk.ge (Subgroup.mem_sInf.2 fun U u => u.2.2.2 V v (Set.notMem_empty _) s w)
  refine ⟨cy, f, fun s s' e => (fe s).trans (congrArg h (Subtype.ext (AlgEquiv.ext fun x => (je s x).trans (e x)))), ?_, fs.injective_comp_right.injOn, ?_⟩
  · rintro l ⟨c, a, -⟩
    have a' : ∀ x y, (l ∘ f) (x * y) = (l ∘ f) x + (l ∘ f) y := fun x y => by simp [a]
    refine ⟨c.comp fc, a', fun x m => AbsoluteGenusZero.eq_zero_of_forall_norm_lt fun ε e => ?_⟩
    obtain ⟨U, u1, u2, u3, u⟩ := AbsoluteGenusZero.exists_open_normal_subgroup_norm_lt (c.comp fc) a' e
    refine (u x).1 (Subgroup.mem_sInf.1 m U ⟨u1, u2, u3, fun V v _ s w => (u s).2 ?_⟩)
    rw [Function.comp, ie.injective ((fe s).trans ((iz V v _ fun x m => by rw [je]; exact w x m).trans (map_one i).symm)), show l 1 = 0 by simpa using a 1 1, norm_zero]
    exact e
  · rintro l ⟨c, a, z⟩
    have kr : ∀ t, f t = 1 → l t = 0 := fun t e => z t (Subgroup.mem_sInf.2 fun U ⟨_, a, _, c⟩ => by
      let H := U.map j
      have ho : IsOpen (SetLike.coe H) := jo.isOpenMap _ a
      have := H.quotient_finite_of_isOpen ho
      have := Subgroup.finiteIndex_of_finite_quotient (H := H)
      refine (Subgroup.mem_map_iff_mem ji).1 (H.normalCore_le (Subgroup.mem_sInf.1 (hk.le (show h (j t) = 1 by rw [← fe, e, map_one])) _ ⟨inferInstance,
        Subgroup.isOpen_of_isClosed_of_finiteIndex _ (H.normalCore_isClosed (H.isClosed_of_isOpen ho)), fun _ _ _ => trivial, fun V w o s n g => ?_⟩))
      obtain ⟨V', w', i'⟩ := exists_place_inertia_conj w n g
      obtain ⟨t, ht⟩ := rg.ge (show h (g * s * g⁻¹) ∈ i.range from iz V' w' _ i' ▸ one_mem _)
      exact ⟨t, c V' w' (Set.notMem_empty _) t fun x m => by rw [← je, ht]; exact i' x m, ht⟩)
    have eq : ∀ s t, f s = f t → l s = l t := fun s t e => by
      rw [show s = s * t⁻¹ * t by simp, a, kr _ (by simp [e]), zero_add]
    have q : (l ∘ Function.surjInv fs) ∘ f = l := funext fun t => eq _ _ (Function.surjInv_eq fs _)
    exact ⟨l ∘ Function.surjInv fs, ⟨(fc.isClosedMap.isQuotientMap fc fs).continuous_iff.2 (q.symm ▸ c), fun x y => (eq _ _ (by simp [Function.surjInv_eq])).trans (a _ _), by simp⟩, q⟩
theorem part_cut_out_by_character_on_group_and_curve (O : OpenSubgroup Q) (ψ : O.toSubgroup →* ℂ_[p]) (o : IsOpen (ψ.ker : Set O.toSubgroup)) (C : IntermediateField (Qb p) Ω) (le : adjoin (Qb p) (B : Set Ω) ≤ C)
    (hy : ∀ u, h u ∈ ψ.ker.map O.toSubgroup.subtype ↔ ∀ z ∈ C, u.1 z = z) (θ : ℂ_[p]) (q₀ : O.toSubgroup) (hq : θ * ψ q₀ = 1) (hn : ∀ d, ∃ n : ℕ, ψ d = θ ^ n) :
    Cv C ∅ ∧ ∃ (Δ : Subgroup (MulAut Q)) (H : Submodule ℂ_[p] (ψ.ker → ℂ_[p])) (η : Δ →* End ℂ_[p] H) (τ : Δ → End ℂ_[p] (AbsoluteGenusZero.CurveHomProduct p fun _ : Fin 1 => C)) (Φ : H →ₗ[ℂ_[p]] AbsoluteGenusZero.CurveHomProduct p fun _ : Fin 1 => C),
    (∀ α, α ∈ Δ ↔ Continuous α ∧ ∀ x : O.toSubgroup, ∃ y : O.toSubgroup, y.1 = α x ∧ ψ y = ψ x) ∧ (∀ l, l ∈ H ↔ l ∈ AbsoluteGenusZero.PadicComplexHoms p ∅ ∧ ∀ d x, l (MulAut.conjNormal d x) = ψ d * l x) ∧
    (∀ (α : Δ) (l : H) (x y : ψ.ker), y.1.1 = α.1 x.1 → (η α l).1 y = l.1 x) ∧ Function.Injective Φ ∧ (∀ α l, Φ (η α l) = τ α (Φ l)) ∧
    (∀ δ : Δ, (∀ q, δ.1 q = q₀ * q * q₀.1⁻¹) → Φ.range = (τ δ).eigenspace θ) ∧ ∀ (α : Δ) (γ : RingAut Ω) (g : Qb p → Qb p), (∀ c, γ (algebraMap _ Ω c) = algebraMap _ Ω (g c)) →
      ActsByRelation h γ (fun y z => z = α.1 y) → ActsByRelation h γ⁻¹ (fun y z => z = α.1⁻¹ y) → AbsoluteGenusZero.IsCurvePermutingAction (fun _ : Fin 1 => C) g 1 (fun _ => γ) (τ α) := by
  obtain ⟨cv, f, hf, bj⟩ := ci_psi gh (O.toSubgroup.subtype.comp ψ.ker.subtype) (O.isOpen.isOpenEmbedding_subtypeVal.comp o.isOpenEmbedding_subtypeVal) C le fun s => by
    rw [MonoidHom.range_comp, Subgroup.range_subtype, hy]
  obtain ⟨Ψ, hΨ⟩ := AbsoluteGenusZero.exists_linearEquiv_curveHomProduct C _ f bj
  choose i je using AbsoluteGenusZero.exists_geometric_restriction_of_le le
  replace hf : ∀ s, (f s).1.1 = h (i s) := fun s => hf s _ (je s)
  have := cv.2.2.2.1
  have := isGalois_of_isAlgClosed_of_charZero C
  obtain ⟨Δ, c, hΔ, hc, cψ⟩ := exists_action_openSubgroup_preserving_character ∅ O ψ
  replace hΔ := fun α => (hΔ α).trans (and_congr_left' (and_iff_left fun _ => .rfl))
  obtain ⟨H, η, τ, Φ, a1, a2, a3, a4, a5, a6⟩ := AbsoluteGenusZero.character_part_of_additive_maps_on_ker ψ ∅ c (fun α => continuous_induced_rng.2 ((((hΔ _).1 α.2).1.comp continuous_subtype_val).congr fun y => (hc α y).symm)) cψ
    (fun _ _ m => m) Ψ θ q₀ hq hn
  have kp : ∀ (α : Δ) γ, ActsByRelation h γ (fun y z => z = α.1 y) → ∀ z, γ z ∈ C → z ∈ C := fun α γ x z m => by
    obtain ⟨w, rfl⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := C) z).2 fun s => by
      obtain ⟨v, v1, v2⟩ := x (i ⟨s, AbsoluteGenusZero.algEquiv_mem_geometricGroup s⟩)
      exact (je ⟨s, AbsoluteGenusZero.algEquiv_mem_geometricGroup s⟩ z).trans (γ.injective ((v1 z).symm.trans ((hy v).1 ⟨c α (f _), (cψ α _).trans (f _).2, (hc _ _).trans ((congrArg α.1 (hf _)).trans v2.symm)⟩ _ m)))
    exact w.2
  refine ⟨cv, Δ, H, η, τ, Φ, hΔ, a1, fun α l x y e => a2 α l x y (Subtype.ext (e.trans (hc _ _).symm)), a3, a4, fun δ e => (a5 δ fun q => Subtype.ext ((hc _ _).trans (e q.1))).1,
    fun α γ g og x x' => ?_⟩
  have k : ∀ l (s t : Ge C), (∀ z, t.1 (γ z) = γ (s.1 z)) → (τ α l 0).1 t = (l 0).1 s := fun l s t e => by
    rw [hΨ, hΨ]
    refine a6 α l (f s) (f t) (Subtype.ext ?_)
    obtain ⟨v, v1, v2⟩ := x (i s)
    rw [hc, hf, hf, ← v2, show i t = v from Subtype.ext (AlgEquiv.ext (γ.surjective.forall.2 fun z => by rw [v1, ← je, ← je, e]))]
  have k' : ∀ z, γ z ∈ C ↔ z ∈ C := fun z => ⟨kp α γ x z, fun m => kp α⁻¹ γ⁻¹ x' _ (by rwa [show γ⁻¹ (γ z) = z from γ.symm_apply_apply z])⟩
  exact Fin.forall_fin_one.2 ⟨og, k', k⟩
end ProPGrothendieck.MotivicMarkedExtensions.T1.E
