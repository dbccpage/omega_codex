import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part11.Reduction.Part01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part11.Basic
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part20.Part03.Lemmas.Part02

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.K
open ProPGrothendieck.CuspidalExtension ProPGrothendieck.AbsoluteGenusZero Module AbsoluteGrothendieck AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal IntermediateField ProPGrothendieck.SurfaceActionLimitTower Filter Topology Function ProPGrothendieck.MotivicMarkedExtensions.W
open ProPGrothendieck.MeasureValuedCocycles (Pf cy)
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
set_option linter.unnecessarySeqFocus false in
set_option maxHeartbeats 800000 in
theorem layer_maps_weight_zero_or_one_of_motivic {p : ℕ} [hp : Fact p.Prime] {g : ℕ} {K Ω P E : Type} [Field K] [NumberField K] [Field Ω] [Algebra K Ω] [IsAlgClosure K Ω] [Group P] [TopologicalSpace P] [Pf P] [Group E] [TopologicalSpace E] [Pf E]
    {j : P →* E} {π : E →* (Ω ≃ₐ[K] Ω)} {A B : Fin g → P} (p2 : p ≠ 2) (xt : IsGaloisExtensionByGroup j π) (pa : ProfiniteSurfaceGroupLocal.PreAll A B (Fin.elim0 : Fin 0 → P)) (lx : LayerCohomologyPowerIsMotivic p {{1}} j π) (ι : Ω →+* PadicAlgCl p) (N : Subgroup (E × padicAbsGaloisGroup p))
    (κ : N →* MulAut P) (hN : ↑N = MotivicMarkedExtensions.PairsOverPlace (p := p) π ι) (hκ : ∀ z d, j (κ z d) = z.1.1 * j d * z.1.1⁻¹) (O : OpenSubgroup P) : MotivicMarkedExtensions.W.HasWeightsZeroOneKilling κ ((MonoidHom.snd _ _).comp N.subtype) O.toSubgroup (⋃₀ {{1}}) := by
  intro f hf fJ
  have cj := xt.1
  classical
  obtain ⟨Γ, Δ, _, H, ϖ, η, h1, h2, h3, h4, h5⟩ := k_dat (p := p) xt O
  let φ : H := ⟨f ∘ (↑), h3.ge ⟨hf.1.comp continuous_subtype_val, fun x y => hf.2.2 _ x.2 _ y.2, fun x => fJ x⟩⟩
  let ex : (O → ℂ_[p]) →ₗ[ℂ_[p]] P → ℂ_[p] := .pi fun y => if m : y ∈ O then .proj ⟨y, m⟩ else 0
  have e1 : ∀ ψ (y : O), ex ψ y = ψ y := fun ψ y => by simp [ex]
  have e0 : ∀ ψ, ∀ y ∉ O, ex ψ y = 0 := fun ψ y o => by simp [ex, o]
  rw [show f = ex φ from funext fun y => (em (y ∈ O)).elim (fun o => (e1 φ ⟨y, o⟩).symm) fun o => (hf.2.1 y o).trans (e0 _ y o).symm]
  clear_value φ ex
  rcases eq_or_ne H ⊥ with h0 | h0
  · rw [show φ.1 = 0 from h0.le φ.2, map_zero]; exact zero_mem _
  obtain ⟨F, _, _, _, r, C, ε, d, T, ⟨σ, a, ρ, m1, m2, -, m3, m4, m5⟩, inj⟩ := lx O Γ Δ H ϖ η h1 h2 h3 h4 h5 h0
  obtain ⟨S, s1, s2⟩ : ∃ S : CurveHomProduct p C →ₗ[ℂ_[p]] H, Surjective S ∧ ∀ e v, S (ρ e v) = η e (S v) := by
    let Θ : (Fin d → H) →ₗ[ℂ_[p]] CurveHomProduct p C := ∑ i, T i ∘ₗ .proj i
    have t : ∀ w, Θ w = ∑ i, T i (w i) := fun w => by simp [Θ]
    have ti : Injective Θ := (funext t).symm ▸ inj
    have t1 : ∀ i x, Θ (Pi.single i x) = T i x := fun i x => by simp [t, Pi.single_apply, apply_ite]
    have rg : ∀ v, ε v ∈ Θ.range := fun v => (m5.trans_le (iSup₂_le (by rintro _ ⟨i, rfl⟩ _ ⟨x, rfl⟩; exact ⟨_, t1 i x⟩))) ⟨v, rfl⟩
    let U := (LinearEquiv.ofInjective Θ ti).symm.toLinearMap ∘ₗ ε.codRestrict _ rg
    have u : ∀ v, Θ (U v) = ε v := fun v => LinearEquiv.ofInjective_symm_apply Θ (h := ti) _
    clear_value U
    obtain ⟨i⟩ : Nonempty (Fin d) := not_isEmpty_iff.1 fun _ => m4 (LinearMap.ext fun v => (u v).symm.trans ((t _).trans (Fintype.sum_empty _)))
    refine ⟨.proj i ∘ₗ U, fun x => ⟨T i x, (congrFun (ti ((u _).trans (Eq.trans ?_ (t1 i x).symm))) i).trans (Pi.single_eq_same _ _)⟩, fun e v => congrFun (ti (a₁ := U (ρ e v)) (a₂ := fun i => η e (U v i)) ?_) i⟩
    · obtain ⟨v, w⟩ := m5.ge (le_iSup₂ (f := fun B (_ : B ∈ Set.range T) => B.range) _ ⟨i, rfl⟩ ⟨x, rfl⟩)
      exact w ▸ LinearMap.congr_fun m3 v
    rw [u, show ε (ρ e v) = ρ e (ε v) from LinearMap.congr_fun (m2 e).2.1 v, ← u, t, t, map_sum]
    exact Finset.sum_congr rfl fun i _ => (LinearMap.congr_fun ((m2 e).2.2 _ ⟨i, rfl⟩) _).symm
  obtain ⟨v, rfl⟩ := s1 φ
  have : IsAlgClosed Ω := IsAlgClosure.isAlgClosed K
  have := ι.charZero
  rw [← Finset.univ_sum_single v, map_sum, Submodule.coe_sum, map_sum]
  refine sum_mem fun i _ => ?_
  let z : H1 p (MaxProPUnramifiedKernel (C i) ∅ p : Set (Ge (C i))) → Submodule.span ℂ_[p] (AbsoluteGenusZero.PadicComplexHoms p (MaxProPUnramifiedKernel (C i) ∅ p : Set (Ge (C i)))) := fun l => ⟨fun x => algebraMap _ _ (l.1 x), Submodule.subset_span (let ⟨a, b, c⟩ := h1_mem.1 l.2
    ⟨(continuous_algebraMap _ _).comp a, fun x y => by simp [b], fun x o => by simp [c x o]⟩)⟩
  obtain ⟨_, x, -, b1, b2⟩ := completeCurveMapsFreeValues_holds p Ω F (C i) ⟨ι⟩ (m1 i).1
  choose b hb using fun k => b1.2 (Pi.single k 1)
  rw [show v i = ∑ k, (v i).1 (x k) • z (b k) from Subtype.ext (b2.injOn (mem_hc_of_mem_span _) (mem_hc_of_mem_span _) (funext fun k => by
    simp [z, show ∀ j, (b j).1 (x k) = _ from fun j => congrFun (hb j) k, Pi.single_apply, apply_ite, -Fintype.sum_sum_type])), ← LinearMap.single_apply ℂ_[p]]
  simp only [map_sum, map_smul, Submodule.coe_sum, Submodule.coe_smul]
  refine sum_mem fun k _ => Submodule.smul_mem _ _ ?_
  generalize b k = l
  have : IsTopologicalGroup O := inferInstanceAs (IsTopologicalGroup O.toSubgroup)
  obtain ⟨G, g1, g2, g3⟩ := VirtuallySolubleAction.exists_finite_topological_generators (z := Sum.elim A B) (fun V o m y => k_gen pa V o (fun i => m (.inl i)) (fun i => m (.inr i)) (fun i => i.elim0) y) O.isOpen
  choose c hc using fun l => exists_woA_eq_of_mem_Hc (p := p) (g1.preimage (f := O.toSubgroup.subtype) Subtype.val_injective.injOn) (fun y => (Subgroup.mem_map_iff_mem Subtype.val_injective).1 (g3 ((Subgroup.topologicalClosure _).map O.toSubgroup.subtype)
    (O.isClosed.isClosedMap_subtype_val _ isClosed_closure) (fun z w => ⟨⟨z, g2 w⟩, subset_closure (Subgroup.subset_closure w), rfl⟩) y.2)) (h3.le (S (LinearMap.single ℂ_[p] _ i (z l))).2)
  refine (congrArg (ex · ∈ _) (hc l)).mp (Submodule.mem_comap.1 (VirtuallySolubleAction.sum_smul_mem_of_forall_dual (F := ℚ_[p]) _ (c l).support (c l) (fun m y => algebraMap _ ℂ_[p] (m.1 y)) fun τ => ?_))
  have R : ∀ y : O, ∃ R : H1 p (MaxProPUnramifiedKernel (C i) ∅ p : Set (Ge (C i))) →ₗ[ℚ_[p]] ℚ_[p], ∀ l, R l = τ ((S (LinearMap.single ℂ_[p] _ i (z l))).1 y) := fun y => ⟨⟨⟨fun l => τ ((S (LinearMap.single ℂ_[p] _ i (z l))).1 y), fun l m => by
    rw [show z (l + m) = z l + z m from Subtype.ext (funext fun _ => map_add _ _ _), map_add, map_add]; exact map_add τ _ _⟩, fun q l => by
    change τ _ = q • τ _
    rw [show z (q • l) = algebraMap _ ℂ_[p] q • z l from Subtype.ext (funext fun _ => map_mul _ _ _), map_smul, map_smul]; exact (congrArg τ (Algebra.smul_def q _).symm).trans (map_smul τ _ _)⟩, fun _ => rfl⟩
  choose R hR using R
  have r1 : ∀ l, (fun y => algebraMap _ ℂ_[p] (R y l)) = ∑ m ∈ (c l).support, algebraMap _ ℂ_[p] (τ (c l m)) • fun y => algebraMap _ ℂ_[p] (m.1 y) := fun l => funext fun y =>
    by rw [hR, ← hc, rationalFormCombination_apply]; simp only [map_sum, map_smul, smul_eq_mul, map_mul, Finset.sum_apply, Pi.smul_apply]; exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  have r2 : ∀ d, rationalFormCombination (fun l y => R y l) d ∈ AbsoluteGenusZero.PadicComplexHoms p {x : O | x.1 ∈ ⋃₀ ({{1}} : Set (Set P))} := fun d => h3.le (sum_mem fun l _ => H.smul_mem _ ((congrArg (· ∈ H) (r1 l)).mpr <| sum_mem fun m _ => H.smul_mem _ (h3.ge (let ⟨a, b, c⟩ := h1_mem.1 m.2
    ⟨(continuous_algebraMap _ _).comp a, fun x y => by simp [b], fun x o => by simp [c x o]⟩))))
  obtain ⟨t, t1, t2⟩ := complete_curve_weights_zero_one p2 K ι (m1 i).1
  have key : ∀ (Z : Submodule ℂ_[p] (O → ℂ_[p])) Y, rationalFormCombination Subtype.val (.single l 1) ∈ Submodule.span ℂ_[p] Y → (∀ ψ ∈ Y, ∃ d, rationalFormCombination (fun l y => R y l) d ∈ Z ∧ rationalFormCombination Subtype.val d = ψ) → (fun y => algebraMap _ ℂ_[p] (R y l)) ∈ Z := fun Z Y m w => by
    obtain ⟨d, a, b⟩ := (Submodule.span_le (p := (Z.comap (rationalFormCombination fun l y => R y l)).map (rationalFormCombination Subtype.val))).2 w m
    replace b : rationalFormCombination Subtype.val (d - .single l 1) = 0 := (map_sub _ d _).trans (sub_eq_zero.2 b)
    have : rationalFormCombination (fun l y => R y l) (d - .single l 1) = 0 := funext fun x => (rationalFormCombination_apply _ _ x).trans ((sum_linear_smul_eq_of_sum_smul_eq (R x) (l := id) (l' := id) (c' := 0) fun y => (rationalFormCombination_apply _ _ y).symm.trans ((congrFun b y).trans (by simp))).trans (by simp))
    rw [map_sub, sub_eq_zero] at this
    exact (congrArg (· ∈ Z) (this.trans ((Finsupp.linearCombination_single _ _ _).trans (one_smul _ _)))).mp a
  rw [← r1]
  refine key _ _ (t2 l) ?_
  rintro _ ⟨⟨d, rfl⟩, m, mm, w⟩
  obtain ⟨q1, q2, q3⟩ := r2 d
  refine ⟨d, Submodule.subset_span ⟨fun y o => (em (y ∈ O)).elim (fun u => (e1 _ ⟨y, u⟩).trans (q3 _ o)) (e0 _ y), m, mm, ⟨continuousOn_univ.1 (Set.union_compl_self (O : Set P) ▸ (continuousOn_iff_continuous_domRestrict.2 (q1.congr fun y => (e1 _ y).symm)).union_of_isClosed
    (continuousOn_const.congr (e0 _)) O.isClosed O.isOpen.isClosed_compl), e0 _, fun y u y' u' => (e1 _ (⟨y, u⟩ * ⟨y', u'⟩)).trans ((q2 _ _).trans (congrArg₂ (· + ·) (e1 _ ⟨y, u⟩).symm (e1 _ ⟨y', u'⟩).symm))⟩, ?_⟩, rfl⟩
  obtain ⟨B, B1, B2⟩ := (cj.isClosedEmbedding xt.2.1).isInducing.isOpen_iff.1 O.isOpen
  have nb : ∀ᶠ e in 𝓝 (1 : E), ∀ v ∈ (O : Set P), e * j v * e⁻¹ ∈ B := O.isClosed.isCompact.eventually_forall_of_forall_eventually fun v o =>
    Continuous.tendsto' (f := fun z : E × P => z.1 * j z.2 * z.1⁻¹) (by fun_prop) (1, v) _ (by simp) (B1.mem_nhds (B2.ge o))
  have o1 : ∀ j, ∀ y ∈ C j, ∀ᶠ e : Γ in comap Subtype.val (𝓝 1), σ e j = j ∧ a e j y = y := fun j y o => nhds_subtype_eq_comap.ge ((((m1 j).2 y o).1.preimage QuotientGroup.continuous_mk).mem_nhds
    (show σ 1 j = j ∧ a 1 j y = y from ⟨by simp, by simpa using (((m1 j).2 y o).2 1 1).symm⟩))
  filter_upwards [(continuous_fst.comp continuous_subtype_val).continuousAt (nb.and (eventually_comap.1 ((eventually_all.2 fun j => o1 j 0 (zero_mem _)).and ((eventually_all_finset t).2 fun y o => o1 i y (t1 y o))))),
    (continuous_snd.comp continuous_subtype_val).continuousAt w] with ζ ⟨n1, n2⟩ n3 y
  have k1 : ∀ y ∈ O, κ ζ y ∈ O := fun y o => B2.le (show j _ ∈ B from hκ ζ y ▸ n1 y o)
  have := O.toSubgroup.quotient_finite_of_isOpen O.isOpen
  refine (em (y ∈ O)).elim (fun o => ?_) fun o => by rw [e0 _ y o, e0 _ _ fun u => o (by simpa using mulAut_inv_mem_of_finite_index _ O.toSubgroup.index_ne_zero_of_finite _ k1 _ u)]; exact (mul_eq_zero_of_right _ (smul_zero ζ.1.2)).symm
  let e : Γ := ⟨ζ.1.1, (h1 _).2 fun x => ⟨⟨_, k1 _ x.2⟩, hκ ζ x⟩⟩
  obtain ⟨n4, n5⟩ := n2 e rfl
  have sy := (m2 e).1
  rw [show σ e = 1 from Equiv.ext fun j => (n4 j).1] at sy
  choose k hk using exists_intertwining_geometric_element sy
  have γ : ∀ l, ∃ l', LinearMap.single ℂ_[p] _ i (z l') = ρ e (LinearMap.single ℂ_[p] _ i (z l)) ∧ ∀ v, l'.1 v = l.1 (k i v) := fun l => by
    have u := fun j v => (sy j).2.2 (LinearMap.single ℂ_[p] _ i (z l)) _ v (hk j v)
    have u' : ∀ v, (ρ e (LinearMap.single ℂ_[p] _ i (z l)) i).1 v = algebraMap _ _ (l.1 (k i v)) := fun v => (u i v).trans (by rw [LinearMap.single_apply, Pi.single_eq_same])
    obtain ⟨a, b, c⟩ := mem_hc_of_mem_span (ρ e (LinearMap.single ℂ_[p] _ i (z l)) i)
    refine ⟨⟨fun v => l.1 (k i v), h1_mem.2 ⟨(algebraMap_isometry ℚ_[p] ℂ_[p]).isEmbedding.continuous_iff.2 (a.congr u'), fun x y => (algebraMap _ ℂ_[p]).injective (by rw [map_add, ← u', ← u', ← u', b]),
      fun x o => (map_eq_zero (algebraMap _ ℂ_[p])).1 ((u' x).symm.trans (c x o))⟩⟩, funext fun j => Subtype.ext (funext fun v => Eq.trans ?_ (u j v).symm), fun _ => rfl⟩
    rcases eq_or_ne i j with rfl | o
    · simp only [LinearMap.single_apply, Pi.single_eq_same] <;> rfl
    · simp only [LinearMap.single_apply, Pi.single_eq_of_ne' o] <;> rfl
  choose γ γ1 γ2 using γ
  refine (e1 _ ⟨_, k1 y o⟩).trans (Eq.trans ?_ (congrArg (_ * ζ.1.2 • ·) (e1 _ ⟨y, o⟩).symm))
  rw [rationalFormCombination_apply, rationalFormCombination_apply, mul_smul_sum_smul_eq, Finset.sum_congr rfl fun l _ => congrArg (· • _) (show R ⟨y, o⟩ l = R ⟨_, k1 y o⟩ (γ l) by rw [hR, hR, γ1, s2, h5 e _ ⟨y, o⟩ ⟨_, k1 y o⟩ (hκ ζ y)])]
  refine sum_linear_smul_eq_of_sum_smul_eq (R _) (l := id) (l' := γ) fun v => ?_
  simp only [γ2, ← mul_smul_sum_smul_eq]
  exact (rationalFormCombination_apply _ d v).symm.trans ((n3 (a e i) _ (sy i).1 (h4 e ▸ hN.le ζ.2) (fun y o => (n5 y o).2) _ v (hk i v)).trans (congrArg (_ * ζ.1.2 • ·) (rationalFormCombination_apply _ d _)))
end ProPGrothendieck.MotivicMarkedExtensions.T1.K
