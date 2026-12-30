import Gln.AnabelianGeometry.TeichmullerForms.Rigidity.Mochizuki.Completion

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Two.Gauss
open Filter Topology IntermediateField Forms.Rigidity.MochizukiProPIsomorphism

structure IsGaloisAction (L K G : Type) [Field L] [NormedField K] [Algebra L K] [Group G] [TopologicalSpace G]
    [MulSemiringAction G K] : Prop where
  norm_smul (g : G) (x : K) : ‖g • x‖ = ‖x‖
  smul_algebraMap (g : G) (a : L) : g • algebraMap L K a = algebraMap L K a
  continuous_smul (x : K) : Continuous fun g : G => g • x
  isLocallyConstant {x : K} : IsIntegral L x → IsLocallyConstant fun g : G => g • x
  ax : ∃ C > 0, ∀ x : K, ∀ δ > 0, ∃ y, ‖x - y‖ ≤ C * δ ∧ ∀ g : G, ‖g • x - x‖ ≤ δ → g • y = y
  mem_closure {S : Set K} {x : K} : (∀ a ∈ S, IsIntegral L a) → (∀ g : G, (∀ a ∈ S, g • a = a) → g • x = x) →
    x ∈ closure (Algebra.adjoin L S)

theorem norm_sub_trans {E : Type} [SeminormedAddCommGroup E] [IsUltrametricDist E] {x y z : E} {δ : ℝ}
    (h : ‖x - y‖ ≤ δ) (h' : ‖y - z‖ ≤ δ) : ‖x - z‖ ≤ δ := by
  simpa using (IsUltrametricDist.norm_add_le_max _ _).trans (max_le h h')

variable {p : ℕ} [Fact p.Prime]

section
variable (F : Type) {E : Type} [NontriviallyNormedField F] [CompleteSpace F] [IsUltrametricDist F] [NormedField E]
  [NormedAlgebra F E] [Algebra.IsAlgebraic F E]

theorem norm_algEquiv (g : E ≃ₐ[F] E) (x : E) : ‖g x‖ = ‖x‖ := by
  simp only [NormedAlgebra.norm_eq_spectralNorm F, ← spectralNorm_eq_of_equiv]

variable {K : Type} [NormedField K] [CompleteSpace K] [NormedAlgebra E K]

theorem exists_action (dense : DenseRange (algebraMap E K)) : ∃ _ : MulSemiringAction (E ≃ₐ[F] E) K,
    ∀ g : E ≃ₐ[F] E, Isometry (g • · : K → K) ∧ ∀ x, g • algebraMap E K x = algebraMap E K (g x) := by
  choose f iso hf using fun g : E ≃ₐ[F] E =>
    GaussPoint.exists_ringHom_extend _ dense ((algebraMap E K).comp (g : E →+* E)) (by simp [norm_algEquiv])
  have cont (g) := (iso g).continuous
  let ρ : (E ≃ₐ[F] E) →* K →+* K :=
    { toFun := f
      map_one' := DFunLike.coe_injective <| dense.equalizer (cont 1) continuous_id (funext fun x => by simp [hf])
      map_mul' a b := DFunLike.coe_injective <|
        dense.equalizer (cont _) ((cont a).comp (cont b)) (funext fun x => by simp [hf]) }
  exact ⟨.compHom K ρ, fun g => ⟨iso g, hf g⟩⟩

variable [IsAlgClosed E] [CharZero F]

theorem exists_fixed_near (hp : ‖(p : E)‖ < 1) (x : E) {δ : ℝ} (hδ : 0 < δ) :
    ∃ y, ‖x - y‖ ≤ ‖(p : E)‖⁻¹ ^ 4 * δ ∧ ∀ g : E ≃ₐ[F] E, ‖g x - x‖ ≤ δ → g y = y := by
  have : IsAlgClosure F E := ⟨‹_›, ‹_›⟩
  have : IsUltrametricDist E := .of_normedAlgebra F
  have : CharZero E := charZero_of_injective_algebraMap (algebraMap F E).injective
  let H : Subgroup (E ≃ₐ[F] E) :=
    { carrier := {g | ‖g x - x‖ ≤ δ}
      one_mem' := by simpa using hδ.le
      mul_mem' {g h} hg hh := norm_sub_trans (by rwa [AlgEquiv.mul_apply, ← map_sub, norm_algEquiv]) hg
      inv_mem' {g} hg := (norm_algEquiv F g _).ge.trans (by simpa [norm_sub_rev] using hg) }
  have isOpen : IsOpen (H : Set (E ≃ₐ[F] E)) := Subgroup.isOpen_mono
    (fun g (hg : g x = x) => by simpa [H, hg] using hδ.le) (stabilizer_isOpen_of_isIntegral (K := F) x)
  obtain ⟨M, hM⟩ : ∃ M : IntermediateField F E, M.fixingSubgroup = H :=
    ⟨_, InfiniteGalois.fixingSubgroup_fixedField ⟨H, H.isClosed_of_isOpen isOpen⟩⟩
  have := (InfiniteGalois.isOpen_iff_finite M).1 (hM ▸ isOpen)
  obtain ⟨a, ha⟩ := NormedField.exists_one_lt_norm F
  let : NontriviallyNormedField M := ⟨algebraMap F M a, ha.trans_eq (norm_algebraMap' E a).symm⟩
  let : NormedAlgebra M E := ⟨fun a b => norm_mul_le a.1 b⟩
  have : CompleteSpace M := FiniteDimensional.complete F M
  obtain ⟨y, hy⟩ := AbsoluteValues.exists_algebraMap_near (F := M) (x := x) hp hδ fun g =>
    hM.le (show g.restrictScalars F ∈ M.fixingSubgroup from g.commutes)
  exact ⟨y, hy, fun g hg => hM.ge hg y⟩

theorem exists_isGaloisAction_of_denseRange [IsUltrametricDist K] {L : Type} [Field L] [Algebra L K] (ι : L →+* F)
    (tower : ∀ a, algebraMap E K (algebraMap F E (ι a)) = algebraMap L K a) (hp : ‖(p : E)‖ < 1) (hι : DenseRange ι)
    (dense : DenseRange (algebraMap E K)) (integral : ∀ x, IsIntegral L x → ∃ y, algebraMap E K y = x) :
    ∃ _ : MulSemiringAction (E ≃ₐ[F] E) K, IsGaloisAction L K (E ≃ₐ[F] E) := by
  have : IsAlgClosure F E := ⟨‹_›, ‹_›⟩
  obtain ⟨_, h⟩ := exists_action F dense
  choose iso smul using h
  have norm (g : E ≃ₐ[F] E) (x : K) : ‖g • x‖ = ‖x‖ := (iso g).norm_map_of_map_zero (smul_zero g) x
  have constant (x : E) : IsLocallyConstant fun g : E ≃ₐ[F] E => g • algebraMap E K x :=
    (IsLocallyConstant.iff_exists_open _).2 fun g =>
      ⟨_, (stabilizer_isOpen_of_isIntegral (K := F) x).preimage (continuous_const_mul g⁻¹), by simp,
        fun h hh => by rw [smul, smul, show h x = g x from g.symm_apply_eq.1 hh]⟩
  let C := 1 + ‖(p : E)‖⁻¹ ^ 4
  have ax (x : K) {δ : ℝ} (hδ : 0 < δ) :
      ∃ y, ‖x - algebraMap E K y‖ ≤ C * δ ∧ ∀ g : E ≃ₐ[F] E, ‖g • x - x‖ ≤ δ → g y = y := by
    obtain ⟨e, he⟩ := dense.exists_dist_lt x hδ
    replace he := (dist_eq_norm _ _).ge.trans he.le
    obtain ⟨y, near, fixed⟩ := exists_fixed_near F hp e hδ
    refine ⟨y, ?_, fun g hg => fixed g ?_⟩
    · grw [norm_sub_le_norm_sub_add_norm_sub x (algebraMap E K e), he, ← map_sub, norm_algebraMap', near, one_add_mul]
    · rw [← norm_algebraMap' K, map_sub, ← smul]
      exact norm_sub_trans (by rwa [← smul_sub, norm, norm_sub_rev]) (norm_sub_trans hg he)
  refine ⟨‹_›, norm, fun g a => by rw [← tower, smul, g.commutes], fun x => ?_,
    fun hx => (integral _ hx).elim fun y hy => hy ▸ constant y, ⟨C, by positivity, fun x δ hδ => ?_⟩, fun {S x} hS hx => ?_⟩
  · exact (continuous_prod_of_dense_continuous_lipschitzWith' (fun a : (E ≃ₐ[F] E) × K => a.1 • a.2) 1 dense
      (fun g => (iso g).lipschitz) (Set.forall_mem_range.2 fun y => (constant y).continuous)).comp (.prodMk_left x)
  · obtain ⟨y, near, fixed⟩ := ax x hδ
    exact ⟨_, near, fun g hg => by rw [smul, fixed g hg]⟩
  refine closure_closure.le (Metric.mem_closure_iff.2 fun ε hε => ?_)
  obtain ⟨δ, hδ, lt⟩ := exists_pos_mul_lt hε C
  obtain ⟨y, near, fixed⟩ := ax x hδ
  refine ⟨_, ?_, (dist_eq_norm _ _).trans_lt (near.trans_lt lt)⟩
  have : y ∈ adjoin F (algebraMap E K ⁻¹' S) := (InfiniteGalois.fixedField_fixingSubgroup _).le fun g => fixed g <| by
    rw [hx g fun a ha => ?_]
    · simpa using hδ.le
    obtain ⟨b, rfl⟩ := integral a (hS a ha)
    exact (smul _ _).trans (congrArg _ (g.2 ⟨b, subset_adjoin F _ ha⟩))
  rw [← mem_toSubalgebra, adjoin_toSubalgebra, Algebra.mem_adjoin_iff] at this
  refine (Subring.closure_le (t := (Algebra.adjoin L S).toSubring.topologicalClosure.comap (algebraMap E K))).2 ?_ this
  rintro a (⟨b, rfl⟩ | ha)
  · exact map_mem_closure (f := algebraMap E K ∘ algebraMap F E) (by fun_prop) (hι b)
      (Set.forall_mem_range.2 fun c => by simp [tower])
  · exact subset_closure (Algebra.subset_adjoin ha)

end

theorem exists_isGaloisAction {L K : Type} [Field L] [NormedField K] [CompleteSpace K] [IsUltrametricDist K]
    [IsAlgClosed K] [CharZero K] [Algebra L K] (hp : ‖(p : K)‖ < 1) (dense : Dense {x : K | IsIntegral L x}) :
    ∃ (G : Type) (_ : Group G) (_ : TopologicalSpace G) (_ : IsTopologicalGroup G) (_ : CompactSpace G)
      (_ : TotallyDisconnectedSpace G) (_ : MulSemiringAction G K), IsGaloisAction L K G := by
  obtain ⟨F, _, _, _, _, ι, hι, tower⟩ : ∃ (F : Type) (_ : NontriviallyNormedField F) (_ : CompleteSpace F)
      (_ : IsUltrametricDist F) (_ : NormedAlgebra F K) (ι : L →+* F),
      DenseRange ι ∧ ∀ a, algebraMap F K (ι a) = algebraMap L K a := by
    let F := (algebraMap L K).fieldRange.topologicalClosure
    let : NontriviallyNormedField F := .ofNormNeOne ⟨p, by simpa using (Fact.out : p.Prime).ne_zero, hp.ne⟩
    exact ⟨F, this, (Subfield.isClosed_topologicalClosure _).completeSpace_coe, inferInstance,
      ⟨fun a b => norm_mul_le a.1 b⟩, (algebraMap L K).codRestrict F fun a => subset_closure ⟨a, rfl⟩,
      fun x => closure_subtype.2 (by rw [← Set.range_comp]; exact x.2), fun _ => rfl⟩
  have : CharZero F := (algebraMap F K).charZero
  let E := algebraicClosure F K
  have : IsAlgClosed E := IsAlgClosure.isAlgClosed F
  let : NormedAlgebra F E := ⟨fun a b => norm_smul_le a b.1⟩
  let : NormedAlgebra E K := ⟨fun a b => norm_mul_le a.1 b⟩
  have integral (x : K) (hx : IsIntegral L x) : ∃ y, algebraMap E K y = x :=
    ⟨⟨x, hx.map_of_comp_eq ι (.id K) (RingHom.ext tower)⟩, rfl⟩
  exact ⟨E ≃ₐ[F] E, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    exists_isGaloisAction_of_denseRange (p := p) F ι tower hp hι (dense.mono integral) integral⟩

end MainClauses.AnabelianReciprocity.ProP.Two.Gauss
