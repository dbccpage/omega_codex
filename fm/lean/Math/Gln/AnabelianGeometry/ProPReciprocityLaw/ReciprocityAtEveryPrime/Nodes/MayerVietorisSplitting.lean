import Gln.AnabelianGeometry.ProPReciprocityLaw.ReciprocityAtEveryPrime.Nodes.GaloisActionOnPuncturedCurveGroup

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Dyadic.Nodes
open Filter Topology Matrix Module AnabelianReciprocityLaw ProP.Count
open Eigenforms (Automorphism HasWeight IsNodal memberMatrix)

variable {p : ℕ} [Fact p.Prime]

namespace MayerVietorisSplitting

section weights
variable {E : Type} {l : Filter E} {π : E → Automorphism p} {r n w : ℕ} {ρ : Automorphism p → Mat r (PadicAlgCl p)}

def HasWeightAlong (l : Filter E) (π : E → Automorphism p) (ρ : E → Mat r (PadicAlgCl p)) (w : ℕ) : Prop :=
  ∃ v : Fin r → ℂ_[p], v ≠ 0 ∧ ∀ᶠ e in l, ∀ s : ℂ_[p] ≃+* ℂ_[p], Isometry s →
    (∀ c, s (algebraMap (PadicAlgCl p) _ c) = algebraMap (PadicAlgCl p) _ (π e c)) →
    (ρ e).map (algebraMap _ ℂ_[p]) *ᵥ (s ∘ v) =
      algebraMap ℚ_[p] ℂ_[p] ((cyclotomicCharacter (PadicAlgCl p) p (π e) : ℤ_[p]ˣ) : ℤ_[p]) ^ w • v

theorem HasWeightAlong.hasWeight {ρ' : E → Mat n (PadicAlgCl p)} (h : HasWeightAlong l π ρ' w)
    (hπ : l.map π = localGalois p) (A : Matrix (Fin r) (Fin n) (PadicAlgCl p)) (B : Matrix (Fin n) (Fin r) (PadicAlgCl p))
    (inverse : B * A = 1) (hA : ∀ᶠ e in l, ρ (π e) * A = A * ρ' e) : HasWeight ρ w := by
  obtain ⟨v, ne, h⟩ := h
  refine ⟨A.map (algebraMap _ ℂ_[p]) *ᵥ v, fun zero => ne ?_, ?_⟩
  · have := congrArg (B.map (algebraMap _ ℂ_[p]) *ᵥ ·) zero
    simp only [mulVec_mulVec, ← Matrix.map_mul, inverse] at this
    simpa using this
  have fixed := eventually_all.2 fun i => eventually_all.2 fun j => eventually_localGalois_apply (A i j)
  rw [← hπ, eventually_map] at fixed ⊢
  filter_upwards [h, hA, fixed] with e h hA fixed s isometry hs
  have : s ∘ (A.map (algebraMap _ ℂ_[p]) *ᵥ v) = A.map (algebraMap _ ℂ_[p]) *ᵥ (s ∘ v) := funext fun i => by
    simp only [Function.comp_apply, mulVec, dotProduct, map_sum, map_mul, Matrix.map_apply, hs, fixed]
  rw [this, mulVec_mulVec, ← Matrix.map_mul, hA, Matrix.map_mul, ← mulVec_mulVec, h s isometry hs, mulVec_smul]

theorem hasWeight_shift {τ : Automorphism p} (hτ : Isometry τ) (h : HasWeight (fun σ => (ρ σ).map τ.symm) w) :
    HasWeight (shift τ 1 ρ) w := by
  obtain ⟨v, ne, h⟩ := h
  obtain ⟨u, isometry, hu⟩ : ∃ u : ℂ_[p] ≃+* ℂ_[p], Isometry u ∧
      ∀ c, u (algebraMap (PadicAlgCl p) _ c) = algebraMap (PadicAlgCl p) _ (τ c) :=
    ⟨UniformSpace.Completion.mapRingEquiv τ hτ.continuous (hτ.right_inv τ.apply_symm_apply).continuous,
      hτ.completion_map, UniformSpace.Completion.map_coe hτ.uniformContinuous⟩
  have fixed (c : ℚ_[p]) : τ (algebraMap _ _ c) = algebraMap _ _ c := (Padic.denseRange_ratCast p).induction_on c
    (isClosed_eq (hτ.continuous.comp (continuous_algebraMap _ _)) (continuous_algebraMap _ _)) (by simp)
  refine ⟨u ∘ v, fun zero => ne (funext fun i => by simpa using congrFun zero i), ?_⟩
  filter_upwards [(tendsto_localGalois_conj fixed).eventually h] with σ h s hs above
  have := h ((u.trans s).trans u.symm) ((isometry.right_inv u.apply_symm_apply).comp (hs.comp isometry))
    fun c => u.symm_apply_eq.2 <| by
      rw [hu]
      exact ((congrArg s (hu c)).trans (above _)).trans (congrArg _ (τ.apply_symm_apply _).symm)
  rw [map_mul, map_mul, map_inv, inv_mul_cancel_comm] at this
  ext i
  simpa only [shift, pow_one, mulVec, dotProduct, Function.comp_apply, Matrix.map_apply, Pi.smul_apply, smul_eq_mul,
    RingEquiv.trans_apply, map_sum, map_mul, map_pow, IsScalarTower.algebraMap_apply ℚ_[p] (PadicAlgCl p) ℂ_[p], hu, fixed,
    RingEquiv.apply_symm_apply] using congrArg u (congrFun this i)

end weights

theorem isNodal_of_sum {I H : Type} [Finite I] [Nontrivial I] {W E : I → Type} [AddCommGroup H] [Module (PadicAlgCl p) H]
    [∀ i, AddCommGroup (W i)] [∀ i, Module (PadicAlgCl p) (W i)] (Θ : H ≃ₗ[PadicAlgCl p] ∀ i, W i)
    (T : Automorphism p → End (PadicAlgCl p) H) (S : ∀ i, E i → End (PadicAlgCl p) (W i)) (l : ∀ i, Filter (E i))
    (π : ∀ i, E i → Automorphism p) (hπ : ∀ i, (l i).map (π i) = localGalois p)
    (equivariant : ∀ i, ∀ᶠ e in l i, ∀ f, Θ (T (π i e) f) i = S i e (Θ f i))
    (line : ∀ i m, (∀ᶠ e in l i, ∃ c : PadicAlgCl p, (S i e).dualMap m = c • m) → m = 0)
    (hyperplane : ∀ i f, (∀ᶠ e in l i, ∃ c : PadicAlgCl p, S i e f = c • f) → f = 0)
    (weights : ∀ i n (a : Basis (Fin n) (PadicAlgCl p) (Dual (PadicAlgCl p) (W i))) (τ : Automorphism p), Isometry τ →
      ∀ w ≤ 1, HasWeightAlong (l i) (π i) (fun e => (LinearMap.toMatrix a a (S i e).dualMap).map τ) w)
    {r : ℕ} (b : Basis (Fin r) (PadicAlgCl p) (Dual (PadicAlgCl p) H)) :
    IsNodal fun σ => LinearMap.toMatrix b b (T σ).dualMap := by
  classical
  let q i : H →ₗ[PadicAlgCl p] W i := .proj i ∘ₗ Θ.toLinearMap
  let s i : W i →ₗ[PadicAlgCl p] H := Θ.symm.toLinearMap ∘ₗ .single _ W i
  have inverse i x : q i (s i x) = x := by simp [q, s]
  have : Module.Finite (PadicAlgCl p) H := (finite_dual_iff _).1 (.of_basis b)
  have (i : I) : Module.Finite (PadicAlgCl p) (W i) := .of_surjective (q i) fun x => ⟨_, inverse i x⟩
  have germ i {R : Automorphism p → Prop} : (∀ᶠ σ in localGalois p, R σ) ↔ ∀ᶠ e in l i, R (π i e) := hπ i ▸ .rfl
  have hq i : ∀ᶠ e in l i, ∀ f, q i (T (π i e) f) = S i e (q i f) := equivariant i
  have keeps : ∀ᶠ σ in localGalois p, ∀ j f, Θ f j = 0 → Θ (T σ f) j = 0 :=
    eventually_all.2 fun j => (germ j).2 <| (equivariant j).mono fun e h f zero => by rw [h, zero, map_zero]
  have hs i : ∀ᶠ e in l i, ∀ x, T (π i e) (s i x) = s i (S i e x) := by
    filter_upwards [equivariant i, (germ i).1 keeps] with e h keeps x
    refine Θ.injective (funext fun j => ?_)
    obtain rfl | ne := eq_or_ne j i
    · simp [h, s]
    · rw [keeps] <;> simp [s, ne]
  have nontrivial i : Nontrivial (W i) := by
    obtain ⟨v, ne, -⟩ := weights i _ (finBasis _ _) 1 isometry_id 0 zero_le_one
    exact nontrivial_of_finrank_pos ((Function.ne_iff.1 ne).choose.pos.trans_eq Subspace.dual_finrank_eq)
  have injective {A B : End (PadicAlgCl p) H}
      (h : LinearMap.toMatrix b b A.dualMap = LinearMap.toMatrix b b B.dualMap) f : A f = B f :=
    eval_apply_injective (PadicAlgCl p) <| LinearMap.ext fun m =>
      LinearMap.congr_fun₂ ((LinearMap.toMatrix b b).injective h) m f
  obtain ⟨i, j, ne⟩ := exists_pair_ne I
  refine ⟨⟨LinearMap.toMatrix b b (s i ∘ₗ q i).dualMap, ?_, fun h => ?_, fun h => ?_, (germ i).2 ?_⟩,
    fun v h => ?_, fun v h => ?_, fun τ hτ w hw => hasWeight_shift hτ ?_⟩
  · rw [← LinearMap.toMatrix_mul]
    exact congrArg _ (by ext; simp [inverse])
  · obtain ⟨x, hx⟩ := exists_ne (0 : W i)
    simpa [inverse, hx] using congrArg (q i) (injective (B := 0) (h.trans (by simp [LinearMap.dualMap_def])) (s i x))
  · obtain ⟨x, hx⟩ := exists_ne (0 : W j)
    simpa [q, s, ne, hx.symm] using congrArg (q j) (injective (B := .id) (h.trans (by simp)) (s j x))
  · filter_upwards [hq i, hs i] with e hq hs
    rw [commute_iff_eq, ← LinearMap.toMatrix_mul, ← LinearMap.toMatrix_mul]
    exact congrArg _ (by ext; simp [hq, hs])
  · obtain ⟨m, rfl⟩ := b.equivFun.surjective v
    have : m ∘ₗ Θ.symm.toLinearMap = 0 := LinearMap.pi_ext' fun i => line i (m ∘ₗ s i) <| by
      filter_upwards [(germ i).1 h, hs i] with e ⟨c, h⟩ hs
      have : (T (π i e)).dualMap m = c • m := b.equivFun.injective <|
        ((LinearMap.toMatrix_mulVec_repr b b _ m).symm.trans h).trans (map_smul ..).symm
      exact ⟨c, LinearMap.ext fun x => by simpa [hs] using LinearMap.congr_fun this (s i x)⟩
    exact b.equivFun.map_eq_zero_iff.2 (LinearMap.ext fun f => by simpa using LinearMap.congr_fun this (Θ f))
  · obtain ⟨f, rfl⟩ : ∃ f, (b · f) = v := ⟨(evalEquiv (PadicAlgCl p) H).symm (b.constr ℕ v), by simp⟩
    obtain rfl : f = 0 := Θ.map_eq_zero_iff.1 <| funext fun i => hyperplane i (q i f) <| by
      filter_upwards [(germ i).1 h, hq i] with e ⟨c, h⟩ hq
      have : T (π i e) f = c • f := eval_apply_injective (PadicAlgCl p) <| b.ext fun k => by
        have := LinearMap.congr_fun (b.sum_repr ((T (π i e)).dualMap (b k))) f
        refine this.symm.trans (.trans ?_ ((congrFun h k).trans (map_smul (b k) c f).symm))
        simp [vecMul, dotProduct, LinearMap.toMatrix_apply, mul_comm, -Basis.sum_repr]
      exact ⟨c, by rw [← hq, this, map_smul]⟩
    exact funext fun _ => map_zero _
  let a := finBasis (PadicAlgCl p) (Dual (PadicAlgCl p) (W i))
  refine (weights i _ a τ.symm (hτ.right_inv τ.apply_symm_apply) w hw).hasWeight (hπ i)
    ((LinearMap.toMatrix a b (q i).dualMap).map τ.symm) ((LinearMap.toMatrix b a (s i).dualMap).map τ.symm) ?_
    ((hq i).mono fun e hq => ?_)
  · rw [← Matrix.map_mul, ← LinearMap.toMatrix_comp, show (s i).dualMap ∘ₗ (q i).dualMap = .id by ext; simp [inverse]]
    simp
  · rw [← Matrix.map_mul, ← Matrix.map_mul, ← LinearMap.toMatrix_comp, ← LinearMap.toMatrix_comp]
    congr 2
    ext
    simp [hq]

variable {P : Type} [Group P] [TopologicalSpace P] [IsTopologicalGroup P] (G : GraphOfGroups p P)
  {V : OpenNormalSubgroup P} (t : Character p V.toSubgroup)

theorem coe_piece (v γ x) : (G.piece V v γ x : P) = γ * x.1.1 * γ⁻¹ := rfl

theorem continuous_piece (v γ) : Continuous (G.piece V v γ) :=
  ((IsTopologicalGroup.continuous_conj γ).comp continuous_subtype_val.subtype_val).subtype_mk _

abbrev Piece (V : OpenNormalSubgroup P) := Σ v, P ⧸ V.toSubgroup ⊔ G.group v

def restriction (v : G.Vertex) (γ : P) : cohomology t →ₗ[PadicAlgCl p] cohomology (t.comp (G.piece V v γ)) :=
  (LinearMap.funLeft _ _ (G.piece V v γ)).restrict fun _ => comp_mem_cohomology _ (continuous_piece G v γ) fun _ => rfl

variable {G t}

theorem comp_piece_eq_zero {f} (hf : f ∈ cohomology t) {v : G.Vertex} {γ δ : P} (zero : f ∘ G.piece V v γ = 0)
    (same : γ⁻¹ * δ ∈ V.toSubgroup ⊔ G.group v) : f ∘ G.piece V v δ = 0 := funext fun x => by
  obtain ⟨u, hu, d, hd, eq⟩ := Subgroup.mem_sup_of_normal_left.1 same
  obtain rfl := eq_inv_mul_iff_mul_eq.1 eq
  refine (congrArg f (Subtype.ext ?_)).trans <| (hf.2 (MulAut.conjNormal γ ⟨u, hu⟩) _).trans <|
    mul_eq_zero_of_right _ (congrFun zero (MulAut.conjNormal (⟨d, hd⟩ : G.group v) x))
  simp [coe_piece, mul_assoc]

variable [CompactSpace P] [TotallyDisconnectedSpace P]

theorem tendsto_level (v : G.Vertex) : Tendsto (G.level · v) atBot atBot := tendsto_atBot.2 fun U => by
  obtain ⟨W, hW, eq⟩ := isOpen_induced_iff.1 U.isOpen
  obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one hW (eq.superset U.one_mem)
  exact (eventually_le_atBot N).mono fun V le x hx => eq.subset (hN (le hx))

variable (ht : IsOpen (t.ker : Set V.toSubgroup))
include ht

theorem bijective_restriction [Finite (Piece G V)] (mayerVietoris : MayerVietoris p) (ramified : G.IsRamified t) :
    Function.Bijective (LinearMap.pi fun i : Piece G V => restriction G t i.1 i.2.out) := by
  classical
  refine ⟨(injective_iff_map_eq_zero _).2 fun f h => Subtype.ext <| (mayerVietoris P G V t ht ramified).1 f f.2 fun v γ =>
    comp_piece_eq_zero f.2 (congrArg Subtype.val (congrFun h ⟨v, γ⟩)) (QuotientGroup.eq.1 (QuotientGroup.out_eq' _)), ?_⟩
  rw [← LinearMap.range_eq_top, eq_top_iff, ← LinearMap.iSup_range_single, iSup_le_iff]
  rintro ⟨v, γ⟩ _ ⟨f₀, rfl⟩
  let α (δ : P) : V.toSubgroup →* V.toSubgroup := (MulAut.conjNormal δ).toMonoidHom
  have continuous δ : Continuous (α δ) := ((IsTopologicalGroup.continuous_conj δ).comp continuous_subtype_val).subtype_mk _
  have coe δ x : (α δ x : P) = δ * x * δ⁻¹ := rfl
  have piece δ w η : α δ ∘ G.piece V w η = G.piece V w (δ * η) := by ext; simp [coe, coe_piece, mul_assoc]
  have cancel x : t.comp (α γ.out) (α γ.out⁻¹ x) = t x := congrArg t (by ext; simp [coe, mul_assoc])
  obtain ⟨f, hf, eq, zero⟩ := (mayerVietoris P G V (t.comp (α γ.out)) (ht.preimage (continuous _)) fun b δ =>
    let ⟨x, n, hx, ne⟩ := ramified b (γ.out * δ)
    ⟨α γ.out⁻¹ x, n, by simp [coe, hx, mul_assoc], (cancel x).trans_ne ne⟩).2 v f₀ <|
      comp_mem_cohomology (MonoidHom.id _) continuous_id (fun x => congrArg t (by ext; simp [coe, coe_piece])) f₀.2
  refine ⟨⟨_, comp_mem_cohomology _ (continuous _) cancel hf⟩, funext fun i => Subtype.ext ?_⟩
  refine (congrArg (f ∘ ·) (piece γ.out⁻¹ i.1 i.2.out)).trans ?_
  obtain rfl | ne := eq_or_ne i ⟨v, γ⟩
  · simpa using eq
  rw [LinearMap.single_apply, Pi.single_eq_of_ne ne]
  obtain ⟨w, δ⟩ := i
  refine zero w _ ?_
  rintro ⟨rfl, same⟩
  exact ne (congrArg _ (by simpa using (QuotientGroup.eq.2 same).symm))

theorem eventually_restriction_pullback {v : G.Vertex} {C : PuncturedCurve p (G.cusps v)} {Ψ : Automorphism p → MulAut P}
    (hΨ : TendsToOne (localGalois p) Ψ) (induces : G.Induces C Ψ) (γ : P) : ∀ᶠ e in 𝓝 1, ∀ f,
      restriction G t v γ (pullback t t (restrictAut V.toSubgroup (Ψ (C.proj e).toRingEquiv)) f) =
        pullback _ (t.comp (G.piece V v γ)) (C.levelAut (G.level V v) e) (restriction G t v γ f) := by
  obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
    (V.isOpen.isOpenMap_subtype_val _ ht) ⟨1, t.ker.one_mem, rfl⟩
  replace hΨ := hΨ.comp C.map_eq_localGalois.le
  filter_upwards [induces _ N.mem_nhds_one, hΨ.2 N, hΨ.eventually_mem_iff V.isOpen, C.eventually_coe_levelAut (G.level V v),
    (hΨ.restrict V.isOpen).fixesCharacter ht,
    (C.tendsToOne_levelAut _).fixesCharacter (t := t.comp (G.piece V v γ)) (ht.preimage (continuous_piece G v γ))]
    with e ⟨δ, hδ, induces⟩ small keeps level fixes fixes' f
  simp only [Function.comp_apply] at small keeps fixes
  generalize Ψ (C.proj e).toRingEquiv = α at *
  obtain ⟨η, one, hη⟩ : ∃ η : V.toSubgroup, t η = 1 ∧ η.1 = γ * (γ⁻¹ * α γ * δ) * γ⁻¹ :=
    hN (N.isNormal'.conj_mem _ (N.toSubgroup.mul_mem (small γ) hδ) γ)
  ext x
  have conj : restrictAut V.toSubgroup α (G.piece V v γ x) = η * G.piece V v γ (C.levelAut _ e x) * η⁻¹ := by
    ext
    simp [coe_restrictAut keeps, coe_piece, level, induces, hη, mul_assoc]
  refine (pullback_apply fixes.1 fixes.2 f (G.piece V v γ x)).trans ?_
  rw [pullback_apply fixes'.1 fixes'.2, conj, f.2.2, one]
  exact one_mul _

theorem isNodal (mayerVietoris : MayerVietoris p) {C : ∀ v, PuncturedCurve p (G.cusps v)} {Ψ : Automorphism p → MulAut P}
    (hΨ : TendsToOne (localGalois p) Ψ) (induces : ∀ v, G.Induces (C v) Ψ) (several : V.toSubgroup ⊔ G.group G.root ≠ ⊤)
    (ramified : G.IsRamified t)
    (pieces : ∀ v γ, (C v).HasNoLineAt (t.comp (G.piece V v γ)) ∧ (C v).HasBothWeightsAt (t.comp (G.piece V v γ)))
    {r : ℕ} (b : Basis (Fin r) (PadicAlgCl p) (Member t)) : IsNodal (memberMatrix b Ψ) := by
  have (v : G.Vertex) := (V.toSubgroup ⊔ G.group v).quotient_finite_of_isOpen (Subgroup.isOpen_mono le_sup_left V.isOpen)
  have := QuotientGroup.nontrivial_iff.2 several
  have : Nontrivial (Piece G V) := (sigma_mk_injective (i := G.root)).nontrivial
  exact isNodal_of_sum (.ofBijective _ (bijective_restriction ht mayerVietoris ramified))
    (fun σ => pullback t t (restrictAut _ (Ψ σ))) (fun i e => pullback _ _ ((C i.1).levelAut _ e)) _ _
    (fun i => (C i.1).map_eq_localGalois) (fun i => eventually_restriction_pullback ht hΨ (induces i.1) i.2.out)
    (fun i => (pieces i.1 i.2.out).1.1) (fun i => (pieces i.1 i.2.out).1.2) (fun i => (pieces i.1 i.2.out).2) b

end MayerVietorisSplitting

theorem nodeSplitsMembers_of (graph : NodeGivesGraphOfPuncturedCurves₂ p) (mayerVietoris : MayerVietoris p) (pieces : GenericOnPieces p)
    (glue : UnramifiedCoversGlue p) (weights : MembersHaveBothWeights p) (lines : MembersHaveNoLine p) :
    NodeSplitsMembers p := by
  intro g K _ _ X ι Ψ hX hΨ node
  obtain ⟨G, curves⟩ := graph g K X ι Ψ hX hΨ node
  choose C induces using curves
  have : Nonempty (OpenNormalSubgroup X.Δ) := ⟨⊤, Subgroup.normal_top⟩
  have lines := eventually_all.2 fun v => (MayerVietorisSplitting.tendsto_level v).eventually (lines _ _ _ (C v) (G.isPuncturedGroup v))
  have weights := eventually_all.2 fun v => (MayerVietorisSplitting.tendsto_level v).eventually (weights _ _ _ (C v) (G.isPuncturedGroup v))
  refine frequently_iff.2 fun hS => ?_
  obtain ⟨V₀, lines, deep⟩ := (lines.and (eventually_forall_le_atBot.2 (weights.and ((pieces X.Δ G).and hS)))).exists
  choose U unramified lines using lines
  obtain ⟨V, le, hV⟩ := glue X.Δ G V₀ U unramified
  obtain ⟨weights, ⟨several, ramified, pieces⟩, mem⟩ := deep V le
  refine ⟨V, mem, Eventually.frequently ?_⟩
  filter_upwards [eventually_isOpen_ker, ramified,
    eventually_all.2 fun v => pieces v _ ((lines v _ (hV v).1 (hV v).2).and (weights v))] with t ht ramified pieces r
  exact MayerVietorisSplitting.isNodal ht mayerVietoris (hΨ.tendsToOne.mono localGalois_le_globalGalois) induces (several _) ramified pieces

end MainClauses.AnabelianReciprocity.ProP.Dyadic.Nodes
