import Gln.AnabelianGeometry.CoveringTowers.Crowell.Trace

set_option autoImplicit false

noncomputable section

namespace MainClauses.AnabelianReciprocity.Tower.Crowell

open Matrix

variable {p : ℕ} [Fact p.Prime] {T T' : Type} [CommGroup T] [TopologicalSpace T] [CommGroup T']
  [TopologicalSpace T']

private theorem span_range_apply_le {R ι κ : Type} [CommRing R] [Fintype ι] (e : (ι → R) →ₗ[R] κ → R)
    (z : ι → R) : Ideal.span (Set.range (e z)) ≤ Ideal.span (Set.range z) := by
  classical
  refine Ideal.span_le.2 (Set.range_subset_iff.2 fun k => ?_)
  rw [← LinearMap.toMatrix'_mulVec]
  exact Ideal.mem_span_range_iff_exists_fun.2 ⟨_, rfl⟩

theorem exists_of_complex {d : ℕ} (hd : 4 ≤ d) {b : Fin d → T} (hb : IsBasis p b) {ι : Type} [Fintype ι]
    (hι : Fintype.card ι = d) {z x : ι → Iwasawa p T} (h : z ⬝ᵥ x = 0)
    (hz : Ideal.span (Set.range z) = Iwasawa.augmentationIdeal p T)
    (hx : Ideal.span (Set.range x) = Iwasawa.augmentationIdeal p T) :
    ∃ (K : Crowell p T) (hK : K.rank = d) (e : (ι → Iwasawa p T) ≃ₗ[Iwasawa p T] Fin K.rank → Iwasawa p T),
      (∀ i, K.basis i = b (i.cast hK)) ∧ e z = K.relation ∧ ∀ v, e v ⬝ᵥ K.param = v ⬝ᵥ x := by
  obtain ⟨_, _, _⟩ := have := hb.isFree; IsFree.profinite p T
  let σ : Fin d ≃ ι := (Fintype.equivFinOfCardEq hι).symm
  have hy := (Iwasawa.augmentationIdeal_eq_span (p := p) hb.topologicallyGenerates).symm
  obtain ⟨A, hA⟩ : ∃ A : Matrix (Fin d) (Fin d) (Iwasawa p T),
      (A *ᵥ fun i => Iwasawa.of p (b i) - 1) = x ∘ σ := by
    choose A hA using fun i => Ideal.mem_span_range_iff_exists_fun.1
      ((hx.trans hy.symm).le (Ideal.subset_span ⟨σ i, rfl⟩))
    exact ⟨A, funext hA⟩
  have hu : IsUnit A.det := isUnit_det_of_span hb hy (by rw [hA, σ.surjective.range_comp, hx])
  let e := (LinearEquiv.funCongrLeft (Iwasawa p T) (Iwasawa p T) σ).trans
    (Aᵀ.toLinearEquiv' (invertibleOfIsUnitDet _ (isUnit_det_transpose _ hu)))
  have he (v : ι → Iwasawa p T) : (e v ⬝ᵥ fun i => Iwasawa.of p (b i) - 1) = v ⬝ᵥ x := by
    change Aᵀ *ᵥ (v ∘ σ) ⬝ᵥ _ = _
    rw [mulVec_transpose, ← dotProduct_mulVec, hA, comp_equiv_dotProduct_comp_equiv]
  refine ⟨⟨d, hd, b, hb, e z, (he z).trans h, ?_⟩, rfl, e, fun _ => rfl, rfl, he⟩
  rw [← hz]
  exact (span_range_apply_le e.toLinearMap z).antisymm
    (by simpa using span_range_apply_le e.symm.toLinearMap (e z))

theorem exists_of_homology {d : ℕ} (hd : 4 ≤ d) {b : Fin d → T} (hb : IsBasis p b) {ι : Type} [Fintype ι]
    (hι : Fintype.card ι = d) {z x : ι → Iwasawa p T} (h : z ⬝ᵥ x = 0)
    (hz : Ideal.span (Set.range z) = Iwasawa.augmentationIdeal p T)
    (hx : Ideal.span (Set.range x) = Iwasawa.augmentationIdeal p T) {M : Type*} [AddCommGroup M]
    [Module (Iwasawa p T) M] (π : LinearMap.ker (Fintype.linearCombination (Iwasawa p T) x) →ₗ[Iwasawa p T] M)
    (hπ : Function.Surjective π) (hker : ∀ v, π v = 0 ↔ ∃ a : Iwasawa p T, v.1 = a • z) :
    ∃ (K : Crowell p T) (hK : K.rank = d), (∀ i, K.basis i = b (i.cast hK)) ∧
      Nonempty (M ≃ₗ[Iwasawa p T] K.module) := by
  obtain ⟨K, hK, e, hbasis, hez, he⟩ := exists_of_complex hd hb hι h hz hx
  let e' : LinearMap.ker (Fintype.linearCombination (Iwasawa p T) x) ≃ₗ[Iwasawa p T] K.cycles :=
    e.ofSubmodules _ _ <| by
      ext v
      obtain ⟨v, rfl⟩ := e.surjective v
      rw [Submodule.mem_map_equiv, e.symm_apply_apply, mem_cycles, he]
      rfl
  have hk : LinearMap.ker π = LinearMap.ker (K.mkQ ∘ₗ e'.toLinearMap) := by
    ext v
    refine (hker v).trans (.trans (exists_congr fun a => ?_) (K.mkQ_eq_zero_iff _).symm)
    rw [← hez, ← map_smul]
    exact e.injective.eq_iff.symm
  exact ⟨K, hK, hbasis, ⟨(π.quotKerEquivOfSurjective hπ).symm ≪≫ₗ Submodule.quotEquivOfEq _ _ hk ≪≫ₗ
    LinearMap.quotKerEquivOfSurjective _ (K.mkQ_surjective.comp e'.surjective)⟩⟩

variable (K : Crowell p T) {K' : Crowell p T'}

def map (e : T ≃ₜ* T') : Crowell p T' where
  rank := K.rank
  four_le := K.four_le
  basis i := e (K.basis i)
  isBasis := K.isBasis.map e
  relation i := Iwasawa.map p (e : T →ₜ* T') (K.relation i)
  sum_relation := by simpa [Iwasawa.map_of] using congrArg (Iwasawa.map p (e : T →ₜ* T')) K.sum_relation
  span_relation := by
    have h : Iwasawa.augmentationIdeal p T =
        (Iwasawa.augmentationIdeal p T').comap (Iwasawa.map p (e : T →ₜ* T')) := by
      ext
      simp only [Ideal.mem_comap, Iwasawa.mem_augmentationIdeal, Iwasawa.augmentation_map]
    rw [Set.range_comp', ← Ideal.map_span, K.span_relation, h]
    exact Ideal.map_comap_of_surjective _ (Iwasawa.mapEquiv p e).surjective _

theorem exists_mapEquiv (e : T ≃ₜ* T') :
    ∃ f : K.module ≃ₗ[ℤ_[p]] (K.map e).module, IsSemilinear (e : T →ₜ* T') f := by
  let σ := Iwasawa.mapEquiv p e
  have hc (v : Fin K.rank → Iwasawa p T) : σ ∘ v ∈ (K.map e).cycles ↔ v ∈ K.cycles := by
    rw [K.mem_cycles, ← map_eq_zero_iff σ σ.injective]
    change ∑ i, σ (v i) * (Iwasawa.of p (e (K.basis i)) - 1) = 0 ↔ _
    simp [σ, dotProduct, param, Iwasawa.map_of, Iwasawa.mapEquiv_apply]
  let c : K.cycles →ₛₗ[(σ : Iwasawa p T →+* Iwasawa p T')] (K.map e).cycles :=
    { toFun v := ⟨σ ∘ v.1, (hc _).2 v.2⟩
      map_add' _ _ := Subtype.ext (funext fun _ => map_add σ _ _)
      map_smul' _ _ := Subtype.ext (funext fun _ => map_mul σ _ _) }
  have hk : K.boundaries = LinearMap.ker ((K.map e).mkQ.comp c) := by
    ext v
    refine (Submodule.Quotient.mk_eq_zero _).symm.trans ((K.mkQ_eq_zero_iff v).trans
      (.trans (σ.toEquiv.exists_congr fun a => ?_) ((K.map e).mkQ_eq_zero_iff _).symm))
    exact funext_iff.trans (.trans (forall_congr' fun i =>
      σ.injective.eq_iff.symm.trans (Eq.congr_right (map_mul σ _ _))) funext_iff.symm)
  let f := K.boundaries.liftQ _ hk.le
  have hf : IsSemilinear (K := K) (e : T →ₜ* T') f := ⟨f.map_add, f.map_smulₛₗ⟩
  refine ⟨.ofBijective hf.toLinearMap ⟨?_, fun w => ?_⟩, hf⟩
  · exact (LinearMap.ker_eq_bot (f := f)).1 (Submodule.ker_liftQ_eq_bot' _ _ hk)
  · obtain ⟨⟨w, hw⟩, rfl⟩ := (K.map e).mkQ_surjective w
    obtain ⟨v, rfl⟩ := σ.surjective.comp_left w
    exact ⟨K.mkQ ⟨v, (hc v).1 hw⟩, rfl⟩

def mapEquiv (e : T ≃ₜ* T') : K.module ≃ₗ[ℤ_[p]] (K.map e).module := (K.exists_mapEquiv e).choose

theorem isSemilinear_mapEquiv (e : T ≃ₜ* T') : IsSemilinear (e : T →ₜ* T') (K.mapEquiv e) :=
  (K.exists_mapEquiv e).choose_spec

include K in
theorem exists_continuousMulEquiv (K' : Crowell p T') {j : T →ₜ* T'} (hj : Function.Bijective j) :
    ∃ e : T ≃ₜ* T', (e : T →ₜ* T') = j :=
  have := have := K.isFree; IsFree.compactSpace p T
  have := have := K'.isFree; IsFree.t2Space p T'
  ⟨.mk' (Continuous.homeoOfEquivCompactToT2 (f := .ofBijective j hj) j.continuous) (map_mul j), rfl⟩

include K in
theorem bijective_map (K' : Crowell p T') {j : T →ₜ* T'} (hj : Function.Bijective j) :
    Function.Bijective (Iwasawa.map p j) := by
  obtain ⟨e, rfl⟩ := K.exists_continuousMulEquiv K' hj
  exact (Iwasawa.mapEquiv p e).bijective

variable {K} {j : T →ₜ* T'} {f : K.module → K'.module}

namespace IsSemilinear

def conj (hf : IsSemilinear j f) (hj : Function.Bijective j) (hb : Function.Bijective f) :
    Module.End (Iwasawa p T) K.module ≃+* Module.End (Iwasawa p T') K'.module :=
  let σ := RingEquiv.ofBijective _ (K.bijective_map K' hj)
  have := RingHomInvPair.of_ringEquiv σ
  have := this.symm
  LinearEquiv.conjRingEquiv (.ofBijective (σ₁₂ := (σ : Iwasawa p T →+* Iwasawa p T'))
    ⟨⟨f, hf.map_add⟩, hf.map_smul⟩ hb)

variable (hf : IsSemilinear j f) (hj : Function.Bijective j) (hb : Function.Bijective f)
include hf hj hb

theorem conj_apply (x : Module.End (Iwasawa p T) K.module) (v : K.module) :
    hf.conj hj hb x (f v) = f (x v) :=
  congrArg (f ∘ x) (hb.1 (by
    let σ := RingEquiv.ofBijective _ (K.bijective_map K' hj)
    have := RingHomInvPair.of_ringEquiv σ
    have := this.symm
    exact LinearEquiv.apply_symm_apply (.ofBijective (σ₁₂ := (σ : Iwasawa p T →+* Iwasawa p T'))
      ⟨⟨f, hf.map_add⟩, hf.map_smul⟩ hb) _))

theorem conj_eq {x : Module.End (Iwasawa p T) K.module} {y : Module.End (Iwasawa p T') K'.module}
    (h : ∀ v, f (x v) = y (f v)) : hf.conj hj hb x = y :=
  LinearMap.ext (hb.2.forall.2 fun v => (hf.conj_apply hj hb x v).trans (h v))

theorem conj_smul (a : Iwasawa p T) (x : Module.End (Iwasawa p T) K.module) :
    hf.conj hj hb (a • x) = Iwasawa.map p j a • hf.conj hj hb x :=
  hf.conj_eq hj hb fun v => by simp only [LinearMap.smul_apply, conj_apply, hf.map_smul]

theorem trace_eq_and_det_eq {x : Module.End (Iwasawa p T) K.module}
    {y : Module.End (Iwasawa p T') K'.module} (h : ∀ v, f (x v) = y (f v)) :
    K'.trace y = Iwasawa.map p j (K.trace x) ∧ K'.det y = Iwasawa.map p j (K.det x) := by
  have := K'.isFree
  obtain ⟨e, rfl⟩ := K.exists_continuousMulEquiv K' hj
  obtain ⟨f, rfl⟩ : ∃ g : K.module ≃ₗ[ℤ_[p]] K'.module, ⇑g = f := ⟨.ofBijective hf.toLinearMap hb, rfl⟩
  obtain ⟨σ, hσ, hσ'⟩ : ∃ σ : Iwasawa p T ≃+* Iwasawa p T', (∀ a, Iwasawa.map p (e : T →ₜ* T') a = σ a) ∧
      ∀ a, Iwasawa.map p (e.symm : T' →ₜ* T) a = σ.symm a :=
    ⟨(Iwasawa.mapEquiv p e).toRingEquiv, fun _ => rfl, fun _ => rfl⟩
  obtain ⟨s, hs, ⟨F⟩⟩ := K.exists_frame_ne_zero
  have hT := congrArg σ (F.mul_trace x)
  have hD := congrArg σ (F.pow_mul_det x)
  obtain ⟨u, w, h₁, h₂⟩ := F
  dsimp only at hT hD
  have hn : K.rank - 2 = K'.rank - 2 := congrArg (· - 2) ((K.map e).rank_eq K')
  generalize K.rank - 2 = n at u w hn h₁ h₂ hT hD
  subst hn
  let F : K'.Frame (σ s) :=
    { toFree := ⟨⟨fun v i => σ (u (f.symm v) i), fun _ _ => by simp [Pi.add_def]⟩,
        fun _ _ => by simp [hf.symm.map_smul, hσ', Pi.smul_def]⟩
      ofFree := ⟨⟨fun v => f (w fun i => σ.symm (v i)), fun _ _ => by
          rw [← f.map_add, ← w.map_add]; simp [Pi.add_def]⟩,
        σ.surjective.forall.2 fun a v => by
          dsimp only [RingHom.id_apply]
          rw [← hσ, ← hf.map_smul, ← w.map_smul]; simp [hσ, Pi.smul_def]⟩
      toFree_ofFree v := by simp [h₁, Pi.smul_def]
      ofFree_toFree v := by simp [h₂, hf.map_smul, hσ] }
  have hF : LinearMap.toMatrix' (F.toFree ∘ₗ y ∘ₗ F.ofFree) = (LinearMap.toMatrix' (u ∘ₗ x ∘ₗ w)).map σ :=
    Matrix.ext fun i k => by
      simp [F, ← h, Pi.apply_single (fun _ => σ.symm) fun _ => σ.symm.map_zero]
  have hs' : σ s ≠ 0 := by simpa
  refine ⟨mul_left_cancel₀ hs' ?_, mul_left_cancel₀ (pow_ne_zero (K'.rank - 2) hs') ?_⟩
  · rw [F.mul_trace, hF, hσ, ← map_mul, hT, AddMonoidHom.map_trace]
  · rw [F.pow_mul_det, hF, hσ, ← map_pow, ← map_mul, hD, σ.map_det]
    rfl

theorem trace_eq {x : Module.End (Iwasawa p T) K.module} {y : Module.End (Iwasawa p T') K'.module}
    (h : ∀ v, f (x v) = y (f v)) : K'.trace y = Iwasawa.map p j (K.trace x) :=
  (hf.trace_eq_and_det_eq hj hb h).1

theorem isGood {S : Set (Module.End (Iwasawa p T) K.module)} {S' : Set (Module.End (Iwasawa p T') K'.module)}
    (hS : K.IsGood S) (h : ∀ x ∈ S, ∃ y ∈ S', ∀ v, f (x v) = y (f v)) : K'.IsGood S' := by
  intro q hq hp hh n g
  let σ := RingEquiv.ofBijective _ (K.bijective_map K' hj)
  obtain ⟨g, rfl⟩ := (hf.conj hj hb).surjective g
  obtain ⟨s, hs, g', hg⟩ := hS (q.comap σ) inferInstance (by simpa) (by rwa [σ.height_comap]) n g
  refine ⟨Iwasawa.map p j s, hs, hf.conj hj hb g', ?_⟩
  rw [← map_pow, ← conj_smul, ← map_nsmul, ← _root_.map_add]
  refine (AddSubgroup.mem_comap (f := (hf.conj hj hb).toAddMonoidHom)).1
    ((AddSubgroup.closure_le _).2 ?_ hg)
  rintro _ ⟨a, x, hx, rfl⟩
  obtain ⟨y, hy, hxy⟩ := h x hx
  refine AddSubgroup.subset_closure ⟨Iwasawa.map p j a, y, hy, (hf.conj_smul hj hb _ _).trans ?_⟩
  rw [map_pow, hf.conj_eq hj hb hxy]

end IsSemilinear

theorem trace_eq_of_linearEquiv {K' : Crowell p T} (e : K.module ≃ₗ[Iwasawa p T] K'.module)
    {x : Module.End (Iwasawa p T) K.module} {y : Module.End (Iwasawa p T) K'.module}
    (h : ∀ v, e (x v) = y (e v)) : K'.trace y = K.trace x :=
  ((isSemilinear_linearMap e.toLinearMap).trace_eq Function.bijective_id e.bijective h).trans
    (Iwasawa.map_eq_self (fun _ => rfl) _)

theorem IsGood.of_linearEquiv {K' : Crowell p T} {S : Set (Module.End (Iwasawa p T) K.module)}
    {S' : Set (Module.End (Iwasawa p T) K'.module)} (hS : K.IsGood S)
    (e : K.module ≃ₗ[Iwasawa p T] K'.module) (h : ∀ x ∈ S, ∃ y ∈ S', ∀ v, e (x v) = y (e v)) :
    K'.IsGood S' :=
  (isSemilinear_linearMap e.toLinearMap).isGood Function.bijective_id e.bijective hS h

theorem IsGood.mono {S S' : Set (Module.End (Iwasawa p T) K.module)} (hS : K.IsGood S) (h : S ⊆ S') :
    K.IsGood S' :=
  hS.of_linearEquiv (.refl _ _) fun x hx => ⟨x, h hx, fun _ => rfl⟩

end MainClauses.AnabelianReciprocity.Tower.Crowell
