import Gln.AnabelianGeometry.CoveringTowers.Exact.Twist.Homology

set_option autoImplicit false

noncomputable section

namespace MainClauses.AnabelianReciprocity.Tower.Exact.Twist

open Matrix

theorem trace_comp_eq_sub_finrank {K Z W : Type*} [Field K] [AddCommGroup Z] [Module K Z] [AddCommGroup W]
    [Module K W] [FiniteDimensional K Z] [FiniteDimensional K W] {B : Submodule K Z} (r : Z →ₗ[K] W)
    (s : W →ₗ[K] Z) (hr : ∀ z ∈ B, r z = 0) (hs : ∀ z, z - s (r z) ∈ B) {f : Module.End K Z}
    (hf : ∀ z ∈ B, f z = z) :
    LinearMap.trace K W (r ∘ₗ f ∘ₗ s) = LinearMap.trace K Z f - Module.finrank K B := by
  have : LinearMap.IsProj B (f - (f ∘ₗ s) ∘ₗ r) :=
    ⟨fun z => by simpa [← map_sub, hf _ (hs z)] using hs z, fun z hz => by simp [hr z hz, hf z hz]⟩
  rw [← this.trace, map_sub, sub_sub_cancel, LinearMap.trace_comp_comm']

variable {p g n : ℕ} [Fact p.Prime]

section Cocycles

variable {Q : Type} [Group Q] (σ : Q →* Matrix (Fin n) (Fin n) (PadicAlgCl p))

def coboundary : (Fin n → PadicAlgCl p) →ₗ[PadicAlgCl p] Q → Fin n → PadicAlgCl p :=
  .pi fun x => (σ x).mulVecLin - .id

theorem coboundary_apply (v : Fin n → PadicAlgCl p) (x : Q) : coboundary σ v x = σ x *ᵥ v - v := rfl

variable [TopologicalSpace Q]

def cocycles : Submodule (PadicAlgCl p) (Q → Fin n → PadicAlgCl p) where
  carrier := {z | IsCocycle σ z}
  zero_mem' := ⟨continuous_const, by simp⟩
  add_mem' h h' := ⟨h.1.add h'.1, fun x y => by simp only [Pi.add_apply, h.2, h'.2, mulVec_add]; abel⟩
  smul_mem' c _ h := ⟨h.1.const_smul c, fun x y => by simp [h.2, mulVec_smul]⟩

def coboundaries : Submodule (PadicAlgCl p) (cocycles σ) :=
  (LinearMap.range (coboundary σ)).comap (cocycles σ).subtype

variable {σ}

variable [IsTopologicalGroup Q]

theorem range_coboundary_le (hσ : IsOpen (σ.ker : Set Q)) : LinearMap.range (coboundary σ) ≤ cocycles σ := by
  rintro _ ⟨v, rfl⟩
  have := QuotientGroup.discreteTopology hσ
  have : Continuous σ :=
    (continuous_of_discreteTopology (f := QuotientGroup.lift σ.ker σ le_rfl)).comp QuotientGroup.continuous_mk
  exact ⟨(this.matrix_mulVec continuous_const).sub continuous_const,
    fun x y => by simp [coboundary_apply, mulVec_sub]⟩

theorem finrank_coboundaries (hσ : IsOpen (σ.ker : Set Q)) : Module.finrank (PadicAlgCl p) (coboundaries σ) =
    Module.finrank (PadicAlgCl p) (LinearMap.range (coboundary σ)) :=
  (Submodule.comapSubtypeEquivOfLe (range_coboundary_le hσ)).finrank_eq

end Cocycles

section Transfer

variable {E : Type} [Group E] [TopologicalSpace E] {N U : Subgroup E}
  {σ : U →* Matrix (Fin n) (Fin n) (PadicAlgCl p)} (h : IsOpenIn N U) (hσ : N.subgroupOf U ≤ σ.ker)

def restrictCocycle : cocycles σ →ₗ[PadicAlgCl p] Fin n → firstCohomology p N where
  toFun z i := ⟨fun x => z.1 (Subgroup.inclusion h.le x) i,
    (continuous_apply i).comp (z.2.1.comp (continuous_inclusion h.le)), fun x y => by
      simp only [map_mul, z.2.2, show σ (Subgroup.inclusion h.le x) = 1 from hσ x.2, one_mulVec, Pi.add_apply]⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem restrictCocycle_apply (z : cocycles σ) (i : Fin n) (x : N) :
    (restrictCocycle h hσ z i).1 x = z.1 (Subgroup.inclusion h.le x) i := rfl

theorem restrictCocycle_eq_zero (z : cocycles σ) (hz : z ∈ coboundaries σ) : restrictCocycle h hσ z = 0 := by
  obtain ⟨v, hv : _ = z.1⟩ := hz
  ext i x
  simp [restrictCocycle_apply, ← hv, coboundary_apply, show σ (Subgroup.inclusion h.le x) = 1 from hσ x.2]

theorem exists_transfer [IsTopologicalGroup E] [N.Normal] [Fintype (U ⧸ N.subgroupOf U)] :
    ∃ s : (Fin n → firstCohomology p N) →ₗ[PadicAlgCl p] cocycles σ,
      (∀ z, z - s (restrictCocycle h hσ z) ∈ coboundaries σ) ∧
      ∀ f i, restrictCocycle h hσ (s f) i = (N.relIndex U : PadicAlgCl p)⁻¹ •
        ∑ q : U ⧸ N.subgroupOf U, ∑ j, σ q.out⁻¹ i j • firstCohomologyMap p N q.out (f j) := by
  have := QuotientGroup.discreteTopology h.isOpen
  let τ := QuotientGroup.lift _ σ hσ
  have hτ (x : U) : σ x = τ x := rfl
  let m (x : U) (q : U ⧸ N.subgroupOf U) : N :=
    ⟨(q.out * x * (q * x).out⁻¹ : U), by
      rw [← Subgroup.mem_subgroupOf, ← QuotientGroup.eq_one_iff]
      simp [mul_assoc]⟩
  have hm (q : U ⧸ N.subgroupOf U) : Continuous fun x : U => q.out * x * (q * x).out⁻¹ :=
    (continuous_const.mul continuous_id).mul ((continuous_of_discreteTopology
      (f := fun r : U ⧸ N.subgroupOf U => (q * r).out⁻¹)).comp QuotientGroup.continuous_mk)
  have shift (x : U) (F : U ⧸ N.subgroupOf U → Fin n → PadicAlgCl p) :
      ∑ q, τ q⁻¹ *ᵥ F (q * x) = σ x *ᵥ ∑ q, τ q⁻¹ *ᵥ F q := by
    rw [mulVec_sum]
    refine Fintype.sum_equiv (.mulRight (x : U ⧸ N.subgroupOf U)) _ _ fun q => ?_
    rw [hτ, mulVec_mulVec, ← map_mul]
    simp
  let ev (x : N) : (Fin n → firstCohomology p N) →ₗ[PadicAlgCl p] Fin n → PadicAlgCl p :=
    (LinearMap.proj x ∘ₗ (firstCohomology p N).subtype).compLeft _
  let t := LinearMap.pi fun x => ∑ q, (τ q⁻¹).mulVecLin ∘ₗ ev (m x q)
  have ht (f x) : t f x = ∑ q, τ q⁻¹ *ᵥ ev (m x q) f := LinearMap.sum_apply ..
  have hmem (f) : t f ∈ cocycles σ := by
    refine ⟨funext (ht f) ▸ continuous_finsetSum _ fun q _ => continuous_const.matrix_mulVec
      (continuous_pi fun i => (f i).2.1.comp ((hm q).subtype_val.subtype_mk _)), fun x y => ?_⟩
    have hq (q) : ev (m (x * y) q) f = ev (m x q) f + ev (m y (q * x)) f := by
      rw [show m (x * y) q = m x q * m y (q * x) from Subtype.ext (by simp [m, mul_assoc])]
      exact funext fun i => (f i).2.2 _ _
    simp only [ht, hq, mulVec_add, Finset.sum_add_distrib, ← shift]
  refine ⟨(N.relIndex U : PadicAlgCl p)⁻¹ • t.codRestrict _ hmem, fun z => ?_, fun f i => ?_⟩
  · refine ⟨(N.relIndex U : PadicAlgCl p)⁻¹ • ∑ q, τ q⁻¹ *ᵥ z.1 q.out, funext fun x => ?_⟩
    have hq (q) : ev (m x q) (restrictCocycle h hσ z) = z.1 q.out + τ q *ᵥ z.1 x - z.1 (q * x).out := by
      have := z.2.2 (q.out * x * (q * x).out⁻¹) (q * x).out
      rw [show σ (q.out * x * (q * x).out⁻¹) = 1 from hσ (m x q).2, inv_mul_cancel_right, z.2.2, hτ,
        QuotientGroup.out_eq', one_mulVec] at this
      exact eq_sub_of_add_eq this.symm
    have hi : (N.relIndex U : PadicAlgCl p)⁻¹ • ∑ _ : U ⧸ N.subgroupOf U, z.1 x = z.1 x := by
      rw [Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card,
        ← Nat.cast_smul_eq_nsmul (PadicAlgCl p)]
      exact inv_smul_smul₀ (Nat.cast_ne_zero.2 Subgroup.index_ne_zero_of_finite) _
    change _ = z.1 x - (N.relIndex U : PadicAlgCl p)⁻¹ • t _ x
    simp only [ht, hq, coboundary_apply, mulVec_smul, ← shift, mulVec_sub, mulVec_add, mulVec_mulVec,
      ← τ.map_mul, inv_mul_cancel, τ.map_one, one_mulVec, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      smul_sub, smul_add, hi]
    abel
  ext x
  have hx : (Subgroup.inclusion h.le x : U ⧸ N.subgroupOf U) = 1 := (QuotientGroup.eq_one_iff _).2 x.2
  have hq (q) : m (Subgroup.inclusion h.le x) q = MulAut.conjNormal q.out.1 x := Subtype.ext (by simp [m, hx])
  simp [restrictCocycle_apply, ht, hq, hτ, ev, mulVec, dotProduct, firstCohomologyMap_apply]

end Transfer

variable {G : ProfiniteGrp.{0}} {Φ : Extension (SurfaceGroup p g) G}
  (θ : Φ.kernel →* Matrix (Fin n) (Fin n) (PadicAlgCl p))

theorem fixer_contragredient : fixer (contragredient θ) = fixer θ := by
  ext c
  refine (Equiv.inv _).forall_congr fun x => transpose_inj.trans ?_
  rw [← map_inv]
  rfl

def cocycleMap (c : fixer θ) : Module.End (PadicAlgCl p) (cocycles (contragredient θ)) :=
  (LinearMap.funLeft _ _ (MulAut.conjNormal c.1)).restrict fun _ h =>
    ⟨h.1.comp (Continuous.subtype_mk (by fun_prop : Continuous fun x : Φ.kernel => c.1 * x * c.1⁻¹) _),
      fun x y => by simp only [LinearMap.funLeft_apply, map_mul, h.2, (fixer_contragredient θ).ge c.2 x]⟩

theorem cocycleMap_apply (c : fixer θ) (z : cocycles (contragredient θ)) (x : Φ.kernel) :
    (cocycleMap θ c z).1 x = z.1 (MulAut.conjNormal c.1 x) := rfl

variable {θ}

theorem cocycleMap_of_mem (c : fixer θ) (z : cocycles (contragredient θ))
    (hz : z ∈ coboundaries (contragredient θ)) : cocycleMap θ c z = z := by
  obtain ⟨v, hv : _ = z.1⟩ := hz
  ext x : 2
  rw [cocycleMap_apply, ← hv, coboundary_apply, (fixer_contragredient θ).ge c.2 x, coboundary_apply]

theorem finiteDimensional_cocycles (hθ : IsOpen (θ.ker : Set Φ.kernel)) :
    FiniteDimensional (PadicAlgCl p) (cocycles θ) := by
  have hN := (IsOpenIn.map_subtype hθ).normalCore
  have := Subgroup.fintypeOfIndexNeZero (hN.relIndex_ne_zero Φ.isClosed_kernel)
  have := hN.isTopologicallyFG Φ.isClosed_kernel
  have : Module.Finite (PadicAlgCl p) (coboundaries θ) :=
    .equiv (Submodule.comapSubtypeEquivOfLe (range_coboundary_le hθ)).symm
  obtain ⟨s, hs, -⟩ := exists_transfer hN (σ := θ) fun _ hx =>
    (Subgroup.mem_map_iff_mem Φ.kernel.subtype_injective).1 (Subgroup.normalCore_le _ hx)
  exact Module.Finite.of_surjective ((coboundaries θ).subtype.coprod s)
    fun z => ⟨(⟨_, hs z⟩, _), sub_add_cancel _ _⟩

theorem memberTrace_eq_trace_cocycleMap (hθ : IsOpen (θ.ker : Set Φ.kernel)) (c : fixer θ) :
    memberTrace (homologyTrace p) θ 1 c = LinearMap.trace _ _ (cocycleMap θ c) -
      Module.finrank (PadicAlgCl p) (LinearMap.range (coboundary (contragredient θ))) := by
  obtain ⟨N, _, hN, hσ, hV⟩ : ∃ N : Subgroup Φ.group, N.Normal ∧ IsOpenIn N Φ.kernel ∧
      N.subgroupOf Φ.kernel ≤ θ.ker ∧ (θ.ker.map Φ.kernel.subtype).normalCore = N :=
    ⟨_, inferInstance, (IsOpenIn.map_subtype hθ).normalCore, fun _ hx =>
      (Subgroup.mem_map_iff_mem Φ.kernel.subtype_injective).1 (Subgroup.normalCore_le _ hx), rfl⟩
  rw [← ker_contragredient] at hθ hσ
  have := Subgroup.fintypeOfIndexNeZero (hN.relIndex_ne_zero Φ.isClosed_kernel)
  have := hN.isTopologicallyFG Φ.isClosed_kernel
  have := finiteDimensional_cocycles hθ
  obtain ⟨s, hs, hs'⟩ := exists_transfer hN hσ
  have hc (z i) : restrictCocycle hN hσ (cocycleMap θ c z) i =
      firstCohomologyMap p N c (restrictCocycle hN hσ z i) := rfl
  let ι := LinearMap.single (PadicAlgCl p) fun _ : Fin n => firstCohomology p N
  have hT (T : Module.End (PadicAlgCl p) (Fin n → firstCohomology p N)) : LinearMap.trace _ _ T =
      ∑ i, LinearMap.trace _ _ ((LinearMap.proj i ∘ₗ T) ∘ₗ ι i) := by
    simp only [LinearMap.trace_comp_comm' (ι _), ← map_sum]
    exact congrArg _ (LinearMap.ext fun f => by simp [ι, Finset.univ_sum_single])
  have hi (i) : (LinearMap.proj i ∘ₗ restrictCocycle hN hσ ∘ₗ cocycleMap θ c ∘ₗ s) ∘ₗ ι i =
      (N.relIndex Φ.kernel : PadicAlgCl p)⁻¹ • ∑ q : Φ.kernel ⧸ N.subgroupOf Φ.kernel,
        θ q.out i i • firstCohomologyMap p N (q.out * c) := by
    have hx (x j) : contragredient θ x⁻¹ i j = θ x j i := congr(θ $(inv_inv x) j i)
    ext1 f
    simp [ι, hc, hs', hx, firstCohomologyMap_mul, Pi.single_apply, apply_ite (firstCohomologyMap p N _)]
  rw [← finrank_coboundaries hθ, ← trace_comp_eq_sub_finrank _ s (restrictCocycle_eq_zero hN hσ) hs
    (cocycleMap_of_mem c), hT, memberTrace, hV, pairing, finsum_eq_sum_of_fintype]
  simp only [hi, map_smul, map_sum, smul_eq_mul, ← Finset.mul_sum, mul_one, homologyTrace_eq, trace, diag,
    Finset.sum_mul]
  rw [Finset.sum_comm]

end MainClauses.AnabelianReciprocity.Tower.Exact.Twist
