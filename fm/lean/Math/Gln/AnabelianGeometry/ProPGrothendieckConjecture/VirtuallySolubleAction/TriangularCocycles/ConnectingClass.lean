import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.TriangularCocycles.SubsetInduction
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.TriangularCocycles.CosetMean

noncomputable section
namespace ProPGrothendieck.VirtuallySolubleAction
open ProPGrothendieck.IR Matrix Filter
open scoped Classical
variable {p : ℕ} [Fact p.Prime]
theorem transfer_natural_mod_coboundaries {U O : Type} [Group U] [TopologicalSpace U] [IsTopologicalGroup U] [CompactSpace U] [Group O] [TopologicalSpace O] {j : O →* U} (oj : Topology.IsOpenEmbedding j) : ∃ (K : Type) (_ : Fintype K) (q : K → U) (r : U → O) (c : ℂ_[p]),
    ∀ (S : Type) [Fintype S] (ρ : U → Matrix S S ℂ_[p]), IsContinuousMatrixAction ρ → ∃ τ : (O → S → ℂ_[p]) →ₗ[ℂ_[p]] U → S → ℂ_[p], (∀ b x, τ b x = c • ∑ k, ρ (q k) *ᵥ (b (r ((q k)⁻¹ * x)) - b (r (q k)⁻¹))) ∧ (∀ b ∈ MatrixCocycles₃ ρ, τ (b ∘ j) - b ∈ MatrixCoboundaries₂ ρ) ∧ ∀ b ∈ MatrixCocycles₃ (ρ ∘ j), τ b ∈ MatrixCocycles₃ ρ ∧
    (∀ (k : U ≃* U) (k' : O → O), Continuous k → j ∘ k' = k ∘ j → ρ ∘ k = ρ → τ (b ∘ k') - τ b ∘ k ∈ MatrixCoboundaries₂ ρ) ∧ ∀ o (ψ : Pt p U), ∀ c ∈ ContinuousTwistedCocycles ψ, (∀ x, ρ x o = Pi.single o (ψ x)) → (b · o) = c ∘ j → (τ b · o) - c ∈ TwistedCoboundaries ψ := by
  have o : IsOpen (j.range : Set U) := oj.isOpen_range
  have := j.range.quotient_finite_of_isOpen o
  have := Fintype.ofFinite (U ⧸ j.range)
  have := QuotientGroup.discreteTopology o
  choose r hr using fun x : U => show ∃ y, j y = x * ((x⁻¹ : U) : U ⧸ j.range).out by
    obtain ⟨⟨_, y, rfl⟩, m⟩ := QuotientGroup.mk_out_eq_mul j.range x⁻¹
    exact ⟨y, by rw [m, mul_inv_cancel_left]⟩
  have cr : Continuous r := oj.isInducing.continuous_iff.2 ((continuous_id.mul (continuous_of_discreteTopology.comp (QuotientGroup.continuous_mk.comp continuous_inv))).congr fun x => (hr x).symm)
  have mr y x : r (j y * x) = y * r x := oj.injective (by rw [map_mul, hr, hr, _root_.mul_inv_rev, QuotientGroup.mk_mul_of_mem _ (j.range.inv_mem ⟨y, rfl⟩), mul_assoc])
  refine ⟨U ⧸ j.range, inferInstance, Quotient.out, r, (Fintype.card (U ⧸ j.range) : ℂ_[p])⁻¹, fun S _ ρ ⟨cρ, r1, rm⟩ => ?_⟩
  let σ : U →* Module.End ℂ_[p] (S → ℂ_[p]) := ⟨⟨fun x => (ρ x).mulVecLin, by rw [r1, mulVecLin_one]; rfl⟩, fun x y => (congrArg mulVecLin (rm x y)).trans (mulVecLin_mul _ _)⟩
  have hσ x a : σ x a = ρ x *ᵥ a := rfl
  have bo {β : U → S → ℂ_[p]} (h : ∀ y x, β (j y * x) = ρ (j y) *ᵥ β x) : crT j.range σ β ∈ MatrixCoboundaries₂ ρ := mem_matrixCoboundaries_iff₂.2 (cosetMean_eq_coboundary (by rintro _ ⟨y, rfl⟩; exact h y))
  refine ⟨(crT j.range σ).comp (LinearMap.funLeft _ _ r), fun b => cosetMean_apply _ σ (b ∘ r), fun b m => ?_, fun b m => ?_⟩
  · have := bo (β := b ∘ j ∘ r - b) fun y x => by simp [mr, (continuous_and_cocycle_of_mem_Zr m).2, mulVec_sub]
    rwa [map_sub, cosetMean_eq_self_of_cocycle (β := b) (continuous_and_cocycle_of_mem_Zr m).2] at this
  obtain ⟨cb, hb⟩ := continuous_and_cocycle_of_mem_Zr m
  have P : ∀ u ∈ j.range, ∃ a, ∀ x, (b ∘ r) (u * x) = a + σ u ((b ∘ r) x) := by
    rintro _ ⟨y, rfl⟩
    exact ⟨b y, fun x => (congrArg b (mr y x)).trans (hb _ _)⟩
  refine ⟨Submodule.subset_span ⟨Continuous.congr ?_ fun x => (cosetMean_apply _ σ (b ∘ r) x).symm, cosetMean_mul P⟩, fun k k' _ e f => ?_, fun i ψ c zc d e => ?_⟩
  · refine Continuous.fun_const_smul (continuous_finsetSum _ fun q _ => ?_) _
    exact (continuous_const (y := ρ q.out)).matrix_mulVec (((cb.comp cr).comp (continuous_const_mul _)).sub continuous_const)
  · replace e y : k (j y) = j (k' y) := (congrFun e y).symm
    replace f x : ρ (k x) = ρ x := congrFun f x
    have km y z : k' (y * z) = k' y * k' z := oj.injective (by simp [← e])
    have f' y : ρ (j (k' y)) = ρ (j y) := by rw [← e, f]
    have := bo (β := b ∘ k' ∘ r - (b ∘ r) ∘ k) fun y x => by simp [mr, hb, km, e, f', mulVec_sub]
    rwa [map_sub, ← cosetMean_comp_mulEquiv P k (by rintro _ ⟨y, rfl⟩; exact ⟨_, (e y).symm⟩) fun x => congrArg mulVecLin (f x)] at this
  · let ω : U →* Module.End ℂ_[p] ℂ_[p] := (Algebra.lmul ℂ_[p] ℂ_[p]).toMonoidHom.comp ψ
    have hω x a : ω x a = ψ x * a := rfl
    have hc := (continuous_and_cocycle_of_mem_Zc₂ zc).2
    obtain ⟨a, k⟩ := cosetMean_eq_coboundary (H := j.range) (ρ := ω) (β := c ∘ j ∘ r - c) (by rintro _ ⟨y, rfl⟩ x; simp [mr, hc, hω, mul_sub])
    rw [map_sub, cosetMean_eq_self_of_cocycle (ρ := ω) hc] at k
    refine Submodule.mem_span_singleton.2 ⟨a, funext fun x => ?_⟩
    have : crT j.range σ (b ∘ r) x i = crT j.range ω (c ∘ j ∘ r) x := by
      simp [cosetMean_apply, hσ, hω, Finset.sum_apply, mulVec, d, mul_sub, show ∀ y, b y i = c (j y) from congrFun e]
    exact (by rw [hω, Pi.smul_apply, smul_eq_mul]; ring : _ = ω x a - a).trans ((k x).symm.trans (congrArg (· - c x) this.symm))
open Submodule Module Finset
theorem nq_map_ringHom {B C U S : Type} [CommRing B] [CommRing C] [Fintype S] (ρ : U → Matrix S S B) (y : U) (e : B →+* C) (b x T) : nq (fun x => (ρ x).map e) y (fun x => e ∘ b x) x T = e (nq ρ y b x T) := by
  have q : ∀ x, (ρ x).map e - 1 = e.mapMatrix (ρ x - 1) := fun x => by rw [map_sub, map_one]; rfl
  show ((ρ y).map e - 1).det * _ - ((((ρ x).map e - 1) * ((ρ y).map e - 1).adjugate) *ᵥ _) T = e (_ * _ - (_ *ᵥ _) T)
  rw [q, q, ← RingHom.map_adjugate, ← RingHom.map_det, ← map_mul, map_sub e, map_mul e, RingHom.map_mulVec]; rfl
section
variable {A P U S J : Type} [CommRing A] [TopologicalSpace A] [Group U] [TopologicalSpace U] {ev : P → A →+* ℂ_[p]} [Fintype S] [Fintype J] {r : S → ℕ} [IsTopologicalRing A] [T2Space A] [IsDomain A] [IsNoetherianRing A]
theorem TriangularFamily₂.bd {ρ : U → Matrix S S A} {θ : S → U →* A} {x : J → U} (t : TriangularFamily₂ ev ρ r θ x) {b} (z : b ∈ MatrixCocycles₃ ρ) (h : ∀ f ≠ 0, ∃ Ψ, ev Ψ f ≠ 0 ∧ (ev Ψ ∘ b ·) ∈ MatrixCoboundaries₂ (pv (ev Ψ) ρ)) : b ∈ MatrixCoboundaries₂ ρ := by
  obtain ⟨j⟩ := Fintype.card_pos_iff.1 (show 0 < Fintype.card J by have := t.cd; omega)
  exact t.sa (t.dt j) z (det_smul_mem_matrixCoboundaries ρ (x j) (funext₂ fun y T => by_contra fun n => (h _ n).elim fun Ψ o => o.1 ((nq_map_ringHom ..).symm.trans (congrFun₂ (nq_eq_zero_of_mem_matrixCoboundaries _ _ o.2) y T))))
end
theorem empty_notMem_Ioc_empty {I : Type} {S : Finset I} : ∅ ∉ Ioc ∅ S := by simp
theorem Icc_subset_Ioc_empty {I : Type} {S : Finset I} : ∀ J ∈ Ioc ∅ S, ∀ T ∈ Ioc ∅ S, Icc J T ⊆ Ioc ∅ S := fun _ a _ b _ c => mem_Ioc.2 ⟨(mem_Ioc.1 a).1.trans_le (mem_Icc.1 c).1, (mem_Icc.1 c).2.trans (mem_Ioc.1 b).2⟩
section
variable {A U I : Type} [CommRing A] {χ g : I → U → A} {S T : Finset I} {i : I}
def dd (g : I → U → A) (S : Finset I) (d : A) (b : ∀ i, U → Icc {i} S → A) : U → Ioc ∅ S → A := ∑ i ∈ S, tr _ _ ∘ b i - d • fun x (T : Ioc ∅ S) => ∏ i ∈ T.1, g i x
theorem tr_x (x a) : tr _ _ (mt χ g (Icc {i} S) x *ᵥ a) = mt χ g (Ioc ∅ S) x *ᵥ tr _ _ a := truncation_mulVec_comm (fun _ u _ v w => .inl (iff_of_true (mem_Icc.2 ⟨(mem_Icc.1 v).1.trans w, (mem_Ioc.1 u).2⟩)
  (mem_Ioc.2 ⟨(empty_ssubset_singleton).trans_le (mem_Icc.1 v).1, (mem_Icc.1 v).2⟩))) x a
theorem tr_c (h : T ⊆ S) (x a) : tr _ _ (mt χ g (Icc {i} S) x *ᵥ a) = mt χ g (Icc {i} T) x *ᵥ tr _ _ a := truncation_mulVec_comm (fun _ u _ v w => .inl (iff_of_true (Icc_subset_Icc_right h u) (mem_Icc.2 ⟨(mem_Icc.1 v).1, w.trans (mem_Icc.1 u).2⟩))) x a
theorem tr_o (h : T ⊆ S) (x a) : tr _ _ (mt χ g (Ioc ∅ S) x *ᵥ a) = mt χ g (Ioc ∅ T) x *ᵥ tr _ _ a := truncation_mulVec_comm (fun _ u _ v w => .inl (iff_of_true (Ioc_subset_Ioc_right h u) (mem_Ioc.2 ⟨(mem_Ioc.1 v).1, w.trans (mem_Ioc.1 u).2⟩))) x a
theorem truncation_comp_connectingCocycle (h : T ⊆ S) (d b) : tr _ _ ∘ dd g S d b = dd g T d fun i => tr _ _ ∘ b i := funext₂ fun x K => by
  have k := (mem_Ioc.1 K.2).2
  simp only [dd, Function.comp, tr_a, dif_pos (Ioc_subset_Ioc_right h K.2), Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, sub_left_inj]
  exact (sum_subset_zero_on_sdiff h (fun i u => dif_neg fun v : K.1 ∈ Icc {i} S => (mem_sdiff.1 u).2 (k (singleton_subset_iff.1 (mem_Icc.1 v).1))) fun i _ => by
    split_ifs with u v w; exacts [rfl, rfl, (u (mem_Icc.2 ⟨(mem_Icc.1 w).1, k⟩)).elim, rfl]).symm
theorem map_connectingCocycle {C : Type} [CommRing C] (e : A →+* C) (d b) : (e ∘ dd g S d b ·) = dd (e ∘ g ·) S (e d) fun i x => e ∘ b i x := funext₂ fun x K => by simp [dd, tr_a, apply_dite e]
theorem dd_sub_mem_matrixCoboundaries {d b b'} (h : ∀ i, b i - b' i ∈ MatrixCoboundaries₂ (mt χ g (Icc {i} S))) : dd g S d b - dd g S d b' ∈ MatrixCoboundaries₂ (mt χ g _) := by
  rw [dd, dd, sub_sub_sub_cancel_right, ← sum_sub_distrib]
  exact sum_mem fun i _ => by convert linearMap_comp_mem_matrixCoboundaries _ tr_x (h i) using 1; ext; simp
variable [Group U] [TopologicalSpace U] [TopologicalSpace A] [IsTopologicalRing A] {χ : I → U →* A}
theorem connectingCocycle_mem_matrixCocycles (z : ∀ i, g i ∈ ContinuousTwistedCocycles (χ i)) (d) {b} (h : ∀ i, b i ∈ MatrixCocycles₃ (mt (χ ·) g (Icc {i} S))) : dd g S d b ∈ MatrixCocycles₃ (mt (χ ·) g _) := sub_mem (sum_mem fun i _ => linearMap_comp_mem_matrixCocycles _ tr_x (h i)) (smul_mem _ _ (mem_matrixCocycles_iff.2
  ⟨continuous_pi fun T => continuous_finsetProd _ fun i _ => (mem_continuousTwistedCocycles_iff₂.1 (z i)).1, fun x y => funext fun T => by
    have := prod_cocycles_mul_eq_sum_Icc z x y (empty_subset T.1)
    rw [← add_sum_Ioc_eq_sum_Icc (empty_subset T.1)] at this
    simp only [prod_empty, sdiff_empty, one_mul, mul_one] at this
    rw [this, Pi.add_apply, mulVec, dotProduct]; simp only [mt, of_apply]
    rw [sum_coe_sort (Ioc ∅ S) fun K => (if K ⊆ T.1 then (∏ i ∈ K, χ i x) * ∏ i ∈ T.1 \ K, g i x else 0) * ∏ i ∈ K, g i y]
    exact congrArg _ (sum_subset_zero_on_sdiff (Ioc_subset_Ioc_right (mem_Ioc.1 T.2).2) (fun K u => by rw [if_neg fun v => (mem_sdiff.1 u).2 (mem_Ioc.2 ⟨(mem_Ioc.1 (mem_sdiff.1 u).1).1, v⟩), zero_mul]) fun K u => by rw [if_pos (mem_Ioc.1 u).2])⟩))
theorem isInvariantSectionGraph_map_truncation {N Y} {M : Submodule A (U → Icc ({i} : Finset I) S → A)} (h : T ⊆ S) (o : ({i} : Finset I) ∈ Icc {i} T) (o' : ({i} : Finset I) ∈ Icc {i} S) (m : IsInvariantSectionGraph (mt (χ ·) g (Icc {i} S)) N ⟨{i}, o'⟩ Y M) : IsInvariantSectionGraph (mt (χ ·) g (Icc {i} T)) N ⟨{i}, o⟩ Y (M.map ((tr _ _).compLeft U)) := by
  have q : ∀ b : U → Icc ({i} : Finset I) S → A, ((tr _ (Icc ({i} : Finset I) T)).compLeft U b · ⟨{i}, o⟩) = (b · ⟨{i}, o'⟩) := fun b => funext fun x => show tr _ (Icc ({i} : Finset I) T) (b x) ⟨{i}, o⟩ = _ by rw [tr_a, dif_pos o']
  refine ⟨fun b u => (mem_matrixCoboundaries_iff.1 u).elim fun a e => ⟨fun x => _ *ᵥ tr _ _ a - tr _ _ a, m.1 (mem_matrixCoboundaries_iff.2 ⟨tr _ _ a, fun _ => rfl⟩), funext fun x => (by
    rw [LinearMap.compLeft_apply, Function.comp, map_sub, tr_c h, e, show tr _ _ (tr _ (Icc ({i} : Finset I) S) a) = a from funext fun K => by simp [tr_a, Icc_subset_Icc_right h K.2, -mem_Icc]])⟩, by rintro _ ⟨b, u, rfl⟩; exact linearMap_comp_mem_matrixCocycles (tr _ _) (tr_c h) (m.2.1 u),
    fun c => (m.2.2.1 c).trans ⟨fun ⟨b, u, e⟩ => ⟨_, mem_map_of_mem u, (q b).trans e⟩, by rintro ⟨_, ⟨b, u, rfl⟩, e⟩; exact ⟨b, u, (q b).symm.trans e⟩⟩, ?_⟩
  rintro _ ⟨b, u, rfl⟩
  exact ⟨fun e => linearMap_comp_mem_matrixCoboundaries (tr _ _) (tr_c h) ((m.2.2.2 b u).1 ((q b).symm.trans e)), fun k v => ⟨b ∘ k, (m.2.2.2 b u).2 k v, rfl⟩⟩
end
end ProPGrothendieck.VirtuallySolubleAction
