import Gln.AnabelianGeometry.CoveringTowers.Crowell.Fibre
import Gln.AnabelianGeometry.CoveringTowers.Crowell.Intertwiner
import Gln.AnabelianGeometry.CoveringTowers.Crowell.Topology
import Gln.AnabelianGeometry.CoveringTowers.Crowell.Transport

set_option autoImplicit false

noncomputable section

namespace MainClauses.AnabelianReciprocity.Tower.Crowell

open Matrix

variable {p : ℕ} [Fact p.Prime] {T T' : Type} [CommGroup T] [TopologicalSpace T] [CommGroup T']
  [TopologicalSpace T'] {K : Crowell p T} {K' : Crowell p T'}

theorem exists_notMem_of_forall {R M : Type} [CommRing R] [AddCommGroup M] [Module R M]
    [Module.Finite R M] {N : Submodule R M} {q : Ideal R} [hq : q.IsPrime] {a : R} (ha : a ∈ q)
    (h : ∀ v : M, ∃ s ∉ q, ∃ w, s • v + a • w ∈ N) : ∃ s ∉ q, ∀ v : M, s • v ∈ N := by
  have : (⟨q, hq⟩ : PrimeSpectrum R) ∉ Module.support R ((M ⧸ N) ⧸ q • (⊤ : Submodule R (M ⧸ N))) := by
    rw [Module.notMem_support_iff', (Submodule.mkQ_surjective _).forall, N.mkQ_surjective.forall]
    intro v
    obtain ⟨s, hs, w, hw⟩ := h v
    have e : s • N.mkQ v = -(a • N.mkQ w) :=
      eq_neg_of_add_eq_zero_left ((Submodule.Quotient.mk_eq_zero N).2 hw)
    refine ⟨s, hs, ?_⟩
    rw [← map_smul, e]
    exact (Submodule.Quotient.mk_eq_zero _).2 (neg_mem (Submodule.smul_mem_smul ha trivial))
  rw [Module.support_quotient, Set.mem_inter_iff, Module.mem_support_iff_of_finite] at this
  obtain ⟨s, hs, hsq⟩ := Set.not_subset.1 fun h => this ⟨h, subset_rfl (a := (q : Set R))⟩
  exact ⟨s, hsq, fun v => (Submodule.Quotient.mk_eq_zero N).1 (Module.mem_annihilator.1 hs (N.mkQ v))⟩

namespace IsGood

section Sets

variable {S : Set (Module.End (Iwasawa p T) K.module)} (hS : K.IsGood S)
include hS

theorem exists_notMem {q : Ideal (Iwasawa p T)} (hq : q.IsPrime) (hp : (p : Iwasawa p T) ∈ q)
    (hh : q.height ≤ 4) :
    ∃ s ∉ q, ∀ f : Module.End (Iwasawa p T) K.module, s • f ∈ Submodule.span (Iwasawa p T) S := by
  have := K.isFree
  refine exists_notMem_of_forall hp fun f => ?_
  obtain ⟨s, hs, g, hg⟩ := hS q hq hp hh 0 f
  simp only [pow_zero, pow_one] at hg
  refine ⟨s, hs, g, ?_⟩
  rw [Nat.cast_smul_eq_nsmul]
  refine (AddSubgroup.closure_le (Submodule.span (Iwasawa p T) S).toAddSubgroup).2 ?_ hg
  rintro _ ⟨a, y, hy, rfl⟩
  exact Submodule.smul_mem _ a (Submodule.subset_span hy)

theorem exists_not_dvd {a : Iwasawa p T} (ha : ¬ IsUnit a) :
    ∃ s, ¬ a ∣ s ∧ ∀ f : Module.End (Iwasawa p T) K.module, s • f ∈ Submodule.span (Iwasawa p T) S := by
  classical
  have := K.isFree
  obtain ⟨q, hq, -⟩ := Ideal.exists_minimalPrimes_le (J := IsLocalRing.maximalIdeal _)
    (I := .span (({a, (p : Iwasawa p T)} : Finset _) : Set (Iwasawa p T)))
    (by rw [Finset.coe_pair, Ideal.span_le]; exact Set.pair_subset ha (Iwasawa.p_mem_maximalIdeal p T))
  obtain ⟨s, hs, h⟩ := hS.exists_notMem hq.1.1 (hq.1.2 (Ideal.subset_span (by simp)))
    ((Ideal.height_le_card_of_mem_minimalPrimes_span_finset hq).trans
      (by exact_mod_cast Finset.card_le_two.trans (by norm_num)))
  exact ⟨s, fun hd => hs (q.mem_of_dvd hd (hq.1.2 (Ideal.subset_span (by simp)))), h⟩

theorem exists_ne_zero : ∃ s : Iwasawa p T, s ≠ 0 ∧
    ∀ f : Module.End (Iwasawa p T) K.module, s • f ∈ Submodule.span (Iwasawa p T) S := by
  simpa only [zero_dvd_iff] using hS.exists_not_dvd not_isUnit_zero

theorem linearMap_ext {V : Type*} [AddCommGroup V] [Module (Iwasawa p T) V]
    [Module.IsTorsionFree (Iwasawa p T) V] (u w : Module.End (Iwasawa p T) K.module →ₗ[Iwasawa p T] V)
    (h : ∀ x ∈ S, u x = w x) (x : Module.End (Iwasawa p T) K.module) : u x = w x := by
  have := K.isFree
  obtain ⟨s, hs, hspan⟩ := hS.exists_ne_zero
  exact smul_right_injective V hs (by simpa only [map_smul] using LinearMap.eqOn_span h (hspan x))

theorem span_matrix {L : Type*} [Field L] {φ : Iwasawa p T →+* L} (hφ : Function.Injective φ)
    (F : K.Fibre φ) : Submodule.span L (F.matrix '' S) = ⊤ := by
  obtain ⟨s, hs, h⟩ := hS.exists_ne_zero
  rw [eq_top_iff, ← F.span_matrix, Submodule.span_le]
  rintro _ ⟨f, rfl⟩
  rw [SetLike.mem_coe, ← Submodule.smul_mem_iff _ ((map_ne_zero_iff φ hφ).2 hs), ← F.matrix_smul]
  exact Submodule.image_span_subset_span (σ₁₂ := φ) ⟨⟨F.matrix, map_add _⟩, F.matrix_smul⟩ S ⟨_, h f, rfl⟩

theorem exists_det_ne_zero : ∃ x : Fin (K.rank - 2) × Fin (K.rank - 2) → Module.End (Iwasawa p T) K.module,
    (∀ i, x i ∈ S) ∧ (Matrix.of fun i k => K.trace (x i * x k)).det ≠ 0 := by
  have := K.isFree
  have hφ := IsFractionRing.injective (Iwasawa p T) (FractionRing (Iwasawa p T))
  obtain ⟨F⟩ := K.nonempty_fibre_of_injective hφ
  obtain ⟨x, hx⟩ := (Burnside.span_eq_top_iff_discriminant_ne_zero fun x : S => F.matrix x).1
    (by rw [← Set.image_eq_range]; exact hS.span_matrix hφ F)
  refine ⟨fun i => x i, fun i => (x i).2, (map_ne_zero_iff _ hφ).1 ?_⟩
  simp only [Burnside.discriminant, ← map_mul, F.trace_matrix] at hx
  rwa [RingHom.map_det]

theorem eq_of_trace_mul {f g : Module.End (Iwasawa p T) K.module}
    (h : ∀ x ∈ S, K.trace (f * x) = K.trace (g * x)) : f = g := by
  refine sub_eq_zero.1 (K.eq_zero_of_trace_mul fun x => ?_)
  rw [sub_mul, map_sub, sub_eq_zero]
  exact hS.linearMap_ext (K.trace ∘ₗ .mulLeft _ f) (K.trace ∘ₗ .mulLeft _ g) h x

theorem exists_eq_smul {f : Module.End (Iwasawa p T) K.module} (h : ∀ x ∈ S, ∀ v, f (x v) = x (f v)) :
    ∃ a : Iwasawa p T, ∀ v, f v = a • v := by
  have := K.isFree
  obtain ⟨v, hv⟩ := _root_.exists_ne (0 : K.module)
  obtain ⟨l, hl⟩ : ∃ l : Module.Dual (Iwasawa p T) K.module, l v ≠ 0 := by
    contrapose! hv
    simpa using K.exists_eq_smul_of_dvd (a := 0) fun l => (hv l).symm.dvd
  have key (w : K.module) : l v • f w = l (f v) • w := by
    simpa using hS.linearMap_ext (f ∘ₗ LinearMap.applyₗ v) (LinearMap.applyₗ (f v))
      (fun x hx => h x hx v) (l.smulRight w)
  have hdet := congrArg K.det (LinearMap.ext key : l v • f = l (f v) • 1)
  rw [det_smul, det_smul, map_one, mul_one] at hdet
  obtain ⟨a, ha⟩ := (IsIntegrallyClosed.pow_dvd_pow_iff (by have := K.four_le; omega)).1 (Dvd.intro _ hdet)
  exact ⟨a, fun w => smul_right_injective _ hl (by simp only [key, ha, mul_smul])⟩

theorem exists_eq_smul_of_isSemilinear {j : T →ₜ* T'} (hj : Function.Bijective j)
    {f g : K.module → K'.module} (hf : IsSemilinear j f) (hb : Function.Bijective f) (hg : IsSemilinear j g)
    (h : ∀ x ∈ S, ∃ y : K'.module → K'.module, ∀ v, f (x v) = y (f v) ∧ g (x v) = y (g v)) :
    ∃ a : Iwasawa p T', ∀ v, g v = a • f v := by
  obtain ⟨e, rfl⟩ := K.exists_continuousMulEquiv K' hj
  obtain ⟨f, rfl⟩ : ∃ g : K.module ≃ₗ[ℤ_[p]] K'.module, ⇑g = f := ⟨.ofBijective hf.toLinearMap hb, rfl⟩
  obtain ⟨u, hu⟩ := (hf.symm.comp hg).exists_linearMap e.symm_apply_apply
  have hfu (v) : f (u v) = g v := by simp [hu]
  obtain ⟨a, ha⟩ := hS.exists_eq_smul (f := u) fun x hx v => f.injective <| by
    obtain ⟨y, hy⟩ := h x hx
    rw [hfu, (hy _).2, (hy _).1, hfu]
  exact ⟨_, fun v => by rw [← hfu, ha, hf.map_smul]⟩

theorem continuous_of_trace_mul {X : Type*} [TopologicalSpace X] {f : X → Module.End (Iwasawa p T) K.module}
    (h : ∀ y ∈ S, Continuous fun x => K.trace (f x * y)) (v : K.module) : Continuous fun x => f x v := by
  obtain ⟨_, _, _⟩ := have := K.isFree; IsFree.profinite p T
  obtain ⟨s, hs, hspan⟩ := hS.exists_ne_zero
  refine continuous_of_dual hs fun l => ?_
  obtain ⟨n, a, y, hy⟩ := Submodule.mem_span_set'.1 (hspan (l.smulRight v))
  refine (continuous_finsetSum .univ fun i _ => (h _ (y i).2).const_mul (a i)).congr fun x => ?_
  have e : f x * l.smulRight v = l.smulRight (f x v) := LinearMap.ext fun _ => by simp
  simpa [Finset.mul_sum, e, trace_smulRight] using congrArg (fun y => K.trace (f x * y)) hy

end Sets

variable {C : Type*} [Monoid C] {r : C →* Module.End (Iwasawa p T) K.module} (hr : K.IsGood (Set.range r))
include hr

theorem continuous_of_trace [TopologicalSpace C] [ContinuousMul C] (h : Continuous fun c => K.trace (r c))
    (v : K.module) : Continuous fun c => r c v :=
  hr.continuous_of_trace_mul (Set.forall_mem_range.2 fun c =>
    (h.comp (continuous_mul_const c)).congr fun _ => by simp) v

theorem exists_linearEquiv {K' : Crowell p T} (r' : C →* Module.End (Iwasawa p T) K'.module)
    (h : ∀ c, K'.trace (r' c) = K.trace (r c)) :
    ∃ f : K.module ≃ₗ[Iwasawa p T] K'.module, ∀ c v, f (r c v) = r' c (f v) :=
  have := K.isFree
  Intertwiner.exists_linearEquiv (fun _ => hr.exists_not_dvd)
    (by rw [finrank_module, finrank_module, K.rank_eq K'])
    fun c => ⟨_, K.hasTrace_trace _, K'.hasTrace_iff.2 (h c)⟩

theorem exists_semilinearEquiv {j : T →ₜ* T'} (hj : Function.Bijective j)
    (r' : C →* Module.End (Iwasawa p T') K'.module)
    (h : ∀ c, K'.trace (r' c) = Iwasawa.map p j (K.trace (r c))) :
    ∃ f : K.module ≃ₗ[ℤ_[p]] K'.module, IsSemilinear j f ∧ ∀ c v, f (r c v) = r' c (f v) := by
  obtain ⟨e, rfl⟩ := K.exists_continuousMulEquiv K' hj
  obtain ⟨f, hf⟩ := K.exists_mapEquiv e
  let r₁ := (hf.conj hj f.bijective).toMonoidHom.comp r
  have h₁ (c v) : f (r c v) = r₁ c (f v) := (hf.conj_apply hj f.bijective _ _).symm
  obtain ⟨g, hg⟩ := exists_linearEquiv (r := r₁)
    (hf.isGood hj f.bijective hr (Set.forall_mem_range.2 fun c => ⟨_, ⟨c, rfl⟩, h₁ c⟩)) r'
    fun c => (h c).trans (hf.trace_eq hj f.bijective (h₁ c)).symm
  exact ⟨f.trans (g.restrictScalars _), (isSemilinear_linearMap g.toLinearMap).comp hf,
    fun c v => (congrArg g (h₁ c v)).trans (hg c _)⟩

end IsGood

end MainClauses.AnabelianReciprocity.Tower.Crowell
