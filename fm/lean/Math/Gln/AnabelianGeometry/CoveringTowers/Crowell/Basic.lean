import Gln.AnabelianGeometry.CoveringTowers.Algebra.Koszul
import Gln.AnabelianGeometry.CoveringTowers.Algebra.Reflexive
import Gln.AnabelianGeometry.CoveringTowers.Iwasawa.Regular

set_option autoImplicit false

noncomputable section

namespace MainClauses.AnabelianReciprocity.Tower.Crowell

open Matrix

variable {p : ℕ} [Fact p.Prime] {T T' T'' : Type} [CommGroup T] [TopologicalSpace T] [CommGroup T']
  [TopologicalSpace T'] [CommGroup T''] [TopologicalSpace T'']
  (K : Crowell p T)

include K in
theorem isFree : IsFree p T := ⟨_, _, K.isBasis⟩

def param (i : Fin K.rank) : Iwasawa p T := Iwasawa.of p (K.basis i) - 1

theorem span_param : Ideal.span (Set.range K.param) = Iwasawa.augmentationIdeal p T := by
  have := K.isFree
  obtain ⟨_, _, _⟩ := IsFree.profinite p T
  exact (Iwasawa.augmentationIdeal_eq_span K.isBasis.topologicallyGenerates).symm

theorem param_mem (i : Fin K.rank) : K.param i ∈ Iwasawa.augmentationIdeal p T :=
  Iwasawa.of_sub_one_mem _

theorem prime_param (i : Fin K.rank) : Prime (K.param i) := K.isBasis.prime_of_span K.span_param i

theorem prime_relation (i : Fin K.rank) : Prime (K.relation i) :=
  K.isBasis.prime_of_span K.span_relation i

theorem rank_pos : 0 < K.rank := lt_of_lt_of_le (by norm_num) K.four_le

theorem relation_ne_zero : K.relation ≠ 0 := fun h =>
  (K.prime_relation ⟨0, K.rank_pos⟩).ne_zero (congrFun h _)

theorem isRegularFamily_of_span {d : ℕ} {b : Fin d → T} (hb : IsBasis p b) {x : Fin d → Iwasawa p T}
    (hx : Ideal.span (Set.range x) = Iwasawa.augmentationIdeal p T) : IsRegularFamily (Iwasawa p T) x :=
  isRegularFamily_self_iff.2 fun s _ hi _ hr => ((hb.isPrime_span_image hx s).mem_or_mem hr).resolve_left
    fun h => hb.notMem_span_insert_image hx (s := s) hi (Ideal.span_mono (Set.subset_insert _ _) h)

theorem isRegularFamily_param : IsRegularFamily (Iwasawa p T) K.param :=
  isRegularFamily_of_span K.isBasis K.span_param

theorem hasDepthGE_param {n : ℕ} (hn : n ≤ 4) :
    HasDepthGE (Iwasawa p T) (Ideal.span (Set.range K.param)) n :=
  K.isRegularFamily_param.hasDepthGE (by simpa using hn.trans K.four_le)

theorem hasDepthGE_relation {n : ℕ} (hn : n ≤ 4) :
    HasDepthGE (Iwasawa p T) (Ideal.span (Set.range K.relation)) n :=
  (K.hasDepthGE_param hn).mono (K.span_param.trans K.span_relation.symm).le

theorem augmentation_eq_of_span {d : ℕ} {b : Fin d → T} (hb : IsBasis p b) {x v w : Fin d → Iwasawa p T}
    (hx : Ideal.span (Set.range x) = Iwasawa.augmentationIdeal p T) (h : v ⬝ᵥ x = w ⬝ᵥ x) (i : Fin d) :
    Iwasawa.augmentation p T (v i) = Iwasawa.augmentation p T (w i) := by
  rw [← sub_eq_zero, ← sub_dotProduct, dotProduct_comm] at h
  have := Koszul.mem_span_of_sum_eq_zero (isRegularFamily_of_span hb hx) h i
  rwa [hx, Iwasawa.mem_augmentationIdeal, Pi.sub_apply, map_sub, sub_eq_zero] at this

theorem augmentation_eq_of_dotProduct_eq {v w : Fin K.rank → Iwasawa p T} (h : v ⬝ᵥ K.param = w ⬝ᵥ K.param)
    (i : Fin K.rank) : Iwasawa.augmentation p T (v i) = Iwasawa.augmentation p T (w i) :=
  augmentation_eq_of_span K.isBasis K.span_param h i

theorem isUnit_det_of_span {d : ℕ} {b : Fin d → T} (hb : IsBasis p b) {x : Fin d → Iwasawa p T}
    (hx : Ideal.span (Set.range x) = Iwasawa.augmentationIdeal p T) {A : Matrix (Fin d) (Fin d) (Iwasawa p T)}
    (hA : Ideal.span (Set.range (A *ᵥ x)) = Iwasawa.augmentationIdeal p T) : IsUnit A.det := by
  have := hb.isFree
  have h (i : Fin d) : x i ∈ Ideal.span (Set.range (A *ᵥ x)) := hA ▸ hx ▸ Ideal.subset_span ⟨i, rfl⟩
  choose B hB using fun i => Ideal.mem_span_range_iff_exists_fun.1 (h i)
  have h₁ : (of B * A) *ᵥ x = 1 *ᵥ x := by rw [← mulVec_mulVec, one_mulVec]; exact funext hB
  have h₂ : (Iwasawa.augmentation p T).mapMatrix (of B * A) = (Iwasawa.augmentation p T).mapMatrix 1 :=
    Matrix.ext fun i => augmentation_eq_of_span hb hx (congrFun h₁ i)
  rw [map_mul, map_one] at h₂
  refine IsUnit.of_map (Iwasawa.augmentation p T) _ ?_
  rw [AlgHom.map_det]
  exact isUnit_det_of_left_inverse h₂

theorem relation_dotProduct : K.relation ⬝ᵥ K.param = 0 := K.sum_relation

theorem mem_cycles {v : Fin K.rank → Iwasawa p T} : v ∈ K.cycles ↔ v ⬝ᵥ K.param = 0 := Iff.rfl

theorem mkQ_surjective : Function.Surjective K.mkQ := K.boundaries.mkQ_surjective

theorem mkQ_eq_zero_iff (v : K.cycles) : K.mkQ v = 0 ↔ ∃ a : Iwasawa p T, v.1 = a • K.relation := by
  refine (Submodule.Quotient.mk_eq_zero K.boundaries).trans (Submodule.mem_span_singleton.trans ?_)
  exact exists_congr fun _ => eq_comm.trans Subtype.ext_iff

theorem mkQ_eq_mkQ_iff (v w : K.cycles) :
    K.mkQ v = K.mkQ w ↔ ∃ a : Iwasawa p T, v.1 = w.1 + a • K.relation := by
  rw [← sub_eq_zero, ← map_sub, mkQ_eq_zero_iff]
  simp only [Submodule.coe_sub, sub_eq_iff_eq_add']

theorem rank_eq_card {ι : Type} [Fintype ι] [DecidableEq ι] {x : ι → T} (hx : IsBasis p x) :
    K.rank = Fintype.card ι := by
  simpa using K.isBasis.card_eq hx

theorem rank_eq (K' : Crowell p T) : K.rank = K'.rank := by simpa using K.rank_eq_card K'.isBasis

def koszul (i k : Fin K.rank) : K.cycles :=
  ⟨Pi.single i (K.param k) - Pi.single k (K.param i), by simp [mem_cycles, mul_comm]⟩

theorem span_koszul : Submodule.span (Iwasawa p T) (Set.range (Function.uncurry K.koszul)) = ⊤ := by
  refine eq_top_iff.2 fun v _ => ?_
  obtain ⟨b, hb, h⟩ := Koszul.chain_one K.isRegularFamily_param ((dotProduct_comm _ _).trans v.2)
  have : v = ∑ i, ∑ k, (if i < k then b k i else 0) • K.koszul i k := by
    generalize hc : (fun i k => if i < k then b k i else 0) = c
    have hbc (i k) : b k i = c i k - c k i := by
      obtain h | rfl | h := lt_trichotomy i k
      · simp [← hc, h, h.not_gt]
      · simp [hb.diag]
      · simp [← hc, h, h.not_gt, hb.swap k i]
    simp only [congrFun₂ hc]
    refine Subtype.ext (funext fun m => ?_)
    simp [h m, hbc, koszul, mul_sub, sub_mul, Pi.single_apply, mul_comm]
  rw [this]
  exact sum_mem fun i _ => sum_mem fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨(i, k), rfl⟩)

theorem koszul_cocycle (i k m : Fin K.rank) :
    K.param i • K.koszul k m - K.param k • K.koszul i m + K.param m • K.koszul i k = 0 := by
  refine Subtype.ext ?_
  simp only [koszul, Submodule.coe_add, Submodule.coe_sub, Submodule.coe_smul, Submodule.coe_zero,
    smul_sub, ← Pi.single_smul, smul_eq_mul, mul_comm]
  abel

theorem exists_alternating : ∃ A : Matrix (Fin K.rank) (Fin K.rank) (Iwasawa p T),
    Aᵀ = -A ∧ (∀ i, A i i = 0) ∧ IsUnit A.det ∧ A *ᵥ K.param = K.relation := by
  obtain ⟨b, hb, h⟩ := Koszul.chain_one K.isRegularFamily_param
    ((dotProduct_comm _ _).trans K.relation_dotProduct)
  have : (of b)ᵀ *ᵥ K.param = K.relation := funext fun i => (dotProduct_comm _ _).trans (h i).symm
  exact ⟨(of b)ᵀ, Matrix.ext hb.swap, hb.diag,
    isUnit_det_of_span K.isBasis K.span_param (this ▸ K.span_relation), this⟩

def minor (i k : Fin K.rank) : Module.Dual (Iwasawa p T) K.module :=
  K.boundaries.liftQ ((K.relation i • LinearMap.proj k - K.relation k • LinearMap.proj i) ∘ₗ K.cycles.subtype)
    ((Submodule.span_singleton_le_iff_mem _ _).2 (by simp [mul_comm]))

theorem minor_mkQ (i k : Fin K.rank) (v : K.cycles) :
    K.minor i k (K.mkQ v) = K.relation i * v.1 k - K.relation k * v.1 i := rfl

theorem eq_zero_of_minor {v : K.module} (h : ∀ i k, K.minor i k v = 0) : v = 0 := by
  obtain ⟨v, rfl⟩ := K.mkQ_surjective v
  obtain ⟨a, ha⟩ := Koszul.cochain_one (K.hasDepthGE_relation (by norm_num)) (a := v.1)
    fun i k => sub_eq_zero.1 (h i k)
  exact (K.mkQ_eq_zero_iff v).2 ⟨a, funext fun i => (ha i).trans (mul_comm _ _)⟩

theorem exists_eq_smul_of_dvd_minor {a : Iwasawa p T} {v : K.module} (h : ∀ i k, a ∣ K.minor i k v) :
    ∃ w, v = a • w := by
  have := K.isFree
  obtain rfl | ha := eq_or_ne a 0
  · exact ⟨0, by simpa using K.eq_zero_of_minor fun i k => zero_dvd_iff.1 (h i k)⟩
  obtain ⟨v, rfl⟩ := K.mkQ_surjective v
  simp only [minor_mkQ] at h
  choose t ht using h
  obtain ⟨u, hu⟩ := Koszul.cochain_two (K.hasDepthGE_relation (by norm_num)) (a := t) fun i k m =>
    mul_left_cancel₀ ha (by
      simp only [smul_eq_mul]
      linear_combination K.relation k * ht i m - K.relation i * ht k m - K.relation m * ht i k)
  obtain ⟨c, hc⟩ := Koszul.cochain_one (K.hasDepthGE_relation (by norm_num))
    (a := fun i => v.1 i - a * u i) fun i k => by
      simp only [smul_eq_mul] at hu ⊢
      linear_combination ht i k + a * hu i k
  have hv : v.1 = a • u + c • K.relation :=
    funext fun i => eq_add_of_sub_eq' ((hc i).trans (mul_comm _ _))
  have hu : u ⬝ᵥ K.param = 0 := by simpa [hv, K.relation_dotProduct, ha] using K.mem_cycles.1 v.2
  exact ⟨K.mkQ ⟨u, hu⟩, by rw [← map_smul, mkQ_eq_mkQ_iff]; exact ⟨c, hv⟩⟩

instance instFiniteIwasawaModule : Module.Finite (Iwasawa p T) K.module :=
  have := K.isFree
  .of_surjective K.mkQ K.mkQ_surjective

instance instIsTorsionFreeIwasawaModule : Module.IsTorsionFree (Iwasawa p T) K.module :=
  have := K.isFree
  .of_smul_eq_zero fun a v h => or_iff_not_imp_left.2 fun ha => K.eq_zero_of_minor fun i k => by
    simpa [ha] using congrArg (K.minor i k) h

instance instIsTorsionFreePadicIntModule : Module.IsTorsionFree ℤ_[p] K.module :=
  .of_smul_eq_zero fun a v h => or_iff_not_imp_left.2 fun ha => K.eq_zero_of_minor fun i k => by
    simpa [ha] using congrArg (K.minor i k) h

instance instIsReflexiveIwasawaModule : Module.IsReflexive (Iwasawa p T) K.module :=
  have := K.isFree
  ReflexiveModule.of_forall_prime fun _ _ hπ ha _ w h => K.exists_eq_smul_of_dvd_minor fun i k =>
    (hπ.dvd_or_dvd ⟨K.minor i k w, by simpa using congrArg (K.minor i k) h⟩).resolve_left ha

theorem exists_dotProduct (l : Module.Dual (Iwasawa p T) K.module) :
    ∃ w : Fin K.rank → Iwasawa p T, K.relation ⬝ᵥ w = 0 ∧ ∀ v, l (K.mkQ v) = v.1 ⬝ᵥ w := by
  obtain ⟨w, hw⟩ := Koszul.cochain_two (K.hasDepthGE_param (by norm_num))
    (a := fun i k => l (K.mkQ (K.koszul i k))) fun i k m => by
      simpa using congrArg (l ∘ₗ K.mkQ) (K.koszul_cocycle i k m)
  have h : l ∘ₗ K.mkQ = Fintype.linearCombination _ (-w) ∘ₗ K.cycles.subtype :=
    LinearMap.ext_on_range K.span_koszul fun i => (hw i.1 i.2).trans (by
      simp [koszul, Function.uncurry, neg_add_eq_sub])
  have h (v : K.cycles) : l (K.mkQ v) = v.1 ⬝ᵥ -w := LinearMap.congr_fun h v
  refine ⟨-w, (h ⟨_, K.sum_relation⟩).symm.trans ?_, h⟩
  rw [(K.mkQ_eq_zero_iff _).2 ⟨1, (one_smul _ _).symm⟩, map_zero]

theorem exists_eq_smul_of_dvd {a : Iwasawa p T} {v : K.module}
    (h : ∀ l : Module.Dual (Iwasawa p T) K.module, a ∣ l v) : ∃ w, v = a • w :=
  K.exists_eq_smul_of_dvd_minor fun _ _ => h _

structure Frame (s : Iwasawa p T) where
  toFree : K.module →ₗ[Iwasawa p T] Fin (K.rank - 2) → Iwasawa p T
  ofFree : (Fin (K.rank - 2) → Iwasawa p T) →ₗ[Iwasawa p T] K.module
  toFree_ofFree : ∀ v, toFree (ofFree v) = s • v
  ofFree_toFree : ∀ v, ofFree (toFree v) = s • v

theorem nonempty_frame {i k : Fin K.rank} (h : i ≠ k) : Nonempty (K.Frame (K.relation k * K.param i)) := by
  have := K.isFree
  have e : Fin (K.rank - 2) ≃ ({i, k}ᶜ : Finset (Fin K.rank)) :=
    (Finset.equivFinOfCardEq (by rw [Finset.card_compl, Finset.card_pair h, Fintype.card_fin])).symm
  have he (m) : (e m).1 ≠ i ∧ (e m).1 ≠ k := by
    simpa only [Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton, not_or] using (e m).2
  let u := LinearMap.pi fun m => K.minor k (e m)
  let w := Fintype.linearCombination (Iwasawa p T) fun m => K.mkQ (K.koszul (e m) i)
  have huw (v) : u (w v) = (K.relation k * K.param i) • v := funext fun m => by
    simp [u, w, Fintype.linearCombination_apply, minor_mkQ, koszul, Pi.single_apply, h.symm, (he _).1,
      (he _).2.symm, mul_comm]
  have hu : Function.Injective u := (injective_iff_map_eq_zero u).2 fun v hv => by
    obtain ⟨v, rfl⟩ := K.mkQ_surjective v
    let y := K.relation k • v.1 - v.1 k • K.relation
    have hy (m) (hm : m ≠ i) : y m = 0 := by
      obtain rfl | hk := eq_or_ne m k
      · simp [y, mul_comm]
      · simpa [u, y, minor_mkQ, mul_comm] using congrFun hv (e.symm ⟨m, by simp [hm, hk]⟩)
    have hi : y ⬝ᵥ K.param = 0 := by simp [y, K.relation_dotProduct, K.mem_cycles.1 v.2]
    rw [dotProduct, Fintype.sum_eq_single i fun m hm => by rw [hy m hm, zero_mul],
      mul_eq_zero_iff_right (K.prime_param i).ne_zero] at hi
    rw [← smul_eq_zero_iff_right (K.prime_relation k).ne_zero, ← map_smul, mkQ_eq_zero_iff]
    exact ⟨v.1 k, sub_eq_zero.1 (funext fun m => (eq_or_ne m i).elim (fun h => h ▸ hi) (hy m))⟩
  exact ⟨u, w, huw, fun v => hu (by rw [huw, map_smul])⟩

theorem exists_frame (q : Ideal (Iwasawa p T)) [q.IsPrime] (hq : ¬ Iwasawa.augmentationIdeal p T ≤ q) :
    ∃ s ∉ q, Nonempty (K.Frame s) := by
  obtain ⟨i, hi⟩ : ∃ i, K.param i ∉ q := by
    simpa [← K.span_param, Ideal.span_le, Set.range_subset_iff] using hq
  obtain ⟨k, hik, hk⟩ : ∃ k, k ≠ i ∧ K.relation k ∉ q := by
    contrapose! hq
    refine K.span_relation ▸ Ideal.span_le.2 (Set.range_subset_iff.2 fun k => ?_)
    obtain rfl | h := eq_or_ne k i
    · refine (‹q.IsPrime›.mem_or_mem (y := K.param k) ?_).resolve_right hi
      have := K.relation_dotProduct
      rw [dotProduct, ← Finset.add_sum_erase _ _ (Finset.mem_univ k), add_eq_zero_iff_eq_neg] at this
      exact this ▸ q.neg_mem (sum_mem fun m hm => q.mul_mem_right _ (hq m (Finset.ne_of_mem_erase hm)))
    · exact hq k h
  exact ⟨_, ‹q.IsPrime›.mul_notMem hk hi, K.nonempty_frame hik.symm⟩

theorem exists_frame_ne_zero : ∃ s ≠ 0, Nonempty (K.Frame s) :=
  have := K.isFree
  K.exists_frame ⊥ fun h => (K.prime_param ⟨0, K.rank_pos⟩).ne_zero (h (K.param_mem _))

theorem finrank_module : Module.finrank (Iwasawa p T) K.module = K.rank - 2 := by
  have := K.isFree
  obtain ⟨s, hs, ⟨F⟩⟩ := K.exists_frame_ne_zero
  rw [← Module.finrank_fin_fun (Iwasawa p T) (n := K.rank - 2)]
  refine (F.toFree.finrank_le_finrank_of_injective fun v w h => ?_).antisymm
    (F.ofFree.finrank_le_finrank_of_injective fun v w h => ?_)
  · simpa [F.ofFree_toFree, hs] using congrArg F.ofFree h
  · simpa [F.toFree_ofFree, hs] using congrArg F.toFree h

instance instNontrivialModule : Nontrivial K.module :=
  have := K.four_le
  Module.nontrivial_of_finrank_pos (R := Iwasawa p T) (by rw [finrank_module]; omega)

instance instFaithfulSMulIwasawaModule : FaithfulSMul (Iwasawa p T) K.module :=
  have := K.isFree
  let ⟨v, hv⟩ := exists_ne (0 : K.module)
  ⟨fun h => smul_left_injective _ hv (h v)⟩

variable {K} {K' : Crowell p T'} {K'' : Crowell p T''}

structure IsSemilinear (j : T →ₜ* T') (f : K.module → K'.module) : Prop where
  map_add : ∀ v w, f (v + w) = f v + f w
  map_smul : ∀ (a : Iwasawa p T) v, f (a • v) = Iwasawa.map p j a • f v

theorem isSemilinear_linearMap {K' : Crowell p T} (f : K.module →ₗ[Iwasawa p T] K'.module) :
    IsSemilinear (.id T) f :=
  ⟨f.map_add, fun a v => by rw [Iwasawa.map_id, f.map_smul]; rfl⟩

theorem Transition.isSemilinear {j : T →ₜ* T'} (f : K.Transition K' j) : IsSemilinear j f.hom :=
  ⟨f.hom.map_add, f.semilinear⟩

theorem Action.isSemilinear {H : Type} [Group H] [TopologicalSpace H] {α : H → T →ₜ* T}
    (A : K.Action α) (h : H) : IsSemilinear (α h) (A.rep h) :=
  ⟨(A.rep h).map_add, A.semilinear h⟩

namespace IsSemilinear

variable {j : T →ₜ* T'} {j' : T' →ₜ* T''} {f : K.module → K'.module} {g : K'.module → K''.module}

def toLinearMap (hf : IsSemilinear j f) : K.module →ₗ[ℤ_[p]] K'.module where
  toFun := f
  map_add' := hf.map_add
  map_smul' c v := by simpa using hf.map_smul (algebraMap _ _ c) v

@[simp]
theorem coe_toLinearMap (hf : IsSemilinear j f) : ⇑hf.toLinearMap = f := rfl

theorem map_zero (hf : IsSemilinear j f) : f 0 = 0 := hf.toLinearMap.map_zero

theorem comp (hg : IsSemilinear j' g) (hf : IsSemilinear j f) : IsSemilinear (j'.comp j) (g ∘ f) :=
  ⟨by simp [hf.map_add, hg.map_add], by simp [hf.map_smul, hg.map_smul, Iwasawa.map_map]⟩

theorem smul (hf : IsSemilinear j f) (a : Iwasawa p T') : IsSemilinear j fun v => a • f v :=
  ⟨by simp [hf.map_add], fun b v => by rw [hf.map_smul, smul_comm]⟩

theorem symm {e : T ≃ₜ* T'} {f : K.module ≃ₗ[ℤ_[p]] K'.module} (hf : IsSemilinear (e : T →ₜ* T') f) :
    IsSemilinear (e.symm : T' →ₜ* T) f.symm :=
  ⟨f.symm.map_add, fun a v => f.symm_apply_eq.2 (by
    rw [hf.map_smul, f.apply_symm_apply, Iwasawa.map_map, Iwasawa.map_eq_self]
    exact e.apply_symm_apply)⟩

theorem exists_linearMap {K' : Crowell p T} {j : T →ₜ* T} {f : K.module → K'.module}
    (hf : IsSemilinear j f) (hj : ∀ x, j x = x) : ∃ g : K.module →ₗ[Iwasawa p T] K'.module, ⇑g = f :=
  ⟨⟨⟨f, hf.map_add⟩, fun a v => (hf.map_smul a v).trans (by rw [Iwasawa.map_eq_self hj]; rfl)⟩, rfl⟩

theorem unique {j₁ : T →ₜ* T'} (hf : IsSemilinear j f) (hf₁ : IsSemilinear j₁ f) (h : ∃ v, f v ≠ 0) :
    j = j₁ := by
  have := K'.isFree
  obtain ⟨_, _, _⟩ := IsFree.profinite p T'
  obtain ⟨v, hv⟩ := h
  refine ContinuousMonoidHom.ext fun x => Iwasawa.of_injective (p := p) (smul_left_injective _ hv ?_)
  simpa only [Iwasawa.map_of] using (hf.map_smul (Iwasawa.of p x) v).symm.trans (hf₁.map_smul _ v)

end IsSemilinear

end MainClauses.AnabelianReciprocity.Tower.Crowell
