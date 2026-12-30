import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Density.Lemmas
import Gln.ArtinConjecture.AllFields.GaloisPoints.GroupIdentities
noncomputable section
open scoped Matrix
namespace ArtinAllFields.EF.MC.ParallelDensity
open ArtinSoluble ArtinSoluble.CA IsLocalRing Filter
open Gal (Mat triangularAlgebraMul opow orderPolyShift toMat tri)
variable {p n : ℕ} [Fact p.Prime] {D : Setting p} {S : D.K.Lev} {B : Type} [CommRing B] {t : Fin n → B} {x : 𝔾 p → Mat n B}
  {T : Set (Place p)} {I : Ideal B} {w w' : Place p} {A : D.Cls} {g γ τ φ : 𝔾 p}
open DensityLemmas

namespace ChartTransfer₂
open Gal Polynomial

variable (t) in
def po (y : Mat n B) : (Fin (n + 1) → B) →ₗ[B] Ot t := Fintype.linearCombination B fun i => (Ot.of t y - 1) ^ i.1
theorem orderPoly_eq_of_orderPolyShift (y η) : po t y η = Ot.of t (orderPolyShift t η y) := by simp [po, orderPolyShift, Fintype.linearCombination_apply]
theorem po_eq_aeval_poly (y η) : po t y η = aeval (Ot.of t (y - 1)) (RankInduction₂.poly η) := by simp [orderPoly_eq_of_orderPolyShift, orderPolyShift, RankInduction₂.poly, ← Algebra.smul_def]

theorem aeval_mem [Nontrivial B] (y) (q : B[X]) : aeval (Ot.of t (y - 1)) q ∈ (po t y).range := by
  have l := natDegree_modByMonic_lt q (toMat t (y - 1)).charpoly_monic fun h => by simpa using congrArg natDegree h
  rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin] at l
  rw [← aeval_modByMonic_eq_self_of_root (q := (toMat t (y - 1)).charpoly) (Ot.aeval_charpoly ..), aeval_eq_sum_range' l, Finset.sum_range]
  generalize q %ₘ _ = r
  exact ⟨fun i => r.coeff i, by simp [po, Fintype.linearCombination_apply]⟩

theorem orderPoly_injective_of_separable {κ : Type} [Field κ] (f : B →+* κ) (inj : Function.Injective f) {y} (sep : ((toMat t y).charpoly.map f).Separable) : Function.Injective (po t y) := by
  wlog _ : IsAlgClosed κ generalizing κ
  · exact this ((algebraMap κ (AlgebraicClosure κ)).comp f) ((algebraMap κ _).injective.comp inj) (by rw [← Polynomial.map_map]; exact sep.map) inferInstance
  refine (injective_iff_map_eq_zero _).2 fun η h => ?_
  rw [← Matrix.charpoly_map, map_toMat] at sep
  have e := (Fintype.equivFinOfCardEq (n := n + 1) ((card_rootSet_eq_natDegree (K := κ) sep (IsAlgClosed.splits _)).trans (by simp))).symm
  replace h : po (f ∘ t) (y.map f) (f ∘ η) = 0 := by rw [orderPoly_eq_of_orderPolyShift, LinearEquiv.map_eq_zero_iff] at *; simp [← map_orderPolyShift, h]
  have z : aeval (toMat (f ∘ t) (y.map f)) (∑ i, f (η i) • (X - 1 : κ[X]) ^ i.1) = 0 := by
    simpa [po, Fintype.linearCombination_apply] using congrArg (Ot.mat _) h
  have := Matrix.eq_zero_of_forall_index_sum_mul_pow_eq_zero (v := f ∘ η) (f := fun j => (e j).1 - 1) (sub_left_injective.comp (Subtype.val_injective.comp e.injective)) fun j => by
    have := spectrum.subset_polynomial_aeval _ (∑ i, f (η i) • (X - 1 : κ[X]) ^ i.1) ⟨_, Matrix.mem_spectrum_iff_isRoot_charpoly.2 (mem_rootSet.1 (e j).2).2, rfl⟩
    rw [z, spectrum.zero_eq] at this; simpa [eval_finsetSum] using this
  exact funext fun i => inj (by simpa using congrFun this i)

variable (t x w) in
def OrderSpan : Submodule B (Ot t) := .span B ((fun g => Ot.of t (x g)) '' w.D)
theorem mem_commutatorSpan_of_mem_decomposition (m : g ∈ w.D) : Ot.of t (x g) ∈ OrderSpan t x w := Submodule.subset_span ⟨g, m, rfl⟩
theorem commutatorSpan_le {W} (h : ∀ g ∈ w.D, Ot.of t (x g) ∈ W) : OrderSpan t x w ≤ W := Submodule.span_le.2 (Set.image_subset_iff.2 h)
theorem smul_map {V W : Submodule B (Ot t)} (L : Ot t →ₗ[B] Ot t) {y} (m : y ∈ I • V) (h : V ≤ W.comap L) : L y ∈ I • W :=
  Submodule.smul_comap_le_comap_smul L W I (smul_mono_right I h m)

theorem le_K (a : w ∈ A.set) : w.D ≤ D.K.G := (A.split w a).trans D.Γ_le_K
theorem le_k (a : w ∈ A.set) : w.D ≤ D.k := (le_K a).trans D.K_le_k
theorem mul_E : g * γ ∈ D.E.E ↔ (g ∈ D.E.E ↔ γ ∈ D.E.E) := Subgroup.mul_mem_iff_of_index_two D.E.index_eq
theorem c_E : complexConjugation p ∉ D.E.E := fun h => D.c_notMem ⟨D.c_mem, h⟩
theorem mul_c (m : g ∈ D.F) (e : g ∉ D.E.E) : g * (complexConjugation p)⁻¹ ∈ D.k := ⟨D.F.mul_mem m (D.F.inv_mem D.c_mem), mul_E.2 (by simp [e, c_E])⟩

variable [IsCNL B] (h : IsPr D.k T t x)
include h

theorem of_mul (a : g ∈ D.k) (b : γ ∈ D.k) : Ot.of t (x (g * γ)) = Ot.of t (x g) * Ot.of t (x γ) := h.mul g a γ b

theorem closed (W : Submodule B (Ot t)) (y) {s : Set (𝔾 p)} (le : s ⊆ D.k) (one : 1 - y ∈ W)
    (mul : ∀ a ∈ s, ∀ g ∈ Submonoid.closure s, Ot.of t (x g) - y ∈ W → Ot.of t (x a) * Ot.of t (x g) - y ∈ W) :
    ∃ H : Subgroup (𝔾 p), IsClosed (H : Set (𝔾 p)) ∧ s ⊆ H ∧ ∀ g ∈ H, Ot.of t (x g) - y ∈ W := by
  have lk : Submonoid.closure s ≤ D.k.toSubmonoid := Submonoid.closure_le.2 le
  have all (g) (m : g ∈ Submonoid.closure s) : Ot.of t (x g) - y ∈ W := by
    induction m using Submonoid.closure_induction_left with
    | one => rwa [apply_one_of_isResiduallyTrivialRep h.1]
    | mul_left a ma g mg ih => rw [of_mul h (le ma) (lk mg)]; exact mul a ma g mg ih
  refine ⟨(Subgroup.closure s).topologicalClosure, isClosed_closure, Subgroup.subset_closure.trans subset_closure, fun g (m : g ∈ closure (Subgroup.closure s : Set (𝔾 p))) => ?_⟩
  rw [← closure_submonoidClosure_eq_closure_subgroupClosure] at m
  lift g to D.k.toSubgroup using closure_minimal (t := D.k) lk D.k.isClosed m
  replace m := D.k.isOpen.isOpenMap_subtype_val.preimage_closure_subset_closure_preimage m
  refine (Submodule.Quotient.mk_eq_zero W).1 ((Ideal.iInf_pow_smul_eq_bot_of_isLocalRing (M := _ ⧸ W) (maximalIdeal B) Ideal.IsPrime.ne_top').le ((Submodule.mem_iInf _).2 fun e => ?_))
  obtain ⟨a, ma, c⟩ := ((mem_closure_iff_frequently.1 m).and_eventually (eventually_all.2 fun i => eventually_all.2 fun k => isCont_self_iff.1 (h.cont i k) e g)).exists
  have : x a - x g ∈ maximalIdeal B ^ e • (⊤ : Submodule B (Mat n B)) := by
    rw [Matrix.matrix_eq_sum_single (x a - x g)]
    exact sum_mem fun i _ => sum_mem fun k _ => by simpa using Submodule.smul_mem_smul (c i k) (Submodule.mem_top (x := Matrix.single i k (1 : B)))
  convert Submodule.mem_comap.1 (Submodule.smul_top_le_comap_smul_top _ (W.mkQ ∘ₗ (Ot.of t).toLinearMap) (neg_mem this)) using 1
  exact (Submodule.Quotient.eq W).2 (by simpa using all a ma)

theorem commutatorSpan_le_comap_mulLeft (a : w ∈ A.set) (m : g ∈ w.D) : OrderSpan t x w ≤ (OrderSpan t x w).comap (.mulLeft B (Ot.of t (x g))) := commutatorSpan_le fun k mk => by
  simpa [of_mul h (le_k a m) (le_k a mk)] using mem_commutatorSpan_of_mem_decomposition (t := t) (x := x) (mul_mem m mk)

theorem orderPoly_mem_commutatorSpan (a : w ∈ A.set) (m : φ ∈ w.D) (η) : po t (x φ) η ∈ OrderSpan t x w := by
  rw [po, Fintype.linearCombination_apply]
  refine sum_mem fun i _ => Submodule.smul_mem _ _ ?_
  induction i.1 with
  | zero => simpa [apply_one_of_isResiduallyTrivialRep h.1] using mem_commutatorSpan_of_mem_decomposition (t := t) (x := x) w.D.one_mem
  | succ i ih => rw [pow_succ', sub_one_mul]; exact Submodule.sub_mem _ (commutatorSpan_le_comap_mulLeft h a m ih) ih

variable (t x I w) in
def Has : Prop := ∀ g ∈ w.I, Ot.of t (x g) - 1 ∈ I • OrderSpan t x w

theorem has (a : w ∈ A.set) (hτ : w.IsTau D.K.G τ) (m : φ ∈ w.D) {η} (e : x τ = 1 + orderPolyShift t η (x φ)) (hη : ∀ i, η i ∈ I) : Has t x I w := by
  have md := w.I_le_D hτ.1.1
  have k : Ot.of t (x τ) - 1 ∈ I • OrderSpan t x w := by
    rw [e, map_add, Ot.of_one, add_sub_cancel_left, ← orderPoly_eq_of_orderPolyShift, LinearMap.pi_apply_eq_sum_univ]
    exact sum_mem fun i _ => Submodule.smul_mem_smul (hη i) (orderPoly_mem_commutatorSpan h a m _)
  obtain ⟨H, c, s, k⟩ := closed h (I • OrderSpan t x w) 1 (Set.singleton_subset_iff.2 (le_k a md)) (by simp) (by
    rintro _ rfl g - m; simpa [mul_sub] using add_mem (smul_map _ m (commutatorSpan_le_comap_mulLeft h a md)) k)
  exact fun g m => k g (hτ.I_le (A.moving w a) c (s rfl) ⟨m, le_K a (w.I_le_D m)⟩)

theorem Has.le (k : Has t x I w) (a : w ∈ A.set) (l : I ≤ maximalIdeal B) (hφ : w.IsFrob D.K.G φ) : OrderSpan t x w ≤ (po t (x φ)).range := by
  have sd : insert φ (w.I : Set (𝔾 p)) ⊆ w.D := Set.insert_subset hφ.mem_D w.I_le_D
  obtain ⟨H, c, s, k⟩ := closed h ((po t (x φ)).range ⊔ I • OrderSpan t x w) 0 (sd.trans (le_k a)) (Submodule.mem_sup_left (by simpa using aeval_mem (t := t) (x φ) 1)) (by
    simp only [sub_zero]
    rintro u (rfl | mu) g mg m
    · obtain ⟨_, ⟨η, rfl⟩, z, m, e⟩ := Submodule.mem_sup.1 m
      rw [← e, mul_add, po_eq_aeval_poly]
      exact Submodule.add_mem_sup (by have := aeval_mem (t := t) (x u) ((Polynomial.X + 1 : B[X]) * RankInduction₂.poly η); rw [map_mul] at this; simpa using this) (smul_map _ m (commutatorSpan_le_comap_mulLeft h a hφ.mem_D))
    replace mg : g ∈ w.D := (Submonoid.closure_le (S := w.D.toSubmonoid)).2 sd mg
    rw [← Submodule.sub_mem_iff_left _ m, ← sub_one_mul]
    exact Submodule.mem_sup_right (smul_map (.mulRight B (Ot.of t (x g))) (k u mu) (commutatorSpan_le fun b mb => by
      simpa [of_mul h (le_k a mb) (le_k a mg)] using mem_commutatorSpan_of_mem_decomposition (t := t) (x := x) (mul_mem mb mg))))
  exact Submodule.le_of_le_smul_of_le_jacobson_bot (IsNoetherian.noetherian _) (l.trans (maximalIdeal_le_jacobson _)) (commutatorSpan_le fun g m => by
    simpa using k g (hφ.D_le c (fun _ m => s (.inr m.1)) (s (.inl rfl)) ⟨m, le_K a m⟩))

theorem Has.chart (k : Has t x I w) (a : w ∈ A.set) (l : I ≤ maximalIdeal B) (hφ : w.IsFrob D.K.G φ) (m : τ ∈ w.I) : ∃ η : _ → B, (∀ i, η i ∈ I) ∧ x τ = 1 + orderPolyShift t η (x φ) := by
  have : _ ∈ I • (po t (x φ)).range := smul_mono_right I (k.le h a l hφ) (k τ m)
  rw [po, Fintype.range_linearCombination, Submodule.mem_ideal_smul_span_iff_exists_sum] at this
  obtain ⟨η, m, e⟩ := this
  rw [Finsupp.sum_fintype _ _ (by simp)] at e
  exact ⟨η, m, (Ot.of t).injective (by simp [orderPolyShift, e])⟩

theorem move (a : w ∈ A.set) (m : w' ∈ w.prime D.F) :
    ∃ L : Ot t →ₗ[B] Ot t, Function.Injective L ∧ OrderSpan t x w ≤ (OrderSpan t x w').comap L ∧ ∀ I, Has t x I w → Has t x I w' := by
  obtain ⟨γ, m, rfl⟩ := m
  have inner {γ} (m : γ ∈ D.k) : ∃ L : Ot t →ₗ[B] Ot t, Function.Injective L ∧ ∀ g ∈ D.k, L (Ot.of t (x g)) = Ot.of t (x (γ * g * γ⁻¹)) := by
    have u {γ} (m : γ ∈ D.k) : IsUnit (Ot.of t (x γ)) := isUnit_iff_exists.2 ⟨Ot.of t (x γ⁻¹), by simp [← of_mul h, m, apply_one_of_isResiduallyTrivialRep h.1]⟩
    exact ⟨.mulRight B (Ot.of t (x γ⁻¹)) ∘ₗ .mulLeft B (Ot.of t (x γ)), (u (inv_mem m)).mul_left_injective.comp (u m).mul_right_injective,
      fun g k => by rw [of_mul h (mul_mem m k) (inv_mem m), of_mul h m k]; rfl⟩
  obtain ⟨L, s, inj, ss, e⟩ : ∃ (L : Ot t →ₗ[B] Ot t) (s : ℤ), Function.Injective L ∧ s * s = 1 ∧ ∀ g ∈ D.k, L (Ot.of t (x g)) = Ot.of t (x (γ * g ^ s * γ⁻¹)) := by
    by_cases k : γ ∈ D.E.E
    · obtain ⟨L, inj, e⟩ := inner ⟨m, k⟩; exact ⟨L, 1, inj, rfl, by simpa⟩
    obtain ⟨L, inj, e⟩ := inner (mul_c m k)
    let θ := (Ot.of t).symm ≪≫ₗ Matrix.transposeLinearEquiv _ _ B B ≪≫ₗ Ot.of t
    refine ⟨L ∘ₗ θ.toLinearMap, -1, inj.comp θ.injective, rfl, fun g k => ?_⟩
    nth_rw 1 [← inv_inv g, ← transpose_complexConjugation_conj_eq_inv h (inv_mem k)]
    exact (e _ (D.galois_k.conj_mem _ D.c_mem _ (inv_mem k))).trans (by group)
  have le : OrderSpan t x w ≤ (OrderSpan t x (γ • w)).comap L := commutatorSpan_le fun g m => by
    rw [Submodule.mem_comap, e g (le_k a m)]; exact mem_commutatorSpan_of_mem_decomposition (Place.mem_D_smul.2 (by convert zpow_mem m s using 1; group))
  refine ⟨L, inj, le, fun I k g m => ?_⟩
  replace m := zpow_mem (Place.mem_I_smul.1 m) s
  have one : L 1 = 1 := by simpa [apply_one_of_isResiduallyTrivialRep h.1] using e 1 (one_mem _)
  have := smul_map L (k _ m) le
  rw [map_sub, e _ (le_k a (w.I_le_D m)), ← zpow_mul, ss, one] at this
  simpa [mul_assoc] using this

theorem Has.move (k : Has t x I w) (a : w ∈ A.set) (m : w' ∈ w.prime D.F) : Has t x I w' := (ChartTransfer₂.move h a m).choose_spec.2.2 I k

theorem Has.inj [IsDomain B] (k : Has t x (maximalIdeal B) w') (a : w ∈ A.set) (a' : w' ∈ A.set) (m : w' ∈ w.prime D.F) (mg : g ∈ w.D) (inj : Function.Injective (po t (x g)))
    (hφ : w'.IsFrob D.K.G φ) : Function.Injective (po t (x φ)) := by
  obtain ⟨L, i, le, -⟩ := ChartTransfer₂.move h a m
  exact (LinearMap.injective_rangeRestrict_iff _).1 <| by
    let J := (L ∘ₗ po t (x g)).codRestrict _ fun η => k.le h a' le_rfl hφ (le (orderPoly_mem_commutatorSpan h a mg η))
    have r := J.finrank_le_finrank_of_injective fun _ _ e => inj (i (congrArg Subtype.val e))
    have s := (po t (x φ)).ker.finrank_quotient_add_finrank
    rw [(po t (x φ)).quotKerEquivRange.finrank_eq] at s
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_rangeRestrict, ← Submodule.finrank_eq_zero]; omega

end ChartTransfer₂

end ArtinAllFields.EF.MC.ParallelDensity
