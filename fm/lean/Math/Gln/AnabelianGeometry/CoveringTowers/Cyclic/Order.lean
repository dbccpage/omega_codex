import Gln.AnabelianGeometry.CoveringTowers.Algebra.Reflexive
import Gln.AnabelianGeometry.CoveringTowers.Cyclic.Defs
import Gln.AnabelianGeometry.CoveringTowers.Cyclic.Goldman

set_option autoImplicit false

noncomputable section

namespace MainClauses.AnabelianReciprocity.Tower.Cyclic.Order

open Matrix ReflexiveModule

variable {S Ω C : Type} [CommRing S] [Field Ω] [Algebra S Ω] [Group C] {n : ℕ}

theorem sum_trace_smul {z z' : Fin n × Fin n → Matrix (Fin n) (Fin n) Ω} {s : Ω} (hs : s ≠ 0)
    (h : ∀ a b, (z' a * z b).trace = if a = b then s else 0) (w : Matrix (Fin n) (Fin n) Ω) :
    ∑ i, (z' i * w).trace • z i = s • w := by
  have hz : LinearIndependent Ω z := Fintype.linearIndependent_iff.2 fun g hg a => by
    simpa [Finset.mul_sum, h, hs] using congrArg (fun x => (z' a * x).trace) hg
  obtain ⟨g, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun Ω).1
    ((hz.span_eq_top_of_card_eq_finrank' (by simp [Module.finrank_matrix])).ge (Submodule.mem_top (x := w)))
  simp [Finset.mul_sum, h, Finset.smul_sum, smul_smul, mul_comm]

theorem sum_mul_mul {ι : Type} [Fintype ι] {z z' : ι → Matrix (Fin n) (Fin n) Ω} {s : Ω}
    (h : ∀ w, ∑ i, (z' i * w).trace • z i = s • w) (w : Matrix (Fin n) (Fin n) Ω) :
    ∑ i, z i * w * z' i = (s * w.trace) • (1 : Matrix (Fin n) (Fin n) Ω) := by
  have key : ∀ a b c d, ∑ i, z i a b * z' i c d = if d = a ∧ c = b then s else 0 := fun a b c d => by
    simpa [Matrix.sum_apply, Matrix.trace_mul_single, Matrix.single_apply, mul_comm] using
      congrFun₂ (h (Matrix.single d c 1)) a b
  ext a d
  calc (∑ i, z i * w * z' i) a d = ∑ c, ∑ b, (∑ i, z i a b * z' i c d) * w b c := by
        simp only [Matrix.sum_apply, Matrix.mul_apply, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [Finset.sum_comm]
        simp only [mul_right_comm]
    _ = _ := by
        by_cases had : a = d
        · simp [key, had, Matrix.trace, Finset.mul_sum]
        · simp [key, had, Ne.symm had]

theorem exists_dual_basis [IsDomain S] [IsNoetherianRing S] {M : Type} [AddCommGroup M] [Module S M]
    [Module.Finite S M] [Module.IsTorsionFree S M] (q : Ideal S) [q.IsPrime]
    [Module.Free (Localization.AtPrime q) (LocalizedModule q.primeCompl M)] :
    ∃ s ∉ q, ∃ (k : ℕ) (z : Fin k → M) (φ : Fin k → Module.Dual S M), ∀ w, ∑ i, φ i w • z i = s • w := by
  have := Module.finitePresentation_of_finite S M
  obtain ⟨k, π, hπ⟩ := Module.Finite.exists_fin' S M
  obtain ⟨g, hg⟩ := Module.projective_lifting_property (LocalizedModule.map q.primeCompl π) .id
    (LocalizedModule.map_surjective _ π hπ)
  obtain ⟨h, s, hh⟩ := Module.FinitePresentation.exists_lift_of_isLocalizedModule q.primeCompl
    (LocalizedModule.mkLinearMap q.primeCompl (Fin k → S))
    (g.restrictScalars S ∘ₗ LocalizedModule.mkLinearMap q.primeCompl M)
  refine ⟨s, s.2, k, fun i => π fun j => if i = j then 1 else 0, fun i => .proj i ∘ₗ h, fun w => ?_⟩
  refine (LinearMap.pi_apply_eq_sum_univ π (h w)).symm.trans ?_
  have h1 : LocalizedModule.mkLinearMap q.primeCompl M (π (h w)) =
      LocalizedModule.mkLinearMap q.primeCompl M (s.1 • w) := by
    have h2 := congrArg (LocalizedModule.map q.primeCompl π) (LinearMap.congr_fun hh w)
    have h3 : ∀ x, LocalizedModule.map q.primeCompl π (g x) = x := LinearMap.congr_fun hg
    simpa [Submonoid.smul_def, h3] using h2
  obtain ⟨t, ht⟩ := IsLocalizedModule.exists_of_eq (S := q.primeCompl) h1
  exact smul_right_injective M (fun h0 : t.1 = 0 => t.2 (h0 ▸ q.zero_mem)) ht

variable (S) in
def IsUnramified (ρ : C →* Matrix (Fin n) (Fin n) Ω) : Prop :=
  ∃ τ : C → S, (∀ c, (ρ c).trace = algebraMap S Ω (τ c)) ∧ HasCoprimeDiscriminants n τ

variable {ρ : C →* Matrix (Fin n) (Fin n) Ω}

theorem exists_trace_mul {z w : Matrix (Fin n) (Fin n) Ω} (hz : z ∈ Submodule.span S (Set.range ρ))
    (hw : w ∈ dualOrder S ρ) : ∃ s : S, (z * w).trace = algebraMap S Ω s := by
  have : Submodule.span S (Set.range ρ) ≤ (LinearMap.range (Algebra.linearMap S Ω)).comap
      (Matrix.traceLinearMap (Fin n) S Ω ∘ₗ LinearMap.mulLeft S w) :=
    Submodule.span_le.2 (Set.range_subset_iff.2 fun c => (hw c).imp fun _ h => h.symm)
  exact (this hz).imp fun s hs => (Matrix.trace_mul_comm _ _).trans hs.symm

namespace IsUnramified

variable (h : IsUnramified S ρ)
include h

theorem apply_mem (c : C) : ρ c ∈ dualOrder S ρ := fun c' =>
  let ⟨τ, hτ, _⟩ := h
  ⟨τ (c * c'), by rw [← map_mul, hτ]⟩

theorem span_le : Submodule.span S (Set.range ρ) ≤ dualOrder S ρ :=
  Submodule.span_le.2 (Set.range_subset_iff.2 h.apply_mem)

variable [FaithfulSMul S Ω]

theorem exists_dual {a : S} (ha : ¬ IsUnit a) :
    ∃ (s : S) (z : Fin n × Fin n → C) (z' : Fin n × Fin n → Matrix (Fin n) (Fin n) Ω), ¬ a ∣ s ∧
      (∀ i, z' i ∈ Submodule.span S (Set.range ρ)) ∧
      ∀ w, ∑ i, (z' i * w).trace • ρ (z i) = algebraMap S Ω s • w := by
  obtain ⟨τ, hτ, hc⟩ := h
  obtain ⟨y, z, hs⟩ : ∃ y z : Fin n × Fin n → C, ¬ a ∣ (Matrix.of fun a b => τ (y a * z b)).det := by
    by_contra! hh
    exact ha (hc a hh)
  set A := Matrix.of fun a b => τ (y a * z b)
  refine ⟨A.det, z, fun a => ∑ b, A.adjugate a b • ρ (y b), hs, fun a => Submodule.sum_mem _ fun b _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩), sum_trace_smul ?_ fun a b => ?_⟩
  · exact fun h0 => hs ((FaithfulSMul.algebraMap_eq_zero_iff S Ω).1 h0 ▸ dvd_zero a)
  · have : algebraMap S Ω ((A.adjugate * A) a b) = if a = b then algebraMap S Ω A.det else 0 := by
      rw [Matrix.adjugate_mul]
      by_cases hab : a = b <;> simp [hab]
    rw [← this, Matrix.mul_apply, map_sum, Finset.sum_mul, Matrix.trace_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [smul_mul_assoc, Matrix.trace_smul, ← map_mul, hτ, Algebra.smul_def, map_mul]
    rfl

theorem exists_smul_mem {a : S} (ha : ¬ IsUnit a) : ∃ (s : S) (z : Fin n × Fin n → C), ¬ a ∣ s ∧
    ∀ w ∈ dualOrder S ρ, s • w ∈ Submodule.span S (Set.range (ρ ∘ z)) := by
  obtain ⟨s, z, z', hs, hz', hw⟩ := h.exists_dual ha
  refine ⟨s, z, hs, fun w hm => ?_⟩
  rw [← algebraMap_smul Ω, ← hw]
  refine Submodule.sum_mem _ fun i _ => ?_
  obtain ⟨t, ht⟩ := exists_trace_mul (hz' i) hm
  rw [ht, algebraMap_smul]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

variable [IsDomain S]

theorem span_eq_top : Submodule.span Ω (Set.range ρ) = ⊤ := by
  obtain ⟨s, z, z', hs, -, hw⟩ := h.exists_dual not_isUnit_zero
  refine eq_top_iff.2 fun w _ => (Submodule.smul_mem_iff _ (s := algebraMap S Ω s) (by simpa using hs)).1 ?_
  rw [← hw]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)

variable [IsNoetherianRing S]

theorem fg : (dualOrder S ρ).FG := by
  obtain ⟨s, z, hs, hw⟩ := h.exists_smul_mem not_isUnit_zero
  refine Submodule.fg_of_fg_map_injective (LinearMap.lsmul S _ s) (fun x y hxy => ?_)
    ((Submodule.fg_span (Set.finite_range (ρ ∘ z))).of_le (Submodule.map_le_iff_le_comap.2 hw))
  refine smul_right_injective _ (r := algebraMap S Ω s) (by simpa using hs) ?_
  simpa using hxy

variable [UniqueFactorizationMonoid S]

theorem eq_hull : dualOrder S ρ = hull (Submodule.span S (Set.range ρ)) := by
  refine le_antisymm (fun w hw => ?_) fun w hw c => ?_
  · have : ∀ a : S, ¬ IsUnit a → ∃ s, ¬ a ∣ s ∧ s • w ∈ Submodule.span S (Set.range ρ) := fun a ha =>
      let ⟨s, z, hs, hz⟩ := h.exists_smul_mem ha
      ⟨s, hs, Submodule.span_mono (Set.range_comp_subset_range z ρ) (hz w hw)⟩
    exact mem_hull_iff_prime.2 ⟨by simpa using this 0 not_isUnit_zero, fun π hπ => this π hπ.2.1⟩
  · have := map_mem_hull (Matrix.traceLinearMap (Fin n) S Ω ∘ₗ LinearMap.mulRight S (ρ c))
      (P := LinearMap.range (Algebra.linearMap S Ω))
      (fun v hv => (h.span_le hv c).imp fun _ h => h.symm) hw
    rw [hull_range (f := Algebra.linearMap S Ω) (FaithfulSMul.algebraMap_injective S Ω)] at this
    exact this.imp fun _ h => h.symm

theorem mul_mem (x y : Matrix (Fin n) (Fin n) Ω) (hx : x ∈ dualOrder S ρ) (hy : y ∈ dualOrder S ρ) :
    x * y ∈ dualOrder S ρ := by
  have : Submodule.span S (Set.range ρ) ≤ (dualOrder S ρ).comap (LinearMap.mulLeft S x) :=
    Submodule.span_le.2 (Set.range_subset_iff.2 fun c c' => by simpa [mul_assoc] using hx (c * c'))
  have := map_mem_hull (LinearMap.mulLeft S x) (P := dualOrder S ρ) this (h.eq_hull ▸ hy)
  rwa [h.eq_hull, hull_hull, ← h.eq_hull] at this

def order : Subalgebra S (Matrix (Fin n) (Fin n) Ω) :=
  (dualOrder S ρ).toSubalgebra (map_one ρ ▸ h.apply_mem 1) h.mul_mem

instance instFiniteSubtypeMatrixFinMemSubalgebraOrder : Module.Finite S h.order := Module.Finite.iff_fg.2 h.fg

instance instIsReflexiveSubtypeMatrixFinMemSubalgebraOrder : Module.IsReflexive S h.order := by
  change Module.IsReflexive S (dualOrder S ρ)
  rw [h.eq_hull]
  exact isReflexive_hull Ω (h.fg.of_le h.span_le)

theorem exists_trace : ∃ tr : h.order →ₗ[S] S, ∀ z, algebraMap S Ω (tr z) = z.1.trace := by
  have : ∀ z : h.order, ∃ s, algebraMap S Ω s = z.1.trace := fun z =>
    (z.2 1).imp fun s hs => by simpa using hs.symm
  choose f hf using this
  refine ⟨⟨⟨f, fun x y => ?_⟩, fun a x => ?_⟩, hf⟩ <;> apply FaithfulSMul.algebraMap_injective S Ω
  · simp [hf]
  · simp [hf, ← Algebra.smul_def]

variable {tr : h.order →ₗ[S] S} (htr : ∀ z, algebraMap S Ω (tr z) = z.1.trace)
include htr

theorem exists_eq_trace_mul (φ : Module.Dual S h.order) : ∃ y : h.order, ∀ w, tr (y * w) = φ w := by
  obtain ⟨s, z, z', hs, hz', hw⟩ := h.exists_dual not_isUnit_zero
  let u (i) : h.order := ⟨ρ (z i), h.apply_mem _⟩
  let u' (i) : h.order := ⟨z' i, h.span_le (hz' i)⟩
  have h1 (w : h.order) : ∑ i, tr (u' i * w) • u i = s • w := Subtype.ext <| by
    push_cast
    simp only [← algebraMap_smul Ω (R := S), htr]
    exact hw w
  have h2 (w : h.order) : tr ((∑ i, φ (u i) • u' i) * w) = s * φ w := by
    simpa [Finset.sum_mul, mul_comm] using congrArg φ (h1 w)
  have h3 (w : h.order) : (((algebraMap S Ω s)⁻¹ • (∑ i, φ (u i) • u' i).1) * w.1).trace =
      algebraMap S Ω (φ w) := by
    rw [smul_mul_assoc, Matrix.trace_smul, ← Subalgebra.coe_mul, ← htr, h2, map_mul, smul_eq_mul,
      inv_mul_cancel_left₀ (by simpa using hs)]
  exact ⟨⟨_, fun c => ⟨_, h3 ⟨ρ c, h.apply_mem c⟩⟩⟩, fun w =>
    FaithfulSMul.algebraMap_injective S Ω ((htr _).trans (h3 w))⟩

theorem not_goldmanIdeal_le (q : Ideal S) [q.IsPrime]
    (hq : Module.Free (Localization.AtPrime q) (LocalizedModule q.primeCompl (dualOrder S ρ))) :
    ¬ goldmanIdeal tr ≤ q := by
  have : Module.Free (Localization.AtPrime q) (LocalizedModule q.primeCompl h.order) := hq
  obtain ⟨s, hs, k, z, φ, hφ⟩ := exists_dual_basis (M := h.order) q
  choose z' hz' using fun i => h.exists_eq_trace_mul htr (φ i)
  simp only [← hz'] at hφ
  have h1 (w) : ∑ i, ((z' i).1 * w).trace • (z i).1 = algebraMap S Ω s • w := by
    have : ∑ i, (Matrix.traceLinearMap (Fin n) Ω Ω ∘ₗ LinearMap.mulLeft Ω (z' i).1).smulRight (z i).1 =
        algebraMap S Ω s • LinearMap.id := LinearMap.ext_on_range h.span_eq_top fun c => by
      have := congrArg Subtype.val (hφ ⟨ρ c, h.apply_mem c⟩)
      push_cast at this
      simp only [← algebraMap_smul Ω (R := S), htr] at this
      simpa using this
    simpa using LinearMap.congr_fun this w
  refine fun hle => hs (hle ⟨Fin k, inferInstance, z, z', fun w => ⟨Subtype.ext ?_, hφ w⟩⟩)
  push_cast
  rw [sum_mul_mul h1, ← htr, ← map_mul, algebraMap_smul]

end IsUnramified

open TensorProduct in
theorem hasTrace_of_dual_basis [IsDomain S] {M ι : Type} [AddCommGroup M] [Module S M]
    [Module.Finite S M] [Fintype ι] {z : ι → M} {φ : ι → Module.Dual S M} {s t : S} (hs : s ≠ 0)
    (h : ∀ w, ∑ i, φ i w • z i = s • w) {f : Module.End S M} (ht : ∑ i, φ i (f (z i)) = s * t) :
    HasTrace f t := by
  have : s • f.baseChange (FractionRing S) =
      ∑ i, ((φ i).baseChange (FractionRing S)).smulRight ((1 : FractionRing S) ⊗ₜ[S] f (z i)) := by
    ext w
    simpa [tmul_sum] using congrArg (fun v => (1 : FractionRing S) ⊗ₜ[S] f v) (h w).symm
  refine mul_left_cancel₀ (a := algebraMap S _ s) (by simpa using hs) ?_
  rw [← map_mul, ← ht, ← Algebra.smul_def, ← LinearMap.map_smul_of_tower, this]
  simp [Algebra.smul_def]

theorem exists_module [IsDomain S] [CharZero S] [IsNoetherianRing S] [UniqueFactorizationMonoid S]
    {O : Type} [Ring O] [Algebra S O] [Module.Finite S O] [Module.IsReflexive S O] {tr : O →ₗ[S] S}
    (hc : ∀ a b, tr (a * b) = tr (b * a)) (hg : goldmanIdeal tr ≠ ⊥) (h : IsSplitAt tr ⊥) :
    ∃ (M : Type) (_ : AddCommGroup M) (_ : Module S M) (f : O →ₐ[S] Module.End S M),
      Module.Finite S M ∧ Module.IsReflexive S M ∧ tr 1 = Module.finrank S M ∧
        ∀ a, HasTrace (f a) (tr a) := by
  obtain ⟨s, ⟨ι, _, z, z', hz⟩, hs⟩ := (Submodule.ne_bot_iff _).1 hg
  obtain ⟨e, he, hee⟩ := h
  have hee : e * e = tr e • e := by simpa [sub_eq_zero] using hee 1
  let M := LinearMap.ker (LinearMap.mulRight S e - tr e • LinearMap.id)
  have hM (v : O) : v ∈ M ↔ v * e = tr e • v := sub_eq_zero
  let f : O →ₐ[S] Module.End S M :=
    { toFun a := (LinearMap.mulLeft S a).restrict fun v hv =>
        (hM _).2 (by simp [mul_assoc, (hM v).1 hv])
      map_one' := LinearMap.ext fun _ => Subtype.ext (one_mul _)
      map_mul' _ _ := LinearMap.ext fun _ => Subtype.ext (mul_assoc _ _ _)
      map_zero' := LinearMap.ext fun _ => Subtype.ext (zero_mul _)
      map_add' _ _ := LinearMap.ext fun _ => Subtype.ext (add_mul _ _ _)
      commutes' a := LinearMap.ext fun v => Subtype.ext (Algebra.smul_def a v.1).symm }
  have hf (a : O) : HasTrace (f a) (tr a) := by
    refine hasTrace_of_dual_basis (z := fun i => f (z i) ⟨e, (hM e).2 hee⟩)
      (φ := fun i => tr ∘ₗ LinearMap.mulLeft S (z' i) ∘ₗ M.subtype) (mul_ne_zero hs he)
      (fun w => Subtype.ext ?_) ?_
    · have := congrArg (· * e) (hz w).2
      simp only [Finset.sum_mul, smul_mul_assoc, (hM w).1 w.2, smul_smul] at this
      push_cast
      exact this
    · change ∑ i, tr (z' i * (a * (z i * e))) = _
      simpa [Finset.mul_sum, hc (z' _), mul_assoc] using congrArg (fun x => tr (a * x)) (hz e).1
  refine ⟨M, _, _, f, inferInstance, ReflexiveModule.ker _, ?_, hf⟩
  refine IsFractionRing.injective S (FractionRing S) ((hf 1).symm.trans ?_)
  rw [map_one, LinearMap.baseChange_one, LinearMap.trace_one, map_natCast,
    (TensorProduct.isBaseChange S M (FractionRing S)).finrank_eq]

end MainClauses.AnabelianReciprocity.Tower.Cyclic.Order
