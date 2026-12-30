import Gln.AnabelianGeometry.CoveringTowers.Crowell.Fibre
import Gln.AnabelianGeometry.CoveringTowers.First.Derivations

set_option autoImplicit false

noncomputable section

namespace MainClauses.AnabelianReciprocity.Tower.First

open Matrix Iwasawa

section PowerSpan

variable (R : Type) {M : Type} [CommRing R] [AddCommGroup M] [Module R M] (p q : ℕ) (S : Set M)

def powerSpan : AddSubgroup M where
  carrier := {f | ∃ f' : M, f + p • f' ∈ AddSubgroup.closure {x | ∃ a : R, ∃ y ∈ S, x = a ^ q • y}}
  zero_mem' := ⟨0, by simp⟩
  add_mem' := fun ⟨f, hf⟩ ⟨f', hf'⟩ => ⟨f + f', by rw [smul_add, add_add_add_comm]; exact add_mem hf hf'⟩
  neg_mem' := fun ⟨f, hf⟩ => ⟨-f, by rw [smul_neg, ← neg_add]; exact neg_mem hf⟩

variable {R p q S}

theorem nsmul_mem_powerSpan (f : M) : p • f ∈ powerSpan R p q S := ⟨-f, by simp⟩

theorem subset_powerSpan {f : M} (h : f ∈ S) : f ∈ powerSpan R p q S :=
  ⟨0, AddSubgroup.subset_closure ⟨1, f, h, by simp⟩⟩

theorem map_mem_powerSpan (u : M →+ M) (hu : ∀ a : R, ∀ y ∈ S, ∃ c : R, ∃ z ∈ S, u (a ^ q • y) = c ^ q • z)
    {f : M} (h : f ∈ powerSpan R p q S) : u f ∈ powerSpan R p q S := by
  obtain ⟨f', h⟩ := h
  refine ⟨u f', ?_⟩
  rw [← map_nsmul, ← map_add]
  refine AddSubgroup.mem_comap.1 ((AddSubgroup.closure_le _).2 ?_ h)
  rintro _ ⟨a, y, hy, rfl⟩
  exact AddSubgroup.subset_closure (hu a y hy)

theorem pow_smul_mem_powerSpan (c : R) {f : M} (h : f ∈ powerSpan R p q S) :
    c ^ q • f ∈ powerSpan R p q S :=
  map_mem_powerSpan (DistribSMul.toAddMonoidHom M (c ^ q))
    (fun a y hy => ⟨c * a, y, hy, by simp [mul_pow, mul_smul]⟩) h

end PowerSpan

variable {p g : ℕ} [Fact p.Prime] {E : ProfiniteGrp.{0}} {T : Type} [CommGroup T] [TopologicalSpace T]
  [IsFree p T]

variable (p T) in
theorem exists_sum_pow_mul (j : ℕ) : ∃ (κ : Type) (_ : Fintype κ) (B : κ → Iwasawa p T),
    ∀ a, ∃ c : κ → Iwasawa p T, reduce p T a = ∑ i, reduce p T (c i) ^ p ^ j * reduce p T (B i) := by
  induction j with
  | zero => exact ⟨Unit, inferInstance, 1, fun a => ⟨fun _ => a, by simp⟩⟩
  | succ j ih =>
    obtain ⟨κ, _, B, hB⟩ := ih
    choose d hd using exists_dvd_sub_sum_pow_mul (IsFree.isBasis p T)
    refine ⟨κ × (Fin (IsFree.rank p T) → Fin p), inferInstance,
      fun i => Iwasawa.of p (∏ l, IsFree.basis p T l ^ (i.2 l : ℕ)) ^ p ^ j * B i.1, fun a => ?_⟩
    obtain ⟨c, hc⟩ := hB a
    refine ⟨fun i => d (c i.1) i.2, ?_⟩
    rw [hc, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [sub_eq_zero.1 ((map_sub _ _ _).symm.trans (reduce_eq_zero.2 (hd (c i)))), map_sum,
      sum_pow_char_pow, Finset.sum_mul]
    refine Finset.sum_congr rfl fun n _ => ?_
    simp only [map_mul, map_pow]
    ring

variable (L : Type) [Field L] [Algebra (Reduced p T) L] [IsFractionRing (Reduced p T) L]

variable (p T) in
def genericPoint : Iwasawa p T →+* L := (algebraMap (Reduced p T) L).comp (reduce p T)

variable {L}

omit [IsFree p T] in
theorem genericPoint_eq_zero {a : Iwasawa p T} : genericPoint p T L a = 0 ↔ (p : Iwasawa p T) ∣ a :=
  IsFractionRing.to_map_eq_zero_iff.trans reduce_eq_zero

variable (p T) in
omit [IsFree p T] in
theorem exists_genericPoint_mul (x : L) :
    ∃ s a, genericPoint p T L s ≠ 0 ∧ genericPoint p T L s * x = genericPoint p T L a := by
  obtain ⟨⟨a, s, hs⟩, h⟩ := IsLocalization.surj (nonZeroDivisors (Reduced p T)) x
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective s
  exact ⟨s, a, (IsLocalization.map_units L ⟨_, hs⟩).ne_zero, (mul_comm _ _).trans h⟩

variable {K : Crowell p T} (F : K.Fibre (genericPoint p T L))
  {S : Set (Module.End (Iwasawa p T) K.module)} {j : ℕ}

theorem exists_eq_nsmul {f : Module.End (Iwasawa p T) K.module} (h : F.matrix f = 0) :
    ∃ f' : Module.End (Iwasawa p T) K.module, f = p • f' := by
  choose w hw using fun v => K.exists_eq_smul_of_dvd (a := p) (v := f v) fun l => by
    have : f * l.smulRight v = l.smulRight (f v) := by ext; simp
    rw [← genericPoint_eq_zero (L := L), ← K.trace_smulRight, ← F.trace_matrix, ← this, map_mul, h,
      zero_mul, trace_zero]
  have hinj := smul_right_injective K.module (prime_p p T).ne_zero
  refine ⟨⟨⟨w, fun v v' => hinj ?_⟩, fun a v => hinj ?_⟩,
    LinearMap.ext fun v => (hw v).trans (Nat.cast_smul_eq_nsmul ..)⟩
  · simp only [smul_add, ← hw, map_add]
  · change _ • w (a • v) = _ • a • w v
    rw [smul_comm, ← hw, ← hw, map_smul]

theorem exists_conductor
    (h : AddSubgroup.closure {x | ∃ a : L, ∃ y ∈ F.matrix '' S, x = a ^ p ^ j • y} = ⊤) :
    ∃ s : Iwasawa p T, ¬(p : Iwasawa p T) ∣ s ∧
      ∀ f : Module.End (Iwasawa p T) K.module, s ^ p ^ j • f ∈ powerSpan (Iwasawa p T) p (p ^ j) S := by
  have h1 (Y) : ∃ s, genericPoint p T L s ≠ 0 ∧ ∃ f ∈ powerSpan (Iwasawa p T) p (p ^ j) S,
      F.matrix f = genericPoint p T L s ^ p ^ j • Y := by
    have hY := h.ge (AddSubgroup.mem_top Y)
    induction hY using AddSubgroup.closure_induction with
    | mem Y hY =>
      obtain ⟨x, _, ⟨f, hf, rfl⟩, rfl⟩ := hY
      obtain ⟨s, a, hs, ha⟩ := exists_genericPoint_mul p T x
      exact ⟨s, hs, _, pow_smul_mem_powerSpan a (subset_powerSpan hf), by
        rw [F.matrix_smul, map_pow, ← ha, mul_pow, mul_smul]⟩
    | zero => exact ⟨1, by simp, 0, zero_mem _, by simp⟩
    | add Y Y' _ _ hY hY' =>
      obtain ⟨s, hs, f, hf, e⟩ := hY
      obtain ⟨s', hs', f', hf', e'⟩ := hY'
      refine ⟨s * s', by simp [hs, hs'], _,
        add_mem (pow_smul_mem_powerSpan s' hf) (pow_smul_mem_powerSpan s hf'), ?_⟩
      simp only [map_add, F.matrix_smul, e, e', map_pow, map_mul]
      module
    | neg Y _ hY =>
      obtain ⟨s, hs, f, hf, e⟩ := hY
      exact ⟨s, hs, -f, neg_mem hf, by simp [e]⟩
  have h2 {f f'} (hf : f' ∈ powerSpan (Iwasawa p T) p (p ^ j) S) (e : F.matrix f = F.matrix f') :
      f ∈ powerSpan (Iwasawa p T) p (p ^ j) S := by
    obtain ⟨u, hu⟩ := exists_eq_nsmul F (f := f - f') (by rw [map_sub, e, sub_self])
    rw [sub_eq_iff_eq_add.1 hu]
    exact add_mem (nsmul_mem_powerSpan u) hf
  obtain ⟨κ, _, B, hB⟩ := exists_sum_pow_mul p T j
  obtain ⟨m, u, hu⟩ := Module.Finite.exists_fin (R := Iwasawa p T) (M := Module.End (Iwasawa p T) K.module)
  choose s hs v hv e using fun i : Fin m × κ => h1 (F.matrix (B i.2 • u i.1))
  choose d hd using fun i => Finset.dvd_prod_of_mem s (Finset.mem_univ i)
  refine ⟨∏ i, s i, ?_, fun f => ?_⟩
  · rw [← genericPoint_eq_zero (L := L), map_prod]
    exact Finset.prod_ne_zero_iff.2 fun i _ => hs i
  obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 (hu.ge (Submodule.mem_top (x := f)))
  rw [Finset.smul_sum]
  refine sum_mem fun l _ => ?_
  obtain ⟨c, hc⟩ := hB (a l)
  have hc' : genericPoint p T L (a l) = ∑ i, genericPoint p T L (c i) ^ p ^ j * genericPoint p T L (B i) := by
    simp only [genericPoint, RingHom.comp_apply, hc, map_sum, map_mul, map_pow]
  refine h2 (sum_mem (t := .univ) fun i _ => pow_smul_mem_powerSpan (c i * d (l, i)) (hv (l, i))) ?_
  rw [F.matrix_smul, F.matrix_smul, hc', Finset.sum_smul, Finset.smul_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [hd (l, i), F.matrix_smul, e, map_pow, map_mul]
  module

theorem exists_conductor_notMem {ρ : FullRepresentation p g E}
    {b : T ≃ₜ* Multiplicative (Fin g ⊕ Fin g → ℤ_[p])} {α : E → T →ₜ* T}
    (hα : ∀ e x, (b (α e x)).toAdd = ρ.hom e *ᵥ (b x).toAdd)
    (hS : ∀ e, ∃ u : Module.End (Iwasawa p T) K.module ≃+* Module.End (Iwasawa p T) K.module,
      (∀ (a : Iwasawa p T) f, u (a • f) = Iwasawa.map p (α e) a • u f) ∧ Set.MapsTo u S S)
    (h : AddSubgroup.closure {x | ∃ a : L, ∃ y ∈ F.matrix '' S, x = a ^ p ^ j • y} = ⊤)
    {q : Ideal (Iwasawa p T)} [q.IsPrime] (hp : (p : Iwasawa p T) ∈ q) (hq : ¬q.IsMaximal) : ∃ s ∉ q,
      ∀ f : Module.End (Iwasawa p T) K.module, s ^ p ^ j • f ∈ powerSpan (Iwasawa p T) p (p ^ j) S := by
  let I := Ideal.span {s : Iwasawa p T |
    ∀ f : Module.End (Iwasawa p T) K.module, s ^ p ^ j • f ∈ powerSpan (Iwasawa p T) p (p ^ j) S}
  have hI (e) : I ≤ I.comap (Iwasawa.map p (α e)) := Ideal.span_le.2 fun s hs => Ideal.subset_span <| by
    obtain ⟨u, hu, huS⟩ := hS e
    refine u.surjective.forall.2 fun f => ?_
    rw [← map_pow, ← hu]
    exact map_mem_powerSpan u.toAddMonoidHom
      (fun a y hy => ⟨Iwasawa.map p (α e) a, _, huS hy, (hu _ _).trans (by rw [map_pow])⟩) (hs f)
  obtain ⟨s, hs, hs'⟩ := exists_conductor F h
  by_contra hne
  exact hq ((IsVirtuallyStable.of_full (I := I) ρ hα fun e _ ha => hI e ha).isMaximal_of_le
    (fun hle => hs (Ideal.mem_span_singleton.1 (hle (Ideal.subset_span hs')))) hp
    (Ideal.span_le.2 fun s hs => by_contra fun hsq => hne ⟨s, hsq, hs⟩))

theorem exists_pow_smul_add_mem_span (h : ∀ q : Ideal (Iwasawa p T), q.IsPrime → (p : Iwasawa p T) ∈ q →
      ¬q.IsMaximal → ∃ s ∉ q,
        ∀ f : Module.End (Iwasawa p T) K.module, s • f ∈ powerSpan (Iwasawa p T) p 1 S)
    (s : Iwasawa p T) (hs : s ∈ augmentationIdeal p T) : ∃ N : ℕ, ∀ f : Module.End (Iwasawa p T) K.module,
      ∃ f' : Module.End (Iwasawa p T) K.module, s ^ N • f + p • f' ∈ Submodule.span (Iwasawa p T) S := by
  let I : Ideal (Iwasawa p T) :=
    { carrier := {s | ∀ f : Module.End (Iwasawa p T) K.module, s • f ∈ powerSpan (Iwasawa p T) p 1 S}
      zero_mem' := fun f => by rw [zero_smul]; exact zero_mem _
      add_mem' := fun h h' f => by rw [add_smul]; exact add_mem (h f) (h' f)
      smul_mem' := fun c s h f => by rw [smul_eq_mul, mul_comm, mul_smul]; exact h _ }
  obtain ⟨N, hN⟩ : s ∈ I.radical := by
    rw [Ideal.radical_eq_sInf]
    refine Ideal.mem_sInf.2 fun q ⟨hle, hq⟩ => ?_
    have : q.IsMaximal := by_contra fun hm => by
      obtain ⟨s, hs, hs'⟩ := h q hq
        (hle fun f => by rw [Nat.cast_smul_eq_nsmul]; exact nsmul_mem_powerSpan f) hm
      exact hs (hle hs')
    exact IsLocalRing.eq_maximalIdeal this ▸ (augmentationIdeal_lt_maximalIdeal p T).le hs
  refine ⟨N, fun f => (hN f).imp fun f' hf' =>
    (AddSubgroup.closure_le (Submodule.span (Iwasawa p T) S).toAddSubgroup).2 ?_ hf'⟩
  rintro _ ⟨a, y, hy, rfl⟩
  exact Submodule.smul_mem _ _ (Submodule.subset_span hy)

end MainClauses.AnabelianReciprocity.Tower.First
