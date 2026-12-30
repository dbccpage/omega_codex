import Gln.AnabelianGeometry.CoveringTowers.Algebra.Burnside
import Gln.AnabelianGeometry.CoveringTowers.Forms.Clifford.Mean

set_option autoImplicit false

noncomputable section

namespace MainClauses.AnabelianReciprocity.Tower.Clifford

open Matrix

variable {E K ι : Type} [Group E] [Field K] [Fintype ι] {H N : Subgroup E} {t t' : E → K}

theorem exists_splitting {π : Matrix ι ι K} (h : π * π = π) :
    ∃ (n : ℕ) (A : Matrix ι (Fin n) K) (B : Matrix (Fin n) ι K), A * B = π ∧ B * A = 1 := by
  classical
  let b := Module.finBasis K (LinearMap.range (toLin' π))
  refine ⟨_, LinearMap.toMatrix b (Pi.basisFun K ι) (Submodule.subtype _),
    LinearMap.toMatrix (Pi.basisFun K ι) b (toLin' π).rangeRestrict, ?_, ?_⟩
  · simp [← LinearMap.toMatrix_comp]
  · rw [← LinearMap.toMatrix_comp, ← LinearMap.toMatrix_id b]
    refine congrArg _ (LinearMap.ext ?_)
    rintro ⟨_, v, rfl⟩
    exact Subtype.ext (by simp [h])

section Projector

variable {U : Type} [Group U] [TopologicalSpace U] [IsTopologicalGroup U] [CharZero K]

def projector (χ : U →* K) (m : U → Matrix ι ι K) : Matrix ι ι K := mean fun u => χ u⁻¹ • m u

variable {χ : U →* K} {m : U → Matrix ι ι K} (hχ : IsLocallyConstant χ) (hm : IsLocallyConstant m)

include hχ hm

omit [Fintype ι] [CharZero K] in
theorem isLocallyConstant_twist : IsLocallyConstant fun u => χ u⁻¹ • m u :=
  (hχ.comp_continuous continuous_inv).comp₂ hm (· • ·)

variable [CompactSpace U]

theorem mul_projector (h : ∀ a b, m (a * b) = m a * m b) (u : U) :
    m u * projector χ m = χ u • projector χ m := by
  have hl := isLocallyConstant_twist hχ hm
  rw [projector, mul_mean hl, map_mean hl (χ u • ·) (smul_add _), eq_comm, ← mean_comp_mul_left _ u]
  refine mean_congr fun x => ?_
  rw [smul_smul, mul_comm, ← map_mul]
  simp [h]

theorem projector_mul {M : Matrix ι ι K} (h : ∀ u, m u * M = χ u • M) : projector χ m * M = M := by
  rw [projector, mean_mul (isLocallyConstant_twist hχ hm)]
  simp only [Matrix.smul_mul, h, smul_smul, ← map_mul, inv_mul_cancel, map_one, one_smul, mean_const]

theorem exists_multiplicity (h : ∀ a b, m (a * b) = m a * m b) :
    ∃ n : ℕ, mean (fun u => χ u⁻¹ * (m u).trace) = n ∧
      ∀ v, (∀ u, m u *ᵥ v = χ u • v) → n = 0 → v = 0 := by
  obtain ⟨n, A, B, hA, hB⟩ := exists_splitting (projector_mul hχ hm (mul_projector hχ hm h))
  refine ⟨n, ?_, ?_⟩
  · have := trace_mul_comm A B
    rw [hA, hB, projector, trace_mean (isLocallyConstant_twist hχ hm)] at this
    simpa using this
  · rintro v hv rfl
    have := projector_mul hχ hm (M := of fun i _ => v i) fun u => ext fun i _ => congrFun (hv u) i
    rw [← hA, Subsingleton.elim B 0, Matrix.mul_zero, Matrix.zero_mul] at this
    exact funext fun i => (congrFun₂ this i i).symm

end Projector

section Extend

variable [DecidableEq ι] (r : H →* Matrix ι ι K) {a b : E}

def extendRep : E → Matrix ι ι K := Function.extend Subtype.val r 0

theorem extendRep_of_mem (h : a ∈ H) : extendRep r a = r ⟨a, h⟩ := Function.extend_val_apply h

theorem extendRep_of_notMem (h : a ∉ H) : extendRep r a = 0 := Function.extend_val_apply' h

@[simp]
theorem extendRep_one : extendRep r 1 = 1 := (extendRep_of_mem r H.one_mem).trans r.map_one

theorem extendRep_mul (h : a ∈ H ∨ b ∈ H) : extendRep r (a * b) = extendRep r a * extendRep r b := by
  by_cases ha : a ∈ H <;> by_cases hb : b ∈ H
  · rw [extendRep_of_mem r ha, extendRep_of_mem r hb, ← map_mul]
    exact extendRep_of_mem r _
  · simp [extendRep_of_notMem, H.mul_mem_cancel_left ha, hb]
  · simp [extendRep_of_notMem, H.mul_mem_cancel_right hb, ha]
  · tauto

theorem extend_trace (a : E) :
    Function.extend Subtype.val (fun e => (r e).trace) 0 a = (extendRep r a).trace := by
  by_cases h : a ∈ H
  · rw [Function.extend_val_apply h, extendRep_of_mem r h]
  · simp [Function.extend_val_apply' h, extendRep_of_notMem r h]

theorem trace_extendRep_conj (h : a ∈ H) (b : E) :
    (extendRep r (a⁻¹ * b * a)).trace = (extendRep r b).trace := by
  rw [extendRep_mul r (.inr h), trace_mul_comm, ← extendRep_mul r (.inl h), mul_inv_cancel_left]

theorem continuous_extendRep [TopologicalSpace E] [IsTopologicalGroup E]
    [TopologicalSpace (Matrix ι ι K)] (hH : IsOpen (H : Set E)) (hr : Continuous r) :
    Continuous (extendRep r) := by
  refine continuous_iff_continuousAt.2 fun a => ?_
  by_cases h : a ∈ H
  · exact (hH.isOpenEmbedding_subtypeVal.continuousAt_iff (x := ⟨a, h⟩)).1
      (hr.congr fun x => (extendRep_of_mem r x.2).symm).continuousAt
  · exact Filter.EventuallyEq.continuousAt (y := 0) (Filter.mem_of_superset
      ((H.isClosed_of_isOpen hH).compl_mem_nhds h) fun _ => extendRep_of_notMem r)

end Extend

variable (H t) in
def induce (e : E) : K := ∑ᶠ h : E ⧸ H, t (h.out⁻¹ * e * h.out)

omit [Field K] in
theorem apply_conj_out (ht : ∀ h ∈ H, ∀ e, t (h⁻¹ * e * h) = t e) (a e : E) :
    t ((a : E ⧸ H).out⁻¹ * e * (a : E ⧸ H).out) = t (a⁻¹ * e * a) :=
  apply_out (f := fun a => t (a⁻¹ * e * a))
    (fun h hh a => by simpa [mul_assoc] using ht h hh (a⁻¹ * e * a)) a

theorem induce_conj (ht : ∀ h ∈ H, ∀ e, t (h⁻¹ * e * h) = t e) (a e : E) :
    induce H t (a⁻¹ * e * a) = induce H t e :=
  finsum_eq_of_bijective _ (MulAction.bijective a) fun h => QuotientGroup.induction_on h fun h => by
    simp only [MulAction.Quotient.smul_mk, apply_conj_out ht]
    simp [mul_assoc]

variable [TopologicalSpace E] [TopologicalSpace K]

variable (H N t) in
def IsCharacter : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (m : E → Matrix ι ι K), Continuous m ∧
    (∀ a ∈ H, ∀ b ∈ H, m (a * b) = m a * m b) ∧ (∀ x ∈ H, x ∈ N → m x = m 1) ∧
    ∀ e ∈ H, t e = (m e).trace

theorem isCharacter_extend [IsTopologicalGroup E] [DecidableEq ι] (hH : IsOpen (H : Set E))
    (r : H →* Matrix ι ι K) (hr : Continuous r) (hN : ∀ x : H, x.1 ∈ N → r x = 1) :
    IsCharacter H N (Function.extend Subtype.val (fun e => (r e).trace) 0) :=
  ⟨ι, _, extendRep r, continuous_extendRep r hH hr, fun _ h _ _ => extendRep_mul r (.inl h),
    fun _ h hx => by rw [extendRep_of_mem r h, hN _ hx, extendRep_one], fun e _ => extend_trace r e⟩

namespace IsCharacter

theorem comp {E' : Type} [Group E'] [TopologicalSpace E'] (h : IsCharacter H N t) (f : E' →ₜ* E)
    {H' N' : Subgroup E'} (hH : ∀ x ∈ H', f x ∈ H) (hN : ∀ x ∈ N', f x ∈ N) :
    IsCharacter H' N' fun e => t (f e) := by
  obtain ⟨ι, _, m, hc, hm, h1, ht⟩ := h
  exact ⟨ι, _, m ∘ f, hc.comp f.continuous, fun a ha b hb => by simp [hm, hH, ha, hb],
    fun x hx hn => by simpa using h1 _ (hH x hx) (hN x hn), fun e he => ht _ (hH e he)⟩

theorem add (h : IsCharacter H N t) (h' : IsCharacter H N t') : IsCharacter H N (t + t') := by
  obtain ⟨ι, _, m, hc, hm, h1, ht⟩ := h
  obtain ⟨ι', _, m', hc', hm', h1', ht'⟩ := h'
  exact ⟨ι ⊕ ι', inferInstance, fun e => fromBlocks (m e) 0 0 (m' e), by fun_prop,
    fun a ha b hb => by simp [fromBlocks_multiply, hm a ha b hb, hm' a ha b hb],
    fun x hx hn => by simp only [h1 x hx hn, h1' x hx hn], fun e he => by simp [ht e he, ht' e he, trace]⟩

theorem sum {κ : Type} {s : Finset κ} {t : κ → E → K} (h : ∀ i ∈ s, IsCharacter H N (t i)) :
    IsCharacter H N fun e => ∑ i ∈ s, t i e := by
  rw [← Finset.sum_fn]
  have : IsCharacter H N (0 : E → K) := ⟨Empty, inferInstance, 0, continuous_const, by simp⟩
  exact Finset.sum_induction t (IsCharacter H N ·) (fun _ _ => add) this h

theorem dual [IsTopologicalGroup E] (h : IsCharacter H N t) : IsCharacter H N fun e => t e⁻¹ := by
  obtain ⟨ι, _, m, hc, hm, h1, ht⟩ := h
  exact ⟨ι, _, fun e => (m e⁻¹)ᵀ, by fun_prop, fun a ha b hb => by simp [hm, ha, hb],
    fun x hx hn => by simp [h1 _ (inv_mem hx) (inv_mem hn)], fun e he => ht _ (inv_mem he)⟩

variable [IsTopologicalRing K]

theorem mul (h : IsCharacter H N t) (h' : IsCharacter H N t') :
    IsCharacter H N fun e => t e * t' e := by
  obtain ⟨ι, _, m, hc, hm, h1, ht⟩ := h
  obtain ⟨ι', _, m', hc', hm', h1', ht'⟩ := h'
  exact ⟨ι × ι', inferInstance, fun e => kroneckerMap (· * ·) (m e) (m' e),
    continuous_matrix fun _ _ => (hc.matrix_elem _ _).mul (hc'.matrix_elem _ _),
    fun a ha b hb => by simp only [mul_kronecker_mul, hm a ha b hb, hm' a ha b hb],
    fun x hx hn => by simp only [h1 x hx hn, h1' x hx hn],
    fun e he => by simp only [ht e he, ht' e he, trace_kronecker]⟩

theorem exists_rep (h : IsCharacter H N t) : ∃ (n : ℕ) (r : H →ₜ* Matrix (Fin n) (Fin n) K),
    (∀ x : H, x.1 ∈ N → r x = 1) ∧ ∀ e : H, t e = (r e).trace := by
  obtain ⟨ι, _, m, hc, hm, h1, ht⟩ := h
  have hπ (e : H) : m 1 * m e = m e := by rw [← hm 1 H.one_mem e e.2, one_mul]
  obtain ⟨n, A, B, hA, hB⟩ := exists_splitting (π := m 1) (hπ 1)
  have one : B * m 1 * A = 1 := by rw [← hA, ← Matrix.mul_assoc, hB, Matrix.one_mul, hB]
  refine ⟨n, ⟨⟨⟨fun e => B * m e * A, one⟩, fun a b => ?_⟩, by dsimp; fun_prop⟩,
    fun x hx => by rwa [← h1 x x.2 hx] at one, fun e => ?_⟩
  · show B * m (a * b) * A = B * m a * A * (B * m b * A)
    conv_lhs => rw [hm a a.2 b b.2, ← hπ b, ← hA]
    simp only [Matrix.mul_assoc]
  · show _ = (B * m e * A).trace
    rw [trace_mul_cycle, hA, hπ, ht e e.2]

theorem eq_zero_or_eq_zero [CharZero K] (h : IsCharacter H N t) (h' : IsCharacter H N t') {n : ℕ}
    (r : H →* Matrix (Fin n) (Fin n) K) (hr : Submodule.span K (Set.range r) = ⊤)
    (ht : ∀ e : H, t e + t' e = (r e).trace) : t 1 = 0 ∨ t' 1 = 0 := by
  obtain ⟨a, A, -, hA⟩ := h.exists_rep
  obtain ⟨b, B, -, hB⟩ := h'.exists_rep
  simp only [hA, hB] at ht
  obtain rfl : a + b = n := Nat.cast_injective (R := K) (by simpa using ht 1)
  obtain _ | a := a
  · exact .inl (by simpa using hA 1)
  obtain _ | b := b
  · exact .inr (by simpa using hB 1)
  let σ := finSumFinEquiv (m := a + 1) (n := b + 1)
  have := Burnside.span_eq_top_of_trace_eq r
    ⟨⟨fun e => reindex σ σ (fromBlocks (A e) 0 0 (B e)), by simp⟩, by simp [fromBlocks_multiply]⟩ hr
    fun e => by rw [← ht, trace, ← σ.sum_comp]; simp [trace]
  have : entryLinearMap K K (σ (.inl 0)) (σ (.inr 0)) = 0 := LinearMap.ext_on_range this (by simp)
  simpa using LinearMap.congr_fun this (of fun _ _ => 1)

variable [IsTopologicalGroup E]

protected theorem induce [Finite (E ⧸ H)] [hN : N.Normal] (h : IsCharacter H N t)
    (hH : IsOpen (H : Set E)) (hle : N ≤ H) (h0 : ∀ e ∉ H, t e = 0) : IsCharacter ⊤ N (induce H t) := by
  have := Fintype.ofFinite (E ⧸ H)
  obtain ⟨n, ⟨r, hr⟩, h1, ht⟩ := h.exists_rep
  have key (a b : E) : extendRep r (a * b) =
      ∑ c : E ⧸ H, extendRep r (a * c.out) * extendRep r (c.out⁻¹ * b) := by
    have (c : E ⧸ H) : c.out⁻¹ * b ∈ H ↔ c = b := by rw [← QuotientGroup.eq, QuotientGroup.out_eq']
    rw [Fintype.sum_eq_single (b : E ⧸ H) fun c hc => by
      rw [extendRep_of_notMem r (mt (this c).1 hc), mul_zero],
      ← extendRep_mul r (.inr ((this _).2 rfl)), mul_assoc, mul_inv_cancel_left]
  refine ⟨(E ⧸ H) × Fin n, inferInstance,
    fun e => of fun i j => extendRep r (i.1.out⁻¹ * e * j.1.out) i.2 j.2,
    continuous_matrix fun i j => ((continuous_extendRep r hH hr).comp (by fun_prop)).matrix_elem _ _,
    fun a _ b _ => ext fun i j => ?_, fun x _ hx => ext fun i j => ?_, fun e _ => ?_⟩
  · simpa only [of_apply, Matrix.sum_apply, Matrix.mul_apply, Fintype.sum_prod_type, mul_assoc] using
      congrFun₂ (key (i.1.out⁻¹ * a) (b * j.1.out)) i.2 j.2
  · have hx := hN.conj_mem' x hx i.1.out
    have := extendRep_mul r (b := i.1.out⁻¹ * j.1.out) (.inl (hle hx))
    rw [extendRep_of_mem r (hle hx), show r _ = 1 from h1 _ hx] at this
    simpa [mul_assoc] using congrFun₂ this i.2 j.2
  · have (e : E) : t e = (extendRep r e).trace := by
      by_cases he : e ∈ H
      · exact extendRep_of_mem r he ▸ ht ⟨e, he⟩
      · rw [h0 e he, extendRep_of_notMem r he, trace_zero]
    simp [induce, finsum_eq_sum_of_fintype, this, trace, Fintype.sum_prod_type]

theorem eigenspace [CharZero K] (h : IsCharacter H N t) {U S : Subgroup E} [CompactSpace U]
    (hU : U ≤ H) (hS : S ≤ H) (hN : IsOpen (N.subgroupOf U : Set U)) {χ : U →* K}
    (hχ : IsLocallyConstant χ) (hfix : ∀ e ∈ S, ∀ u : U, ∃ u' : U, u * e = e * u' ∧ χ u' = χ u) :
    IsCharacter S (χ.ker.map U.subtype) fun e => mean fun u : U => χ u⁻¹ * t (u * e) := by
  obtain ⟨ι, _, m, hc, hm, h1, ht⟩ := h
  have hmU (a b : U) : m ↑(a * b) = m a * m b := hm _ (hU a.2) _ (hU b.2)
  have hl : IsLocallyConstant fun u : U => m u := isLocallyConstant_of_le_periods hN fun n hn x => by
    simpa only [hmU, h1 n (hU n.2) hn, mul_one, Subgroup.coe_one] using (hmU x 1).symm
  have hπ := mul_projector hχ hl hmU
  refine ⟨ι, ‹_›, fun e => m e * projector χ fun u => m u, by fun_prop, fun a ha b hb => ?_, ?_,
    fun e he => ?_⟩ <;> dsimp only
  · rw [hm a (hS ha) b (hS hb), mul_assoc, mul_assoc, projector_mul hχ hl fun u => ?_]
    obtain ⟨u', hu, hu'⟩ := hfix b hb u
    rw [← mul_assoc, ← hm _ (hU u.2) _ (hS hb), hu, hm _ (hS hb) _ (hU u'.2), mul_assoc, hπ, hu',
      Matrix.mul_smul]
  · rintro _ - ⟨u, hu : χ u = 1, rfl⟩
    exact (hπ u).trans (.trans (by rw [hu, map_one]) (hπ 1).symm)
  · rw [projector, trace_mul_mean (isLocallyConstant_twist hχ hl)]
    refine mean_congr fun u => ?_
    rw [ht _ (mul_mem (hU u.2) (hS he)), hm _ (hU u.2) _ (hS he), trace_mul_comm, Matrix.mul_smul,
      trace_smul, smul_eq_mul]

end IsCharacter

end MainClauses.AnabelianReciprocity.Tower.Clifford
