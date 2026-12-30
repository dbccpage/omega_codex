import Mathlib
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.InnerAction.TraceNilpotent
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.InnerAction.TranslationRepresentation
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ArtinAllFieldsProofs.ComplexesToMatrices

section
variable {O : Type*} {K L : Type} [CommRing K] [CommRing L] {n : Type}

def cbM (ψ : K →+* L) (ρ : O → Matrix n n K) (w : O →₀ L) : Matrix n n L :=
  w.sum fun T c => c • (ρ T).map ψ

noncomputable def matrixCombinationLinear (ψ : K →+* L) (ρ : O → Matrix n n K) : (O →₀ L) →ₗ[L] Matrix n n L :=
  Finsupp.linearCombination L (fun T => (ρ T).map ψ)

theorem matrixCombinationLinear_apply (ψ : K →+* L) (ρ : O → Matrix n n K) (w : O →₀ L) : matrixCombinationLinear ψ ρ w = cbM ψ ρ w :=
  Finsupp.linearCombination_apply L w

theorem matrixCombination_add (ψ : K →+* L) (ρ : O → Matrix n n K) (w w' : O →₀ L) :
    cbM ψ ρ (w + w') = cbM ψ ρ w + cbM ψ ρ w' := by
  rw [← matrixCombinationLinear_apply, map_add, matrixCombinationLinear_apply, matrixCombinationLinear_apply]

theorem matrixCombination_smul (ψ : K →+* L) (ρ : O → Matrix n n K) (a : L) (w : O →₀ L) :
    cbM ψ ρ (a • w) = a • cbM ψ ρ w := by
  rw [← matrixCombinationLinear_apply, map_smul, matrixCombinationLinear_apply]

theorem matrixCombination_zero (ψ : K →+* L) (ρ : O → Matrix n n K) : cbM ψ ρ 0 = 0 := by
  rw [← matrixCombinationLinear_apply, map_zero]

theorem matrixCombination_apply (ψ : K →+* L) (ρ : O → Matrix n n K) (w : O →₀ L) (i j : n) :
    cbM ψ ρ w i j = w.sum fun T c => c * ψ (ρ T i j) := by
  unfold cbM
  rw [Finsupp.sum, Matrix.sum_apply, Finsupp.sum]
  rfl

theorem matrixCombination_mapRange (ψ : K →+* L) (ρ : O → Matrix n n K) (u : O →₀ K) :
    cbM ψ ρ (Finsupp.mapRange ψ ψ.map_zero u) = (cbM (RingHom.id K) ρ u).map ψ := by
  ext i j
  rw [matrixCombination_apply, Matrix.map_apply, matrixCombination_apply, Finsupp.sum_mapRange_index (by simp), Finsupp.sum, Finsupp.sum, map_sum]
  simp

variable [Fintype n] [DecidableEq n]

theorem matrixCombination_mapDomain_mul_right [Semiring O] (ψ : K →+* L) (ρ : O → Matrix n n K) (hmul : ∀ T T', ρ (T * T') = ρ T * ρ T')
    (u : O →₀ L) (S : O) : cbM ψ ρ (u.mapDomain (· * S)) = cbM ψ ρ u * (ρ S).map ψ := by
  rw [← matrixCombinationLinear_apply, matrixCombinationLinear, Finsupp.linearCombination_mapDomain, Finsupp.linearCombination_apply, cbM, Finsupp.sum_mul]
  refine Finsupp.sum_congr fun T _ => ?_
  simp only [Function.comp, hmul, Matrix.map_mul, smul_mul_assoc]

theorem matrixCombination_mapDomain_mul_left [Semiring O] (ψ : K →+* L) (ρ : O → Matrix n n K) (hmul : ∀ T T', ρ (T * T') = ρ T * ρ T')
    (u : O →₀ L) (S : O) : cbM ψ ρ (u.mapDomain (S * ·)) = (ρ S).map ψ * cbM ψ ρ u := by
  rw [← matrixCombinationLinear_apply, matrixCombinationLinear, Finsupp.linearCombination_mapDomain, Finsupp.linearCombination_apply, cbM, Finsupp.mul_sum]
  refine Finsupp.sum_congr fun T _ => ?_
  simp only [Function.comp, hmul, Matrix.map_mul, mul_smul_comm]

theorem trace_matrixCombination_mul_map (ψ : K →+* L) (ρ : O → Matrix n n K) (w : O →₀ L) (C : Matrix n n K) :
    (cbM ψ ρ w * C.map ψ).trace = w.sum fun T c => c * ψ ((ρ T * C).trace) := by
  unfold cbM
  rw [Finsupp.sum, Finset.sum_mul, Matrix.trace_sum, Finsupp.sum]
  refine Finset.sum_congr rfl fun T _ => ?_
  rw [smul_mul_assoc, Matrix.trace_smul, ← Matrix.map_mul, ← AddMonoidHom.map_trace ψ, smul_eq_mul]

end

section
variable {O : Type*} {K0 L : Type} [Field K0] [Field L]

def evF (ψ : K0 →+* L) (w : O →₀ L) (f : O → K0) : L := w.sum fun T c => c * ψ (f T)

def evSub (ψ : K0 →+* L) (w : O →₀ L) : Submodule K0 (O → K0) where
  carrier := {f | evF ψ w f = 0}
  add_mem' := fun {f g} hf hg => by
    simp only [Set.mem_ofPred_eq, evF] at hf hg ⊢
    simp only [Pi.add_apply, map_add, mul_add]
    rw [Finsupp.sum_add, hf, hg, add_zero]
  zero_mem' := by
    simp [evF, Finsupp.sum]
  smul_mem' := fun a f hf => by
    simp only [Set.mem_ofPred_eq, evF] at hf ⊢
    simp only [Pi.smul_apply, smul_eq_mul, map_mul]
    have : (w.sum fun T c => c * (ψ a * ψ (f T))) = ψ a * w.sum fun T c => c * ψ (f T) := by
      rw [Finsupp.mul_sum]; exact Finsupp.sum_congr fun T _ => by ring
    rw [this, hf, mul_zero]

theorem mem_evSub (ψ : K0 →+* L) (w : O →₀ L) (f : O → K0) : f ∈ evSub ψ w ↔ evF ψ w f = 0 := Iff.rfl

end

theorem exists_inner_alg_aux {K0 : Type} {O : Type*} [Field K0] [CharZero K0] [Ring O] {s : ℕ} (d : Fin s → ℕ)
    (ρ : ∀ k, O → Matrix (Fin (d k)) (Fin (d k)) K0)
    (add : ∀ k T T', ρ k (T + T') = ρ k T + ρ k T') (mul : ∀ k T T', ρ k (T * T') = ρ k T * ρ k T')
    (I : Submodule K0 (O →₀ K0)) (hl : ∀ w ∈ I, ∀ T : O, w.mapDomain (T * ·) ∈ I)
    (hr : ∀ w ∈ I, ∀ T : O, w.mapDomain (· * T) ∈ I)
    (D : Subring K0) (frac : ∀ z : K0, ∃ a ∈ D, ∃ b ∈ D, b ≠ 0 ∧ z * b = a)
    (c0 : K0) (hc0 : c0 ∈ D) (ne0 : c0 ≠ 0) (den : ∀ k T i j, c0 * ρ k T i j ∈ D) :
    ∃ (h : ℕ) (m : O →+* Matrix (Fin h) (Fin h) K0),
      (∀ (T T' : O) (c : K0), (∀ k, ρ k T' = c • ρ k T) → m T' = c • m T) ∧
      (∃ c ∈ D, c ≠ 0 ∧ ∀ T i j, c * m T i j ∈ D) ∧
      ∀ (L : Type) [Field L] (ψ : K0 →+* L) (w : O →₀ L),
        (∀ u ∈ Submodule.span L ((Finsupp.mapRange ψ ψ.map_zero) '' (I : Set (O →₀ K0))), ∀ k,
          IsNilpotent (cbM ψ (ρ k) w * cbM ψ (ρ k) u)) ↔ cbM ψ m w = 0 := by
  classical
  have hadd' := add
  clear add
  let G : Set (O → K0) := {f | ∃ k, ∃ u ∈ I, f = fun T => (ρ k T * cbM (RingHom.id K0) (ρ k) u).trace}
  let Z := Submodule.span K0 G
  let Φ : ∀ k, Matrix (Fin (d k)) (Fin (d k)) K0 →ₗ[K0] (O → K0) := fun k =>
    { toFun := fun C T => (ρ k T * C).trace
      map_add' := fun C C' => funext fun T => by simp only [Matrix.mul_add, Matrix.trace_add, Pi.add_apply]
      map_smul' := fun a C => funext fun T => by
        simp only [Matrix.mul_smul, Matrix.trace_smul, Pi.smul_apply, RingHom.id_apply] }
  have hZle : Z ≤ ⨆ k, LinearMap.range (Φ k) := by
    refine Submodule.span_le.mpr ?_
    rintro f ⟨k, u, hu, rfl⟩
    exact Submodule.mem_iSup_of_mem k ⟨cbM (RingHom.id K0) (ρ k) u, rfl⟩
  have : FiniteDimensional K0 Z := Submodule.finiteDimensional_of_le hZle
  have hadd : ∀ f ∈ Z, ∀ T T' : O, f (T + T') = f T + f T' := by
    intro f hf
    induction hf using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨k, u, hu, rfl⟩ := hx
      intro T T'
      simp only [hadd' k, Matrix.add_mul, Matrix.trace_add]
    | zero => intro T T'; simp
    | add x y _ _ hx hy => intro T T'; simp only [Pi.add_apply, hx T T', hy T T']; ring
    | smul a x _ hx => intro T T'; simp only [Pi.smul_apply, smul_eq_mul, hx T T', mul_add]
  have hrZ : ∀ f ∈ Z, ∀ S : O, (fun T => f (T * S)) ∈ Z := by
    intro f hf S
    induction hf using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨k, u, hu, rfl⟩ := hx
      refine Submodule.subset_span ⟨k, u.mapDomain (S * ·), hl u hu S, ?_⟩
      funext T
      beta_reduce
      rw [matrixCombination_mapDomain_mul_left (RingHom.id K0) (ρ k) (mul k), mul k, Matrix.mul_assoc]
      simp only [RingHom.coe_id, Matrix.map_id]
    | zero => exact Z.zero_mem
    | add x y _ _ hx hy => exact Z.add_mem hx hy
    | smul a x _ hx => exact Z.smul_mem a hx
  have hlZ : ∀ f ∈ Z, ∀ S : O, (fun T => f (S * T)) ∈ Z := by
    intro f hf S
    induction hf using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨k, u, hu, rfl⟩ := hx
      refine Submodule.subset_span ⟨k, u.mapDomain (· * S), hr u hu S, ?_⟩
      funext T
      beta_reduce
      rw [matrixCombination_mapDomain_mul_right (RingHom.id K0) (ρ k) (mul k), mul k, Matrix.mul_assoc, Matrix.trace_mul_comm,
        Matrix.mul_assoc]
      simp only [RingHom.coe_id, Matrix.map_id]
    | zero => exact Z.zero_mem
    | add x y _ _ hx hy => exact Z.add_mem hx hy
    | smul a x _ hx => exact Z.smul_mem a hx
  have hsc : ∀ (T T' : O) (c : K0), (∀ k, ρ k T' = c • ρ k T) → ∀ f ∈ Z, ∀ X, f (X * T') = c * f (X * T) := by
    intro T T' c hc f hf
    induction hf using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨k, u, hu, rfl⟩ := hx
      intro X
      beta_reduce
      rw [mul k, mul k, hc k, Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
    | zero => intro X; simp
    | add x y _ _ hx hy => intro X; simp only [Pi.add_apply, hx X, hy X, mul_add]
    | smul a x _ hx => intro X; simp only [Pi.smul_apply, smul_eq_mul, hx X]; ring
  let Den : Submodule K0 (O → K0) :=
    { carrier := {f | ∃ B ∈ D, B ≠ 0 ∧ ∀ T, B * f T ∈ D}
      add_mem' := fun {f g} hf hg => by
        obtain ⟨B1, hB1, hB10, h1⟩ := hf
        obtain ⟨B2, hB2, hB20, h2⟩ := hg
        refine ⟨B1 * B2, D.mul_mem hB1 hB2, mul_ne_zero hB10 hB20, fun T => ?_⟩
        have := D.add_mem (D.mul_mem hB2 (h1 T)) (D.mul_mem hB1 (h2 T))
        convert this using 1
        simp only [Pi.add_apply]; ring
      zero_mem' := ⟨1, D.one_mem, one_ne_zero, fun T => by simp [D.zero_mem]⟩
      smul_mem' := fun a f hf => by
        obtain ⟨B, hB, hB0, h1⟩ := hf
        obtain ⟨a1, ha1, a2, ha2, ha20, hq⟩ := frac a
        refine ⟨a2 * B, D.mul_mem ha2 hB, mul_ne_zero ha20 hB0, fun T => ?_⟩
        have := D.mul_mem ha1 (h1 T)
        convert this using 1
        rw [Pi.smul_apply, smul_eq_mul, ← hq]; ring }
  have hZden : Z ≤ Den := by
    refine Submodule.span_le.mpr ?_
    rintro f ⟨k, u, hu, rfl⟩
    have e : (fun T => (ρ k T * cbM (RingHom.id K0) (ρ k) u).trace) =
        ∑ a, ∑ e, (cbM (RingHom.id K0) (ρ k) u) e a • (fun T => ρ k T a e) := by
      funext T
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun e _ => mul_comm _ _
    rw [e]
    exact Den.sum_mem fun a _ => Den.sum_mem fun e _ => Den.smul_mem _ ⟨c0, hc0, ne0, fun T => den k T a e⟩
  obtain ⟨h, m, hmsc, hment, hmspan⟩ := exists_rep_of_submodule Z hadd hrZ hlZ
  refine ⟨h, m, fun T T' c hc => hmsc T T' c (hsc T T' c hc), ?_, ?_⟩
  · choose B hBD hB0 hB using fun ij : Fin h × Fin h => hZden (hment ij.1 ij.2)
    refine ⟨∏ ij, B ij, D.prod_mem fun ij _ => hBD ij, Finset.prod_ne_zero_iff.mpr fun ij _ => hB0 ij,
      fun T i j => ?_⟩
    have h1 := D.mul_mem (D.prod_mem (t := Finset.univ.erase (i, j)) fun ij _ => hBD ij) (hB (i, j) T)
    rw [← Finset.mul_prod_erase Finset.univ B (Finset.mem_univ (i, j))]
    convert h1 using 1
    ring
  · intro L _ ψ w
    have : CharZero L := ⟨fun a b hab => by
      have : ψ (a : K0) = ψ (b : K0) := by rw [map_natCast, map_natCast]; exact hab
      exact Nat.cast_injective (ψ.injective this)⟩
    set spanL := Submodule.span L ((Finsupp.mapRange ψ ψ.map_zero) '' (I : Set (O →₀ K0))) with hspanL
    have hmat : cbM ψ m w = 0 ↔ ∀ f ∈ Z, evF ψ w f = 0 := by
      constructor
      · intro h0 f hf
        have hle : Submodule.span K0 (Set.range fun ij : Fin h × Fin h => fun T => m T ij.1 ij.2) ≤ evSub ψ w := by
          refine Submodule.span_le.mpr ?_
          rintro _ ⟨ij, rfl⟩
          show evF ψ w _ = 0
          have := congrArg (fun M => M ij.1 ij.2) h0
          simp only [matrixCombination_apply, Matrix.zero_apply] at this
          exact this
        exact hle (hmspan f hf)
      · intro h0
        ext i j
        rw [matrixCombination_apply, Matrix.zero_apply]
        exact h0 _ (hment i j)
    rw [hmat]
    have hZG : (∀ f ∈ Z, evF ψ w f = 0) ↔ ∀ f ∈ G, evF ψ w f = 0 :=
      ⟨fun h f hf => h f (Submodule.subset_span hf),
        fun h f hf => (Submodule.span_le.mpr (fun g hg => (mem_evSub ψ w g).mpr (h g hg)) : Z ≤ evSub ψ w) hf⟩
    rw [hZG]
    have hgen : ∀ k (u0 : O →₀ K0), evF ψ w (fun T => (ρ k T * cbM (RingHom.id K0) (ρ k) u0).trace) =
        (cbM ψ (ρ k) w * cbM ψ (ρ k) (Finsupp.mapRange ψ ψ.map_zero u0)).trace := by
      intro k u0
      rw [matrixCombination_mapRange, trace_matrixCombination_mul_map]
      rfl
    constructor
    · rintro hN f ⟨k, u0, hu0, rfl⟩
      rw [hgen]
      exact (Matrix.isNilpotent_trace_of_isNilpotent (hN _ (Submodule.subset_span ⟨u0, hu0, rfl⟩) k)).eq_zero
    · intro hT u hu k
      have htr : ∀ u ∈ spanL, ∀ k, (cbM ψ (ρ k) w * cbM ψ (ρ k) u).trace = 0 := by
        intro u hu
        induction hu using Submodule.span_induction with
        | mem x hx =>
          obtain ⟨u0, hu0, rfl⟩ := hx
          intro k
          rw [← hgen]
          exact hT _ ⟨k, u0, hu0, rfl⟩
        | zero => intro k; rw [matrixCombination_zero, Matrix.mul_zero, Matrix.trace_zero]
        | add x y _ _ hx hy => intro k; rw [matrixCombination_add, Matrix.mul_add, Matrix.trace_add, hx k, hy k, add_zero]
        | smul a x _ hx => intro k; rw [matrixCombination_smul, Matrix.mul_smul, Matrix.trace_smul, hx k, smul_zero]
      have hrd : ∀ x ∈ spanL, ∀ S : O, x.mapDomain (· * S) ∈ spanL := by
        intro x hx S
        induction hx using Submodule.span_induction with
        | mem x hx =>
          obtain ⟨u0, hu0, rfl⟩ := hx
          rw [Finsupp.mapDomain_mapRange _ _ _ _ (fun a b => map_add ψ a b)]
          exact Submodule.subset_span ⟨_, hr u0 hu0 S, rfl⟩
        | zero => rw [Finsupp.mapDomain_zero]; exact Submodule.zero_mem _
        | add x y _ _ hx hy => rw [Finsupp.mapDomain_add]; exact Submodule.add_mem _ hx hy
        | smul a x _ hx => rw [Finsupp.mapDomain_smul]; exact Submodule.smul_mem _ a hx
      have hmulmem : ∀ x ∈ spanL, ∀ y : O →₀ L, (y.sum fun S e => e • x.mapDomain (· * S)) ∈ spanL :=
        fun x hx y => Submodule.sum_mem _ fun S _ => Submodule.smul_mem _ _ (hrd x hx S)
      have hmulcb : ∀ k (x y : O →₀ L),
          cbM ψ (ρ k) (y.sum fun S e => e • x.mapDomain (· * S)) = cbM ψ (ρ k) x * cbM ψ (ρ k) y := by
        intro k x y
        rw [← matrixCombinationLinear_apply, Finsupp.sum, map_sum]
        rw [show cbM ψ (ρ k) x * cbM ψ (ρ k) y = cbM ψ (ρ k) x * ∑ S ∈ y.support, y S • (ρ k S).map ψ from rfl,
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun S _ => ?_
        rw [map_smul, matrixCombinationLinear_apply, matrixCombination_mapDomain_mul_right ψ (ρ k) (mul k), mul_smul_comm]
      have hpow : ∀ n : ℕ, ∃ v ∈ spanL,
          (cbM ψ (ρ k) w * cbM ψ (ρ k) u) ^ (n + 1) = cbM ψ (ρ k) w * cbM ψ (ρ k) v := by
        intro n
        induction n with
        | zero => exact ⟨u, hu, pow_one _⟩
        | succ n ih =>
          obtain ⟨v, hv, hveq⟩ := ih
          refine ⟨_, hmulmem v hv (u.sum fun S e => e • w.mapDomain (· * S)), ?_⟩
          rw [pow_succ, hveq, hmulcb, hmulcb, Matrix.mul_assoc]
      apply isNilpotent_of_trace_pow
      intro j hj
      obtain ⟨n, rfl⟩ : ∃ n, j = n + 1 := ⟨j - 1, by omega⟩
      obtain ⟨v, hv, hveq⟩ := hpow n
      rw [hveq]
      exact htr v hv k

end ArtinAllFieldsProofs.ComplexesToMatrices
