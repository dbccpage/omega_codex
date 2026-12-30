import Mathlib

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.Tower.First

namespace Inseparable

open Matrix Submodule

variable {K L ι : Type*} [Field K] [Field L] [Algebra K L] [Fintype ι] [DecidableEq ι]

theorem exists_eq_smul {s : Set (Matrix ι ι L)} (hs : span L s = ⊤) {x y : Matrix ι ι L} (hx : x ≠ 0)
    (h : ∀ r ∈ s, x * r * y = y * r * x) : ∃ c : L, y = c • x := by
  have hall : LinearMap.mulLeftRight L (x, y) = LinearMap.mulLeftRight L (y, x) :=
    LinearMap.ext_on hs h
  obtain ⟨i, j, hij⟩ : ∃ i j, x i j ≠ 0 := by simpa [← Matrix.ext_iff] using hx
  refine ⟨y i j / x i j, Matrix.ext fun k m => ?_⟩
  have hkm : x i j * y k m = y i j * x k m := by
    simpa [mul_apply, single_apply, ite_and] using congr($hall (single j k 1) i m)
  rw [Matrix.smul_apply, smul_eq_mul, div_mul_eq_mul_div, ← hkm, mul_div_cancel_left₀ _ hij]

theorem span_eq_top_of_mul_mem {s I : Set (Matrix ι ι L)} (hs : span L s = ⊤) {x : Matrix ι ι L}
    (hx : x ≠ 0) (h : ∀ a ∈ s, ∀ b ∈ s, a * x * b ∈ I) : span L I = ⊤ := by
  have hle : span L s * span L {x} * span L s ≤ span L I := by
    rw [span_mul_span, span_mul_span]
    apply span_mono
    rintro _ ⟨_, ⟨a, ha, _, rfl, rfl⟩, b, hb, rfl⟩
    exact h a ha b hb
  rw [hs] at hle
  obtain ⟨i, j, hij⟩ : ∃ i j, x i j ≠ 0 := by simpa [← Matrix.ext_iff] using hx
  refine eq_top_iff'.2 fun y => y.induction_on' (zero_mem _) (fun _ _ => add_mem) fun k m c => ?_
  rw [show single k m c = single k i c * x * single j m (x i j)⁻¹ by simp [hij]]
  exact hle (mul_mem_mul (mul_mem_mul mem_top (mem_span_singleton_self x)) mem_top)

theorem sum_derivation_smul {I : NonUnitalSubring (Matrix ι ι L)}
    (hI : span L (I : Set (Matrix ι ι L)) = ⊤) (D : Derivation K L L)
    (hD : ∀ x ∈ I, x ≠ 0 → ∀ c : L, c • x ∈ I → D c = 0) {κ : Type*} (s : Finset κ) (c : κ → L)
    (x : κ → Matrix ι ι L) (hx : ∀ i, x i ∈ I) (h : ∑ i ∈ s, c i • x i = 0) :
    ∑ i ∈ s, D (c i) • x i = 0 := by
  classical
  induction s using Finset.strongInduction generalizing x with | H s ih => ?_
  by_contra hz
  have hprop (k) (hk : k ∈ s) : ∃ f : L, x k = f • ∑ i ∈ s, D (c i) • x i := by
    refine exists_eq_smul hI hz fun r hr => sub_eq_zero.1 ?_
    have hsum (d : κ → L) : ∑ i ∈ s.erase k, d i • (x i * r * x k - x k * r * x i) =
        (∑ i ∈ s, d i • x i) * r * x k - x k * r * ∑ i ∈ s, d i • x i := by
      rw [Finset.sum_erase _ (by simp)]
      simp [smul_sub, Finset.sum_mul, Finset.mul_sum]
    rw [← hsum]
    exact ih _ (Finset.erase_ssubset hk) _
      (fun i => sub_mem (mul_mem (mul_mem (hx i) hr) (hx k)) (mul_mem (mul_mem (hx k) hr) (hx i)))
      (by rw [hsum, h]; simp)
  obtain ⟨k, hk, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hz
  replace hne := right_ne_zero_of_smul hne
  have hratio (i) (hi : i ∈ s) : ∃ f : L, x i = f • x k := by
    obtain ⟨a, ha⟩ := hprop i hi
    obtain ⟨b, hb⟩ := hprop k hk
    exact ⟨a / b, by rw [ha, hb, smul_smul, div_mul_cancel₀ _ (left_ne_zero_of_smul (hb ▸ hne))]⟩
  choose! f hf using hratio
  have hsum (d : κ → L) : ∑ i ∈ s, d i • x i = 0 ↔ ∑ i ∈ s, d i * f i = 0 := by
    rw [← smul_eq_zero_iff_left hne (r := ∑ i ∈ s, d i * f i), Finset.sum_smul,
      Finset.sum_congr rfl fun i hi => by rw [hf i hi, smul_smul]]
  rw [hsum] at h hz
  apply hz
  rw [← D.map_zero, ← h, map_sum]
  exact Finset.sum_congr rfl fun i hi => by
    simp [hD _ (hx k) hne (f i) (hf i hi ▸ hx i), mul_comm]

theorem trace_mulLeft (y : Matrix ι ι L) :
    LinearMap.trace L _ (LinearMap.mulLeft L y) = Fintype.card ι * y.trace := by
  have hrepr (x : Matrix ι ι L) (i j) : (stdBasis L ι ι).repr x (i, j) = x i j := by simp [stdBasis]
  simp [LinearMap.trace_eq_matrix_trace L (stdBasis L ι ι), trace, Algebra.leftMulMatrix_eq_repr_mul,
    Fintype.sum_prod_type, hrepr, stdBasis_eq_single, Finset.mul_sum]

theorem derivation_trace (hι : (Fintype.card ι : L) ≠ 0) {I : NonUnitalSubring (Matrix ι ι L)}
    (hI : span L (I : Set (Matrix ι ι L)) = ⊤) (D : Derivation K L L)
    (hD : ∀ x ∈ I, x ≠ 0 → ∀ c : L, c • x ∈ I → D c = 0) {y : Matrix ι ι L}
    (hy : ∀ x ∈ I, y * x ∈ I) : D y.trace = 0 := by
  classical
  obtain ⟨κ, b, hb⟩ : ∃ (κ : Set (Matrix ι ι L)) (b : Module.Basis κ L (Matrix ι ι L)), ∀ i, b i ∈ I :=
    ⟨_, .ofSpan hI.ge, fun i => Module.Basis.ofSpan_subset hI.ge ⟨i, rfl⟩⟩
  have := FiniteDimensional.fintypeBasisIndex b
  have hrepr {x} (hx : x ∈ I) : ∀ i, D (b.repr x i) = 0 := by
    refine Fintype.linearIndependent_iff.1 b.linearIndependent _ ?_
    simpa using sum_derivation_smul hI D hD .univ (Option.elim · (-1) (b.repr x)) (Option.elim · x b)
      (by rintro (_ | i); exacts [hx, hb i]) (by simp)
  have h : D (LinearMap.trace L _ (LinearMap.mulLeft L y)) = 0 := by
    simp [LinearMap.trace_eq_matrix_trace L b, trace, Algebra.leftMulMatrix_eq_repr_mul,
      hrepr (hy _ (hb _))]
  simpa [trace_mulLeft, hι] using h

theorem surjective_of_derivation [FiniteDimensional K L] [IsPurelyInseparable K L]
    (h : ∀ D : Derivation K L L, D = 0) : Function.Surjective (algebraMap K L) := by
  have : Subsingleton (Derivation K L L) := subsingleton_of_forall_eq 0 h
  have : Algebra.FormallyUnramified K L := ⟨(Module.subsingleton_dual_iff L).1
    (KaehlerDifferential.linearMapEquivDerivation K L (M := L)).subsingleton⟩
  exact RingHom.range_eq_top.1 (Algebra.FormallyUnramified.range_eq_top_of_isPurelyInseparable K L)

theorem subalgebra_eq_top [FiniteDimensional K L] [IsPurelyInseparable K L]
    (hι : (Fintype.card ι : L) ≠ 0) (R : Subalgebra K (Matrix ι ι L))
    (hR : span L (R : Set (Matrix ι ι L)) = ⊤)
    (hD : ∀ D : Derivation K L L, (∀ y ∈ R, D y.trace = 0) → D = 0) : R = ⊤ := by
  nontriviality Matrix ι ι L
  obtain ⟨I, hI⟩ := exists_minimal_of_wellFoundedLT (fun I : Submodule K (Matrix ι ι L) =>
      (∃ x ∈ I, x ≠ 0) ∧ ∀ x ∈ I, x ∈ R ∧ ∀ a ∈ R, ∀ b ∈ R, a * x * b ∈ I)
    ⟨R.toSubmodule, ⟨1, R.one_mem, one_ne_zero⟩,
      fun x hx => ⟨hx, fun a ha b hb => R.mul_mem (R.mul_mem ha hx) hb⟩⟩
  obtain ⟨⟨z, hz, hz0⟩, hmul⟩ := hI.1
  have hspan : span L (I : Set (Matrix ι ι L)) = ⊤ := span_eq_top_of_mul_mem hR hz0 (hmul z hz).2
  have hleft {y} (hy : y ∈ R) (x) (hx : x ∈ I) : y * x ∈ I := by
    simpa using (hmul x hx).2 y hy 1 R.one_mem
  let A : Subalgebra K L :=
    { carrier := {c | ∀ x ∈ I, c • x ∈ I}
      mul_mem' ha hb x hx := by rw [mul_smul]; exact ha _ (hb x hx)
      add_mem' ha hb x hx := by rw [add_smul]; exact add_mem (ha x hx) (hb x hx)
      algebraMap_mem' a x hx := by rw [algebraMap_smul]; exact I.smul_mem a hx }
  let F := Subalgebra.IsAlgebraic.toIntermediateField (S := A)
    fun c _ => Algebra.IsAlgebraic.isAlgebraic c
  have hF {x} (hx : x ∈ I) (hx0 : x ≠ 0) {c : L} (hc : c • x ∈ I) : c ∈ F := fun y hy =>
    (hI.2 (y := I ⊓ I.comap (DistribSMul.toLinearMap K (Matrix ι ι L) c))
      ⟨⟨x, ⟨hx, hc⟩, hx0⟩, fun w hw => ⟨(hmul w hw.1).1,
        fun a ha b hb => ⟨(hmul w hw.1).2 a ha b hb, by simpa using (hmul _ hw.2).2 a ha b hb⟩⟩⟩
      inf_le_left hy).2
  have hsurj : Function.Surjective (algebraMap F L) := surjective_of_derivation fun D => by
    ext c
    refine DFunLike.congr_fun (hD (D.restrictScalars K) fun y hy => ?_) c
    exact derivation_trace hι
      (I := { I.toAddSubgroup with mul_mem' := fun ha hb => hleft (hmul _ ha).1 _ hb }) hspan D
      (fun x hx hx0 c hc => D.map_algebraMap (⟨c, hF hx hx0 hc⟩ : F)) (hleft hy)
  refine Algebra.eq_top_iff.2 fun x => (hmul x ?_).1
  refine span_induction (p := fun x _ => x ∈ I) (fun _ => id) I.zero_mem (fun _ _ _ _ => I.add_mem)
    (fun c x _ => ?_) (hspan.ge mem_top)
  obtain ⟨c, rfl⟩ := hsurj c
  exact c.2 x

theorem subfield_eq_top {p : ℕ} [ExpChar L p] {B : Set L}
    (hL : Subfield.closure (B ∪ Set.range fun a : L => a ^ p) = ⊤) {F : Subfield L} (hB : B ⊆ F)
    {j : ℕ} (hF : ∀ a : L, a ^ p ^ j ∈ F) : F = ⊤ := by
  induction j with
  | zero => exact eq_top_iff.2 fun a _ => by simpa using hF a
  | succ j ih =>
    suffices h : ⊤ ≤ F.comap (iterateFrobenius L p j) from ih fun a => h (Subfield.mem_top a)
    rw [← hL, Subfield.closure_le]
    rintro b (hb | ⟨a, rfl⟩)
    · exact F.pow_mem (hB hb) _
    · simpa [iterateFrobenius_def, pow_succ', pow_mul] using hF a

end Inseparable

theorem closure_pow_smul_eq_top {p : ℕ} [Fact p.Prime] {L ι : Type} [Field L] [CharP L p] [Fintype ι]
    [DecidableEq ι] (hι : (Fintype.card ι : L) ≠ 0) {B : Set L} (hB : B.Finite)
    (hL : Subfield.closure (B ∪ Set.range fun a : L => a ^ p) = ⊤) (S : Submonoid (Matrix ι ι L))
    (hS : Submodule.span L (S : Set (Matrix ι ι L)) = ⊤)
    (hD : ∀ D : L →+ L, (∀ a b, D (a * b) = a * D b + b * D a) → (∀ y ∈ S, D y.trace = 0) → D = 0)
    (j : ℕ) : AddSubgroup.closure {x | ∃ a : L, ∃ y ∈ S, x = a ^ p ^ j • y} = ⊤ := by
  let K := (iterateFrobenius L p j).fieldRange
  have : IsPurelyInseparable K L :=
    (isPurelyInseparable_iff_pow_mem K p).2 fun a => ⟨j, ⟨_, a, rfl⟩, rfl⟩
  have : FiniteDimensional K L := by
    have htop : IntermediateField.adjoin K B = ⊤ := IntermediateField.toSubfield_injective
      (Inseparable.subfield_eq_top hL (IntermediateField.subset_adjoin K B) (j := j)
        fun a => (IntermediateField.adjoin K B).algebraMap_mem ⟨_, a, rfl⟩)
    have := hB.to_subtype
    have := IntermediateField.finiteDimensional_adjoin (K := K) (S := B)
      fun a _ => IsPurelyInseparable.isIntegral' K a
    rw [htop] at this
    exact IntermediateField.topEquiv.toLinearEquiv.finiteDimensional
  have hR := Inseparable.subalgebra_eq_top hι (Algebra.adjoin K (S : Set (Matrix ι ι L)))
    (eq_top_mono (Submodule.span_mono Algebra.subset_adjoin) hS) fun D h => Derivation.ext fun a =>
      congrArg (fun d : L →+ L => d a)
        (hD D.toAddMonoidHom D.leibniz fun y hy => h y (Algebra.subset_adjoin hy))
  rw [← Algebra.toSubmodule_eq_top, Algebra.adjoin_eq_span, S.closure_eq] at hR
  refine (AddSubgroup.eq_top_iff' _).2 fun x => ?_
  obtain ⟨n, c, y, rfl⟩ := Submodule.mem_span_set'.1 (hR.ge (Submodule.mem_top (x := x)))
  refine sum_mem fun i _ => AddSubgroup.subset_closure ?_
  obtain ⟨_, a, rfl⟩ := c i
  exact ⟨a, y i, (y i).2, rfl⟩

end MainClauses.AnabelianReciprocity.Tower.First
