import Gln.AnabelianGeometry.ProPReciprocityLaw.Density.Gram.Adjoint

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Two.Dichotomy
open Matrix Submodule Density Density.Gram

variable {E G n : Type} [Field E] [Group G] [Fintype n] [DecidableEq n]

def ad : Matrix n n E →ₗ[E] Module.End E (Matrix n n E) := LinearMap.mul E _ - (LinearMap.mul E _).flip

@[simp] theorem ad_apply (x y : Matrix n n E) : ad x y = x * y - y * x := rfl

theorem ad_commutator (x y : Matrix n n E) : ad (x * y - y * x) = ad x * ad y - ad y * ad x := LinearMap.ext fun z => by
  simp only [ad_apply, LinearMap.sub_apply, Module.End.mul_apply]
  noncomm_ring

theorem ad_single_sq {i j : n} (ne : i ≠ j) (x : Matrix n n E) :
    ad (single i j 1) (ad (single i j 1) x) = (-2 : E) • single i j (x j i) := by
  have sq : single i j (1 : E) * single i j 1 = 0 := by simp [ne.symm]
  rw [ad_apply, ad_apply, mul_sub, sub_mul, mul_assoc x, ← mul_assoc, ← mul_assoc, sq, single_mul_mul_single]
  simp only [zero_mul, mul_zero, one_mul, mul_one]
  module

def rankOne : Matrix n n E →ₗ[E] Matrix n n E →ₗ[E] Module.End E (Matrix n n E) :=
  LinearMap.smulRightₗ ∘ₗ (LinearMap.mul E _).compr₂ (traceLinearMap n E E)

@[simp] theorem rankOne_apply (v u x : Matrix n n E) : rankOne v u x = (v * x).trace • u := rfl

section
variable (a : G →* Matrix n n E)

def conjugation : G →* Module.End E (Matrix n n E) where
  toFun g := .mulLeftRight E (a g, a g⁻¹)
  map_one' := LinearMap.ext fun x => by simp
  map_mul' g h := LinearMap.ext fun x => by simp [mul_assoc]

@[simp] theorem conjugation_apply (g : G) (x : Matrix n n E) : conjugation a g x = a g * x * a g⁻¹ := rfl

def envelope : Subalgebra E (Module.End E (Matrix n n E)) := Algebra.adjoin E (MonoidHom.mrange (conjugation a))

theorem conjugation_mem (g : G) : conjugation a g ∈ envelope a := Algebra.subset_adjoin ⟨g, rfl⟩

theorem mem_envelope {b : Module.End E (Matrix n n E)} : b ∈ envelope a ↔ b ∈ span E (Set.range (conjugation a)) := by
  rw [← Subalgebra.mem_toSubmodule, envelope, Algebra.adjoin_eq_span, Submonoid.closure_eq, MonoidHom.coe_mrange]

end

variable [CharZero E]

theorem mem_of_trace_eq_zero (W : Submodule E (Matrix n n E)) (ideal : ∀ k l, k ≠ l → ∀ x ∈ W, ad (single k l 1) x ∈ W)
    {i j : n} (ne : i ≠ j) (h : single i j 1 ∈ W) {x : Matrix n n E} (hx : x.trace = 0) : x ∈ W := by
  have row (k) : ∃ m, single k m 1 ∈ W := by
    obtain rfl | hi := eq_or_ne k i
    · exact ⟨j, h⟩
    obtain rfl | hj := eq_or_ne j k
    · have := ideal j i hi _ (ideal j i hi _ h)
      rw [ad_single_sq hi, W.smul_mem_iff (by norm_num), single_apply_same] at this
      exact ⟨i, this⟩
    exact ⟨j, by simpa [hj] using ideal k i hi _ h⟩
  have root (k l) (hl : l ≠ k) : single k l 1 ∈ W := by
    obtain ⟨m, hm⟩ := row k
    obtain rfl | ne := eq_or_ne m l
    · exact hm
    simpa [hl, -single_neg] using ideal m l ne _ hm
  suffices W.mkQ = (traceLinearMap n E E).smulRight (W.mkQ (single i i 1)) by
    simpa [hx] using LinearMap.congr_fun this x
  refine (stdBasis E n n).ext fun ⟨k, l⟩ => ?_
  rw [stdBasis_eq_single]
  obtain ne | rfl := ne_or_eq k l
  · simpa [ne] using root k l ne.symm
  obtain rfl | ne := eq_or_ne k i
  · simp
  simpa [Submodule.Quotient.eq] using ideal k i ne _ (root i k ne)

theorem rankOne_mem [Nontrivial n] {B : Subalgebra E (Module.End E (Matrix n n E))}
    (h : ∀ i j, i ≠ j → ad (single i j 1) ∈ B) {u v : Matrix n n E} (hu : u.trace = 0) (hv : v.trace = 0) :
    rankOne v u ∈ B := by
  obtain ⟨i, j, ne⟩ := exists_pair_ne n
  have left (x v u : Matrix n n E) : rankOne v (ad x u) = ad x * rankOne v u :=
    LinearMap.ext fun y => (map_smul (ad x) _ u).symm
  have right (x v u : Matrix n n E) : rankOne (ad x v) u = -(rankOne v u * ad x) := LinearMap.ext fun y => by
    simp only [rankOne_apply, ad_apply, LinearMap.neg_apply, Module.End.mul_apply, sub_mul, mul_sub, trace_sub,
      ← neg_smul, neg_sub, mul_assoc, trace_mul_comm x]
  have start : rankOne (single i j 1) (single i j 1) ∈ B := by
    convert B.smul_mem (mul_mem (h i j ne) (h i j ne)) (-2)⁻¹
    refine LinearMap.ext fun x => ?_
    rw [LinearMap.smul_apply, Module.End.mul_apply, ad_single_sq ne, inv_smul_smul₀ (by norm_num)]
    simp [trace_single_mul]
  refine mem_of_trace_eq_zero (B.toSubmodule.comap (rankOne.flip u)) (fun k l ne x hx => ?_) ne
    (mem_of_trace_eq_zero (B.toSubmodule.comap (rankOne (single i j 1))) (fun k l ne x hx => ?_) ne start hu) hv
  · rw [mem_comap, LinearMap.flip_apply, right]
    exact B.neg_mem (B.mul_mem hx (h k l ne))
  · rw [mem_comap, left]
    exact B.mul_mem (h k l ne) hx

theorem hasGram_of_ad_mem {r : ℕ} [Nontrivial (Fin r)] (a : G →* Matrix (Fin r) (Fin r) E)
    (h : ∀ i j, i ≠ j → ad (single i j 1) ∈ envelope a) : HasGram (adjoint fun g => (a g).trace) (r ^ 2 - 1) .univ := by
  have : NeZero r := ⟨Fin.pos'.ne'⟩
  obtain ⟨Ψ, e, he, trace, split⟩ := exists_splitting a
  have character : (adjoint fun g => (a g).trace) = fun g => LinearMap.trace E _ (adjointAction a g) :=
    funext fun g => sub_eq_of_eq_add <| by simpa [trace_kronecker, he, trace] using congrArg Matrix.trace (split g)
  rw [character, ← finrank_traceless (k := E)]
  refine hasGram_of_span_eq_top _ (top_unique fun T _ => ?_)
  have restrict (b) (hb : b ∈ envelope a) :
      ∃ S ∈ span E (adjointAction a '' .univ), ∀ x : traceless E r, (S x).1 = b x := by
    rw [mem_envelope] at hb
    induction hb using span_induction with
    | mem _ hb => exact hb.elim fun g e => ⟨_, subset_span ⟨g, trivial, rfl⟩, fun x => e ▸ rfl⟩
    | zero => exact ⟨0, zero_mem _, fun _ => rfl⟩
    | add _ _ _ _ hb hc =>
      obtain ⟨⟨S, hS, e⟩, S', hS', e'⟩ := And.intro hb hc
      exact ⟨S + S', add_mem hS hS', by simp [e, e']⟩
    | smul c _ _ hb => exact hb.elim fun S hS => ⟨c • S, smul_mem _ _ hS.1, by simp [hS.2]⟩
  obtain ⟨T, rfl⟩ := LinearMap.exists_extend T
  obtain ⟨S, hS, e⟩ := restrict
    (∑ i, ∑ j, rankOne (single j i 1 - ((single j i (1 : E)).trace / r) • 1) (T (single i j 1)).1)
    (sum_mem fun i _ => sum_mem fun j _ => rankOne_mem h (T _).2 (by simp [NeZero.ne r]))
  convert hS
  refine LinearMap.ext fun x => Subtype.ext ?_
  have expand : x.1 = ∑ i, ∑ j, x.1 i j • single i j 1 := by simpa using x.1.matrix_eq_sum_single
  refine (congrArg (fun y => (T y).1) expand).trans ?_
  simp [-smul_single, e, trace_single_mul, mem_traceless.1 x.2]

end MainClauses.AnabelianReciprocity.ProP.Two.Dichotomy
