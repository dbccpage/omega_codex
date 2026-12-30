import Gln.ForMathlib.WittJet.Isobaric
import Gln.ForMathlib.Compatibility02.LemmasPart03
later_mathlib

open MvPolynomial WittVector

noncomputable section

namespace WittJet

variable {ι κ : Type*}

abbrev WittIndex (dep : ι → ℕ) : Type _ := Σ l, Fin (dep l)

abbrev JetRing (K : Type*) [CommSemiring K] (dep : ι → ℕ) : Type _ := MvPolynomial (WittIndex dep) K

def coordWeight {M : Type*} [AddCommMonoid M] (p : ℕ) (dep : ι → ℕ) (ω : ι → M) :
    WittIndex dep → M :=
  fun v : WittIndex dep => p ^ (v.2 : ℕ) • ω v.1

abbrev totalWeightLE (p : ℕ) (K : Type*) [CommSemiring K] (dep : ι → ℕ) (d : ℕ) :
    Submodule K (JetRing K dep) :=
  weightLE K (coordWeight p dep (1 : ι → ℕ)) d

section Weight

variable {p : ℕ} {dep : ι → ℕ} {K M M' : Type*} [CommSemiring K] [AddCommMonoid M]
  [AddCommMonoid M'] {P : JetRing K dep}

theorem coordWeight_map (φ : M →+ M') (ω : ι → M) (α : WittIndex dep →₀ ℕ) :
    Finsupp.weight (coordWeight p dep fun i => φ (ω i)) α =
      φ (Finsupp.weight (coordWeight p dep ω) α) := by
  simp only [Finsupp.weight_apply, map_finsuppSum, coordWeight, map_nsmul]

theorem coordWeight_add (ω ω' : ι → M) (α : WittIndex dep →₀ ℕ) :
    Finsupp.weight (coordWeight p dep fun i => ω i + ω' i) α =
      Finsupp.weight (coordWeight p dep ω) α + Finsupp.weight (coordWeight p dep ω') α := by
  simp [Finsupp.weight_apply, coordWeight]

theorem coordWeight_const (c : M) (α : WittIndex dep →₀ ℕ) :
    Finsupp.weight (coordWeight p dep fun _ => c) α =
      Finsupp.weight (coordWeight p dep (1 : ι → ℕ)) α • c := by
  simpa using coordWeight_map (p := p) (multiplesHom M c) 1 α

theorem coordWeight_nonneg [PartialOrder M] [IsOrderedAddMonoid M] {ω : ι → M} (hω : 0 ≤ ω)
    (α : WittIndex dep →₀ ℕ) : 0 ≤ Finsupp.weight (coordWeight p dep ω) α :=
  Finset.sum_nonneg fun v _ => nsmul_nonneg (nsmul_nonneg (hω v.1) _) _

theorem mem_weightLE_const_of_mem_totalWeightLE [PartialOrder M] [IsOrderedAddMonoid M] {k : ℕ}
    {c : M} (hc : 0 ≤ c) (hP : P ∈ totalWeightLE p K dep k) :
    P ∈ weightLE K (coordWeight p dep fun _ => c) (k • c) :=
  weightLE_le_weightLE_map (multiplesHom M c) (nsmul_left_monotone hc) (by simp [coordWeight]) hP

variable (p) in
abbrev monomialWeight : (WittIndex dep →₀ ℕ) →+ ℕ := Finsupp.weight (coordWeight p dep (1 : ι → ℕ))

theorem coordWeight_one_ne_zero [NeZero p] (v : WittIndex dep) :
    coordWeight p dep (1 : ι → ℕ) v ≠ 0 := by
  simp [coordWeight, NeZero.ne p]

theorem monomialWeight_pos [NeZero p] {I : WittIndex dep →₀ ℕ} (hI : I ≠ 0) :
    0 < monomialWeight p I :=
  have ⟨v, hv⟩ := Finsupp.ne_iff.1 hI
  (Nat.pos_of_ne_zero hv).trans_le (Finsupp.le_weight _ (coordWeight_one_ne_zero v) I)

variable (p) in
def multidegree (I : WittIndex dep →₀ ℕ) : ι →₀ ℕ :=
  Finsupp.weight (coordWeight p dep fun l => Finsupp.single l 1) I

theorem weight_multidegree (ω : ι → M) (I : WittIndex dep →₀ ℕ) :
    Finsupp.weight ω (multidegree p I) = Finsupp.weight (coordWeight p dep ω) I := by
  simp only [multidegree, ← coordWeight_map, Finsupp.weight_single, one_smul]

variable [Fintype ι]

theorem multidegree_apply (I : WittIndex dep →₀ ℕ) (l : ι) :
    multidegree p I l = ∑ j : Fin (dep l), p ^ (j : ℕ) * I ⟨l, j⟩ := by
  classical
  simp [multidegree, Finsupp.weight_eq_sum, Fintype.sum_sigma, coordWeight, Finsupp.single_apply,
    mul_comm]

theorem weight_eq_sum_multidegree_smul (ω : ι → M) (I : WittIndex dep →₀ ℕ) :
    Finsupp.weight (coordWeight p dep ω) I = ∑ l, multidegree p I l • ω l := by
  rw [← weight_multidegree, Finsupp.weight_eq_sum]

theorem sum_multidegree (I : WittIndex dep →₀ ℕ) : ∑ l, multidegree p I l = monomialWeight p I := by
  simp [weight_eq_sum_multidegree_smul]

variable {e : ℕ} (hP : ∀ α ∈ P.support, ∀ l, multidegree p α l ≤ e)
include hP

theorem mem_weightLE_smul_sum_of_multidegree_le [PartialOrder M] [IsOrderedAddMonoid M] {ω : ι → M}
    (hω : 0 ≤ ω) : P ∈ weightLE K (coordWeight p dep ω) (e • ∑ l, ω l) :=
  mem_weightLE.2 fun α hα ↦ by
    rw [weight_eq_sum_multidegree_smul, Finset.smul_sum]
    exact Finset.sum_le_sum fun l _ ↦ nsmul_le_nsmul_left (hω l) (hP α hα l)

theorem mem_totalWeightLE_of_multidegree_le : P ∈ totalWeightLE p K dep (Fintype.card ι * e) := by
  simpa [mul_comm] using mem_weightLE_smul_sum_of_multidegree_le hP (ω := (1 : ι → ℕ)) bot_le

end Weight

variable (p : ℕ) (K : Type*) [CommRing K] (dep : ι → ℕ)

def genericWittPoint : ι → WittVector p (JetRing K dep) := fun l =>
  WittVector.mk p fun j => if h : j < dep l then X ⟨l, j, h⟩ else 0

variable {p} in
def eval {S : Type*} [CommRing S] [Algebra K S] (z : ι → WittVector p S) :
    JetRing K dep →ₐ[K] S :=
  aeval fun v => (z v.1).coeff v.2

variable {p K dep} {S S' : Type*} [CommRing S] [Algebra K S] [CommRing S'] [Algebra K S']

theorem coeff_genericWittPoint (v : WittIndex dep) :
    (genericWittPoint p K dep v.1).coeff v.2 = X v := by
  simp [genericWittPoint]

@[simp]
theorem eval_X (z : ι → WittVector p S) (v : WittIndex dep) :
    eval K dep z (X v) = (z v.1).coeff v.2 :=
  aeval_X _ v

theorem eval_genericWittPoint (F : JetRing K dep) :
    eval K dep (genericWittPoint p K dep) F = F := by
  simp [eval, coeff_genericWittPoint]

theorem eval_injective {K : Type*} [Field K] [Infinite K] :
    Function.Injective fun (P : JetRing K dep) (ξ : ι → WittVector p K) => eval K dep ξ P := by
  refine fun P Q h => MvPolynomial.funext fun a => ?_
  simpa [eval, WittVector.coeff_mk] using
    congrFun h fun l => WittVector.mk p fun j => if hj : j < dep l then a ⟨l, j, hj⟩ else 0

section Isobaric

variable {M : Type*} [AddCommMonoid M] {𝒜 : M → Submodule K S} [SetLike.GradedMonoid 𝒜]
  {ω : ι → M} {z : ι → WittVector p S} {P : JetRing K dep} {c : M}

theorem isIsobaricBelow_genericWittPoint {ℬ : M → Submodule K (JetRing S dep)} {l : ι} {n : ℕ}
    (h : ∀ j : Fin (dep l), X ⟨l, j⟩ ∈ ℬ (p ^ (j : ℕ) • c)) :
    IsIsobaricBelow ℬ n c (genericWittPoint p S dep l) := by
  intro j _
  by_cases hj : j < dep l
  · simpa [genericWittPoint, hj] using h ⟨j, hj⟩
  · simp [genericWittPoint, hj]

variable [PartialOrder M]

theorem eval_mem_of_isIsobaricBelow (mono : Monotone 𝒜)
    (hz : ∀ l, IsIsobaricBelow 𝒜 (dep l) (ω l) (z l))
    (hP : P ∈ weightLE K (coordWeight p dep ω) c) :
    eval K dep z P ∈ 𝒜 c :=
  aeval_mem_of_mem_weightLE 𝒜 mono (fun v : WittIndex dep => hz v.1 v.2 v.2.isLt) hP

variable [IsOrderedAddMonoid M]

theorem eval_mem_nsmul_of_mem_totalWeightLE (mono : Monotone 𝒜) (hc : 0 ≤ c)
    (hz : ∀ l, IsIsobaricBelow 𝒜 (dep l) c (z l)) {k : ℕ}
    (hP : P ∈ totalWeightLE p K dep k) : eval K dep z P ∈ 𝒜 (k • c) :=
  eval_mem_of_isIsobaricBelow mono hz (mem_weightLE_const_of_mem_totalWeightLE hc hP)

end Isobaric

variable [Fact p.Prime]

theorem eval_zero (F : JetRing K dep) :
    eval K dep (0 : ι → WittVector p K) F = MvPolynomial.constantCoeff F := by
  simp [eval]

theorem map_eval (f : S →ₐ[K] S') (z : ι → WittVector p S) (P : JetRing K dep) :
    f (eval K dep z P) = eval K dep (fun l => WittVector.map f.toRingHom (z l)) P :=
  comp_aeval_apply ..

theorem eval_eq_of_truncate_eq {z z' : ι → WittVector p S}
    (h : ∀ l, WittVector.truncate (dep l) (z l) = WittVector.truncate (dep l) (z' l)) :
    eval K dep z = eval K dep z' := by
  ext ⟨l, j⟩
  simpa using congrArg (TruncatedWittVector.coeff j) (h l)

theorem apply_eval_of_truncate_eq (f : S →ₐ[K] S') {z : ι → WittVector p S}
    {z' : ι → WittVector p S'}
    (h : ∀ l, truncate (dep l) (WittVector.map (f : S →+* S') (z l)) = truncate (dep l) (z' l))
    (F : JetRing K dep) : f (eval K dep z F) = eval K dep z' F :=
  (map_eval f z F).trans congr($(eval_eq_of_truncate_eq h) F)

theorem eval_teichmuller_mul_monomial (c : S) (s : ι → ℕ) (z : ι → WittVector p S)
    (α : WittIndex dep →₀ ℕ) (a : K) :
    eval K dep (fun l => teichmuller p (c ^ s l) * z l) (monomial α a) =
      c ^ α.weight (coordWeight p dep s) * eval K dep z (monomial α a) := by
  have power_eq : c ^ α.weight (coordWeight p dep s) =
      α.prod fun v (k : ℕ) => ((c ^ s v.1) ^ p ^ (v.2 : ℕ)) ^ k := by
    simp only [Finsupp.weight_apply, Finsupp.sum, Finsupp.prod, ← pow_mul,
      Finset.prod_pow_eq_pow_sum]
    simp [coordWeight, mul_comm]
  simp only [power_eq, eval, aeval_monomial, coeff_teichmuller_mul, mul_pow, Finsupp.prod_mul]
  ring

end WittJet
