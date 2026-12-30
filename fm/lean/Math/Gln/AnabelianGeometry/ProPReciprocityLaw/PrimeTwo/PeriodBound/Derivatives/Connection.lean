import Gln.AbelianVarieties.MumfordTate.TateForms.Families.AnalyticFunctions.DifferentialClosure
import Gln.AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.PeriodBound.Derivatives.Valuation

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.ProP.Two.SmallDisc.Derivatives

open MumfordTateTateForms.LG Filter

section Saturation

variable {A : Type} [CommRing A] {R : Subring A} {f : A}

theorem two_pow_mul_mem {k k' : ℕ} (mem : 2 ^ k * f ∈ R) (le : k ≤ k') : 2 ^ k' * f ∈ R := by
  rw [← pow_sub_mul_pow 2 le, mul_assoc]
  exact mul_mem (pow_mem (ofNat_mem R 2) _) mem

def saturation (R : Subring A) : Subring A where
  carrier := {f | ∃ k : ℕ, 2 ^ k * f ∈ R}
  zero_mem' := ⟨0, by simp⟩
  one_mem' := ⟨0, by simp⟩
  neg_mem' := fun ⟨k, h⟩ => ⟨k, by simpa using h⟩
  add_mem' := fun ⟨k, h⟩ ⟨k', h'⟩ => ⟨k + k', by
    rw [mul_add]
    exact add_mem (two_pow_mul_mem h (by omega)) (two_pow_mul_mem h' (by omega))⟩
  mul_mem' := fun ⟨k, h⟩ ⟨k', h'⟩ => ⟨k + k', by
    rw [pow_add, mul_mul_mul_comm]
    exact mul_mem h h'⟩

theorem eventually_mem (mem : f ∈ saturation R) : ∀ᶠ k : ℕ in atTop, 2 ^ k * f ∈ R :=
  eventually_atTop.2 (Exists.imp (fun _ h _ => two_pow_mul_mem h) mem)

end Saturation

variable {K₀ K : IntermediateField ℚ ℂ} {n g l c : ℕ} {Φ : Raw K₀ n g} {R S : Subring (BaseFunction Φ)} {I J : Type}

theorem baseDeriv_two_pow_mul (h : Φ.Fam l) (β) (k : ℕ) (f : BaseFunction Φ) : dy Φ β (2 ^ k * f) = 2 ^ k * dy Φ β f :=
  coordDeriv_const_mul h β (2 ^ k) f

def IsStable (S : Subring (BaseFunction Φ)) (c : ℕ) : Prop := ∀ ν, ∀ f ∈ S, 2 ^ c * dy Φ (.single ν 1) f ∈ S

theorem isStable_closure (h : Φ.Fam l) {s : Set (BaseFunction Φ)} (an : Subring.closure s ≤ AnalyticFunctionRing h)
    (mem : ∀ ν, ∀ f ∈ s, 2 ^ c * dy Φ (.single ν 1) f ∈ Subring.closure s) :
    IsStable (.closure s) c := by
  intro ν f hf
  induction hf using Subring.closure_induction with
  | mem f hf => exact mem ν f hf
  | zero => simp [coordDeriv_zero_fun h]
  | one => simp [coordDeriv_single_one h]
  | neg f _ ih => simpa [coordDeriv_neg h] using ih
  | add f f' hf hf' ih ih' => simpa only [coordDeriv_add h _ (an hf) (an hf'), mul_add] using add_mem ih ih'
  | mul f f' hf hf' ih ih' =>
    rw [coordDeriv_single_mul h _ (an hf) (an hf'), mul_add, ← mul_assoc, mul_left_comm _ f]
    exact add_mem (mul_mem ih hf') (mul_mem hf ih')

theorem exists_isStable (h : MumfordTateTateForms.LG.Std Φ K l) (le : RegK Φ K ≤ saturation R) :
    ∃ S ≤ R ⊓ RegK Φ K, RegK Φ K ≤ saturation S ∧ ∀ᶠ c in atTop, IsStable S c := by
  let G : Set (BaseFunction Φ) := Set.range (yy Φ) ∪ {fun τ : Φ.T => Φ.a τ, (bd Φ)⁻¹, fun _ : Φ.T => (Φ.b : ℂ)⁻¹}
  have finite : G.Finite := (Set.finite_range _).union (((Set.finite_singleton _).insert _).insert _)
  have regular : G ⊆ RegK Φ K := Set.union_subset
    (Set.range_subset_iff.2 fun i => pol_le (coordinate_mem_polynomialFunctions i)) fun _ => generator_mem_regularSubring
  have scale (k : ℕ) {f} (hf : f ∈ RegK Φ K) : 2 ^ k * f ∈ RegK Φ K := mul_mem (pow_mem (ofNat_mem _ 2) _) hf
  obtain ⟨k, hk⟩ := (finite.eventually_all.2 fun f hf => eventually_mem (le (regular hf))).exists
  let s : Set (BaseFunction Φ) := ↑(R ⊓ RegK Φ K) ∩ Set.range (cst Φ) ∪ (2 ^ k * ·) '' G
  have small : Subring.closure s ≤ R ⊓ RegK Φ K := Subring.closure_le.2 <| Set.union_subset
    Set.inter_subset_left (Set.image_subset_iff.2 fun f hf => ⟨hk f hf, scale k (regular hf)⟩)
  have generator {f} (hf : f ∈ G) : f ∈ saturation (.closure s) :=
    ⟨k, Subring.subset_closure (.inr ⟨f, hf, rfl⟩)⟩
  have large : RegK Φ K ≤ saturation (.closure s) := by
    refine Subring.closure_le.2 (Set.union_subset (Subring.closure_le.2 (Set.union_subset ?_
      fun _ hf => generator (.inl hf))) fun _ hf => generator (.inr hf))
    rintro _ ⟨x, hx, rfl⟩
    have mem := pol_le (const_mem_polynomialSubring (Φ := Φ) hx)
    obtain ⟨j, hj⟩ := le mem
    exact ⟨j, Subring.subset_closure (.inl ⟨⟨hj, scale j mem⟩, 2 ^ j * x, rfl⟩)⟩
  refine ⟨_, small, large, ?_⟩
  filter_upwards [eventually_all.2 fun ν => finite.eventually_all.2 fun f hf =>
    eventually_mem (large (coordDeriv_mem_regular h (.single ν 1) (scale k (regular hf))))] with c hc
  refine isStable_closure h.fam (fun _ hf => regularSubring_le_analyticSubring h.fam (small hf).2) ?_
  rintro ν _ (⟨-, x, rfl⟩ | ⟨f, hf, rfl⟩)
  · simp [coordDeriv_const_of_ne_zero h.fam]
  · exact hc ν f hf

theorem baseDeriv_mem_of_stable (h : Φ.Fam l) {M : Set (J → BaseFunction Φ)}
    (stable : ∀ ν, ∀ F ∈ M, (fun j => 2 ^ c * dy Φ (.single ν 1) (F j)) ∈ M) {F : J → BaseFunction Φ}
    (an : ∀ j, F j ∈ AnalyticFunctionRing h) (mem : F ∈ M) (β : Fin n →₀ ℕ) :
    (fun j => 2 ^ (c * β.degree) * dy Φ β (F j)) ∈ M := by
  induction hd : β.degree generalizing β with
  | zero => simpa [(Finsupp.degree_eq_zero_iff β).1 hd, coordDeriv_index_zero h] using mem
  | succ d ih =>
    obtain rfl | ⟨γ, ν, rfl⟩ := eq_zero_or_add_single β
    · simp at hd
    convert stable ν _ (ih γ (by simpa using hd)) using 2 with j
    rw [baseDeriv_two_pow_mul h, coordinateDeriv_coordinateDeriv h _ _ (an j), add_comm γ]
    ring

theorem IsStable.two_pow_mul_baseDeriv_mem (stable : IsStable S c) (h : Φ.Fam l) (le : S ≤ AnalyticFunctionRing h) {f} (mem : f ∈ S)
    (β : Fin n →₀ ℕ) : 2 ^ (c * β.degree) * dy Φ β f ∈ S :=
  baseDeriv_mem_of_stable h (M := {F : Unit → BaseFunction Φ | F () ∈ S}) (F := fun _ => f) (fun ν _ => stable ν _)
    (fun _ => le mem) mem β

theorem IsStable.baseDeriv_mem_span (stable : IsStable S c) (h : Φ.Fam l) (le : S ≤ AnalyticFunctionRing h) {F : I → J → BaseFunction Φ}
    (an : ∀ i j, F i j ∈ AnalyticFunctionRing h)
    (system : ∀ ν i, (fun j => 2 ^ c * dy Φ (.single ν 1) (F i j)) ∈ Submodule.span S (Set.range F))
    (i) (β : Fin n →₀ ℕ) :
    (fun j => 2 ^ (c * β.degree) * dy Φ β (F i j)) ∈ Submodule.span S (Set.range F) := by
  have analytic {G} (mem : G ∈ Submodule.span S (Set.range F)) (j) : G j ∈ AnalyticFunctionRing h := by
    induction mem using Submodule.span_induction with
    | mem G hG => exact hG.elim fun i e => e ▸ an i j
    | zero => exact zero_mem _
    | add _ _ _ _ ih ih' => exact add_mem ih ih'
    | smul s _ _ ih => exact mul_mem (le s.2) ih
  refine baseDeriv_mem_of_stable h (M := (Submodule.span S (Set.range F) : Set (J → BaseFunction Φ)))
    (fun ν G mem => ?_) (an i)
    (Submodule.subset_span (Set.mem_range_self i)) β
  rw [SetLike.mem_coe] at mem ⊢
  induction mem using Submodule.span_induction with
  | mem G hG => exact hG.elim fun i e => e ▸ system ν i
  | zero => simpa only [Pi.zero_apply, coordDeriv_zero_fun h, mul_zero] using! Submodule.zero_mem _
  | add G G' hG hG' ih ih' =>
    simp only [Pi.add_apply, coordDeriv_add h _ (analytic hG _) (analytic hG' _), mul_add]
    exact add_mem ih ih'
  | smul s G hG ih =>
    convert add_mem (Submodule.smul_mem _ (⟨_, stable ν _ s.2⟩ : S) hG) (Submodule.smul_mem _ s ih) using 1
    funext j
    simp only [Pi.add_apply, Pi.smul_apply, Subring.smul_def, smul_eq_mul,
      coordDeriv_single_mul h _ (le s.2) (analytic hG j)]
    ring

end MainClauses.AnabelianReciprocity.ProP.Two.SmallDisc.Derivatives
