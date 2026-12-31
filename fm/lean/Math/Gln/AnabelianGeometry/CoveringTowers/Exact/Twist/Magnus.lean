import Gln.AnabelianGeometry.CoveringTowers.Surface.Lyndon
import Gln.AnabelianGeometry.CoveringTowers.Surface.Relator

set_option autoImplicit false

noncomputable section

namespace MainClauses.AnabelianReciprocity.Tower.Exact.Twist.Magnus

open Function
open scoped commutatorElement

variable {Q R R' A A' M κ : Type} [Group Q] [TopologicalSpace Q] [CommRing R] [CommRing R'] [Ring A]
  [Algebra R A] [Ring A'] [Algebra R' A'] [AddCommGroup M] [Module A M] [Module R M] [IsScalarTower R A M]
  [TopologicalSpace M] {ψ : Q →* A} {f : Q → M} {s : R}

structure IsCrossedHom (ψ : Q →* A) (f : Q → M) : Prop where
  continuous : Continuous f
  map_mul : ∀ x y, f (x * y) = f x + ψ x • f y

def IsChart (x : Q) (y : κ → Q) : Prop :=
  ∃ z, ∀ H : Subgroup Q, x ∈ H → (∀ l, y l ∈ H) →
    z * x * z⁻¹ ∈ H ∧ (IsClosed (H : Set Q) → z ∈ H → ∀ q, q ∈ H)

omit [TopologicalSpace Q] in
theorem map_commutator {u : Q} (hu : ψ u = algebraMap R A (s + 1)) (q : Q) : ψ ⁅u, q⁆ = 1 := by
  have : ψ (u * q) = ψ (q * u) := by rw [map_mul, map_mul, hu, Algebra.commutes]
  rw [commutatorElement_def, mul_assoc, map_mul, this, ← map_mul, ← mul_inv_rev, mul_inv_cancel, map_one]

namespace IsCrossedHom

variable (hf : IsCrossedHom ψ f)
include hf

theorem map_one : f 1 = 0 := by simpa using hf.map_mul 1 1

def zeros : Subgroup Q where
  carrier := {x | f x = 0}
  one_mem' := hf.map_one
  mul_mem' {x y} (hx : f x = 0) (hy : f y = 0) := by simp [hf.map_mul, hx, hy]
  inv_mem' {x} (hx : f x = 0) := by simpa [hx, hf.map_one] using (hf.map_mul x⁻¹ x).symm

theorem map_conj (z x : Q) : f (z * x * z⁻¹) = ψ z • f x + (f z - ψ (z * x * z⁻¹) • f z) := by
  have := hf.map_mul (z * x * z⁻¹) z
  rw [inv_mul_cancel_right, hf.map_mul] at this
  linear_combination (norm := abel) -this

theorem map_commutator {u : Q} (hu : ψ u = algebraMap R A (s + 1)) (q : Q) :
    f ⁅u, q⁆ = s • f q - (ψ q • f u - f u) := by
  have := hf.map_mul ⁅u, q⁆ (q * u)
  rw [Magnus.map_commutator hu, show ⁅u, q⁆ * (q * u) = u * q by group, hf.map_mul, hf.map_mul q, hu,
    algebraMap_smul, add_smul, one_smul, one_smul] at this
  linear_combination (norm := abel) -this

theorem eq_zero [T1Space M] {x : Q} {y : κ → Q} (h : IsChart x y) {m : ℕ}
    (hm : ψ (x ^ m) = algebraMap R A (s + 1)) (hs : IsSMulRegular M s) (hx : f x = 0) (hy : ∀ l, f (y l) = 0)
    (q : Q) : f q = 0 := by
  obtain ⟨z, hz⟩ := h
  obtain ⟨h₁, h₂⟩ := hz hf.zeros hx hy
  refine h₂ (isClosed_singleton.preimage hf.continuous) (hs.right_eq_zero_of_smul ?_) q
  have h₃ : f (x ^ m) = 0 := hf.zeros.pow_mem hx m
  have h₄ : f (x ^ m * ((z * x * z⁻¹) ^ m)⁻¹) = 0 := hf.zeros.mul_mem h₃ (inv_mem (pow_mem h₁ m))
  rw [conj_pow, show x ^ m * (z * x ^ m * z⁻¹)⁻¹ = ⁅x ^ m, z⁆ by group, hf.map_commutator hm] at h₄
  simpa [h₃] using h₄

end IsCrossedHom

variable [DecidableEq κ] [TopologicalSpace A] [TopologicalSpace A']

variable (κ) in
structure Frame (ψ : Q →* A) (s : R) where
  pivot : Q
  exponent : ℕ
  other : κ → Q
  isChart : IsChart pivot other
  map_pow : ψ (pivot ^ exponent) = algebraMap R A (s + 1)
  cocycle : κ → Q → A
  isCrossedHom : ∀ m, IsCrossedHom ψ (cocycle m)
  cocycle_commutator : ∀ l m, cocycle m ⁅pivot ^ exponent, other l⁆ = if l = m then algebraMap R A s ^ 2 else 0

namespace Frame

variable (F : Frame κ ψ s)

def cycle (l : κ) : Q := ⁅F.pivot ^ F.exponent, F.other l⁆

theorem map_cycle (l : κ) : ψ (F.cycle l) = 1 := map_commutator F.map_pow _

theorem cocycle_cycle (l m : κ) : F.cocycle m (F.cycle l) = if l = m then algebraMap R A (s ^ 2) else 0 :=
  _root_.map_pow (algebraMap R A) s 2 ▸ F.cocycle_commutator l m

def matrix (α : Q → Q) : Matrix κ κ A := .of fun l m => F.cocycle m (α (F.cycle l))

theorem matrix_id : F.matrix id = s ^ 2 • 1 := by
  ext l m
  simp only [matrix, Matrix.of_apply, id, cocycle_cycle, Matrix.smul_apply, Matrix.one_apply, smul_ite, smul_zero,
    Algebra.algebraMap_eq_smul_one]

def map (φ : A →+* A') (hφ : Continuous φ) {ψ' : Q →* A'} (hψ : ∀ x, φ (ψ x) = ψ' x) {s' : R'}
    (hs : φ (algebraMap R A s) = algebraMap R' A' s') : Frame κ ψ' s' where
  pivot := F.pivot
  exponent := F.exponent
  other := F.other
  isChart := F.isChart
  map_pow := by simp only [← hψ, F.map_pow, map_add, map_one, hs]
  cocycle m x := φ (F.cocycle m x)
  isCrossedHom m := ⟨hφ.comp (F.isCrossedHom m).continuous, by simp [(F.isCrossedHom m).map_mul, hψ]⟩
  cocycle_commutator := by simp [F.cocycle_commutator, apply_ite φ, hs]

theorem exists_smul_eq [IsTopologicalGroup Q] [T1Space M] (hs : IsSMulRegular M s) (hf : IsCrossedHom ψ f)
    (h : ∀ l, f (F.cycle l) = 0) : ∃ v, ∀ q, s • f q = ψ q • v - v := by
  have : IsCrossedHom ψ fun q => f ⁅F.pivot ^ F.exponent, q⁆ := by
    refine ⟨hf.continuous.comp (by fun_prop :
      Continuous fun q => F.pivot ^ F.exponent * q * (F.pivot ^ F.exponent)⁻¹ * q⁻¹), fun x y => ?_⟩
    simp only [hf.map_commutator F.map_pow, hf.map_mul, map_mul, mul_smul, smul_add, smul_sub, smul_comm s (ψ x)]
    abel
  refine ⟨f (F.pivot ^ F.exponent), fun q => ?_⟩
  rw [← sub_eq_zero, ← hf.map_commutator F.map_pow]
  exact this.eq_zero F.isChart F.map_pow hs (by rw [(Commute.pow_self _ _).commutator_eq, hf.map_one]) h q

variable [Fintype κ]

omit [TopologicalSpace M] in
theorem sum_cocycle_cycle (v : κ → M) (l : κ) : ∑ m, F.cocycle m (F.cycle l) • v m = s ^ 2 • v l := by
  simp only [cocycle_cycle, ite_smul, zero_smul, algebraMap_smul, Fintype.sum_ite_eq]

variable [IsTopologicalAddGroup M] [ContinuousSMul A M]

omit [Module R M] [IsScalarTower R A M] in
theorem isCrossedHom_sum (v : κ → M) : IsCrossedHom ψ fun q => ∑ m, F.cocycle m q • v m :=
  ⟨continuous_finsetSum _ fun m _ => (F.isCrossedHom m).continuous.smul continuous_const, fun x y => by
    simp only [(F.isCrossedHom _).map_mul, add_smul, Finset.sum_add_distrib, smul_assoc, Finset.smul_sum]⟩

variable [IsTopologicalGroup Q]

theorem sum_cocycle_smul [T1Space M] (hs : IsSMulRegular M s) (hf : IsCrossedHom ψ f) {q : Q} (hq : ψ q = 1) :
    ∑ m, F.cocycle m q • f (F.cycle m) = s ^ 2 • f q := by
  have h := F.isCrossedHom_sum fun m => f (F.cycle m)
  have : IsCrossedHom ψ fun q => ∑ m, F.cocycle m q • f (F.cycle m) - s ^ 2 • f q := by
    refine ⟨h.continuous.sub ((hf.continuous.const_smul (algebraMap R A (s ^ 2))).congr fun _ =>
      algebraMap_smul ..), fun x y => ?_⟩
    rw [h.map_mul, hf.map_mul, smul_add, smul_sub, smul_comm _ (ψ x), add_sub_add_comm]
  obtain ⟨v, hv⟩ := F.exists_smul_eq hs this fun l => by rw [sum_cocycle_cycle, sub_self]
  exact sub_eq_zero.1 (hs.right_eq_zero_of_smul (by rw [hv, hq, one_smul, sub_self]))

theorem matrix_mul [IsTopologicalRing A] [T1Space A] (hs : IsSMulRegular A s) {α β : MulAut Q} (hc : Continuous α)
    (hα : ∀ x, ψ (α x) = ψ x) (hβ : ∀ x, ψ (β x) = ψ x) :
    F.matrix β * F.matrix α = s ^ 2 • F.matrix ⇑(α * β) :=
  Matrix.ext fun l m => F.sum_cocycle_smul (f := fun q => F.cocycle m (α q)) hs
    ⟨(F.isCrossedHom m).continuous.comp hc, fun x y => by rw [map_mul, (F.isCrossedHom m).map_mul, hα]⟩
    ((hβ _).trans (F.map_cycle l))

end Frame

variable {p g : ℕ}

omit [DecidableEq κ] in
theorem isChart (e : SurfaceGroup p g ≃ₜ* Q) {i : Fin g ⊕ Fin g} (σ : κ ≃ {j // j ≠ i ∧ j ≠ i.swap}) :
    IsChart (e (SurfaceGroup.gen p g i)) fun l => e (SurfaceGroup.gen p g (σ l)) := by
  let x j := e (SurfaceGroup.gen p g j)
  refine ⟨x i.swap, fun H hx hy => ?_⟩
  have hj (j) (h : j ≠ i.swap) : x j ∈ H := by
    by_cases h' : j = i
    exacts [h' ▸ hx, by simpa using hy (σ.symm ⟨j, h', h⟩)]
  refine ⟨?_, fun hH hz => e.surjective.forall.2 <| (SurfaceGroup.topologicallyGenerates p g).mem
    (U := H.comap e.toMonoidHom) (hH.preimage e.continuous) <| Set.range_subset_iff.2 fun j =>
      (eq_or_ne j i.swap).elim (· ▸ hz) (hj j)⟩
  have key (a : Fin g) (h : ∀ b ≠ a, Sum.inl b ≠ i.swap ∧ Sum.inr b ≠ i.swap) : ⁅x (.inl a), x (.inr a)⁆ ∈ H := by
    have hprod (l : List (Fin g)) (hl : a ∉ l) : (l.map fun b => ⁅x (.inl b), x (.inr b)⁆).prod ∈ H :=
      H.list_prod_mem <| List.forall_mem_map.2 fun b hb =>
        have := h b (ne_of_mem_of_not_mem hb hl)
        H.commutator_le_self (Subgroup.commutator_mem_commutator (hj _ this.1) (hj _ this.2))
    have hrel : (List.ofFn fun b => ⁅x (.inl b), x (.inr b)⁆).prod ∈ H := by
      change surfaceRelator x ∈ H
      rw [← map_surfaceRelator, SurfaceGroup.surfaceRelator_gen, map_one]
      exact H.one_mem
    obtain ⟨l, l', hl⟩ := List.append_of_mem (List.mem_finRange a)
    have hn := (List.nodup_middle.1 (hl ▸ List.nodup_finRange g)).notMem
    rw [List.mem_append, not_or] at hn
    rwa [List.ofFn_eq_map, hl, List.map_append, List.prod_append, List.map_cons, List.prod_cons,
      H.mul_mem_cancel_left (hprod l hn.1), H.mul_mem_cancel_right (hprod l' hn.2)] at hrel
  refine (H.mul_mem_cancel_right (inv_mem hx)).1 (?_ : ⁅x i.swap, x i⁆ ∈ H)
  obtain a | a := i
  · exact commutatorElement_inv (G := Q) .. ▸ inv_mem (key a (by simp))
  · exact key a (by simp)

variable [Fact p.Prime] [IsTopologicalGroup Q] [CompactSpace Q] [TotallyDisconnectedSpace Q] [IsTopologicalRing A]

theorem exists_isCrossedHom [Fintype κ] {π : FreeProP p κ →ₜ* Q} (hπ : Surjective π) {w : FreeProP p κ}
    (hw : π.toMonoidHom.ker = consequences w) (Ψ : Iwasawa p Q →+* A) (hΨ : Continuous Ψ)
    (hψ : ∀ x, Ψ (Iwasawa.of p x) = ψ x) {v : κ → A} (hv : ∑ j, Ψ (fox π w j) * v j = 0) :
    ∃ f : Q → A, IsCrossedHom ψ f ∧ ∀ j, f (π (FreeProP.gen p j)) = v j := by
  let d u := ∑ j, Ψ (fox π u j) * v j
  have hd (u u') : d (u * u') = d u + ψ (π u) * d u' := by
    simp [d, fox_mul, add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc, hψ]
  have h₀ (u) (hu : π u = 1) : d u = 0 := by
    obtain ⟨a, ha⟩ := (exists_fox_eq_smul_iff hπ (hw.ge (mem_consequences w)) u).2
      (Subgroup.mem_sup_left (hw.le hu))
    simp [d, ha, mul_assoc, ← Finset.mul_sum, hv]
  obtain ⟨f, hf⟩ : ∃ f : Q → A, ∀ u, f (π u) = d u := ⟨fun q => d (surjInv hπ q), fun u => by
    simpa [h₀ (u⁻¹ * surjInv hπ (π u)) (by simp [surjInv_eq])] using hd u (u⁻¹ * surjInv hπ (π u))⟩
  refine ⟨f, ⟨(Profinite.isQuotientMap_of_surjective π hπ).continuous_iff.2 ?_,
    hπ.forall₂.2 fun u u' => by rw [← map_mul, hf, hf, hf, hd, smul_eq_mul]⟩, by simp [hf, d, Pi.single_apply]⟩
  rw [show f ∘ π = d from funext hf]
  exact continuous_finsetSum _ fun j _ => (hΨ.comp ((continuous_apply j).comp (continuous_fox π))).mul_const _

theorem nonempty_frame (e : SurfaceGroup p g ≃ₜ* Q) (Ψ : Iwasawa p Q →+* A) (hΨ : Continuous Ψ)
    (hψ : ∀ x, Ψ (Iwasawa.of p x) = ψ x) {i : Fin g ⊕ Fin g} {n : ℕ}
    (hn : ψ (e (SurfaceGroup.gen p g i) ^ n) = algebraMap R A (s + 1)) :
    Nonempty (Frame (Fin (2 * g - 2)) ψ s) := by
  have hi : i ≠ i.swap := by cases i <;> simp
  obtain ⟨σ⟩ : Nonempty (Fin (2 * g - 2) ≃ {j // j ≠ i ∧ j ≠ i.swap}) := Fintype.card_eq.1 <| by
    rw [Fintype.card_of_subtype {i, i.swap}ᶜ (by simp), Finset.card_compl, Finset.card_pair hi]
    simp [two_mul]
  let π := (e : SurfaceGroup p g →ₜ* Q).comp (SurfaceGroup.presentation p g)
  have hπ (j) : π (FreeProP.gen p j) = e (SurfaceGroup.gen p g j) := congrArg e (SurfaceGroup.presentation_gen ..)
  obtain ⟨w, hw⟩ : ∃ w, Ψ (fox π (relator p g) i.swap) * w = algebraMap R A s := by
    obtain ⟨ε, u, v, h⟩ := exists_fox_relator_eq π i
    obtain ⟨w, hw⟩ := sub_one_dvd_pow_sub_one (ψ (e (SurfaceGroup.gen p g i))) n
    rw [← map_pow, hn, map_add, map_one, add_sub_cancel_right] at hw
    have hinv (q : Q) : ψ q * ψ q⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
    refine ⟨ε • (ψ (π v)⁻¹ * w * ψ (π u)⁻¹), ?_⟩
    rw [mul_smul_comm, ← smul_mul_assoc, ← map_zsmul, h]
    trans ψ (π u) * ((ψ (e (SurfaceGroup.gen p g i)) - 1) * (ψ (π v) * ψ (π v)⁻¹) * w) * ψ (π u)⁻¹
    · simp only [map_sub, map_mul, hψ, hπ]
      noncomm_ring
    · rw [hinv, mul_one, ← hw, ← Algebra.commutes, mul_assoc, hinv, mul_one]
  choose f hf hgen using fun m => exists_isCrossedHom (π := π) (w := relator p g)
    (e.surjective.comp (SurfaceGroup.presentation_surjective p g))
    ((MonoidHom.ker_comp_of_injective _ e.toMonoidHom e.injective).trans (SurfaceGroup.ker_presentation p g)) Ψ hΨ hψ
    (v := Pi.single (σ m).1 (algebraMap R A s) - Pi.single i.swap (w * Ψ (fox π (relator p g) (σ m))))
    (by rw [← dotProduct, dotProduct_sub, dotProduct_single, dotProduct_single, ← mul_assoc, hw, Algebra.commutes,
      sub_self])
  simp only [hπ] at hgen
  refine ⟨_, n, _, isChart e σ, hn, f, hf, fun l m => ?_⟩
  have h₀ : f m (e (SurfaceGroup.gen p g i) ^ n) = 0 :=
    (hf m).zeros.pow_mem ((hgen m i).trans (by simp [hi, (σ m).2.1])) n
  simp [(hf m).map_commutator hn, h₀, hgen, Pi.single_apply, (σ l).2.2, Subtype.val_inj, Algebra.smul_def, sq]

end MainClauses.AnabelianReciprocity.Tower.Exact.Twist.Magnus
