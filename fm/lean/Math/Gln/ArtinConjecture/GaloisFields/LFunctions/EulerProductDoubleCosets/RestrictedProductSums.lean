import Gln.ArtinConjecture.GaloisFields.LFunctions.EulerProductDoubleCosets.FiniteProductSeries
import Gln.ForMathlib.Compatibility.MemLp
set_option autoImplicit false
open Filter Topology
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.z6eul

variable {J : Type} {Y : J → Type}

def FinitelySupportedFamilies (o : ∀ j, Y j) : Type := {x : ∀ j, Y j // {j | x j ≠ o j}.Finite}

variable {o : ∀ j, Y j}

def supp (x : FinitelySupportedFamilies o) : Finset J := x.2.toFinset

theorem mem_supp (x : FinitelySupportedFamilies o) (j : J) : j ∈ supp x ↔ x.1 j ≠ o j := by
  simp [supp]

theorem fprod_eq {M : Type} [CommMonoid M] (φ : ∀ j, Y j → M) (h1 : ∀ j, φ j (o j) = 1) (x : FinitelySupportedFamilies o)
    (T : Finset J) (hT : supp x ⊆ T) : ∏ᶠ j, φ j (x.1 j) = ∏ j ∈ T, φ j (x.1 j) := by
  apply finprod_eq_prod_of_mulSupport_subset
  intro j hj
  apply hT
  rw [mem_supp]
  intro h; apply hj; simp [h, h1]

theorem summable_norm_finprod [∀ j, DecidableEq (Y j)] (φ : ∀ j, Y j → ℂ) (h1 : ∀ j, φ j (o j) = 1) (hs : ∀ j, Summable fun y => ‖φ j y‖)
    (hg : Summable fun j => ∑' y, if y = o j then 0 else ‖φ j y‖) :
    Summable fun x : FinitelySupportedFamilies o => ‖∏ᶠ j, φ j (x.1 j)‖ := by
  have ha0 : ∀ j, 0 ≤ ∑' y, if y = o j then (0 : ℝ) else ‖φ j y‖ :=
    fun j => tsum_nonneg fun y => by split_ifs <;> simp
  have hA : ∀ j, ∑' y, ‖φ j y‖ = 1 + ∑' y, if y = o j then (0 : ℝ) else ‖φ j y‖ := fun j => by
    rw [(hs j).tsum_eq_add_tsum_ite (o j), h1, norm_one]
  refine summable_of_sum_le (c := Real.exp (∑' j, ∑' y, if y = o j then (0 : ℝ) else ‖φ j y‖))
    (fun _ => norm_nonneg _) ?_
  intro u
  let T := u.biUnion supp
  let e : FinitelySupportedFamilies o → (∀ j : T, Y j) := fun x j => x.1 j
  have hsub : ∀ x ∈ u, supp x ⊆ T := fun x hx => Finset.subset_biUnion_of_mem supp hx
  have hinj : Set.InjOn e u := by
    intro x hx y hy hxy
    apply Subtype.ext; funext j
    by_cases hj : j ∈ T
    · exact congrFun hxy ⟨j, hj⟩
    · have hx' : x.1 j = o j := by by_contra h; exact hj (hsub x hx ((mem_supp x j).2 h))
      have hy' : y.1 j = o j := by by_contra h; exact hj (hsub y hy ((mem_supp y j).2 h))
      rw [hx', hy']
  have hval : ∀ x ∈ u, ‖∏ᶠ j, φ j (x.1 j)‖ = ∏ j : T, ‖φ j (e x j)‖ := by
    intro x hx
    rw [fprod_eq φ h1 x T (hsub x hx), norm_prod, ← Finset.prod_coe_sort]
  have hF := fp (fun (j : T) (y : Y j) => ‖φ j y‖) (fun j => by simpa using (hs j))
  calc ∑ x ∈ u, ‖∏ᶠ j, φ j (x.1 j)‖ = ∑ z ∈ u.image e, ∏ j : T, ‖φ j (z j)‖ := by
        rw [Finset.sum_image hinj]; exact Finset.sum_congr rfl hval
    _ ≤ ∑' z : (∀ j : T, Y j), ∏ j : T, ‖φ j (z j)‖ :=
        hF.summable.sum_le_tsum _ (fun _ _ => Finset.prod_nonneg fun _ _ => norm_nonneg _)
    _ = ∏ j : T, ∑' y, ‖φ j y‖ := hF.tsum_eq
    _ = ∏ j : T, (1 + ∑' y, if y = o j then (0 : ℝ) else ‖φ j y‖) :=
        Finset.prod_congr rfl fun j _ => hA j
    _ ≤ ∏ j : T, Real.exp (∑' y, if y = o j then (0 : ℝ) else ‖φ j y‖) :=
        Finset.prod_le_prod₀ (fun j _ => by linarith [ha0 j]) fun j _ => by
          linarith [Real.add_one_le_exp (∑' y, if y = o j then (0 : ℝ) else ‖φ j y‖)]
    _ = Real.exp (∑ j : T, ∑' y, if y = o j then (0 : ℝ) else ‖φ j y‖) := (Real.exp_sum _ _).symm
    _ ≤ Real.exp (∑' j, ∑' y, if y = o j then (0 : ℝ) else ‖φ j y‖) := Real.exp_le_exp.2 (by
        rw [Finset.sum_coe_sort T (fun j => ∑' y, if y = o j then (0 : ℝ) else ‖φ j y‖)]
        exact hg.sum_le_tsum _ fun j _ => ha0 j)

def extendByBasePoint (s : Finset J) (z : ∀ j : s, Y j) : FinitelySupportedFamilies o :=
  ⟨fun j => if h : j ∈ s then z ⟨j, h⟩ else o j, by
    apply s.finite_toSet.subset
    intro j hj
    by_contra h
    exact hj (dif_neg (show j ∉ s from h))⟩

theorem restrictedFamily_mk_apply (s : Finset J) (z : ∀ j : s, Y j) (j : J) :
    (extendByBasePoint (o := o) s z).1 j = if h : j ∈ s then z ⟨j, h⟩ else o j := rfl

theorem tsum_ne [∀ j, DecidableEq (Y j)] (φ : ∀ j, Y j → ℂ) (j : J) :
    ∑' y : {y : Y j // y ≠ o j}, φ j y = ∑' y, if y = o j then 0 else φ j y := by
  rw [show (fun y => if y = o j then 0 else φ j y) = Set.indicator {y | y ≠ o j} (φ j) from
    funext fun y => by by_cases h : y = o j <;> simp [h]]
  exact tsum_subtype {y | y ≠ o j} (φ j)

theorem fiber_sum [∀ j, DecidableEq (Y j)] (φ : ∀ j, Y j → ℂ) (h1 : ∀ j, φ j (o j) = 1) (hs : ∀ j, Summable fun y => ‖φ j y‖)
    (s : Finset J) :
    HasSum (fun x : (supp (o := o)) ⁻¹' {s} => ∏ᶠ j, φ j (x.1.1 j))
      (∏ j ∈ s, ∑' y, if y = o j then 0 else φ j y) := by
  have hx : ∀ x : (supp (o := o)) ⁻¹' {s}, supp x.1 = s := fun x => x.2
  let E : (supp (o := o)) ⁻¹' {s} ≃ (∀ j : s, {y : Y j // y ≠ o j}) :=
  { toFun := fun x j => ⟨x.1.1 j, (mem_supp x.1 j).1 (by rw [hx x]; exact j.2)⟩
    invFun := fun z => ⟨extendByBasePoint s (fun j => (z j).1), by
        show supp _ = s
        ext j; rw [mem_supp, restrictedFamily_mk_apply]
        by_cases h : j ∈ s
        · simp only [h, dif_pos, ne_eq, iff_true]; exact (z ⟨j, h⟩).2
        · simp [h]⟩
    left_inv := fun x => by
      apply Subtype.ext; apply Subtype.ext; funext j
      dsimp only
      rw [restrictedFamily_mk_apply]
      by_cases h : j ∈ s
      · simp [h]
      · have : x.1.1 j = o j := by
          by_contra h'; exact h (by rw [← hx x]; exact (mem_supp x.1 j).2 h')
        simp [h, this]
    right_inv := fun z => by
      funext j; apply Subtype.ext
      dsimp only
      rw [restrictedFamily_mk_apply]; simp [j.2] }
  have hF := fp (fun (j : s) (y : {y : Y j // y ≠ o j}) => φ j y.1) (fun j => (hs j).subtype _)
  have : (fun x : (supp (o := o)) ⁻¹' {s} => ∏ᶠ j, φ j (x.1.1 j)) =
      (fun z : (∀ j : s, {y : Y j // y ≠ o j}) => ∏ j : s, φ j (z j).1) ∘ E := by
    funext x
    simp only [Function.comp]
    rw [fprod_eq φ h1 x.1 s (by rw [hx x]), ← Finset.prod_coe_sort]
    rfl
  rw [this, E.hasSum_iff]
  have hv : (∏ j ∈ s, ∑' y, if y = o j then 0 else φ j y) = ∏ j : s, ∑' y : {y : Y j // y ≠ o j}, φ j y := by
    rw [← Finset.prod_coe_sort]
    exact Finset.prod_congr rfl fun j _ => (tsum_ne φ j).symm
  rw [hv]; exact hF

theorem ip [∀ j, DecidableEq (Y j)] (φ : ∀ j, Y j → ℂ) (h1 : ∀ j, φ j (o j) = 1) (hs : ∀ j, Summable fun y => ‖φ j y‖)
    (hg : Summable fun j => ∑' y, if y = o j then 0 else ‖φ j y‖) :
    HasProd (fun j => ∑' y, φ j y) (∑' x : FinitelySupportedFamilies o, ∏ᶠ j, φ j (x.1 j)) := by
  have hsum : Summable fun x : FinitelySupportedFamilies o => ∏ᶠ j, φ j (x.1 j) := (summable_norm_finprod φ h1 hs hg).of_norm
  have exists_place_above₆ := hsum.hasSum.tsum_fiberwise supp
  have h2 : HasSum (fun s : Finset J => ∏ j ∈ s, ∑' y, if y = o j then 0 else φ j y)
      (∑' x : FinitelySupportedFamilies o, ∏ᶠ j, φ j (x.1 j)) := by
    have key : (fun s : Finset J => ∏ j ∈ s, ∑' y, if y = o j then 0 else φ j y) =
        fun c => ∑' b : (supp (o := o)) ⁻¹' {c}, ∏ᶠ j, φ j (b.1.1 j) :=
      funext fun s => ((fiber_sum φ h1 hs s).tsum_eq).symm
    rw [key]; exact exists_place_above₆
  have h3 := hasProd_one_add_of_hasSum_prod h2
  have key : (fun j => ∑' y, φ j y) = fun j => 1 + ∑' y, if y = o j then 0 else φ j y := by
    funext j
    rw [(hs j).of_norm.tsum_eq_add_tsum_ite (o j), h1]
  rw [key]; exact h3

end ArtinGaloisProofs.z6eul
