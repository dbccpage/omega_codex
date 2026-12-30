module
public import Gln.AbcConjecture.NumberFields.ThetaHeights.ThetaFamily.TotalSpace
import Mathlib.Analysis.Complex.TaylorSeries

@[expose] public section

noncomputable section

namespace AbcNumberFields.ThetaHeights

open Matrix Complex

variable {g : ℕ}

open scoped ContDiff
open AbcNumberFields.Preliminaries₃

def zeroSection (g : ℕ) : TotalRing g →ₐ[ℂ] BaseRing g :=
  smoothRing.pullback (fun x => Sum.elim x fun t => t.elim (x none) fun _ => 0)
    (by
      refine ContDiff.contDiffOn (contDiff_pi.2 fun i => ?_)
      rcases i with s | _ | j
      · exact (by fun_prop : ContDiff ℂ ∞ fun x : BaseIndex g → ℂ => x s)
      · exact (by fun_prop : ContDiff ℂ ∞ fun x : BaseIndex g → ℂ => x none)
      · exact contDiff_const) fun _ hx => hx

theorem zeroSection_baseToTotal (F : BaseRing g) : zeroSection g (baseToTotal g F) = F :=
  Subtype.ext (funext fun _ => rfl)

theorem zeroSection_thetaCoordinate (M : ℕ) (c : Characteristic g M) :
    zeroSection g (thetaCoordinate M c) = thetaNull M c := by
  refine Subtype.ext (funext fun x => ?_)
  show x.1 none * levelMoment 0 M (baseMatrix fun t => x.1 t) ((1 : ℂ) • fun _ => (0 : ℂ)) c =
    x.1 none * levelMoment 0 M (baseMatrix x.1) 0 c
  rw [one_smul]
  rfl

private def fibreVector (w : Fin g → ℂ) : TotalIndex g → ℂ := Sum.elim 0 fun o => o.elim 0 w

private def zeroPoint (y : BaseIndex g → ℂ) : TotalIndex g → ℂ := Sum.elim y fun t => t.elim (y none) fun _ => 0

private theorem zeroPoint_add_smul_mem {y : BaseIndex g → ℂ} (hy : y ∈ baseOpen g) (w : Fin g → ℂ) (t : ℂ) :
    zeroPoint y + t • fibreVector w ∈ totalOpen g := by
  have h : (fun s => (zeroPoint y + t • fibreVector w) (.inl s)) = y := by
    funext s
    simp [zeroPoint, fibreVector]
  show (fun s => (zeroPoint y + t • fibreVector w) (.inl s)) ∈ baseOpen g
  rw [h]
  exact hy

private theorem derivation_fibreVector (w : Fin g → ℂ) (G : TotalRing g) :
    smoothRing.derivation (totalOpen g) (fibreVector w) G =
      ∑ j, (2 * Real.pi * I * w j) • fibreDerivation j G := by
  have hv : fibreVector w = ∑ j, w j • (Pi.single (.inr (some j)) 1 : TotalIndex g → ℂ) := by
    funext t
    rcases t with s | _ | j <;> simp [fibreVector, Finset.sum_apply, Pi.single_apply]
  have h2 := Complex.two_pi_I_ne_zero
  refine Subtype.ext (funext fun x => ?_)
  change fderiv ℂ (smoothRing.extend G) x (fibreVector w) =
    smoothRing.value x (∑ j, (2 * Real.pi * I * w j) • fibreDerivation j G)
  rw [map_sum, hv, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hD : smoothRing.value x (fibreDerivation j G) =
      (2 * Real.pi * I)⁻¹ * fderiv ℂ (smoothRing.extend G) x (Pi.single (.inr (some j)) 1) := rfl
  rw [map_smul, map_smul, hD, smul_eq_mul, smul_eq_mul]
  linear_combination -(w j * fderiv ℂ (smoothRing.extend G) x (Pi.single (.inr (some j)) 1)) *
    mul_inv_cancel₀ h2

private theorem hasDerivAt_line (G : TotalRing g) (x v : TotalIndex g → ℂ)
    (hx : ∀ t : ℂ, x + t • v ∈ totalOpen g) (t : ℂ) :
    HasDerivAt (fun s : ℂ => smoothRing.extend G (x + s • v))
      (smoothRing.extend (smoothRing.derivation (totalOpen g) v G) (x + t • v)) t := by
  rw [show smoothRing.extend _ (x + t • v) = _ from
    smoothRing.extend_coe (smoothRing.derivation (totalOpen g) v G) ⟨x + t • v, hx t⟩,
    smoothRing.derivation_apply]
  have hG : HasFDerivAt (smoothRing.extend G) (fderiv ℂ (smoothRing.extend G) (x + t • v)) (x + t • v) :=
    (smoothRing.differentiableAt_extend G (hx t)).hasFDerivAt
  have hl : HasDerivAt (fun s : ℂ => x + s • v) v t := by
    simpa using ((hasDerivAt_id t).smul_const v).const_add x
  exact hG.comp_hasDerivAt t hl

private theorem iteratedDeriv_line (x v : TotalIndex g → ℂ) (hx : ∀ t : ℂ, x + t • v ∈ totalOpen g)
    (k : ℕ) (G : TotalRing g) :
    iteratedDeriv k (fun s : ℂ => smoothRing.extend G (x + s • v)) =
      fun s => smoothRing.extend ((smoothRing.derivation (totalOpen g) v)^[k] G) (x + s • v) := by
  induction k generalizing G with
  | zero => simp
  | succ k ih =>
    rw [iteratedDeriv_succ', Function.iterate_succ_apply, ← ih (smoothRing.derivation (totalOpen g) v G)]
    congr 1
    funext t
    exact (hasDerivAt_line G x v hx t).deriv

private theorem extend_line_eq_zero (G : TotalRing g) (x v : TotalIndex g → ℂ)
    (hx : ∀ t : ℂ, x + t • v ∈ totalOpen g)
    (h : ∀ k, smoothRing.extend ((smoothRing.derivation (totalOpen g) v)^[k] G) x = 0) (t : ℂ) :
    smoothRing.extend G (x + t • v) = 0 := by
  have hd : Differentiable ℂ (fun s : ℂ => smoothRing.extend G (x + s • v)) :=
    fun s => (hasDerivAt_line G x v hx s).differentiableAt
  have hk : ∀ n, iteratedDeriv n (fun s : ℂ => smoothRing.extend G (x + s • v)) 0 = 0 := fun n => by
    rw [iteratedDeriv_line x v hx]
    simp only [zero_smul, add_zero]
    exact h n
  have hs := Complex.hasSum_taylorSeries_of_entire hd 0 t
  simp only [hk, smul_zero] at hs
  exact hs.unique hasSum_zero

private def fibreIter (l : List (Fin g)) : TotalRing g →ₗ[ℂ] TotalRing g :=
  l.foldr (fun j L => (fibreDerivation j).toLinearMap ∘ₗ L) LinearMap.id

private theorem fibreIter_apply (l : List (Fin g)) (G : TotalRing g) :
    fibreIter l G = l.foldr (fun j G => fibreDerivation j G) G := by
  induction l with
  | nil => rfl
  | cons j l ih => exact congrArg (fun G => fibreDerivation j G) ih

private theorem zeroSection_foldr_derivation {G : TotalRing g}
    (h : ∀ l : List (Fin g), zeroSection g (l.foldr (fun j G => fibreDerivation j G) G) = 0)
    (w : Fin g → ℂ) (l : List (Fin g)) :
    zeroSection g (l.foldr (fun j G => fibreDerivation j G)
      (smoothRing.derivation (totalOpen g) (fibreVector w) G)) = 0 := by
  rw [← fibreIter_apply, derivation_fibreVector, map_sum, map_sum]
  refine Finset.sum_eq_zero fun j _ => ?_
  have hj := h (l ++ [j])
  rw [List.foldr_append] at hj
  rw [map_smul, map_smul, fibreIter_apply, smul_eq_zero]
  exact Or.inr hj

private theorem zeroSection_iterate {G : TotalRing g}
    (h : ∀ l : List (Fin g), zeroSection g (l.foldr (fun j G => fibreDerivation j G) G) = 0)
    (w : Fin g → ℂ) (k : ℕ) : ∀ l : List (Fin g), zeroSection g (l.foldr (fun j G => fibreDerivation j G)
      ((smoothRing.derivation (totalOpen g) (fibreVector w))^[k] G)) = 0 := by
  induction k with
  | zero => exact h
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact zeroSection_foldr_derivation ih w

theorem eq_zero_of_forall_zeroSection {m : ℕ} {F : TotalRing g}
    (hF : ∀ x x' : totalOpen g, (∀ t, t ≠ .inr none → x.1 t = x'.1 t) →
      x'.1 (.inr none) ^ m * F.1 x = x.1 (.inr none) ^ m * F.1 x')
    (h : ∀ l : List (Fin g), zeroSection g (l.foldr (fun j G => fibreDerivation j G) F) = 0) : F = 0 := by
  have hdiag : ∀ x : totalOpen g, x.1 (.inr none) = x.1 (.inl none) → F.1 x = 0 := by
    intro x hxμ
    have hyo : (fun s => x.1 (.inl s)) ∈ baseOpen g := x.2
    have hmem := zeroPoint_add_smul_mem hyo fun j => x.1 (.inr (some j))
    have hx : x.1 = zeroPoint (fun s => x.1 (.inl s)) + (1 : ℂ) • fibreVector fun j => x.1 (.inr (some j)) := by
      funext t
      rcases t with s | _ | j
      · simp [zeroPoint, fibreVector]
      · simp [zeroPoint, fibreVector, hxμ]
      · simp [zeroPoint, fibreVector]
    have hz0 : zeroPoint (fun s => x.1 (.inl s)) ∈ totalOpen g := by
      have h0 := hmem 0
      rwa [zero_smul, add_zero] at h0
    have hz := extend_line_eq_zero F _ _ hmem (fun k => ?_) 1
    · rw [← hx, smoothRing.extend_coe] at hz
      exact hz
    · have h0 := congrArg (fun G : BaseRing g => G.1 ⟨_, hyo⟩) (zeroSection_iterate h (fun j => x.1 (.inr (some j))) k [])
      exact (smoothRing.extend_coe _ ⟨_, hz0⟩).trans h0
  have hpos : ∀ x : totalOpen g, x.1 (.inl none) ≠ 0 → F.1 x = 0 := by
    intro x hκ
    have he : (fun s => Function.update x.1 (.inr none) (x.1 (.inl none)) (.inl s)) = fun s => x.1 (.inl s) := by
      funext s
      exact Function.update_of_ne Sum.inl_ne_inr _ _
    have hx' : Function.update x.1 (.inr none) (x.1 (.inl none)) ∈ totalOpen g := by
      show (fun s => Function.update x.1 (.inr none) (x.1 (.inl none)) (.inl s)) ∈ baseOpen g
      rw [he]
      exact x.2
    have hd := hdiag ⟨_, hx'⟩ (by simp)
    have hh := hF x ⟨_, hx'⟩ fun t ht => (Function.update_of_ne ht _ _).symm
    simp only [hd, mul_zero, Function.update_self] at hh
    exact (mul_eq_zero.1 hh).resolve_left (pow_ne_zero _ hκ)
  have hκ : baseToTotal g (baseScale g) * F = 0 := by
    refine Subtype.ext (funext fun x => ?_)
    show x.1 (.inl none) * F.1 x = 0
    by_cases h0 : x.1 (.inl none) = 0
    · rw [h0, zero_mul]
    · rw [hpos x h0, mul_zero]
  have hne : baseToTotal g (baseScale g) ≠ 0 := by
    obtain ⟨t, ht⟩ := nonempty_setOf_siegel (g := g)
    have hx : (Sum.elim (fun o => o.elim 1 t) 0 : TotalIndex g → ℂ) ∈ totalOpen g := ht
    intro h0
    have h1 : (1 : ℂ) = 0 := congrArg (fun f : TotalRing g => f.1 ⟨_, hx⟩) h0
    exact one_ne_zero h1
  exact (mul_eq_zero.1 hκ).resolve_left hne

end AbcNumberFields.ThetaHeights
