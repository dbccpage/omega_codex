import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.WhittakerCoefficients.ColumnConjugation
set_option autoImplicit false
open NumberField Matrix MeasureTheory
noncomputable section
namespace ArtinGaloisProofs.WhittakerCoefficientInjective
open ArtinGalois.GlobalWhittakerIntegral ArtinGalois.F3G ArtinGaloisProofs.ColumnIntegralInduction

variable {K : Type} [Field K] [NumberField K] {n : ℕ}

theorem continuous_columnExtension (j : Fin n) (c : Fin n) : Continuous (fun x : {i : Fin n // i < j} → RamanujanSelberg.Ad K => xe j x c) := by
  unfold xe; split_ifs
  · exact continuous_apply _
  · exact continuous_const

def rev (j : Fin n) : LinearOrder {i : Fin n // i < j} :=
  LinearOrder.lift' (fun a : {i : Fin n // i < j} => OrderDual.toDual a.1)
    (fun _ _ h => Subtype.ext (OrderDual.toDual.injective h))

def columnShear (u : RamanujanSelberg.G K n) (j : Fin n) (a : {i : Fin n // i < j}) (x : {i : Fin n // i < j} → RamanujanSelberg.Ad K) : RamanujanSelberg.Ad K :=
  ∑ c : Fin n, if a.1 < c then u.val a.1 c * xe j x c else 0

theorem add_shear_apply {u : RamanujanSelberg.G K n} (hu : IsUpperUnitriangular₂ u) (j : Fin n) (x : {i : Fin n // i < j} → RamanujanSelberg.Ad K) (a : {i : Fin n // i < j}) :
    (x + fun i => columnShear u j i x) a = ∑ c, u.val a.1 c * xe j x c := by
  have e : ∀ c, u.val a.1 c * xe j x c =
      (if a.1 < c then u.val a.1 c * xe j x c else 0) + (if c = a.1 then xe j x c else 0) := by
    intro c
    rcases lt_trichotomy c a.1 with h | h | h
    · rw [hu.1 h, zero_mul, if_neg (not_lt.2 h.le), if_neg (ne_of_lt h), add_zero]
    · subst h; rw [hu.2, one_mul, if_neg (lt_irrefl _), if_pos rfl, zero_add]
    · rw [if_pos h, if_neg (ne_of_gt h), add_zero]
  rw [Finset.sum_congr rfl (fun c _ => e c), Finset.sum_add_distrib, Finset.sum_ite_eq']
  simp only [Finset.mem_univ, if_true, Pi.add_apply, columnShear, xe, dif_pos a.2, add_comm]

theorem shear_top_eq_zero {u : RamanujanSelberg.G K n} (j : Fin n) (x : {i : Fin n // i < j} → RamanujanSelberg.Ad K) (a : {i : Fin n // i < j})
    (ha : a.1.val + 1 = j.val) : columnShear u j a x = 0 := by
  refine Finset.sum_eq_zero fun c _ => ?_
  split_ifs with hc
  · have : ¬ c < j := by rw [Fin.lt_def] at hc ⊢; omega
    rw [xe, dif_neg this, mul_zero]
  · rfl

theorem shear_step (hs : ShearI) {Ψ : AddChar (RamanujanSelberg.Ad K) Circle} (hΨ : IsAdeleClassAddChar Ψ) {φ : RamanujanSelberg.G K n → ℂ}
    (m : ℕ) (hm : m + 1 < n) (hc : Continuous (PartialWhittakerIntegral Ψ φ m))
    (hR : ∀ γ : GL (Fin n) K, ArtinGaloisProofs.WhittakerNonvanishing.R (n - 1 - m) γ → ∀ h,
      PartialWhittakerIntegral Ψ φ m (Matrix.GeneralLinearGroup.map (algebraMap K (RamanujanSelberg.Ad K)) γ * h) = PartialWhittakerIntegral Ψ φ m h)
    (he : ∀ u : RamanujanSelberg.G K n, IsUpperUnitriangular₂ u → (∀ a b : Fin n, b.val + m < n → u.val a b = if a = b then 1 else 0) →
      ∀ g, PartialWhittakerIntegral Ψ φ m (u * g) = (Ψ (superdiagonalSum₄ u) : ℂ) * PartialWhittakerIntegral Ψ φ m g)
    {u : RamanujanSelberg.G K n} (hu : IsUpperUnitriangular₂ u) (g : RamanujanSelberg.G K n) :
    AdelicQuotientIntegral₂ K (fun x => PartialWhittakerIntegral Ψ φ m (u * columnUnipotent (cj n m hm) x * g) * chC Ψ (cj n m hm) x) = PartialWhittakerIntegral Ψ φ (m + 1) (u * g) := by
  rw [ArtinGaloisProofs.WhittakerNonvanishing.partialWhittaker_succ Ψ φ m hm]
  generalize hjd : cj n m hm = j
  have hjv : j.val = n - 1 - m := by rw [← hjd]; rfl
  let f : ({i : Fin n // i < j} → RamanujanSelberg.Ad K) → ℂ := fun y => PartialWhittakerIntegral Ψ φ m (columnUnipotent j y * (u * g)) * chC Ψ j y
  have hfc : Continuous f :=
    (hc.comp ((ArtinGaloisProofs.WhittakerNonvanishing.continuous_columnUnipotent₂ j).mul continuous_const)).mul (ArtinGaloisProofs.WhittakerNonvanishing.continuous_columnCharacter Ψ hΨ j)
  have hfp : Per f := ArtinGaloisProofs.WhittakerNonvanishing.per_col Ψ hΨ (PartialWhittakerIntegral Ψ φ m) j (by rw [hjv]; exact hR) (u * g)
  have hsc : ∀ a, Continuous (columnShear u j a) := fun a =>
    continuous_finsetSum _ fun c _ => by
      split_ifs
      · exact continuous_const.mul (continuous_columnExtension j c)
      · exact continuous_const
  have hsd : ∀ a x y, (∀ b, (rev j).lt b a → x b = y b) → columnShear u j a x = columnShear u j a y := by
    intro a x y hxy
    refine Finset.sum_congr rfl fun c _ => ?_
    split_ifs with hac
    · congr 1
      unfold xe
      split_ifs with hcj
      · exact hxy ⟨c, hcj⟩ (show (rev j).lt ⟨c, hcj⟩ a from OrderDual.toDual_lt_toDual.2 hac)
      · rfl
    · rfl
  have key := @hs K _ _ {i : Fin n // i < j} _ (rev j) f (fun a x => columnShear u j a x) hfc hfp hsc hsd
  rw [← key]
  congr 1
  funext x
  obtain ⟨w, hwU, hwid, hws, heq⟩ := exists_unipotent_mul_columnMatrix_eq hu j x (x + fun i => columnShear u j i x) (add_shear_apply hu j x)
  have e1 : u * columnUnipotent j x * g = w * (columnUnipotent j (x + fun i => columnShear u j i x) * (u * g)) := by
    rw [heq]; simp only [mul_assoc]
  have e2 : chC Ψ j (x + fun i => columnShear u j i x) = chC Ψ j x := by
    unfold chC
    split_ifs with h0
    · rw [Pi.add_apply, shear_top_eq_zero j x _ (by simp; omega), add_zero]
    · rfl
  show _ = PartialWhittakerIntegral Ψ φ m (columnUnipotent j (x + fun i => columnShear u j i x) * (u * g)) * chC Ψ j (x + fun i => columnShear u j i x)
  rw [e1, e2, he w hwU (fun a b hb => hwid a b (by rw [Fin.le_def]; omega)), hws, AddChar.map_zero_eq_one,
    Circle.coe_one, one_mul]
end ArtinGaloisProofs.WhittakerCoefficientInjective
