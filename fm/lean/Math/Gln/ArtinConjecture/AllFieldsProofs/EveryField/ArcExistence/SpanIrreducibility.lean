import Mathlib
import Gln.ArtinConjecture.AllFields.EveryField.Companions.ParallelLocusDefs
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Matrix PowerSeries
namespace ArtinAllFieldsProofs.ArcExistence
open PowerSeries

theorem span_top_of_const {k G : Type} [Field k] {ι : Type} [Fintype ι] [DecidableEq ι]
    (Y : G → Matrix ι ι k⟦X⟧)
    (hY : ∀ a : Matrix ι ι k, a ∈ Submodule.span k (Set.range fun g => (Y g).map constantCoeff)) :
    ∀ a : Matrix ι ι k⟦X⟧, a ∈ Submodule.span k⟦X⟧ (Set.range Y) := by
  set S := Submodule.span k⟦X⟧ (Set.range Y) with hS
  have hlift : ∀ m : Matrix ι ι k, m ∈ Submodule.span k (Set.range fun g => (Y g).map constantCoeff) →
      ∃ b ∈ S, b.map constantCoeff = m := by
    intro m hm
    induction hm using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨g, rfl⟩ := hx
      exact ⟨Y g, Submodule.subset_span ⟨g, rfl⟩, rfl⟩
    | zero => exact ⟨0, S.zero_mem, by ext; simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨b, hb, rfl⟩ := hx
      obtain ⟨c, hc, rfl⟩ := hy
      exact ⟨b + c, S.add_mem hb hc, by ext; simp⟩
    | smul r x _ hx =>
      obtain ⟨b, hb, rfl⟩ := hx
      exact ⟨C r • b, S.smul_mem _ hb, by ext; simp⟩
  let I : Ideal k⟦X⟧ := Ideal.span {X}
  have hI : I ≤ (⊥ : Ideal k⟦X⟧).jacobson := by
    rw [IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top]
    rw [Ideal.span_le]
    intro x hx
    rw [Set.mem_singleton_iff] at hx
    subst hx
    rw [SetLike.mem_coe, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, isUnit_iff_constantCoeff]
    simp
  have hfg : (⊤ : Submodule k⟦X⟧ (Matrix ι ι k⟦X⟧)).FG := Module.finite_def.mp inferInstance
  have key : (⊤ : Submodule k⟦X⟧ (Matrix ι ι k⟦X⟧)) ≤ S ⊔ I • ⊤ := by
    intro a _
    obtain ⟨b, hb, hba⟩ := hlift (a.map constantCoeff) (hY _)
    have hd : ∀ i j, X ∣ (a - b) i j := by
      intro i j
      rw [X_dvd_iff]
      have := congrFun (congrFun hba i) j
      simp only [Matrix.map_apply] at this
      simp [Matrix.sub_apply, this]
    choose q hq using hd
    have hab : a - b = (X : k⟦X⟧) • Matrix.of q := by
      ext i j
      simp [hq i j]
    have : a = b + (X : k⟦X⟧) • Matrix.of q := by rw [← hab]; abel
    rw [this]
    exact Submodule.add_mem_sup hb (Submodule.smul_mem_smul (Ideal.subset_span rfl) Submodule.mem_top)
  intro a
  exact Submodule.le_of_le_smul_of_le_jacobson_bot hfg hI key Submodule.mem_top

theorem wt_dvd_prod {R : Type} [CommRing R] {m : ℕ} (t : Fin m → R) (i k : Fin (m + 1)) :
    ArtinAllFields.Gal.wt t i k ∣ ∏ j, t j := by
  refine ⟨∏ j : Fin m, if (k : ℕ) ≤ (j : ℕ) ∧ (j : ℕ) < (i : ℕ) then 1 else t j, ?_⟩
  unfold ArtinAllFields.Gal.wt
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ => ?_
  split_ifs <;> simp

def toMatL {R : Type} [CommRing R] {m : ℕ} (t : Fin m → R) : ArtinAllFields.Gal.Mat m R →ₗ[R] ArtinAllFields.Gal.Mat m R where
  toFun := ArtinAllFields.Gal.toMat t
  map_add' y z := by ext i k; simp [ArtinAllFields.Gal.toMat, mul_add]
  map_smul' r y := by ext i k; simp [ArtinAllFields.Gal.toMat, mul_left_comm]

theorem toMat_map {R R' : Type} [CommRing R] [CommRing R'] {m : ℕ} (f : R →+* R') (t : Fin m → R)
    (y : ArtinAllFields.Gal.Mat m R) : (ArtinAllFields.Gal.toMat t y).map f = ArtinAllFields.Gal.toMat (f ∘ t) (y.map f) := by
  ext i k
  simp [ArtinAllFields.Gal.toMat, ArtinAllFields.Gal.wt, map_prod, apply_ite]

theorem exists_pow_toMat {k : Type} [Field k] {m : ℕ} (t : Fin m → k⟦X⟧) (ht : ∀ j, t j ≠ 0) :
    ∃ e : ℕ, ∀ a : ArtinAllFields.Gal.Mat m k⟦X⟧, ∃ b, ArtinAllFields.Gal.toMat t b = (X : k⟦X⟧) ^ e • a := by
  set P := ∏ j, t j with hP
  have hP0 : P ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ => ht j
  obtain ⟨U, hU⟩ := isUnit_divided_by_X_pow_order hP0
  refine ⟨P.order.toNat, fun a => ?_⟩
  have hXe : (X : k⟦X⟧) ^ P.order.toNat = P * ((U⁻¹ : k⟦X⟧ˣ) : k⟦X⟧) := by
    have h := X_pow_order_mul_divXPowOrder (f := P)
    rw [← hU] at h
    have h2 : (X : k⟦X⟧) ^ P.order.toNat = X ^ P.order.toNat * (U : k⟦X⟧) * ((U⁻¹ : k⟦X⟧ˣ) : k⟦X⟧) := by
      rw [mul_assoc, Units.mul_inv, mul_one]
    rw [h2, h]
  choose q hq using fun i k => wt_dvd_prod t i k
  refine ⟨Matrix.of fun i l => q i l * ((U⁻¹ : k⟦X⟧ˣ) : k⟦X⟧) * a i l, ?_⟩
  refine Matrix.ext fun i l => ?_
  simp only [ArtinAllFields.Gal.toMat, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, hXe]
  rw [← hP] at hq
  rw [hq i l]
  ring

theorem irr_of_span {k G : Type} [Field k] {m : ℕ} (t : Fin m → k⟦X⟧) (ht : ∀ j, t j ≠ 0)
    (Y : G → ArtinAllFields.Gal.Mat m k⟦X⟧)
    (hY : ∀ a : ArtinAllFields.Gal.Mat m k, a ∈ Submodule.span k (Set.range fun g => (Y g).map constantCoeff)) :
    ∃ e : ℕ, ∀ a : ArtinAllFields.Gal.Mat m k⟦X⟧,
      (X : k⟦X⟧) ^ e • a ∈ Submodule.span k⟦X⟧ (Set.range fun g => ArtinAllFields.Gal.toMat t (Y g)) := by
  obtain ⟨e, he⟩ := exists_pow_toMat t ht
  refine ⟨e, fun a => ?_⟩
  obtain ⟨b, hb⟩ := he a
  rw [← hb]
  have hr : (Set.range fun g => ArtinAllFields.Gal.toMat t (Y g)) = toMatL t '' Set.range Y := by
    rw [← Set.range_comp]; rfl
  rw [hr, Submodule.span_image]
  exact ⟨b, span_top_of_const Y hY b, rfl⟩

theorem span_transpose {k G : Type} [Field k] {ι : Type} [Fintype ι] [DecidableEq ι]
    (f : G → Matrix ι ι k) (h : ∀ a, a ∈ Submodule.span k (Set.range f)) :
    ∀ a, a ∈ Submodule.span k (Set.range fun g => (f g)ᵀ) := by
  intro a
  have hr : (Set.range fun g => (f g)ᵀ) =
      ((Matrix.transposeLinearEquiv ι ι k k : Matrix ι ι k →ₗ[k] Matrix ι ι k)) '' Set.range f := by
    rw [← Set.range_comp]; rfl
  rw [hr, Submodule.span_image]
  exact ⟨aᵀ, h _, by simp⟩

end ArtinAllFieldsProofs.ArcExistence
