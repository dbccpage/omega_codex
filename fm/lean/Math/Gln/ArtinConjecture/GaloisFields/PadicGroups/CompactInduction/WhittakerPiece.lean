import Gln.ArtinConjecture.GaloisFields.PadicGroups.CompactInduction.SupportClass
import Gln.ArtinConjecture.GaloisFields.PadicGroups.DeepLevelTestFunctions.ConductorShift
import Gln.ArtinConjecture.GaloisFields.PadicGroups.WhittakerPeriods.ConjugatedTransvections
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.LocalGlobal.WeilDeligneTwists
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.WhittakerDeterminantClass
open LocalCorrespondence LocalCorrespondence.LF ArtinGalois.EllipticWhittakerLocal ArtinGaloisProofs.DeepPlaceData

variable {x : LocalCorrespondence.LF} {n : ℕ}

theorem norm_zpow {y : x.K} (hy : y ≠ 0) : ∃ k : ℤ, ‖y‖ = (x.q : ℝ) ^ k := by
  obtain ⟨k, hk⟩ := SymplecticTransfer.exists_norm_zpow (F := x.F) (v := x.v) hy
  exact ⟨k, by rw [← ArtinGaloisProofs.a5_l5s.residueCard_place_eq_q]; exact hk⟩

theorem det_ne (g : x.G n) : g.val.det ≠ 0 :=
  ((Matrix.isUnit_iff_isUnit_det _).1 g.isUnit).ne_zero

theorem norm_det (g : x.G n) : ∃ k : ℤ, ‖g.val.det‖ = (x.q : ℝ) ^ k := norm_zpow (det_ne g)

theorem inCls_one (i : ℤ) (g : x.G 1) : InCls i g := by
  obtain ⟨k, hk⟩ := norm_det g
  refine ⟨k - i, ?_⟩
  rw [hk]
  congr 1
  omega

theorem uni_det {u : x.G n} (hu : IsUpperUnitriangularLocal u) : u.val.det = 1 := by
  rw [Matrix.det_of_isUpperTriangular hu.1]
  exact Finset.prod_eq_one fun i _ => hu.2 i

theorem inCls_shift (g₁ g : x.G n) {m : ℤ} (hm : ‖g₁.val.det‖ = (x.q : ℝ) ^ m) {i : ℤ}
    (h : InCls i (g₁ * g)) : InCls (i - m) g := by
  obtain ⟨j, hj⟩ := h
  refine ⟨j, ?_⟩
  have hq : (0 : ℝ) < x.q := lt_trans one_pos (ArtinGaloisProofs.a5_l5s.one_lt_q x)
  rw [Units.val_mul, Matrix.det_mul, norm_mul, hm] at hj
  rw [show i - m + (n : ℤ) * j = (i + (n : ℤ) * j) - m by ring, zpow_sub₀ hq.ne', ← hj,
    mul_div_cancel_left₀ _ (zpow_ne_zero _ hq.ne')]

def del (c : x.Kˣ) : x.G n := ArtinGaloisProofs.WhittakerFunctionalSupport.dg fun i => c ^ (-(i.val : ℤ))

theorem isWhittakerFunctional_mulShift_comp {ψ : AddChar x.K Circle} {σ : LocalCorrespondence.Irr x n} {Λ : σ.V →ₗ[ℂ] ℂ} (h : IsWhittakerFunctional ψ σ Λ) (c : x.Kˣ) :
    IsWhittakerFunctional (AddChar.mulShift ψ c.val) σ (Λ.comp (σ.π (del c))) := by
  intro u hu hd b
  have hv : ∀ i j, (del c * u * (del c)⁻¹).val i j
      = ((c ^ (-(i.val : ℤ)) : x.Kˣ) : x.K) * u.val i j * (((c ^ (-(j.val : ℤ)))⁻¹ : x.Kˣ) : x.K) := by
    intro i j
    simp only [del, ArtinGaloisProofs.WhittakerFunctionalSupport.dg, Units.val_mul, Units.inv_mk, Matrix.mul_diagonal, Matrix.diagonal_mul]
  have hbt : (del c * u * (del c)⁻¹).val.BlockTriangular id := fun i j hij => by
    rw [hv, hu hij, mul_zero, zero_mul]
  have hdg : ∀ i, (del c * u * (del c)⁻¹).val i i = 1 := fun i => by
    rw [hv, hd, mul_one, Units.mul_inv]
  have key := h _ hbt hdg (σ.π (del c) b)
  have hs : (∑ i, ∑ j, if i.val + 1 = j.val then (del c * u * (del c)⁻¹).val i j else 0)
      = (c : x.K) * ∑ i, ∑ j, if i.val + 1 = j.val then u.val i j else 0 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs with hij
    · rw [hv, mul_right_comm, ← Units.val_mul, ← _root_.zpow_neg, ← _root_.zpow_add,
        show -(i.val : ℤ) + -(-(j.val : ℤ)) = 1 by omega, zpow_one]
    · rw [mul_zero]
  rw [hs] at key
  simp only [LinearMap.comp_apply, AddChar.mulShift_apply]
  rw [← key, ← Module.End.mul_apply, ← map_mul, ← Module.End.mul_apply, ← map_mul, inv_mul_cancel_right]

theorem piece : WhittakerFunctionalUnique → ExplicitWhittakerVector → WhittakerSupportClassShift := by
  intro hU hW x ψ n e ϖ ψ₀ β L σ T Λ hn he hϖ hψ₀ hβ hL hc h1 hTi hTr hT hΛ
  rcases Nat.lt_or_ge n 2 with h2 | h2
  · obtain rfl : n = 1 := by omega
    exact ⟨0, fun i a g _ _ => inCls_one _ g⟩
  obtain ⟨c, hu⟩ := unr_shift ψ hc h1
  have hc' := shift_cont ψ hc (c : x.K)
  obtain ⟨D, hD⟩ := ((LocalCorrespondence.Fin1.san LocalCorrespondence.dic).1 x).2.1 _ hc' (unr_ne hu)
  obtain ⟨t, Λ₁, v₁, _, hΛ₁, hv₁, _, _, hsupp, _⟩ :=
    hW x D n e ϖ ψ₀ β L σ T h2 he hϖ hψ₀ hβ hL (hD ▸ hu) hTi hTr hT
  have hne : Λ₁ ≠ 0 := fun h => by simp [h] at hv₁
  rw [hD] at hΛ₁
  obtain ⟨r, hr⟩ := hU x _ hc' (unr_ne hu) n σ Λ₁ _ hΛ₁ (isWhittakerFunctional_mulShift_comp hΛ c) hne
  obtain ⟨m, hm⟩ := norm_det (t⁻¹ * (del c : x.G n)⁻¹)
  refine ⟨m, fun i a g hi hg => ?_⟩
  have e1 : Λ (σ.π g a) = r * Λ₁ (σ.π ((del c)⁻¹ * g) a) := by
    rw [← smul_eq_mul, ← LinearMap.smul_apply, ← hr, LinearMap.comp_apply, ← Module.End.mul_apply, ← map_mul,
      mul_inv_cancel_left]
  have e2 : Λ₁ (σ.π ((del c)⁻¹ * g) a) ≠ 0 := fun h0 => hg (by rw [e1, h0, mul_zero])
  obtain ⟨u, hu1, hu2⟩ := hsupp a _ e2
  refine inCls_shift (t⁻¹ * (del c)⁻¹) g hm ?_
  obtain ⟨j, hj⟩ := hi _ hu2
  refine ⟨j, ?_⟩
  rw [← hj]
  simp only [Units.val_mul, Matrix.det_mul, uni_det hu1, mul_one]
  rw [mul_assoc]

end ArtinGaloisProofs.WhittakerDeterminantClass

theorem ArtinGalois.EllipticWhittakerLocal.supportClassShiftOfUniqueness_holds : ArtinGalois.EllipticWhittakerLocal.SupportClassShiftOfUniqueness := by
  unfold ArtinGalois.EllipticWhittakerLocal.SupportClassShiftOfUniqueness
  exact ArtinGaloisProofs.WhittakerDeterminantClass.piece
