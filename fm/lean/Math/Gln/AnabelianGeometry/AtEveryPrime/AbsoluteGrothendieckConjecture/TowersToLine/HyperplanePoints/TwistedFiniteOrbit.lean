import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersToLine.HyperplanePoints.TwistedFiniteOrbit
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowersToLine.Statement

namespace AbsoluteGrothendieck.TowerFormsPoints.PT
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.L0 AbsoluteGrothendieck.CrossedProductTowers AbsoluteGrothendieck.TowerFormsPoints

noncomputable section

theorem pt_Tw_atEveryPrime (p : ℕ) [Fact p.Prime] (h : InAtEveryPrime p) : TwistedActionFiniteOrbitEqZeroAtEveryPrime₂ p := by
  classical
  intro hp n G U y d hU hyp
  have hL := genOver_self_zero_X₂ G
  let S : gaussFieldSetting p G.CC := G.ext hL
  let K0 : Subfield G.CC := Subfield.closure (G.io '' GaussFieldAbelConverse.fixSet U ∪ Set.range G.θ)
  have hFFc : IsClosed (G.FF : Set G.CC) := by rw [G.FF_eq]; exact isClosed_closure
  have hsub : ∀ a ∈ Subfield.closure ((G.C' : Set G.CC) ∪ Set.range G.θ), a ∈ G.FF := by
    intro a ha
    rw [← SetLike.mem_coe, G.FF_eq]
    exact subset_closure ha
  have hK0 : K0 ≤ G.FF := by
    refine Subfield.closure_le.mpr (Set.union_subset ?_ ?_)
    · rintro _ ⟨a, -, rfl⟩
      exact hsub _ (Subfield.subset_closure (Set.mem_union_left _ ((G.memIffMemRangeEmbedding _).mpr ⟨a, rfl⟩)))
    · rintro _ ⟨k, rfl⟩
      exact hsub _ (Subfield.subset_closure (Set.mem_union_right _ ⟨k, rfl⟩))
  have hH0 : K0.topologicalClosure ≤ G.FF := K0.topologicalClosure_minimal hK0 hFFc
  let A : GaussFieldAbelConverse.GaussFieldArithmeticForm S :=
    { io := G.io
      io_norm := G.io_norm
      memIffMemRangeEmbedding := G.memIffMemRangeEmbedding
      U := U
      U_open := hU
      H0 := K0.topologicalClosure
      H0_eq := rfl
      x_alg := ⟨Polynomial.X, Polynomial.X_ne_zero, fun k => by
        rw [Polynomial.coeff_X]
        split_ifs
        · exact Subfield.one_mem _
        · exact Subfield.zero_mem _, Polynomial.eval_X⟩
      H := Subfield.closure ((K0.topologicalClosure : Set G.CC) ∪ {0})
      H_eq := rfl
      H_le := Subfield.closure_le.mpr (Set.union_subset (fun a ha => hH0 ha)
        (Set.singleton_subset_iff.mpr G.FF.zero_mem)) }
  have hθH : ∀ k, G.θ k ∈ A.H := fun k =>
    Subfield.subset_closure (Set.mem_union_left _
      (K0.le_topologicalClosure (Subfield.subset_closure (Set.mem_union_right _ ⟨k, rfl⟩))))
  obtain ⟨⟨res, hres⟩, -⟩ := h.res p G.CC S A
  have hax := (h.ax p G.CC S A res hp hres).2.2 ⊤ (by simp)
  let t : isometricAutFixing A.H → G.CC := fun σ => G.io (chi p ((res σ : padicInertiaSubgroup p) : padicAbsGaloisGroup p)) * σ.1 y
  have hOv : ∀ σ : isometricAutFixing A.H, G.IsIsometricAutomorphismOver σ.1 ((res σ : padicInertiaSubgroup p) : padicAbsGaloisGroup p) :=
    fun σ => ⟨σ.2.1, fun a => hres σ a, fun k => σ.2.2 _ (hθH k)⟩
  have hfin : (Set.range t).Finite := by
    by_contra hinf
    let f := Set.Infinite.natEmbedding (Set.range t) hinf
    have hf : ∀ i : Fin (d + 1), ∃ σ : isometricAutFixing A.H, t σ = (f (i : ℕ) : G.CC) := fun i => (f i).2
    choose σs hσs using hf
    obtain ⟨i, j, hij, heq⟩ := hyp (fun i => (σs i).1) (fun i => (res (σs i) : padicInertiaSubgroup p))
      (fun i => ⟨(res (σs i)).2, hOv (σs i)⟩)
    apply hij
    have h1 : (f (i : ℕ) : G.CC) = f (j : ℕ) := by rw [← hσs, ← hσs]; exact heq
    exact Fin.ext (f.injective (Subtype.ext h1))
  set s := hfin.toFinset with hs
  have hmem : ∀ σ, t σ ∈ s := fun σ => hfin.mem_toFinset.mpr ⟨σ, rfl⟩
  have hmul : ∀ τ σ : isometricAutFixing A.H,
      t (τ * σ) = G.io (chi p ((res τ : padicInertiaSubgroup p) : padicAbsGaloisGroup p)) * τ.1 (t σ) := by
    intro τ σ
    have e1 : τ.1 (G.io (chi p ((res σ : padicInertiaSubgroup p) : padicAbsGaloisGroup p))) =
        G.io (chi p ((res σ : padicInertiaSubgroup p) : padicAbsGaloisGroup p)) := by
      have := hres τ (chi p ((res σ : padicInertiaSubgroup p) : padicAbsGaloisGroup p))
      rw [show ((res τ : padicInertiaSubgroup p) • chi p ((res σ : padicInertiaSubgroup p) : padicAbsGaloisGroup p)) =
        chi p ((res σ : padicInertiaSubgroup p) : padicAbsGaloisGroup p) from pt_smul_chi _ _] at this
      exact this
    show G.io (chi p ((res (τ * σ) : padicInertiaSubgroup p) : padicAbsGaloisGroup p)) * (τ * σ).1 y =
      G.io (chi p ((res τ : padicInertiaSubgroup p) : padicAbsGaloisGroup p)) *
        τ.1 (G.io (chi p ((res σ : padicInertiaSubgroup p) : padicAbsGaloisGroup p)) * σ.1 y)
    rw [map_mul τ.1, e1, map_mul res, Subgroup.coe_mul, Subgroup.coe_mul, pt_chi_mul, map_mul G.io,
      mul_assoc]
    rfl
  have hne : ∀ τ : isometricAutFixing A.H, G.io (chi p ((res τ : padicInertiaSubgroup p) : padicAbsGaloisGroup p)) ≠ 0 :=
    fun τ => (map_ne_zero _).mpr (pt_chi_ne _)
  have key : ∀ τ : isometricAutFixing A.H,
      G.io (chi p ((res τ : padicInertiaSubgroup p) : padicAbsGaloisGroup p)) ^ s.card * τ.1 (∏ w ∈ s, w) = ∏ w ∈ s, w := by
    intro τ
    let φ : G.CC → G.CC := fun w => G.io (chi p ((res τ : padicInertiaSubgroup p) : padicAbsGaloisGroup p)) * τ.1 w
    have hinj : Function.Injective φ := fun a b hab =>
      τ.1.injective (mul_left_cancel₀ (hne τ) hab)
    have himg : s.image φ = s := by
      refine Finset.eq_of_subset_of_card_le ?_ (by rw [Finset.card_image_of_injective _ hinj])
      intro w hw
      obtain ⟨w', hw', rfl⟩ := Finset.mem_image.mp hw
      obtain ⟨σ, rfl⟩ := hfin.mem_toFinset.mp hw'
      rw [show φ (t σ) = t (τ * σ) from (hmul τ σ).symm]
      exact hmem _
    calc G.io (chi p ((res τ : padicInertiaSubgroup p) : padicAbsGaloisGroup p)) ^ s.card * τ.1 (∏ w ∈ s, w)
        = ∏ w ∈ s, φ w := by
          simp only [φ]
          rw [Finset.prod_mul_distrib, Finset.prod_const, map_prod]
      _ = ∏ w ∈ s.image φ, w := (Finset.prod_image (f := fun w : G.CC => w) (fun a _ b _ hab => hinj hab)).symm
      _ = ∏ w ∈ s, w := by rw [himg]
  have hY := hax.1 (s.card : ℤ) (∏ w ∈ s, w)
    (Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr ⟨_, hmem 1⟩)) (fun σ _ => by
      rw [zpow_natCast, Units.val_pow_eq_pow_val, map_pow]
      exact key σ)
  obtain ⟨w, hw, hw0⟩ := Finset.prod_eq_zero_iff.mp hY
  obtain ⟨σ, rfl⟩ := hfin.mem_toFinset.mp hw
  have h0 : σ.1 y = 0 := (mul_eq_zero.mp hw0).resolve_left (hne σ)
  exact (map_eq_zero_iff σ.1 σ.1.injective).mp h0

end

end AbsoluteGrothendieck.TowerFormsPoints.PT
