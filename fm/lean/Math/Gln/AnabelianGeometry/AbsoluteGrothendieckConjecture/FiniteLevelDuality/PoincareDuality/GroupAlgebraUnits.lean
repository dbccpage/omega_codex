import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FiniteLevelDuality.PoincareDuality.Statements

namespace AbsoluteGrothendieck.DualityKoszulLatticeNorm
open MonoidAlgebra Matrix

noncomputable section

variable (p : ℕ) [Fact p.Prime] (G : Type) [Group G]

abbrev pi_aug : MonoidAlgebra (ZMod p) G →ₐ[ZMod p] ZMod p := MonoidAlgebra.lift _ _ _ 1

def pi_norm [Fintype G] : MonoidAlgebra (ZMod p) G := ∑ g : G, single g (1 : ZMod p)

variable {p G}

theorem pi_aug_single (g : G) (a : ZMod p) : pi_aug p G (single g a) = a := by
  simp [MonoidAlgebra.lift_single]

theorem pi_finite [Finite G] : Finite (MonoidAlgebra (ZMod p) G) :=
  Finite.of_equiv _ (MonoidAlgebra.coeffEquiv.trans Finsupp.equivFunOnFinite).symm

theorem pi_norm_coeff [Fintype G] (h : G) : (pi_norm p G).coeff h = 1 := by
  classical
  simp [pi_norm, MonoidAlgebra.coeff_sum, Finsupp.single_apply]

theorem pi_norm_ne_zero [Fintype G] : pi_norm p G ≠ 0 := by
  intro h
  have := pi_norm_coeff (p := p) (G := G) 1
  rw [h] at this
  simp at this

theorem pi_norm_mul [Fintype G] (w : MonoidAlgebra (ZMod p) G) :
    pi_norm p G * w = pi_aug p G w • pi_norm p G := by
  induction w using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => rw [mul_add, hx, hy, map_add, add_smul]
  | single m r =>
    rw [pi_aug_single, pi_norm, Finset.sum_mul, Finset.smul_sum]
    simp only [single_mul_single, one_mul, smul_single', mul_one]
    exact Equiv.sum_comp (Equiv.mulRight m) (fun g => single g r)

theorem pi_fixed_eq [Fintype G] (w : MonoidAlgebra (ZMod p) G)
    (hw : ∀ g : G, single g (1 : ZMod p) * w = w) : w = w.coeff 1 • pi_norm p G := by
  apply MonoidAlgebra.coeff_injective
  ext x
  have h1 := congrArg (fun y => y.coeff x) (hw x)
  simp only [coeff_single_mul_apply, one_mul, inv_mul_cancel] at h1
  rw [MonoidAlgebra.coeff_smul_apply, pi_norm_coeff, smul_eq_mul, mul_one, ← h1]

def pi_ker {n : Type} [Fintype n] (Ψ : Matrix n n (MonoidAlgebra (ZMod p) G)) :
    AddSubgroup (n → MonoidAlgebra (ZMod p) G) where
  carrier := {v | v ᵥ* Ψ = 0}
  add_mem' := by
    intro a b ha hb
    simp only [Set.mem_ofPred_eq] at *
    rw [Matrix.add_vecMul, ha, hb, add_zero]
  zero_mem' := by simp
  neg_mem' := by
    intro a ha
    simp only [Set.mem_ofPred_eq] at *
    rw [Matrix.neg_vecMul, ha, neg_zero]

theorem pi_left_vecMul {n : Type} [Fintype n] (Ψ : Matrix n n (MonoidAlgebra (ZMod p) G))
    (s : MonoidAlgebra (ZMod p) G) (v : n → MonoidAlgebra (ZMod p) G) :
    (fun i => s * v i) ᵥ* Ψ = fun j => s * (v ᵥ* Ψ) j := by
  funext j
  simp [Matrix.vecMul, dotProduct, Finset.mul_sum, mul_assoc]

theorem pi_inj [Finite G] (hG : IsPGroup p G) {n : Type} [Fintype n] [DecidableEq n]
    (Ψ : Matrix n n (MonoidAlgebra (ZMod p) G)) (hΨ : IsUnit (Ψ.map (pi_aug p G)).det) :
    Function.Injective fun v : n → MonoidAlgebra (ZMod p) G => v ᵥ* Ψ := by
  classical
  have := Fintype.ofFinite G
  have hfin : Finite (MonoidAlgebra (ZMod p) G) := pi_finite
  suffices hk : ∀ v : n → MonoidAlgebra (ZMod p) G, v ᵥ* Ψ = 0 → v = 0 by
    intro a b hab
    have := hk (a - b) (by simp only at hab; rw [Matrix.sub_vecMul, hab, sub_self])
    exact sub_eq_zero.mp this
  intro v hv
  by_contra hne
  let K := pi_ker Ψ
  let act : MulAction G K :=
    { smul := fun g w => ⟨fun i => single g (1 : ZMod p) * w.1 i, by
        show _ ᵥ* Ψ = 0
        rw [pi_left_vecMul, w.2]
        funext j
        simp⟩
      one_smul := fun w => by
        apply Subtype.ext
        funext i
        show single 1 (1 : ZMod p) * w.1 i = w.1 i
        rw [← MonoidAlgebra.one_def, one_mul]
      mul_smul := fun g h w => by
        apply Subtype.ext
        funext i
        show single (g * h) (1 : ZMod p) * w.1 i =
          single g (1 : ZMod p) * (single h (1 : ZMod p) * w.1 i)
        rw [← mul_assoc, single_mul_single, one_mul] }
  have hfinK : Finite K := inferInstance
  have hvK : (⟨v, hv⟩ : K) ≠ 0 := fun h => hne (congrArg Subtype.val h)
  have hpv : p • (⟨v, hv⟩ : K) = 0 := by
    apply Subtype.ext
    show p • v = 0
    rw [← Nat.cast_smul_eq_nsmul (ZMod p), ZMod.natCast_self, zero_smul]
  have hord : addOrderOf (⟨v, hv⟩ : K) = p := addOrderOf_eq_prime hpv hvK
  have hdvd : p ∣ Nat.card K := by
    have := addOrderOf_dvd_natCard (⟨v, hv⟩ : K)
    rwa [hord] at this
  have h0 : (0 : K) ∈ MulAction.fixedPoints G K := by
    intro g
    apply Subtype.ext
    funext i
    show single g (1 : ZMod p) * (0 : n → MonoidAlgebra (ZMod p) G) i = 0
    simp
  obtain ⟨b, hb, hb0⟩ := hG.exists_fixed_point_of_prime_dvd_card_of_fixed_point K hdvd h0
  have hbi : ∀ i, b.1 i = (b.1 i).coeff 1 • pi_norm p G := by
    intro i
    apply pi_fixed_eq
    intro g
    have := congrArg (fun w : K => w.1 i) (hb g)
    exact this
  set c : n → ZMod p := fun i => (b.1 i).coeff 1 with hcdef
  have hc : c ᵥ* (Ψ.map (pi_aug p G)) = 0 := by
    funext j
    have hj := congrFun b.2 j
    have hsum : (b.1 ᵥ* Ψ) j = (∑ i, c i * pi_aug p G (Ψ i j)) • pi_norm p G := by
      simp only [Matrix.vecMul, dotProduct]
      rw [Finset.sum_smul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hbi i, smul_mul_assoc, pi_norm_mul, smul_smul]
    rw [hsum] at hj
    have hz : (∑ i, c i * pi_aug p G (Ψ i j)) = 0 := by
      by_contra hz
      exact pi_norm_ne_zero ((smul_eq_zero.mp hj).resolve_left hz)
    simpa [Matrix.vecMul, dotProduct] using hz
  have hinj := (Matrix.vecMul_injective_iff_isUnit (A := Ψ.map (pi_aug p G))).mpr
    ((Matrix.isUnit_iff_isUnit_det _).mpr hΨ)
  have hc0 : c = 0 := hinj (by simp only; rw [hc, Matrix.zero_vecMul])
  apply hb0
  apply Subtype.ext
  funext i
  show (0 : MonoidAlgebra (ZMod p) G) = b.1 i
  have hci : c i = 0 := congrFun hc0 i
  rw [hbi i]
  rw [hcdef] at hci
  simp only at hci
  rw [hci, zero_smul]

theorem pi_unit [Finite G] (hG : IsPGroup p G) (u : MonoidAlgebra (ZMod p) G)
    (hu : pi_aug p G u ≠ 0) : IsUnit u := by
  classical
  have hfin : Finite (MonoidAlgebra (ZMod p) G) := pi_finite
  let Ψ : Matrix (Fin 1) (Fin 1) (MonoidAlgebra (ZMod p) G) := Matrix.of fun _ _ => u
  have hdet : IsUnit (Ψ.map (pi_aug p G)).det := by
    rw [Matrix.det_unique]
    exact isUnit_iff_ne_zero.mpr (by simpa [Ψ] using hu)
  have hI := pi_inj hG Ψ hdet
  have hr : Function.Injective fun x : MonoidAlgebra (ZMod p) G => x * u := by
    intro x y hxy
    have := @hI (fun _ => x) (fun _ => y) (by
      funext j
      simpa [Matrix.vecMul, dotProduct, Ψ] using hxy)
    exact congrFun this 0
  obtain ⟨w, hw⟩ := (Finite.injective_iff_surjective.mp hr) 1
  simp only at hw
  have hr' : Function.Injective fun x : MonoidAlgebra (ZMod p) G => x * w := by
    intro x y hxy
    simp only at hxy
    have := congrArg (· * u) hxy
    simpa [mul_assoc, hw] using this
  obtain ⟨w', hw'⟩ := (Finite.injective_iff_surjective.mp hr') 1
  simp only at hw'
  have hwu : w' = u := by
    calc w' = w' * (w * u) := by rw [hw, mul_one]
      _ = u := by rw [← mul_assoc, hw', one_mul]
  exact ⟨⟨u, w, hwu ▸ hw', hw⟩, rfl⟩

theorem pi_span : LinearMap.ker (pi_aug p G).toLinearMap =
    Submodule.span (ZMod p) (Set.range fun g : G => single g (1 : ZMod p) - 1) := by
  apply le_antisymm
  · intro w hw
    have key : ∀ x : MonoidAlgebra (ZMod p) G, x - pi_aug p G x • (1 : MonoidAlgebra (ZMod p) G) ∈
        Submodule.span (ZMod p) (Set.range fun g : G => single g (1 : ZMod p) - 1) := by
      intro x
      induction x using MonoidAlgebra.induction_linear with
      | zero => simp
      | add x y hx hy =>
        convert Submodule.add_mem _ hx hy using 1
        rw [map_add, add_smul]
        abel
      | single m r =>
        rw [pi_aug_single]
        have : single m r - r • (1 : MonoidAlgebra (ZMod p) G) =
            r • (single m (1 : ZMod p) - 1) := by
          rw [smul_sub, smul_single', mul_one]
        rw [this]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨m, rfl⟩)
    have hw' : pi_aug p G w = 0 := hw
    simpa [hw'] using key w
  · rw [Submodule.span_le]
    rintro _ ⟨g, rfl⟩
    show pi_aug p G (single g 1 - 1) = 0
    rw [map_sub, pi_aug_single, map_one, sub_self]

theorem pi_inj_cut : pGroupAlgebraFacts p := by
  intro G _ _ hG
  refine ⟨fun n Ψ hΨ => pi_inj hG Ψ hΨ, fun u hu => pi_unit hG u hu, fun u hu => ?_⟩
  have : u ∈ LinearMap.ker (pi_aug p G).toLinearMap := hu
  rwa [pi_span] at this

end
end AbsoluteGrothendieck.DualityKoszulLatticeNorm
