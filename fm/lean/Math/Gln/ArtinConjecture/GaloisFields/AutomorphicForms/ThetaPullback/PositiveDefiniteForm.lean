import Gln.ArtinConjecture.GaloisFields.Statements.ZetaCocycle.ThetaSeries
set_option autoImplicit false
open NumberField Matrix Complex
open scoped Classical ComplexOrder
noncomputable section
namespace ArtinGaloisProofs.z6pull
open ArtinGalois.Z
variable {K : Type} [Field K] [NumberField K] {N : ℕ} (X : ArtinGalois.Z.Setup K N)

def emb (k : Matrix (Fin N) (Fin N) K) : X.ι → ℂ := fun i => i.1.1 (k i.2.1 i.2.2)

def uM (x x' : X.H) (k : Matrix (Fin N) (Fin N) K) (σ : X.Φ) : Matrix (Fin N) (Fin N) ℂ :=
  hm (x' σ) * (k.map σ.1)ᴴ * (hm (x σ))⁻¹

def duM (x x' : X.H) (k : Matrix (Fin N) (Fin N) K) (v : X.H × X.H) (σ : X.Φ) :
    Matrix (Fin N) (Fin N) ℂ :=
  hm (v.2 σ) * (k.map σ.1)ᴴ * (hm (x σ))⁻¹ - uM X x x' k σ * hm (v.1 σ) * (hm (x σ))⁻¹

theorem u_eq (x x' : X.H) (l : GL (Fin N) K) (σ : X.Φ) : X.u x x' l σ = uM X x x' l.val σ := rfl
theorem du_eq_duM (x x' : X.H) (l : GL (Fin N) K) (v : X.H × X.H) (σ : X.Φ) :
    X.du x x' l v σ = duM X x x' l.val v σ := rfl

theorem gen_vec (k : Matrix (Fin N) (Fin N) K) (σ : X.Φ) (D E : Matrix (Fin N) (Fin N) ℂ) (a b : Fin N) :
    ∑ a' : Fin N, ∑ b' : Fin N, D b b' * E a' a * star (σ.1 (k a' b')) = (D * (k.map σ.1)ᴴ * E) b a := by
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.map_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => by simp only [RCLike.star_def]; ring

theorem form_vec (x x' : X.H) (k : Matrix (Fin N) (Fin N) K) (σ : X.Φ) (a b : Fin N) :
    (Matrix.of (X.form x x') *ᵥ star (emb X k)) (σ, a, b) = uM X x x' k σ b a := by
  show (X.form x x' *ᵥ star (emb X k)) (σ, a, b) = _
  simp only [mulVec, dotProduct, Setup.form, Matrix.of_apply, Fintype.sum_prod_type, uM, emb,
    Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.map_apply, Pi.star_apply, ite_mul, zero_mul,
    Finset.sum_mul]
  rw [Fintype.sum_eq_single σ (fun j hj => by simp [Ne.symm hj])]
  simp only [if_true]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => by ring

theorem herm_form (x x' : X.H) (k : Matrix (Fin N) (Fin N) K) :
    ArtinSoluble.Z.K.herm (Matrix.of (X.form x x')) (emb X k) (emb X k) = ∑ σ : X.Φ, (uM X x x' k σ * k.map σ.1).trace := by
  simp only [ArtinSoluble.Z.K.herm, dotProduct, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun σ _ => ?_
  simp only [form_vec, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.map_apply, emb]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

theorem dform_vec (x x' : X.H) (k : Matrix (Fin N) (Fin N) K) (w : X.H × X.H) (σ : X.Φ) (a b : Fin N) :
    (Matrix.of (X.formDerivative x x' w) *ᵥ star (emb X k)) (σ, a, b) = duM X x x' k w σ b a := by
  have h1 := gen_vec X k σ (hm (w.2 σ)) (hm (x σ))⁻¹ a b
  have h2 := gen_vec X k σ (hm (x' σ)) ((hm (x σ))⁻¹ * hm (w.1 σ) * (hm (x σ))⁻¹) a b
  have e : uM X x x' k σ * hm (w.1 σ) * (hm (x σ))⁻¹ =
      hm (x' σ) * (k.map σ.1)ᴴ * ((hm (x σ))⁻¹ * hm (w.1 σ) * (hm (x σ))⁻¹) := by
    simp only [uM, Matrix.mul_assoc]
  rw [duM, Matrix.sub_apply, e, ← h1, ← h2, ← Finset.sum_sub_distrib]
  simp only [mulVec, dotProduct, Setup.formDerivative, Matrix.of_apply, Fintype.sum_prod_type, emb, Pi.star_apply,
    ite_mul, zero_mul]
  rw [Fintype.sum_eq_single σ (fun j hj => by simp [Ne.symm hj])]
  simp only [if_true, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => by ring

theorem posDef_block {σt p : Type} [Fintype σt] [DecidableEq σt] [Fintype p] [DecidableEq p]
    (G : σt → Matrix p p ℂ) (hG : ∀ s, (G s).PosDef) :
    (Matrix.of fun i j : σt × p => if i.1 = j.1 then G i.1 i.2 j.2 else 0).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun z hz => ?_
  · ext i j
    simp only [Matrix.conjTranspose_apply, Matrix.of_apply]
    by_cases h : i.1 = j.1
    · rw [if_pos h.symm, if_pos h, h]; exact (hG j.1).1.apply i.2 j.2
    · rw [if_neg (Ne.symm h), if_neg h, star_zero]
  · have hq : star z ⬝ᵥ (Matrix.of fun i j : σt × p => if i.1 = j.1 then G i.1 i.2 j.2 else 0) *ᵥ z =
        ∑ s, star (fun q => z (s, q)) ⬝ᵥ G s *ᵥ fun q => z (s, q) := by
      simp only [dotProduct, mulVec, Matrix.of_apply, Fintype.sum_prod_type, Pi.star_apply, ite_mul, zero_mul]
      refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun q _ => ?_
      rw [Fintype.sum_eq_single s (fun j hj => by simp [Ne.symm hj])]
      simp
    rw [hq]
    obtain ⟨⟨s, q⟩, hsq⟩ : ∃ i, z i ≠ 0 := by
      by_contra hc; exact hz (funext fun i => not_not.mp fun h => hc ⟨i, h⟩)
    have hs : (fun q => z (s, q)) ≠ 0 := fun h => hsq (congrFun h q)
    refine lt_of_lt_of_le ((hG s).dotProduct_mulVec_pos hs) ?_
    exact Finset.single_le_sum (f := fun s => star (fun q => z (s, q)) ⬝ᵥ G s *ᵥ fun q => z (s, q))
      (fun t _ => (hG t).posSemidef.dotProduct_mulVec_nonneg _) (Finset.mem_univ s)

theorem form_posDef (x x' : X.H) (hx : x ∈ X.cone) (hx' : x' ∈ X.cone) : (X.form x x').PosDef := by
  have hG : ∀ σ : X.Φ, (Matrix.kronecker (Matrix.transpose (hm (x σ))⁻¹) (hm (x' σ))).PosDef := fun σ =>
    ((hx σ).inv.transpose).kronecker (hx' σ)
  have := posDef_block _ hG
  convert this using 1
  ext i j
  simp only [Setup.form, Matrix.of_apply]
  split_ifs with h
  · rw [h]; simp only [Matrix.kronecker, Matrix.kroneckerMap_apply, Matrix.transpose_apply]; ring
  · rfl

theorem form_dom (x x' : X.H) (hx : x ∈ X.cone) (hx' : x' ∈ X.cone) : X.form x x' ∈ Dom X.ι := by
  have h := form_posDef X x x' hx hx'
  show (Matrix.of (X.form x x') + (Matrix.of (X.form x x'))ᴴ).PosDef
  have e : Matrix.of (X.form x x') = X.form x x' := rfl
  rw [e, h.1.eq]
  exact h.add h
end ArtinGaloisProofs.z6pull
