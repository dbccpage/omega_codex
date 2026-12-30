import Gln.ArtinConjecture.AllFieldsProofs.LieTheory.KoszulComplexModel.Defs
import Gln.ArtinConjecture.AllFieldsProofs.RepresentationTheory.AlgebraicRepresentations.OuterTensorDecomposition
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open Matrix AutomorphicCohomology.HighestWeightReduction AutomorphicCohomology.RationalRepDecomposition₂
open scoped ComplexConjugate ComplexOrder

namespace ArtinAllFieldsLemmas.UnitaryTrickReducibility

def phi {m : Type} [Fintype m] {d k : ℕ} (C : Matrix (Fin d) m ℂ) (w : Fin k → m → ℂ) :
    (m → ℂ) →ₗ[ℂ] (Fin k → ℂ) where
  toFun v i := star (C *ᵥ w i) ⬝ᵥ (C *ᵥ v)
  map_add' u v := by funext i; simp [mulVec_add, dotProduct_add]
  map_smul' s v := by funext i; simp [mulVec_smul, dotProduct_smul]

theorem exists_invariant_complement_of_star {H m : Type} [Group H] [Fintype m] {d : ℕ} (ρ : H → Matrix m m ℂ)
    (R1 : H → Matrix (Fin d) (Fin d) ℂ) (C : Matrix (Fin d) m ℂ) (hC : ∀ v, C *ᵥ v = 0 → v = 0)
    (hi : ∀ z, C * ρ z = R1 z * C) (hs : ∀ z, ∃ z', (R1 z)ᴴ = R1 z')
    (X B : Submodule ℂ (m → ℂ)) (hBX : B ≤ X) (hX : ∀ z, ∀ v ∈ X, ρ z *ᵥ v ∈ X)
    (hB : ∀ z, ∀ v ∈ B, ρ z *ᵥ v ∈ B) :
    ∃ W : Submodule ℂ (m → ℂ), W ≤ X ∧ (∀ z, ∀ v ∈ W, ρ z *ᵥ v ∈ W) ∧ B ⊓ W = ⊥ ∧ B ⊔ W = X := by
  set k := Module.finrank ℂ B with hk
  let bs := Module.finBasis ℂ B
  let w : Fin k → m → ℂ := fun i => (bs i).1
  let f := phi C w
  have hker : ∀ v, f v = 0 → ∀ u ∈ B, star (C *ᵥ u) ⬝ᵥ (C *ᵥ v) = 0 := fun v hv u hu => by
    have e : u = ∑ i, bs.repr ⟨u, hu⟩ i • w i := by
      have := congrArg Subtype.val (bs.sum_repr ⟨u, hu⟩)
      rw [Submodule.coe_sum] at this
      exact this.symm
    rw [e, mulVec_sum, star_sum, sum_dotProduct]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [mulVec_smul, star_smul, smul_dotProduct, show star (C *ᵥ w i) ⬝ᵥ (C *ᵥ v) = 0 from congrFun hv i, smul_zero]
  have inj : ∀ u ∈ B, f u = 0 → u = 0 := fun u hu h => by
    refine hC u ?_
    exact dotProduct_star_self_eq_zero.1 (hker u h u hu)
  refine ⟨X ⊓ LinearMap.ker f, inf_le_left, fun z v hv => ⟨hX z v hv.1, ?_⟩, ?_, ?_⟩
  · show f (ρ z *ᵥ v) = 0
    funext i
    obtain ⟨z', hz'⟩ := hs z
    show star (C *ᵥ w i) ⬝ᵥ (C *ᵥ (ρ z *ᵥ v)) = 0
    rw [mulVec_mulVec, hi, ← mulVec_mulVec, dotProduct_mulVec, ← conjTranspose_conjTranspose (R1 z),
      ← star_mulVec, hz', mulVec_mulVec, ← hi, ← mulVec_mulVec]
    exact hker v hv.2 _ (hB z' _ (bs i).2)
  · rw [eq_bot_iff]
    rintro u ⟨hu, hu'⟩
    exact inj u hu hu'.2
  · refine le_antisymm (sup_le hBX inf_le_left) fun v hv => ?_
    let g : B →ₗ[ℂ] (Fin k → ℂ) := f.comp B.subtype
    have gi : Function.Injective g := by
      rw [← LinearMap.ker_eq_bot, eq_bot_iff]
      intro u hu
      exact Subtype.ext (inj u.1 u.2 hu)
    have gs : Function.Surjective g :=
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp [hk])).1 gi
    obtain ⟨u, hu⟩ := gs (f v)
    refine Submodule.mem_sup.2 ⟨u.1, u.2, v - u.1, ⟨X.sub_mem hv (hBX u.2), ?_⟩, by abel⟩
    show f (v - u.1) = 0
    rw [map_sub, show f u.1 = f v from hu, sub_self]

theorem polynomialRep_left_of_algebraic {c : Type} [Fintype c] {a b d : ℕ} {m : Type} [Fintype m] [DecidableEq m]
    {ρ : (c → GL (Fin a) ℂ) × (c → GL (Fin b) ℂ) →* Matrix m m ℂ} (h : ArtinAllFieldsProofs.P3_11.KosG.IsAlgebraicLeviRep ρ)
    (R : (c → GL (Fin a) ℂ) →* WeilDeligneTheory.Mat d ℂ) (e : Fin d ≃ m) (hR : ∀ x p q, R x p q = ρ (x, 1) (e p) (e q)) :
    IsRationalProductRep R := by
  obtain ⟨n, P, hP⟩ := h
  refine ⟨n, fun p q => MvPolynomial.bind₁ (Sum.elim MvPolynomial.X
    fun v => MvPolynomial.C ((1 : Matrix (Fin b) (Fin b) ℂ) v.2.1 v.2.2)) (P (e p) (e q)), fun x p q => ?_⟩
  have := hP (x, 1) (e p) (e q)
  simp only [Pi.one_apply, Units.val_one, det_one, mul_one] at this
  rw [hR, this, ev_b]
  refine congrArg (fun v => MvPolynomial.eval v (P (e p) (e q))) (funext fun z => ?_)
  rcases z with z | z <;> simp

theorem polynomialRep_right_of_algebraic {c : Type} [Fintype c] {a b d : ℕ} {m : Type} [Fintype m] [DecidableEq m]
    {ρ : (c → GL (Fin a) ℂ) × (c → GL (Fin b) ℂ) →* Matrix m m ℂ} (h : ArtinAllFieldsProofs.P3_11.KosG.IsAlgebraicLeviRep ρ)
    (R : (c → GL (Fin b) ℂ) →* WeilDeligneTheory.Mat d ℂ) (e : Fin d ≃ m) (hR : ∀ x p q, R x p q = ρ (1, x) (e p) (e q)) :
    IsRationalProductRep R := by
  obtain ⟨n, P, hP⟩ := h
  refine ⟨n, fun p q => MvPolynomial.bind₁ (Sum.elim
    (fun v => MvPolynomial.C ((1 : Matrix (Fin a) (Fin a) ℂ) v.2.1 v.2.2)) MvPolynomial.X) (P (e p) (e q)), fun x p q => ?_⟩
  have := hP (1, x) (e p) (e q)
  simp only [Pi.one_apply, Units.val_one, det_one, one_mul] at this
  rw [hR, this, ev_b]
  refine congrArg (fun v => MvPolynomial.eval v (P (e p) (e q))) (funext fun z => ?_)
  rcases z with z | z <;> simp

end ArtinAllFieldsLemmas.UnitaryTrickReducibility

open ArtinAllFieldsLemmas.UnitaryTrickReducibility in
theorem ArtinAllFieldsProofs.P3_11.completeReducibility_holds : ArtinAllFieldsProofs.P3_11.CompleteReducibility := by
  unfold ArtinAllFieldsProofs.P3_11.CompleteReducibility
  intro c _ _ a b m _ _ ρ hρ X B hBX hX hB
  let d := Fintype.card m
  let e : Fin d ≃ m := (Fintype.equivFin m).symm
  let R : (c → GL (Fin a) ℂ) × (c → GL (Fin b) ℂ) →* WeilDeligneTheory.Mat d ℂ :=
    { toFun := fun z => (ρ z).submatrix e e
      map_one' := by rw [map_one, submatrix_one_equiv]
      map_mul' := fun z z' => by rw [map_mul, submatrix_mul_equiv] }
  let Rl : (c → GL (Fin a) ℂ) →* WeilDeligneTheory.Mat d ℂ := R.comp (MonoidHom.inl _ _)
  let Rr : (c → GL (Fin b) ℂ) →* WeilDeligneTheory.Mat d ℂ := R.comp (MonoidHom.inr _ _)
  have pl : IsRationalProductRep Rl := polynomialRep_left_of_algebraic hρ Rl e fun x p q => rfl
  have pr : IsRationalProductRep Rr := polynomialRep_right_of_algebraic hρ Rr e fun x p q => rfl
  have hc : ∀ x y, Rl x * Rr y = Rr y * Rl x := fun x y => by
    show R (x, 1) * R (1, y) = R (1, y) * R (x, 1)
    rw [← map_mul, ← map_mul]; simp
  obtain ⟨R1, C, C', h1, h2, eR, hR1, -⟩ := ArtinAllFieldsLemmas.ProductGLRepDecomposition.unit_pair Rl Rr pl pr hc
  have eR' : ∀ z, R1 z = C * (ρ z).submatrix e e * C' := fun z => by
    rw [eR]
    show C * (R (z.1, 1) * R (1, z.2)) * C' = C * R z * C'
    rw [← map_mul]; simp
  refine exists_invariant_complement_of_star (fun z => ρ z) (fun z => R1 z) (C.submatrix id e.symm) (fun v hv => ?_) (fun z => ?_)
    (fun z => ?_) X B hBX hX hB
  · have : C'.submatrix e.symm id * C.submatrix id e.symm = (1 : Matrix m m ℂ) := by
      rw [← Matrix.submatrix_mul _ _ _ _ _ Function.bijective_id, h2, submatrix_one_equiv]
    have := congrArg (· *ᵥ v) this
    simpa [← mulVec_mulVec, hv] using this.symm
  · show C.submatrix id e.symm * ρ z = R1 z * C.submatrix id e.symm
    rw [eR']
    have e1 : C' * C.submatrix id e.symm = (1 : WeilDeligneTheory.Mat d ℂ).submatrix id e.symm := by
      rw [← h2]; ext i j; rfl
    rw [Matrix.mul_assoc, e1]
    have e2 : ρ z = ((ρ z).submatrix e e).submatrix e.symm e.symm := by simp
    conv_lhs => rw [e2, submatrix_mul_equiv]
    ext i j
    simp [Matrix.mul_apply, Matrix.one_apply]
  · exact ⟨_, (hR1.2 z).symm⟩
