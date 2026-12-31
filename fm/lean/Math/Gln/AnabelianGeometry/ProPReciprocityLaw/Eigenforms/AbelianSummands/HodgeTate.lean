import Gln.AnabelianGeometry.ProPReciprocityLaw.Comparison.Fontaine.Filtration
import Gln.AnabelianGeometry.ProPReciprocityLaw.Comparison.Fontaine.Scalars
import Gln.AnabelianGeometry.ProPReciprocityLaw.Comparison.Galois
import Gln.AnabelianGeometry.ProPReciprocityLaw.Eigenforms.AbelianSummands.ScalarEndomorphismsStatement

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Eigenforms.Summands
open Filter Matrix TensorProduct ProP.Count Comparison Comparison.Fontaine Comparison.Fontaine.Parts

variable {p g r : ℕ} [Fact p.Prime] {ι : ℂ ≃+* ℂ_[p]} {H : Subgroup (ℂ ≃+* ℂ)} {τ : ℂ ≃+* ℂ} {B : Type} [CommRing B]
  [Algebra ℂ_[p] B] {P : PeriodAlgebra p H τ B} {ρ : (ℂ ≃+* ℂ) → Mat r ℂ_[p]}

theorem cyclotomic_ne_zero (σ : ℂ ≃+* ℂ) : cyclotomic p σ ≠ 0 :=
  (map_ne_zero _).2 (PadicInt.coe_ne_zero.2 (Units.ne_zero _))

theorem cyclotomicCharacter_transfer (σ : ℂ ≃+* ℂ) :
    cyclotomicCharacter ℂ_[p] p (transfer ι σ) = cyclotomicCharacter ℂ p σ := by
  refine Units.ext (PadicInt.ext_of_toZModPow.1 fun n => ZMod.val_injective _ ?_)
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot ℂ (p ^ n)
  have hζ' := hζ.map_of_injective ι.injective
  refine hζ'.pow_inj (ZMod.val_lt _) (ZMod.val_lt _) ?_
  rw [← cyclotomicCharacter.spec p _ _ hζ'.pow_eq_one, ← map_pow, ← cyclotomicCharacter.spec p _ _ hζ.pow_eq_one,
    transfer_apply, ι.symm_apply_apply]

theorem eq_zero_of_weight (tate : AnabelianReciprocityLaw.DeRham.AxSenTate p) {z : ℂ_[p]} {j : ℤ} (hj : j ≠ 0)
    (h : ∀ᶠ σ in decomposition ι, transport ι σ z = cyclotomic p σ ^ j * z) : z = 0 := by
  obtain ⟨K, _, hK⟩ := exists_galoisGroup_subset h
  refine Galois.eq_zero_of_twisted (K := K) tate hj ((transfer_surjective ι).forall.2 fun σ hσ => ?_)
  rw [cyclotomicCharacter_transfer]
  exact hK K le_rfl (fixes_transfer.1 hσ)

theorem eq_zero_of_mem_span_weight_one (tate : AnabelianReciprocityLaw.DeRham.AxSenTate p) {S : Set (Fin r → ℂ_[p])} {v : Fin r → ℂ_[p]}
    (one : ∀ᶠ σ in decomposition ι, ∀ x ∈ S, ρ σ *ᵥ (transport ι σ ∘ x) = cyclotomic p σ • x)
    (zero : ∀ᶠ σ in decomposition ι, ρ σ *ᵥ (transport ι σ ∘ v) = v) (mem : v ∈ Submodule.span ℂ_[p] S) : v = 0 := by
  obtain ⟨x, hx, span, independent⟩ := Submodule.exists_fun_fin_finrank_span_eq ℂ_[p] S
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 (span.ge mem)
  refine Finset.sum_eq_zero fun i _ => smul_eq_zero_of_left (eq_zero_of_weight (ι := ι) tate (j := -1) (by simp) ?_) _
  filter_upwards [one, zero] with σ one zero
  have : transport ι σ ∘ ∑ i, c i • x i = ∑ i, transport ι σ (c i) • (transport ι σ ∘ x i) := by
    ext
    simp
  simp only [this, mulVec_sum, mulVec_smul, one _ (hx _), smul_smul] at zero
  rw [_root_.zpow_neg_one, eq_inv_mul_iff_mul_eq₀ (cyclotomic_ne_zero σ), mul_comm]
  exact Fintype.linearIndependent_iffₛ.1 independent _ _ zero i

variable (ι P) in
structure IsSemilinear : Prop where
  gal_one : ∀ b, P.gal 1 b = b
  χ_eq : ∀ σ, (P.χ σ : ℂ_[p]) = cyclotomic p σ
  isLocal : ∀ σ ∈ H, IsLocal ι σ
  mem_span : ∀ (r : ℕ) (γ : (ℂ ≃+* ℂ) → Mat r ℂ_[p]) (a : Fin r → B),
    (∀ σ, ∀ σ' ∈ H, (γ σ).map (transport ι σ') = γ σ) → (∀ σ ∈ H, ∀ i, P.gal σ (a i) = ∑ j, γ σ i j • a j) →
    P.θ ∘ a ∈ Submodule.span ℂ_[p] {x | ∀ σ ∈ H, transport ι σ ∘ x = γ σ *ᵥ x}

theorem extendPoint_mem_span {K C B J : Type} [Field K] [Field C] [Algebra K C] [CommRing B] [Algebra K B]
    (θ : B →ₐ[K] C) {s : Set J} (φ : J → B →ₐ[K] B) (γ : J → Fin r → Fin r → K) {a : Fin r → C ⊗[K] B}
    (h : ∀ σ ∈ s, ∀ i, Algebra.TensorProduct.map (.id C C) (φ σ) (a i) = ∑ j, γ σ i j • a j) {S : Set (Fin r → C)}
    (hS : ∀ b : Fin r → B, (∀ σ ∈ s, ∀ i, φ σ (b i) = ∑ j, γ σ i j • b j) → θ ∘ b ∈ S) :
    extendPoint θ ∘ a ∈ Submodule.span C S := by
  classical
  let v := Module.Basis.ofVectorSpace K C
  let e := equivFinsuppOfBasisLeft (N := B) v
  have key (σ i x) : e (Algebra.TensorProduct.map (.id C C) (φ σ) x) i = φ σ (e x i) := by
    induction x with
    | tmul c b => simp [e]
    | add x y hx hy => simp [hx, hy]
  have : extendPoint θ ∘ a = ∑ x ∈ Finset.univ.biUnion fun i => (e (a i)).support, v x • θ ∘ fun i => e (a i) x := by
    ext i
    rw [Function.comp_apply, ← e.symm_apply_apply (a i), equivFinsuppOfBasisLeft_symm_apply,
      Finsupp.sum_of_support_subset _ (Finset.subset_biUnion_of_mem (fun i => (e (a i)).support) (Finset.mem_univ i))]
      <;> simp
  rw [this]
  exact sum_mem fun x _ => Submodule.smul_mem _ _ <| Submodule.subset_span <| hS _ fun σ hσ i => by
    simp [← key, h σ hσ]

theorem isSemilinear_periodAlgebra (tate : AnabelianReciprocityLaw.DeRham.AxSenTate p) {K : IntermediateField ℚ_[p] ℂ_[p]}
    [FiniteDimensional ℚ_[p] K] [Normal ℚ_[p] K] {ε : ℕ → ℂ_[p]} (P : PeriodRing K ε) (hτ : IsInertial ι τ) :
    IsSemilinear ι (periodAlgebra P hτ) where
  gal_one x := by
    change Algebra.TensorProduct.map (.id ℂ_[p] ℂ_[p]) (P.gal (transfer ι 1)) x = x
    induction x with
    | tmul c b => simp [P.gal_one]
    | add x y hx hy => simp only [_root_.map_add, hx, hy]
  χ_eq σ := by
    rw [cyclotomic, ← cyclotomicCharacter_transfer (ι := ι)]
    rfl
  isLocal _ h := h.1
  mem_span r γ a fixed h := by
    have mem (σ i j) : γ σ i j ∈ K := Galois.mem_of_invariant tate <|
      (transfer_surjective ι).forall.2 fun σ' hσ' => congrFun₂ (fixed σ σ' (fixes_transfer.1 hσ')) i j
    refine extendPoint_mem_span P.θ (s := (galoisGroup ι K : Set (ℂ ≃+* ℂ))) (fun σ => P.gal (transfer ι σ))
      (fun σ i j => ⟨_, mem σ i j⟩) h fun b hb σ hσ => funext fun i => ?_
    refine (P.θ_gal _ (fixes_transfer.2 hσ) (b i)).symm.trans ?_
    simp only [hb σ hσ, map_sum, _root_.map_smul]
    rfl

variable (P) in
theorem eq_zero_of_mulVec_eq {m : Type} {X : Matrix m (Fin r) B} {Y : Mat r B} {v : Fin r → ℂ_[p]} {w : m → ℂ_[p]}
    (hX : X.map P.θ = 0) (hY : Y.map P.θ *ᵥ v = 0)
    (h : (X * Y) *ᵥ algebraMap ℂ_[p] B ∘ v = P.t • algebraMap ℂ_[p] B ∘ w) : w = 0 := by
  refine funext fun a => not_not.1 fun ne => P.sq_notMem ?_
  have mem := mulVec_mem_pow P.θ hX (j := 1) (v := Y *ᵥ algebraMap ℂ_[p] B ∘ v)
    (fun b => by simpa [mulVec, dotProduct] using congrFun hY b) a
  rw [mulVec_mulVec, h] at mem
  have := Ideal.pow_mem_pow ((Ideal.mul_unit_mem_iff_mem _ ((Ne.isUnit ne).map (algebraMap ℂ_[p] B))).1 mem) 2
  rw [← pow_mul] at this
  exact Ideal.pow_le_pow_right (by norm_num) this

variable {ω : ℕ → Matrix (Fin g) (Fin r) ℂ_[p]} {I : Set ℕ} {A A' : Mat r B} (tate : AnabelianReciprocityLaw.DeRham.AxSenTate p)
  (h : ArePeriods P ρ ω I A A') (hP : IsSemilinear ι P) (hH : (H : Set (ℂ ≃+* ℂ)) ∈ decomposition ι)
  (fixed : ∀ σ, ∀ σ' ∈ H, (ρ σ).map (transport ι σ') = ρ σ)
include tate h hP hH fixed

theorem hodgeTateMap_adjoint_ne_zero (weight : HasHodgeTateWeight ι ρ 1) : A'.map P.θ ≠ 0 := fun zero => by
  obtain ⟨v, ne, hv⟩ := weight
  refine ne (eq_zero_of_mulVec_eq P (Y := A) (v := v) zero (funext fun a => ?_) (by simp [h.legendre, smul_mulVec]))
  have mem := hP.mem_span r (fun σ => (ρ σ)ᵀ) (A a) (fun σ σ' hσ' => congrArg transpose (fixed σ σ' hσ'))
    fun σ hσ i => by simpa [mul_apply, const_eq, Algebra.smul_def, mul_comm] using congrFun₂ (h.gal σ hσ) a i
  refine Submodule.span_induction (p := fun x _ => x ⬝ᵥ v = 0) (fun x hx => ?_) (by simp) (by simp +contextual)
    (by simp +contextual) mem
  refine eq_zero_of_weight (ι := ι) tate one_ne_zero ?_
  filter_upwards [hH, hv] with σ hσ hv
  have : transport ι σ (x ⬝ᵥ v) = transport ι σ ∘ x ⬝ᵥ transport ι σ ∘ v := by simp [dotProduct]
  rw [this, hx σ hσ, mulVec_transpose, ← dotProduct_mulVec, hv]
  simp

theorem hodgeTateMap_ne_zero (weight : HasHodgeTateWeight ι ρ 0) : A.map P.θ ≠ 0 := fun zero => by
  obtain ⟨v, ne, hv⟩ := weight
  have legendre : A * A' = P.t • 1 := h.isRegular.1.left (by simp [← mul_assoc, h.legendre])
  have onto : Function.Surjective (A'.map P.θ).mulVecLin := LinearMap.surjective_of_injective <|
    (injective_iff_map_eq_zero _).2 fun x hx => eq_zero_of_mulVec_eq P zero hx (by simp [legendre, smul_mulVec])
  have mem (a) := hP.mem_span r (fun σ => cyclotomic p σ • (ρ σ)⁻¹) (A'.col a) (fun σ σ' hσ' => by
      have det : transport ι σ' (ρ σ).det = (ρ σ).det :=
        ((transport ι σ').map_det _).trans (congrArg det (fixed σ σ' hσ'))
      have adj := ((transport ι σ').toRingHom.map_adjugate (ρ σ)).trans (congrArg adjugate (fixed σ σ' hσ'))
      have χ : transport ι σ' (cyclotomic p σ) = cyclotomic p σ := (hP.isLocal σ' hσ').commutes _
      ext i j
      simp [inv_def, det, χ, show transport ι σ' ((ρ σ).adjugate i j) = _ from congrFun₂ adj i j])
    fun σ hσ i => by
      refine (congrFun₂ (h.gal_adjoint hσ) i a).trans ?_
      simp only [Matrix.smul_apply, mul_apply, const_eq, map_apply, ← Algebra.smul_def, Finset.smul_sum, smul_assoc,
        hP.χ_eq, col_apply]
  refine ne (eq_zero_of_mem_span_weight_one (ι := ι) (ρ := ρ) tate ?_ (by simpa using hv)
    (Submodule.span_le.2 (Set.range_subset_iff.2 mem) ((range_mulVecLin (A'.map P.θ)).le (onto v))))
  filter_upwards [hH] with σ hσ x hx
  simp [hx σ hσ, smul_mulVec, mulVec_smul, mul_nonsing_inv _ (h.isUnit σ hσ)]

theorem exists_not_keeps_hodgeFiltration_of_weights (weights : ∀ w ≤ 1, HasHodgeTateWeight ι ρ w) (hI : 0 ∈ I) :
    ∃ X : Mat r ℂ_[p], ¬∀ v, ω 0 *ᵥ v = 0 → (ω 0 * X) *ᵥ v = 0 := by
  have one (X : Mat r B) : X.map (P.gal (τ ^ 0)) = X := Matrix.ext fun _ _ => hP.gal_one _
  have hodge := h.hodge 0 hI
  have adjoint := h.hodge_adjoint 0 hI
  rw [one] at hodge adjoint
  obtain ⟨a, b, ne⟩ : ∃ a b, P.θ (A a b) ≠ 0 := by
    by_contra! zero
    exact hodgeTateMap_ne_zero tate h hP hH fixed (weights 0 zero_le_one) (Matrix.ext zero)
  by_contra! keeps
  refine hodgeTateMap_adjoint_ne_zero tate h hP hH fixed (weights 1 le_rfl) <| ext_iff_mulVec.2 fun w =>
    (adjoint w ?_).trans (zero_mulVec w).symm
  have := keeps (vecMulVec w (Pi.single a (P.θ (A a b))⁻¹)) (fun i => P.θ (A i b)) (funext fun i => congrFun₂ hodge i b)
  rw [← mulVec_mulVec, vecMulVec_mulVec] at this
  simpa [ne] using this

end MainClauses.AnabelianReciprocity.ProP.Eigenforms.Summands
