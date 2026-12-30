import Gln.AnabelianGeometry.ProPReciprocityLaw.Family.Universal.Addition
import Gln.AnabelianGeometry.ProPReciprocityLaw.Family.Universal.NormalForm

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Family.Universal
open Matrix MumfordTateTateForms MumfordTateTateForms.LG MumfordTateTateForms.LG.LevelRing MumfordTateTateForms.LG.LevelRing.J MumfordTateTateForms.LG.LevelRing.D

section
variable {g : ℕ} {R S ι κ σ : Type} [CommRing R] [CommRing S] [Fintype ι] [Fintype κ] [Fintype σ]

theorem exists_quadric (M : κ → Matrix ι ι S) (x : ι → S) (r : σ → ι → S)
    (h : ∀ (k : Type) [Field k] (f : S →+* k) (v : ι → k),
      (∀ h, (f ∘ x) ⬝ᵥ (M h).map f *ᵥ v + v ⬝ᵥ (M h).map f *ᵥ (f ∘ x) = 0) →
      (∀ j, (f ∘ r j) ⬝ᵥ v = 0) → v = 0) (i : ι) :
    ∃ (c : ι × ι → S) (m : σ → S), ∀ f : S →+* ℂ,
      (∀ v, (∀ h, v ⬝ᵥ (M h).map f *ᵥ v = 0) → ∑ s, f (c s) * (v s.1 * v s.2) = 0) ∧
      ∀ v : ι → ℂ, v i = ∑ s, f (c s) * (f (x s.1) * v s.2 + v s.1 * f (x s.2)) +
        ∑ j, f (m j) * (f ∘ r j) ⬝ᵥ v := by
  classical
  let row : κ ⊕ σ → ι → S := Sum.elim (fun h => x ᵥ* M h + M h *ᵥ x) r
  have value {k : Type} [Field k] (f : S →+* k) (v h) : (f ∘ row (.inl h)) ⬝ᵥ v =
      (f ∘ x) ⬝ᵥ (M h).map f *ᵥ v + v ⬝ᵥ (M h).map f *ᵥ (f ∘ x) := by
    rw [dotProduct_mulVec, dotProduct_comm v, ← add_dotProduct]
    congr 1
    ext i
    simp [row, f.map_vecMul, f.map_mulVec]
  have top := span_eq_top_of_fields row fun k _ f v hv =>
    h k f v (fun h => (value f v h).symm.trans (hv _)) fun j => hv (.inr j)
  obtain ⟨c, hc⟩ := (Submodule.top_le_span_range_iff_forall_exists_fun S).1 top.ge (Pi.single i 1)
  refine ⟨fun s => ∑ h, c (.inl h) * M h s.1 s.2, fun j => c (.inr j), fun f => ?_⟩
  have form (v w : ι → ℂ) : ∑ s : ι × ι, f (∑ h, c (.inl h) * M h s.1 s.2) * (v s.1 * w s.2) =
      ∑ h, f (c (.inl h)) * v ⬝ᵥ (M h).map f *ᵥ w := by
    simp only [map_sum, map_mul, Finset.sum_mul]
    rw [Finset.sum_comm]
    simp only [Fintype.sum_prod_type, dotProduct, mulVec, map_apply, Finset.mul_sum, mul_assoc,
      mul_left_comm (v _)]
  refine ⟨fun v hv => (form v v).trans (by simp [hv]), fun v => ?_⟩
  have e : v i = ∑ t, f (c t) * (f ∘ row t) ⬝ᵥ v := by
    trans (f ∘ ∑ t, c t • row t) ⬝ᵥ v
    · simp [hc, dotProduct, Pi.single_apply]
    · simp only [dotProduct, Function.comp, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_sum,
        map_mul, Finset.sum_mul, Finset.mul_sum, mul_assoc]
      exact Finset.sum_comm
  simp only [e, Fintype.sum_sum_type, value, mul_add, Finset.sum_add_distrib, ← form]
  rfl

def riemannQuadric (G : Matrix (Level g 16) ι R) (θ : Level g 16 → R) (a a' : Fin 4 → Level g 16) :
    Matrix ι ι R :=
  ∑ η, letI s := shift 16 8 η
    ((θ (a 2 + s) * θ (a 3 + s)) • vecMulVec (G (a 0 + s)) (G (a 1 + s)) -
      (θ (a' 0 + s) * θ (a' 1 + s)) • vecMulVec (G (a' 2 + s)) (G (a' 3 + s)))

theorem riemannQuadric_apply (f : S →+* R) (G : Matrix (Level g 16) ι S) (θ a a') (v w : ι → R) :
    v ⬝ᵥ (riemannQuadric G θ a a').map f *ᵥ w =
      riemannSum ![G.map f *ᵥ v, G.map f *ᵥ w, f ∘ θ, f ∘ θ] a -
        riemannSum ![f ∘ θ, f ∘ θ, G.map f *ᵥ v, G.map f *ᵥ w] a' := by
  have image : (riemannQuadric G θ a a').map f = riemannQuadric (G.map f) (f ∘ θ) a a' := by
    ext i j
    simp [riemannQuadric, Matrix.sum_apply, vecMulVec_apply]
  have rankOne (G : Matrix (Level g 16) ι R) (a b) :
      v ⬝ᵥ vecMulVec (G a) (G b) *ᵥ w = (G *ᵥ v) a * (G *ᵥ w) b := by
    simp only [mulVec, dotProduct, vecMulVec_apply]
    rw [Finset.sum_mul_sum]
    simp only [Finset.mul_sum, mul_assoc, mul_left_comm (v _)]
  rw [image, riemannQuadric, sum_mulVec, dotProduct_sum, riemannSum, riemannSum,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun η _ => ?_
  simp only [sub_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul, rankOne, Fin.prod_univ_four,
    cons_val, smul_eq_mul]
  ring

theorem isOnQuadrics_smul {Ω : Mat ℂ g} (h : IsPeriodMatrix Ω) (c : ℂ) (z : Fin g → ℂ) :
    IsOnQuadrics (c • thetaSeries 16 Ω 0) (c • thetaSeries 16 Ω z) := fun a m e => by
  have eq := congrArg (c ^ 4 * ·)
    (riemannRelation g Ω h ![z, z, 0, 0] z (by simp [Fin.sum_univ_four]) a m e)
  simp only [riemannSum, Fin.prod_univ_four, cons_val, sub_self, sub_zero, Finset.mul_sum,
    Pi.smul_apply, smul_eq_mul] at eq ⊢
  exact Eq.trans (Finset.sum_congr rfl fun _ _ => by ring)
    (eq.trans (Finset.sum_congr rfl fun _ _ => by ring))

end

variable {K₀ : IntermediateField ℚ ℂ} {b g : ℕ} (C : Chart g (IntegersAwayFrom₂ K₀ b)) (Z : Lin (siegelDim g) g)
  (hζ : zeta32 ∈ IntegersAwayFrom₂ K₀ b) (h2 : (2⁻¹ : ℂ) ∈ IntegersAwayFrom₂ K₀ b) {y : Fin (siegelDim g) → ℂ}

def forms (j : Option (Fin g)) : Quarter g → IntegersAwayFrom₂ K₀ b := j.elim C.e C.o ᵥ* inverseTransform g hζ h2

theorem parameters_eq (h : IsPeriodMatrix (Z y)) (j z) :
    parameters (family C Z) (forms C hζ h2) y j z = ((IntegersAwayFrom₂ K₀ b).subtype ∘ j.elim C.e C.o) ⬝ᵥ
      (scale C Z y)⁻¹ • thetaSeries 16 (Z y) ((4⁻¹ : ℂ) • z) := by
  rw [← sum_inverseTransform hζ h2, ← thetas_eq h]
  rfl

theorem parameters_none (h : Z y ∈ C.domain) :
    parameters (family C Z) (forms C hζ h2) y none 0 = 1 := by
  rw [parameters_eq C Z hζ h2 h.1, smul_zero]
  exact scale_point h

theorem parameters_parity (h : IsPeriodMatrix (Z y)) :
    LevelRing.J.Par (parameters (family C Z) (forms C hζ h2) y) := fun z => by
  simp only [parameters_eq C Z hζ h2 h, dotProduct, ← Finset.sum_neg_distrib]
  refine ⟨?_, fun j => ?_⟩ <;> refine Fintype.sum_equiv (.neg _) _ _ fun a => ?_ <;>
    simp [thetaSeries_neg, C.e_neg, C.o_neg]

theorem hasQuadrics [NeZero b] : HasQuadrics (family C Z) (forms C hζ h2) := fun i => by
  let G := (inverseTransform g hζ h2).map (constants C Z)
  let F : Matrix (Quarter g) (Level g 16) (functions C Z) :=
    of fun β a => constants C Z ⟨_, quarterMatrix_mem hζ β a⟩
  have hG (τ) : G.map (evalAt τ) = levelMatrix g := rfl
  have inverse : F * G = 1 := Matrix.ext fun i j => functions_ext fun τ => by
    refine ((evalAt τ).map_matrix_mul F G i j).trans
      ((congrFun₂ quarterMatrix_mul_levelMatrix i j).trans ?_)
    simp [Matrix.one_apply]
  have level : G *ᵥ origin C Z hζ = universal C Z := funext fun a => functions_ext fun τ => by
    rw [RingHom.map_mulVec, hG, show evalAt τ ∘ origin C Z hζ = _ from thetas_zero τ.2.1,
      levelMatrix_quarterMatrix, evalAt_universal]
  obtain ⟨c, m, e⟩ := exists_quadric
    (fun h : {h : (Fin 4 → Level g 16) × Level g 16 // ∑ j, h.1 j = h.2 + h.2} =>
      riemannQuadric G (universal C Z) h.1.1 fun j => h.1.2 - h.1.1 j)
    (origin C Z hζ) (fun j => constants C Z ∘ forms C hζ h2 j) (fun k _ f v tangent zero => by
      have image : G.map f *ᵥ f ∘ origin C Z hζ = f ∘ universal C Z :=
        funext fun a => by rw [← f.map_mulVec, level, Function.comp_apply]
      have killed (j : Option (Fin g)) :
          (f.comp (constants C Z) ∘ j.elim C.e C.o) ⬝ᵥ G.map f *ᵥ v = 0 := by
        rw [dotProduct_mulVec, ← zero j]
        exact congrArg (· ⬝ᵥ v) (funext fun i =>
          ((f.comp (constants C Z)).map_vecMul (inverseTransform g hζ h2) _ i).symm)
      have vanishes := (isUnramifiedAt_universal f).tangent (G.map f *ᵥ v) (fun a m e => by
        have eq := tangent ⟨(a, m), e⟩
        simp only [riemannQuadric_apply, image, Pi.add_apply] at eq ⊢
        linear_combination eq) (killed none) fun j => killed (some j)
      rw [← one_mulVec v, ← Matrix.map_one f f.map_zero f.map_one, ← inverse, Matrix.map_mul,
        ← mulVec_mulVec, vanishes, mulVec_zero]) i
  choose lift value using exists_regular (C := C) (Z := Z)
  refine ⟨fun s => lift (c s), fun j => lift (m j), fun y hy => ?_⟩
  simp only [value _ y hy]
  refine ⟨fun u => (e _).1 (thetas C Z · y u) fun h => ?_, (e (evalAt ⟨y, hy⟩)).2⟩
  rw [riemannQuadric_apply, hG, thetas_eq hy.1, levelMatrix_quarterMatrix, sub_eq_zero]
  exact isOnQuadrics_smul hy.1 _ _ _ _ h.2

end MainClauses.AnabelianReciprocity.ProP.Family.Universal
