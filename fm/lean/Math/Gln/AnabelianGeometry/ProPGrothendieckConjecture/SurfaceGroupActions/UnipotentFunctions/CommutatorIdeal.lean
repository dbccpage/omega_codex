import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.UnipotentFunctions.FreeProPEvaluation
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.Derivations.CommutatorSubmodule

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions.K
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions Matrix Filter
open ProPGrothendieck.SurfaceGroupOuterActions.B (exists_projection_matrix_onto_submodule matrix_ext_of_mulVec_eq tendsto_smul_conj_sub_commutator)
open scoped Kronecker
variable {p : ℕ} [Fact p.Prime] {X : Fr p} {n : Type} [Fintype n] [DecidableEq n] {w : ℂ_[p]} {ν : Fam p X.E}
theorem rep_mul_operator_mulVec_comm_of_fixed (nt : IsNaturalTensorDerivation X.χ w ν) (cm : CommutesWithGeometric ν) (σ : X.E →* Matrix n n ℚ_[p]) (c : Continuous σ) (k : X.κ.ker ≤ σ.ker) (x : n → ℚ_[p]) (h : ∀ q, σ (X.j q) *ᵥ x = x) (u) (g : u ∈ X.G) :
    (bc (σ u) * ν n σ) *ᵥ (algebraMap _ _ ∘ x) = (ν n σ * bc (σ u)) *ᵥ (algebraMap _ _ ∘ x) := by
  let J : Submodule ℚ_[p] (n → ℚ_[p]) := ⨅ q, LinearMap.ker (toLin' (σ (X.j q) - 1))
  have mJ : ∀ x, x ∈ J ↔ ∀ q, σ (X.j q) *ᵥ x = x := fun x => by simp [J, sub_eq_zero]
  obtain ⟨S, s1, s2⟩ := exists_projection_matrix_onto_submodule J
  have SS : S * S = S := matrix_ext_of_mulVec_eq fun x => by rw [← mulVec_mulVec, s2 _ (s1 x)]
  have sS : ∀ e, S * (σ e * S) = σ e * S := fun e => matrix_ext_of_mulVec_eq fun x => by
    simp only [← mulVec_mulVec]
    refine s2 _ ((mJ _).2 fun q => ?_)
    obtain ⟨r, a⟩ := X.inn.1.conj_mem' _ ⟨q, rfl⟩ e
    rw [mulVec_mulVec, ← map_mul, show X.j q * e = e * X.j r by rw [a]; group, map_mul, ← mulVec_mulVec, (mJ _).1 (s1 x)]
  let τ : X.E →* Matrix n n ℚ_[p] := ⟨⟨fun e => σ e * S + (1 - S), by simp⟩, fun a b => by simp [mul_add, add_mul, mul_sub, sub_mul, mul_assoc, sS, SS]⟩
  have e1 : ∀ e, τ e = σ e * S + (1 - S) := fun _ => rfl
  have c1 : Continuous τ := (c.mul_const S).add_const _
  have a1 : ∀ e, S * τ e = σ e * S := fun e => by simp [e1, mul_add, mul_sub, sS, SS]
  have n1 := (nt.2 n n τ σ c1 c).1 S (.of_forall a1)
  have n3 := (cm n τ ⟨c1, fun e m => by simp [e1, show σ e = 1 from k m], .of_forall fun q => by
    rw [e1, show σ (X.j q) * S = S from matrix_ext_of_mulVec_eq fun x => by rw [← mulVec_mulVec, (mJ _).1 (s1 x)], add_sub_cancel]⟩ u g).eq
  have b1 : bc S * bc (τ u) = bc (σ u) * bc S := by rw [← Matrix.map_mul, a1, Matrix.map_mul]
  have b6 : bc S *ᵥ (algebraMap _ _ ∘ x) = (algebraMap _ _ ∘ x) := funext fun i => by rw [← RingHom.map_mulVec, s2 _ ((mJ _).2 h)]; rfl
  rw [← b6, mulVec_mulVec, mulVec_mulVec, mul_assoc, mul_assoc, ← b1, ← n1, ← mul_assoc, ← mul_assoc, ← b1, ← n1, mul_assoc, mul_assoc, n3]
theorem conj_operator_commutator_eq (nt : IsNaturalTensorDerivation X.χ w ν) (cm : CommutesWithGeometric ν) (ρ : X.E →* Matrix n n ℚ_[p]) (c : Continuous ρ) (k : X.κ.ker ≤ ρ.ker) (Y : Matrix n n ℚ_[p]) (h : ∀ q, ρ (X.j q) * Y * ρ (X.j q)⁻¹ = Y) (u) (g : u ∈ X.G) :
    bc (ρ u) * (ν n ρ * bc Y - bc Y * ν n ρ) * bc (ρ u⁻¹) = ν n ρ * (bc (ρ u) * bc Y * bc (ρ u⁻¹)) - bc (ρ u) * bc Y * bc (ρ u⁻¹) * ν n ρ := by
  let σ : X.E →* Matrix (n × n) (n × n) ℚ_[p] := ⟨⟨fun e => ρ e ⊗ₖ (ρ e⁻¹)ᵀ, by simp⟩, fun a b => by simp [mul_kronecker_mul]⟩
  have e1 : ∀ e a b, σ e a b = ρ e a.1 b.1 * ρ e⁻¹ b.2 a.2 := fun _ _ _ => rfl
  have c1 : Continuous σ := continuous_matrix fun a b => (c.matrix_elem _ _).mul ((c.comp continuous_inv).matrix_elem _ _)
  let r : X.E →* Matrix ((n × n) × n) ((n × n) × n) ℚ_[p] := ⟨⟨fun e => σ e ⊗ₖ ρ e, by simp⟩, fun a b => by simp [mul_kronecker_mul]⟩
  have c2 : Continuous r := continuous_matrix fun a b => (c1.matrix_elem _ _).mul (c.matrix_elem _ _)
  have n1 := (nt.2 _ n r ρ c2 c).1 (of fun i a => if a.1.1 = i then if a.1.2 = a.2 then 1 else 0 else 0) (.of_forall fun e => by
    ext i ⟨⟨a, b⟩, m⟩
    have : ∑ l, ρ e⁻¹ b l * ρ e l m = if b = m then 1 else 0 := by rw [← mul_apply, ← map_mul, inv_mul_cancel, map_one, one_apply]
    simp [mul_apply, Fintype.sum_prod_type, r, e1, mul_assoc, ← Finset.mul_sum, this])
  rw [(nt.2 _ n σ ρ c1 c).2 r fun _ => rfl] at n1
  have n2 : ∀ i m a b, ν _ σ (i, m) (a, b) = (if b = m then ν n ρ i a else 0) - if i = a then ν n ρ b m else 0 := fun i m a b => by
    have := congrFun (congrFun n1 i) ((a, b), m)
    simp [mul_apply, Fintype.sum_prod_type, apply_ite (algebraMap ℚ_[p] ℂ_[p]), one_apply, Finset.sum_add_distrib, ite_and] at this
    rw [← this]; simp
  have v1 : ∀ Z : Matrix n n ℂ_[p], ν _ σ *ᵥ Function.uncurry Z = Function.uncurry (ν n ρ * Z - Z * ν n ρ) := fun Z => funext fun ⟨i, m⟩ => by
    simp [mulVec, dotProduct, Fintype.sum_prod_type, n2, Function.uncurry, mul_apply, mul_comm, mul_sub]
  have v2 : ∀ {A : Type} [CommRing A] (P Q Z : Matrix n n A), (P ⊗ₖ Qᵀ) *ᵥ Function.uncurry Z = Function.uncurry (P * Z * Q) := fun P Q Z => funext fun ⟨i, m⟩ => by
    simp only [mulVec, dotProduct, Fintype.sum_prod_type, mul_apply, Function.uncurry, Finset.sum_mul, kroneckerMap_apply, transpose_apply]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have v3 : bc (σ u) = bc (ρ u) ⊗ₖ (bc (ρ u⁻¹))ᵀ := by ext a b; simp [e1]
  have r2 := rep_mul_operator_mulVec_comm_of_fixed nt cm σ c1 (fun e m => show ρ e ⊗ₖ (ρ e⁻¹)ᵀ = 1 by simp [show ρ e = 1 from k m, show ρ e⁻¹ = 1 from k (inv_mem m)]) (Function.uncurry Y)
    (fun q => (v2 (ρ _) (ρ _) Y).trans (congrArg _ (h q))) u g
  rw [show algebraMap ℚ_[p] ℂ_[p] ∘ Function.uncurry Y = Function.uncurry (bc Y) from rfl, ← mulVec_mulVec, ← mulVec_mulVec, v3, v1, v2, v2, v1] at r2
  exact Matrix.ext fun i m => congrFun r2 (i, m)
theorem commutator_commutator_eq_zero_of_tendsto (nt : IsNaturalTensorDerivation X.χ w ν) (cm : CommutesWithGeometric ν) (ρ : X.E →* Matrix n n ℚ_[p]) (c : Continuous ρ) (k : X.κ.ker ≤ ρ.ker) (Y : Matrix n n ℚ_[p]) (h : ∀ q, ρ (X.j q) * Y * ρ (X.j q)⁻¹ = Y)
    (u : ℕ → X.E) (g : ∀ k, u k ∈ X.G) {s : ℕ → ℚ_[p]} {L} (a : Tendsto (fun k => s k • (ρ (u k) - 1)) atTop (nhds L)) (b : Tendsto (fun k => ρ (u k)⁻¹) atTop (nhds 1)) :
    (bc L * ν n ρ - ν n ρ * bc L) * bc Y - bc Y * (bc L * ν n ρ - ν n ρ * bc L) = 0 := by
  let B : Matrix n n ℚ_[p] →ₐ[ℚ_[p]] Matrix n n ℂ_[p] := (Algebra.ofId _ _).mapMatrix
  have eb : ∀ Z, B Z = bc Z := fun _ => rfl
  have cb : Continuous B := continuous_id.matrix_map (continuous_algebraMap _ _)
  have t := tendsto_smul_conj_sub_commutator (s := fun k => algebraMap _ ℂ_[p] (s k)) (a := fun k => B (ρ (u k))) (((cb.tendsto _).comp a).congr fun k => by
    simp only [Function.comp, map_smul, map_sub, map_one, algebraMap_smul]) (map_one B ▸ (cb.tendsto _).comp b) fun k => by simp only [Function.comp, ← map_mul, mul_inv_cancel, map_one]
  have := tendsto_nhds_unique (t (ν n ρ * bc Y - bc Y * ν n ρ)) ((((t (bc Y)).const_mul (ν n ρ)).sub ((t (bc Y)).mul_const (ν n ρ))).congr fun i => by
    rw [Matrix.mul_smul, Matrix.smul_mul, ← smul_sub]
    simp only [Function.comp, eb, conj_operator_commutator_eq nt cm ρ c k Y h _ (g i)]
    congr 1
    noncomm_ring)
  rw [← sub_eq_zero.2 this, eb]
  noncomm_ring
def kbW (l : X.E → Matrix n n ℚ_[p]) : FreeMagma X.E → Matrix n n ℚ_[p]
  | .of e => l e
  | .mul u v => kbW l v * kbW l u - kbW l u * kbW l v
theorem commutator_mem_of_hasTwoGeometricLetters (l : X.E → Matrix n n ℚ_[p]) (N : Matrix n n ℂ_[p]) (K : Submodule ℂ_[p] (Matrix n n ℂ_[p])) (li : ∀ w, HasGeometricLetter₂ w → kbW l w ∈ Submodule.span ℚ_[p] (l '' X.G))
    (h : ∀ u ∈ X.G, ∀ v ∈ X.G, (bc (l u) * N - N * bc (l u)) * bc (l v) - bc (l v) * (bc (l u) * N - N * bc (l u)) ∈ K) (w) (i : HasTwoGeometricLetters w) : bc (kbW l w) * N - N * bc (kbW l w) ∈ K := by
  let br : Matrix n n ℚ_[p] →ₗ[ℚ_[p]] Matrix n n ℚ_[p] →ₗ[ℚ_[p]] Matrix n n ℚ_[p] := LinearMap.mul _ _ - (LinearMap.mul _ _).flip
  have eb : ∀ a b, br a b = a * b - b * a := fun _ _ => rfl
  clear_value br
  set G := Submodule.span ℚ_[p] (l '' X.G) with hG
  have s1 : ∀ y, G ≤ G.comap (br (kbW l y)) := fun y => Submodule.span_le.2 (by rintro _ ⟨u, g, rfl⟩; exact Submodule.mem_comap.2 (eb _ _ ▸ li (.mul (.of u) y) (.inl g)))
  have s2 : ∀ y, .map₂ br G G ≤ (Submodule.map₂ br G G).comap (br (kbW l y)) := fun y => Submodule.map₂_le.2 fun a s b t =>
    Submodule.mem_comap.2 (Set.mem_of_eq_of_mem (by simp only [eb]; noncomm_ring) (Submodule.add_mem _ (Submodule.apply_mem_map₂ br (Submodule.mem_comap.1 (s1 y s)) t)
      (Submodule.apply_mem_map₂ br s (Submodule.mem_comap.1 (s1 y t)))))
  have s3 : kbW l w ∈ Submodule.map₂ br G G := by
    induction w with
    | ih1 e => exact i.elim
    | ih2 u v a b =>
      show _ * _ - _ * _ ∈ _
      rcases i with ⟨s, t⟩ | s | s
      exacts [eb _ _ ▸ Submodule.apply_mem_map₂ br (li v t) (li u s), eb _ _ ▸ Submodule.mem_comap.1 (s2 v (a s)), by rw [← neg_sub, ← eb]; exact Submodule.neg_mem _ (s2 u (b s))]
  let B : Matrix n n ℚ_[p] →ₐ[ℚ_[p]] Matrix n n ℂ_[p] := (Algebra.ofId _ _).mapMatrix
  rw [hG, Submodule.map₂_span_span] at s3
  refine (Submodule.span_le (p := (K.restrictScalars ℚ_[p]).comap ((LinearMap.mulRight ℚ_[p] N - LinearMap.mulLeft ℚ_[p] N) ∘ₗ B.toLinearMap))).2 ?_ s3
  rintro _ ⟨_, ⟨u, s, rfl⟩, _, ⟨v, t, rfl⟩, rfl⟩
  refine show B (br _ _) * N - N * B (br _ _) ∈ K from Set.mem_of_eq_of_mem ?_ (K.sub_mem (h u s v t) (h v t u s))
  simp only [eb, map_sub, map_mul]
  simp only [show ∀ Z, B Z = bc Z from fun _ => rfl]
  noncomm_ring
end ProPGrothendieck.SurfaceGroupOuterActions.K
