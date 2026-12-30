import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.PowerSeries.FunctionCoefficients

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions.B
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions Matrix Filter
open scoped Kronecker
variable {p : ℕ} [Fact p.Prime] {X : Fr p} {n : Type} [Fintype n] [DecidableEq n] {w : ℂ_[p]} {ν : Fam p X.E}
theorem exists_projection_matrix_onto_submodule (I : Submodule ℚ_[p] (n → ℚ_[p])) : ∃ R : Matrix n n ℚ_[p], (∀ x, R *ᵥ x ∈ I) ∧ ∀ x ∈ I, R *ᵥ x = x := by
  obtain ⟨g, h⟩ := I.subtype.exists_leftInverse_of_injective I.ker_subtype
  refine ⟨LinearMap.toMatrix' (I.subtype ∘ₗ g), fun x => ?_, fun x m => ?_⟩ <;> rw [← toLin'_apply, toLin'_toMatrix']
  exacts [(g x).2, congrArg Subtype.val (LinearMap.congr_fun h ⟨x, m⟩)]
theorem matrix_ext_of_mulVec_eq {A B : Matrix n n ℚ_[p]} (h : ∀ x, A *ᵥ x = B *ᵥ x) : A = B := toLin'.injective (LinearMap.ext h)
theorem exists_commutator_mulVec_eq_baseChange_mulVec (nt : IsNaturalTensorDerivation X.χ w ν) (cm : CommutesWithGeometricPart ν) (σ : X.E →* Matrix n n ℚ_[p]) (c : Continuous σ) (k : X.κ.ker ≤ σ.ker) (I : Submodule ℚ_[p] (n → ℚ_[p]))
    (st : ∀ e, ∀ x ∈ I, σ e *ᵥ x ∈ I) (x : n → ℚ_[p]) (h : ∀ q, σ (X.j q) *ᵥ x - x ∈ I) (u) (g : u ∈ X.G) :
    ∃ (R : Matrix n n ℚ_[p]) (y : n → ℂ_[p]), (∀ z, R *ᵥ z ∈ I) ∧ (bc (σ u) * ν n σ - ν n σ * bc (σ u)) *ᵥ (algebraMap _ _ ∘ x) = bc R *ᵥ y := by
  let J : Submodule ℚ_[p] (n → ℚ_[p]) := ⨅ q, I.comap (toLin' (σ (X.j q) - 1))
  have mJ : ∀ x, x ∈ J ↔ ∀ q, σ (X.j q) *ᵥ x - x ∈ I := fun x => by simp [J]
  obtain ⟨R, r1, r2⟩ := exists_projection_matrix_onto_submodule I
  obtain ⟨S, s1, s2⟩ := exists_projection_matrix_onto_submodule J
  have SS : S * S = S := matrix_ext_of_mulVec_eq fun x => by rw [← mulVec_mulVec, s2 _ (s1 x)]
  have RR : R * R = R := matrix_ext_of_mulVec_eq fun x => by rw [← mulVec_mulVec, r2 _ (r1 x)]
  have SR : S * R = R := matrix_ext_of_mulVec_eq fun x => by rw [← mulVec_mulVec, s2 _ ((mJ _).2 fun q => I.sub_mem (st _ _ (r1 x)) (r1 x))]
  have sR : ∀ e, R * (σ e * R) = σ e * R := fun e => matrix_ext_of_mulVec_eq fun x => by simp only [← mulVec_mulVec, r2 _ (st e _ (r1 x))]
  have sS : ∀ e, S * (σ e * S) = σ e * S := fun e => matrix_ext_of_mulVec_eq fun x => by
    simp only [← mulVec_mulVec]
    refine s2 _ ((mJ _).2 fun q => ?_)
    have := st e _ ((mJ _).1 (s1 x) (X.κ e⁻¹ q))
    rw [(X.inn _ _).1] at this
    simpa only [mulVec_sub, mulVec_mulVec, ← mul_assoc, ← map_mul, inv_inv, mul_inv_cancel, one_mul] using this
  have jS : ∀ q, R * (σ (X.j q) * S - S) = σ (X.j q) * S - S := fun q => matrix_ext_of_mulVec_eq fun x => by
    simp only [← mulVec_mulVec, sub_mulVec, r2 _ ((mJ _).1 (s1 x) q)]
  let σ' : X.E →* Matrix n n ℚ_[p] := ⟨⟨fun e => σ e * S + (1 - S), by simp⟩, fun a b => by simp [mul_add, add_mul, mul_sub, sub_mul, mul_assoc, sS, SS]⟩
  have e1 : ∀ e, σ' e = σ e * S + (1 - S) := fun _ => rfl
  have tR : ∀ e, R * (σ' e * R) = σ' e * R := fun e => by simp [e1, add_mul, sub_mul, mul_assoc, SR, sR]
  have tR' : ∀ e A, R * (σ' e * (R * A)) = σ' e * (R * A) := fun e A => by rw [← mul_assoc _ R, ← mul_assoc, tR]
  have RR' : ∀ A, R * (R * A) = R * A := fun A => by rw [← mul_assoc, RR]
  let τ : X.E →* Matrix n n ℚ_[p] := ⟨⟨fun e => (1 - R) * σ' e + R, by simp⟩, fun a b => by simp [mul_add, add_mul, mul_sub, sub_mul, mul_assoc, tR, tR', RR, RR']⟩
  have e2 : ∀ e, τ e = (1 - R) * σ' e + R := fun _ => rfl
  have c1 : Continuous σ' := (c.mul_const S).add_const _
  have c2 : Continuous τ := (c1.const_mul _).add_const _
  have a1 : ∀ e, S * σ' e = σ e * S := fun e => by simp [e1, mul_add, mul_sub, sS, SS]
  have a2 : ∀ e, (1 - R) * σ' e = τ e * (1 - R) := fun e => by simp [e2, add_mul, mul_sub, sub_mul, mul_assoc, tR, RR]
  have n1 := (nt.2 n n σ' σ c1 c).1 S (.of_forall a1)
  have n2 := (nt.2 n n σ' τ c1 c2).1 _ (.of_forall a2)
  have n3 := (cm n τ ⟨c2, fun e m => by simp [e2, e1, show σ e = 1 from k m], .of_forall fun q => by
    rw [e2, e1, ← add_sub_assoc, add_sub_right_comm, mul_add, sub_mul, jS]; simp⟩ u g).eq
  have b1 : bc S * bc (σ' u) = bc (σ u) * bc S := by rw [← Matrix.map_mul, a1, Matrix.map_mul]
  have b2 : bc (1 - R) * bc (σ' u) = bc (τ u) * bc (1 - R) := by rw [← Matrix.map_mul, a2, Matrix.map_mul]
  have b3 : bc S * bc R = bc R := by rw [← Matrix.map_mul, SR]
  have b4 : bc (1 - R) = 1 - bc R := (map_sub (algebraMap ℚ_[p] ℂ_[p]).mapMatrix 1 R).trans (by rw [map_one]; rfl)
  have b5 : bc (1 - R) * (bc (σ' u) * ν n σ' - ν n σ' * bc (σ' u)) = 0 := by
    rw [mul_sub, ← mul_assoc, ← mul_assoc, b2, n2, mul_assoc, mul_assoc, b2, n2, ← mul_assoc, ← mul_assoc, n3, sub_self]
  rw [b4, sub_mul, one_mul, sub_eq_zero] at b5
  refine ⟨R, (bc (σ' u) * ν n σ' - ν n σ' * bc (σ' u)) *ᵥ (algebraMap _ _ ∘ x), r1, ?_⟩
  have b6 : bc S *ᵥ (algebraMap _ _ ∘ x) = (algebraMap _ _ ∘ x) := funext fun i => by rw [← RingHom.map_mulVec, s2 _ ((mJ _).2 h)]; rfl
  rw [mulVec_mulVec, ← b3, mul_assoc, ← b5, mul_sub, ← mul_assoc, ← mul_assoc, b1, n1, mul_assoc, mul_assoc, b1, n1, ← mul_assoc, ← mul_assoc, ← sub_mul, ← mulVec_mulVec, b6]
theorem adjoint_commutator_mem_span_baseChange (nt : IsNaturalTensorDerivation X.χ w ν) (cm : CommutesWithGeometricPart ν) (ρ : X.E →* Matrix n n ℚ_[p]) (c : Continuous ρ) (k : X.κ.ker ≤ ρ.ker) (I : Submodule ℚ_[p] (Matrix n n ℚ_[p]))
    (st : ∀ e, ∀ Y ∈ I, ρ e * Y * ρ e⁻¹ ∈ I) (Y : Matrix n n ℚ_[p]) (h : ∀ q, ρ (X.j q) * Y * ρ (X.j q)⁻¹ - Y ∈ I) (u) (g : u ∈ X.G) :
    bc (ρ u) * (ν n ρ * bc Y - bc Y * ν n ρ) * bc (ρ u⁻¹) - (ν n ρ * (bc (ρ u) * bc Y * bc (ρ u⁻¹)) - bc (ρ u) * bc Y * bc (ρ u⁻¹) * ν n ρ) ∈ Submodule.span ℂ_[p] (bc '' (I : Set (Matrix n n ℚ_[p]))) := by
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
  let C : (n × n → ℚ_[p]) →ₗ[ℚ_[p]] Matrix n n ℚ_[p] := ⟨⟨fun x => of (Function.curry x), fun _ _ => rfl⟩, fun _ _ => rfl⟩
  obtain ⟨R, y, r1, r2⟩ := exists_commutator_mulVec_eq_baseChange_mulVec nt cm σ c1 (fun e m => show ρ e ⊗ₖ (ρ e⁻¹)ᵀ = 1 by simp [show ρ e = 1 from k m, show ρ e⁻¹ = 1 from k (inv_mem m)]) (I.comap C)
    (fun e x m => show C _ ∈ I from Set.mem_of_eq_of_mem (congrArg C (v2 (ρ e) (ρ e⁻¹) (C x))) (st e _ m)) (Function.uncurry Y)
    (fun q => show C _ ∈ I from Set.mem_of_eq_of_mem (congrArg (fun t => C (t - Function.uncurry Y)) (v2 (ρ _) (ρ _) Y)) (h q)) u g
  rw [show algebraMap ℚ_[p] ℂ_[p] ∘ Function.uncurry Y = Function.uncurry (bc Y) from rfl, sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, v3, v1, v2, v2, v1] at r2
  refine Set.mem_of_eq_of_mem ?_ (Submodule.sum_mem _ fun a (_ : a ∈ Finset.univ) => Submodule.smul_mem _ (y a) (Submodule.subset_span (Set.mem_image_of_mem bc (r1 (Pi.single a 1)))))
  ext i m
  refine (congrFun r2 (i, m)).trans ?_
  simp [mulVec, dotProduct, Matrix.sum_apply, mul_comm]
  rfl
theorem tendsto_smul_conj_sub_commutator {A : Type} [NormedField A] {s : ℕ → A} {a b : ℕ → Matrix n n A} {L : Matrix n n A} (h : Tendsto (fun k => s k • (a k - 1)) atTop (nhds L))
    (t : Tendsto b atTop (nhds 1)) (e : ∀ k, a k * b k = 1) (Y) : Tendsto (fun k => s k • (a k * Y * b k - Y)) atTop (nhds (L * Y - Y * L)) := by
  simpa [sub_mul, mul_sub, smul_sub, mul_assoc, e] using ((h.mul_const Y).sub (h.const_mul Y)).mul t
theorem double_commutator_mem_span_baseChange (nt : IsNaturalTensorDerivation X.χ w ν) (cm : CommutesWithGeometricPart ν) (ρ : X.E →* Matrix n n ℚ_[p]) (c : Continuous ρ) (k : X.κ.ker ≤ ρ.ker) (I : Submodule ℚ_[p] (Matrix n n ℚ_[p]))
    (st : ∀ e, ∀ Y ∈ I, ρ e * Y * ρ e⁻¹ ∈ I) (Y : Matrix n n ℚ_[p]) (h : ∀ q, ρ (X.j q) * Y * ρ (X.j q)⁻¹ - Y ∈ I) (u : ℕ → X.E) (g : ∀ k, u k ∈ X.G) {s : ℕ → ℚ_[p]} {L}
    (a : Tendsto (fun k => s k • (ρ (u k) - 1)) atTop (nhds L)) (b : Tendsto (fun k => ρ (u k)⁻¹) atTop (nhds 1)) :
    (bc L * ν n ρ - ν n ρ * bc L) * bc Y - bc Y * (bc L * ν n ρ - ν n ρ * bc L) ∈ Submodule.span ℂ_[p] (bc '' (I : Set (Matrix n n ℚ_[p]))) := by
  let B : Matrix n n ℚ_[p] →ₐ[ℚ_[p]] Matrix n n ℂ_[p] := (Algebra.ofId _ _).mapMatrix
  have eb : ∀ Z, B Z = bc Z := fun _ => rfl
  have cb : Continuous B := continuous_id.matrix_map (continuous_algebraMap _ _)
  have t := tendsto_smul_conj_sub_commutator (s := fun k => algebraMap _ ℂ_[p] (s k)) (a := fun k => B (ρ (u k))) (((cb.tendsto _).comp a).congr fun k => by
    simp only [Function.comp, map_smul, map_sub, map_one, algebraMap_smul]) (map_one B ▸ (cb.tendsto _).comp b) fun k => by simp only [Function.comp, ← map_mul, mul_inv_cancel, map_one]
  have := (Submodule.closed_of_finiteDimensional (Submodule.span ℂ_[p] (bc '' (I : Set (Matrix n n ℚ_[p]))))).mem_of_tendsto
    ((t (ν n ρ * bc Y - bc Y * ν n ρ)).sub (((t (bc Y)).const_mul (ν n ρ)).sub ((t (bc Y)).mul_const (ν n ρ)))) (.of_forall fun i => by
      refine Set.mem_of_eq_of_mem ?_ (Submodule.smul_mem _ (algebraMap _ ℂ_[p] (s i)) (adjoint_commutator_mem_span_baseChange nt cm ρ c k I st Y h _ (g i)))
      rw [Matrix.mul_smul, Matrix.smul_mul, ← smul_sub, ← smul_sub]
      congr 1
      simp only [Function.comp, eb]
      noncomm_ring)
  refine Set.mem_of_eq_of_mem ?_ this
  rw [eb]
  noncomm_ring
def kbW (l : X.E → Matrix n n ℚ_[p]) : FreeMagma X.E → Matrix n n ℚ_[p]
  | .of e => l e
  | .mul u v => kbW l v * kbW l u - kbW l u * kbW l v
theorem commutator_word_mem_of_hasGeometricBracket (l : X.E → Matrix n n ℚ_[p]) (N : Matrix n n ℂ_[p]) (K : Submodule ℂ_[p] (Matrix n n ℂ_[p])) (li : ∀ w, HasGeometricLetter w → kbW l w ∈ Submodule.span ℚ_[p] (l '' X.G))
    (h : ∀ u ∈ X.G, ∀ v ∈ X.G, (bc (l u) * N - N * bc (l u)) * bc (l v) - bc (l v) * (bc (l u) * N - N * bc (l u)) ∈ K) (w) (i : HasGeometricBracket w) : bc (kbW l w) * N - N * bc (kbW l w) ∈ K := by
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
end ProPGrothendieck.SurfaceGroupOuterActions.B
