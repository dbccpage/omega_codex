import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SurfaceGroupCase.Homomorphisms.CommonKernel

noncomputable section
namespace ProPGrothendieck.IR
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions Matrix Filter ProPGrothendieck.SurfaceGroupOuterActions.B
open ProPGrothendieck.SurfaceGroupOuterActions (Fr Fam bc IsNaturalTensorDerivation IsInducedOperator cb)
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom IsOpenActionStableSubgroup)
open scoped Kronecker
variable {p : ℕ} [Fact p.Prime] {X : Fr p} {n : Type} [Fintype n] [DecidableEq n] {w : ℂ_[p]} {ν : Fam p X.E} {G : Subgroup X.E} {O : Subgroup X.Q}
theorem s1_q (nt : IsNaturalTensorDerivation X.χ w ν) (cm : CommutesWithFamily₂ G ν) (so : IsOpenActionStableSubgroup O) (σ : X.E →* Matrix n n ℚ_[p]) (c : Continuous σ) (k : X.κ.ker ≤ σ.ker) (I : Submodule ℚ_[p] (n → ℚ_[p]))
    (st : ∀ e, ∀ x ∈ I, σ e *ᵥ x ∈ I) (x : n → ℚ_[p]) (h : ∀ q : O, σ (X.j q) *ᵥ x - x ∈ I) (u) (g : u ∈ G) :
    ∃ (R : Matrix n n ℚ_[p]) (y : n → ℂ_[p]), (∀ z, R *ᵥ z ∈ I) ∧ (bc (σ u) * ν n σ - ν n σ * bc (σ u)) *ᵥ (algebraMap _ _ ∘ x) = bc R *ᵥ y := by
  let J : Submodule ℚ_[p] (n → ℚ_[p]) := ⨅ q : O, I.comap (toLin' (σ (X.j q) - 1))
  have mJ : ∀ x, x ∈ J ↔ ∀ q : O, σ (X.j q) *ᵥ x - x ∈ I := fun x => by simp [J]
  obtain ⟨R, r1, r2⟩ := exists_projection_matrix_onto_submodule I
  obtain ⟨S, s1, s2⟩ := exists_projection_matrix_onto_submodule J
  have SS : S * S = S := matrix_ext_of_mulVec_eq fun x => by rw [← mulVec_mulVec, s2 _ (s1 x)]
  have RR : R * R = R := matrix_ext_of_mulVec_eq fun x => by rw [← mulVec_mulVec, r2 _ (r1 x)]
  have SR : S * R = R := matrix_ext_of_mulVec_eq fun x => by rw [← mulVec_mulVec, s2 _ ((mJ _).2 fun q => I.sub_mem (st _ _ (r1 x)) (r1 x))]
  have sR : ∀ e, R * (σ e * R) = σ e * R := fun e => matrix_ext_of_mulVec_eq fun x => by simp only [← mulVec_mulVec, r2 _ (st e _ (r1 x))]
  have sS : ∀ e, S * (σ e * S) = σ e * S := fun e => matrix_ext_of_mulVec_eq fun x => by
    simp only [← mulVec_mulVec]
    refine s2 _ ((mJ _).2 fun q => ?_)
    have := st e _ ((mJ _).1 (s1 x) ⟨X.κ e⁻¹ q, so.2 _ _ q.2⟩)
    rw [(X.inn _ _).1] at this
    simpa only [mulVec_sub, mulVec_mulVec, ← mul_assoc, ← map_mul, inv_inv, mul_inv_cancel, one_mul] using this
  have jS : ∀ q : O, R * (σ (X.j q) * S - S) = σ (X.j q) * S - S := fun q => matrix_ext_of_mulVec_eq fun x => by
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
  have n3 := (cm n τ ⟨c2, fun e m => by simp [e2, e1, show σ e = 1 from k m], mem_of_superset (so.1.mem_nhds O.one_mem) fun q m => show τ _ = 1 by
    rw [e2, e1, ← add_sub_assoc, add_sub_right_comm, mul_add, sub_mul, jS ⟨q, m⟩]; simp⟩ u g).eq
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
theorem s1_ad (nt : IsNaturalTensorDerivation X.χ w ν) (cm : CommutesWithFamily₂ G ν) (so : IsOpenActionStableSubgroup O) (ρ : X.E →* Matrix n n ℚ_[p]) (c : Continuous ρ) (k : X.κ.ker ≤ ρ.ker) (I : Submodule ℚ_[p] (Matrix n n ℚ_[p]))
    (st : ∀ e, ∀ Y ∈ I, ρ e * Y * ρ e⁻¹ ∈ I) (Y : Matrix n n ℚ_[p]) (h : ∀ q : O, ρ (X.j q) * Y * ρ (X.j q)⁻¹ - Y ∈ I) (u) (g : u ∈ G) :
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
  obtain ⟨R, y, r1, r2⟩ := s1_q nt cm so σ c1 (fun e m => show ρ e ⊗ₖ (ρ e⁻¹)ᵀ = 1 by simp [show ρ e = 1 from k m, show ρ e⁻¹ = 1 from k (inv_mem m)]) (I.comap C)
    (fun e x m => show C _ ∈ I from Set.mem_of_eq_of_mem (congrArg C (v2 (ρ e) (ρ e⁻¹) (C x))) (st e _ m)) (Function.uncurry Y)
    (fun q => show C _ ∈ I from Set.mem_of_eq_of_mem (congrArg (fun t => C (t - Function.uncurry Y)) (v2 (ρ _) (ρ _) Y)) (h q)) u g
  rw [show algebraMap ℚ_[p] ℂ_[p] ∘ Function.uncurry Y = Function.uncurry (bc Y) from rfl, sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, v3, v1, v2, v2, v1] at r2
  refine Set.mem_of_eq_of_mem ?_ (Submodule.sum_mem _ fun a (_ : a ∈ Finset.univ) => Submodule.smul_mem _ (y a) (Submodule.subset_span (Set.mem_image_of_mem bc (r1 (Pi.single a 1)))))
  ext i m
  refine (congrFun r2 (i, m)).trans ?_
  simp [mulVec, dotProduct, Matrix.sum_apply, mul_comm]
  rfl
theorem s1_st (so : IsOpenActionStableSubgroup O) (e : X.E) {v} (h : v ∈ sr_K O) : X.κ e v ∈ sr_K O := ⟨so.2 e v h.1, fun m k => h.2 (m ∘ X.κ e) ⟨k.1.comp (X.con.2.2.comp (Continuous.prodMk_right e)),
  fun x a => k.2.1 _ fun b => a (by simpa using so.2 e⁻¹ _ b), fun x a y b => by simpa using k.2.2 _ (so.2 e x a) _ (so.2 e y b)⟩⟩
theorem s1_comm {T : X.F → X.F} (nt : IsNaturalTensorDerivation X.χ w ν) (cm : CommutesWithFamily₂ G ν) (op : IsInducedOperator ν T) (so : IsOpenActionStableSubgroup O) {a b} (ha : a ∈ G) (hb : ∀ q ∈ O, X.κ b q * q⁻¹ ∈ sr_K O) {c f} (pf : SurfaceGroupOuterActions.IsKilledByAugmentationPower O c f)
    (hf : ∀ d ∈ sr_K O, ∀ v ∈ sr_K O, f (d * v * d⁻¹) = f v) {v} (hv : v ∈ sr_K O) :
    T (f ∘ X.κ b) v - T f (X.κ b v) - (T ((f ∘ X.κ b) ∘ X.κ a) (X.κ a⁻¹ v) - T (f ∘ X.κ a) (X.κ a⁻¹ (X.κ b v))) = 0 := by
  obtain ⟨d, ρ, φ, tf, ind, sp, -⟩ := ((SurfaceGroupOuterActions.openImage_an_holds p X).2 O c so.1).2.2
  obtain ⟨x, rfl⟩ := sp f pf
  have hρ : ∀ e x, kbC φ (bc (ρ e) *ᵥ x) = kbC φ x ∘ X.κ e⁻¹ := fun e x => funext (SurfaceGroupOuterActions.combination_mulVec_of_transformsBy tf e x)
  have hT : ∀ x, kbC φ (ν _ ρ *ᵥ x) = T (kbC φ x) := fun x => (op _ ρ φ tf x).symm
  let S : X.F → Prop := fun f => ∀ d ∈ sr_K O, ∀ v ∈ sr_K O, f (d * v * d⁻¹) = f v
  have hS : ∀ e f, S f → S (f ∘ X.κ e) := fun e f h d a v b => by simpa using h _ (s1_st so e a) _ (s1_st so e b)
  let K : Submodule ℂ_[p] (Matrix (Fin d) (Fin d) ℂ_[p]) :=
    { carrier := {Y | ∀ x, S (kbC φ x) → ∀ v ∈ sr_K O, kbC φ (Y *ᵥ x) v = 0}
      add_mem' := fun a b x s v m => by rw [add_mulVec, map_add, Pi.add_apply, a x s v m, b x s v m, add_zero]
      zero_mem' := fun x s v m => by simp
      smul_mem' := fun r Y a x s v m => by rw [smul_mulVec, map_smul, Pi.smul_apply, a x s v m, smul_zero] }
  have eb : ∀ Y : Matrix (Fin d) (Fin d) ℚ_[p], matrixBaseChangeAlgHom Y = bc Y := fun _ => rfl
  have := (Submodule.span_le (p := K)).2 (by rintro _ ⟨Y, m, rfl⟩; exact m) (s1_ad nt cm so ρ tf.1 (fun e m => LinearMap.ker_eq_bot.1 (ker_combination_eq_bot_of_linearIndependent ind) (funext fun x => by
    show kbC φ (bc _ *ᵥ x) = kbC φ (matrixBaseChangeAlgHom 1 *ᵥ x)
    simp [hρ, show X.κ e = 1 from m])) ((K.restrictScalars ℚ_[p]).comap matrixBaseChangeAlgHom.toLinearMap) (fun e Y m x s v k => by
      show kbC φ (matrixBaseChangeAlgHom _ *ᵥ x) v = 0
      simp only [map_mul]
      simp only [← mulVec_mulVec, eb, hρ]
      exact m _ (by rw [hρ]; exact hS _ _ s) _ (s1_st so _ k)) (ρ b⁻¹) (fun q x s v k => by
      show kbC φ (matrixBaseChangeAlgHom _ *ᵥ x) v = 0
      simp only [map_mul, map_sub]
      simp only [map_sub, sub_mulVec, ← mulVec_mulVec, eb, hρ]
      have u := s1_st so (X.j q) (hb _ (O.inv_mem q.2))
      have := s _ u _ (s1_st so b k)
      simp [(X.inn 1 _).2.1, mul_assoc] at this ⊢
      rw [this, sub_self]) a⁻¹ (G.inv_mem ha)) (bc (ρ a⁻¹) *ᵥ x) (by rw [hρ]; exact hS _ _ hf) _ (s1_st so a⁻¹ hv)
  simp only [map_sub, sub_mulVec, mulVec_sub, ← mulVec_mulVec, hρ, hT, inv_inv] at this
  simp [Function.comp_def] at this ⊢
  exact this
end ProPGrothendieck.IR
