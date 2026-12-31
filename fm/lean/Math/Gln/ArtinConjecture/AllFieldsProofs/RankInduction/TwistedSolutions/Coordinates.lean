import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.Linking.Defs
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.RankOneTwistCoordinates
open ArtinAllFieldsProofs.TwoBlockLinking ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.RankInduction₂ ArtinAllFields.Gal ArtinSoluble ArtinSoluble.CA Polynomial IsLocalRing Ideal.Quotient

section
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {m : ℕ} {R R' : Type} [CommRing R] [CommRing R']

theorem poly_coeff (η : Fin (m + 1) → R) (i : Fin (m + 1)) : (poly η).coeff i.1 = η i := by
  simp only [poly, finsetSum_coeff, coeff_C_mul_X_pow]
  rw [Finset.sum_eq_single i (fun b _ hb => if_neg fun h => hb (Fin.ext h).symm) (by simp)]
  simp

theorem coordOf_val (g : El m R) : ElementCoordinate.of (fun a => a.val g) = g :=
  El.ext (by ext i k; simp [ElementCoordinate.of, ElementCoordinate.val]) (by ext j; simp [ElementCoordinate.of, ElementCoordinate.val])

theorem sol_of_co (P : Sol F m R) : Sol.of P.co = P := by
  obtain ⟨⟨⟨w, δ⟩, t, c⟩, x, η, j⟩ := P
  simp only [Sol.of, Sol.co, Loc.of, Loc.co, Par.of, Par.co, coordOf_val, add_sub_cancel]

theorem sol_ext_co {P Q : Sol F m R} (h : ∀ a, P.co a = Q.co a) : P = Q := by
  rw [← sol_of_co P, ← sol_of_co Q, funext h]

theorem coordOf_zero : ElementCoordinate.of (fun _ : ElementCoordinate m => (0 : R)) = 1 :=
  El.ext (by ext i k; simp [ElementCoordinate.of]) (by ext j; simp [ElementCoordinate.of])

theorem scale_by_one (g : El m R) : scale₃ 1 g = g := El.ext (one_smul _ _) (funext fun j => by simp [scale₃])

theorem scale_map₂ {H : Type} [FunLike H R R'] [RingHomClass H R R'] (f : H) (c : R) (g : El m R) : (scale₃ c g).map f = scale₃ (f c) (g.map f) :=
  El.ext (by ext i k; simp [scale₃]) (funext fun j => by simp [scale₃])

theorem inverse_map {H : Type} [FunLike H R R'] [RingHomClass H R R'] (f : H) [IsLocalHom f] (x : R) : f (Ring.inverse x) = Ring.inverse (f x) := by
  by_cases h : IsUnit x
  · obtain ⟨u, rfl⟩ := h
    have e : f ↑u = ↑(Units.map (f : R →* R') u) := rfl
    rw [Ring.inverse_unit, e, Ring.inverse_unit, ← map_inv]
    rfl
  · rw [Ring.inverse_non_unit x h, Ring.inverse_non_unit _ (fun h' => h (isUnit_of_map_unit f x h')), map_zero]

theorem twChartBy_map (f : R →+* R') (a b : R) (η : Fin (m + 1) → R) (i : Fin (m + 1)) :
    f (twChartBy a b η i) = twChartBy (f a) (f b) (f ∘ η) i := by
  simp only [twChartBy, ← coeff_map, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_add, Polynomial.map_one,
    map_C, Polynomial.map_comp, map_X, poly, Polynomial.map_sum, Function.comp_apply, Polynomial.map_pow]

theorem twChartBy_one (η : Fin (m + 1) → R) : twChartBy 1 1 η = η := by
  funext i
  simp only [twChartBy, map_one, one_mul]
  rw [show (X + 1 - 1 : R[X]) = X by ring, comp_X, add_sub_cancel_left, poly_coeff]

theorem map_twBy {H : Type} [FunLike H R R'] [RingHomClass H R R'] (f : H) [IsLocalHom f] (P : Sol F m R) (Q : Sol F 0 R) :
    (twBy P Q).map f = twBy (P.map f) (Q.map f) := by
  obtain ⟨⟨⟨w, δ⟩, t, c⟩, x, η, j⟩ := P
  simp only [twBy, Sol.map, Loc.map, Par.map, scale_map₂, map_mul, El.map_y, Matrix.map_apply]
  congr
  funext v i
  have := twChartBy_map (f : R →+* R') (Ring.inverse ((Q.x (frob v.1)).y 0 0)) ((Q.x (tau v.1)).y 0 0) (η v) i
  simp only [RingHom.coe_coe] at this
  simp only [Function.comp_apply, this, inverse_map]

theorem twBy_zero (P : Sol F m R) : twBy P (Sol.of fun _ => 0) = P := by
  obtain ⟨⟨⟨w, δ⟩, t, c⟩, x, η, j⟩ := P
  simp only [twBy, Sol.of, Loc.of, Par.of, coordOf_zero, El.one_y, Matrix.one_apply_eq, scale_by_one, add_zero, one_mul,
    Ring.inverse_one, twChartBy_one]
end

theorem max_map {B B' : Type} [CommRing B] [CommRing B'] [IsLocalRing B] [IsLocalRing B'] (f : B →+* B') [IsLocalHom f] {x : B}
    (h : x ∈ maximalIdeal B) : f x ∈ maximalIdeal B' :=
  (mem_maximalIdeal _).2 fun hu => (mem_maximalIdeal _).1 h (isUnit_of_map_unit f _ hu)

variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] {D : Setting p} {n : ℕ}
theorem map_max [IsCNL O] {σ B : Type} [CommRing B] [Algebra O B] [IsLocalRing B] (f : Ser O σ →ₐ[O] B) [IsLocalHom f] (a : σ) :
    f (Ser.X O a) ∈ maximalIdeal B :=
  (mem_maximalIdeal _).2 fun hu => (mem_maximalIdeal _).1 (Ser.X_mem a) (isUnit_of_map_unit f _ hu)

theorem inS_X (a : SCo D.K n) : inS O D (Ser.X O a) = Ser.X O (Sum.inl a) := by
  unfold inS; exact Ser.ev_X (fun _ => Ser.X_mem _) a
theorem inQ_X (a : SCo D.K 0) : inQ O D n (Ser.X O a) = Ser.X O (Sum.inr a) := by
  unfold inQ; exact Ser.ev_X (fun _ => Ser.X_mem _) a
theorem inL_X (C : Cut n) (a : LCo D.K n) : inL O D C (Ser.X O a) = Ser.X O (Sum.inl a) := by
  unfold inL; exact Ser.ev_X (fun _ => Ser.X_mem _) a
theorem inA_X (C : Cut n) (a : SCo D.K C.k) : inA O D C (Ser.X O a) = Ser.X O (Sum.inr (Sum.inl a)) := by
  unfold inA; exact Ser.ev_X (fun _ => Ser.X_mem _) a
theorem inB_X (C : Cut n) (a : SCo D.K C.k') : inB O D C (Ser.X O a) = Ser.X O (Sum.inr (Sum.inr a)) := by
  unfold inB; exact Ser.ev_X (fun _ => Ser.X_mem _) a
theorem triv_mem : ∀ i, (Sum.elim (Ser.X O) 0 : SCo D.K n ⊕ SCo D.K 0 → 𝒰 O D.K n) i ∈ maximalIdeal _ := by
  rintro (a | a)
  · exact Ser.X_mem a
  · exact zero_mem _
theorem triv_inl (a : SCo D.K n) : triv O D (Ser.X O (Sum.inl a)) = Ser.X O a := by
  unfold triv; exact Ser.ev_X triv_mem (Sum.inl a)
theorem triv_inr (a : SCo D.K 0) : triv O D (n := n) (Ser.X O (Sum.inr a)) = 0 := by
  unfold triv; exact Ser.ev_X triv_mem (Sum.inr a)
theorem triv_comp_inS_eq_id : (triv O D).comp (inS O D) = AlgHom.id O (𝒰 O D.K n) :=
  Ser.hom_ext _ _ fun a => by rw [AlgHom.comp_apply, inS_X, triv_inl, AlgHom.id_apply]
@[simp] theorem mk_triv_inS (𝔭 : Ideal (𝒰 O D.K n)) (x : 𝒰 O D.K n) :
    ((mkₐ O 𝔭).comp (triv O D)) (inS O D x) = mkₐ O 𝔭 x := by
  rw [AlgHom.comp_apply, ← AlgHom.comp_apply (triv O D), triv_comp_inS_eq_id, AlgHom.id_apply]

section
variable (C : Cut n)
theorem Φ_mem : ∀ i, (Sum.elim (fun a => inS O D (toLoc O D.K n (Ser.X O a)))
    (Sum.elim (fun a => inS O D (C.constituentSubMap O D.K (Ser.X O a))) fun a => otherTw O D C (Ser.X O a)) i) ∈ maximalIdeal (Tgt O D n) := by
  rintro (a | a | a)
  · exact map_max ((inS O D).comp (toLoc O D.K n)) a
  · exact map_max ((inS O D).comp (C.constituentSubMap O D.K)) a
  · exact map_max (otherTw O D C) a
theorem Φ_X (i) : Φ O D C (Ser.X O i) = Sum.elim (fun a => inS O D (toLoc O D.K n (Ser.X O a)))
    (Sum.elim (fun a => inS O D (C.constituentSubMap O D.K (Ser.X O a))) fun a => otherTw O D C (Ser.X O a)) i := by
  unfold Φ; exact Ser.ev_X (Φ_mem C) i
theorem phi_comp_inL_eq : (Φ O D C).comp (inL O D C) = (inS O D).comp (toLoc O D.K n) :=
  Ser.hom_ext _ _ fun a => by rw [AlgHom.comp_apply, inL_X, Φ_X]; rfl
theorem phi_comp_inA_eq : (Φ O D C).comp (inA O D C) = (inS O D).comp (C.constituentSubMap O D.K) :=
  Ser.hom_ext _ _ fun a => by rw [AlgHom.comp_apply, inA_X, Φ_X]; rfl
theorem phi_comp_inB_eq : (Φ O D C).comp (inB O D C) = otherTw O D C :=
  Ser.hom_ext _ _ fun a => by rw [AlgHom.comp_apply, inB_X, Φ_X]; rfl
end

theorem local_triv (𝔭 : Ideal (𝒰 O D.K n)) [h : 𝔭.IsPrime] : IsLocalHom ((mkₐ O 𝔭).comp (triv O D)) :=
  haveI := Summands₂.mk_local (O := O) (D := D) h.ne_top
  Rep.local_comp _ _


variable (C : Cut n)

abbrev twSol : Sol D.K C.k' (Tgt O D n) :=
  twBy ((uS O D.K C.k').map ((inS O D).comp (C.other O D.K))) ((uS O D.K 0).map (inQ O D n))

theorem co_max_of {m : ℕ} {B : Type} [CommRing B] [IsLocalRing B] {P : Sol D.K m B} (h : ∀ a, P.co a ∈ maximalIdeal B) :
    P.map (residue B) = Sol.of fun _ => 0 := by
  rw [← sol_of_co (P.map (residue B))]
  congr 1; funext a
  rw [Rep.sol_co_map, (residue_eq_zero_iff _).2 (h a)]

theorem twBy_co_max {m : ℕ} {B : Type} [CommRing B] [IsLocalRing B] {P : Sol D.K m B} {Q : Sol D.K 0 B}
    (hP : ∀ a, P.co a ∈ maximalIdeal B) (hQ : ∀ a, Q.co a ∈ maximalIdeal B) (a) : (twBy P Q).co a ∈ maximalIdeal B := by
  rw [← residue_eq_zero_iff, ← Rep.sol_co_map, map_twBy, co_max_of hP, co_max_of hQ, twBy_zero, Rep.sol_co_of]

theorem twSol_max (a) : (twSol (O := O) (D := D) (n := n) C).co a ∈ maximalIdeal _ := by
  refine twBy_co_max (fun a => ?_) (fun a => ?_) a
  · rw [Rep.sol_co_map, Summands₂.universalSolution_coord_eq_X]; exact map_max _ a
  · rw [Rep.sol_co_map, Summands₂.universalSolution_coord_eq_X]; exact map_max _ a

theorem otherTw_X (a : SCo D.K C.k') : otherTw O D C (Ser.X O a) = (twSol (O := O) (D := D) (n := n) C).co a := by
  unfold otherTw Sol.hom; exact Ser.ev_X (twSol_max C) a

theorem triv_otherTw : (triv O D).comp (otherTw O D C) = C.other O D.K := by
  have hP : ((uS O D.K C.k').map ((inS O D).comp (C.other O D.K))).map (triv O D) = (uS O D.K C.k').map (C.other O D.K) :=
    sol_ext_co fun a => by
      rw [Rep.sol_co_map, Rep.sol_co_map, Rep.sol_co_map, ← AlgHom.comp_apply (triv O D), ← AlgHom.comp_assoc, triv_comp_inS_eq_id,
        AlgHom.id_comp]
  have hQ : ((uS O D.K 0).map (inQ O D n)).map (triv O D) = Sol.of fun _ => 0 := by
    rw [← sol_of_co (Sol.map _ _)]
    congr 1; funext a
    rw [Rep.sol_co_map, Rep.sol_co_map, Summands₂.universalSolution_coord_eq_X, inQ_X, triv_inr]
  refine Ser.hom_ext _ _ fun a => ?_
  rw [AlgHom.comp_apply, otherTw_X, ← Rep.sol_co_map, twSol, map_twBy, hP, hQ, twBy_zero, Rep.sol_co_map, Summands₂.universalSolution_coord_eq_X]

@[simp] theorem triv_otherTw_apply (x : 𝒰 O D.K C.k') : triv O D (otherTw O D C x) = C.other O D.K x :=
  DFunLike.congr_fun (triv_otherTw C) x
@[simp] theorem triv_inS_apply (x : 𝒰 O D.K n) : triv O D (inS O D x) = x := DFunLike.congr_fun triv_comp_inS_eq_id x
@[simp] theorem phi_apply_inA (x : 𝒰 O D.K C.k) : Φ O D C (inA O D C x) = inS O D (C.constituentSubMap O D.K x) := DFunLike.congr_fun (phi_comp_inA_eq C) x
@[simp] theorem phi_apply_inB (x : 𝒰 O D.K C.k') : Φ O D C (inB O D C x) = otherTw O D C x := DFunLike.congr_fun (phi_comp_inB_eq C) x
@[simp] theorem phi_apply_inL (x : 𝕃 O D.K n) : Φ O D C (inL O D C x) = inS O D (toLoc O D.K n x) := DFunLike.congr_fun (phi_comp_inL_eq C) x

end ArtinAllFieldsProofs.RankOneTwistCoordinates
