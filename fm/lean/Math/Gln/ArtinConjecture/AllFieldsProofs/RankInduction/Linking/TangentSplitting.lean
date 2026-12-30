import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.Linking.TrivialSolution
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
noncomputable section
namespace ArtinAllFieldsProofs.TwoBlockLinking
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.RankInduction₂ ArtinAllFields.Gal ArtinSoluble ArtinSoluble.CA Filter IsLocalRing Ideal.Quotient Polynomial TrivSqZeroExt

section Dn
variable {O A B : Type} [CommRing O] [CommRing A] [CommRing B] [Algebra O A] [Algebra O B]

def dnHom (f : A →ₐ[O] B) (d : A →ₗ[O] B) (hd : ∀ a b, d (a * b) = f a * d b + f b * d a) : A →+* DualNumber B where
  toFun x := inl (f x) + inr (d x)
  map_one' := by
    have h := hd 1 1
    rw [one_mul, map_one f] at h
    have h1 : d 1 = 0 := by linear_combination -h
    ext <;> simp [h1]
  map_mul' x y := by ext <;> simp [hd] <;> ring
  map_zero' := by ext <;> simp
  map_add' x y := by ext <;> simp

@[simp] theorem dnHom_fst (f : A →ₐ[O] B) (d : A →ₗ[O] B) (hd) (x : A) : (dnHom f d hd x).fst = f x := by simp [dnHom]
@[simp] theorem dnHom_snd (f : A →ₐ[O] B) (d : A →ₗ[O] B) (hd) (x : A) : (dnHom f d hd x).snd = d x := by simp [dnHom]

theorem dnHom_local (f : A →ₐ[O] B) [IsLocalHom f] (d : A →ₗ[O] B) (hd) : IsLocalHom (dnHom f d hd) :=
  ⟨fun x hx => isUnit_of_map_unit f x (by simpa using isUnit_iff_isUnit_fst.1 hx)⟩
end Dn

section Poly
variable {B : Type} [CommRing B] {m : ℕ}

theorem comp_X_add_sq {R : Type} [CommRing R] (P y : R[X]) (hy : y ^ 2 = 0) : P.comp (X + y) = P + derivative P * y := by
  have h := eval_add_of_sq_eq_zero (P.map C) X y hy
  rw [← eval₂_eq_eval_map, ← eval₂_eq_eval_map, derivative_map, ← eval₂_eq_eval_map, eval₂_C_X, eval₂_C_X] at h
  rw [comp]; exact h

theorem dn_twChartBy (α β : B) (η₀ η₁ : Fin (m + 1) → B) (i : Fin (m + 1)) :
    (twChartBy (Ring.inverse (inl 1 + inr α : DualNumber B)) (inl 1 + inr β) (fun j => inl (η₀ j) + inr (η₁ j)) i).snd =
      η₁ i + (C β * (1 + poly η₀) - C α * ((1 + X) * derivative (poly η₀))).coeff i := by
  set ι : B →+* DualNumber B := inlHom B B with hι
  set e : DualNumber B := inr 1 with he
  have e2 : e * e = 0 := by simp [he]
  have hinr : ∀ b : B, (inr b : DualNumber B) = ι b * e := fun b => by
    rw [he, hι, inlHom_apply, inl_mul_inr, smul_eq_mul, mul_one]
  have h1 : (inl 1 + inr α : DualNumber B) * (1 - ι α * e) = 1 := by
    rw [hinr, inl_one]; linear_combination (-(ι α) * ι α) * e2
  have hu : IsUnit (inl 1 + inr α : DualNumber B) := ⟨⟨_, _, h1, by rw [mul_comm]; exact h1⟩, rfl⟩
  have hinv : Ring.inverse (inl 1 + inr α : DualNumber B) = 1 - ι α * e := by
    calc Ring.inverse (inl 1 + inr α : DualNumber B) = Ring.inverse (inl 1 + inr α : DualNumber B) * ((inl 1 + inr α) * (1 - ι α * e)) := by
          rw [h1, mul_one]
      _ = 1 - ι α * e := by rw [← mul_assoc, Ring.inverse_mul_cancel _ hu, one_mul]
  have hpoly : poly (fun j => inl (η₀ j) + inr (η₁ j)) = (poly η₀).map ι + C e * (poly η₁).map ι := by
    simp only [poly, Polynomial.map_sum, Polynomial.map_mul, map_C, Polynomial.map_pow, map_X, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hinr, C_add, C_mul]; simp only [hι, inlHom_apply]; ring
  set P0 := (poly η₀).map ι
  set P1 := (poly η₁).map ι
  set y : (DualNumber B)[X] := -(C (ι α) * C e) * (X + 1) with hy
  have hEE : C e * C e = (0 : (DualNumber B)[X]) := by rw [← C_mul, e2, C_0]
  have hy2 : y ^ 2 = 0 := by rw [hy]; linear_combination (C (ι α) ^ 2 * (X + 1) ^ 2) * hEE
  have hq : C (1 - ι α * e) * (X + 1) - 1 = X + y := by rw [hy, C_sub, C_1, C_mul]; ring
  have key : C (inl 1 + inr β) * (1 + (P0 + C e * P1).comp (C (1 - ι α * e) * (X + 1) - 1)) - 1 =
      P0 + C e * (P1 + C (ι β) * (1 + P0) - C (ι α) * ((1 + X) * derivative P0)) := by
    rw [hq, add_comp, mul_comp, C_comp, comp_X_add_sq P0 y hy2, comp_X_add_sq P1 y hy2, hinr, inl_one, C_add, C_1, C_mul, hy]
    linear_combination (-(derivative P1) * C (ι α) * (X + 1) - C (ι β) * derivative P0 * C (ι α) * (X + 1) + C (ι β) * P1 -
      C e * C (ι β) * derivative P1 * C (ι α) * (X + 1)) * hEE
  simp only [twChartBy, hinv, hpoly]
  rw [key]
  have hW : P1 + C (ι β) * (1 + P0) - C (ι α) * ((1 + X) * derivative P0) =
      (poly η₁ + C β * (1 + poly η₀) - C α * ((1 + X) * derivative (poly η₀))).map ι := by
    simp only [P0, P1, Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul, map_C, Polynomial.map_one, map_X, derivative_map]
  rw [hW, coeff_add, coeff_C_mul, coeff_map, coeff_map, poly_coeff]
  rw [show poly η₁ + C β * (1 + poly η₀) - C α * ((1 + X) * derivative (poly η₀)) =
    poly η₁ + (C β * (1 + poly η₀) - C α * ((1 + X) * derivative (poly η₀))) by ring, coeff_add, poly_coeff]
  simp [he, hι]
end Poly


variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] {D : Setting p} {n : ℕ}

theorem tan_split' (C : Cut n) (S : D.K.Lev) (X : Finset D.K.Prime) (𝔭 : Ideal (𝒰 O D.K n)) [h𝔭 : 𝔭.IsPrime]
    (d' : Tgt O D n →ₗ[O] 𝒰 O D.K n ⧸ 𝔭) (hd : d' ∈ Tan ((mkₐ O 𝔭).comp (triv O D)) (tgtIdeal O D C S X)) :
    ∃ ψ ∈ S.homs (𝒰 O D.K n ⧸ 𝔭), ∃ s : WildPrime D.K → 𝒰 O D.K n ⧸ 𝔭, (∀ v, Wild v ∨ v ∈ X → ∀ g ∈ Dec v, ψ g = 0) ∧
      let P := (uS O D.K C.k').map ((mkₐ O 𝔭).comp (C.other O _))
      (uS O D.K C.k').map (fun r => d' (inS O D (C.other O D.K r)) - d' (otherTw O D C r)) =
        { P.tw ψ with j := fun v => scalarTwistElement (s v) (P.j v) } := by
  classical
  have kQ : ∀ r ∈ twists O D S X, d' (inQ O D n r) = 0 := fun r hr =>
    hd.2 _ (Ideal.mem_sup_right (Ideal.mem_map_of_mem _ hr))
  have gQX : ∀ a, ((mkₐ O 𝔭).comp (triv O D)) (inQ O D n (Ser.X O a)) = 0 := fun a => by
    rw [AlgHom.comp_apply, inQ_X, triv_inr, map_zero]
  set ψ' : D.K.G → 𝒰 O D.K n ⧸ 𝔭 := fun a => d' (inQ O D n (xr a)) with hψ'
  set s' : WildPrime D.K → 𝒰 O D.K n ⧸ 𝔭 := fun v => d' (inQ O D n (Ser.X O (SCo.j v (ElementCoordinate.y 0 0)))) with hs'
  have hadd : ∀ a b, ψ' (a * b) = ψ' a + ψ' b := fun a b => by
    have h0 := kQ _ (trivialSolution_mul_mem S X a b)
    rw [map_sub, map_sub, map_sub, map_mul, map_sub, map_sub, map_sub, hd.1, gQX, gQX, zero_mul, zero_mul, add_zero] at h0
    simp only [hψ']
    linear_combination h0
  refine ⟨fun a => -ψ' a, ⟨fun a b => by simp only [hadd]; ring, fun a ha => by
    simp only [hψ', kQ _ (trivialSolution_clKer_mem S X ha), neg_zero]⟩, fun v => -s' v, fun v hv a ha => ?_, ?_⟩
  · rcases hv with hv | hv
    · simp only [hψ', kQ _ (trivialSolution_wild_mem S X hv ha), neg_zero]
    · simp only [hψ', kQ _ (trivialSolution_decomposition_mem S X hv ha), neg_zero]
  · intro P
    have := local_triv (O := O) (D := D) 𝔭
    set G := dnHom ((mkₐ O 𝔭).comp (triv O D)) d' hd.1 with hG
    have := dnHom_local ((mkₐ O 𝔭).comp (triv O D)) d' hd.1
    have hT : (uS O D.K C.k').map (⇑G ∘ ⇑(otherTw O D C)) =
        twBy ((uS O D.K C.k').map (⇑G ∘ ⇑((inS O D).comp (C.other O D.K)))) ((uS O D.K 0).map (⇑G ∘ ⇑(inQ O D n))) := by
      have e1 : (uS O D.K C.k').map (otherTw O D C) = twSol C := Sol.map_hom (twSol_max C)
      have e2 := congrArg (Sol.map G) e1
      rw [twSol, map_twBy] at e2
      exact e2
    have hF : (fun r => d' (inS O D (C.other O D.K r)) - d' (otherTw O D C r)) =
        fun r => (G (inS O D (C.other O D.K r))).snd - (G (otherTw O D C r)).snd := by
      funext r; simp only [hG, dnHom_snd]
    rw [hF]
    have hQx : ∀ a, (G (inQ O D n (((uS O D.K 0).x a).y 0 0))) = 1 + inr (ψ' a) := fun a => by
      have e : ((uS O D.K 0).x a).y 0 0 = 1 + xr a := by simp [uS, Sol.of, ElementCoordinate.of]
      ext
      · simp [e, hG, gQX]
      · simp [e, hG, hψ']
    have hQj : ∀ v, (G (inQ O D n (((uS O D.K 0).j v).y 0 0))) = 1 + inr (s' v) := fun v => by
      have e : ((uS O D.K 0).j v).y 0 0 = 1 + Ser.X O (SCo.j v (ElementCoordinate.y 0 0)) := by simp [uS, Sol.of, ElementCoordinate.of]
      ext
      · simp [e, hG, gQX]
      · simp [e, hG, hs']
    have hQδ : ∀ (v : WildPrime D.K) (g : Dec v.1), G (inQ O D n ((uS O D.K 0).δ v g 0)) = 1 := fun v g => by
      have e : (uS O D.K 0).δ v g 0 = 1 + Ser.X O (SCo.loc (LCo.par (PCo.δ v g 0))) := by simp [uS, Sol.of, Loc.of, Par.of]
      have h0 := kQ _ (xδ_mem S X v g)
      ext
      · simp [e, hG, gQX]
      · simp [e, hG, h0]
    have hQc : ∀ (v : WildPrime D.K) (g : Dec v.1), G (inQ O D n (((uS O D.K 0).c v g).y 0 0)) = 1 := fun v g => by
      have e : ((uS O D.K 0).c v g).y 0 0 = 1 + Ser.X O (SCo.loc (LCo.c v g (ElementCoordinate.y 0 0))) := by
        simp [uS, Sol.of, Loc.of, ElementCoordinate.of]
      have h0 := kQ _ (X_local_entry_mem_twists S X v g)
      ext
      · simp [e, hG, gQX]
      · simp [e, hG, h0]
    have hw0 : ∀ (v : WildPrime D.K) (g : Dec v.1), ψ' g = 0 := fun v g => kQ _ (trivialSolution_wild_mem S X v.2 g.2)
    have hpow : ∀ (a : 𝒰 O D.K n ⧸ 𝔭) (m : ℕ), ((1 : DualNumber (𝒰 O D.K n ⧸ 𝔭)) + inr a) ^ m = 1 + inr ((m : 𝒰 O D.K n ⧸ 𝔭) * a) := by
      intro a m
      induction m with
      | zero => ext <;> simp
      | succ m ih => rw [pow_succ, ih]; ext <;> simp <;> ring
    ext
    · have h2 := congrArg (fun U : Sol D.K C.k' (DualNumber (𝒰 O D.K n ⧸ 𝔭)) => U.w) hT
      simp only [Sol.map_toLoc, Loc.map_toPar, Par.map_w, Function.comp_apply, El.map_y, El.map_e, Matrix.map_apply, twBy, scale₃, Matrix.smul_apply, smul_eq_mul, hQx, hQj, hQc, hQδ, hpow, one_pow, one_mul] at h2
      simp only [Sol.map_toLoc, Loc.map_toPar, Par.map_w]
      rw [h2]
      simp only [P, Sol.tw, Par.tw, AlgHom.comp_apply, sub_self]
    · rename_i v g i
      have h2 := congrArg (fun U : Sol D.K C.k' (DualNumber (𝒰 O D.K n ⧸ 𝔭)) => U.δ v g i) hT
      simp only [Sol.map_toLoc, Loc.map_toPar, Par.map_δ, Function.comp_apply, El.map_y, El.map_e, Matrix.map_apply, twBy, scale₃, Matrix.smul_apply, smul_eq_mul, hQx, hQj, hQc, hQδ, hpow, one_pow, one_mul] at h2
      simp only [Sol.map_toLoc, Loc.map_toPar, Par.map_δ]
      rw [h2]
      simp only [P, Sol.tw, Par.tw, AlgHom.comp_apply, sub_self, hw0, neg_zero, zero_mul]
    · rename_i j
      have h2 := congrArg (fun U : Sol D.K C.k' (DualNumber (𝒰 O D.K n ⧸ 𝔭)) => U.t j) hT
      simp only [Sol.map_toLoc, Loc.map_t, Function.comp_apply, El.map_y, El.map_e, Matrix.map_apply, twBy, scale₃, Matrix.smul_apply, smul_eq_mul, hQx, hQj, hQc, hQδ, hpow, one_pow, one_mul] at h2
      simp only [Sol.map_toLoc, Loc.map_t, Function.comp_apply]
      rw [h2]
      simp only [P, Sol.tw, AlgHom.comp_apply, sub_self, Pi.zero_apply]
    · rename_i v g i k
      have h2 := congrArg (fun U : Sol D.K C.k' (DualNumber (𝒰 O D.K n ⧸ 𝔭)) => ((U.c v g).y i k)) hT
      simp only [Sol.map_toLoc, Loc.map_c, Function.comp_apply, El.map_y, El.map_e, Matrix.map_apply, twBy, scale₃, Matrix.smul_apply, smul_eq_mul, hQx, hQj, hQc, hQδ, hpow, one_pow, one_mul] at h2
      simp only [Sol.map_toLoc, Loc.map_c, El.map_y, Matrix.map_apply]
      rw [h2]
      simp only [P, Sol.tw, scalarTwistElement, AlgHom.comp_apply, sub_self, hw0, neg_zero, Matrix.smul_apply, smul_eq_mul, zero_mul]
    · rename_i v g j
      have h2 := congrArg (fun U : Sol D.K C.k' (DualNumber (𝒰 O D.K n ⧸ 𝔭)) => ((U.c v g).e j)) hT
      simp only [Sol.map_toLoc, Loc.map_c, Function.comp_apply, El.map_y, El.map_e, Matrix.map_apply, twBy, scale₃, Matrix.smul_apply, smul_eq_mul, hQx, hQj, hQc, hQδ, hpow, one_pow, one_mul] at h2
      simp only [Sol.map_toLoc, Loc.map_c, El.map_e, Function.comp_apply]
      rw [h2]
      simp only [P, Sol.tw, scalarTwistElement, AlgHom.comp_apply, sub_self, hw0, neg_zero, mul_zero, zero_mul]
    · rename_i a i k
      have h2 := congrArg (fun U : Sol D.K C.k' (DualNumber (𝒰 O D.K n ⧸ 𝔭)) => (U.x a).y i k) hT
      simp only [Sol.map_x, Function.comp_apply, El.map_y, El.map_e, Matrix.map_apply, twBy, scale₃, Matrix.smul_apply, smul_eq_mul, hQx, hQj, hQc, hQδ, hpow, one_pow, one_mul] at h2
      simp only [Sol.map_x, El.map_y, Matrix.map_apply]
      rw [h2]
      simp only [P, Sol.tw, scalarTwistElement, Sol.map_x, El.map_y, Matrix.map_apply, hG, dnHom_fst, dnHom_snd, mk_triv_inS, triv_inS_apply, AlgHom.comp_apply, snd_mul, snd_add, fst_add, snd_one, fst_one, snd_inr, fst_inr, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op, smul_eq_mul, Matrix.smul_apply]
      ring
    · rename_i a j
      have h2 := congrArg (fun U : Sol D.K C.k' (DualNumber (𝒰 O D.K n ⧸ 𝔭)) => (U.x a).e j) hT
      simp only [Sol.map_x, Function.comp_apply, El.map_y, El.map_e, Matrix.map_apply, twBy, scale₃, Matrix.smul_apply, smul_eq_mul, hQx, hQj, hQc, hQδ, hpow, one_pow, one_mul] at h2
      simp only [Sol.map_x, El.map_e, Function.comp_apply]
      rw [h2]
      simp only [P, Sol.tw, scalarTwistElement, Sol.map_x, El.map_e, Function.comp_apply, hG, dnHom_fst, dnHom_snd, mk_triv_inS, triv_inS_apply, AlgHom.comp_apply, snd_mul, snd_add, fst_add, snd_one, fst_one, snd_inr, fst_inr, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op, smul_eq_mul, Matrix.smul_apply]
      ring
    · rename_i v i
      have h2 := congrArg (fun U : Sol D.K C.k' (DualNumber (𝒰 O D.K n ⧸ 𝔭)) => U.η v i) hT
      simp only [Sol.map_η, Sol.map_x, Function.comp_apply, El.map_y, El.map_e, Matrix.map_apply, twBy, scale₃, Matrix.smul_apply, smul_eq_mul, hQx, hQj, hQc, hQδ, hpow, one_pow, one_mul] at h2
      generalize hf : (Sol.map (⇑G ∘ ⇑((inS O D).comp (C.other O D.K))) (uS O D.K C.k')).η v = f at h2
      have hf' : f = fun j => inl (f j).fst + inr (f j).snd := by funext j; exact (inl_fst_add_inr_snd_eq _).symm
      rw [hf', ← inl_one] at h2
      have h3 := congrArg TrivSqZeroExt.snd h2
      rw [dn_twChartBy] at h3
      have hfj : ∀ j, f j = G (inS O D (C.other O D.K ((uS O D.K C.k').η v j))) := fun j => by
        rw [← hf]; simp only [Sol.map_η, Function.comp_apply, AlgHom.comp_apply]
      simp only [Sol.map_η, Function.comp_apply]
      rw [h3]
      simp only [hfj, P, Sol.tw, twChart, Sol.map_η, Function.comp_apply, hG, dnHom_fst, dnHom_snd, mk_triv_inS, triv_inS_apply, AlgHom.comp_apply, snd_mul, snd_add, fst_add, snd_one, fst_one, snd_inr, fst_inr, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op, smul_eq_mul, Matrix.smul_apply, Polynomial.smul_eq_C_mul, C_neg, neg_mul,
        coeff_sub, coeff_neg]
      have hP : (Sol.map (⇑((mkₐ O 𝔭).comp (C.other O D.K))) (uS O D.K C.k')).η v =
          fun j => (mkₐ O 𝔭) (C.other O D.K ((uS O D.K C.k').η v j)) := rfl
      rw [hP]
      ring
    · rename_i v i k
      have h2 := congrArg (fun U : Sol D.K C.k' (DualNumber (𝒰 O D.K n ⧸ 𝔭)) => (U.j v).y i k) hT
      simp only [Sol.map_j, Function.comp_apply, El.map_y, El.map_e, Matrix.map_apply, twBy, scale₃, Matrix.smul_apply, smul_eq_mul, hQx, hQj, hQc, hQδ, hpow, one_pow, one_mul] at h2
      simp only [Sol.map_j, El.map_y, Matrix.map_apply]
      rw [h2]
      simp only [P, scalarTwistElement, Sol.map_j, El.map_y, Matrix.map_apply, hG, dnHom_fst, dnHom_snd, mk_triv_inS, triv_inS_apply, AlgHom.comp_apply, snd_mul, snd_add, fst_add, snd_one, fst_one, snd_inr, fst_inr, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op, smul_eq_mul, Matrix.smul_apply]
      ring
    · rename_i v j
      have h2 := congrArg (fun U : Sol D.K C.k' (DualNumber (𝒰 O D.K n ⧸ 𝔭)) => (U.j v).e j) hT
      simp only [Sol.map_j, Function.comp_apply, El.map_y, El.map_e, Matrix.map_apply, twBy, scale₃, Matrix.smul_apply, smul_eq_mul, hQx, hQj, hQc, hQδ, hpow, one_pow, one_mul] at h2
      simp only [Sol.map_j, El.map_e, Function.comp_apply]
      rw [h2]
      simp only [P, scalarTwistElement, Sol.map_j, El.map_e, Function.comp_apply, hG, dnHom_fst, dnHom_snd, mk_triv_inS, triv_inS_apply, AlgHom.comp_apply, snd_mul, snd_add, fst_add, snd_one, fst_one, snd_inr, fst_inr, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op, smul_eq_mul, Matrix.smul_apply]
      ring

end ArtinAllFieldsProofs.TwoBlockLinking
