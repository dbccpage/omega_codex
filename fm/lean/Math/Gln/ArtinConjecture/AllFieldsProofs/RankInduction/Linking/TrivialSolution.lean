import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.Linking.Coordinates
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.TwoBlockLinking
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.RankInduction₂ ArtinAllFields.Gal ArtinSoluble ArtinSoluble.CA Filter IsLocalRing Ideal.Quotient
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] {D : Setting p} {n : ℕ}

theorem isSol_zero {m : ℕ} (S : D.K.Lev) {B : Type} [CommRing B] : IsSol S (Sol.of (fun _ : SCo D.K m => (0 : B))) := by
  have e1 : ElementCoordinate.of (fun _ : ElementCoordinate m => (0 : B)) = 1 := El.ext (by ext i k; simp [ElementCoordinate.of]) (by ext j; simp [ElementCoordinate.of])
  have hx : (Sol.of (fun _ : SCo D.K m => (0 : B))).x = fun _ => 1 := funext fun _ => e1
  have hc : (Sol.of (fun _ : SCo D.K m => (0 : B))).c = fun _ _ => 1 := funext fun _ => funext fun _ => e1
  have hj : (Sol.of (fun _ : SCo D.K m => (0 : B))).j = fun _ => 1 := funext fun _ => e1
  have hδ : (Sol.of (fun _ : SCo D.K m => (0 : B))).δ = fun _ _ _ => 1 := by
    funext v g i; simp [Sol.of, Loc.of, Par.of]
  have hη : (Sol.of (fun _ : SCo D.K m => (0 : B))).η = fun _ _ => 0 := rfl
  refine ⟨⟨fun v i => ?_, fun v => ?_, fun v g _ => ?_⟩, ?_, fun g _ => ?_, fun v => ?_, fun v _ => ?_, fun v g => ?_⟩
  · rw [hδ]; exact ⟨fun _ _ => (mul_one 1).symm, IsCont.const _, fun _ _ => rfl⟩
  · rw [hc]; exact ⟨rfl, fun _ _ => (groupMul_one _ 1).symm, fun _ => IsCont.const _⟩
  · rw [hc]; exact ⟨by simp, fun j => a_one _ j⟩
  · rw [hx]; exact ⟨rfl, fun _ _ => (groupMul_one _ 1).symm, fun _ => IsCont.const _⟩
  · rw [hx]
  · rw [hx, hη]; simp [orderPolyShift]
  · rw [hη]; rfl
  · rw [hx, hj, hc]

theorem const_mem_twists {S : D.K.Lev} {X : Finset D.K.Prime} {r : 𝒰 O D.K 0} (hr : r ∈ twists O D S X) : Ser.const O r = 0 := by
  have : IsLocalHom (Ser.const O (σ := SCo D.K 0)) :=
    (Ser.isLocalHom_iff _).2 fun i => by rw [SerAux.const_X]; exact zero_mem _
  have hf : (fun i => Ser.const O (Ser.X O i)) = fun _ : SCo D.K 0 => (0 : O) := funext fun i => SerAux.const_X i
  have e1 : ElementCoordinate.of (fun _ : ElementCoordinate 0 => (0 : O)) = 1 := El.ext (by ext i k; simp [ElementCoordinate.of]) (by ext j; simp [ElementCoordinate.of])
  simp only [twists, Ser.cut, Submodule.mem_iInf] at hr
  have := hr O inferInstance inferInstance inferInstance (Ser.const O) inferInstance (by
    rw [hf]
    refine ⟨isSol_zero S, rfl, fun v g => by simp [Sol.of, Loc.of, Par.of], fun v g => e1, fun v _ g _ => e1⟩)
  exact this

theorem triv_inQ_of_mem_twists {S : D.K.Lev} {X : Finset D.K.Prime} {r : 𝒰 O D.K 0} (hr : r ∈ twists O D S X) :
    triv O D (n := n) (inQ O D n r) = 0 := by
  have e : (triv O D (n := n)).comp (inQ O D n) = (Algebra.ofId O _).comp (Ser.const O) :=
    Ser.hom_ext _ _ fun a => by rw [AlgHom.comp_apply, inQ_X, triv_inr, AlgHom.comp_apply, SerAux.const_X, map_zero]
  rw [← AlgHom.comp_apply, e, AlgHom.comp_apply, const_mem_twists hr, map_zero]


abbrev xr (g : D.K.G) : 𝒰 O D.K 0 := Ser.X O (SCo.x g (ElementCoordinate.y 0 0))

omit [IsScal p O] in
theorem mem_twists {S : D.K.Lev} {X : Finset D.K.Prime} {r : 𝒰 O D.K 0}
    (h : ∀ (B : Type) [CommRing B] [Algebra O B] [IsCNL B] (f : 𝒰 O D.K 0 →ₐ[O] B) [IsLocalHom f],
      IsSol S (Sol.of fun i => f (Ser.X O i)) → (Sol.of fun i => f (Ser.X O i)).w = 0 →
      (∀ v g, (Sol.of fun i => f (Ser.X O i)).δ v g 0 = 1) → (∀ v g, (Sol.of fun i => f (Ser.X O i)).c v g = 1) →
      (∀ v ∈ X, ∀ g ∈ Dec v, (Sol.of fun i => f (Ser.X O i)).x g = 1) → f r = 0) :
    r ∈ twists O D S X := by
  simp only [twists, Ser.cut, Submodule.mem_iInf]
  intro B _ _ _ f _ hΦ
  exact h B f hΦ.1 hΦ.2.1 hΦ.2.2.1 hΦ.2.2.2.1 hΦ.2.2.2.2

theorem of_x_y {B : Type} [CommRing B] (a : SCo D.K 0 → B) (g : D.K.G) :
    ((Sol.of a).x g).y 0 0 = 1 + a (SCo.x g (ElementCoordinate.y 0 0)) := by
  simp [Sol.of, ElementCoordinate.of]

theorem unit_one_add {B : Type} [CommRing B] [IsLocalRing B] {x : B} (hx : x ∈ maximalIdeal B) : IsUnit (1 + x) := by
  by_contra hn
  exact (maximalIdeal.isMaximal B).ne_top ((Ideal.eq_top_iff_one _).2 (by
    simpa using sub_mem ((mem_maximalIdeal _).2 hn) hx))

theorem omul_rank_one_apply {B : Type} [CommRing B] (t : Fin 0 → B) (y y' : Mat 0 B) : triangularAlgebraMul t y y' 0 0 = y 0 0 * y' 0 0 := by
  simp [orderMul_apply, cst]

omit [IsScal p O] in
theorem trivialSolution_mul_mem (S : D.K.Lev) (X : Finset D.K.Prime) (g h : D.K.G) :
    xr (O := O) (g * h) - xr g - xr h - xr g * xr h ∈ twists O D S X := mem_twists fun B _ _ _ f _ hs _ _ _ _ => by
  have e := congrArg (fun x : El 0 B => x.y 0 0) (hs.rep.mul g h)
  simp only [groupMul_y_eq_algebraMul, omul_rank_one_apply, of_x_y] at e
  simp only [map_sub, map_mul]
  linear_combination e

omit [IsScal p O] in
theorem trivialSolution_inertia_mem (S : D.K.Lev) (X : Finset D.K.Prime) {g : D.K.G} (hg : g ∈ inertiaOff D.K.G S.set) :
    xr (O := O) g ∈ twists O D S X := mem_twists fun B _ _ _ f _ hs _ _ _ _ => by
  have e := congrArg (fun x : El 0 B => x.y 0 0) (hs.unr g hg)
  simp only [of_x_y, El.one_y, Matrix.one_apply_eq] at e
  linear_combination e

omit [IsScal p O] in
theorem trivialSolution_decomposition_mem (S : D.K.Lev) (X : Finset D.K.Prime) {v : D.K.Prime} (hv : v ∈ X) {g : D.K.G} (hg : g ∈ Dec v) :
    xr (O := O) g ∈ twists O D S X := mem_twists fun B _ _ _ f _ _ _ _ _ hx => by
  have e := congrArg (fun x : El 0 B => x.y 0 0) (hx v hv g hg)
  simp only [of_x_y, El.one_y, Matrix.one_apply_eq] at e
  linear_combination e

theorem trivialSolution_wild_mem (S : D.K.Lev) (X : Finset D.K.Prime) {v : D.K.Prime} (hv : Wild v) {g : D.K.G} (hg : g ∈ Dec v) :
    xr (O := O) g ∈ twists O D S X := mem_twists fun B _ _ _ f _ hs _ _ hc _ => by
  have e := congrArg (fun x : El 0 B => x.y 0 0) (hs.frame ⟨v, hv⟩ ⟨g, hg⟩)
  rw [hc] at e
  simp only [groupMul_y_eq_algebraMul, omul_rank_one_apply, El.one_y, Matrix.one_apply_eq, mul_one, of_x_y] at e
  have hu : IsUnit (((Sol.of fun i => f (Ser.X O i)).j ⟨v, hv⟩).y 0 0) := by
    simp only [Sol.of, ElementCoordinate.of, Matrix.add_apply, Matrix.one_apply_eq, Matrix.of_apply]
    exact unit_one_add (map_max f _)
  have := hu.mul_right_cancel (e.trans (one_mul _).symm)
  linear_combination this

theorem p_mem_max {B : Type} [CommRing B] [Algebra O B] [IsLocalRing B] (f : 𝒰 O D.K 0 →ₐ[O] B) [IsLocalHom f] :
    (p : B) ∈ maximalIdeal B := by
  have h : (p : 𝒰 O D.K 0) ∈ maximalIdeal _ := Ser.mem_max_iff.2 (by rw [map_natCast]; exact IsScal.p_mem)
  rw [← map_natCast f]
  exact (mem_maximalIdeal _).2 fun hu => (mem_maximalIdeal _).1 h (isUnit_of_map_unit f _ hu)

theorem one_add_pow_sub_mem {B : Type} [CommRing B] {J : Ideal B} (hp : (p : B) ∈ J) {x : B} (hx : x ∈ J) (k : ℕ) :
    (1 + x) ^ p ^ k - 1 ∈ J ^ (k + 1) := by
  induction k with
  | zero => simpa using hx
  | succ k ih =>
    obtain ⟨r, hr⟩ := exists_add_pow_prime_eq (Fact.out : p.Prime) (1 : B) ((1 + x) ^ p ^ k - 1)
    have hy : 1 + ((1 + x) ^ p ^ k - 1) = (1 + x) ^ p ^ k := by ring
    rw [hy, ← pow_mul, ← pow_succ, one_pow] at hr
    have e : (1 + x) ^ p ^ (k + 1) - 1 = ((1 + x) ^ p ^ k - 1) ^ (p - 1) * ((1 + x) ^ p ^ k - 1) +
        (p : B) * ((1 + x) ^ p ^ k - 1) * r := by
      rw [pow_sub_one_mul (Fact.out : p.Prime).ne_zero]
      linear_combination hr
    rw [e]
    have hJ1 : (1 + x) ^ p ^ k - 1 ∈ J := Ideal.pow_le_self (Nat.succ_ne_zero k) ih
    refine add_mem ?_ ?_
    · rw [pow_succ']
      exact Ideal.mul_mem_mul (Ideal.pow_mem_of_mem J hJ1 _ (Nat.sub_pos_of_lt (Fact.out : p.Prime).one_lt)) ih
    · rw [pow_succ']
      exact Ideal.mul_mem_right _ _ (Ideal.mul_mem_mul hp ih)

theorem trivialSolution_clKer_mem (S : D.K.Lev) (X : Finset D.K.Prime) {g : D.K.G} (hg : g ∈ clKer D.K.G S.set) :
    xr (O := O) g ∈ twists O D S X := mem_twists fun B _ _ _ f _ hs _ _ _ _ => by
  set χ : D.K.G → B := fun a => ((Sol.of fun i => f (Ser.X O i)).x a).y 0 0 with hχ
  have hχ1 : χ 1 = 1 := by simp only [hχ, hs.rep.one, El.one_y, Matrix.one_apply_eq]
  have hχm : ∀ a b, χ (a * b) = χ a * χ b := fun a b => by
    have e := congrArg (fun x : El 0 B => x.y 0 0) (hs.rep.mul a b)
    simpa only [groupMul_y_eq_algebraMul, omul_rank_one_apply] using e
  set J := Ring.jacobson B with hJ
  have hJm : J = maximalIdeal B := IsLocalRing.ringJacobson_eq_maximalIdeal B
  have hχJ : ∀ a, χ a - 1 ∈ J := fun a => by
    rw [hJm]; simp only [hχ, of_x_y, add_sub_cancel_left]; exact map_max f _
  have hpJ : (p : B) ∈ J := hJm ▸ p_mem_max f
  let χu : D.K.G →* Bˣ :=
    { toFun := fun a => ⟨χ a, χ a⁻¹, by rw [← hχm, mul_inv_cancel, hχ1], by rw [← hχm, inv_mul_cancel, hχ1]⟩
      map_one' := Units.ext hχ1
      map_mul' := fun a b => Units.ext (hχm a b) }
  obtain ⟨N, fg, -, c⟩ := hs.rep.cont (ElementCoordinate.y 0 0)
  have key : ∀ m : ℕ, χ g - 1 ∈ J ^ m := fun m => by
    let U : Subgroup D.K.G :=
      { carrier := {a | χ a - 1 ∈ J ^ m}
        mul_mem' := fun {a b} ha hb => by
          simp only [Set.mem_ofPred_eq, hχm] at ha hb ⊢
          have : χ a * χ b - 1 = (χ a - 1) * (χ b - 1) + (χ a - 1) + (χ b - 1) := by ring
          rw [this]
          exact add_mem (add_mem (Ideal.mul_mem_left _ _ hb) ha) hb
        one_mem' := by simp [hχ1]
        inv_mem' := fun {a} ha => by
          simp only [Set.mem_ofPred_eq] at ha ⊢
          have : χ a⁻¹ - 1 = -(χ a⁻¹ * (χ a - 1)) := by
            have h1 : χ a⁻¹ * χ a = 1 := by rw [← hχm, inv_mul_cancel, hχ1]
            linear_combination h1
          rw [this]
          exact neg_mem (Ideal.mul_mem_left _ _ ha) }
    refine Subgroup.mem_sInf.1 hg U ⟨?_, ?_, ⟨m, fun a => ?_⟩, fun w hw a ha => ?_⟩
    · refine Subgroup.isOpen_of_mem_nhds U (g := 1) ?_
      filter_upwards [c m 1] with a ha
      have e1 : (ElementCoordinate.y 0 0 : ElementCoordinate 0).val ((Sol.of fun i => f (Ser.X O i)).x a) = χ a - 1 := by
        simp [ElementCoordinate.val, hχ]
      have e2 : (ElementCoordinate.y 0 0 : ElementCoordinate 0).val ((Sol.of fun i => f (Ser.X O i)).x 1) = 0 := by
        simp [ElementCoordinate.val, hs.rep.one]
      rw [e1, e2, sub_zero] at ha
      exact Submodule.smul_le.2 (fun r hr x _ => Ideal.mul_mem_right x _ hr) ha
    · refine (Abelianization.commutator_subset_ker χu).trans fun a ha => ?_
      have : χ a = 1 := congrArg Units.val ha
      simp [U, this]
    · show χ (a ^ p ^ m) - 1 ∈ J ^ m
      have hpow : ∀ k : ℕ, χ (a ^ k) = χ a ^ k := fun k => by
        induction k with
        | zero => simp [hχ1]
        | succ k ih => rw [pow_succ, hχm, ih, pow_succ]
      rw [hpow, show χ a = 1 + (χ a - 1) by ring]
      exact Ideal.pow_le_pow_right (Nat.le_succ m) (one_add_pow_sub_mem hpJ (hχJ a) m)
    · have e := hs.unr a ⟨w, hw, ha⟩
      show χ a - 1 ∈ J ^ m
      simp [hχ, e]
  have h0 : χ g - 1 = 0 := IsCont.krull (N := (⊤ : Submodule B B)) Module.Finite.fg_top fun m => by
    have := Submodule.smul_mem_smul (key m) (Submodule.mem_top (x := (1 : B)))
    rw [smul_eq_mul (χ g - 1), mul_one] at this
    exact this
  have e : χ g = 1 + f (xr g) := of_x_y _ g
  linear_combination h0 - e


omit [IsScal p O] in
theorem xδ_mem (S : D.K.Lev) (X : Finset D.K.Prime) (v : WildPrime D.K) (g : Dec v.1) :
    Ser.X O (SCo.loc (LCo.par (PCo.δ v g 0))) ∈ twists O D S X := mem_twists fun B _ _ _ f _ _ _ hδ _ _ => by
  have e := hδ v g
  simp only [Sol.of, Loc.of, Par.of] at e
  linear_combination e

omit [IsScal p O] in
theorem X_local_entry_mem_twists (S : D.K.Lev) (X : Finset D.K.Prime) (v : WildPrime D.K) (g : Dec v.1) :
    Ser.X O (SCo.loc (LCo.c v g (ElementCoordinate.y 0 0))) ∈ twists O D S X := mem_twists fun B _ _ _ f _ _ _ _ hc _ => by
  have e := congrArg (fun x : El 0 B => x.y 0 0) (hc v g)
  simp only [Sol.of, Loc.of, ElementCoordinate.of, Matrix.add_apply, Matrix.one_apply_eq, Matrix.of_apply, El.one_y] at e
  linear_combination e

end ArtinAllFieldsProofs.TwoBlockLinking
