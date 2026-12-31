import Gln.AbelianVarieties.MumfordTate.TateForms.AbelianVarieties.ThetaSystems.Defs

open Complex Matrix
open scoped NumberField

namespace MumfordTateTateForms

variable {n g : ℕ} {K : IntermediateField ℚ ℂ} {ι : Type} [Fintype ι] {X : GalRep K n}
  {Rel : (ℂ ≃+* ℂ) → ℕ → Matrix (Fin n) (Fin n) ℤ → Prop}

theorem Klein.extend (Θ : Klein K n g ι Rel) {K' : IntermediateField ℚ ℂ} (h : K ≤ K') :
    ∃ Θ' : Klein K' n g ι Rel, Θ'.θ = Θ.θ ∧ Θ'.o = Θ.o ∧ Θ'.P = Θ.P ∧ Θ'.η = Θ.η ∧
      (Θ.Jets → Θ'.Jets) := by
  let e : K → K' := fun x => ⟨(x : ℂ), h x.2⟩
  refine ⟨{
      o := Θ.o, θ := Θ.θ, an := Θ.an, P := Θ.P, η := Θ.η, onto := Θ.onto, E := Θ.E,
      unit := Θ.unit, leg := Θ.leg, per := Θ.per, riemannTheta₂ := ?riemannTheta₂, even := ?even, null := ?null,
      nz := Θ.nz, ne := Θ.ne, inj := Θ.inj, imm := Θ.imm, dep := Θ.dep, law := ?law },
    rfl, rfl, rfl, rfl, ?jets⟩
  case riemannTheta₂ =>
    intro i j
    obtain ⟨p, q, κ, hp, hq, hk⟩ := Θ.riemannTheta₂ i j
    exact ⟨p, q, fun r s t u => e (κ r s t u), hp, hq, hk⟩
  case even =>
    intro i
    obtain ⟨j, u, hu⟩ := Θ.even i
    exact ⟨j, e u, hu⟩
  case null =>
    intro i
    obtain ⟨Nu, hN⟩ := Θ.null i
    exact ⟨fun p => e (Nu p), hN⟩
  case law =>
    intro σ hσ N hN
    exact Θ.law σ (fun z hz => hσ z (h hz)) N hN
  case jets =>
    intro hJ
    unfold Klein.Jets at hJ ⊢
    obtain ⟨h1, h2⟩ := hJ
    refine ⟨fun k i j => ?_, fun k l => ?_⟩
    · obtain ⟨W, hW⟩ := h1 k i j
      exact ⟨fun p q => e (W p q), hW⟩
    · obtain ⟨H, hH⟩ := h2 k l
      exact ⟨fun p q => e (H p q), hH⟩

theorem Klein.linear (Θ : Klein K n g ι Rel) (V : Matrix (Fin g) (Fin g) ℂ) (hV : IsUnit V) :
    ∃ Θ' : Klein K n g ι Rel, (∀ i z, Θ'.θ i z = Θ.θ i (V *ᵥ z)) ∧ Θ'.o = Θ.o ∧
      V * Θ'.P = Θ.P := by
  have hd : IsUnit V.det := (Matrix.isUnit_iff_isUnit_det (A := V)).mp hV
  have hm1 : V * V⁻¹ = 1 := Matrix.mul_nonsing_inv V hd
  have hm2 : V⁻¹ * V = 1 := Matrix.nonsing_inv_mul V hd
  have hVV : ∀ w : Fin g → ℂ, V *ᵥ (V⁻¹ *ᵥ w) = w := fun w => by
    rw [mulVec_mulVec, hm1, one_mulVec]
  have hVV' : ∀ w : Fin g → ℂ, V⁻¹ *ᵥ (V *ᵥ w) = w := fun w => by
    rw [mulVec_mulVec, hm2, one_mulVec]
  have hdot2 : ∀ a w : Fin g → ℂ, (Vᵀ *ᵥ a) ⬝ᵥ w = a ⬝ᵥ (V *ᵥ w) := fun a w => by
    rw [mulVec_transpose, ← dotProduct_mulVec]
  let L : (Fin g → ℂ) →L[ℂ] (Fin g → ℂ) := LinearMap.toContinuousLinearMap (Matrix.mulVecLin V)
  have hL : ∀ z, L z = V *ᵥ z := fun z => by
    simp only [L, LinearMap.coe_toContinuousLinearMap', Matrix.mulVecLin_apply]
  have hθ : ∀ i, (fun z => Θ.θ i (V *ᵥ z)) = Θ.θ i ∘ L := fun i =>
    funext fun z => by rw [Function.comp_apply, hL]
  refine ⟨{
      o := Θ.o, θ := fun i z => Θ.θ i (V *ᵥ z), P := V⁻¹ * Θ.P, η := Vᵀ * Θ.η,
      E := Θ.E, unit := Θ.unit,
      an := ?an, onto := ?onto, leg := ?leg, per := ?per, riemannTheta₂ := ?riemannTheta₂, even := ?even,
      null := ?null, nz := ?nz, ne := ?ne, inj := ?inj, imm := ?imm, dep := ?dep, law := ?law },
    fun i z => rfl, rfl, by rw [← Matrix.mul_assoc, hm1, Matrix.one_mul]⟩
  case an =>
    intro i
    show AnalyticOnNhd ℂ (fun z => Θ.θ i (V *ᵥ z)) Set.univ
    rw [hθ i]
    intro z _
    exact (Θ.an i (L z) (Set.mem_univ _)).comp (L.analyticAt z)
  case onto =>
    intro z
    obtain ⟨x, hx⟩ := Θ.onto (V *ᵥ z)
    exact ⟨x, by rw [← mulVec_mulVec, hx, hVV']⟩
  case leg =>
    intro x y
    simp only [← mulVec_mulVec, hdot2, hVV]
    exact Θ.leg x y
  case per =>
    intro i l
    obtain ⟨ε, hε1, h8, hε⟩ := Θ.per i l
    refine ⟨ε, hε1, h8, fun z => ?_⟩
    simp only [← mulVec_mulVec, hdot2, mulVec_add, mulVec_smul, hVV]
    exact hε (V *ᵥ z)
  case riemannTheta₂ =>
    intro i j
    obtain ⟨p, q, κ, hp, hq, hk⟩ := Θ.riemannTheta₂ i j
    refine ⟨p, q, κ, ?_, ?_, fun z c a => ?_⟩
    · simp only [mulVec_zero]; exact hp
    · simp only [mulVec_zero]; exact hq
    · simp only [mulVec_add, mulVec_sub]; exact hk _ _ _
  case even =>
    intro i
    obtain ⟨j, u, hu⟩ := Θ.even i
    exact ⟨j, u, fun z => by simp only [mulVec_neg]; exact hu _⟩
  case null =>
    intro i
    obtain ⟨Nu, hN⟩ := Θ.null i
    exact ⟨Nu, fun z => by simp only [mulVec_add]; exact hN _⟩
  case nz =>
    intro z
    exact Θ.nz (V *ᵥ z)
  case ne =>
    obtain ⟨z, hz⟩ := Θ.ne
    exact ⟨V⁻¹ *ᵥ z, by simp only [hVV]; exact hz⟩
  case inj =>
    intro x y c hc
    apply Θ.inj x y c
    intro i
    have hi := hc i
    simp only [← mulVec_mulVec, hVV] at hi
    exact hi
  case imm =>
    intro z v c hc
    have key : ∀ i, fderiv ℂ (fun z => Θ.θ i (V *ᵥ z)) z v
        = fderiv ℂ (Θ.θ i) (V *ᵥ z) (V *ᵥ v) := by
      intro i
      rw [hθ i, fderiv_comp z ((Θ.an i _ (Set.mem_univ _)).differentiableAt) L.differentiableAt,
        L.fderiv]
      simp only [ContinuousLinearMap.coe_comp', Function.comp_apply, hL]
    have hv : V *ᵥ v = 0 := Θ.imm (V *ᵥ z) (V *ᵥ v) c (fun i => by
      have hi := hc i
      beta_reduce at hi
      rw [key i] at hi
      exact hi)
    rw [← hVV' v, hv, mulVec_zero]
  case dep =>
    intro t
    obtain ⟨P0, hP0, hz⟩ := Θ.dep t
    exact ⟨P0, hP0, fun z hz' => hz (V *ᵥ z) hz'⟩
  case law =>
    intro σ hσ N hN
    obtain ⟨U, hU, hl1, hl2⟩ := Θ.law σ hσ N hN
    refine ⟨U, hU, fun m i => ?_, hl2⟩
    simp only [← mulVec_mulVec, hdot2, hVV]
    exact hl1 m i

theorem Klein.quadratic (Θ : Klein K n g ι Rel) (Q : Matrix (Fin g) (Fin g) ℂ) (hQ : Q.IsSymm) :
    ∃ Θ' : Klein K n g ι Rel, (∀ i z, Θ'.θ i z = exp (z ⬝ᵥ Q *ᵥ z) * Θ.θ i z) ∧ Θ'.o = Θ.o ∧
      Θ'.P = Θ.P := by
  have hsym : ∀ a b : Fin g → ℂ, a ⬝ᵥ Q *ᵥ b = b ⬝ᵥ Q *ᵥ a := fun a b => by
    rw [dotProduct_mulVec, ← mulVec_transpose, hQ.eq, dotProduct_comm]
  have hQd : ∀ a b : Fin g → ℂ, (Q *ᵥ a) ⬝ᵥ b = a ⬝ᵥ Q *ᵥ b := fun a b => by
    rw [dotProduct_comm, hsym]
  have hη' : ∀ y, (Θ.η + (2 : ℂ) • (Q * Θ.P)) *ᵥ y = Θ.η *ᵥ y + (2 : ℂ) • (Q *ᵥ (Θ.P *ᵥ y)) :=
    fun y => by rw [add_mulVec, smul_mulVec, ← mulVec_mulVec]
  have hqpoly : (fun z : Fin g → ℂ => z ⬝ᵥ Q *ᵥ z) = fun z => ∑ a, z a * ∑ b, Q a b * z b := by
    funext z; simp only [dotProduct, mulVec]
  have hp : ∀ (a : Fin g) (z : Fin g → ℂ), AnalyticAt ℂ (fun z : Fin g → ℂ => z a) z :=
    fun a z => (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin g => ℂ) a).analyticAt z
  have hqa0 : ∀ z, AnalyticAt ℂ (fun z : Fin g → ℂ => z ⬝ᵥ Q *ᵥ z) z := by
    intro z
    rw [hqpoly]
    first
      | exact Finset.analyticAt_fun_sum _ fun a _ => (hp a z).fun_mul
          (Finset.analyticAt_fun_sum _ fun b _ => analyticAt_const.fun_mul (hp b z))
      | fun_prop (disch := exact hp _ _)
  have hqan : ∀ z, AnalyticAt ℂ (fun z : Fin g → ℂ => exp (z ⬝ᵥ Q *ᵥ z)) z :=
    fun z => (hqa0 z).cexp'
  have hq2 : ∀ z : Fin g → ℂ, exp ((z + z) ⬝ᵥ Q *ᵥ (z + z)) = exp (z ⬝ᵥ Q *ᵥ z) ^ 4 := by
    intro z
    rw [← Complex.exp_nat_mul]
    congr 1
    simp only [mulVec_add, add_dotProduct, dotProduct_add]
    push_cast
    ring
  have hlaw : ∀ (r : Fin n → ℂ) (i : ι),
      exp (-(1 / 2) * ((Θ.η + (2 : ℂ) • (Q * Θ.P)) *ᵥ r ⬝ᵥ Θ.P *ᵥ r)) *
        (exp (Θ.P *ᵥ r ⬝ᵥ Q *ᵥ Θ.P *ᵥ r) * Θ.θ i (Θ.P *ᵥ r)) =
      exp (-(1 / 2) * (Θ.η *ᵥ r ⬝ᵥ Θ.P *ᵥ r)) * Θ.θ i (Θ.P *ᵥ r) := by
    intro r i
    rw [← mul_assoc, ← exp_add, hη', add_dotProduct, smul_dotProduct, hQd, smul_eq_mul]
    congr 2
    ring
  refine ⟨{
      o := Θ.o, θ := fun i z => exp (z ⬝ᵥ Q *ᵥ z) * Θ.θ i z, P := Θ.P,
      η := Θ.η + (2 : ℂ) • (Q * Θ.P), E := Θ.E, unit := Θ.unit, onto := Θ.onto,
      an := ?an, leg := ?leg, per := ?per, riemannTheta₂ := ?riemannTheta₂, even := ?even,
      null := ?null, nz := ?nz, ne := ?ne, inj := ?inj, imm := ?imm, dep := ?dep, law := ?law },
    fun i z => rfl, rfl, rfl⟩
  case an =>
    intro i z _
    exact (hqan z).fun_mul (Θ.an i z (Set.mem_univ _))
  case leg =>
    intro x y
    rw [hη', hη']
    simp only [add_dotProduct, smul_dotProduct, smul_eq_mul, hQd]
    linear_combination Θ.leg x y + 2 * hsym (Θ.P *ᵥ y) (Θ.P *ᵥ x)
  case per =>
    intro i l
    obtain ⟨ε, hε1, h8, hε⟩ := Θ.per i l
    refine ⟨ε, hε1, h8, fun z => ?_⟩
    beta_reduce
    rw [hε z]
    have hE : exp ((z + Θ.P *ᵥ zc l) ⬝ᵥ Q *ᵥ (z + Θ.P *ᵥ zc l)) *
        exp (Θ.η *ᵥ zc l ⬝ᵥ (z + (1 / 2 : ℂ) • Θ.P *ᵥ zc l)) =
        exp ((Θ.η + (2 : ℂ) • (Q * Θ.P)) *ᵥ zc l ⬝ᵥ (z + (1 / 2 : ℂ) • Θ.P *ᵥ zc l)) *
        exp (z ⬝ᵥ Q *ᵥ z) := by
      rw [← exp_add, ← exp_add]
      congr 1
      simp only [hη', mulVec_add, mulVec_smul, add_dotProduct, dotProduct_add, smul_dotProduct,
        dotProduct_smul, smul_eq_mul]
      linear_combination hsym z (Θ.P *ᵥ zc l) - 2 * hQd (Θ.P *ᵥ zc l) z
        - hQd (Θ.P *ᵥ zc l) (Θ.P *ᵥ zc l)
    linear_combination ε * Θ.θ i z * hE
  case riemannTheta₂ =>
    intro i j
    obtain ⟨p, q, κ, hp0, hq0, hk⟩ := Θ.riemannTheta₂ i j
    refine ⟨p, q, κ, mul_ne_zero (exp_ne_zero _) hp0, mul_ne_zero (exp_ne_zero _) hq0,
      fun z c a => ?_⟩
    beta_reduce
    have hF : exp ((z + c) ⬝ᵥ Q *ᵥ (z + c)) * exp ((z - c) ⬝ᵥ Q *ᵥ (z - c)) *
        (exp (a ⬝ᵥ Q *ᵥ a) * exp (a ⬝ᵥ Q *ᵥ a)) =
        exp (z ⬝ᵥ Q *ᵥ z) * exp (z ⬝ᵥ Q *ᵥ z) *
        (exp ((a + c) ⬝ᵥ Q *ᵥ (a + c)) * exp ((a - c) ⬝ᵥ Q *ᵥ (a - c))) := by
      simp only [← exp_add]
      congr 1
      simp only [mulVec_add, mulVec_sub, add_dotProduct, dotProduct_add, sub_dotProduct,
        dotProduct_sub]
      ring
    calc _ = (exp ((z + c) ⬝ᵥ Q *ᵥ (z + c)) * exp ((z - c) ⬝ᵥ Q *ᵥ (z - c)) *
          (exp (a ⬝ᵥ Q *ᵥ a) * exp (a ⬝ᵥ Q *ᵥ a))) *
          (Θ.θ i (z + c) * Θ.θ j (z - c) * (Θ.θ p a * Θ.θ q a)) := by ring
      _ = _ := by
        rw [hF, hk z c a, Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun u _ => ?_
        ring
  case even =>
    intro i
    obtain ⟨j, u, hu⟩ := Θ.even i
    refine ⟨j, u, fun z => ?_⟩
    beta_reduce
    rw [hu z, mulVec_neg, neg_dotProduct, dotProduct_neg, neg_neg]
    ring
  case null =>
    intro i
    obtain ⟨Nu, hN⟩ := Θ.null i
    refine ⟨Nu, fun z => ?_⟩
    beta_reduce
    rw [mul_pow, hN z, hq2 z, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    ring
  case nz =>
    intro z
    obtain ⟨i, hi⟩ := Θ.nz z
    exact ⟨i, mul_ne_zero (exp_ne_zero _) hi⟩
  case ne =>
    obtain ⟨z, hz⟩ := Θ.ne
    exact ⟨z, mul_ne_zero (exp_ne_zero _) hz⟩
  case inj =>
    intro x y c hc
    apply Θ.inj x y (c * exp (Θ.P *ᵥ rc y ⬝ᵥ Q *ᵥ Θ.P *ᵥ rc y) /
      exp (Θ.P *ᵥ rc x ⬝ᵥ Q *ᵥ Θ.P *ᵥ rc x))
    intro i
    have hi := hc i
    beta_reduce at hi
    have hx := exp_ne_zero (Θ.P *ᵥ rc x ⬝ᵥ Q *ᵥ Θ.P *ᵥ rc x)
    rw [div_mul_eq_mul_div, eq_div_iff hx]
    linear_combination hi
  case imm =>
    intro z v c hc
    have hqa : DifferentiableAt ℂ (fun z : Fin g → ℂ => exp (z ⬝ᵥ Q *ᵥ z)) z :=
      (hqan z).differentiableAt
    have key : ∀ i, fderiv ℂ (fun z => exp (z ⬝ᵥ Q *ᵥ z) * Θ.θ i z) z v =
        exp (z ⬝ᵥ Q *ᵥ z) * fderiv ℂ (Θ.θ i) z v +
          Θ.θ i z * fderiv ℂ (fun z : Fin g → ℂ => exp (z ⬝ᵥ Q *ᵥ z)) z v := by
      intro i
      rw [fderiv_fun_mul hqa (Θ.an i z (Set.mem_univ _)).differentiableAt]
      simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
    have hx := exp_ne_zero (z ⬝ᵥ Q *ᵥ z)
    apply Θ.imm z v ((c * exp (z ⬝ᵥ Q *ᵥ z) -
      fderiv ℂ (fun z : Fin g → ℂ => exp (z ⬝ᵥ Q *ᵥ z)) z v) / exp (z ⬝ᵥ Q *ᵥ z))
    intro i
    have hi := hc i
    beta_reduce at hi
    rw [key i] at hi
    rw [div_mul_eq_mul_div, eq_div_iff hx]
    linear_combination hi
  case dep =>
    intro t
    obtain ⟨P0, hP0, hz⟩ := Θ.dep t
    refine ⟨P0, hP0, fun z hz' => ?_⟩
    beta_reduce at hz' ⊢
    have ho : Θ.θ Θ.o z ≠ 0 := right_ne_zero_of_mul hz'
    have hfun : (fun s => exp (z ⬝ᵥ Q *ᵥ z) * Θ.θ (t s) z / (exp (z ⬝ᵥ Q *ᵥ z) * Θ.θ Θ.o z))
        = fun s => Θ.θ (t s) z / Θ.θ Θ.o z := by
      funext s
      rw [mul_div_mul_left _ _ (exp_ne_zero _)]
    rw [hfun]
    exact hz z ho
  case law =>
    intro σ hσ N hN
    obtain ⟨U, hU, hl1, hl2⟩ := Θ.law σ hσ N hN
    refine ⟨U, hU, fun m i => ?_, hl2⟩
    beta_reduce
    rw [hlaw, hlaw]
    exact hl1 m i

end MumfordTateTateForms
