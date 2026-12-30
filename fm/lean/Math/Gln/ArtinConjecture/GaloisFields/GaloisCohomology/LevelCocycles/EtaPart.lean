import Gln.ArtinConjecture.GaloisFields.GaloisCohomology.LevelCocycles.SignTwist

set_option autoImplicit false

open scoped Classical Matrix
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing ArtinGalois.Loc ArtinGalois.Lift ArtinGalois.Newton Filter
noncomputable section
namespace ArtinGaloisProofs.LevelCocycleSignTwist
set_option linter.unusedSectionVars false

variable {p : ℕ} [Fact p.Prime] {E : Cf p} {A : Type} [CommRing A] [IsLocalRing A] [Algebra E A]

theorem lam_ex (hres : ∀ a : A, ∃ e : E, a - algebraMap E A e ∈ IsLocalRing.maximalIdeal A) {η : A} (h0 : η ≠ 0)
    (hη : ∀ m ∈ IsLocalRing.maximalIdeal A, η * m = 0) :
    ∃ lam : A →ₗ[E] E, (∀ e : E, lam (η * algebraMap E A e) = e) ∧
      ∀ a, η * a = η * algebraMap E A (lam (η * a)) := by
  let b := Module.Basis.ofVectorSpace E A
  obtain ⟨i, hi⟩ : ∃ i, b.repr η i ≠ 0 := by
    by_contra h
    push Not at h
    exact h0 (b.repr.map_eq_zero_iff.1 (Finsupp.ext h))
  let lam : A →ₗ[E] E := (b.repr η i)⁻¹ • b.coord i
  have h1 : ∀ e : E, lam (η * algebraMap E A e) = e := fun e => by
    rw [mul_comm, ← Algebra.smul_def, map_smul]
    simp [lam, inv_mul_cancel₀ hi]
  refine ⟨lam, h1, fun a => ?_⟩
  obtain ⟨e, he⟩ := hres a
  have h := hη _ he
  rw [mul_sub, sub_eq_zero] at h
  rw [h, h1]

def em (η : A) (z : Matrix (Fin p) (Fin p) E) : Matrix (Fin p) (Fin p) A :=
  z.map fun x => η * algebraMap E A x

variable {η : A}

theorem em_eq (z : Matrix (Fin p) (Fin p) E) : em η z = η • z.map (algebraMap E A) := rfl

theorem em_add (z z' : Matrix (Fin p) (Fin p) E) : em η (z + z') = em η z + em η z' := by
  ext i j; simp [em, mul_add]

theorem em_eps (u : ℤˣ) (z : Matrix (Fin p) (Fin p) E) : em η (eps u z) = eps u (em η z) := by
  rw [em_eq, em_eq, eps_smul, eps_map]

theorem em_mul (sq : η * η = 0) (z z' : Matrix (Fin p) (Fin p) E) : em η z * em η z' = 0 := by
  simp [em_eq, smul_smul, sq]

theorem th_em (sq : η * η = 0) {z : Matrix (Fin p) (Fin p) E} {W : GL (Fin p) A} (hW : W.val = 1 + em η z) (u : ℤˣ) :
    (th u W).val = 1 + em η (eps u z) := by
  have hinv : W⁻¹.val = 1 - em η z := by
    apply Units.inv_eq_of_mul_eq_one_right
    rw [hW, add_mul, one_mul, mul_sub, mul_one, em_mul sq]
    abel
  rw [em_eps]
  unfold th eps
  split_ifs
  · exact hW
  · show (W⁻¹.valᵀ : Matrix _ _ A) = _
    rw [hinv]
    simp [sub_eq_add_neg]

theorem em_sandwich (hη : ∀ m ∈ IsLocalRing.maximalIdeal A, η * m = 0) {M : Matrix (Fin p) (Fin p) A}
    {o : Matrix (Fin p) (Fin p) E} (h : ∀ a b, M a b - algebraMap E A (o a b) ∈ IsLocalRing.maximalIdeal A)
    (z : Matrix (Fin p) (Fin p) E) : em η z * M = em η (z * o) ∧ M * em η z = em η (o * z) := by
  have key : η • M = η • o.map (algebraMap E A) := by
    ext a b
    have := hη _ (h a b)
    rw [mul_sub, sub_eq_zero] at this
    simpa using this
  constructor
  · rw [em_eq, em_eq, Matrix.smul_mul, ← Matrix.mul_smul, key, Matrix.mul_smul, ← Matrix.map_mul]
  · rw [em_eq, em_eq, Matrix.mul_smul, ← Matrix.smul_mul, key, Matrix.smul_mul, ← Matrix.map_mul]

def Phi (δ : Qb) (X : GL (Fin p) A) (ρ : (ℕ → G) → GL (Fin p) A) (g : ℕ → G) : GL (Fin p) A :=
  X * ρ g * th (ultralimitQuadraticCharacter δ g) X⁻¹

def etaPartMatrix (lam : A →ₗ[E] E) (δ : Qb) (X : GL (Fin p) A) (ρ ρ' : (ℕ → G) → GL (Fin p) A) (g : ℕ → G) :
    Matrix (Fin p) (Fin p) E :=
  ((ρ' g * (Phi δ X ρ g)⁻¹).val - 1).map lam

theorem phi_hom {δ : Qb} {H : Subgroup (ℕ → G)} {ρ : (ℕ → G) → GL (Fin p) A} (hρ : IsTwistedGroupHom (ultralimitQuadraticCharacter δ) H ρ)
    (hc : ∀ a ∈ H, ∀ b ∈ H, ultralimitQuadraticCharacter δ (a * b) = ultralimitQuadraticCharacter δ a * ultralimitQuadraticCharacter δ b) (X : GL (Fin p) A) :
    IsTwistedGroupHom (ultralimitQuadraticCharacter δ) H (Phi δ X ρ) := by
  intro a ha b hb
  unfold Phi
  rw [hρ a ha b hb, hc a ha b hb, ArtinGaloisProofs.ObstructionCocycle.th_mul, ArtinGaloisProofs.ObstructionCocycle.th_mul, ArtinGaloisProofs.ObstructionCocycle.th_th]
  have h1 : th (ultralimitQuadraticCharacter δ a) (X⁻¹ : GL (Fin p) A) * th (ultralimitQuadraticCharacter δ a) X = 1 := by
    rw [← ArtinGaloisProofs.ObstructionCocycle.th_mul, inv_mul_cancel, ArtinGaloisProofs.ObstructionCocycle.th_one]
  simp only [mul_assoc]
  rw [← mul_assoc (th (ultralimitQuadraticCharacter δ a) X⁻¹) (th (ultralimitQuadraticCharacter δ a) X), h1, one_mul]

variable {lam : A →ₗ[E] E} {δ : Qb} {X : GL (Fin p) A} {ρ ρ' : (ℕ → G) → GL (Fin p) A}

theorem z_spec (hlam : ∀ a, η * a = η * algebraMap E A (lam (η * a))) {g : ℕ → G}
    (h : ∀ a b, (ρ' g).val a b - (Phi δ X ρ g).val a b ∈ Ideal.span {η}) :
    (ρ' g * (Phi δ X ρ g)⁻¹).val = 1 + em η (etaPartMatrix lam δ X ρ ρ' g) := by
  have h1 : ((ρ' g).val - (Phi δ X ρ g).val) * (Phi δ X ρ g)⁻¹.val = (ρ' g * (Phi δ X ρ g)⁻¹).val - 1 := by
    rw [sub_mul, Units.mul_inv, Units.val_mul]
  rw [← sub_eq_iff_eq_add']
  ext a b
  obtain ⟨t, ht⟩ := Ideal.mem_span_singleton'.1 (show ((ρ' g * (Phi δ X ρ g)⁻¹).val - 1) a b ∈ Ideal.span {η} by
    rw [← h1, Matrix.mul_apply]
    exact sum_mem fun c _ => Ideal.mul_mem_right _ _ (h a c))
  simp only [em, etaPartMatrix, Matrix.map_apply]
  rw [← ht, mul_comm t, hlam t]
  congr 2
  rw [← hlam t]

theorem z_eq (h1 : ∀ e : E, lam (η * algebraMap E A e) = e) {g : ℕ → G} {z : Matrix (Fin p) (Fin p) E}
    (h : (ρ' g).val = (1 + em η z) * (Phi δ X ρ g).val) : etaPartMatrix lam δ X ρ ρ' g = z := by
  have e : (ρ' g * (Phi δ X ρ g)⁻¹).val = 1 + em η z := by
    rw [Units.val_mul, h, mul_assoc, Units.mul_inv, mul_one]
  ext a b
  simp [etaPartMatrix, e, em, h1]

theorem zfun_mul_cocycle (h1 : ∀ e : E, lam (η * algebraMap E A e) = e) (hlam : ∀ a, η * a = η * algebraMap E A (lam (η * a)))
    (hη : ∀ m ∈ IsLocalRing.maximalIdeal A, η * m = 0) (ηm : η ∈ IsLocalRing.maximalIdeal A) {H : Subgroup (ℕ → G)}
    (hρ : IsTwistedGroupHom (ultralimitQuadraticCharacter δ) H ρ) (hρ' : IsTwistedGroupHom (ultralimitQuadraticCharacter δ) H ρ')
    (hc : ∀ a ∈ H, ∀ b ∈ H, ultralimitQuadraticCharacter δ (a * b) = ultralimitQuadraticCharacter δ a * ultralimitQuadraticCharacter δ b)
    (hM : ∀ g ∈ H, ∀ a b, (ρ' g).val a b - (Phi δ X ρ g).val a b ∈ Ideal.span {η})
    {g h : ℕ → G} (hg : g ∈ H) (hh : h ∈ H) {o : Matrix (Fin p) (Fin p) E}
    (ho : ∀ a b, (ρ' g).val a b - algebraMap E A (o a b) ∈ IsLocalRing.maximalIdeal A) :
    etaPartMatrix lam δ X ρ ρ' (g * h) * o = etaPartMatrix lam δ X ρ ρ' g * o + o * eps (ultralimitQuadraticCharacter δ g) (etaPartMatrix lam δ X ρ ρ' h) := by
  have sq : η * η = 0 := hη η ηm
  have hphi : ∀ a b, (Phi δ X ρ g).val a b - algebraMap E A (o a b) ∈ IsLocalRing.maximalIdeal A := fun a b => by
    have := Ideal.span_le.2 (Set.singleton_subset_iff.2 ηm) (hM g hg a b)
    have := sub_mem (ho a b) this
    simpa using this
  set u := ultralimitQuadraticCharacter δ g with hu
  set P := Phi δ X ρ g with hP
  set W := ρ' h * (Phi δ X ρ h)⁻¹ with hW
  have key : ρ' (g * h) * (Phi δ X ρ (g * h))⁻¹ * P = ρ' g * P⁻¹ * P * th u W := by
    rw [hρ' g hg h hh, phi_hom hρ hc X g hg h hh, hW, ArtinGaloisProofs.ObstructionCocycle.th_mul,
      show th u (Phi δ X ρ h)⁻¹ = (th u (Phi δ X ρ h))⁻¹ from eq_inv_of_mul_eq_one_left (by
        rw [← ArtinGaloisProofs.ObstructionCocycle.th_mul, inv_mul_cancel, ArtinGaloisProofs.ObstructionCocycle.th_one]), ← hu, ← hP]
    group
  have kv := congrArg (fun x : GL (Fin p) A => x.val) key
  simp only [Units.val_mul] at kv
  rw [← Units.val_mul (ρ' (g * h)), z_spec hlam (hM _ (mul_mem hg hh)), ← Units.val_mul (ρ' g),
    z_spec hlam (hM g hg), th_em sq (z_spec hlam (hM h hh))] at kv
  set a := em η (etaPartMatrix lam δ X ρ ρ' (g * h)) with ha
  set b := em η (etaPartMatrix lam δ X ρ ρ' g) with hb
  set c := em η (eps u (etaPartMatrix lam δ X ρ ρ' h)) with hc'
  have e1 : b * P.val * c = 0 := by
    rw [hb, hc', (em_sandwich hη hphi _).1, em_mul sq]
  have e2 : a * P.val = b * P.val + P.val * c := by
    have e3 : (1 + b) * P.val * (1 + c) = P.val + (b * P.val + P.val * c) + b * P.val * c := by
      noncomm_ring
    rw [add_mul, one_mul, e3, e1, add_zero] at kv
    exact add_left_cancel kv
  rw [ha, hb, hc', (em_sandwich hη hphi _).1, (em_sandwich hη hphi _).1, (em_sandwich hη hphi _).2, ← em_add] at e2
  ext i j
  have := congrArg (fun M : Matrix (Fin p) (Fin p) A => lam (M i j)) e2
  simp only [em, Matrix.map_apply, Matrix.add_apply, ← mul_add, ← map_add, h1] at this
  simpa using congrArg Subtype.val this

section uniform
variable {C C' : CompleteNoetherianLocalAlgebra E} {f : C.R →+* A} {f' : C'.R →+* A} {ρ₀ : (ℕ → G) → GL (Fin p) C.R}
  {ρ₀' : (ℕ → G) → GL (Fin p) C'.R}

theorem z_unif (fd : FiniteDimensional ℚ_[p] E) (lam : A →ₗ[E] E) (δ : Qb) (X : GL (Fin p) A)
    (hf : ∀ o : OE E, f (algebraMap (OE E) C.R o) = algebraMap E A (oE E o))
    (hf' : ∀ o : OE E, f' (algebraMap (OE E) C'.R o) = algebraMap E A (oE E o))
    (hfin : Module.Finite (OE E) (C.R ⧸ RingHom.ker f)) (hfin' : Module.Finite (OE E) (C'.R ⧸ RingHom.ker f'))
    (H : Subgroup (ℕ → G)) (hm : ∀ g ∈ H, ρ g = Matrix.GeneralLinearGroup.map f (ρ₀ g))
    (hm' : ∀ g ∈ H, ρ' g = Matrix.GeneralLinearGroup.map f' (ρ₀' g)) :
    ∃ B : ℝ, (∀ g ∈ H, ∀ a b, ‖((etaPartMatrix lam δ X ρ ρ' g a b : E) : Ql p)‖ ≤ B) ∧
      ∀ k : ℕ, ∃ j : ℕ, ∀ g ∈ H, ∀ h ∈ H,
        ArtinGaloisProofs.ObstructionCocycle.mp (Ideal.Quotient.mk (Ring.jacobson C.R ^ (j + 1))) (ρ₀ g) =
          ArtinGaloisProofs.ObstructionCocycle.mp (Ideal.Quotient.mk (Ring.jacobson C.R ^ (j + 1))) (ρ₀ h) →
        ArtinGaloisProofs.ObstructionCocycle.mp (Ideal.Quotient.mk (Ring.jacobson C'.R ^ (j + 1))) (ρ₀' g) =
          ArtinGaloisProofs.ObstructionCocycle.mp (Ideal.Quotient.mk (Ring.jacobson C'.R ^ (j + 1))) (ρ₀' h) →
        ultralimitQuadraticCharacter δ g = ultralimitQuadraticCharacter δ h →
        ∀ a b, ‖((etaPartMatrix lam δ X ρ ρ' g a b - etaPartMatrix lam δ X ρ ρ' h a b : E) : Ql p)‖ ≤ ‖(p : Ql p)‖ ^ k * B := by
  let wt : ℤˣ × Fin p × Fin p × Fin p × Fin p → A := fun q =>
    (th q.1 X).val q.2.1 q.2.2.1 * X⁻¹.val q.2.2.2.1 q.2.2.2.2
  choose Bw hBw using fun q => bound f f' hf hf' hfin hfin' lam (wt q)
  have ent : ∀ g ∈ H, ∀ a b, etaPartMatrix lam δ X ρ ρ' g a b =
      ∑ e, ∑ d, ∑ c, lam (wt (ultralimitQuadraticCharacter δ g, c, d, e, b) * (f' ((ρ₀' g).val a c) * f ((ρ₀ g)⁻¹.val d e))) -
        lam ((1 : Matrix (Fin p) (Fin p) A) a b) := by
    intro g hg a b
    have hinv : (Phi δ X ρ g)⁻¹ = th (ultralimitQuadraticCharacter δ g) X * (Matrix.GeneralLinearGroup.map f (ρ₀ g)⁻¹ * X⁻¹) := by
      have h1 : (th (ultralimitQuadraticCharacter δ g) X⁻¹)⁻¹ = th (ultralimitQuadraticCharacter δ g) X := inv_eq_of_mul_eq_one_right (by
        rw [← ArtinGaloisProofs.ObstructionCocycle.th_mul, inv_mul_cancel, ArtinGaloisProofs.ObstructionCocycle.th_one])
      rw [Phi, mul_inv_rev, mul_inv_rev, h1, hm g hg, map_inv]
    rw [etaPartMatrix, hinv, hm' g hg]
    simp only [Matrix.map_apply, Matrix.sub_apply, map_sub, Units.val_mul, ← mul_assoc]
    congr 1
    simp only [Matrix.mul_apply, Finset.sum_mul, map_sum]
    refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun c _ => ?_
    congr 1
    show f' ((ρ₀' g).val a c) * _ * f ((ρ₀ g)⁻¹.val d e) * _ = _
    simp only [wt]
    ring
  let B : ℝ := (∑ q, |Bw q|) * (2 * p ^ 3) + ∑ a : Fin p, ∑ b : Fin p, ‖((lam ((1 : Matrix (Fin p) (Fin p) A) a b) : E) : Ql p)‖
  have hq : ∀ q x y, ‖((lam (wt q * (f' x * f y)) : E) : Ql p)‖ ≤ ∑ q, |Bw q| := fun q x y =>
    ((hBw q x y).trans (le_abs_self _)).trans
      (Finset.single_le_sum (f := fun q => |Bw q|) (fun _ _ => abs_nonneg _) (Finset.mem_univ q))
  refine ⟨B, fun g hg a b => ?_, fun k => ?_⟩
  · rw [ent g hg a b]
    push_cast
    refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
    · refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun e _ => (norm_sum_le _ _).trans
        (Finset.sum_le_sum fun d _ => (norm_sum_le _ _).trans (Finset.sum_le_sum fun c _ => hq _ _ _))).trans ?_)
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have : 0 ≤ (∑ q, |Bw q|) * (p : ℝ) ^ 3 := by positivity
      linarith
    · exact (Finset.single_le_sum (f := fun b => ‖((lam ((1 : Matrix (Fin p) (Fin p) A) a b) : E) : Ql p)‖)
        (fun _ _ => norm_nonneg _) (Finset.mem_univ b)).trans
        (Finset.single_le_sum (f := fun a => ∑ b, ‖((lam ((1 : Matrix (Fin p) (Fin p) A) a b) : E) : Ql p)‖)
        (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) (Finset.mem_univ a))
  obtain ⟨j₁, hj₁⟩ := small fd C f hf hfin k
  obtain ⟨j₂, hj₂⟩ := small fd C' f' hf' hfin' k
  refine ⟨j₁ + j₂, fun g hg h hh e e' eu a b => ?_⟩
  have ei : ArtinGaloisProofs.ObstructionCocycle.mp (Ideal.Quotient.mk (Ring.jacobson C.R ^ (j₁ + j₂ + 1))) (ρ₀ g)⁻¹ =
      ArtinGaloisProofs.ObstructionCocycle.mp (Ideal.Quotient.mk (Ring.jacobson C.R ^ (j₁ + j₂ + 1))) (ρ₀ h)⁻¹ := by
    rw [map_inv, map_inv, e]
  have d1 := (ArtinGaloisProofs.ObstructionCocycle.mp_iff _ _ _).1 ei
  have d2 := (ArtinGaloisProofs.ObstructionCocycle.mp_iff _ _ _).1 e'
  have step : ∀ q c d e, ‖((lam (wt q * (f' ((ρ₀' g).val a c) * f ((ρ₀ g)⁻¹.val d e))) -
      lam (wt q * (f' ((ρ₀' h).val a c) * f ((ρ₀ h)⁻¹.val d e))) : E) : Ql p)‖ ≤
      ‖(p : Ql p)‖ ^ k * (2 * ∑ q, |Bw q|) := by
    intro q c d e
    obtain ⟨x, hx⟩ := hj₁ _ (by omega) _ (d1 d e)
    obtain ⟨y, hy⟩ := hj₂ _ (by omega) _ (d2 a c)
    rw [map_sub, sub_eq_iff_eq_add] at hx hy
    have e3 : lam (wt q * (f' ((ρ₀' g).val a c) * f ((ρ₀ g)⁻¹.val d e))) -
        lam (wt q * (f' ((ρ₀' h).val a c) * f ((ρ₀ h)⁻¹.val d e))) =
        ((p : E) ^ k) • (lam (wt q * (f' y * f ((ρ₀ g)⁻¹.val d e))) + lam (wt q * (f' ((ρ₀' h).val a c) * f x))) := by
      rw [← map_sub, ← map_add, ← map_smul, Algebra.smul_def, map_pow, map_natCast, hy, hx]
      congr 1
      ring
    rw [e3, smul_eq_mul]
    push_cast
    rw [norm_mul, norm_pow]
    refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans ?_) (by positivity)
    exact (add_le_add (hq q y _) (hq q _ x)).trans (two_mul _).ge
  rw [ent g hg a b, ent h hh a b, ← eu, sub_sub_sub_cancel_right]
  simp only [← Finset.sum_sub_distrib]
  push_cast
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun e _ => (norm_sum_le _ _).trans
    (Finset.sum_le_sum fun d _ => (norm_sum_le _ _).trans (Finset.sum_le_sum fun c _ => by
      simpa using step (ultralimitQuadraticCharacter δ g, c, d, e, b) c d e))).trans ?_)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have h0 : 0 ≤ ∑ a : Fin p, ∑ b : Fin p, ‖((lam ((1 : Matrix (Fin p) (Fin p) A) a b) : E) : Ql p)‖ := by positivity
  have h2 : 0 ≤ ‖(p : Ql p)‖ ^ k := by positivity
  calc _ = ‖(p : Ql p)‖ ^ k * ((∑ q, |Bw q|) * (2 * (p : ℝ) ^ 3)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right h0) h2

end uniform

end ArtinGaloisProofs.LevelCocycleSignTwist
