import Gln.ArtinConjecture.GaloisFields.GaloisCohomology.LevelCocycles.LevelFunctions

set_option autoImplicit false

open scoped Classical Matrix
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing ArtinGalois.Loc ArtinGalois.Lift ArtinGalois.Newton Filter
noncomputable section
namespace ArtinGaloisProofs.LevelCocycleSignTwist
set_option linter.unusedSectionVars false

variable {p : ℕ} [Fact p.Prime] {E : Cf p}

abbrev CoefficientMatrixModule (E : Cf p) (K : ℕ) : Type := Matrix (Fin p) (Fin p) (OE E ⧸ Ideal.span {(p : OE E) ^ K})

def qp (E : Cf p) (K : ℕ) (x : E) : OE E ⧸ Ideal.span {(p : OE E) ^ K} :=
  if h : ∃ o, oE E o = x then Ideal.Quotient.mk _ h.choose else 0

theorem qp_oE_eq_quotient_mk {K : ℕ} (o : OE E) : qp E K (oE E o) = Ideal.Quotient.mk _ o := by
  have h : ∃ o', oE E o' = oE E o := ⟨o, rfl⟩
  rw [qp, dif_pos h, integersToField_injective₄ h.choose_spec]

def pk (E : Cf p) (K M : ℕ) (z : Matrix (Fin p) (Fin p) E) : CoefficientMatrixModule E K := z.map fun x => qp E K ((p : E) ^ M * x)

theorem exists_int (x : E) (h : ‖((x : E) : Ql p)‖ ≤ 1) : ∃ o : OE E, oE E o = x := by
  refine ⟨⟨(x : Ql p), x.2, ?_⟩, Subtype.ext rfl⟩
  show ‖(x : Ql p)‖₊ ≤ 1
  exact_mod_cast h

theorem norm_p_lt : ‖(p : Ql p)‖ < 1 := by
  have h := norm_algebraMap' (Ql p) (p : ℚ_[p])
  rw [map_natCast] at h
  rw [h, Padic.norm_p]
  exact inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt)

theorem norm_p_pos : 0 < ‖(p : Ql p)‖ := norm_pos_iff.2 (LocalLiftingRing.l_ne (l := p))

theorem reductionClass_eq_of_norm_sub_le {K M k : ℕ} {z z' : Matrix (Fin p) (Fin p) E} {B : ℝ} (hM : ‖(p : Ql p)‖ ^ M * B ≤ 1)
    (hz : ∀ a b, ‖((z a b : E) : Ql p)‖ ≤ B) (hz' : ∀ a b, ‖((z' a b : E) : Ql p)‖ ≤ B)
    (hk : K ≤ k) (hd : ∀ a b, ‖((z a b - z' a b : E) : Ql p)‖ ≤ ‖(p : Ql p)‖ ^ k * B) :
    pk E K M z = pk E K M z' := by
  have hint : ∀ x : E, ‖(x : Ql p)‖ ≤ B → ∃ o, oE E o = (p : E) ^ M * x := fun x hx => exists_int _ (by
    push_cast
    rw [norm_mul, norm_pow]
    exact le_trans (mul_le_mul_of_nonneg_left hx (by positivity)) hM)
  ext a b
  obtain ⟨o, ho⟩ := hint _ (hz a b)
  obtain ⟨o', ho'⟩ := hint _ (hz' a b)
  show qp E K _ = qp E K _
  rw [← ho, ← ho', qp_oE_eq_quotient_mk, qp_oE_eq_quotient_mk, Ideal.Quotient.eq]
  refine mem_of_norm_le ?_
  rw [map_sub, ho, ho', ← mul_sub]
  push_cast
  rw [norm_mul, norm_pow]
  calc _ ≤ ‖(p : Ql p)‖ ^ M * (‖(p : Ql p)‖ ^ k * B) :=
        mul_le_mul_of_nonneg_left (by simpa using hd a b) (by positivity)
    _ = ‖(p : Ql p)‖ ^ k * (‖(p : Ql p)‖ ^ M * B) := by ring
    _ ≤ ‖(p : Ql p)‖ ^ k * 1 := mul_le_mul_of_nonneg_left hM (by positivity)
    _ ≤ _ := by rw [mul_one]; exact pow_le_pow_of_le_one (norm_nonneg _) norm_p_lt.le hk

theorem norm_sub_le_of_pk_eq {K M : ℕ} {z z' : Matrix (Fin p) (Fin p) E} {B : ℝ} (hM : ‖(p : Ql p)‖ ^ M * B ≤ 1)
    (hz : ∀ a b, ‖((z a b : E) : Ql p)‖ ≤ B) (hz' : ∀ a b, ‖((z' a b : E) : Ql p)‖ ≤ B)
    (h : pk E K M z = pk E K M z') (a b : Fin p) :
    ‖(p : Ql p)‖ ^ M * ‖((z a b : E) : Ql p) - ((z' a b : E) : Ql p)‖ ≤ ‖(p : Ql p)‖ ^ K := by
  have hint : ∀ x : E, ‖(x : Ql p)‖ ≤ B → ∃ o, oE E o = (p : E) ^ M * x := fun x hx => exists_int _ (by
    push_cast
    rw [norm_mul, norm_pow]
    exact le_trans (mul_le_mul_of_nonneg_left hx (by positivity)) hM)
  obtain ⟨o, ho⟩ := hint _ (hz a b)
  obtain ⟨o', ho'⟩ := hint _ (hz' a b)
  have e : qp E K ((p : E) ^ M * z a b) = qp E K ((p : E) ^ M * z' a b) := congrFun (congrFun h a) b
  rw [← ho, ← ho', qp_oE_eq_quotient_mk, qp_oE_eq_quotient_mk, Ideal.Quotient.eq] at e
  have := norm_le_of_mem e
  rw [map_sub, ho, ho', ← mul_sub] at this
  push_cast at this
  simpa [norm_mul, norm_pow] using this

def rb (r₀ : Rep p (OE E)) (K : ℕ) (c : G) : GL (Fin p) (OE E ⧸ Ideal.span {(p : OE E) ^ K}) :=
  ArtinGaloisProofs.ObstructionCocycle.mp (Ideal.Quotient.mk _) (r₀ c)

def act (δ : Qb) (F : Fld) (r₀ : Rep p (OE E)) (K : ℕ) (c : G) (x : CoefficientMatrixModule E K) : CoefficientMatrixModule E K :=
  if c ∈ Gal F then (rb r₀ K c).val * eps (chi δ c) x * (rb r₀ K c)⁻¹.val else x

variable {δ s : Qb} {F : Fld} {r₀ : Rep p (OE E)} {K : ℕ}

theorem act_add (g : G) (x y : CoefficientMatrixModule E K) : act δ F r₀ K g (x + y) = act δ F r₀ K g x + act δ F r₀ K g y := by
  unfold act; split_ifs
  · rw [eps_add, mul_add, add_mul]
  · rfl

theorem act_mul (ok : Ok δ s F) (h0 : IsTwistedGroupHom (chi δ) (Gal F) r₀) {g h : G} (hg : g ∈ Gal F) (hh : h ∈ Gal F)
    (x : CoefficientMatrixModule E K) : act δ F r₀ K (g * h) x = act δ F r₀ K g (act δ F r₀ K h x) := by
  rw [act, act, act, if_pos (mul_mem hg hh), if_pos hg, if_pos hh, eps_conj, eps_eps, ← ArtinGaloisProofs.ObstructionCocycle.chi_mul ok]
  have e : rb r₀ K (g * h) = rb r₀ K g * th (chi δ g) (rb r₀ K h) := ArtinGaloisProofs.ObstructionCocycle.push_hom _ h0 hg hh
  rw [e, mul_inv_rev, Units.val_mul, Units.val_mul]
  simp only [mul_assoc]

theorem act_one (h0 : IsTwistedGroupHom (chi δ) (Gal F) r₀) (x : CoefficientMatrixModule E K) : act δ F r₀ K 1 x = x := by
  have e : rb r₀ K (1 : G) = 1 := by rw [rb, ArtinGaloisProofs.ObstructionCocycle.twistedHom_map_one₂ h0, map_one]
  rw [act, if_pos (one_mem _), e, show chi δ (1 : G) = 1 by simp [chi]]
  simp [eps]

theorem act_c1s (fd : FiniteDimensional ℚ_[p] E) (ok : Ok δ s F) (hl : IsLift δ s F r₀)
    (hu : UnrOff δ F (fun P => (p : Zb) ∈ P) r₀) :
    C1S F (fun P => (p : Zb) ∈ P) (act δ F r₀ K) := by
  have := LocalLiftingRing.noethO (l := p) fd
  obtain ⟨j, hj⟩ := pow_le_of_finite _ (finiteO E fd K)
  obtain ⟨U, hU, h⟩ := hl.cont j
  obtain ⟨N, hN, hN'⟩ := ArtinGaloisProofs.ObstructionCocycle.level ok _ hl.hom hu (Ideal.Quotient.mk (Ideal.span {(p : OE E) ^ K}))
    ⟨U, hU, fun g g1 g2 => by
      rw [← map_one (ArtinGaloisProofs.ObstructionCocycle.mp (n := p) (Ideal.Quotient.mk (Ideal.span {(p : OE E) ^ K}))), ArtinGaloisProofs.ObstructionCocycle.mp_iff]
      intro a b
      simpa using hj (h g g1 g2 a b)⟩
  refine ⟨N, hN, fun g hg u hu' => ?_⟩
  obtain ⟨u1, u2, u3⟩ := hN' u hu'.2
  funext x
  have e : rb r₀ K (g * u) = rb r₀ K g := by
    rw [rb, rb, ArtinGaloisProofs.ObstructionCocycle.push_hom _ hl.hom hg u1, u3, ArtinGaloisProofs.ObstructionCocycle.th_one, mul_one]
  rw [act, act, if_pos (mul_mem hg u1), if_pos hg, e, ArtinGaloisProofs.ObstructionCocycle.chi_stab u2]

theorem unr_at {B : Type} [CommRing B] {J : Ideal B} {r : Rep p (B ⧸ J)} (x : B →+* OE E)
    (ha : AtPt (Gal F) J r x r₀) {S : Ideal Zb → Prop} (hu : UnrOff δ F S r) : UnrOff δ F S r₀ := by
  intro P hP hS g hg
  obtain ⟨h1, h2⟩ := hu P hP hS g hg
  refine ⟨?_, h2⟩
  apply Units.ext
  ext i j
  have := ha g hg.2 i j (if i = j then 1 else 0) (by rw [h1]; simp [Matrix.one_apply, apply_ite (Ideal.Quotient.mk J)])
  rw [← this]
  simp [Matrix.one_apply, apply_ite x]

theorem pk_cocycle {M : ℕ} {B : ℝ} {c : G} (hc : c ∈ Gal F) (hM : ‖(p : Ql p)‖ ^ M * B ≤ 1)
    {x y z : Matrix (Fin p) (Fin p) E} (hx : ∀ a b, ‖((x a b : E) : Ql p)‖ ≤ B) (hy : ∀ a b, ‖((y a b : E) : Ql p)‖ ≤ B)
    (hz : ∀ a b, ‖((z a b : E) : Ql p)‖ ≤ B) {o : Matrix (Fin p) (Fin p) (OE E)}
    (ho : ∀ a b, o a b - (r₀ c).val a b ∈ Ideal.span {(p : OE E) ^ K})
    (h : x * o.map (oE E) = y * o.map (oE E) + o.map (oE E) * eps (chi δ c) z) :
    pk E K M x = pk E K M y + act δ F r₀ K c (pk E K M z) := by
  have hint : ∀ w : Matrix (Fin p) (Fin p) E, (∀ a b, ‖((w a b : E) : Ql p)‖ ≤ B) →
      ∃ W : Matrix (Fin p) (Fin p) (OE E), W.map (oE E) = (p : E) ^ M • w ∧ pk E K M w = W.map (Ideal.Quotient.mk _) := by
    intro w hw
    have h1 : ∀ a b, ∃ t, oE E t = (p : E) ^ M * w a b := fun a b => exists_int _ (by
      push_cast
      rw [norm_mul, norm_pow]
      exact le_trans (mul_le_mul_of_nonneg_left (hw a b) (by positivity)) hM)
    choose W hW using h1
    refine ⟨Matrix.of W, ?_, ?_⟩
    · ext a b
      simp [hW]
    · ext a b
      simp [pk, ← hW, qp_oE_eq_quotient_mk]
  obtain ⟨X', eX, pX⟩ := hint x hx
  obtain ⟨Y', eY, pY⟩ := hint y hy
  obtain ⟨Z', eZ, pZ⟩ := hint z hz
  have h' : X' * o = Y' * o + o * eps (chi δ c) Z' := by
    refine Matrix.map_injective (integersToField_injective₄ (E := E)) ?_
    simp only []
    rw [Matrix.map_add _ (map_add _), Matrix.map_mul, Matrix.map_mul, Matrix.map_mul, eps_map, eX, eY, eZ,
      eps_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, ← smul_add, h]
  have e := congrArg (fun m : Matrix (Fin p) (Fin p) (OE E) => m.map (Ideal.Quotient.mk (Ideal.span {(p : OE E) ^ K}))) h'
  have eo : o.map (Ideal.Quotient.mk (Ideal.span {(p : OE E) ^ K})) = (rb r₀ K c).val := by
    ext a b
    simpa [rb] using Ideal.Quotient.eq.2 (ho a b)
  simp only [Matrix.map_add _ (map_add _), Matrix.map_mul, eps_map, eo, ← pX, ← pY, ← pZ] at e
  have e2 := congrArg (fun m => m * (rb r₀ K c)⁻¹.val) e
  simp only [add_mul, mul_assoc, Units.mul_inv, mul_one] at e2
  rw [e2, act, if_pos hc, mul_assoc]

end ArtinGaloisProofs.LevelCocycleSignTwist
