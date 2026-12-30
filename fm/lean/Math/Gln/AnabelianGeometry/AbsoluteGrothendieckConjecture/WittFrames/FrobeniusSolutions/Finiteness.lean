import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.WittFrames.FrobeniusSolutions.LinearIndependence

namespace AbsoluteGrothendieck.WittFrames.FrobeniusSolutions
noncomputable section
variable {p : ℕ} [Fact p.Prime]

section
variable {κ : Type} [Field κ] [CharP κ p]

theorem finite_frobeniusFixed : Finite (FrobeniusFixedSubfield₄ p κ) := by
  have hp1 : 1 < p := (Fact.out : p.Prime).one_lt
  have hs : (FrobeniusFixedSubfield₄ p κ : Set κ).Finite := by
    refine (Polynomial.finite_setOfPred_isRoot (FiniteField.X_pow_card_sub_X_ne_zero κ hp1)).subset
      fun x hx => ?_
    have hx' : x ^ p = x := mem_frobeniusFixed_iff.1 hx
    simp only [Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_pow,
      Polynomial.eval_X]
    show x ^ p - x = 0
    rw [hx', sub_self]
  exact hs.to_subtype

theorem frob_teich {x : κ} (hx : x ^ p = x) :
    WittVector.frobenius (WittVector.teichmuller p x) = WittVector.teichmuller p x := by
  ext n
  rw [WittVector.coeff_frobenius_charP]
  rcases n with _ | n
  · rw [WittVector.teichmuller_coeff_zero, hx]
  · rw [WittVector.teichmuller_coeff_pos p x _ (Nat.succ_pos n),
      zero_pow (Fact.out : p.Prime).ne_zero]

variable (p) in
def S0 {h : ℕ} (Ψ : Matrix (Fin h) (Fin h) (WittVector p κ)) :
    Submodule (FrobeniusFixedSubfield₄ p κ) (Matrix (Fin h) (Fin h) κ) where
  carrier := {M | ∃ u : Matrix (Fin h) (Fin h) (WittVector p κ),
    Ψ * u.map WittVector.frobenius = u * Ψ ∧ u.map (WittVector.constantCoeff : WittVector p κ →+* κ) = M}
  add_mem' := by
    rintro _ _ ⟨u, hu, rfl⟩ ⟨v, hv, rfl⟩
    refine ⟨u + v, ?_, ?_⟩
    · rw [← RingHom.mapMatrix_apply, map_add, RingHom.mapMatrix_apply, RingHom.mapMatrix_apply,
        Matrix.mul_add, Matrix.add_mul, hu, hv]
    · exact Matrix.ext fun a b => by simp only [Matrix.map_apply, Matrix.add_apply, map_add]
  zero_mem' := ⟨0, by
      refine Matrix.ext fun a b => ?_
      simp only [Matrix.mul_apply, Matrix.map_apply, Matrix.zero_apply, map_zero, mul_zero, zero_mul,
        Finset.sum_const_zero],
    Matrix.ext fun a b => by simp only [Matrix.map_apply, Matrix.zero_apply, map_zero]⟩
  smul_mem' := by
    rintro x _ ⟨u, hu, rfl⟩
    have hx : (x : κ) ^ p = (x : κ) := mem_frobeniusFixed_iff.1 x.2
    refine ⟨WittVector.teichmuller p (x : κ) • u, ?_, ?_⟩
    · have e : (WittVector.teichmuller p (x : κ) • u).map WittVector.frobenius
          = WittVector.teichmuller p (x : κ) • u.map WittVector.frobenius := by
        refine Matrix.ext fun a b => ?_
        simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, map_mul, frob_teich hx]
      rw [e, Matrix.mul_smul, hu, Matrix.smul_mul]
    · refine Matrix.ext fun a b => ?_
      simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, map_mul]
      rw [Subfield.smul_def, smul_eq_mul]
      rfl

variable [PerfectRing κ p]

theorem s0_finite {h : ℕ} (Ψ : Matrix (Fin h) (Fin h) (WittVector p κ)) (hΨ : Ψ.det ≠ 0) :
    (S0 p Ψ : Set (Matrix (Fin h) (Fin h) κ)).Finite := by
  have := finite_frobeniusFixed (p := p) (κ := κ)
  have hr : Module.rank (FrobeniusFixedSubfield₄ p κ) (S0 p Ψ) ≤ (h * h : ℕ) := by
    refine _root_.rank_le fun s hs => ?_
    classical
    have hlift : ∀ x : s, ∃ u : Matrix (Fin h) (Fin h) (WittVector p κ),
        Ψ * u.map WittVector.frobenius = u * Ψ ∧
          u.map (WittVector.constantCoeff : WittVector p κ →+* κ) = ((x : S0 p Ψ) : Matrix (Fin h) (Fin h) κ) :=
      fun x => (x : S0 p Ψ).2
    choose u hu1 hu2 using hlift
    have hli := linearIndependent_of_residues hΨ u hu1 (by
      have := hs.map' (S0 p Ψ).subtype (Submodule.ker_subtype _)
      have e : (fun i : s => (u i).map (WittVector.constantCoeff : WittVector p κ →+* κ))
          = ⇑(S0 p Ψ).subtype ∘ fun i : s => (i : S0 p Ψ) := by
        funext x
        simp only [Function.comp_apply, Submodule.subtype_apply]
        exact hu2 x
      rw [e]; exact this)
    have := hli.fintype_card_le_finrank
    rw [Module.finrank_matrix, Fintype.card_fin, Module.finrank_self, mul_one, Fintype.card_coe] at this
    exact_mod_cast this
  have : Module.Finite (FrobeniusFixedSubfield₄ p κ) (S0 p Ψ) :=
    Module.rank_lt_aleph0_iff.1 (hr.trans_lt (Cardinal.natCast_lt_aleph0))
  have := Module.finite_of_finite (FrobeniusFixedSubfield₄ p κ) (M := S0 p Ψ)
  exact Set.toFinite _

theorem trunc_finite {h : ℕ} (Ψ : Matrix (Fin h) (Fin h) (WittVector p κ)) (hΨ : Ψ.det ≠ 0) (ν : ℕ) :
    ((fun u : Matrix (Fin h) (Fin h) (WittVector p κ) => u.map (WittVector.truncate ν)) ''
      {u | Ψ * u.map WittVector.frobenius = u * Ψ}).Finite := by
  induction ν with
  | zero =>
    exact Set.Subsingleton.finite fun x _ y _ =>
      Matrix.ext fun a b => TruncatedWittVector.ext fun i => i.elim0
  | succ ν ih =>
    classical
    have := ih.to_subtype
    set T := (fun u : Matrix (Fin h) (Fin h) (WittVector p κ) => u.map (WittVector.truncate ν)) ''
      {u | Ψ * u.map WittVector.frobenius = u * Ψ} with hT
    choose r hr1 hr2 using fun t : T => t.2
    let G : T × Matrix (Fin h) (Fin h) κ → Matrix (Fin h) (Fin h) (TruncatedWittVector p (ν + 1) κ) :=
      fun q => (r q.1 + (p : WittVector p κ) ^ ν • q.2.map (WittVector.teichmuller p)).map
        (WittVector.truncate (ν + 1))
    refine ((Set.finite_univ (α := T)).prod (s0_finite Ψ hΨ)).image G |>.subset ?_
    rintro _ ⟨u, hu, rfl⟩
    let t : T := ⟨u.map (WittVector.truncate ν), u, hu, rfl⟩
    have e1 := hr2 t
    have hd : ∀ a b : Fin h, ∀ n : ℕ, n < ν → ((u - r t) a b).coeff n = 0 := by
      intro a b n hn
      have e2 : WittVector.truncate ν ((u - r t) a b) = WittVector.truncate ν (0 : WittVector p κ) := by
        have this : WittVector.truncate ν (r t a b) = WittVector.truncate ν (u a b) :=
          congrFun (congrFun e1 a) b
        rw [Matrix.sub_apply, map_sub, this, sub_self, map_zero]
      rw [(IntegralWittVectors.trunc_eq_iff ν _ _).1 e2 n hn, WittVector.zero_coeff]
    choose z hz using fun a b => IntegralWittVectors.exists_ppow_mul ν ((u - r t) a b) (hd a b)
    let Z : Matrix (Fin h) (Fin h) (WittVector p κ) := Matrix.of z
    have hZ : u - r t = (p : WittVector p κ) ^ ν • Z :=
      Matrix.ext fun a b => by rw [hz a b]; rfl
    have hus : Ψ * (u - r t).map WittVector.frobenius = (u - r t) * Ψ := by
      rw [← RingHom.mapMatrix_apply, map_sub, RingHom.mapMatrix_apply, RingHom.mapMatrix_apply,
        Matrix.mul_sub, Matrix.sub_mul, hu, hr1 t]
    have hZs : Ψ * Z.map WittVector.frobenius = Z * Ψ := by
      have e3 : ((p : WittVector p κ) ^ ν • Z).map WittVector.frobenius
          = (p : WittVector p κ) ^ ν • Z.map WittVector.frobenius := by
        refine Matrix.ext fun a b => ?_
        simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, map_mul, map_pow, map_natCast]
      rw [hZ, e3, Matrix.mul_smul, Matrix.smul_mul] at hus
      have := sub_eq_zero.2 hus
      rw [← smul_sub] at this
      exact sub_eq_zero.1 (mat_smul_cancel (ppow_ne_zero ν) this)
    refine ⟨(t, Z.map (WittVector.constantCoeff : WittVector p κ →+* κ)),
      ⟨Set.mem_univ _, Z, hZs, rfl⟩, ?_⟩
    have hu' : u = r t + (p : WittVector p κ) ^ ν • Z := by rw [← hZ, add_sub_cancel]
    refine Matrix.ext fun a b => ?_
    show WittVector.truncate (ν + 1) (r t a b + (p : WittVector p κ) ^ ν *
        WittVector.teichmuller p (WittVector.constantCoeff (Z a b))) = WittVector.truncate (ν + 1) (u a b)
    rw [hu', Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, map_add, map_add,
      IntegralWittVectors.trunc_succ_ppow_mul ν (WittVector.teichmuller p (WittVector.constantCoeff (Z a b))) (Z a b)
        (by rw [WittVector.teichmuller_coeff_zero]; rfl)]

end
end

theorem finiteDimensionality_holds (p : ℕ) [Fact p.Prime] : FinitenessProperties p := by
  intro κ _ _ _ h Ψ hΨ n a b
  refine ((trunc_finite Ψ hΨ (n + 1)).image
    (fun M => (M a b).coeff (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)))).subset ?_
  rintro _ ⟨u, hu, rfl⟩
  exact ⟨u.map (WittVector.truncate (n + 1)), ⟨u, hu, rfl⟩, by
    simp only [Matrix.map_apply, WittVector.coeff_truncate]⟩

end AbsoluteGrothendieck.WittFrames.FrobeniusSolutions
