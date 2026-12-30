import Gln.AbelianVarieties.MumfordTate.TateForms.GaloisRepresentations.ComplexMultiplication.PadicCharacters
import Gln.AbelianVarieties.MumfordTate.TateForms.ClassFieldTheory.PadicCharacters.UnramifiedFinite
import Gln.AbelianVarieties.MumfordTate.TateForms.NumberFields.SplitPrimes.Main

open Complex Matrix
open scoped NumberField

namespace MumfordTateTateForms

variable {g n : ℕ}

theorem der_diagonal_apply {S J : Type} [CommRing S] [Fintype J] [DecidableEq J] (d : Fin n → S)
    (u : (J → Fin n) → S) (I : J → Fin n) : der (diagonal d) u I = u I * ∑ s, d (I s) := by
  simp only [der, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.sum_eq_single (I s)]
  · simp [Matrix.diagonal_apply_eq]
  · intro a _ ha; simp [Matrix.diagonal_apply_ne _ ha]
  · simp

theorem ringHom_map_der_apply {S T J : Type} [CommRing S] [CommRing T] [Fintype J] [DecidableEq J]
    (f : S →+* T) (X : Matrix (Fin n) (Fin n) S) (w : (J → Fin n) → S) (I : J → Fin n) :
    f (der X w I) = der (X.map f) (fun i => f (w i)) I := by
  simp [der, map_sum, map_mul, Matrix.map_apply]

theorem ev_injective_of_det_ne_zero {S J : Type} [Field S] [Fintype J] [DecidableEq J]
    {v : Matrix (Fin n) (Fin n) S} (hv : v.det ≠ 0) {x y : (J → Fin n) → S}
    (h : ev x v = ev y v) : x = y := by
  have hu : IsUnit v.det := isUnit_iff_ne_zero.2 hv
  have key : ∀ z : (J → Fin n) → S, ev (ev z v) v⁻¹ = z := by
    intro z; funext I; rw [lmC9_ev_mul, Matrix.mul_nonsing_inv _ hu, lmC9_ev_one]
  rw [← key x, ← key y, h]

section cont
variable {F : IntermediateField ℚ ℂ} {p : ℕ} [Fact p.Prime]

theorem cont_one_character : Cont (1 : (ℂ ≃ₐ[F] ℂ) →* ℤ_[p]ˣ) :=
  fun _ => ⟨⊥, inferInstance, fun _ _ => by simp⟩

theorem cont_mul_character {c c' : (ℂ ≃ₐ[F] ℂ) →* ℤ_[p]ˣ} (hc : Cont c) (hc' : Cont c') :
    Cont (c * c') := by
  intro ν
  obtain ⟨F1, h1, e1⟩ := hc ν
  obtain ⟨F2, h2, e2⟩ := hc' ν
  haveI := h1; haveI := h2
  refine ⟨F1 ⊔ F2, inferInstance, fun γ hγ => ?_⟩
  have a1 := e1 γ fun z hz => hγ z ((le_sup_left : F1 ≤ F1 ⊔ F2) hz)
  have a2 := e2 γ fun z hz => hγ z ((le_sup_right : F2 ≤ F1 ⊔ F2) hz)
  simp only [MonoidHom.mul_apply, Units.val_mul, map_mul, a1, a2, mul_one]

theorem cont_inv_character {c : (ℂ ≃ₐ[F] ℂ) →* ℤ_[p]ˣ} (hc : Cont c) : Cont c⁻¹ := by
  intro ν
  obtain ⟨F1, h1, e1⟩ := hc ν
  refine ⟨F1, h1, fun γ hγ => ?_⟩
  have a1 := e1 γ hγ
  have h2 : PadicInt.toZModPow ν (((c γ)⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) *
      PadicInt.toZModPow ν (c γ : ℤ_[p]) = 1 := by
    rw [← map_mul, Units.inv_mul, map_one]
  rw [a1, mul_one] at h2
  simpa [MonoidHom.inv_apply] using h2

theorem cont_pow_character {c : (ℂ ≃ₐ[F] ℂ) →* ℤ_[p]ˣ} (hc : Cont c) (j : ℕ) : Cont (c ^ j) := by
  induction j with
  | zero => rw [pow_zero]; exact cont_one_character
  | succ k ih => rw [pow_succ]; exact cont_mul_character ih hc

theorem cont_prod_character {ι : Type} (s : Finset ι) (f : ι → (ℂ ≃ₐ[F] ℂ) →* ℤ_[p]ˣ)
    (hf : ∀ i, Cont (f i)) : Cont (∏ i ∈ s, f i) :=
  Finset.prod_induction f Cont (fun _ _ => cont_mul_character) cont_one_character fun i _ => hf i

end cont

variable {K : IntermediateField ℚ ℂ} [FiniteDimensional ℚ K] {X : GalRep K (g + g)}
  {b : Fin (g + g) → Fin g → ℂ}
variable {J : Type} [Fintype J] [DecidableEq J] {d : ℕ}

theorem Eigen.isHodgeTensor_iff_card_filter_eq {a α} (E : Eigen b a α) {ξ : Mat ℝ (g + g)} (h : IsHodgeMatrix b I ξ) (j : ℕ)
    (w : Ten ℤ J (g + g)) : IsHodgeTensor ξ j w ↔ ∀ s, ev (fun i => (w i : Qb)) E.v s ≠ 0 →
      (Finset.univ.filter fun t => s t ∈ E.Φ).card = j := by
  classical
  set f : Qb →+* ℂ := algebraMap Qb ℂ with hf
  set V := E.v.map f with hV
  set dd : Fin (g + g) → ℂ := fun i => if i ∈ E.Φ then I else -I with hdd
  set w' : (J → Fin (g + g)) → ℂ := fun i => (w i : ℂ) with hw'
  set kk : (J → Fin (g + g)) → ℕ := fun s => (Finset.univ.filter fun t => s t ∈ E.Φ).card with hkk
  have hH : V * diagonal dd = ξ.map ((↑) : ℝ → ℂ) * V := by
    have := E.hodge I ξ h
    rw [Complex.conj_I] at this
    exact this.symm
  have hVdet : V.det ≠ 0 := by
    rw [hV, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
    exact (map_ne_zero f).2 E.det
  have hsum : ∀ s : J → Fin (g + g), ∑ t, dd (s t) = I * ((2 * (kk s : ℝ) - Fintype.card J : ℝ) : ℂ) := by
    intro s
    have e1 : ∀ t, dd (s t) = I * (2 * (if s t ∈ E.Φ then (1 : ℂ) else 0) - 1) := by
      intro t; simp only [hdd]; split_ifs <;> ring
    rw [Finset.sum_congr rfl fun t _ => e1 t, ← Finset.mul_sum, Finset.sum_sub_distrib,
      ← Finset.mul_sum, Finset.sum_boole]
    simp [hkk, Finset.card_univ]
  have hder : ∀ s, ev (der (ξ.map ((↑) : ℝ → ℂ)) w') V s =
      ev w' V s * (I * ((2 * (kk s : ℝ) - Fintype.card J : ℝ) : ℂ)) := by
    intro s
    rw [← der_ev hH w', der_diagonal_apply, hsum]
  have hne : ∀ s, ev w' V s ≠ 0 ↔ ev (fun i => (w i : Qb)) E.v s ≠ 0 := by
    intro s
    have : f (ev (fun i => (w i : Qb)) E.v s) = ev w' V s := by
      rw [lmC9_ev_map]; simp [hw', hV]
    rw [← this, Ne, Ne, map_eq_zero]
  have hreal : der (ξ.map ((↑) : ℝ → ℂ)) w' = fun i => ((der ξ (fun i => (w i : ℝ)) i : ℝ) : ℂ) := by
    funext i
    simp [der, hw', Matrix.map_apply]
  constructor
  · rintro (hw | ⟨hcard, hd⟩) s hs
    · exfalso; apply hs; subst hw; simp [ev]
    · have h0 := hder s
      rw [hreal, hd] at h0
      have hz : ev (fun i => (((0 : (J → Fin (g + g)) → ℝ) i : ℝ) : ℂ)) V s = 0 := by simp [ev]
      rw [hz] at h0
      have hu := (hne s).2 hs
      have h1 : I * ((2 * (kk s : ℝ) - Fintype.card J : ℝ) : ℂ) = 0 := by
        rcases mul_eq_zero.1 h0.symm with h2 | h2
        · exact absurd h2 hu
        · exact h2
      rw [mul_eq_zero] at h1
      rcases h1 with h1 | h1
      · exact absurd h1 Complex.I_ne_zero
      · rw [Complex.ofReal_eq_zero, hcard] at h1
        push_cast at h1
        have : (kk s : ℝ) = j := by linarith
        exact_mod_cast this
  · intro P
    by_cases hw : w = 0
    · exact Or.inl hw
    right
    set m : ℝ := 2 * (j : ℝ) - Fintype.card J with hm
    have hall : ∀ s, ev (der (ξ.map ((↑) : ℝ → ℂ)) w') V s = ev (fun i => (I * (m : ℂ)) * w' i) V s := by
      intro s
      rw [hder, lmC9_ev_smul]
      by_cases hs : ev w' V s = 0
      · rw [hs]; ring
      · rw [show kk s = j from P s ((hne s).1 hs), hm]; ring
    have heq := ev_injective_of_det_ne_zero hVdet (funext hall)
    obtain ⟨i0, hi0⟩ := Function.ne_iff.1 hw
    have him := congrArg Complex.im (congrFun heq i0)
    rw [hreal] at him
    simp [hw'] at him
    have hwi : (w i0 : ℝ) ≠ 0 := by exact_mod_cast hi0
    have hm0 : m = 0 := by
      rcases him with h1 | h1
      · exact h1
      · exact absurd h1 hi0
    have hcard : Fintype.card J = 2 * j := by
      have : (Fintype.card J : ℝ) = 2 * j := by linarith
      exact_mod_cast this
    refine ⟨hcard, ?_⟩
    funext i
    have := congrFun heq i
    rw [hreal, hm0] at this
    simp at this
    simpa using this

theorem nonempty_algebraicNumbers_ringHom_padicAlgCl (p : ℕ) [Fact p.Prime] : Nonempty (Qb →+* PadicAlgCl p) :=
  ⟨(IsAlgClosed.lift : Qb →ₐ[ℚ] PadicAlgCl p).toRingHom⟩

theorem CMRep.exists_prime (D : CMRep X b) {ξ : Mat ℝ (g + g)} (h : IsHodgeMatrix b I ξ) :
    ∃ p : ℕ, p.Prime ∧ ∀ (j : ℕ) (w : Ten ℤ J (g + g)), TateAt X p j w ↔ IsHodgeTensor ξ j w := by
  classical
  obtain ⟨E⟩ := nonempty_eigen D.span D.ha D.sep
  obtain ⟨p, hpF, hmp, hsplit⟩ := exists_split_prime E.lam E.inj (D.m₀ + 2)
  haveI := hpF
  refine ⟨p, hpF.out, ?_⟩
  obtain ⟨ι⟩ := nonempty_algebraicNumbers_ringHom_padicAlgCl p
  obtain ⟨h₁, h₂⟩ := hsplit ι
  obtain ⟨v, ρ, hv, hcont, hR, hunr, hloc⟩ := D.exists_chars E (by omega) ι h₁ h₂
  obtain ⟨R, hRX⟩ := X.exists_padic p
  let fixingCyclotomicCharacter : (ℂ ≃ₐ[K] ℂ) →* ℤ_[p]ˣ :=
    { toFun := fun γ => cyclotomicCharacter ℂ p γ.toRingEquiv
      map_one' := by
        rw [show (1 : ℂ ≃ₐ[K] ℂ).toRingEquiv = 1 from RingEquiv.ext fun _ => rfl, map_one]
      map_mul' := fun a c => by
        rw [show (a * c).toRingEquiv = a.toRingEquiv * c.toRingEquiv from
          RingEquiv.ext fun _ => rfl, map_mul] }
  have hcycK : ∀ γ, fixingCyclotomicCharacter γ = cyclotomicCharacter ℂ p γ.toRingEquiv := fun _ => rfl
  have hcontK : Cont fixingCyclotomicCharacter := by
    intro ν
    obtain ⟨F', hF', e⟩ := cont_cyclotomic p ν
    exact ⟨F', hF', fun γ hγ => e γ.toRingEquiv hγ⟩
  set A := algebraMap ℚ_[p] (PadicAlgCl p) with hA
  have hvdet : v.det ≠ 0 := by
    intro h0
    have h1 : A v.det = ι E.v.det := by
      rw [RingHom.map_det, RingHom.map_det, RingHom.mapMatrix_apply, RingHom.mapMatrix_apply, hv]
    rw [h0, map_zero] at h1
    exact E.det ((map_eq_zero ι).1 h1.symm)
  have hne : ∀ (w : Ten ℤ J (g + g)) s, ev (fun i => (w i : ℚ_[p])) v s ≠ 0 ↔
      ev (fun i => (w i : Qb)) E.v s ≠ 0 := by
    intro w s
    have : A (ev (fun i => (w i : ℚ_[p])) v s) = ι (ev (fun i => (w i : Qb)) E.v s) := by
      rw [lmC9_ev_map, lmC9_ev_map, hv]; simp
    rw [Ne, Ne, ← map_eq_zero A, this, map_eq_zero]
  let φ : ℤ_[p]ˣ →* ℚ_[p] := (PadicInt.Coe.ringHom : ℤ_[p] →+* ℚ_[p]).toMonoidHom.comp (Units.coeHom ℤ_[p])
  have hφ : ∀ u, φ u = ((u : ℤ_[p]) : ℚ_[p]) := fun _ => rfl
  have hφi : Function.Injective φ := by
    intro u u' e
    rw [hφ, hφ] at e
    exact Units.ext (PadicInt.ext (by simpa using e))
  have key : ∀ (j : ℕ) (w : Ten ℤ J (g + g)) (γ : ℂ ≃ₐ[K] ℂ), (∀ ν, FixMod X (p ^ ν) γ j w) ↔
      ∀ s, ev (fun i => (w i : Qb)) E.v s ≠ 0 → ∏ t, ρ (s t) γ = fixingCyclotomicCharacter γ ^ j := by
    intro j w γ
    rw [fixMod_iff X (hRX γ)]
    have hRv := hR γ (R γ) (hRX γ)
    set W : (J → Fin (g + g)) → ℚ_[p] := fun i => (w i : ℚ_[p]) with hW
    set cq : ℚ_[p] := ((cyclotomicCharacter ℂ p γ.toRingEquiv : ℤ_[p]) : ℚ_[p]) with hcq
    have hL : ∀ s, ev (ev W ((R γ).map (↑))) v s = ev W v s * ∏ t, φ (ρ (s t) γ) := by
      intro s
      rw [lmC9_ev_mul, hRv, ← lmC9_ev_mul, lmC9_ev_diag]
      rfl
    have hRs : ∀ s, ev (cq ^ j • W) v s = cq ^ j * ev W v s := by
      intro s
      rw [← lmC9_ev_smul]; rfl
    have hprod : ∀ s : J → Fin (g + g), (∏ t, φ (ρ (s t) γ) = cq ^ j) ↔ ∏ t, ρ (s t) γ = fixingCyclotomicCharacter γ ^ j := by
      intro s
      rw [← map_prod, hcq, ← hφ, ← map_pow, hφi.eq_iff, hcycK]
    constructor
    · intro e s hs
      have := hL s
      rw [e, hRs] at this
      rw [← hprod]
      have hs' := (hne w s).2 hs
      exact mul_left_cancel₀ hs' (this.symm.trans (mul_comm _ _))
    · intro P
      apply ev_injective_of_det_ne_zero hvdet
      funext s
      rw [hL, hRs]
      by_cases hs : ev W v s = 0
      · rw [hs]; ring
      · rw [(hprod s).2 (P s ((hne w s).1 hs))]; ring
  intro j w
  constructor
  · rintro ⟨F, hF, hfix⟩
    haveI := hF
    rw [E.isHodgeTensor_iff_card_filter_eq h j w]
    intro s hs
    by_contra hk
    set k := (Finset.univ.filter fun t => s t ∈ E.Φ).card with hkdef
    have hd : (if j ≤ k then k - j else j - k) ≠ 0 := by split_ifs <;> omega
    obtain ⟨σ, hin, hσfix, hcyc⟩ := exists_inert_cyclotomic ι (F ⊔ K) hd
    let γ : ℂ ≃ₐ[K] ℂ := AlgEquiv.ofRingEquiv (f := σ)
      (fun x => hσfix _ ((le_sup_right : K ≤ F ⊔ K) x.2))
    have hγσ : γ.toRingEquiv = σ := RingEquiv.ext fun _ => rfl
    have hT := hfix γ fun z hz => hσfix z ((le_sup_left : F ≤ F ⊔ K) hz)
    have e1 := (key j w γ).1 hT s hs
    have hinι : Inert (ι.comp (RingEquiv.refl Qb : Qb →+* Qb)) γ.toRingEquiv := by
      rw [hγσ]; exact hin
    have hρ : ∀ i, ρ i γ = if i ∈ E.Φ then cyclotomicCharacter ℂ p γ.toRingEquiv else 1 :=
      fun i => hloc (RingEquiv.refl Qb) γ hinι i i rfl
    set c := cyclotomicCharacter ℂ p σ with hc
    have e2 : ∏ t, ρ (s t) γ = c ^ k := by
      rw [Finset.prod_congr rfl fun t _ => hρ (s t), Finset.prod_ite, Finset.prod_const,
        Finset.prod_const_one, mul_one, hγσ]
    rw [e2, hcycK, hγσ] at e1
    apply hcyc
    split_ifs with hjk
    · have := pow_sub_mul_pow c hjk
      rw [e1] at this
      exact mul_right_cancel (this.trans (one_mul _).symm)
    · have := pow_sub_mul_pow c (le_of_lt (not_le.1 hjk))
      rw [← e1] at this
      exact mul_right_cancel (this.trans (one_mul _).symm)
  · intro hH
    have P := (E.isHodgeTensor_iff_card_filter_eq h j w).1 hH
    have hex : ∀ s : J → Fin (g + g), ∃ F' : IntermediateField ℚ ℂ, FiniteDimensional ℚ F' ∧
        (ev (fun i => (w i : Qb)) E.v s ≠ 0 → ∀ γ : ℂ ≃ₐ[K] ℂ, (∀ z ∈ F', γ z = z) →
          ∏ t, ρ (s t) γ = fixingCyclotomicCharacter γ ^ j) := by
      intro s
      by_cases hs : ev (fun i => (w i : Qb)) E.v s = 0
      · exact ⟨⊥, inferInstance, fun h' => absurd hs h'⟩
      let c : (ℂ ≃ₐ[K] ℂ) →* ℤ_[p]ˣ := (∏ t, ρ (s t)) * fixingCyclotomicCharacter⁻¹ ^ j
      have hcv : ∀ γ, c γ = (∏ t, ρ (s t) γ) * (fixingCyclotomicCharacter γ)⁻¹ ^ j := by
        intro γ
        simp [c, MonoidHom.finset_prod_apply]
      have hcc : Cont c :=
        cont_mul_character (cont_prod_character _ _ fun t => hcont (s t))
          (cont_pow_character (cont_inv_character hcontK) j)
      have hloc' : ∀ (q : ℕ) [Fact q.Prime], q = p ∨ D.m₀ < q → ∀ (ι' : Qb →+* PadicAlgCl q) γ,
          Inert ι' γ.toRingEquiv → c γ = 1 := by
        intro q _ hq ι' γ hin
        rw [hcv]
        by_cases hqp : q = p
        · subst hqp
          obtain ⟨τ, hτ⟩ := exists_comp_eq ι ι'
          have hι' : ι' = ι.comp (τ : Qb →+* Qb) := RingHom.ext hτ
          rw [hι'] at hin
          obtain ⟨π, hπ, hπev⟩ := E.conj τ
          have hρ : ∀ t, ρ (s t) γ = if π.symm (s t) ∈ E.Φ then fixingCyclotomicCharacter γ else 1 := by
            intro t
            exact hloc τ γ hin (s t) (π.symm (s t)) (by rw [hπ, Equiv.apply_symm_apply])
          have hs2 : ev (fun i => (w i : Qb)) E.v (π.symm ∘ s) ≠ 0 := by
            have := (hπev J (fun i => (w i : ℚ)) (π.symm ∘ s)).1
            have e : π ∘ (π.symm ∘ s) = s := by funext t; simp
            simp only [Rat.cast_intCast, e] at this
            exact this hs
          rw [Finset.prod_congr rfl fun t _ => hρ t, Finset.prod_ite, Finset.prod_const,
            Finset.prod_const_one, mul_one,
            show (Finset.univ.filter fun t => π.symm (s t) ∈ E.Φ).card = j from P _ hs2,
            inv_pow, mul_inv_cancel]
        · have hm : D.m₀ < q := hq.resolve_left hqp
          have h1 := hunr q hm hqp ι' γ hin
          have h2 := cyclotomic_of_inert (p := p) hqp hin
          simp [h1, hcycK, h2]
      obtain ⟨F', hF', e⟩ := char_finite (by omega) c hcc D.m₀ hloc'
      refine ⟨F', hF', fun _ γ hγ => ?_⟩
      have := e γ hγ
      rw [hcv, inv_pow, mul_inv_eq_one] at this
      exact this
    choose F' hF' hF'e using hex
    haveI := hF'
    refine ⟨⨆ s, F' s, inferInstance, fun γ hγ => ?_⟩
    rw [key]
    intro s hs
    exact hF'e s hs γ fun z hz => hγ z ((le_iSup F' s) hz)

end MumfordTateTateForms
