import Gln.AnabelianGeometry.ProPReciprocityLaw.Count.Prime.Action
import Gln.AnabelianGeometry.ProPReciprocityLaw.Motives.FaltingsDictionary
import Gln.AbelianVarieties.MumfordTate.ThetaModels.PointConjugates

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Count.Prime
open Filter Matrix Forms.Siegel Forms.Siegel.Galois Motives.Adelic

open AbelianUniformBounds (ProfiniteIntegerRing)

variable {g N : ℕ} {Ω : Mat g ℂ} {R : Type} [CommRing R]

theorem congr_ofForms {A B : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) R} (h : Congr N A B) :
    Congr N (ofForms A) (ofForms B) := by
  choose C hC using h
  have : A - B = (N : R) • of C := Matrix.ext hC
  exact fun i j => ⟨ofForms (of C) i j, by rw [← Matrix.sub_apply, ← map_sub, this, map_smul]; rfl⟩

theorem ofForms_transpose (A : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) R) : ofForms Aᵀ = (ofForms A)ᵀ := by
  rw [← fromBlocks_toBlocks A]
  simp [fromBlocks_transpose, ofForms_fromBlocks]

theorem ofForms_J : ofForms (J (Fin g) R) = -MumfordTateTateForms.StandardAlternatingMatrix₂ R g := by
  rw [← neg_eq_iff_eq_neg, ← map_neg, J, fromBlocks_neg, ofForms_fromBlocks]
  simp [MumfordTateTateForms.StandardAlternatingMatrix₂]

theorem thetaConstant_eq_ratTheta (m : Fin (g + g) → ℤ) :
    MumfordTateTateForms.thetaConstantWithChar Ω (MumfordTateTateForms.rr N m) = ratTheta Ω fun i => ((toForms m i : ℤ) : ℚ) / N :=
  (theta_eq_realTheta (Ω := Ω) (MumfordTateTateForms.rr N m)).trans <| congrArg (realTheta Ω) <| by
    ext (i | i) <;> simp [toForms, MumfordTateTateForms.rr, neg_div]

theorem exists_conj {σ : ℂ ≃+* ℂ} {u U} (h : IsConjugate σ Ω Ω u) (hu : Congr 32 u 1) (hN : 0 < N)
    (hU : Congr (2 * N ^ 2) u (ofInt ProfiniteIntegerRing U)) (b : Fin (g + g) → ℤ) :
    letI θ := (MumfordTateTateForms.thetaConstantWithChar Ω (MumfordTateTateForms.rr 4 b))⁻¹ • MumfordTateTateForms.thetaConstantWithChar Ω
    ∃ χ, MumfordTateTateForms.Conj σ N θ θ (ofForms U) χ := by
  have pos : 0 < 2 * N ^ 2 := by positivity
  obtain ⟨χ, hχ⟩ := exists_int (cyclotomic σ) pos
  refine ⟨χ, fun m => ?_, ?_, fun i j => ?_⟩
  · obtain ⟨κ, h0, hκ⟩ := h.eq
    simp only [Pi.smul_apply, smul_eq_mul, inv_mul_eq_div, map_div₀, thetaConstant_eq_ratTheta, hκ]
    rw [mul_div_mul_left _ _ h0, adelicTheta_eq _ hN _ hU, toForms_mulVec,
      adelicTheta_eq (N := 4) (U := 1) _ (by simp) _ (by simpa using hu), one_mulVec]
  · simpa [MumfordTateTateForms.ee, e] using (cyclotomic_spec pos).2 hχ
  · have : Congr (2 * N ^ 2) (Uᵀ * J _ ℤ * U) (χ • J _ ℤ) := congr_ofInt.1 <| by
      simp only [ofInt_mul, ofInt_transpose, ofInt_smul, ofInt_J]
      exact ((hU.transpose.mul (.refl _)).mul hU).symm.trans (scales_iff.1 h.scales ▸ .smul hχ _)
    have := congr_ofForms this.symm i j
    simp only [map_mul, map_smul, ofForms_transpose, ofForms_J, mul_neg, neg_mul, smul_neg,
      Matrix.neg_apply, neg_sub_neg] at this
    exact_mod_cast this

variable {ρ : (ℂ ≃+* ℂ) → Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ProfiniteIntegerRing}

theorem IsAction.rawLaw (h : IsAction Ω ρ) :
    MumfordTateTateForms.ThetaGaloisLaw Ω fun σ N U => Congr N (ofForms (ρ σ)) (ofInt ProfiniteIntegerRing U) := by
  obtain ⟨β, hβ⟩ := (MumfordTateTateForms.facts g).nz Ω (apply_one_of_eventually h).1.source 0
  rw [zero_add, show MumfordTateTateForms.ch β = MumfordTateTateForms.rr 4 fun i => (β i : ℕ) by ext; simp [MumfordTateTateForms.ch, MumfordTateTateForms.rr]] at hβ
  obtain ⟨K, hK, h⟩ := eventually_iff_numberField.1 h
  refine ⟨K, _, hK, inv_ne_zero hβ, fun σ hσ N hN => ?_⟩
  obtain ⟨h, hu⟩ := h σ hσ
  obtain ⟨U, hU⟩ : ∃ U, Congr (32 * N ^ 2) (ρ σ) (ofInt ProfiniteIntegerRing U) :=
    (exists_represents _).elim fun _ hU => ⟨_, hU _ (by positivity)⟩
  obtain ⟨χ, hχ⟩ := exists_conj h hu (N := N) (by positivity) (hU.of_dvd ⟨16, by ring⟩) fun i => (β i : ℕ)
  refine ⟨_, χ, hχ, ?_, ?_⟩
  · have : Congr 32 U 1 := congr_ofInt.1 ((hU.of_dvd ⟨_, rfl⟩).symm.trans (by simpa using hu))
    have := congr_ofForms this
    rwa [map_one] at this
  · have := congr_ofForms (hU.of_dvd (M := N) ⟨32 * N, by ring⟩)
    rwa [ofForms_ofInt] at this

theorem IsAction.exists_pt (h : IsAction Ω ρ) (hg : 0 < g) :
    ∃ z : MumfordTateTateForms.Pt g, ∀ (l : ℕ) [Fact l.Prime] γ A,
      MumfordTateTateForms.Lim z.X l γ A ↔ A = (ofForms (ρ γ.toRingEquiv)).map (PadicInt.Coe.ringHom.comp (toPadic l)) := by
  obtain ⟨k, hk, rfl⟩ := MumfordTateTateForms.Sieg.exists_frame (apply_one_of_eventually h).1.source
  obtain ⟨z, -, hz⟩ := MumfordTateTateForms.exists_pt hg hk h.rawLaw
  refine ⟨z, fun l hl γ A => ?_⟩
  have key (a : ℕ) : ((ofForms (ρ γ.toRingEquiv)).map (toPadic l)).map (PadicInt.toZModPow a) =
      z.X.r (l ^ a) γ :=
    let ⟨_, hU, eq⟩ := hz γ (l ^ a) (pow_ne_zero _ hl.out.ne_zero)
    (map_eq_of_congr (hU.of_dvd (dvd_mul_left _ _)) ((PadicInt.toZModPow a).comp (toPadic l))).trans eq
  refine ⟨?_, fun h => ⟨_, h ▸ rfl, key⟩⟩
  rintro ⟨A, rfl, hA⟩
  exact Matrix.ext fun i j => congrArg Subtype.val
    (PadicInt.ext_of_toZModPow.1 fun a => congrFun₂ ((hA a).trans (key a).symm) i j)

end MainClauses.AnabelianReciprocity.ProP.Count.Prime
