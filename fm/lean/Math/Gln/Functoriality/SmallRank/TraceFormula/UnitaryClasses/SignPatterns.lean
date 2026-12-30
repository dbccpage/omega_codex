import Gln.Functoriality.SmallRank.AutomorphicForms.UnitaryDefinitions.GeometricSums
import Gln.Functoriality.SmallRank.TraceFormula.TwistedClasses.HermitianSigns
import Gln.Functoriality.SmallRank.TraceFormula.UnitaryClasses.GramDeterminants
import Gln.Functoriality.SmallRank.TraceFormula.UnitaryClasses.MinimalPolynomialFactorisations
import Gln.Functoriality.SmallRank.TraceFormula.ParabolicDescent.Resultant
import Gln.Functoriality.SmallRank.TraceFormula.TwistedClasses.TwistedConjugacy
section
open scoped NumberField TensorProduct Classical Matrix
open NumberField UnitaryBaseChange UnitaryBaseChange.Ct Matrix
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryTraceFormula.IdempotentGramDeterminant
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {𝔅 : Type} [Ring 𝔅] [Algebra E 𝔅] [StarRing 𝔅]
  [StarModule E 𝔅] [FiniteDimensional E 𝔅] {N : ℕ} {A : Arc (E := E) 𝔅 N}
theorem re_conj {γ : 𝔅ˣ} (h : RE A γ) (b : 𝔅ˣ) : RE A (b⁻¹ * γ * b) := by
  refine ⟨⟨by rw [mp_conj]; exact h.1.1, by rw [mp_conj]; exact h.1.2⟩, fun i z hz => h.2 i z ?_⟩
  rw [Units.val_mul, map_mul, charpoly_mul_comm, ← map_mul, Units.val_mul, Units.mul_inv_cancel_left] at hz
  exact hz
theorem cntG (hL : A.Land) {γ : 𝔅ˣ} (g : RE A γ) {h x : FiniteAdelicUnits₃ E 𝔅} (hx : h = star x * x)
    (Pat : 𝔅ˣ → Finset (A.I × Fin N)) (valid : Finset (A.I × Fin N) → Prop)
    (k1 : ∀ Q, valid Q → ∃ u ∈ Sh γ h, Pat u = Q)
    (k2 : ∀ u ∈ Sh γ h, valid (Pat u) ∧ (∀ u' ∈ Sh γ h, Pat u = Pat u' ↔ ∃ b, Commute b γ ∧ u' = star b * u * b) ∧
      ∀ i, ((∃ y : GL (Fin N) ℂ, A.S i * A.ψ i u = y.valᴴ * A.S i * y.val) ↔ (Finset.univ.filter fun b => (i, b) ∈ Pat u).card = A.p i)) :
    {q : ConjClasses (UnitarySubgroupOfUnits 𝔅) | RE A q.out.1 ∧ rel E 𝔅 (q.out.1, 1) (γ, h)}.ncard =
      {Q | (∀ i, (Finset.univ.filter fun b => (i, b) ∈ Q).card = A.p i) ∧ valid Q}.ncard ∧
    {q : ConjClasses (UnitarySubgroupOfUnits 𝔅) | RE A q.out.1 ∧ rel E 𝔅 (q.out.1, 1) (γ, h)}.Finite := by
  let W := {b : 𝔅ˣ // star b * b ∈ Sh γ h}
  let F : W → ConjClasses (UnitarySubgroupOfUnits 𝔅) := fun b => ConjClasses.mk ⟨b * γ * b.1⁻¹, by
    change star _ * _ = _
    simpa [IsStarConjFixed, mul_assoc] using b.2.2.1.tr b.1⁻¹⟩
  have nA : ∀ u ∈ Sh γ h, ∃ y : FiniteAdelicUnits₃ E 𝔅, rat u = star y * y := fun u ⟨_, _, k, _, e⟩ =>
    ⟨x * k, by rw [e, hx, star_mul]; group⟩
  have hF : ∀ a b : W, F a = F b ↔ Pat (star a.1 * a.1) = Pat (star b.1 * b.1) := by
    intro a b
    rw [(k2 _ a.2).2.1 _ b.2, ConjClasses.mk_eq_mk_iff_isConj, isConj_iff]
    refine ⟨fun ⟨u, e⟩ => ⟨a.1⁻¹ * u.1⁻¹ * b, ?_, ?_⟩, fun ⟨c, e, e'⟩ => ⟨⟨b * c⁻¹ * a.1⁻¹, ?_⟩, Subtype.ext ?_⟩⟩
    · have e : u.1 * (a * γ * a.1⁻¹) * u.1⁻¹ = b * γ * b.1⁻¹ := congrArg Subtype.val e
      calc _ = a.1⁻¹ * u.1⁻¹ * (b * γ * b.1⁻¹) * b := by group
        _ = _ := by rw [← e]; group
    · have : star u.1 * u.1 = 1 := u.2
      simp only [star_mul, star_inv]
      rw [eq_inv_of_mul_eq_one_left this]; group
    · change star _ * _ = _
      simp only [star_mul, star_inv]
      calc _ = (star a.1)⁻¹ * (star c)⁻¹ * (star b.1 * b) * c⁻¹ * a.1⁻¹ := by group
        _ = _ := by rw [e']; group
    · change b * c⁻¹ * a.1⁻¹ * (a * γ * a.1⁻¹) * (b * c⁻¹ * a.1⁻¹)⁻¹ = b * γ * b.1⁻¹
      calc _ = b * c⁻¹ * (γ * c) * b.1⁻¹ := by group
        _ = _ := by rw [← e.eq]; group
  have hQ : {Q | (∀ i, (Finset.univ.filter fun b => (i, b) ∈ Q).card = A.p i) ∧ valid Q} = (fun b : W => Pat (star b.1 * b.1)) '' Set.univ := by
    ext Q
    simp only [Set.image_univ, Set.mem_range, Set.mem_ofPred_eq]
    refine ⟨fun ⟨hQ, hv⟩ => ?_, fun ⟨b, e⟩ => e ▸ ⟨fun i => ((k2 _ b.2).2.2 i).1 ⟨Units.map (A.ψ i).toMonoidHom b, ?_⟩,
      (k2 _ b.2).1⟩⟩
    · obtain ⟨u, hu, e⟩ := k1 Q hv
      obtain ⟨b, rfl⟩ := hL u hu.1 (nA u hu) fun i => ((k2 u hu).2.2 i).2 (e ▸ hQ i)
      exact ⟨⟨b, hu⟩, e⟩
    · exact ((congrArg _ (map_mul _ _ _)).trans (mul_assoc _ _ _).symm).trans (congrArg (· * _) (conjTranspose_mul_form_eq_form_mul_star A i _).symm)
  have hC : {q : ConjClasses (UnitarySubgroupOfUnits 𝔅) | RE A q.out.1 ∧ rel E 𝔅 (q.out.1, 1) (γ, h)} = F '' Set.univ := by
    ext q
    simp only [Set.image_univ, Set.mem_range, Set.mem_ofPred_eq, Set.mem_setOf_eq]
    refine ⟨fun ⟨_, b, y, e1, e2, e3⟩ => ⟨⟨b, by simp, ?_, y⁻¹ * rat b, ?_, ?_⟩, ?_⟩, fun ⟨b, e⟩ => ?_⟩
    · have := IsStarConjFixed.tr (γ := q.out.1) (z := 1) ((congrArg (· * _) (mul_one _)).trans q.out.2) b
      rwa [mul_one, ← show γ = b⁻¹ * q.out.1 * b from e1] at this
    · simp only at e1 e2
      have e4 := congrArg (rat (E := E)) e1
      simp only [map_mul, map_inv] at e4
      calc _ = y⁻¹ * rat b * ((rat b)⁻¹ * rat q.out.1 * rat b) := by rw [← e4]
        _ = y⁻¹ * rat q.out.1 * y * (y⁻¹ * rat b) := by group
        _ = _ := by rw [← e2]
    · rw [show h = _ from e3, map_mul, rat_star, star_mul, star_inv]; group
    · refine Eq.trans (congrArg ConjClasses.mk (Subtype.ext ?_)) q.out_eq
      simp only at e1 ⊢; rw [e1]; group
    · obtain ⟨u, hu⟩ := isConj_iff.1 (ConjClasses.mk_eq_mk_iff_isConj.1 (e.trans q.out_eq.symm))
      have hu : q.out.1 = (u.1 * b)⁻¹⁻¹ * γ * (u.1 * b)⁻¹ := by
        rw [← hu]; simp [mul_assoc]
      refine ⟨by rw [hu]; exact re_conj g _, (rel E 𝔅).symm ((rel E 𝔅).trans (rel_same.2 b.2.2.2) ?_)⟩
      convert rel_rat γ (u.1 * b)⁻¹ (rat (E := E) (star b.1 * b.1)) using 2
      · have : star u.1 * u.1 = 1 := u.2
        rw [← rat_star, ← map_mul, ← map_mul, star_inv, star_mul, eq_inv_of_mul_eq_one_left this, eq_comm]
        exact (congrArg rat (by group)).trans (map_one _)
  refine ⟨by rw [hC, hQ]; exact ncard_eq _ F _ fun a _ b _ => hF a b, ?_⟩
  rw [hC]
  let G' : Finset (A.I × Fin N) → ConjClasses (UnitarySubgroupOfUnits 𝔅) := fun Q =>
    if e : ∃ b : W, Pat (star b.1 * b.1) = Q then F e.choose else 1
  refine (Set.finite_range G').subset ?_
  rintro _ ⟨b, -, rfl⟩
  have e : ∃ b' : W, Pat (star b'.1 * b'.1) = Pat (star b.1 * b.1) := ⟨b, rfl⟩
  exact ⟨_, (dif_pos e).trans ((hF _ _).2 e.choose_spec)⟩
theorem congruent_iff_card_filter_eq (i : A.I) (V : GL (Fin N) ℂ) (u : 𝔅) (l : Fin N → ℝ) (l0 : ∀ b, l b ≠ 0)
    (e : V.valᴴ * (A.S i * A.ψ i u) * V.val = diagonal (fun b => (l b : ℂ))) (Q : Finset (A.I × Fin N))
    (hQ : ∀ b, 0 < l b ↔ (i, b) ∈ Q) :
    (∃ y : GL (Fin N) ℂ, A.S i * A.ψ i u = y.valᴴ * A.S i * y.val) ↔ (Finset.univ.filter fun b => (i, b) ∈ Q).card = A.p i := by
  have m0 : ∀ b, ((A.sg i b : ℤ) : ℝ) ≠ 0 := fun b => by simp
  have dS : A.S i = diagonal fun a => (((A.sg i a : ℤ) : ℝ) : ℂ) := by simp [Arc.S]
  have c1 : (Finset.univ.filter fun b => (i, b) ∈ Q).card = (Finset.univ.filter fun b => 0 < l b).card := by
    congr 1; ext b; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hQ]
  have c2 : A.p i = (Finset.univ.filter fun b => 0 < ((A.sg i b : ℤ) : ℝ)).card :=
    congrArg _ (Finset.filter_congr fun b _ => by obtain e | e := Int.units_eq_one_or (A.sg i b) <;> simp [e])
  rw [c1, c2, ← sylvester_inertia_iff_card_pos_eq l0 m0, ← dS, ← e]
  refine ⟨fun ⟨y, hy⟩ => ⟨y * V, by rw [hy]; simp [mul_assoc]⟩, fun ⟨y, hy⟩ => ⟨y * V⁻¹, ?_⟩⟩
  rw [Units.val_mul, conjTranspose_mul, mul_assoc _ y.valᴴ, mul_assoc, ← mul_assoc _ y.val, ← hy, mul_assoc,
    Units.mul_inv, mul_one, ← mul_assoc, ← conjTranspose_mul, Units.mul_inv, conjTranspose_one, one_mul]
end UnitaryTraceFormula.IdempotentGramDeterminant
end
end
section
open scoped NumberField TensorProduct Matrix Classical
open NumberField Polynomial Matrix UnitaryBaseChange UnitaryBaseChange.Ct
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryTraceFormula.IdempotentGramDeterminant
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {𝔅 : Type} [Ring 𝔅] [Algebra E 𝔅] [StarRing 𝔅]
  [StarModule E 𝔅] [FiniteDimensional E 𝔅] {N : ℕ} {A : Arc (E := E) 𝔅 N} (q : HermitianMatrixFrame A)
theorem e_rat (b : 𝔅ˣ) : (q.e (rat b)).val = q.x₀.val * (q.α b.val).map (algebraMap E (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) * (q.x₀⁻¹).val := by
  have h1 : (rat (E := E) b).val = (1 : AutomorphicRepresentationsGL.FiniteAdeles₄ E) ⊗ₜ[E] b.val := rfl
  rw [q.e_val, h1, UnitaryBaseChange.MatrixLatticeDatum.Ph_tmul_eq_smul_map, one_smul]
theorem e_rat' (b : 𝔅ˣ) (m : GL (Fin N) E) (hm : q.α b.val = m.val) : q.e (rat b) = q.x₀ * gA m * q.x₀⁻¹ :=
  Units.ext (by rw [e_rat, hm]; rfl)
theorem symm_star₂ (y : SimpleTraceFormula.GF E N) : q.e.symm (star y) = star (q.e.symm y) := q.e.injective (by rw [q.e_star]; simp)
def ofM (m : GL (Fin N) E) : 𝔅ˣ := Units.map q.α.symm.toRingEquiv.toRingHom.toMonoidHom m
theorem ofM_val (m : GL (Fin N) E) : q.α (ofM q m).val = m.val := q.α.apply_symm_apply _
theorem conjTranspose_inv_form : (q.D⁻¹).valᴴ = (q.D⁻¹).val := by
  have : (q.D⁻¹).valᴴ * q.D.val = 1 := by
    rw [← q.herm, ← conjTranspose_mul, Units.mul_inv, conjTranspose_one]
  calc _ = (q.D⁻¹).valᴴ * q.D.val * (q.D⁻¹).val := by rw [mul_assoc, Units.mul_inv, mul_one]
    _ = _ := by rw [this, one_mul]
theorem herm_of {x : 𝔅} (h : star x = x) : (q.D.val * q.α x)ᴴ = q.D.val * q.α x := by
  have e := q.adj x
  rw [h] at e
  rw [conjTranspose_mul, q.herm]
  calc _ = q.D.val * ((q.D⁻¹).val * (q.α x)ᴴ * q.D.val) := by rw [← mul_assoc, ← mul_assoc, Units.mul_inv, one_mul]
    _ = _ := by rw [← e]
theorem re_ofM (hN : 0 < N) {P : E[X]} (hP : IsUnitCircleSeparable N P) (γ₀ : GL (Fin N) E) (hc : γ₀.val.charpoly = P) :
    RE A (ofM q γ₀) ∧ minpoly E (ofM q γ₀).val = P := by
  have mp : minpoly E (ofM q γ₀).val = P := by
    rw [← minpoly.algEquiv_eq q.α, ofM_val, TwistedConjugacyHermitianForms.mp_eq _ (hc ▸ hP.2.2.1), hc]
  refine ⟨⟨⟨by rw [mp]; exact hP.2.2.1, by rw [mp]; exact hP.2.1⟩, fun i z hz => hP.2.2.2 (A.φ i) z ?_⟩, mp⟩
  rw [q.arc, ofM_val, Matrix.coe_units_inv, Matrix.charpoly_units_conj, Matrix.charpoly_map, hc] at hz
  exact hz
end UnitaryTraceFormula.IdempotentGramDeterminant
end
end
section
open scoped NumberField TensorProduct Matrix Classical ComplexConjugate
open NumberField Polynomial Matrix UnitaryBaseChange UnitaryBaseChange.Ct UnitaryBaseChange.UnitaryTorusNorm Finset
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryTraceFormula.IdempotentGramDeterminant
theorem det_gram_eq_pos_mul_prod {N a : ℕ} (gi V : GL (Fin N) ℂ) (S Ψu Ψe πφ Dφ Uφ : Matrix (Fin N) (Fin N) ℂ) (Bφ : Matrix (Fin N) (Fin a) ℂ)
    (Lφ : Matrix (Fin a) (Fin N) ℂ) (l : Fin N → ℝ) (δ : Fin N → ℂ) (Ti : Finset (Fin N))
    (hS : Dφ = gi.valᴴ * S * gi.val) (hU : Uφ = (gi⁻¹).val * Ψu * gi.val)
    (hl : V.valᴴ * (S * Ψu) * V.val = diagonal fun r => (l r : ℂ)) (hπ : gi.val * πφ = Ψe * gi.val)
    (hΨ : (V⁻¹).val * Ψe = diagonal δ * (V⁻¹).val) (hB : Bφ = πφ * Bφ) (hLB : Lφ * Bφ = 1)
    (hδ : ∀ r ∉ Ti, δ r = 0) (hc : Ti.card = a) :
    ∃ c : ℝ, 0 < c ∧ (Bφᴴ * (Dφ * Uφ) * Bφ).det = ((c * ∏ r ∈ Ti, l r : ℝ) : ℂ) := by
  let C := (V⁻¹).val * gi.val * Bφ
  have k1 : Dφ * Uφ = gi.valᴴ * (S * Ψu) * gi.val := by
    rw [hS, hU]; simp only [Matrix.mul_assoc, Units.mul_inv_cancel_left]
  have k2 : S * Ψu = (V⁻¹).valᴴ * diagonal (fun r => (l r : ℂ)) * (V⁻¹).val := by
    calc S * Ψu = ((V⁻¹).valᴴ * V.valᴴ) * (S * Ψu) * (V.val * (V⁻¹).val) := by
          rw [← conjTranspose_mul, Units.mul_inv, conjTranspose_one, Matrix.one_mul, Matrix.mul_one]
      _ = (V⁻¹).valᴴ * (V.valᴴ * (S * Ψu) * V.val) * (V⁻¹).val := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hl]
  have e1 : Bφᴴ * (Dφ * Uφ) * Bφ = Cᴴ * diagonal (fun r => (l r : ℂ)) * C := by
    rw [k1, k2]; simp only [C, conjTranspose_mul, Matrix.mul_assoc]
  have hLC : (Lφ * (gi⁻¹).val * V.val) * C = 1 := by
    simp only [C, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc V.val (V⁻¹).val, Units.mul_inv, Matrix.one_mul, ← Matrix.mul_assoc (gi⁻¹).val gi.val,
      Units.inv_mul, Matrix.one_mul, hLB]
  have k3 : C = diagonal δ * C := by
    calc (V⁻¹).val * gi.val * Bφ = (V⁻¹).val * (gi.val * πφ) * Bφ := by
          conv_lhs => rw [hB]
          simp only [Matrix.mul_assoc]
      _ = (V⁻¹).val * (Ψe * gi.val) * Bφ := by rw [hπ]
      _ = diagonal δ * ((V⁻¹).val * gi.val * Bφ) := by
          rw [← Matrix.mul_assoc (V⁻¹).val, hΨ]; simp only [Matrix.mul_assoc]
  have hT : ∀ r ∉ Ti, ∀ k, C r k = 0 := fun r hr k => by
    rw [k3, diagonal_mul, hδ r hr, zero_mul]
  obtain ⟨c, c0, hd⟩ := gram_sign C _ hLC Ti hT hc l
  exact ⟨c, c0, by rw [e1, hd]⟩
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {𝔅 : Type} [Ring 𝔅] [Algebra E 𝔅] [StarRing 𝔅]
  [StarModule E 𝔅] [FiniteDimensional E 𝔅] {N : ℕ} (A : Arc (E := E) 𝔅 N) {γ : 𝔅ˣ} (T : CMFieldProductDecomposition (E := E) (N := N) γ)
theorem eval_tau {K : Type} [Field K] [Algebra E K] (φ : E →+* ℂ) (τ : K →+* ℂ) (hτ : ∀ c, τ (algebraMap E K c) = φ c)
    (p : E[X]) (x : K) : (p.map φ).eval (τ x) = τ (aeval x p) := by
  rw [eval_map, aeval_def, hom_eval₂]; congr 1; exact (RingHom.ext hτ).symm
theorem card_filter_eq_natDegree_AS (hr : RE A γ) (β : A.I × Fin N ≃ Σ j, InfinitePlace (T.K j)) (τ : ∀ p, T.K (β p).1 →+* ℂ)
    (hφ : ∀ p c, τ p (algebraMap E _ c) = A.φ p.1 c) (hinj : ∀ i, Function.Injective fun b => τ (i, b) (T.g (β (i, b)).1))
    (i : A.I) (S : Finset T.J) : (univ.filter fun r => (β (i, r)).1 ∈ S).card = (ComponentMinpolyProduct T S).natDegree := by
  have le : ∀ S' : Finset T.J, (univ.filter fun r => (β (i, r)).1 ∈ S').card ≤ (ComponentMinpolyProduct T S').natDegree := fun S' => by
    have := card_le_roots ((ComponentMinpolyProduct T S').map (A.φ i)) (Polynomial.map_ne_zero (monic_AS T S').ne_zero)
      (univ.filter fun r => (β (i, r)).1 ∈ S') (fun b => τ (i, b) (T.g (β (i, b)).1)) (hinj i).injOn (fun b hb => by
        rw [IsRoot, eval_tau (A.φ i) (τ (i, b)) (hφ (i, b)), (aeval_AS_eq_zero_iff T S' _).2 (mem_filter.1 hb).2, map_zero])
    rwa [natDegree_map] at this
  have s1 := le S
  have s2 := le Sᶜ
  have c1 : (univ.filter fun r => (β (i, r)).1 ∈ S).card + (univ.filter fun r => (β (i, r)).1 ∈ Sᶜ).card = N := by
    have := Finset.card_filter_add_card_filter_not (s := (univ : Finset (Fin N))) (fun r => (β (i, r)).1 ∈ S)
    simp only [card_univ, Fintype.card_fin] at this
    refine Eq.trans (congrArg₂ (· + ·) rfl ?_) this
    congr 1; ext r; simp
  have c2 : (ComponentMinpolyProduct T S).natDegree + (ComponentMinpolyProduct T Sᶜ).natDegree = N := by
    rw [← natDegree_mul (monic_AS T S).ne_zero (monic_AS T Sᶜ).ne_zero]
    have : ComponentMinpolyProduct T S * ComponentMinpolyProduct T Sᶜ = minpoly E γ.val := by rw [mp_eq T]; exact Finset.prod_mul_prod_compl S (ComponentMinpoly T)
    rw [this, hr.1.2]
  omega
end UnitaryTraceFormula.IdempotentGramDeterminant
end
end
section
open scoped NumberField TensorProduct Matrix Classical ComplexConjugate
open NumberField Polynomial Matrix UnitaryBaseChange UnitaryBaseChange.Ct UnitaryBaseChange.UnitaryTorusNorm Finset
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryTraceFormula.IdempotentGramDeterminant
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {𝔅 : Type} [Ring 𝔅] [Algebra E 𝔅] [StarRing 𝔅]
  [StarModule E 𝔅] [FiniteDimensional E 𝔅] {N : ℕ} {A : Arc (E := E) 𝔅 N}
theorem par_pow (a b : ℕ) (h : Even (a + b)) : (-1 : ℂ) ^ a = (-1) ^ b := by
  have e : (-1 : ℂ) ^ a * (-1) ^ b = 1 := by rw [← pow_add, h.neg_one_pow]
  have e2 : (-1 : ℂ) ^ b * (-1) ^ b = 1 := by rw [← pow_add, ← two_mul, pow_mul]; simp
  calc (-1 : ℂ) ^ a = (-1) ^ a * ((-1) ^ b * (-1) ^ b) := by rw [e2, mul_one]
    _ = (-1) ^ b := by rw [← mul_assoc, e, one_mul]
theorem kapS (q : HermitianMatrixFrame A) (hU : UnitaryLift.Unr E) (hL : InertPlaceStructure) {b : 𝔅ˣ} (hr : RE A b) (T : CMFieldProductDecomposition (E := E) (N := N) b)
    (γ₀ : GL (Fin N) E) (hb : q.α b.val = γ₀.val) (β : A.I × Fin N ≃ Σ j, InfinitePlace (T.K j)) (V : A.I → GL (Fin N) ℂ)
    (τ : ∀ p, T.K (β p).1 →+* ℂ) (hφ : ∀ p c, τ p (algebraMap E _ c) = A.φ p.1 c)
    (hd : ∀ i y, A.ψ i (T.ι y) * (V i).val = (V i).val * diagonal fun r => τ (i, r) (y (β (i, r)).1))
    (hinj : ∀ i, Function.Injective fun r => τ (i, r) (T.g (β (i, r)).1))
    {u : 𝔅ˣ} (su : star u = u) (Pat : Finset (A.I × Fin N))
    (hl : ∀ i, ∃ l : Fin N → ℝ, (∀ r, l r ≠ 0) ∧
      (V i).valᴴ * (A.S i * A.ψ i u.val) * (V i).val = diagonal (fun r => (l r : ℂ)) ∧ ∀ r, (0 < l r ↔ (i, r) ∈ Pat))
    (W : SimpleTraceFormula.GF E N) (γ' : FiniteAdelicUnitaryGroup₂ E N) (hγ : γ'.1 = W * gA γ₀ * W⁻¹)
    (hH : (star W * W).val = (q.D.val * q.α u.val).map (algebraMap E (AutomorphicRepresentationsGL.FiniteAdeles₄ E))) (S : Finset T.J) :
    adelicKappa (ComponentMinpolyProduct T S) γ' = (-1 : ℂ) ^ ((univ.filter fun p => (β p).1 ∈ S) \ Pat).card := by
  choose l l0 hlV hlP using hl
  let e : ∀ j, T.K j := fun j => if j ∈ S then 1 else 0
  let π := q.α (T.ι e)
  have he : e * e = e := funext fun j => by by_cases h : j ∈ S <;> simp [e, h]
  have hπ : π * π = π := by simp only [π]; rw [← map_mul, ← map_mul, he]
  obtain ⟨a, B, L, hBL, hLB⟩ := idem_fac π hπ
  have hAp : ∀ f : E[X], aeval γ₀.val f = q.α (T.ι (aeval T.g f)) := fun f => by
    rw [aeval_ι, ← hb]; exact Polynomial.aeval_algHom_apply q.α.toAlgHom _ _
  have h1 : aeval γ₀.val (ComponentMinpolyProduct T S) * π = 0 := by
    rw [hAp, ← map_mul, ← map_mul]
    have : aeval T.g (ComponentMinpolyProduct T S) * e = 0 := funext fun j => by
      by_cases h : j ∈ S
      · simp only [Pi.mul_apply, aeval_pi, (aeval_AS_eq_zero_iff T S j).2 h, zero_mul, Pi.zero_apply]
      · simp [e, h]
    rw [this, map_zero, map_zero]
  let r : ∀ j, T.K j := fun j => if j ∈ S then 0 else (aeval (T.g j) (ComponentMinpolyProduct T S))⁻¹
  have h2 : 1 - π = q.α (T.ι r) * aeval γ₀.val (ComponentMinpolyProduct T S) := by
    rw [hAp, ← map_mul, ← map_mul, show (1 : Matrix (Fin N) (Fin N) E) = q.α (T.ι 1) by simp, ← map_sub, ← map_sub]
    congr 2; funext j
    by_cases h : j ∈ S
    · simp [e, r, h]
    · have : aeval (T.g j) (ComponentMinpolyProduct T S) ≠ 0 := fun z => h ((aeval_AS_eq_zero_iff T S j).1 z)
      simp only [Pi.sub_apply, Pi.one_apply, e, r, h, if_false, sub_zero, Pi.mul_apply, aeval_pi]
      exact (inv_mul_cancel₀ this).symm
  have hBπ : B = π * B := by rw [← hBL, Matrix.mul_assoc, hLB, Matrix.mul_one]
  let Hm := q.D.val * q.α u.val
  have hG : (Bᴴ * Hm * B)ᴴ = Bᴴ * Hm * B := by
    rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, herm_of q (congrArg Units.val su), Matrix.mul_assoc]
    simp only [Hm, Matrix.mul_assoc]
  let Ti : A.I → Finset (Fin N) := fun i => univ.filter fun r => (β (i, r)).1 ∈ S
  have fs : ∀ (i : A.I) (c : E), A.φ i (star c) = conj (A.φ i c) := fun i c => UnitaryTraceComparison.CMClassFieldTheory.emb_star _ c
  have mapH : ∀ (i : A.I) {m n : ℕ} (M : Matrix (Fin m) (Fin n) E), (Mᴴ).map (A.φ i) = (M.map (A.φ i))ᴴ := by
    intro i m n M; ext x y; simp [fs]
  let δ : A.I → Fin N → ℂ := fun i r => τ (i, r) (e (β (i, r)).1)
  have hδ : ∀ i r, δ i r = if r ∈ Ti i then 1 else 0 := fun i r => by
    by_cases h : (β (i, r)).1 ∈ S <;> simp [δ, e, Ti, h]
  have hΨ : ∀ i, (V i)⁻¹.val * A.ψ i (T.ι e) = diagonal (δ i) * (V i)⁻¹.val := fun i => by
    have : (V i)⁻¹.val * (A.ψ i (T.ι e) * (V i).val) * (V i)⁻¹.val = (V i)⁻¹.val * A.ψ i (T.ι e) := by
      rw [Matrix.mul_assoc, Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]
    rw [← this, hd i e, ← Matrix.mul_assoc (V i)⁻¹.val, Units.inv_mul, Matrix.one_mul]
  have hπφ : ∀ i, (q.gi i).val * π.map (A.φ i) = A.ψ i (T.ι e) * (q.gi i).val := fun i => by
    rw [q.arc]; simp [Matrix.mul_assoc]; rfl
  have hUi : ∀ i, (q.α u.val).map (A.φ i) = (q.gi i)⁻¹.val * A.ψ i u.val * (q.gi i).val := fun i => by
    rw [q.arc]; simp [Matrix.mul_assoc]
  have hc : ∀ i, (Ti i).card = a := fun i => by
    have t1 : π.trace = a := by rw [← hBL, trace_fac B L hLB]
    have t2 : (π.map (A.φ i)).trace = A.φ i π.trace := by simp [Matrix.trace, map_sum]
    have t3 : π.map (A.φ i) = (q.gi i)⁻¹.val * (A.ψ i (T.ι e) * (q.gi i).val) := by
      rw [← hπφ, ← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul]
    have t4 : A.ψ i (T.ι e) = (V i).val * (diagonal (δ i) * (V i)⁻¹.val) := by
      rw [← Matrix.mul_assoc, ← hd]; simp [Matrix.mul_assoc]
    have t5 : (a : ℂ) = ((Ti i).card : ℂ) := by
      rw [← map_natCast (A.φ i) a, ← t1, ← t2, t3, Matrix.trace_mul_comm, Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one, t4,
        Matrix.trace_mul_comm, Matrix.mul_assoc, Units.inv_mul, Matrix.mul_one, trace_diagonal,
        Finset.sum_congr rfl fun r _ => hδ i r, Finset.sum_boole]
      simp
    exact_mod_cast t5.symm
  have infi : ∀ i, ∃ c : ℝ, 0 < c ∧ A.φ i (Bᴴ * Hm * B).det = ((c * ∏ r ∈ Ti i, l i r : ℝ) : ℂ) := fun i => by
    obtain ⟨c, c0, hcd⟩ := det_gram_eq_pos_mul_prod (q.gi i) (V i) (A.S i) (A.ψ i u.val) (A.ψ i (T.ι e)) (π.map (A.φ i))
      (q.D.val.map (A.φ i)) ((q.α u.val).map (A.φ i)) (B.map (A.φ i)) (L.map (A.φ i)) (l i) (δ i) (Ti i) (q.sgn i).symm
      (hUi i) (hlV i) (hπφ i) (hΨ i) (by rw [← Matrix.map_mul, ← hBπ])
      (by rw [← Matrix.map_mul, hLB, Matrix.map_one _ (map_zero _) (map_one _)]) (fun r hr => by rw [hδ, if_neg hr]) (hc i)
    refine ⟨c, c0, ?_⟩
    rw [RingHom.map_det, RingHom.mapMatrix_apply, Matrix.map_mul, Matrix.map_mul, mapH, ← hcd, Matrix.map_mul]
  obtain ⟨i₀, -⟩ := A.bij.2 (Classical.arbitrary (InfinitePlace E))
  have h0 : (Bᴴ * Hm * B).det ≠ 0 := fun z => by
    obtain ⟨c, c0, hcd⟩ := infi i₀
    rw [z, map_zero] at hcd
    have := Complex.ofReal_eq_zero.1 hcd.symm
    exact mul_ne_zero c0.ne' (Finset.prod_ne_zero_iff.2 fun r _ => l0 i₀ r) this
  have ha : (ComponentMinpolyProduct T S).natDegree = a := (card_filter_eq_natDegree_AS A T hr β τ hφ hinj i₀ S).symm.trans (hc i₀)
  rw [adelicKappa_eq_neg_one_pow hU hL (ComponentMinpolyProduct T S) ha γ₀ W γ' hγ Hm hH B L π _ hBL hLB h1 h2 hG h0]
  set t := (Bᴴ * Hm * B).det
  let k : A.I → ℕ := fun i => ((Ti i).filter fun r => l i r < 0).card
  have hk : ∀ i, (A.φ i t).re < 0 ↔ Odd (k i) := fun i => by
    obtain ⟨c, c0, hcd⟩ := infi i
    have ps := prod_sign (Ti i) (l i) fun r _ => l0 i r
    rw [hcd, Complex.ofReal_re]
    rcases Nat.even_or_odd (k i) with ev | od
    · rw [ev.neg_one_pow, mul_one] at ps
      exact iff_of_false (not_lt.2 (mul_pos c0 ps).le) (Nat.not_odd_iff_even.2 ev)
    · rw [od.neg_one_pow, mul_neg_one, neg_pos] at ps
      exact iff_of_true (mul_neg_of_pos_of_neg c0 ps) od
  have e1 : (univ.filter fun v : InfinitePlace E => (v.embedding t).re < 0).card = (univ.filter fun i => Odd (k i)).card := by
    symm
    refine Finset.card_bij (fun i _ => InfinitePlace.mk (A.φ i)) (fun i hi => ?_) (fun i _ j _ h => A.bij.1 h) (fun v hv => ?_)
    · simp only [mem_filter, mem_univ, true_and] at hi ⊢
      rw [re_mk]; exact (hk i).2 hi
    · obtain ⟨i, rfl⟩ := A.bij.2 v
      refine ⟨i, ?_, rfl⟩
      simp only [mem_filter, mem_univ, true_and] at hv ⊢
      rw [re_mk] at hv; exact (hk i).1 hv
  have e2 : ∑ i, k i = ((univ.filter fun p => (β p).1 ∈ S) \ Pat).card := by
    rw [← UnitaryBaseChange.Ct.sum_cN_eq_card (Equiv.refl (A.I × Fin N))]
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold UnitaryBaseChange.Ct.cN
    show ((Ti i).filter fun r => l i r < 0).card = _
    congr 1; ext r
    simp only [Ti, mem_filter, mem_univ, true_and, mem_sdiff, Equiv.refl_apply]
    rw [← hlP i r, not_lt]
    exact and_congr_right fun _ => ⟨le_of_lt, fun h => lt_of_le_of_ne h (l0 i r)⟩
  rw [e1]
  apply par_pow
  rw [← e2, Nat.even_add]
  exact (Finset.even_sum_iff_even_card_odd k).symm
end UnitaryTraceFormula.IdempotentGramDeterminant
end
end
section
open scoped NumberField TensorProduct Matrix Classical
open NumberField Polynomial Matrix UnitaryBaseChange UnitaryBaseChange.Ct UnitaryBaseChange.UnitaryTorusNorm Finset
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryTraceFormula
namespace IdempotentGramDeterminant
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {𝔅 : Type} [Ring 𝔅] [Algebra E 𝔅] [StarRing 𝔅]
  [StarModule E 𝔅] [FiniteDimensional E 𝔅] {N : ℕ} {A : Arc (E := E) 𝔅 N} (q : HermitianMatrixFrame A)
theorem h0_ex (z₀ γ₀ : GL (Fin N) E) (hz1 : z₀.valᴴ = z₀.val) (hz2 : γ₀.valᴴ * z₀.val * γ₀.val = z₀.val) :
    star (ofM q (q.D⁻¹ * z₀)) = ofM q (q.D⁻¹ * z₀) ∧ IsStarConjFixed (ofM q γ₀) (ofM q (q.D⁻¹ * z₀)) := by
  constructor
  · apply Units.ext; apply q.α.injective
    rw [Units.coe_star, q.adj, ofM_val, Units.val_mul, conjTranspose_mul, hz1, conjTranspose_inv_form]
    simp [Matrix.mul_assoc]
  · apply Units.ext; apply q.α.injective
    simp only [IsStarConjFixed, Units.val_mul, Units.coe_star, map_mul, q.adj, ofM_val]
    simp only [Matrix.mul_assoc, Units.mul_inv_cancel_left]
    first | rw [hz2] | rw [← Matrix.mul_assoc (γ₀.val)ᴴ, hz2] | rw [← Matrix.mul_assoc (γ₀.val)ᴴ, ← Matrix.mul_assoc (γ₀.val)ᴴ, hz2]

def toM (c : 𝔅ˣ) : GL (Fin N) E := Units.map q.α.toRingEquiv.toRingHom.toMonoidHom c
theorem toM_val (c : 𝔅ˣ) : (toM q c).val = q.α c.val := rfl
theorem ofM_toM (c : 𝔅ˣ) : ofM q (toM q c) = c := Units.ext (q.α.symm_apply_apply _)
theorem ofM_mul (m m' : GL (Fin N) E) : ofM q (m * m') = ofM q m * ofM q m' := map_mul _ _ _
theorem ofM_inv (m : GL (Fin N) E) : ofM q m⁻¹ = (ofM q m)⁻¹ := map_inv _ _
theorem charpoly_gA (m : GL (Fin N) E) : (gA m).val.charpoly = m.val.charpoly.map (algebraMap E (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) :=
  Matrix.charpoly_map _ _
end IdempotentGramDeterminant
end UnitaryTraceFormula
end
end
section
open scoped NumberField TensorProduct Matrix Classical
open NumberField Polynomial Matrix UnitaryBaseChange UnitaryBaseChange.Ct UnitaryBaseChange.UnitaryTorusNorm Finset
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryTraceFormula
namespace IdempotentGramDeterminant
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {𝔅 : Type} [Ring 𝔅] [Algebra E 𝔅] [StarRing 𝔅]
  [StarModule E 𝔅] [FiniteDimensional E 𝔅] {N : ℕ} {A : Arc (E := E) 𝔅 N} (q : HermitianMatrixFrame A)
theorem rationalClasses_at (hInertPlaceStructure : InertPlaceStructure) (hAdelicGroupProperties : SimpleTraceFormula.AdelicGroupProperties) (hN : 0 < N) (hU : UnitaryLift.Unr E) (hL : A.Land) (P : E[X]) (γ' : FiniteAdelicUnitaryGroup₂ E N)
    (hP : IsUnitCircleSeparable N P) (hγ' : HasRationalCharpoly P γ') :
    let C := {c : ConjClasses (UnitarySubgroupOfUnits 𝔅) | RE A c.out.1 ∧ ∃ g ∈ FiniteAdelicUnitaryGroup₂ E N, γ'.1 = g⁻¹ * q.e (rat c.out.1) * g}
    C.Finite ∧ (C.ncard : ℂ) = (2 : ℂ)⁻¹ ^ (UniqueFactorizationMonoid.normalizedFactors P).card *
      ∑ᶠ p ∈ {p : E[X] × E[X] | p.1.Monic ∧ p.2.Monic ∧ p.1 * p.2 = P},
        (∏ i, (cS N p.1.natDegree (A.p i) : ℂ)) * adelicKappa p.1 γ' := by
  intro C
  obtain ⟨γ₀, z₀, hc, hz1, hz2⟩ := TwistedConjugacyHermitianForms.exRat hN hP
  obtain ⟨hre, hmp⟩ := re_ofM q hN hP γ₀ hc
  obtain ⟨s0, f0⟩ := h0_ex q z₀ γ₀ hz1 hz2
  set b := ofM q γ₀ with hbdef
  set h₀ := ofM q (q.D⁻¹ * z₀)
  have sep : γ₀.val.charpoly.Separable := hc ▸ hP.2.2.1
  obtain ⟨y, hy⟩ := TwistedConjugacyHermitianForms.exists_adelic_conj_of_charpoly_eq hAdelicGroupProperties hN γ₀ sep γ'.1 (by rw [hγ', hc])
  let X : FiniteAdelicUnits₃ E 𝔅 := q.e.symm (y * q.x₀⁻¹)
  have erb : q.e (rat b) = q.x₀ * gA γ₀ * q.x₀⁻¹ := e_rat' q b γ₀ (ofM_val q γ₀)
  have hX : q.e.symm γ'.1 = X * rat b * X⁻¹ := by
    apply q.e.injective
    rw [q.e.apply_symm_apply, map_mul, map_mul, map_inv, erb]
    simp only [X, q.e.apply_symm_apply]
    rw [hy]; group
  have uγ : star (q.e.symm γ'.1) * q.e.symm γ'.1 = 1 := by
    have : star γ'.1 * γ'.1 = 1 := γ'.2
    rw [← symm_star₂, ← map_mul, this, map_one]
  have f1 : IsStarConjFixed (rat b) (star X * X) := by
    have := (show IsStarConjFixed (q.e.symm γ'.1) 1 by rw [IsStarConjFixed, mul_one, uγ]).tr X
    rw [hX] at this
    simpa [mul_assoc] using this
  have s1 : star (star X * X) = star X * X := by rw [star_mul, star_star]
  have hC : C = {c : ConjClasses (UnitarySubgroupOfUnits 𝔅) | RE A c.out.1 ∧ rel E 𝔅 (c.out.1, 1) (b, star X * X)} := by
    ext c
    simp only [C, Set.mem_setOf_eq]
    refine and_congr_right fun hcr => ⟨fun ⟨g, hg, e⟩ => ?_, fun ⟨b', x', h1, h2, h3⟩ => ?_⟩
    · set G := q.e.symm g
      have uG : star G * G = 1 := by
        have : star g * g = 1 := hg
        rw [← symm_star₂, ← map_mul, this, map_one]
      have e2 : q.e.symm γ'.1 = G⁻¹ * rat c.out.1 * G := by
        rw [e, map_mul, map_mul, map_inv, q.e.symm_apply_apply]
      have rb : rat (E := E) b = (G * X)⁻¹ * rat c.out.1 * (G * X) := by
        have h' := hX.symm.trans e2
        calc rat (E := E) b = X⁻¹ * (X * rat b * X⁻¹) * X := by group
          _ = _ := by rw [h']; group
      have cpe : (toM q c.out.1).val.charpoly = γ₀.val.charpoly := by
        apply Polynomial.map_injective _ (algebraMap E (AutomorphicRepresentationsGL.FiniteAdeles₄ E)).injective
        rw [← charpoly_gA, ← charpoly_gA]
        have e3 := congrArg q.e rb
        rw [erb, map_mul, map_mul, map_inv, e_rat' q c.out.1 (toM q c.out.1) rfl] at e3
        have e4 : gA γ₀ = (q.x₀⁻¹ * q.e (G * X) * q.x₀)⁻¹ * gA (toM q c.out.1) * (q.x₀⁻¹ * q.e (G * X) * q.x₀) := by
          calc gA γ₀ = q.x₀⁻¹ * (q.x₀ * gA γ₀ * q.x₀⁻¹) * q.x₀ := by group
            _ = _ := by rw [e3]; group
        set Y := q.x₀⁻¹ * q.e (G * X) * q.x₀
        rw [e4, Units.val_mul, Units.val_mul, Matrix.coe_units_inv, Matrix.charpoly_units_conj']
      obtain ⟨w, hw⟩ := TwistedConjugacyHermitianForms.exists_conj_of_charpoly_eq₂ hN (toM q c.out.1) γ₀ cpe (cpe ▸ sep)
      refine ⟨(ofM q w)⁻¹, G * X, ?_, rb, ?_⟩
      · show b = (ofM q w)⁻¹⁻¹ * c.out.1 * (ofM q w)⁻¹
        rw [hbdef, hw, ofM_mul, ofM_mul, ofM_inv, ofM_toM, inv_inv]
      · show star X * X = star (G * X) * 1 * (G * X)
        rw [mul_one, star_mul, mul_assoc, ← mul_assoc (star G), uG, one_mul]
    · refine ⟨q.e (x' * X⁻¹), ?_, ?_⟩
      · change star (q.e (x' * X⁻¹)) * q.e (x' * X⁻¹) = 1
        rw [← q.e_star, ← map_mul]
        have h3' : star x' * x' = star X * X := by rw [show (star X * X : FiniteAdelicUnits₃ E 𝔅) = _ from h3, mul_one]
        have : star (x' * X⁻¹) * (x' * X⁻¹) = 1 := by
          rw [star_mul, mul_assoc, ← mul_assoc (star x'), h3', star_inv]; group
        rw [this, map_one]
      · have e5 : γ'.1 = q.e (q.e.symm γ'.1) := (q.e.apply_symm_apply _).symm
        rw [e5, hX, show (rat (E := E) b) = x'⁻¹ * rat c.out.1 * x' from h2]
        have : X * (x'⁻¹ * rat c.out.1 * x') * X⁻¹ = (x' * X⁻¹)⁻¹ * rat c.out.1 * (x' * X⁻¹) := by group
        rw [this, map_mul, map_mul, map_inv]
  obtain ⟨T, hTJ⟩ := TwistedConjugacyHermitianForms.exTorC A hN hre.1 hre.2
  obtain ⟨β, V, τ, m, Pat, hφ, hd, hinj, k1, k2⟩ := coreP A T hN hU hre.1 s0 f0 s1 f1
  let valid : Finset (A.I × Fin N) → Prop := fun Q => ∀ j, Even ((Q.filter fun p => (β p).1 = j).card + m j)
  obtain ⟨hn, hfin⟩ := cntG hL hre (x := X) rfl Pat valid k1 fun u hu => ⟨(k2 u hu).1, (k2 u hu).2.1, fun i => by
    obtain ⟨l, l0, el, pl⟩ := (k2 u hu).2.2 i
    exact congruent_iff_card_filter_eq i (V i) u.val l l0 el (Pat u) pl⟩
  rw [hC]
  refine ⟨hfin, ?_⟩
  rw [hn]
  let W₀ : ∀ j, InfinitePlace (T.K j) := fun j => Classical.arbitrary _
  let R : ∀ j, Finset (InfinitePlace (T.K j)) := fun j => if Odd (m j) then {W₀ j} else ∅
  have hQ₀ : valid (univ.filter fun p => (β p).2 ∈ R (β p).1) := fun j => by
    rw [card_beta β R j]
    by_cases h : Odd (m j)
    · simp only [R, if_pos h, card_singleton]; exact (odd_one.add_odd h)
    · simp only [R, if_neg h, card_empty, zero_add]; exact Nat.not_odd_iff_even.1 h
  obtain ⟨u₀, hu₀, -⟩ := k1 _ hQ₀
  have hu := hu₀
  obtain ⟨su₀, -, k, hk, hku⟩ := hu
  let Wm : SimpleTraceFormula.GF E N := q.e (X * k) * q.x₀
  have hγW : γ'.1 = Wm * gA γ₀ * Wm⁻¹ := by
    have e5 : γ'.1 = q.e (q.e.symm γ'.1) := (q.e.apply_symm_apply _).symm
    have hk' : X * rat b * X⁻¹ = (X * k) * rat b * (X * k)⁻¹ := by
      have : k * rat b * k⁻¹ = rat b := by rw [hk.eq]; group
      calc X * rat b * X⁻¹ = X * (k * rat b * k⁻¹) * X⁻¹ := by rw [this]
        _ = _ := by group
    rw [e5, hX, hk', map_mul, map_mul, map_inv, erb]
    simp only [Wm]; group
  have hH : (star Wm * Wm).val = (q.D.val * q.α u₀.val).map (algebraMap E (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) := by
    have e1 : star (X * k) * (X * k) = rat u₀ := by rw [hku, star_mul]; group
    have e2 : star Wm * Wm = star q.x₀ * q.e (rat u₀) * q.x₀ := by
      rw [← e1, map_mul, q.e_star]; simp only [Wm, star_mul]; group
    rw [e2, Units.val_mul, Units.val_mul, e_rat, Units.coe_star, Matrix.star_eq_conjTranspose]
    simp only [Matrix.mul_assoc]
    rw [Units.inv_mul, Matrix.mul_one, ← Matrix.mul_assoc, q.nrm, Matrix.map_mul]
  have hkap : ∀ S, adelicKappa (ComponentMinpolyProduct T S) γ' = (-1 : ℂ) ^ ((univ.filter fun p => (β p).1 ∈ S) \ Pat u₀).card := fun S =>
    kapS q hU hInertPlaceStructure hre T γ₀ (ofM_val q γ₀) β V τ hφ hd hinj su₀ (Pat u₀) (k2 u₀ hu₀).2.2 Wm γ' hγW hH S
  have cmb := comb (fun p => (β p).1) A.p m (Pat u₀) (k2 u₀ hu₀).1 (fun S => (ComponentMinpolyProduct T S).natDegree)
    fun S i => card_filter_eq_natDegree_AS A T hre β τ hφ hinj i S
  have cmbC := congrArg (Int.cast : ℤ → ℂ) cmb
  push_cast at cmbC
  rw [Finset.powerset_univ] at cmbC
  have hnc : {Q : Finset (A.I × Fin N) | (∀ i, (univ.filter fun r => (i, r) ∈ Q).card = A.p i) ∧ valid Q}.ncard =
      ((univ : Finset (Finset (A.I × Fin N))).filter fun Q => (∀ i, (univ.filter fun r => (i, r) ∈ Q).card = A.p i) ∧
        ∀ j, Even ((Q.filter fun x => (β x).1 = j).card + m j)).card := by
    rw [← Set.ncard_coe_finset]; congr 1; ext Q; simp [valid]
  have hr : (UniqueFactorizationMonoid.normalizedFactors P).card = Fintype.card T.J := by rw [← hmp, hTJ]
  have hF : {p : E[X] × E[X] | p.1.Monic ∧ p.2.Monic ∧ p.1 * p.2 = P} =
      (((univ : Finset (Finset T.J)).image fun S => (ComponentMinpolyProduct T S, ComponentMinpolyProduct T Sᶜ) : Finset _) : Set (E[X] × E[X])) := by
    rw [← hmp]; exact fac_eq T
  rw [hnc, hr, hF, finsum_mem_coe_finset, Finset.sum_image fun S _ S' _ e => AS_injective T (congrArg Prod.fst e)]
  have e6 : ∀ S ∈ (univ : Finset (Finset T.J)), (∏ i, (cS N (ComponentMinpolyProduct T S, ComponentMinpolyProduct T Sᶜ).1.natDegree (A.p i) : ℂ)) *
      adelicKappa (ComponentMinpolyProduct T S, ComponentMinpolyProduct T Sᶜ).1 γ' = (∏ i, (cS N (ComponentMinpolyProduct T S).natDegree (A.p i) : ℂ)) *
        (-1) ^ ((univ.filter fun x => (β x).1 ∈ S) \ Pat u₀).card := fun S _ => by
    rw [hkap S]
  rw [Finset.sum_congr rfl e6, ← cmbC, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ two_ne_zero, one_pow, one_mul]
end IdempotentGramDeterminant
theorem rationalClassesInAdelicClass_holds : RationalClassesInAdelicClass := by
  intro hIn hLM E _ _ _ N 𝔅 _ _ _ _ _ A q hN hU P γ' hP hγ'
  obtain ⟨-, hInertPlaceStructure, -, hAdelicGroupProperties, -, -⟩ := hIn
  exact IdempotentGramDeterminant.rationalClasses_at q hInertPlaceStructure hAdelicGroupProperties hN hU (hLM E 𝔅 N A hN hU ⟨q.α⟩) P γ' hP hγ'
end UnitaryTraceFormula
end
end
