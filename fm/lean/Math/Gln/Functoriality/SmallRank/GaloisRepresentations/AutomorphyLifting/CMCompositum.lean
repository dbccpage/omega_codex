import Gln.Functoriality.SmallRank.Statements.AutomorphyLifting.GlobalHypotheses
import Gln.Functoriality.SmallRank.GaloisRepresentations.AutomorphyLifting.Descent
import Gln.Functoriality.SmallRank.GaloisRepresentations.AutomorphyLifting.HeckeOperators

open scoped NumberField Pointwise Matrix
open IsDedekindDomain CharactersWithLocalConditions NumberField IntermediateField

namespace AutomorphyLiftingStatement

lemma isCMField_sup_of_totallyReal_imaginaryQuadratic {F E₀ : Fld} (hF : TR F) (hE : ImaginaryQuadratic E₀) :
    FiniteDimensional ℚ ↥(F ⊔ E₀) ∧ IsCMField ↥(F ⊔ E₀) := by
  obtain ⟨d, δ, hd, hδ, rfl⟩ := hE
  have := hF.1; have := hF.2; have := fd_adjoin δ
  refine ⟨finiteDimensional_sup _ _, ?_⟩
  have key : ∀ z : ℂ, z ^ 2 = -(d : ℂ) → (starRingEnd ℂ) z ≠ z := fun z hz h => by
    obtain ⟨x, rfl⟩ := Complex.conj_eq_iff_real.1 h
    have h2 : x ^ 2 = -(d : ℝ) := by exact_mod_cast hz
    have : (0 : ℝ) < d := by exact_mod_cast hd
    nlinarith [sq_nonneg x]
  rw [← restrictScalars_adjoin_eq_sup]
  change IsCMField ↥(F⟮δ⟯)
  have hint : IsIntegral F δ := (Algebra.IsIntegral.isIntegral (R := ℚ) δ).tower_top
  have hδ' : (AdjoinSimple.gen F δ) ^ 2 = -(d : F⟮δ⟯) := Subtype.ext (by simpa using hδ)
  have : IsTotallyComplex ↥(F⟮δ⟯) := ⟨fun w => by
    rw [← InfinitePlace.not_isReal_iff_isComplex, InfinitePlace.isReal_iff]
    intro h
    exact key (w.embedding (AdjoinSimple.gen F δ)) (by rw [← map_pow, hδ']; simp)
      (RingHom.congr_fun h _)⟩
  have : Algebra.IsQuadraticExtension F ↥(F⟮δ⟯) := ⟨by
    have h1 : Module.finrank F F⟮δ⟯ ≤ 2 := by
      rw [adjoin.finrank hint]
      have := minpoly.min F δ (p := Polynomial.X ^ 2 + Polynomial.C (d : F))
        (Polynomial.monic_X_pow_add_C _ two_ne_zero) (by simp [hδ])
      rw [Polynomial.degree_X_pow_add_C two_pos] at this
      exact Polynomial.natDegree_le_iff_degree_le.2 this
    have h2 : Module.finrank F F⟮δ⟯ ≠ 1 := fun h => by
      obtain ⟨x, hx⟩ := mem_bot.1 (finrank_adjoin_simple_eq_one_iff.1 h)
      have := nf F
      obtain ⟨φ⟩ : Nonempty (F →+* ℂ) := inferInstance
      have hx2 : x ^ 2 = -(d : F) := (algebraMap F Qb).injective (by
        rw [map_pow, hx, hδ, map_neg, map_natCast])
      exact key (φ x) (by rw [← map_pow, hx2]; simp)
        (RingHom.congr_fun (IsTotallyReal.complexEmbedding_isReal φ) x)
    have := adjoin.finiteDimensional hint
    have h3 : 0 < Module.finrank F F⟮δ⟯ := Module.finrank_pos
    omega⟩
  have := nf F
  have := adjoin.finiteDimensional hint
  have : NumberField ↥(F⟮δ⟯) := NumberField.of_module_finite F _
  exact IsCMField.ofCMExtension F _

namespace World
variable {m J : ℕ} {Q : ℕ → ℕ} {W : World m}

lemma good_act (H : W.Inputs J Q) (σ : ℂ ≃+* ℂ) {K F E₀ : Fld} {π : W.Cusp} (hπ : W.RC F E₀ π)
    (h : W.Good K F E₀ π) : W.Good K F E₀ (W.act σ π) := by
  obtain ⟨l, _, ι, Pi, hPi, e⟩ := h
  obtain ⟨h1, h2, -⟩ := H.compat.act_rc σ _ _ _ hPi
  exact ⟨l, inferInstance, ι.trans σ, _, h1, ((((H.compat.act_rc σ _ _ _ hπ).2.1 l ι).symm.mono
    (Gal_anti (sup_le_sup_right le_sup_right _))).trans e).trans (h2 l ι)⟩

lemma inSteinbergTypeClass_act (H : W.Inputs J Q) {D : Data} (hD : D.Ok m) {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ (D.t 0 * D.t 1)) (σ : ℂ ≃ₐ[CellEstimates.HeckeCongruences.cyc ζ] ℂ) {π : W.Cusp}
    (h : W.InSteinbergTypeClass D π) : W.InSteinbergTypeClass D (W.act σ.toRingEquiv π) := by
  obtain ⟨h1, -, h2, h3⟩ := H.compat.act_rc σ.toRingEquiv _ _ _ h.1
  refine ⟨h1, h2 h.2.1, fun P hP hS => (h3 P).2.1 (h.2.2.1 P hP hS), fun i => ?_,
    fun P hP hS hw => (h3 P).1 (h.2.2.2.2 P hP hS hw)⟩
  have := (h3 _).2.2 _ _ (h.2.2.2.1 i)
  convert this using 2 with x
  have : NeZero (D.t 0 * D.t 1) := ⟨mul_ne_zero (hD.tp 0).ne_zero (hD.tp 1).ne_zero⟩
  have h4 : ((D.θ i x : ℂˣ) : ℂ) ^ D.t i = 1 := by
    rw [← Units.val_pow_eq_pow_val, (hD.tame i).2.1 x, Units.val_one]
  have h5 : ((D.θ i x : ℂˣ) : ℂ) ^ (D.t 0 * D.t 1) = 1 := by
    fin_cases i
    · rw [pow_mul]; exact (congrArg (· ^ _) h4).trans (one_pow _)
    · rw [pow_mul']; exact (congrArg (· ^ _) h4).trans (one_pow _)
  obtain ⟨k, -, hk⟩ := hζ.eq_pow_of_pow_eq_one h5
  have h6 : σ ζ = ζ := σ.commutes ⟨ζ, Algebra.self_mem_adjoin_singleton ℤ ζ⟩
  apply Units.ext
  change _ = σ _
  rw [← hk, map_pow, h6]

theorem cor64 (H : W.Inputs J Q) (hm : m.Prime) {X : Fld → Prop} (h93 : W.CongruentBaseChangeTransfer J Q X)
    (D : Data) (F K Kt : Fld)
    (hD : D.Ok m) (hB : Bounds m J Q D F K Kt) (hX : X (K ⊔ D.F ⊔ D.E₀))
    [NumberField ↥(D.F ⊔ D.E₀)]
    [IsCMField ↥(D.F ⊔ D.E₀)] (C : AdConj ↥(D.F ⊔ D.E₀)) (V : Finset (Pl ↥(D.F ⊔ D.E₀)))
    (hV0 : V.Nonempty)
    (hV : ∀ v ∈ V, conjPlace _ v ≠ v ∧ ∀ P : Ideal Zb, P.IsMaximal →
      P.under (𝓞 ↥(D.F ⊔ D.E₀)) = v.asIdeal → ¬ IsOverSetOrRamified D.F D.S₁ P ∧ ∀ i, ¬ Same D.F (D.w i) P)
    (hG : Generates C V)
    (ht : ∀ i, m + 1 < D.t i ∧ ¬ (D.t i : ℤ) ∣ discr ↥(D.F ⊔ D.E₀) ∧ ∀ w ∈ V,
      (Ideal.absNorm w.asIdeal ^ m - 1) / (Ideal.absNorm w.asIdeal - 1) < D.t i) :
    ∀ πa πb, W.InSteinbergTypeClass D πa → W.InSteinbergTypeClass D πb → W.Good K D.F D.E₀ πb → W.Good K D.F D.E₀ πa := by
  classical
  have hζ := Complex.isPrimitiveRoot_exp (D.t 0 * D.t 1)
    (mul_ne_zero (hD.tp 0).ne_zero (hD.tp 1).ne_zero)
  obtain ⟨B, Γ, _, _, _, _, _, A, eig, hsur, hact, B₀, hB₀⟩ := H.p63 D C V _ hD hζ hV
  have hall := (heckeCosetCountCongruence_holds m _ _ _ _ C V B Γ A hm.pos (hD.tp 0) (hD.tp 1) hD.tne hζ (by
    rintro t (rfl | rfl)
    exacts [ht 0, ht 1]) hV0 (fun w hw => (hV w hw).1) hG).2.2.2.2
  have hfd : FiniteDimensional ℚ ↥(D.F ⊔ D.E₀) := inferInstance
  have key : ∀ π π', W.InSteinbergTypeClass D π → W.InSteinbergTypeClass D π' → CellEstimates.HeckeCongruences.Congr (eig π) (eig π') →
      W.Good K D.F D.E₀ π' → W.Good K D.F D.E₀ π := by
    rintro π π' h h' ⟨lam, hlam, hc⟩
    obtain ⟨l, hl, ι, hι⟩ := CellEstimates.HeckeCongruences.main_iotaInduces lam hlam
    have hrep : ∀ π, W.InSteinbergTypeClass D π → IsRep (Gal (D.F ⊔ D.E₀)) (W.r π l ι) := fun π h =>
      h.1.2.2.1 ▸ H.compat.rep π (Or.inl ⟨_, _, h.1⟩) l ι
    have hirr : ∀ π, W.InSteinbergTypeClass D π → Irr (Gal (D.F ⊔ D.E₀)) (red (W.r π l ι)) := fun π h =>
      (H.p92 D F K Kt hD hB.1 hB.2.1 hB.2.2.1 hB.2.2.2.2.1 hB.2.2.2.2.2.1
        (fun i => (hB.2.2.2.2.2.2 i).1) π h l ι).1.mono
        (inf_le_left.trans (Gal_anti (sup_le_sup_right le_sup_right _)))
    refine h93 D F K Kt hD hB hX π π' h h' l ι (brauer_nesbitt hm.pos (hrep π h).1.red
      (hrep π' h').1.red (hirr π h) (hirr π' h') fun g hg => ?_)
    obtain ⟨N₁, _, h1⟩ := exists_ker hfd (hrep π h)
    obtain ⟨N₂, _, h2⟩ := exists_ker hfd (hrep π' h')
    have : FiniteDimensional ℚ ↥(N₁ ⊔ N₂) := finiteDimensional_sup _ _
    have : FiniteDimensional ℚ ↥(N₁ ⊔ N₂ ⊔ D.F) := by
      have := hD.base.tr.1; exact finiteDimensional_sup _ _
    obtain ⟨N, hN, hle, hn⟩ := exists_normal (N₁ ⊔ N₂ ⊔ D.F)
    obtain ⟨P, hP, hoff, -, φ, hφ, hφg⟩ := H.cheb D.F N hN
      ⟨le_sup_right.trans hle, fun g _ => hn g⟩ g⁻¹ (inv_mem (Gal_anti le_sup_left hg))
      (insert l (B₀.filter Nat.Prime)) (by
        intro p hp
        rcases Finset.mem_insert.1 hp with rfl | hp
        exacts [hl.out, (Finset.mem_filter.1 hp).2])
    have e1 := h1 _ (Gal_anti (le_sup_left.trans (le_sup_left.trans hle)) hφg)
    have e2 := h2 _ (Gal_anti (le_sup_right.trans (le_sup_left.trans hle)) hφg)
    have e : φ⁻¹ = φ⁻¹ * g⁻¹ * g := by group
    have hφE : φ ∈ Gal D.E₀ := Gal_anti le_sup_right (inv_mem_iff.1
      (show φ⁻¹ ∈ Gal (D.F ⊔ D.E₀) by rw [e]; exact mul_mem e1.1 hg))
    obtain ⟨a, ha⟩ := hB₀ P φ hP (fun p hp hp' => hoff p (by simp [hp, hp'])) hφ hφE
    have hr : red (W.r π l ι) g = red (W.r π l ι) φ⁻¹ := by
      rw [e, (hrep π h).1.red _ e1.1 _ hg, e1.2, one_mul]
    have hr' : red (W.r π' l ι) g = red (W.r π' l ι) φ⁻¹ := by
      rw [e, (hrep π' h').1.red _ e1.1 _ hg, e2.2, one_mul]
    obtain ⟨z, hz, hz'⟩ := hc a
    have hlP := hoff l (by simp)
    rw [← ha π h l ι hlP, ← ha π' h' l ι hlP, ← map_sub] at hz'
    have h3 := (hι z).1 hz
    rw [hz', RingEquiv.symm_apply_apply] at h3
    have tr : ∀ {S : Type} [CommRing S] (f : Ol l →+* S) (X : GL (Fin m) (Ol l)),
        (Matrix.GeneralLinearGroup.map f X).val.trace = f X.val.trace := fun f X =>
      (AddMonoidHom.map_trace f X.val).symm
    rw [hr, hr', red, red, tr, tr, ← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff,
      ValuationSubring.valuation_lt_one_iff, ← ValuationSubring.mem_nonunits_iff,
      ← Valuation.isEquiv_valuation_valuationSubring _ |>.lt_one_iff_lt_one |>.trans
        (ValuationSubring.mem_nonunits_iff _).symm]
    rw [gen, gen, tr, tr, ← map_sub] at h3
    exact h3
  intro πa πb ha hb hg
  rcases hall (fun φ => ∃ π, W.InSteinbergTypeClass D π ∧ eig π = φ ∧ W.Good K D.F D.E₀ π) (by
    rintro σ _ ⟨π, h, rfl, h'⟩
    exact ⟨_, inSteinbergTypeClass_act H hD hζ σ h, hact σ π h, good_act H _ h.1 h'⟩) (by
    rintro φ _ hc ⟨π', h, rfl, h'⟩
    obtain ⟨π, h1, rfl⟩ := hsur φ
    exact ⟨π, h1, rfl, key π π' h1 h hc h'⟩) with h | h
  · obtain ⟨π, h1, h2, h3⟩ := h (eig πa)
    obtain ⟨lam, hlam⟩ := Ideal.exists_maximal (integralClosure ℤ ℂ)
    exact key πa π ha h1 ⟨lam, hlam, fun t => ⟨0, lam.zero_mem, by simp [h2]⟩⟩ h3
  · exact (h _ ⟨πb, hb, rfl, hg⟩).elim

end World
end AutomorphyLiftingStatement
