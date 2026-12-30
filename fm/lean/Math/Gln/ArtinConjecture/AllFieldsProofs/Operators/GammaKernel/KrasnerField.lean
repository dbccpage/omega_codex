import Gln.ArtinConjecture.SolubleLayers.LinearMethod.ZetaOperator.Existence
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.LocalModel.UnramifiedQuadratic
import Mathlib.Analysis.Normed.Field.Krasner
import Mathlib.Analysis.Normed.Field.Approximation
set_option autoImplicit false
set_option maxSynthPendingDepth 3
open ArtinSoluble Polynomial
open scoped IntermediateField

namespace ArtinAllFieldsProofs.GammaKernelAssembly

variable {p : ℕ} [Fact p.Prime]


theorem factor {F C : Type} [Field F] [NumberField F] [Field C] [CharZero C] [IsAlgClosed C] (ι : Qb →+* C) (τ : F →+* C) :
    ∃ τ' : F →+* Qb, ι.comp τ' = τ := by
  have inj : Function.Injective fun τ' : F →+* Qb => ι.comp τ' := fun a b h =>
    RingHom.ext fun x => ι.injective (RingHom.congr_fun h x)
  have c1 : Nat.card (F →+* Qb) = Module.finrank ℚ F := by
    rw [Nat.card_congr (RingHom.equivRatAlgHom F Qb), Nat.card_eq_fintype_card, AlgHom.card]
  have c2 : Nat.card (F →+* C) = Module.finrank ℚ F := by
    rw [Nat.card_congr (RingHom.equivRatAlgHom F C), Nat.card_eq_fintype_card, AlgHom.card]
  have : Finite (F →+* C) := Finite.of_equiv _ (RingHom.equivRatAlgHom F C).symm
  exact (inj.bijective_of_nat_card_le (c2.trans c1.symm).le).2 τ

theorem approx {k : Type} [Field k] (φ : k →+* (PadicAlgCl p)) (B : IntermediateField ℚ_[p] (PadicAlgCl p))
    (dense : ∀ y ∈ B, ∀ ε > (0 : ℝ), ∃ x : k, ‖φ x - y‖ < ε) (a : (PadicAlgCl p)) :
    ∃ g : k[X], g.Monic ∧ g.natDegree = (minpoly B a).natDegree ∧ ∃ b ∈ (g.map φ).roots, a ∈ ℚ_[p]⟮b⟯ := by
  classical
  have ia : IsIntegral B a := (Algebra.IsIntegral.isIntegral (R := ℚ_[p]) a).tower_top
  set m := (minpoly B a).natDegree with hm
  have m0 : m ≠ 0 := (minpoly.natDegree_pos ia).ne'
  set f : (PadicAlgCl p)[X] := (minpoly B a).map (algebraMap B (PadicAlgCl p)) with hf
  have fmon : f.Monic := (minpoly.monic ia).map _
  have fdeg : f.natDegree = m := (minpoly.monic ia).natDegree_map _
  have fa : f.eval a = 0 := by rw [hf, eval_map_algebraMap]; exact minpoly.aeval B a
  let S : Finset (PadicAlgCl p) := {x ∈ ((minpoly ℚ_[p] a).rootSet (PadicAlgCl p)).toFinset | x ≠ a}
  let δ : ℝ := if hS : S.Nonempty then Finset.min' (S.image fun x => ‖a - x‖) (Finset.image_nonempty.mpr hS) else 1
  have iaQ : IsIntegral ℚ_[p] a := Algebra.IsIntegral.isIntegral a
  have norm_sub_le : ∀ a' : (PadicAlgCl p), IsConjRoot ℚ_[p] a a' → a ≠ a' → δ ≤ ‖a - a'‖ := by
    intro a' conj ne
    by_cases hS : S.Nonempty <;> simp only [hS, ↓reduceDIte, δ]
    · apply Finset.min'_le (S.image fun x => ‖a - x‖) (‖a - a'‖)
      apply Finset.mem_image_of_mem
      simp only [Finset.mem_filter, Set.mem_toFinset, S]
      rw [← isConjRoot_iff_mem_minpoly_rootSet iaQ]
      exact ⟨conj, ne.symm⟩
    · simp only [ne_eq, Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff, Set.mem_toFinset, not_not, S] at hS
      rw [isConjRoot_iff_mem_minpoly_rootSet iaQ] at conj
      exact (ne (hS conj).symm).elim
  have δpos : δ > 0 := by
    by_cases hS : S.Nonempty <;> simp only [hS, ↓reduceDIte, δ]
    · simp only [gt_iff_lt, Finset.lt_min'_iff, Finset.mem_image, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
      rintro a' ha'
      simp only [Finset.mem_filter, Set.mem_toFinset, S] at ha'
      rw [norm_pos_iff, sub_ne_zero]
      exact ha'.2.symm
    · linarith
  set ε : ℝ := (δ / (max ‖a‖ 1)) ^ m / (m + 1) with hεdef
  have hε : ε > 0 := by positivity
  have cf (i : ℕ) : f.coeff i ∈ B := by rw [hf, coeff_map]; exact (((minpoly B a).coeff i)).2
  choose c hc using fun i => dense (f.coeff i) (cf i) ε hε
  let g : k[X] := C 1 * X ^ m + ∑ i ∈ Finset.range m, C (c i) * X ^ i
  have gdeg : g.natDegree = m := by
    calc g.natDegree = (C (1 : k) * X ^ m).natDegree := by
          apply Polynomial.natDegree_add_eq_left_of_natDegree_lt
          simp only [map_one, one_mul, natDegree_pow, natDegree_X, mul_one]
          rw [← Nat.le_sub_one_iff_lt (Nat.pos_of_ne_zero m0)]
          apply Polynomial.natDegree_sum_le_of_forall_le
          refine fun i hi => (Polynomial.natDegree_C_mul_X_pow_le _ _).trans ?_
          simp only [Finset.mem_range] at hi
          omega
      _ = m := by simp
  have gmon : g.Monic := by rw [Monic, leadingCoeff, gdeg]; simp [g]
  have gcoeff (n : ℕ) : ‖(g.map φ).coeff n - f.coeff n‖ < ε := by
    rcases lt_trichotomy n m with h | h | h
    · have : (g.map φ).coeff n = φ (c n) := by
        simp [g, coeff_map, coeff_C_mul, coeff_X_pow, h.ne, h]
      rw [this]; exact hc n
    · subst h
      have h1 : (g.map φ).coeff m = 1 := by rw [coeff_map, ← gdeg, ← leadingCoeff, gmon.leadingCoeff, map_one]
      have h2 : f.coeff m = 1 := by rw [← fdeg, ← leadingCoeff, fmon.leadingCoeff]
      simp [h1, h2, hε]
    · have h1 : (g.map φ).coeff n = 0 := by rw [coeff_map, coeff_eq_zero_of_natDegree_lt (gdeg ▸ h), map_zero]
      have h2 : f.coeff n = 0 := coeff_eq_zero_of_natDegree_lt (fdeg ▸ h)
      simp [h1, h2, hε]
  obtain ⟨b, hb, hab⟩ := exists_roots_norm_sub_lt_of_norm_coeff_sub_lt hε fa fmon (gmon.map φ)
    (by rw [(gmon).natDegree_map, gdeg, fdeg]) gcoeff (IsAlgClosed.splits _)
  rw [fdeg] at hab
  have hab : ‖a - b‖ < δ := by
    have M0 : (max ‖a‖ 1) > 0 := by positivity
    have e1 : ((m : ℝ) + 1) * ε = (δ / max ‖a‖ 1) ^ m := by
      rw [hεdef, mul_div_cancel₀ _ (by positivity : ((m : ℝ) + 1) ≠ 0)]
    rw [e1, Real.pow_rpow_inv_natCast (div_pos δpos M0).le m0, div_mul_cancel₀ _ M0.ne'] at hab
    exact hab
  refine ⟨g, gmon, gdeg.trans hm, b, hb, ?_⟩
  exact IsKrasner.krasner (minpoly.irreducible iaQ).separable (IsAlgClosed.splits _)
    (Algebra.IsIntegral.isIntegral b) fun a' h1 h2 => lt_of_lt_of_le hab (norm_sub_le a' h1 h2)

theorem finrank_restrictScalars_eq_two_mul (E : IntermediateField (ArtinSoluble.L.Loc.Q2 p) (PadicAlgCl p)) :
    Module.finrank ℚ_[p] (E.restrictScalars ℚ_[p]) = 2 * Module.finrank (ArtinSoluble.L.Loc.Q2 p) E := by
  rw [← ArtinSoluble.L.Loc.finrank_unramifiedQuadratic (p := p), Module.finrank_mul_finrank ℚ_[p] (ArtinSoluble.L.Loc.Q2 p) E]
  rfl

theorem exists_field {𝔈 : ArtinSoluble.L.Loc.Curve p} {k : Type} [Field k] [NumberField k] (Q : ArtinSoluble.L.Op.Quad p k 𝔈)
    (K : ArtinSoluble.L.PField p) [FiniteDimensional ℚ_[p] K] (hK : ArtinSoluble.L.Loc.Q2 p ≤ K) :
    ∃ (L : IntermediateField ℚ Qb) (_ : NumberField L) (_ : Algebra k L) (g : L →+* K),
      (∀ x : k, ((g (algebraMap k L x) : K) : (PadicAlgCl p)) = Q.j (Q.σ x)) ∧
      Function.Bijective fun σ : (Σ _ : Unit, ArtinSoluble.L.Emb p K) => (σ.2 : K →+* (PadicAlgCl p)).comp g := by
  classical
  let ι : Qb →+* (PadicAlgCl p) := Q.j.toRingHom.comp Qb.toC
  let φ : k →+* (PadicAlgCl p) := Q.j.toRingHom.comp Q.σ
  obtain ⟨σ', hσ'⟩ := factor ι φ
  have hφ (x : k) : ι (σ' x) = φ x := RingHom.congr_fun hσ' x
  have he (x : k) : φ x = (Q.e x : (PadicAlgCl p)) := (Q.coe_e x).symm
  obtain ⟨α, hα⟩ := Field.exists_primitive_element ℚ_[p] K
  have hKa : K = ℚ_[p]⟮(α : (PadicAlgCl p))⟯ := by rw [← IntermediateField.lift_adjoin_simple, hα, IntermediateField.lift_top]
  have dense : ∀ y ∈ ArtinSoluble.L.Loc.Q2 p, ∀ ε > (0 : ℝ), ∃ x : k, ‖φ x - y‖ < ε := by
    intro y hy ε hε
    obtain ⟨x, hx⟩ := Metric.denseRange_iff.mp Q.dense ⟨y, hy⟩ ε hε
    refine ⟨x, ?_⟩
    rw [he, norm_sub_rev]
    exact hx
  obtain ⟨gk, gmon, gdeg, b, hb, hab⟩ := approx φ (ArtinSoluble.L.Loc.Q2 p) dense (α : (PadicAlgCl p))
  set m := (minpoly (ArtinSoluble.L.Loc.Q2 p) (α : (PadicAlgCl p))).natDegree with hm
  have gmap : gk.map φ = (gk.map σ').map ι := by rw [Polynomial.map_map, hσ']
  obtain ⟨b', hb', hbb⟩ : ∃ b' ∈ (gk.map σ').roots, ι b' = b := by
    rw [gmap, (IsAlgClosed.splits (gk.map σ')).roots_map ι] at hb
    exact Multiset.mem_map.1 hb
  have gk0 : gk ≠ 0 := gmon.ne_zero
  let Q2 := ArtinSoluble.L.Loc.Q2 p
  have ia : IsIntegral Q2 (α : (PadicAlgCl p)) := (Algebra.IsIntegral.isIntegral (R := ℚ_[p]) (α : (PadicAlgCl p))).tower_top
  have ib : IsIntegral Q2 b := (Algebra.IsIntegral.isIntegral (R := ℚ_[p]) b).tower_top
  have g2 : Polynomial.aeval b (gk.map Q.e) = 0 := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, Polynomial.map_map]
    have : (algebraMap Q2 (PadicAlgCl p)).comp Q.e = φ := RingHom.ext fun x => (he x).symm
    rw [this]
    exact (Polynomial.mem_roots'.1 hb).2
  have degb : Module.finrank Q2 Q2⟮b⟯ ≤ m := by
    rw [IntermediateField.adjoin.finrank ib, ← gdeg, ← gmon.natDegree_map Q.e]
    exact Polynomial.natDegree_le_natDegree (minpoly.min Q2 b (gmon.map Q.e) g2)
  have le1 : ℚ_[p]⟮b⟯ ≤ (Q2⟮b⟯).restrictScalars ℚ_[p] :=
    IntermediateField.adjoin_simple_le_iff.2 (IntermediateField.mem_adjoin_simple_self Q2 b)
  have le2 : (Q2⟮(α : (PadicAlgCl p))⟯).restrictScalars ℚ_[p] ≤ K := fun x hx => by
    have : Q2⟮(α : (PadicAlgCl p))⟯ ≤ IntermediateField.extendScalars hK := IntermediateField.adjoin_simple_le_iff.2 α.2
    exact this hx
  have fdK : FiniteDimensional ℚ_[p] ℚ_[p]⟮b⟯ :=
    IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral b)
  have rK : 2 * m ≤ Module.finrank ℚ_[p] K := by
    rw [hm, ← IntermediateField.adjoin.finrank ia, ← finrank_restrictScalars_eq_two_mul]
    exact IntermediateField.finrank_le_of_le_right le2
  have rb : Module.finrank ℚ_[p] ℚ_[p]⟮b⟯ ≤ 2 * m := by
    have : FiniteDimensional Q2 Q2⟮b⟯ := IntermediateField.adjoin.finiteDimensional ib
    have : FiniteDimensional ℚ_[p] ((Q2⟮b⟯).restrictScalars ℚ_[p]) := by
      exact FiniteDimensional.trans ℚ_[p] Q2 (Q2⟮b⟯)
    exact (IntermediateField.finrank_le_of_le_right le1).trans ((finrank_restrictScalars_eq_two_mul _).trans_le (Nat.mul_le_mul_left 2 degb))
  have hKb : K = ℚ_[p]⟮b⟯ :=
    IntermediateField.eq_of_le_of_finrank_le (hKa ▸ IntermediateField.adjoin_simple_le_iff.2 hab) (rb.trans rK)
  have hbK : b ∈ K := hKb ▸ IntermediateField.mem_adjoin_simple_self ℚ_[p] b
  let E1 : IntermediateField ℚ Qb := (RingHom.toRatAlgHom σ').fieldRange
  let E2 : IntermediateField E1 Qb := E1⟮b'⟯
  let L : IntermediateField ℚ Qb := E2.restrictScalars ℚ
  have memE1 (x : k) : σ' x ∈ E1 := ⟨x, rfl⟩
  have memL (x : k) : σ' x ∈ L := by
    change σ' x ∈ E2
    exact E2.algebraMap_mem ⟨σ' x, memE1 x⟩
  let τ : k →+* L := σ'.codRestrict L memL
  let _ : Algebra k L := τ.toAlgebra
  have ib' : IsIntegral E1 b' := (Algebra.IsIntegral.isIntegral (R := ℚ) b').tower_top
  have fd1 : FiniteDimensional ℚ E1 :=
    LinearEquiv.finiteDimensional (AlgEquiv.ofInjectiveField (RingHom.toRatAlgHom σ')).toLinearEquiv
  have fd2 : FiniteDimensional E1 E2 := IntermediateField.adjoin.finiteDimensional ib'
  have fdL : FiniteDimensional ℚ L := FiniteDimensional.trans ℚ E1 E2
  have nfL : NumberField L := ⟨⟩
  let Kq : IntermediateField ℚ Qb := (K.restrictScalars ℚ).comap (RingHom.toRatAlgHom ι)
  have le3 : E1 ≤ Kq := by
    rintro _ ⟨x, rfl⟩
    change ι (σ' x) ∈ K
    rw [hφ, he]
    exact hK (Q.e x).2
  have le4 : E2 ≤ IntermediateField.extendScalars le3 := by
    refine IntermediateField.adjoin_simple_le_iff.2 ?_
    change ι b' ∈ K
    rw [hbb]; exact hbK
  have memK (x : L) : ι x ∈ K := le4 x.2
  let g : L →+* K := (ι.comp L.val.toRingHom).codRestrict K memK
  have hg (x : L) : ((g x : K) : (PadicAlgCl p)) = ι x := rfl
  refine ⟨L, nfL, inferInstance, g, fun x => (hg _).trans ((hφ x).trans rfl), ?_⟩
  have hb'L : b' ∈ L := IntermediateField.mem_adjoin_simple_self E1 b'
  have inj : Function.Injective fun σ : (Σ _ : Unit, ArtinSoluble.L.Emb p K) => (σ.2 : K →+* (PadicAlgCl p)).comp g := by
    rintro ⟨⟨⟩, σ₁⟩ ⟨⟨⟩, σ₂⟩ h
    have e : σ₁ = σ₂ := by
      refine IntermediateField.algHom_ext_of_eq_adjoin (F := ℚ_[p]) hKb ?_
      intro x hx
      rw [Set.mem_singleton_iff] at hx
      subst hx
      have := RingHom.congr_fun h ⟨b', hb'L⟩
      have hx' : (g ⟨b', hb'L⟩ : (PadicAlgCl p)) = x := (hg _).trans hbb
      exact (congrArg σ₁ (Subtype.ext hx'.symm)).trans (this.trans (congrArg σ₂ (Subtype.ext hx')))
    subst e; rfl
  have cL : Nat.card (L →+* (PadicAlgCl p)) = Module.finrank ℚ L := by
    rw [Nat.card_congr (RingHom.equivRatAlgHom L (PadicAlgCl p)), Nat.card_eq_fintype_card, AlgHom.card]
  have cK : Nat.card (Σ _ : Unit, ArtinSoluble.L.Emb p K) = Module.finrank ℚ_[p] K := by
    rw [Nat.card_sigma]; simp only [Finset.univ_unique, Finset.sum_singleton]
    rw [Nat.card_eq_fintype_card, AlgHom.card]
  have dL : Module.finrank ℚ L ≤ 2 * m := by
    have h1 : Module.finrank ℚ E1 = 2 := by
      exact ((AlgEquiv.ofInjectiveField (RingHom.toRatAlgHom σ')).toLinearEquiv.finrank_eq).symm.trans Q.rank
    have h2 : Module.finrank E1 E2 ≤ m := by
      let τ1 : k →+* E1 := σ'.codRestrict E1 memE1
      have g1 : Polynomial.aeval b' (gk.map τ1) = 0 := by
        rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, Polynomial.map_map]
        exact (Polynomial.mem_roots'.1 hb').2
      rw [IntermediateField.adjoin.finrank ib', ← gdeg, ← gmon.natDegree_map τ1]
      exact Polynomial.natDegree_le_natDegree (minpoly.min E1 b' (gmon.map τ1) g1)
    have := Module.finrank_mul_finrank ℚ E1 E2
    change Module.finrank ℚ E2 ≤ 2 * m
    rw [← this, h1]; omega
  have : Finite (L →+* (PadicAlgCl p)) := Finite.of_equiv _ (RingHom.equivRatAlgHom L (PadicAlgCl p)).symm
  exact inj.bijective_of_nat_card_le (by rw [cL, cK]; exact dL.trans rK)

end ArtinAllFieldsProofs.GammaKernelAssembly
