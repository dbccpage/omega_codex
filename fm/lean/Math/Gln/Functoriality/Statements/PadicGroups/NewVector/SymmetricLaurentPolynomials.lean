import Gln.Functoriality.Statements.PadicGroups.NewVector.Defs
import Gln.Functoriality.SmallRank.LFunctions.LocalRankinSelberg.WhittakerType
import Gln.Functoriality.SmallRank.LFunctions.LocalRankinSelberg.GammaComparison
import Gln.Functoriality.SmallRank.LFunctions.LocalRankinSelberg.RationalWhittakerFamilies
import Gln.Functoriality.SmallRank.LFunctions.LocalRankinSelberg.LocalConverseTheorem
import Gln.Functoriality.SmallRank.HeckeAlgebras.SphericalRepresentations.CasselmanShalika
section
open NumberField IsDedekindDomain Matrix Filter Topology MeasureTheory Polynomial
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace WeilDeligneDictionary.SymmetricLaurentCoefficients
open SymplecticTransfer AdelicSymplecticBasics LocalHarmonicAnalysis AutomorphicRepresentationsGL WeilDeligneDictionary.GenericNewVector
open LocalHarmonicAnalysis.MirabolicRankinSelberg (GG Wf tρ tΛ emb f0 QuotientZetaIntegral Xs lR)
section gen
variable {m : ℕ}
theorem sym_congr {G H : (Fin m → ℂ) → ℂ} (h : ∀ t, Tor t → G t = H t) (a : SymL H) : SymL G := by
  obtain ⟨⟨p, N, hp⟩, s⟩ := a
  refine ⟨⟨p, N, fun t ht => by rw [h t ht, hp t ht]⟩, fun σ t ht => ?_⟩
  rw [h _ (show Tor (t ∘ σ) from fun i => ht _), h t ht, s σ t ht]
theorem sym_add {G H : (Fin m → ℂ) → ℂ} (a : SymL G) (b : SymL H) : SymL fun t => G t + H t := by
  obtain ⟨⟨p, N, hp⟩, s⟩ := a
  obtain ⟨⟨q, M, hq⟩, r⟩ := b
  refine ⟨⟨p * (∏ i, MvPolynomial.X i) ^ M + q * (∏ i, MvPolynomial.X i) ^ N, N + M, fun t ht => ?_⟩,
    fun σ t ht => by simp only [s σ t ht, r σ t ht]⟩
  simp only [map_add, map_mul, map_pow, map_prod, MvPolynomial.eval_X, ← hp t ht, ← hq t ht]
  ring
theorem sym_mul {G H : (Fin m → ℂ) → ℂ} (a : SymL G) (b : SymL H) : SymL fun t => G t * H t := by
  obtain ⟨⟨p, N, hp⟩, s⟩ := a
  obtain ⟨⟨q, M, hq⟩, r⟩ := b
  refine ⟨⟨p * q, N + M, fun t ht => ?_⟩, fun σ t ht => by simp only [s σ t ht, r σ t ht]⟩
  simp only [map_mul, ← hp t ht, ← hq t ht]
  ring
theorem sym_zero : SymL fun _ : Fin m → ℂ => (0 : ℂ) :=
  ⟨⟨0, 0, fun t _ => by simp⟩, fun _ _ _ => rfl⟩
theorem sym_sum {I : Type} (S : Finset I) {G : I → (Fin m → ℂ) → ℂ} (h : ∀ i ∈ S, SymL (G i)) :
    SymL fun t => ∑ i ∈ S, G i t := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using sym_zero
  | insert a S n ih =>
    simp only [Finset.sum_insert n]
    exact sym_add (h a (by simp)) (ih fun i hi => h i (by simp [hi]))
def GenericProductPolynomial₂ (m : ℕ) (P : ℂ[X]) : (MvPolynomial (Fin m) ℂ)[X] :=
  ∏ j, (P.map MvPolynomial.C).comp (C (MvPolynomial.X j) * X)
theorem map_eval_genericProductPolynomial (P : ℂ[X]) (t : Fin m → ℂ) : (GenericProductPolynomial₂ m P).map (MvPolynomial.eval t) = scaledProduct P t := by
  have e : (MvPolynomial.eval t).comp MvPolynomial.C = RingHom.id ℂ := by ext; simp
  simp only [GenericProductPolynomial₂, scaledProduct, Polynomial.map_prod, Polynomial.map_comp, Polynomial.map_mul, Polynomial.map_C,
    Polynomial.map_X, MvPolynomial.eval_X, Polynomial.map_map, e, Polynomial.map_id]
theorem scaledProduct_comp_perm (P : ℂ[X]) (t : Fin m → ℂ) (σ : Equiv.Perm (Fin m)) : scaledProduct P (t ∘ σ) = scaledProduct P t :=
  Equiv.prod_comp σ fun j => P.comp (C (t j) * X)
theorem sym_coeff (P : ℂ[X]) (i : ℕ) : SymL fun t : Fin m → ℂ => (scaledProduct P t).coeff i :=
  ⟨⟨(GenericProductPolynomial₂ m P).coeff i, 0, fun t _ => by beta_reduce; rw [← map_eval_genericProductPolynomial, coeff_map]; simp⟩, fun σ t _ => by beta_reduce; rw [scaledProduct_comp_perm]⟩
theorem natDegree_scaledProduct_le (P : ℂ[X]) (t : Fin m → ℂ) : (scaledProduct P t).natDegree ≤ m * P.natDegree := by
  refine (natDegree_prod_le _ _).trans ((Finset.sum_le_card_nsmul _ _ P.natDegree fun j _ => ?_).trans (by simp))
  refine natDegree_comp_le.trans ?_
  have : (C (t j) * X : ℂ[X]).natDegree ≤ 1 := (natDegree_C_mul_le _ _).trans natDegree_X_le
  calc _ ≤ P.natDegree * 1 := Nat.mul_le_mul_left _ this
    _ = _ := mul_one _
theorem coeff_scaledProduct_smul (P : ℂ[X]) (t : Fin m → ℂ) (u : ℂ) (i : ℕ) :
    (scaledProduct P (u • t)).coeff i = u ^ i * (scaledProduct P t).coeff i := by
  have : scaledProduct P (u • t) = (scaledProduct P t).comp (C u * X) := by
    simp only [scaledProduct, Polynomial.prod_comp, comp_assoc]
    refine Finset.prod_congr rfl fun j _ => ?_
    simp [mul_comm u, mul_assoc, mul_left_comm]
  rw [this, comp_C_mul_X_coeff, mul_comm]
theorem zero_of {F : Type} [Field F] [NumberField F] (v : Pl F) (b : ℤ → ℂ) (S : Finset ℤ) (hs : ∀ N ∉ S, b N = 0)
    (h : ∀ u : ℂ, u ≠ 0 → ∑ N ∈ S, b N * u ^ N = 0) : b = 0 := by
  obtain ⟨L, hL⟩ := S.bddBelow
  refine LocalHarmonicAnalysis.WhittakerTypeLFactors.ser_zero (v := v) (L := L) (fun N l => hs N fun a => absurd (hL a) (not_le.2 l)) (.of_forall fun s => ?_)
  rw [← h _ (LocalHarmonicAnalysis.MirabolicRankinSelberg.residueCardNegPow_ne_zero (v := v) s)]
  exact hasSum_sum_of_ne_finset_zero fun N a => by rw [hs N a, zero_mul]
end gen
section ser
variable {F : Type} [Field F] [NumberField F] {v : Pl F} {m : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
  {π : Representation ℂ (GG (m + 1) v) V} {Λ : V →ₗ[ℂ] ℂ} {y : V}
theorem low_B {L : ℕ} (h : ∀ μ, torusWhittakerCoeff π Λ y μ ≠ 0 → ∀ i, -(L : ℤ) ≤ μ i) {N : ℤ} (l : N < -(m * L : ℕ)) (t : Fin m → ℂ) :
    zetaSeriesCoeff π Λ y N t = 0 := by
  rw [zetaSeriesCoeff, finsum_mem_of_eqOn_zero, mul_zero]
  rintro μ ⟨-, e⟩
  have : torusWhittakerCoeff π Λ y μ = 0 := by
    by_contra c
    have := Finset.sum_le_sum (s := Finset.univ) fun i _ => h μ c i
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, e] at this
    push_cast at l this
    linarith
  simp [this]
theorem low_X {L : ℕ} (h : ∀ μ, torusWhittakerCoeff π Λ y μ ≠ 0 → ∀ i, -(L : ℤ) ≤ μ i) (P : ℂ[X]) {N : ℤ} (l : N < -(m * L : ℕ)) (t : Fin m → ℂ) :
    normalizedZetaCoeff π Λ P y N t = 0 :=
  Finset.sum_eq_zero fun i _ => by rw [low_B h (by omega), mul_zero]
theorem sym_X (h : ∀ N, SymL (zetaSeriesCoeff π Λ y N)) (P : ℂ[X]) (N : ℤ) : SymL (normalizedZetaCoeff π Λ P y N) :=
  sym_sum _ fun i _ => sym_mul (sym_coeff P i) (h _)
theorem smul_X (h : ∀ N t (u : ℂ), Tor t → u ≠ 0 → zetaSeriesCoeff π Λ y N (u • t) = u ^ N * zetaSeriesCoeff π Λ y N t) (P : ℂ[X]) (N : ℤ)
    {t : Fin m → ℂ} {u : ℂ} (ht : Tor t) (hu : u ≠ 0) : normalizedZetaCoeff π Λ P y N (u • t) = u ^ N * normalizedZetaCoeff π Λ P y N t := by
  simp only [normalizedZetaCoeff, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [coeff_scaledProduct_smul, h _ _ _ ht hu, zpow_sub₀ hu, zpow_natCast]
  have := pow_ne_zero i hu
  field_simp
end ser
end WeilDeligneDictionary.SymmetricLaurentCoefficients
end
end
section
open NumberField IsDedekindDomain Matrix Filter Topology MeasureTheory Polynomial
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace WeilDeligneDictionary.SymmetricLaurentCoefficients
open SymplecticTransfer AdelicSymplecticBasics LocalHarmonicAnalysis LocalHarmonicAnalysis.WeilRepresentationPresentation SymplecticTransfer.LB AutomorphicRepresentationsGL SymplecticTransfer.E2 LocalHarmonicAnalysis.WhittakerTypeLFactors WeilDeligneDictionary.GenericNewVector
open LocalHarmonicAnalysis.MirabolicRankinSelberg hiding WhittakerFunctionalData convergent_f0 convergent_fE row_bd x_supp lowerUnipotentIntegral_eq_whittakerFunction lowerUnipotentIntegral_smul_add_smul lowerUnipotentIntegral_unipotent_equivariant lowerUnipotentIntegral_transvection₂ sgn_ne res_all res_top equalRank_integral_satisfies_relations core_eq le_eq whittakerFunctionOfVector_transvection lowerRank_integral_satisfies_relations core_lt le_lt exists_LE ext
open AutomorphicComparison (Rp GLv)
open BaseChangeAndInduction.S1 (UnramifiedPrincipalSeries₂ residueCardPow_add Xs_neg_eq_inv)
section
variable {F : Type} [Field F] [NumberField F] {v : Pl F} {m : ℕ} {ψ : AddChar (Fv F v) Circle}
theorem unr_inv' (h : Unram v ψ) : Unram v ψ⁻¹ := ⟨fun x hx => by rw [AddChar.inv_apply', h.1 x hx, inv_one],
  let ⟨x, a, b⟩ := h.2; ⟨x, a, by rwa [AddChar.inv_apply', inv_ne_one]⟩⟩
theorem log_uni (v : Pl F) {u : ℂ} (h : ‖u‖ = 1) : ∃ z, Xs v z = u ∧ z.re = 0 := by
  have u0 : u ≠ 0 := fun e => by simp [e] at h
  obtain ⟨z, hz⟩ := Sph.exists_log v (inv_ne_zero u0)
  refine ⟨z, by rw [Xs, Complex.cpow_neg, hz, inv_inv], ?_⟩
  have := congrArg (‖·‖) hz
  beta_reduce at this
  rw [Complex.norm_cpow_eq_rpow_re_of_pos (residueCard_pos₃ _), norm_inv, h, inv_one, ← Real.rpow_zero (qv v)] at this
  exact (Real.strictMono_rpow_of_base_gt_one (one_lt_residueCard₇ _)).injective this
theorem exists_Xs_eq_of_ne_zero (v : Pl F) {u : ℂ} (h : u ≠ 0) : ∃ s, Xs v s = u := by
  obtain ⟨z, hz⟩ := Sph.exists_log v h
  exact ⟨-z, by rw [Xs, neg_neg, hz]⟩
theorem Xs_one_sub_zpow_neg (s : ℂ) (K : ℤ) : Xs v (1 - s) ^ (-K) = Xs v (-1) ^ K * Xs v s ^ K := by
  rw [sub_eq_add_neg, residueCardPow_add, Xs_neg_eq_inv s, Xs_neg_eq_inv 1, mul_zpow, _root_.inv_zpow', neg_neg, _root_.inv_zpow']
theorem core {ρ : Rp (GG (m + 1) v)} {I : Rp (GG m v)} {Λ Λ' Q Qd η} (S : WhittakerTypeFunctional ρ.π ψ Λ) (S' : WhittakerTypeFunctional I.π ψ⁻¹ Λ')
    (L : LEpsilonFactorsOfLt ρ I ψ Q Qd η) (y y') : ∃ e e', Quot v Q (QuotientZetaIntegral (1 / 2) (f0 ρ.π Λ I.π Λ' m.le_succ (y, y'))) e ∧
      Quot v Qd (QuotientZetaIntegral (1 / 2) (f0 (tρ ρ.π) (tΛ ρ.π Λ) (tρ I.π) (tΛ I.π Λ') m.le_succ (y, y'))) e' ∧
      ∀ s, e' (1 - s) = centralCharacterNegOne I ^ m * η s * e s := by
  have w : partialLongWeylElement₂ (m + 1) m v = 1 := toGL_eq (Matrix.ext fun a b => by
    have := a.2; have := b.2
    simp only [Units.val_one, one_apply, of_apply, Fin.ext_iff]; split_ifs <;> first | rfl | omega)
  obtain ⟨e, e', q, q', E⟩ := (functionalEquation_of_lEpsilonFactorsOfLt ⟨_, S⟩ m.lt_succ_self L).2 _ _
    ⟨m.lt_succ_self, _, S.wh.2 ⟨y, rfl⟩, _, S'.wh.2 ⟨y', rfl⟩, rfl, rfl⟩
  rw [show m + 1 - m - 1 = 0 by omega, w, rightTranslate_one₃, tilde_Wf, tilde_Wf, Ja.psi_half] at q'
  rw [Ja.psi_half] at q
  exact ⟨e, e', q, q', fun s => by simpa only [Nat.add_sub_cancel] using E s⟩
theorem compare {A B : ℤ → ℂ} (ha : (Function.support A).Finite) (hb : (Function.support B).Finite) (κ : ℂ) (D : ℤ)
    (h : ∀ s, ∑ᶠ N, A N * Xs v (1 - s) ^ N = κ * Xs v s ^ D * ∑ᶠ N, B N * Xs v s ^ N) (N : ℤ) :
    A (-(N + D)) * Xs v (-1) ^ (N + D) = κ * B N := by
  classical
  let S : Finset ℤ := ha.toFinset.image (fun N => -N) ∪ hb.toFinset.image (· + D)
  have n1 : ∀ K ∉ S, A (-K) = 0 := fun K k => by
    by_contra c
    exact k (Finset.mem_union_left _ (Finset.mem_image.2 ⟨-K, by simpa using c, by simp⟩))
  have n2 : ∀ K ∉ S, B (K - D) = 0 := fun K k => by
    by_contra c
    exact k (Finset.mem_union_right _ (Finset.mem_image.2 ⟨K - D, by simpa using c, by simp⟩))
  have := zero_of v (fun K => A (-K) * Xs v (-1) ^ K - κ * B (K - D)) S (fun K k => by simp [n1 K k, n2 K k]) fun u hu => by
    obtain ⟨s, rfl⟩ := exists_Xs_eq_of_ne_zero v hu
    have h1 : ∑ᶠ N, A N * Xs v (1 - s) ^ N = ∑ K ∈ S, A (-K) * Xs v (1 - s) ^ (-K) := by
      rw [← finsum_comp_equiv (Equiv.neg ℤ), finsum_eq_sum_of_support_subset (s := S)]
      · rfl
      · intro K k
        by_contra c
        exact k (by simp [n1 K c])
    have h2 : ∑ᶠ N, B N * Xs v s ^ N = ∑ K ∈ S, B (K - D) * Xs v s ^ (K - D) := by
      rw [← finsum_comp_equiv (Equiv.subRight D), finsum_eq_sum_of_support_subset (s := S)]
      · rfl
      · intro K k
        by_contra c
        exact k (by simp [n2 K c])
    have := h s
    rw [h1, h2, Finset.mul_sum] at this
    simp only [sub_mul, Finset.sum_sub_distrib]
    refine sub_eq_zero.2 ?_
    refine Eq.trans (Finset.sum_congr rfl fun K _ => ?_) (this.trans (Finset.sum_congr rfl fun K _ => ?_))
    · rw [Xs_one_sub_zpow_neg]; ring
    · rw [zpow_sub₀ (residueCardNegPow_ne_zero s)]
      have := zpow_ne_zero D (residueCardNegPow_ne_zero (v := v) s)
      field_simp
  have := congrFun this (N + D)
  simpa [sub_eq_zero] using this
end
section
variable {x : WeilDeligneTheory.Pt} {m : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V] {π : Representation ℂ (GG (m + 1) x.v) V} {Λ : V →ₗ[ℂ] ℂ} {y : V}
theorem fin_quot (Q1 : LaurentMultipleCoefficients) (P : ℂ[X]) {t : Fin m → ℂ} {L : ℕ} (hL : ∀ μ, torusWhittakerCoeff π Λ y μ ≠ 0 → ∀ i, -(L : ℤ) ≤ μ i) {Ψ e : ℂ → ℂ}
    (hs : ∀ᶠ s in lR, HasSum (fun N : ℤ => zetaSeriesCoeff π Λ y N t * Xs x.v s ^ N) (Ψ s)) (q : Quot x.v (scaledProduct P t) Ψ e) :
    (Function.support fun N => normalizedZetaCoeff π Λ P y N t).Finite ∧ ∀ s, e s = ∑ᶠ N : ℤ, normalizedZetaCoeff π Λ P y N t * Xs x.v s ^ N :=
  Q1 x (fun N => zetaSeriesCoeff π Λ y N t) (-(m * L : ℕ)) (scaledProduct P t) (m * P.natDegree + 1) Ψ e (fun N l => low_B hL l t)
    (Nat.lt_succ_of_le (natDegree_scaledProduct_le P t)) hs q
theorem kFixed_transposeInverse {ρ : Representation ℂ (GG (m + 1) x.v) V} (h : IsIntegralGLFixed ρ y) : IsIntegralGLFixed (tρ ρ) y := fun κ a => by
  rw [tρ_app, inverseTranspose_embed, h _ (BaseChangeAndInduction.S1.invTranspose_mem_integralGL a)]
end
end WeilDeligneDictionary.SymmetricLaurentCoefficients
namespace WeilDeligneDictionary.GenericNewVector
open SymplecticTransfer AdelicSymplecticBasics LocalHarmonicAnalysis LocalHarmonicAnalysis.WeilRepresentationPresentation SymplecticTransfer.LB AutomorphicRepresentationsGL SymplecticTransfer.E2 LocalHarmonicAnalysis.WhittakerTypeLFactors WeilDeligneDictionary.SymmetricLaurentCoefficients
open LocalHarmonicAnalysis.MirabolicRankinSelberg hiding WhittakerFunctionalData convergent_f0 convergent_fE row_bd x_supp lowerUnipotentIntegral_eq_whittakerFunction lowerUnipotentIntegral_smul_add_smul lowerUnipotentIntegral_unipotent_equivariant lowerUnipotentIntegral_transvection₂ sgn_ne res_all res_top equalRank_integral_satisfies_relations core_eq le_eq whittakerFunctionOfVector_transvection lowerRank_integral_satisfies_relations core_lt le_lt exists_LE ext
open BaseChangeAndInduction.S1 (UnramifiedPrincipalSeries₂)
theorem feC : AutomorphicRepresentationsGL.SupercuspidalCorrespondenceExists → SphericalVectorExists → LFactorLanglandsOrder → LEpsilonUnitaryPrincipalSeries → Ser → SphericalWhittakerDual₂ → LaurentMultipleCoefficients → FeC := by
  intro S12 Sp LO LU Se CD Q1 x m ρ ψ Λ P Pd c f D y t N hy ht
  choose z hz hr using fun i => log_uni x.v (ht i)
  have ht0 : Tor t := fun i e => by have := ht i; simp [e] at this
  have anti : Antitone fun i => (z i).re := fun i j _ => by simp only [hr]; rfl
  obtain ⟨Λ', y', sd⟩ := Sp x m ψ⁻¹ z (cont_inv D.ws.c) (unr_inv' D.unr) anti
  have T := whittakerTypeFunctional_of_mirabolic D.ws
  obtain ⟨Q, Qd, η, LL⟩ := LocalHarmonicAnalysis.WhittakerTypeLFactors.le_lt T sd.ws m.lt_succ_self D.pos
  have eQ := LO x m ρ ψ Λ P Pd c f D z Q Qd η anti LL
  obtain ⟨eQd, eη⟩ := LU S12 x m ρ ψ Λ P Pd c f D z Q Qd η hr LL
  simp only [hz] at eQ eQd eη
  have cs : IsCasselmanShalika ψ⁻¹ t (Wf (UnramifiedPrincipalSeries₂ x.v z).π Λ' y') := by simpa only [hz] using sd.cs
  obtain ⟨e, e', q, q', E⟩ := core T sd.ws LL y y'
  obtain ⟨-, ⟨L, hL⟩, -, -, h5⟩ := Se x m ρ.Y ρ.π ψ Λ y D.ws D.unr hy
  obtain ⟨-, ⟨L', hL'⟩, -, -, h5'⟩ := Se x m ρ.Y (tρ ρ.π) ψ⁻¹ (tΛ ρ.π Λ) y D.ws.tilde_whittakerData (unr_inv' D.unr) (kFixed_transposeInverse hy)
  have s1 := h5 _ (UnramifiedPrincipalSeries₂ x.v z).π Λ' y' t sd.ws cs
  have s2 := h5' _ (tρ (UnramifiedPrincipalSeries₂ x.v z).π) (tΛ (UnramifiedPrincipalSeries₂ x.v z).π Λ') y' (fun i => (t i)⁻¹) sd.ws.tilde_whittakerType
    (CD x m _ (UnramifiedPrincipalSeries₂ x.v z).π ψ⁻¹ Λ' y' t (unr_inv' D.unr) ht0 cs)
  subst eQ
  subst eQd
  have f1 := fin_quot Q1 P hL s1 q
  have f2 := fin_quot Q1 Pd hL' s2 q'
  refine compare f2.1 f1.1 (c ^ m * (∏ i, t i) ^ f) (m * f) (fun s => ?_) N
  rw [← f2.2, ← f1.2, E, sd.sg, one_pow, one_mul, eη]
theorem finX : Ser → Vanish → FeC → NormalizedZetaSymmetricFinite := by
  intro Se Va Fe x m ρ ψ Λ P Pd c f D y hy
  obtain ⟨-, ⟨L, hL⟩, h3, h4, -⟩ := Se x m ρ.Y ρ.π ψ Λ y D.ws D.unr hy
  obtain ⟨-, ⟨L', hL'⟩, -, -, -⟩ := Se x m ρ.Y (tρ ρ.π) ψ⁻¹ (tΛ ρ.π Λ) y D.ws.tilde_whittakerData (unr_inv' D.unr) (kFixed_transposeInverse hy)
  have sX := sym_X h3 P
  have lo : ∀ N : ℤ, N < -(m * L : ℕ) → ∀ t, normalizedZetaCoeff ρ.π Λ P y N t = 0 := fun N l t => low_X hL P l t
  have up : ∀ N : ℤ, (m : ℤ) * L' - m * f < N → ∀ t, Tor t → normalizedZetaCoeff ρ.π Λ P y N t = 0 := fun N l =>
    Va m _ (sX N).1 fun t ht => by
      have := Fe x m ρ ψ Λ P Pd c f D y t N hy ht
      rw [low_X hL' Pd (by push_cast; linarith), zero_mul] at this
      have T0 : ∏ i, t i ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ e => by have := ht i; simp [e] at this
      exact (mul_eq_zero.1 this.symm).resolve_left (mul_ne_zero (pow_ne_zero _ D.ne) (zpow_ne_zero _ T0))
  let A : ℤ := min (-(m * L : ℕ)) 0
  let B : ℤ := max ((m : ℤ) * L' - m * f) 0
  let S : Finset ℤ := Finset.Icc A B
  have out : ∀ N ∉ S, ∀ t, Tor t → normalizedZetaCoeff ρ.π Λ P y N t = 0 := fun N k t ht => by
    rcases lt_or_ge N A with l | l
    · exact lo N (lt_of_lt_of_le l (min_le_left _ _)) t
    · have : B < N := by
        by_contra c
        exact k (Finset.mem_Icc.2 ⟨l, not_lt.1 c⟩)
      exact up N (lt_of_le_of_lt (le_max_left _ _) this) t ht
  have tot : ∀ t, Tor t → normalizedZetaTotal ρ.π Λ P y t = ∑ N ∈ S, normalizedZetaCoeff ρ.π Λ P y N t := fun t ht =>
    finsum_eq_sum_of_support_subset _ fun N k => by
      by_contra c
      exact k (out N c t ht)
  refine ⟨sX, ⟨A, B, fun N t ht n => ?_⟩, sym_congr tot (sym_sum _ fun N _ => sX N), fun h1 N t ht => ?_⟩
  · exact Finset.mem_Icc.1 (by_contra fun k => n (out N k t ht))
  have z0 : (0 : ℤ) ∈ S := Finset.mem_Icc.2 ⟨min_le_right _ _, le_max_right _ _⟩
  have := zero_of x.v (fun N => normalizedZetaCoeff ρ.π Λ P y N t - if N = 0 then 1 else 0) S (fun N k => by
      have : N ≠ 0 := fun e => k (e ▸ z0)
      simp [out N k t ht, this]) fun u hu => by
    have tu : Tor (u • t) := fun i => by simpa using ⟨hu, ht i⟩
    have a := h1 _ tu
    rw [tot _ tu] at a
    simp only [sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', if_pos z0, zpow_zero]
    rw [sub_eq_zero, ← a]
    exact Finset.sum_congr rfl fun N _ => by rw [smul_X h4 P N ht hu, mul_comm]
  exact sub_eq_zero.1 (congrFun this N)
end WeilDeligneDictionary.GenericNewVector
end
end
