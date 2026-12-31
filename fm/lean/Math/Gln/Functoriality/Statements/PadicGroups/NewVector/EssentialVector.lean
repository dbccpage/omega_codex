import Gln.Functoriality.Statements.PadicGroups.NewVector.Defs
import Gln.Functoriality.SmallRank.PadicGroups.GelfandKazhdan.CanonicalAverage
import Gln.Functoriality.SmallRank.LFunctions.LocalRankinSelberg.WhittakerType
import Gln.Functoriality.SmallRank.LFunctions.LocalRankinSelberg.LocalConverseTheorem
import Gln.Functoriality.SmallRank.HeckeAlgebras.SphericalRepresentations.CasselmanShalika
section
open NumberField IsDedekindDomain Matrix Filter Topology MeasureTheory Polynomial
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace WeilDeligneDictionary.ZetaQuotientVanishing
open SymplecticTransfer AdelicSymplecticBasics LocalHarmonicAnalysis LocalHarmonicAnalysis.WeilRepresentationPresentation SymplecticTransfer.LB AutomorphicRepresentationsGL SymplecticTransfer.E2 LocalHarmonicAnalysis.WhittakerTypeLFactors WeilDeligneDictionary.GenericNewVector
open LocalHarmonicAnalysis.MirabolicRankinSelberg hiding WhittakerFunctionalData convergent_f0 convergent_fE row_bd x_supp lowerUnipotentIntegral_eq_whittakerFunction lowerUnipotentIntegral_smul_add_smul lowerUnipotentIntegral_unipotent_equivariant lowerUnipotentIntegral_transvection₂ sgn_ne res_all res_top equalRank_integral_satisfies_relations core_eq le_eq whittakerFunctionOfVector_transvection lowerRank_integral_satisfies_relations core_lt le_lt exists_LE ext
open AutomorphicComparison (Rp GLv ParabolicInducedSpace)
open BaseChangeAndInduction.S1 (UnramifiedPrincipalSeries₂ fin_deg)
variable {F : Type} [Field F] [NumberField F] {v : Pl F} {m : ℕ} {ψ : AddChar (Fv F v) Circle} {Q : ℂ[X]}
def LaurentVanishingAtOne (v : Pl F) (Q : ℂ[X]) : Submodule ℂ (ℂ → ℂ) where
  carrier := {Ψ | ∃ e, La v e ∧ e 0 = 0 ∧ ∀ᶠ s in lR, e s = Ψ s * Q.eval (Xs v s)}
  zero_mem' := ⟨_, isLaurentPolynomialIn_const 0, rfl, by simp⟩
  add_mem' := fun ⟨_, a1, a2, a3⟩ ⟨_, b1, b2, b3⟩ =>
    ⟨_, a1.add b1, by simp [a2, b2], (a3.and b3).mono fun s c => by simp [c.1, c.2, add_mul]⟩
  smul_mem' := fun c _ ⟨_, a1, a2, a3⟩ =>
    ⟨_, (isLaurentPolynomialIn_const c).mul a1, by simp [a2], a3.mono fun s c => by simp [c, mul_assoc]⟩
theorem van_congr {Ψ Ψ' : ℂ → ℂ} (h : Ψ ∈ LaurentVanishingAtOne v Q) (e : ∀ᶠ s in lR, Ψ' s = Ψ s) : Ψ' ∈ LaurentVanishingAtOne v Q :=
  let ⟨_, a1, a2, a3⟩ := h
  ⟨_, a1, a2, (a3.and e).mono fun s c => by rw [c.1, c.2]⟩
theorem van_mul {Ψ d : ℂ → ℂ} (hd : La v d) (h : Ψ ∈ LaurentVanishingAtOne v Q) : d * Ψ ∈ LaurentVanishingAtOne v Q :=
  let ⟨_, a1, a2, a3⟩ := h
  ⟨_, hd.mul a1, by simp [a2], a3.mono fun s c => by simp [c, mul_assoc]⟩
theorem la_nd_const_sub (x : GG m v) (c : ℂ) : La v fun s => nd (c - s) x := La_nt_sub (GeneralLinearGroup.det x) c
theorem van_rel {f1 f2 f3 : GG m v → ℂ} (h1 : Cv f1) (h2 : Cv f2) (h3 : Cv f3) (a b : ℂ) {c : ℂ} (x : GG m v)
    (e : ∀ g, f1 g = a * f2 g + b * f3 (g * x)) (v2 : QuotientZetaIntegral c f2 ∈ LaurentVanishingAtOne v Q) (v3 : QuotientZetaIntegral c f3 ∈ LaurentVanishingAtOne v Q) : QuotientZetaIntegral c f1 ∈ LaurentVanishingAtOne v Q :=
  van_congr (add_mem (Submodule.smul_mem _ a v2) (Submodule.smul_mem _ b (van_mul (la_nd_const_sub x c) v3)))
    ((Zt_linear_quasi_invariant h1 h2 h3 a b c x e).mono fun s r => by rw [r]; simp [mul_assoc])
theorem van_not {Ψ : ℂ → ℂ} (h : Ψ ∈ LaurentVanishingAtOne v Q) (q : Quot v Q Ψ 1) : False := by
  obtain ⟨e, a1, a2, a3⟩ := h
  have := quot_uniq (quot_iff.2 ⟨a1, a3⟩) q
  simp [this] at a2
variable {V V' : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup V'] [Module ℂ V'] {Λ : V →ₗ[ℂ] ℂ} {Λ' : V' →ₗ[ℂ] ℂ}
  {ρ : Representation ℂ (GG (m + 1) v) V} {ρ' : Representation ℂ (GG m v) V'}
theorem zeta_mem_laurentVanishingAtOne_of_eq_zero {f : GG m v → ℂ} (c : ℂ) (h : ∀ g, f g = 0) : QuotientZetaIntegral c f ∈ LaurentVanishingAtOne v Q := by
  have : QuotientZetaIntegral c f = 0 := funext fun s => by simp only [QuotientZetaIntegral, h, intN]; simp
  rw [this]; exact zero_mem _
set_option backward.isDefEq.respectTransparency true in
theorem exists_fixed_sub_mem {π : Representation ℂ (GG m v) V} (hs : Smooth π) (A : Submodule ℂ V) (y : V) :
    ∃ a, (∀ κ ∈ IntegralGLSubgroup v (Fin m), π κ a = a) ∧ ((∀ κ ∈ IntegralGLSubgroup v (Fin m), π κ y - y ∈ A) → a - y ∈ A) :=
  haveI : SecondCountableTopology (GG m v) := SymplecticTransfer.glSecondCountable
  have D : GelfandKazhdan.AD π (IntegralGLSubgroup v (Fin m)) fun _ => 1 := ⟨hs, integralGLSubgroup_compact, GelfandKazhdan.chr_one _⟩
  ⟨GelfandKazhdan.av D y, fun κ hκ => (one_smul _ _).symm.trans (GelfandKazhdan.smul_action_average D hκ y), fun h => (Submodule.Quotient.eq A).1
    (GelfandKazhdan.map_average_eq_of_forall D A.mkQ fun j hj => by rw [one_smul]; exact (Submodule.Quotient.eq A).2 (h j hj))⟩
theorem van_all (S : WhittakerTypeFunctional ρ ψ Λ) (S' : WhittakerTypeFunctional ρ' ψ⁻¹ Λ') {y' : V'} (fx : ∀ κ ∈ IntegralGLSubgroup v (Fin m), ρ' κ y' = y')
    (gen : Submodule.span ℂ (Set.range fun g => ρ' g y') = ⊤) {c : ℂ}
    (h : ∀ y, IsIntegralGLFixed ρ y → QuotientZetaIntegral c (f0 ρ Λ ρ' Λ' m.le_succ (y, y')) ∈ LaurentVanishingAtOne v Q) (y w) :
    QuotientZetaIntegral c (f0 ρ Λ ρ' Λ' m.le_succ (y, w)) ∈ LaurentVanishingAtOne v Q := by
  have cv : ∀ x, Cv (f0 ρ Λ ρ' Λ' m.le_succ x) := convergent_f0 S S' m.lt_succ_self
  let A : Submodule ℂ V :=
    { carrier := {y | QuotientZetaIntegral c (f0 ρ Λ ρ' Λ' m.le_succ (y, y')) ∈ LaurentVanishingAtOne v Q}
      zero_mem' := zeta_mem_laurentVanishingAtOne_of_eq_zero c fun g => by simp [f0, Wf]
      add_mem' := fun a b => van_rel (cv _) (cv _) (cv _) 1 1 1 (fun g => by simp [f0, Wf, add_mul]) a b
      smul_mem' := fun a _ b => van_rel (cv _) (cv _) (cv _) a 0 1 (fun g => by simp [f0, Wf, mul_assoc]) b b }
  have hA : ∀ y, y ∈ A := fun y => by
    obtain ⟨a, a1, a2⟩ := exists_fixed_sub_mem (Jac.smooth_comp S.a.1 (emb m.le_succ) (emb_cont _)) A y
    have b : a - y ∈ A := a2 fun j hj => by
      refine van_congr (zero_mem _) ?_
      filter_upwards [Zt_linear_quasi_invariant (cv (ρ (emb m.le_succ j) y - y, y')) (cv (y, y')) (cv (y, y')) (-1) 1 c j fun g => by
        simp only [f0, Wf, map_sub, map_mul, Module.End.mul_apply, fx j hj]; ring] with s r
      refine r.trans ?_
      rw [normDetPow_of_mem_integralGL _ hj]; simp
    have := A.sub_mem (show a ∈ A from h a a1) b
    rwa [sub_sub_cancel] at this
  let B : Submodule ℂ V' :=
    { carrier := {w | ∀ y, QuotientZetaIntegral c (f0 ρ Λ ρ' Λ' m.le_succ (y, w)) ∈ LaurentVanishingAtOne v Q}
      zero_mem' := fun y => zeta_mem_laurentVanishingAtOne_of_eq_zero c fun g => by simp [f0, Wf]
      add_mem' := fun a b y => van_rel (cv _) (cv _) (cv _) 1 1 1 (fun g => by simp [f0, Wf, mul_add]) (a y) (b y)
      smul_mem' := fun a _ b y => van_rel (cv _) (cv _) (cv _) a 0 1 (fun g => by simp [f0, Wf, mul_left_comm]) (b y) (b y) }
  have : ⊤ ≤ B := gen ▸ Submodule.span_le.2 (by
    rintro _ ⟨g, rfl⟩ y
    exact van_rel (cv _) (cv (y, y')) (cv (ρ (emb m.le_succ g⁻¹) y, y')) 0 1 g (fun h => by
      simp only [f0, Wf, ← pi_mul, ← map_mul, mul_inv_cancel_right, zero_mul, zero_add, one_mul]) (hA y) (hA _))
  exact this (Submodule.mem_top (x := w)) y
theorem natDegree_scaledProduct_lt (P : ℂ[X]) (t : Fin m → ℂ) : (scaledProduct P t).natDegree < m * P.natDegree + 1 := by
  refine Nat.lt_succ_of_le ((natDegree_prod_le _ _).trans ((Finset.sum_le_card_nsmul _ _ P.natDegree fun j _ => ?_).trans_eq (by simp)))
  refine natDegree_comp_le.trans ?_
  have := (natDegree_C_mul_le (t j) X).trans natDegree_X_le
  simpa using Nat.mul_le_mul_left P.natDegree this
theorem zetaSeriesCoeff_eq_zero_below {y} {L : ℕ} (h : ∀ μ, torusWhittakerCoeff ρ Λ y μ ≠ 0 → ∀ i, -(L : ℤ) ≤ μ i) (t) :
    ∀ N < -(m * L : ℤ), zetaSeriesCoeff ρ Λ y N t = 0 := fun N l => by
  rw [zetaSeriesCoeff, finsum_mem_eq_zero_of_forall_eq_zero, mul_zero]
  intro μ a
  refine mul_eq_zero_of_left (by_contra fun z => ?_) _
  have := Finset.sum_le_sum (s := Finset.univ) fun i _ => h μ z i
  rw [a.2] at this
  simp at this
  linarith
theorem unr_inv (h : Unram v ψ) : Unram v ψ⁻¹ := ⟨fun x hx => by rw [AddChar.inv_apply', h.1 x hx, inv_one],
  let ⟨x, a, b⟩ := h.2; ⟨x, a, by rwa [AddChar.inv_apply', inv_ne_one]⟩⟩
theorem fin_supp {y} {L : ℕ} (h : ∀ μ, torusWhittakerCoeff ρ Λ y μ ≠ 0 → ∀ i, -(L : ℤ) ≤ μ i) (N : ℤ) (t) :
    ({μ : Fin m → ℤ | Antitone μ ∧ ∑ i, μ i = N} ∩ Function.support fun μ => torusWhittakerCoeff ρ Λ y μ * schur μ t).Finite :=
  (fin_deg L N).subset fun μ a => ⟨h μ (left_ne_zero_of_mul a.2), a.1.2⟩
theorem zetaSeriesCoeff_add {y y'} {L L' : ℕ} (h : ∀ μ, torusWhittakerCoeff ρ Λ y μ ≠ 0 → ∀ i, -(L : ℤ) ≤ μ i)
    (h' : ∀ μ, torusWhittakerCoeff ρ Λ y' μ ≠ 0 → ∀ i, -(L' : ℤ) ≤ μ i) (N t) :
    zetaSeriesCoeff ρ Λ (y + y') N t = zetaSeriesCoeff ρ Λ y N t + zetaSeriesCoeff ρ Λ y' N t := by
  rw [zetaSeriesCoeff, zetaSeriesCoeff, zetaSeriesCoeff, ← mul_add, ← finsum_mem_add_distrib' (fin_supp h N t) (fin_supp h' N t)]
  simp only [torusWhittakerCoeff, Wf, map_add, mul_add, add_mul]
theorem zetaSeriesCoeff_const_smul (a : ℂ) (y N t) : zetaSeriesCoeff ρ Λ (a • y) N t = a * zetaSeriesCoeff ρ Λ y N t := by
  rw [zetaSeriesCoeff, zetaSeriesCoeff, mul_left_comm, ← smul_eq_mul a, smul_finsum]
  congr 2; funext μ
  rw [smul_finsum]
  congr 1; funext _
  simp only [torusWhittakerCoeff, Wf, map_smul, smul_eq_mul]; ring
theorem normalizedZetaTotal_smul (P) (a : ℂ) (y t) : normalizedZetaTotal ρ Λ P (a • y) t = a * normalizedZetaTotal ρ Λ P y t := by
  rw [normalizedZetaTotal, normalizedZetaTotal, ← smul_eq_mul a, smul_finsum]
  congr 1; funext N
  simp only [normalizedZetaCoeff, zetaSeriesCoeff_const_smul, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring
theorem normalizedZetaTotal_of_shift {P y y' t} {a b : ℂ} {k : ℤ} (h : ∀ N, zetaSeriesCoeff ρ Λ y' N t * b = a * zetaSeriesCoeff ρ Λ y (N + k) t) :
    normalizedZetaTotal ρ Λ P y' t * b = a * normalizedZetaTotal ρ Λ P y t := by
  rw [normalizedZetaTotal, normalizedZetaTotal, ← smul_eq_mul a, smul_finsum, mul_comm, ← smul_eq_mul b, smul_finsum,
    ← finsum_comp_equiv (f := fun N => a • normalizedZetaCoeff ρ Λ P y N t) (Equiv.addRight k)]
  congr 1; funext N
  simp only [normalizedZetaCoeff, smul_eq_mul, Finset.mul_sum, Equiv.coe_addRight]
  exact Finset.sum_congr rfl fun i _ => by
    rw [show N + k - i = N - i + k by ring]
    linear_combination (scaledProduct P t).coeff i * h (N - i)
end WeilDeligneDictionary.ZetaQuotientVanishing
end
end
section
open NumberField IsDedekindDomain Matrix Filter Topology MeasureTheory Polynomial
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace WeilDeligneDictionary.GenericNewVector
open SymplecticTransfer AdelicSymplecticBasics LocalHarmonicAnalysis LocalHarmonicAnalysis.WeilRepresentationPresentation SymplecticTransfer.LB AutomorphicRepresentationsGL SymplecticTransfer.E2 LocalHarmonicAnalysis.WhittakerTypeLFactors WeilDeligneDictionary.ZetaQuotientVanishing
open LocalHarmonicAnalysis.MirabolicRankinSelberg hiding WhittakerFunctionalData convergent_f0 convergent_fE row_bd x_supp lowerUnipotentIntegral_eq_whittakerFunction lowerUnipotentIntegral_smul_add_smul lowerUnipotentIntegral_unipotent_equivariant lowerUnipotentIntegral_transvection₂ sgn_ne res_all res_top equalRank_integral_satisfies_relations core_eq le_eq whittakerFunctionOfVector_transvection lowerRank_integral_satisfies_relations core_lt le_lt exists_LE ext
open AutomorphicComparison (Rp GLv ParabolicInducedSpace)
open BaseChangeAndInduction.S1 (UnramifiedPrincipalSeries₂ fin_deg)
theorem noZero : SphericalVectorExists → LFactorLanglandsOrder → Ser → LaurentMultipleCoefficients → NormalizedZetaSymmetricFinite → NoZero := by
  intro h1 h2 h3 h4 h5 x m ρ ψ Λ P Pd c f D t ht
  by_contra! z0
  choose z hz using fun i => Sph.exists_log x.v (inv_ne_zero (ht i))
  have e : ∀ i, Xs x.v (z i) = t i := fun i => by rw [Xs, Complex.cpow_neg, hz, inv_inv]
  let σ := Tuple.sort fun i => -(z i).re
  have an : Antitone fun i => ((z ∘ σ) i).re := fun i j l =>
    neg_le_neg_iff.1 (Tuple.monotone_sort (fun i => -(z i).re) l)
  have z1 : ∀ y, IsIntegralGLFixed ρ.π y → normalizedZetaTotal ρ.π Λ P y (fun i => Xs x.v ((z ∘ σ) i)) = 0 := fun y hy => by
    rw [← z0 y hy, ← (h5 x m ρ ψ Λ P Pd c f D y hy).2.2.1.2 σ t ht]
    congr 1; funext i; exact e _
  generalize z ∘ σ = w at an z1
  obtain ⟨Λ', y', S⟩ := h1 x m ψ⁻¹ w (cont_inv D.ws.c) (unr_inv D.unr) an
  have T := whittakerTypeFunctional_of_mirabolic D.ws
  obtain ⟨Q, Qd, η, L⟩ := le_lt T S.ws m.lt_succ_self D.pos
  obtain rfl := h2 x m ρ ψ Λ P Pd c f D w Q Qd η an L
  obtain ⟨-, q1, Ψ, q2, q3⟩ := L.1
  refine van_not (Submodule.span_le.2 ?_ q2) q3
  rintro _ ⟨_, a, _, b, rfl⟩
  obtain ⟨y0, rfl⟩ := T.wh.1 a
  obtain ⟨w0, rfl⟩ := S.ws.wh.1 b
  rw [Ja.psi_half]
  refine van_all T S.ws S.fx S.gen (fun y hy => ?_) y0 w0
  obtain ⟨g, q⟩ := q1 _ ⟨_, T.wh.2 ⟨y, rfl⟩, _, S.ws.wh.2 ⟨y', rfl⟩, rfl⟩
  rw [Ja.psi_half] at q
  obtain ⟨-, ⟨l, hl⟩, -, -, r⟩ := h3 x m _ ρ.π ψ Λ y D.ws D.unr hy
  have := (h4 x _ _ _ _ _ g (zetaSeriesCoeff_eq_zero_below hl _) (natDegree_scaledProduct_lt P _) (r _ _ Λ' y' _ S.ws S.cs) q).2 0
  refine ⟨g, (quot_iff.1 q).1, this.trans (Eq.trans ?_ (z1 y hy)), (quot_iff.1 q).2⟩
  simp only [Xs, neg_zero, Complex.cpow_zero, _root_.one_zpow, mul_one]
  rfl
theorem essential : Ser → NormalizedZetaSymmetricFinite → Hecke → NoZero → Null → Essential := by
  intro h1 h2 h3 h4 h5 x m ρ ψ Λ P Pd c f D
  have X := h2 x m ρ ψ Λ P Pd c f D
  have H := h3 x m ρ ψ Λ P Pd c f D
  have fs : ∀ y, IsIntegralGLFixed ρ.π y → ∀ t, Tor t → (Function.support fun N => normalizedZetaCoeff ρ.π Λ P y N t).Finite := fun y hy t ht =>
    let ⟨A, B, h⟩ := (X y hy).2.1
    (Set.finite_Icc A B).subset fun N a => h N t ht a
  let I : Submodule ℂ ((Fin m → ℂ) → ℂ) :=
    { carrier := {G | ∃ y, IsIntegralGLFixed ρ.π y ∧ ∀ t, Tor t → G t = normalizedZetaTotal ρ.π Λ P y t}
      zero_mem' := ⟨0, fun _ _ => map_zero _, fun t _ => by simpa using (normalizedZetaTotal_smul (ρ := ρ.π) (Λ := Λ) P 0 0 t).symm⟩
      add_mem' := by
        rintro G G' ⟨y, a, b⟩ ⟨y', a', b'⟩
        refine ⟨y + y', fun κ k => by rw [map_add, a κ k, a' κ k], fun t ht => ?_⟩
        obtain ⟨-, ⟨l, hl⟩, -⟩ := h1 x m _ ρ.π ψ Λ y D.ws D.unr a
        obtain ⟨-, ⟨l', hl'⟩, -⟩ := h1 x m _ ρ.π ψ Λ y' D.ws D.unr a'
        rw [Pi.add_apply, b t ht, b' t ht, normalizedZetaTotal, normalizedZetaTotal, normalizedZetaTotal, ← finsum_add_distrib (fs y a t ht) (fs y' a' t ht)]
        simp only [normalizedZetaCoeff, zetaSeriesCoeff_add hl hl', mul_add, Finset.sum_add_distrib]
      smul_mem' := by
        rintro r G ⟨y, a, b⟩
        exact ⟨r • y, fun κ k => by rw [map_smul, a κ k], fun t ht => by rw [normalizedZetaTotal_smul, ← b t ht]; rfl⟩ }
  obtain ⟨G, ⟨y, a, b⟩, e⟩ := h5 m I (by
      rintro G ⟨y, a, b⟩
      obtain ⟨⟨p, N, r⟩, s⟩ := (X y a).2.2.1
      exact ⟨⟨p, N, fun t ht => by rw [b t ht, r t ht]⟩, fun σ t ht => by
        rw [b t ht, b (t ∘ σ) fun i => ht _, s σ t ht]⟩) (by
      rintro G ⟨y, a, b⟩ i hi
      obtain ⟨y1, a1, r⟩ := (H y a).1 i hi
      refine ⟨_, ⟨y1, a1, fun _ _ => rfl⟩, fun t ht => ?_⟩
      rw [b t ht]
      exact (mul_one _).symm.trans (normalizedZetaTotal_of_shift (k := -i) fun N => (mul_one _).trans (r N t ht))) (by
      rintro G ⟨y, a, b⟩
      obtain ⟨y1, a1, r⟩ := (H y a).2
      refine ⟨_, ⟨y1, a1, fun _ _ => rfl⟩, fun t ht => ?_⟩
      rw [b t ht]
      exact (normalizedZetaTotal_of_shift (k := m) fun N => (r N t ht).trans (one_mul _).symm).trans (one_mul _)) (fun t ht =>
      let ⟨y, a, b⟩ := h4 x m ρ ψ Λ P Pd c f D t ht
      ⟨_, ⟨y, a, fun _ _ => rfl⟩, b⟩)
  exact ⟨y, a, (X y a).2.2.2 fun t ht => (b t ht).symm.trans (e t ht)⟩
end WeilDeligneDictionary.GenericNewVector
end
end
