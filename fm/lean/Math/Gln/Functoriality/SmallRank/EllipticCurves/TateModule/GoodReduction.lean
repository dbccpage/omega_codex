import Gln.Functoriality.SmallRank.EllipticCurves.TateModule.Defs
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Functoriality.SmallRank.Statements.UnitaryShimuraVariety.ShimuraDatum
import Gln.Functoriality.SmallRank.LocalFields.WeilGroup.ChangeOfField
import Gln.Functoriality.SmallRank.ClassFieldTheory.ArtinMap.ReciprocityStatements
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Valuations.ValuationExtensions.ResidueFieldAlgebraicallyClosed
section
open WeierstrassCurve CharactersWithLocalConditions AutomorphyLiftingStatement NumberField IsLocalRing
open scoped Classical Pointwise
noncomputable section
namespace EllipticTateModule.GoodReductionValuationRing
variable {O O' : ValuationSubring Qb} {P : Ideal Zb} {k k' : Fld} {g : G}

theorem exO (hP : P.IsMaximal) : ∃ O, IsValuationRingOf O P := by
  obtain ⟨O, h1, h2⟩ := Ideal.image_subset_nonunits_valuationSubring
    (A := (integralClosure ℤ Qb).toSubring) P hP.ne_top
  have a : ∀ x : Zb, O.valuation x ≤ 1 := fun x => (O.valuation_le_one_iff _).2 (h1 x.2)
  have b : ∀ x ∈ P, O.valuation (x : Zb) < 1 := fun x hx => (O.mem_nonunits_iff).1 (h2 ⟨x, hx, rfl⟩)
  refine ⟨O, fun x => ⟨h1 x.2, b x, fun h => by_contra fun hx => ?_⟩⟩
  obtain ⟨y, i, hi, e⟩ := hP.exists_inv hx
  have : O.valuation ((y : Qb) * x + i) < 1 := O.valuation.map_add_lt
    (by rw [map_mul]; exact mul_lt_one_of_nonneg_of_lt_one_right (a y) zero_le h) (b i hi)
  rw [show (y : Qb) * x + i = 1 from congrArg (fun z : Zb => (z : Qb)) e, map_one] at this
  exact this.false

theorem v1 (h : IsValuationRingOf O P) {b : Zb} (hb : b ∉ P) : O.valuation b = 1 :=
  le_antisymm ((O.valuation_le_one_iff _).2 (h b).1) (not_lt.1 fun c => hb ((h b).2.2 c))

theorem frac (hP : P.IsMaximal) (h : IsValuationRingOf O P) {x : Qb} : x ∈ O ↔ ∃ a b : Zb, b ∉ P ∧ x * b = a := by
  have key : ∀ x ∈ (UnitarySimilitudeShimura.ClosureValuationRing.toQ P).range, ∃ a b : Zb, b ∉ P ∧ x * b = a := by
    rintro _ ⟨y, rfl⟩
    obtain ⟨⟨a, s⟩, e⟩ := IsLocalization.surj P.primeCompl y
    have q : ∀ z : Zb, UnitarySimilitudeShimura.ClosureValuationRing.toQ P (algebraMap _ _ z) = z :=
      IsLocalization.lift_eq (M := P.primeCompl) (S := UnitarySimilitudeShimura.ClosureValuationRing P) _
    exact ⟨a, s, s.2, by rw [← q, ← q, ← map_mul, e]⟩
  refine ⟨fun hx => ?_, fun ⟨a, b, hb, e⟩ => ?_⟩
  · rcases UnitaryShimuraModels.GenericFibreUniqueness.mem_or_inv P x with c | c
    · exact key _ c
    by_cases x0 : x = 0
    · exact ⟨0, 1, (Ideal.ne_top_iff_one _).1 hP.ne_top, by simp [x0]⟩
    obtain ⟨a, b, hb, e⟩ := key _ c
    have e' : x * a = b := by rw [← e]; field_simp
    refine ⟨b, a, fun ha => (v1 h hb).not_lt ?_, e'⟩
    rw [← e', map_mul]
    exact mul_lt_one_of_nonneg_of_lt_one_right ((O.valuation_le_one_iff _).2 hx) zero_le ((h a).2.1 ha)
  · have := (O.valuation_le_one_iff _).2 (h a).1
    rwa [← e, map_mul, v1 h hb, mul_one, O.valuation_le_one_iff] at this

theorem smul_mem_valuationSubring_iff (hP : P.IsMaximal) (h : IsValuationRingOf O P) (h' : IsValuationRingOf O' (g • P)) {x : Qb} : g x ∈ O' ↔ x ∈ O := by
  rw [frac hP h, frac (WeilDeligneTheory.smul_max hP g) h']
  refine ⟨fun ⟨a, b, hb, e⟩ => ⟨g⁻¹ • a, g⁻¹ • b, ?_, g.injective ?_⟩, fun ⟨a, b, hb, e⟩ => ⟨g • a, g • b, ?_, ?_⟩⟩
  · rwa [← Ideal.mem_pointwise_smul_iff_inv_smul_mem]
  · rw [map_mul, ← coe_smul, ← coe_smul, smul_inv_smul, smul_inv_smul, e]
  · rwa [Ideal.smul_mem_pointwise_smul_iff]
  · rw [coe_smul, coe_smul, ← map_mul, e]

theorem rd (O : ValuationSubring Qb) : IsResidueEmbedding O.valuation (rs O) := by
  refine ⟨?_, fun x y a b => ?_, fun x y a b => ?_, fun x a => ?_⟩ <;>
    try simp only [O.valuation_le_one_iff] at *
  · rw [rs, dif_pos O.one_mem]; exact map_one _
  · rw [rs, rs, rs, dif_pos a, dif_pos b, dif_pos (O.add_mem _ _ a b), ← map_add]; rfl
  · rw [rs, rs, rs, dif_pos a, dif_pos b, dif_pos (O.mul_mem _ _ a b), ← map_mul]; rfl
  · rw [rs, dif_pos a, residue_eq_zero_iff, O.valuation_lt_one_iff]

def th (h : IsValuationRingOf O P) : Zb →+* ResidueField O :=
  (residue O).comp ((algebraMap Zb Qb).codRestrict O fun x => (h x).1)
theorem rs_eq_th_of_Ctr (h : IsValuationRingOf O P) (a : Zb) : rs O a = th h a := dif_pos (h a).1
theorem th0 (h : IsValuationRingOf O P) (a : Zb) : th h a = 0 ↔ a ∈ P := by
  rw [← rs_eq_th_of_Ctr, (rd O).ker _ ((O.valuation_le_one_iff _).2 (h a).1), (h a).2]

theorem residue_decomposition_smul (hP : P.IsMaximal) (h : IsValuationRingOf O P) (hg : g ∈ Dec P) (σ : ResidueField O →+* ResidueField O)
    (hσ : ∀ a, th h (g • a) = σ (th h a)) {x : Qb} (hx : x ∈ O) : rs O (g x) = σ (rs O x) := by
  obtain ⟨a, b, hb, e⟩ := (frac hP h).1 hx
  have m : ∀ x ∈ O, ∀ b : Zb, rs O (x * b) = rs O x * th h b := fun x hx b => by
    rw [(rd O).mul _ _ ((O.valuation_le_one_iff _).2 hx) ((O.valuation_le_one_iff _).2 (h b).1), rs_eq_th_of_Ctr]
  have e1 := m _ hx b
  have e2 := m _ ((smul_mem_valuationSubring_iff hP h (mem_Dec.1 hg ▸ h)).2 hx) (g • b)
  rw [coe_smul, ← map_mul, e, ← coe_smul, rs_eq_th_of_Ctr h, hσ, hσ, ← rs_eq_th_of_Ctr h a, ← e, e1, map_mul] at e2
  exact (mul_right_cancel₀ ((map_ne_zero σ).2 fun c => hb ((th0 h b).1 c)) e2).symm

theorem exp (hP : P.IsMaximal) : ∃ p : ℕ, p.Prime ∧ (p : Zb) ∈ P := by
  have hm : (P.under ℤ).IsMaximal := CompatibilityTheory.Ideal.isMaximal_comap_of_isIntegral_of_isMaximal P
  obtain ⟨p, hp, e⟩ := (Ideal.isPrime_int_iff.1 hm.isPrime).resolve_left
    (Ring.ne_bot_of_isMaximal_of_not_isField hm Int.not_isField)
  have : (p : ℤ) ∈ P.under ℤ := e ▸ Ideal.mem_span_singleton_self _
  exact ⟨p, hp, by simpa [Ideal.mem_comap] using this⟩

theorem placeNorm_eq_of_local_le_gal [FiniteDimensional ℚ k] [FiniteDimensional ℚ k'] [P.IsMaximal] (h : k ≤ k')
    (hl : loc k P ≤ Gal k') : normOfPlaceUnder k' P = normOfPlaceUnder k P := by
  obtain ⟨f, f0, hf⟩ := WeilDeligneTheory.exists_residueCard_eq_pow₃ h P
  obtain ⟨φ, hφ⟩ := WeilDeligneTheory.ex_frob k P
  have : f = 1 := by_contra fun c => one_ne_zero
    (WeilDeligneTheory.small_deg (r := 1) hf (by omega) (by simpa using WeilDeligneTheory.frob_iff.1 hφ) (hl (WeilDeligneTheory.frob_loc hφ)))
  rw [this, pow_one] at hf; exact hf

theorem variableChange_map_gal_eq {C : VariableChange Qb} (h : (C.u : Qb) ∈ k ∧ C.r ∈ k ∧ C.s ∈ k ∧ C.t ∈ k) (hg : g ∈ Gal k) :
    C.map (g : Qb →+* Qb) = C := by
  have := mem_Gal.1 hg
  ext <;> simp [this, h.1, h.2.1, h.2.2.1, h.2.2.2]
theorem weierstrassCurve_map_gal_eq {W : WeierstrassCurve Qb} (h : IsEllipticCurveOver k W) (hg : g ∈ Gal k) : W.map (g : Qb →+* Qb) = W := by
  have := mem_Gal.1 hg
  ext <;> simp [this, h.a₁, h.a₂, h.a₃, h.a₄, h.a₆]

theorem exists_goodAt_of_integral_variableChange {W : WeierstrassCurve Qb} {C : VariableChange Qb} (h : IsValuationRingOf O P)
    (hC : (C.u : Qb) ∈ k ∧ C.r ∈ k ∧ C.s ∈ k ∧ C.t ∈ k) (hi : IsIntegralUnitDiscriminant O.valuation (C • W)) : ∃ a, GoodAt k W P a :=
  ⟨_, O, C, _, h, hC, ⟨rd O, hi, rfl⟩, rfl⟩

theorem intC_iff_coeffs_mem {W : WeierstrassCurve Qb} (h0 : W.Δ ≠ 0) : IsIntegralUnitDiscriminant O.valuation W ↔
    ∀ x ∈ ({W.a₁, W.a₂, W.a₃, W.a₄, W.a₆, W.Δ, W.Δ⁻¹} : Finset Qb), x ∈ O := by
  simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq, ← O.valuation_le_one_iff]
  refine ⟨fun h => ⟨h.1, h.2, h.3, h.4, h.5, h.6.le, by simp [h.6]⟩,
    fun ⟨a, b, c, d, e, f, i⟩ => ⟨a, b, c, d, e, le_antisymm f ?_⟩⟩
  rwa [map_inv₀, inv_le_one₀ (zero_lt_iff.2 (by simpa using h0))] at i

theorem fin {W : WeierstrassCurve Qb} (hW : IsEllipticCurveOver k W) :
    ∃ B : Finset ℕ, ∀ P : Ideal Zb, P.IsMaximal → Off B P → ∃ a, GoodAt k W P a := by
  have : Algebra.IsAlgebraic ℤ Qb := (IsFractionRing.comap_isAlgebraic_iff (A := ℤ) (K := ℚ)).2 inferInstance
  obtain ⟨y, y0, hy⟩ := Algebra.IsAlgebraic.exists_integral_multiples ℤ
    ({W.a₁, W.a₂, W.a₃, W.a₄, W.a₆, W.Δ, W.Δ⁻¹} : Finset Qb)
  refine ⟨y.natAbs.primeFactors, fun P hP hB => ?_⟩
  obtain ⟨O, h⟩ := exO hP
  obtain ⟨p, hp, pP⟩ := exp hP
  refine exists_goodAt_of_integral_variableChange (C := 1) h (by simp [VariableChange.one_def]) ?_
  rw [one_smul, intC_iff_coeffs_mem hW.ne]
  refine fun x hx => (frac hP h).2 ⟨⟨_, hy x hx⟩, y, fun c => hB p ?_ hp pP, by simp [mul_comm]⟩
  exact Nat.mem_primeFactors.2 ⟨hp, Int.natCast_dvd.1 ((int_mem hp hP pP y).1 c), by simpa using y0⟩

theorem conj {W : WeierstrassCurve Qb} {a : ℤ} (hW : IsEllipticCurveOver k W) (hP : P.IsMaximal) (h : GoodAt k W P a)
    (hg : g ∈ Gal k) : ∃ a', GoodAt k W (g • P) a' := by
  obtain ⟨O, C, W', h, hC, hG, -⟩ := h
  obtain ⟨O', h'⟩ := exO (WeilDeligneTheory.smul_max hP g)
  have e : (C • W).map (g : Qb →+* Qb) = C • W := by rw [← map_variableChange, variableChange_map_gal_eq hC hg, weierstrassCurve_map_gal_eq hW hg]
  have h0 : (C • W).Δ ≠ 0 := fun c => by simpa [c] using hG.int.Δ
  have := (intC_iff_coeffs_mem h0).1 hG.int
  refine exists_goodAt_of_integral_variableChange h' hC ?_
  rw [← e, intC_iff_coeffs_mem (by rwa [e])]
  simpa [← map_inv₀, smul_mem_valuationSubring_iff hP h h'] using this
end EllipticTateModule.GoodReductionValuationRing
end
end
section
open WeierstrassCurve CharactersWithLocalConditions AutomorphyLiftingStatement NumberField IsLocalRing
open scoped Classical Pointwise
set_option linter.unusedSectionVars false
noncomputable section
namespace EllipticTateModule.GoodReductionValuationRing
section
variable {K K' : Type} [Field K] [Field K'] {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {v : Valuation K Γ}
  {π : K → K'} {W : WeierstrassCurve K} {W' : WeierstrassCurve K'}
theorem pointMap_id₃ (Q : Pt W) : pm W W (RingHom.id K) Q = Q := by
  cases Q with
  | zero => rfl
  | some x y h => exact dif_pos h

theorem reduction_map_comm_action (hR : T.ReductionIsHom) (hG : Gd v π W W') (g : K →+* K) (σ : K' → K') (e : W.map g = W)
    (hv : ∀ x, v (g x) ≤ 1 ↔ v x ≤ 1) (hπ : ∀ x, v x ≤ 1 → π (g x) = σ (π x)) (Q : Pt W) :
    red v π W W' (pm W W g Q) = pm W' W' σ (red v π W W' Q) := by
  obtain ⟨-, -, r0, r, -⟩ := hR _ _ _ _ _ _ _ hG
  cases Q with
  | zero => exact ((r0 0).2 (.inl rfl)).trans (congrArg (pm W' W' σ) ((r0 0).2 (.inl rfl))).symm
  | some x y h =>
    have h' : W.toAffine.Nonsingular (g x) (g y) := by
      have := (Affine.map_nonsingular W.toAffine g.injective x y).2 h
      rwa [show W.toAffine.map g = W from e] at this
    rw [show pm W W g (.some x y h) = .some _ _ h' from dif_pos h']
    by_cases c : v x ≤ 1
    · obtain ⟨cy, h1, e1⟩ := r x y h c
      obtain ⟨-, h2, e2⟩ := r _ _ h' ((hv x).2 c)
      rw [e1, e2]
      simp only [hπ x c, hπ y cy]
      rw [hπ x c, hπ y cy] at h2
      exact (dif_pos h2).symm
    · rw [(r0 (.some x y h)).2 (.inr (not_le.1 c)), (r0 (.some _ _ h')).2 (.inr (not_le.1 (mt (hv x).1 c)))]; rfl

theorem torsion_eq_zero_of_reduction_eq_zero (hR : T.ReductionIsHom) (hF : T.FormalGroupFirstOrder) (hG : Gd v π W W') {n : ℕ} (hn : v n = 1) {Q : Pt W} (hQ : n • Q = 0)
    (h : red v π W W' Q = 0) : Q = 0 := by
  have h1 := ((hR _ _ _ _ _ _ _ hG).2.2.1 Q).1 h
  have := (hF _ _ v W Q Q hG.int h1 h1).2.2.2.2 n (by simpa using hn)
  rw [natCast_zsmul, hQ, show xc (0 : Pt W) = 0 from rfl, eq_comm] at this
  refine h1.resolve_right fun c => ?_
  simp only [inv_zero, map_zero, map_eq_zero, inv_eq_zero] at this
  simp [this] at c

theorem map_reduction_eq (hG : Gd v π W W') (g : K →+* K) (σ : K' →+* K') (e : W.map g = W)
    (hπ : ∀ x, v x ≤ 1 → π (g x) = σ (π x)) : W'.map σ = W' := by
  have i := hG.int
  rw [hG.eq]
  ext <;> simp only [map_a₁, map_a₂, map_a₃, map_a₄, map_a₆]
  · rw [← hπ _ i.1, ← map_a₁, e]
  · rw [← hπ _ i.2, ← map_a₂, e]
  · rw [← hπ _ i.3, ← map_a₃, e]
  · rw [← hπ _ i.4, ← map_a₄, e]
  · rw [← hπ _ i.5, ← map_a₆, e]
end

section
variable {l : ℕ} [Fact l.Prime] {A A' : Type} [AddCommGroup A] [AddCommGroup A'] {e : ℕ → Fin 2 → A}
theorem bas (r : A →+ A') (h : Bas l e) (inj : ∀ n Q, l ^ n • Q = 0 → r Q = 0 → Q = 0)
    (fn : ∀ n, Finite {Q : A' // l ^ n • Q = 0})
    (cd : ∀ n, Nat.card {Q : A' // l ^ n • Q = 0} = Nat.card {Q : A // l ^ n • Q = 0}) :
    Bas l fun n i => r (e n i) := by
  have t : ∀ n i, l ^ n • e n i = 0 := fun n i => by
    induction n with
    | zero => simp [h.zero]
    | succ n ih => rw [pow_succ, mul_smul, h.succ, ih]
  refine ⟨fun i => by simp [h.zero], fun n i => by rw [← map_nsmul, h.succ], fun n Q hQ => ?_,
    fun n c hc => h.free n c (inj n _ ?_ (by simpa using hc))⟩
  · let f : {Q : A // l ^ n • Q = 0} → {Q : A' // l ^ n • Q = 0} :=
      fun Q => ⟨r Q, by rw [← map_nsmul, Q.2, map_zero]⟩
    have hf : Function.Injective f := fun a b c => Subtype.ext (sub_eq_zero.1 (inj n _
      (by rw [smul_sub, a.2, b.2, sub_zero]) (by rw [map_sub]; exact sub_eq_zero.2 (congrArg Subtype.val c))))
    have := fn n
    obtain ⟨R, hR⟩ := (hf.bijective_of_nat_card_le (cd n).le).2 ⟨Q, hQ⟩
    obtain ⟨c, hc⟩ := h.span n R R.2
    exact ⟨c, by rw [← show r R = Q from congrArg Subtype.val hR, hc]; simp⟩
  · simp [smul_comm (l ^ n), t]
theorem mx (r : A →+ A') {f : A → A} {f' : A' → A'} (c : ∀ Q, r (f Q) = f' (r Q)) {M} (h : Mx l e f M) :
    Mx l (fun n i => r (e n i)) f' M := fun n j => by
  rw [← c, h]; simp
end

theorem core (hP : T.PointMapAdditive) (hR : T.ReductionIsHom) (hF : T.FormalGroupFirstOrder) {k : Fld} {W : WeierstrassCurve Qb} {P : Ideal Zb} {a : ℤ}
    (hW : IsEllipticCurveOver k W) (hm : P.IsMaximal) (h : GoodAt k W P a) :
    ∃ (p f : ℕ) (K : Type) (_ : Field K) (_ : IsAlgClosed K) (_ : CharP K p) (W' : WeierstrassCurve K)
      (F : K →+* K) (r : Pt W →+ Pt W'), (p : Zb) ∈ P ∧ p.Prime ∧ 0 < f ∧ normOfPlaceUnder k P = p ^ f ∧
      (∀ x, F x = x ^ normOfPlaceUnder k P) ∧ W'.map F = W' ∧ W'.Δ ≠ 0 ∧ a = T.trF W' (normOfPlaceUnder k P) ∧
      (∀ n : ℕ, (n : Zb) ∉ P → ∀ Q, n • Q = 0 → r Q = 0 → Q = 0) ∧
      (∀ g ∈ Ine P ⊓ Gal k, ∀ Q, r (act W g Q) = r Q) ∧
      ∀ φ, IsFrob k P φ → ∀ Q, r (act W φ Q) = pm W' W' F (r Q) := by
  obtain ⟨O, C, W', h, hC, hG, ha⟩ := h
  obtain ⟨p, hp, pP⟩ := exp hm
  have := hW.fd
  obtain ⟨f, f0, hf⟩ := card_pow hW.fd hm hp pP
  have : CharP (ResidueField O) p := (CharP.charP_iff_prime_eq_zero hp).2 (by
    rw [← map_natCast (th h), th0]; exact pP)
  have := Fact.mk hp
  obtain ⟨e, -, he⟩ := (hP _ Qb W).2 C _ rfl
  let F := iterateFrobenius (ResidueField O) p f
  have hFq : ∀ x, F x = x ^ normOfPlaceUnder k P := fun x => by rw [normOfPlaceUnder, hf]; rfl
  have R := hR _ _ _ _ _ _ _ hG
  let r : Pt W →+ Pt W' := (AddMonoidHom.mk' _ R.2.1).comp e.symm.toAddMonoidHom
  have key : ∀ g ∈ loc k P, ∀ σ : ResidueField O →+* ResidueField O, (∀ a, th h (g • a) = σ (th h a)) →
      W'.map σ = W' ∧ ∀ Q, r (act W g Q) = pm W' W' σ (r Q) := fun g hg σ hσ => by
    have c := variableChange_map_gal_eq hC hg.2
    have w := weierstrassCurve_map_gal_eq hW hg.2
    have e1 : (C • W).map (g : Qb →+* Qb) = C • W := by rw [← map_variableChange, c, w]
    have hπ : ∀ x, O.valuation x ≤ 1 → rs O ((g : Qb →+* Qb) x) = σ (rs O x) := fun x hx =>
      residue_decomposition_smul hm h hg.1 σ hσ ((O.valuation_le_one_iff _).1 hx)
    refine ⟨map_reduction_eq hG _ σ e1 hπ, fun Q => ?_⟩
    obtain ⟨Q, rfl⟩ := e.surjective Q
    have : act W g (e Q) = e _ := (he _ w c Q).symm
    simp only [this, r, AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom, AddEquiv.symm_apply_apply,
      AddMonoidHom.mk'_apply]
    refine reduction_map_comm_action hR hG _ σ e1 (fun x => ?_) hπ Q
    rw [O.valuation_le_one_iff, O.valuation_le_one_iff]
    exact smul_mem_valuationSubring_iff hm h ((mem_Dec.1 hg.1).symm ▸ h)
  have fr := fun φ (hφ : IsFrob k P φ) => key φ (WeilDeligneTheory.frob_loc hφ) F fun a => by
    rw [hFq, ← map_pow, ← sub_eq_zero, ← map_sub, th0]; exact hφ.2 a
  obtain ⟨φ, hφ⟩ := WeilDeligneTheory.ex_frob k P
  refine ⟨p, f, _, inferInstance, O.isAlgClosed_residueField, inferInstance, W', F, r, pP, hp, f0, hf, hFq,
    (fr φ hφ).1, R.1, ha, fun n hn Q hQ c => ?_, fun g hg Q => ?_, fun φ hφ => (fr φ hφ).2⟩
  · exact e.symm.map_eq_zero_iff.1 (torsion_eq_zero_of_reduction_eq_zero hR hF hG (by simpa using v1 h hn) (by rw [← map_nsmul, hQ, map_zero]) c)
  · rw [(key g ⟨Ine_le_Dec P hg.1, hg.2⟩ (RingHom.id _) fun a => by
      rw [RingHom.id_apply, ← sub_eq_zero, ← map_sub, th0]; exact hg.1 a).2, pointMap_id₃]
end EllipticTateModule.GoodReductionValuationRing
end
end
section
open WeierstrassCurve CharactersWithLocalConditions AutomorphyLiftingStatement NumberField IsLocalRing
open scoped Classical Pointwise
noncomputable section
namespace EllipticTateModule
open GoodReductionValuationRing

theorem tateModuleGoodReduction₂ (hP : T.PointMapAdditive) (hR : T.ReductionIsHom) (hG : T.FormalGroupFirstOrder) (h1 : T.N1) (h2 : T.N2) (h2s : T.N2s) (hA : T.TA) :
    T.TateModuleGoodReduction := by
  intro l hl k W e ρ P a hW hT hm h lP
  obtain ⟨p, f, K, _, _, _, W', F, r, pP, hp, f0, hq, hF, hw, h0, ha, inj, ine, fr⟩ := core hP hR hG hW hm h
  have pl : p ≠ l := fun c => lP (c ▸ pP)
  have l0 : ∀ n, l ^ n ≠ 0 := fun n => pow_ne_zero _ hl.1.ne_zero
  have lK : ∀ n, ((l ^ n : ℕ) : K) ≠ 0 := fun n c => pl ((Nat.prime_dvd_prime_iff_eq hp hl.1).1
    (hp.dvd_of_dvd_pow ((CharP.cast_eq_zero_iff K p _).1 c)))
  have hb := bas r hT.1 (fun n => inj _ fun c => lP (hm.isPrime.mem_of_pow_mem n (by simpa using c)))
    (fun n => (h1 K W' _ h0 (l0 n)).2.1) fun n => by
      rw [(h1 K W' _ h0 (l0 n)).2.2 (lK n), (h1 Qb W _ hW.ne (l0 n)).2.2 (Nat.cast_ne_zero.2 (l0 n))]
  obtain ⟨u, i, -, dv, -, tr, -⟩ := (hA l (Pt W')).2 _ hb
  refine ⟨fun g hg => Units.ext ((u (AddMonoidHom.id _)).unique (mx r (ine g hg) (hT.2 g hg.2)) i),
    fun φ hφ => ?_⟩
  let ψ : Pt W' →+ Pt W' := AddMonoidHom.mk' _ ((hP K K W').1 F W' hw.symm).2.1
  have hM : Mx l _ ψ (ρ φ).val := mx r (fr φ hφ) (hT.2 φ hφ.1)
  obtain ⟨n1, -, n2⟩ := h2 K p f _ W' F a hp f0 hq hF hw h0 ha
  have := tr ψ _ a p _ hp pl hM n1 fun m c => by
    have := n2 m (-1) c
    rwa [show m ^ 2 + a * m * -1 + (normOfPlaceUnder k P) * (-1) ^ 2 = m ^ 2 - a * m + normOfPlaceUnder k P by ring] at this
  refine ⟨this.1, this.2, fun m e1 e2 => sub_eq_zero.1 (Matrix.ext fun i j => by_contra fun c => ?_)⟩
  obtain ⟨n, hn⟩ := FiniteMultiplicity.of_prime_left PadicInt.prime_p c
  exact hn ((dv ψ _ _ m hM).1 (fun Q _ => h2s K p f _ W' F m hp f0 hq hF hw h0 (e1.trans ha) e2 Q) i j)

theorem goodReductionBasics₂ (hP : T.PointMapAdditive) (hR : T.ReductionIsHom) (hG : T.FormalGroupFirstOrder) (h1 : T.N1) (h2 : T.N2) (h2s : T.N2s) (hA : T.TA)
    (hX : T.TateModuleExistence) : T.GoodReductionBasics := by
  intro k W hW
  have := hW.fd
  have key : ∀ (P : Ideal Zb) a, P.IsMaximal → GoodAt k W P a → ∀ g ∈ Gal k, ∀ a',
      GoodAt k W (g • P) a' → a = a' := fun P a hm h g hg a' h' => by
    obtain ⟨p, hp, pP⟩ := exp hm
    obtain ⟨l, hl, lp⟩ := Nat.exists_infinite_primes (p + 1)
    have := Fact.mk lp
    have lP : (l : Zb) ∉ P := fun c => by
      have := Nat.le_of_eq ((Nat.prime_dvd_prime_iff_eq hp lp).1
        (Int.natCast_dvd_natCast.1 ((int_mem hp hm pP l).1 (by simpa using c)))).symm
      omega
    obtain ⟨⟨e, ρ, hT⟩, hh⟩ := (hX k W hW).2.2.2.2 l
    have m := (hh e ρ hT).1
    obtain ⟨φ, hφ⟩ := WeilDeligneTheory.ex_frob k P
    have t := ((tateModuleGoodReduction₂ hP hR hG h1 h2 h2s hA l k W e ρ P a hW hT hm h lP).2 φ hφ).1
    have t' := ((tateModuleGoodReduction₂ hP hR hG h1 h2 h2s hA l k W e ρ _ a' hW hT (WeilDeligneTheory.smul_max hm g) h' (by
      rwa [← map_natCast (MulSemiringAction.toRingHom G Zb g), MulSemiringAction.toRingHom_apply,
        Ideal.smul_mem_pointwise_smul_iff])).2 _ (WeilDeligneTheory.IsFrob.conj hφ hg)).1
    rw [m _ (mul_mem hg hφ.1) _ (inv_mem hg), Units.val_mul, Matrix.trace_mul_comm, ← Units.val_mul,
      ← m _ (inv_mem hg) _ (mul_mem hg hφ.1), inv_mul_cancel_left, t] at t'
    exact_mod_cast t'
  refine ⟨fin hW, fun P a hm h => ⟨fun a' h' => key P a hm h 1 (one_mem _) a' (by rwa [one_smul]),
    fun g hg => ?_, ?_, fun k' kk _ => ?_⟩⟩
  · obtain ⟨a', h'⟩ := conj hW hm h hg
    rwa [key P a hm h g hg a' h']
  · obtain ⟨p, f, K, _, _, _, W', F, -, -, hp, f0, hq, hF, hw, h0, ha, -⟩ := core hP hR hG hW hm h
    exact (h2 K p f _ W' F a hp f0 hq hF hw h0 ha).2.1
  · obtain ⟨O, C, W', c, ⟨u, r, s, t⟩, gd, ha⟩ := h
    exact ⟨⟨_, O, C, W', c, ⟨kk u, kk r, kk s, kk t⟩, gd, rfl⟩,
      fun hl => ⟨O, C, W', c, ⟨kk u, kk r, kk s, kk t⟩, gd, by rw [placeNorm_eq_of_local_le_gal kk hl, ha]⟩⟩

theorem fiveTorsionSplitOrdinary_of_tateModule (hP : T.PointMapAdditive) (hR : T.ReductionIsHom) (hG : T.FormalGroupFirstOrder) (h1 : T.N1) (h2 : T.N2) (h2s : T.N2s) (hA : T.TA)
    (hX : T.TateModuleExistence) : T.FiveTorsionSplitOrdinary := by
  intro k W p P a hW hp p5 hs hm pP h
  have := hW.fd
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  have hD := hs P hm pP
  have q : normOfPlaceUnder k P = p := (placeNorm_eq_of_local_le_gal (k := ⊥) bot_le fun g hg => Gal_anti le_sup_left (hD hg.1)).trans (card_bot hp hm pP)
  have lP : ((5 : ℕ) : Zb) ∉ P := fun c => by
    have := Nat.le_of_dvd (by norm_num) (Int.natCast_dvd_natCast.1 ((int_mem hp hm pP (5 : ℕ)).1 (by simpa using c)))
    omega
  obtain ⟨⟨e, ρ, hT⟩, hh⟩ := (hX k W hW).2.2.2.2 5
  obtain ⟨φ, hφ⟩ := WeilDeligneTheory.ex_frob k P
  have t := ((tateModuleGoodReduction₂ hP hR hG h1 h2 h2s hA 5 k W e ρ P a hW hT hm h lP).2 φ hφ).1
  have d := ((hh e ρ hT).2.2.1 1 φ hφ.1).1 (hD (WeilDeligneTheory.frob_loc hφ).1)
  have d2 : ((5 : ℕ) : ℤ_[5]) ^ 1 ∣ ((a - 2 : ℤ) : ℤ_[5]) := by
    convert dvd_add (d 0 0) (d 1 1) using 1
    simp only [Int.cast_sub, ← t, Matrix.trace_fin_two, Matrix.sub_apply, Matrix.one_apply_eq]; push_cast; ring
  have a0 : a ≠ 0 := fun c => by
    rw [PadicInt.pow_p_dvd_int_iff, c] at d2; norm_num at d2
  have b := ((goodReductionBasics₂ hP hR hG h1 h2 h2s hA hX k W hW).2 P a hm h).2.2.1
  rw [q] at b
  have nd : ¬ (p : ℤ) ∣ a := fun c => by
    have := Int.le_of_dvd (by positivity) (pow_dvd_pow_of_dvd c 2)
    have : (5 : ℤ) < p := by exact_mod_cast p5
    nlinarith
  exact ⟨q, nd, b.lt_of_ne fun c => nd ((Nat.prime_iff_prime_int.1 hp).dvd_of_dvd_pow (c ▸ dvd_mul_left _ _))⟩
end EllipticTateModule
end
end
