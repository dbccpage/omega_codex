import Gln.Functoriality.SmallRank.LFunctions.QuadraticBaseChangeGL2.ComplexParameters
import Gln.Functoriality.SmallRank.AutomorphicForms.QuadraticInduction.QuadraticCharacterSign
import Gln.Functoriality.SmallRank.LFunctions.EulerProductComparison.OneField
import Gln.Functoriality.SmallRank.Statements.BaseChangeAndInduction.Part04
section
open NumberField Filter Complex Polynomial
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace AutomorphicTensorProduct.ComplexGammaQuotient
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction BaseChangeAndInduction.Ar
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
variable {k k' : Fld} [NumberField k] [NumberField k'] {n m : ℕ} {π : Cusp k (Fin n)} {π' : Cusp k (Fin m)}
theorem local_data_twist_swap (gl : Glob) (hn : 0 < n) (hm : 0 < m) (μ : Hecke k) {P Pd ε} (J : RankinSelbergTheory.AreFiniteLocalFactors (π.tw μ) π' P Pd ε) :
    RankinSelbergTheory.AreFiniteLocalFactors π (π'.tw μ) P Pd ε := fun v => by
  obtain ⟨g, -, G, -⟩ := gl k n π v hn
  obtain ⟨g', gn', -⟩ := gl k m π' v hm
  obtain ⟨tg, tgn, -⟩ := gl k n (π.tw μ) v hn
  obtain ⟨ug, -⟩ := gl k m (π'.tw μ) v hm
  have e : localComponentClass (π.tw μ) v = tw (lch μ v) (localComponentClass π v) := BaseChangeAndInduction.CuspFormLocalComponents₂.localComponent_twist π v μ
  have e' : localComponentClass (π'.tw μ) v = tw (lch μ v) (localComponentClass π' v) := BaseChangeAndInduction.CuspFormLocalComponents₂.localComponent_twist π' v μ
  have D : BaseChangeAndInduction.G.IsClassRankinSelbergData (WeilDeligneTheory.psi (WeilDeligneTheory.ptV k v)) (localComponentClass (π.tw μ) v) (localComponentClass π' v) (P v) (Pd v) (ε v) := ⟨n, m, _, _, ⟨hn, tg, tgn⟩, ⟨hm, g', gn'⟩, rfl, rfl, J v⟩
  have c : Continuous (lch μ v) := Hecke.loc_cont μ v
  have H : (lch μ v)⁻¹ * lch μ v = nu (ptV k v) 0 := by rw [nu_zero]; ext u; simp
  have D2 := BaseChangeAndInduction.G.IsClassRankinSelbergData.tw H (show Continuous fun u => (lch μ v u)⁻¹ from c.inv) c D
  rw [e, tw_inv, ← e'] at D2
  simp only [neg_zero, add_zero] at D2
  have s0 : ∀ Q : ℂ[X], Ld.sh (ptV k v).v 0 Q = Q := fun Q => by simp [Ld.sh]
  rw [s0, s0] at D2
  exact BaseChangeAndInduction.G.IsClassRankinSelbergData.any g ug D2
theorem gam_tw' (gl : Glob) (hn : 0 < n) (hm : 0 < m) (μ : Hecke k) {a b : ℂ → ℂ} (h : RankinSelbergTheory.Gam π (π'.tw μ) a b) :
    RankinSelbergTheory.Gam (π.tw μ) π' a b :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, fun P Pd ε J => h.2.2.2.2 P Pd ε (local_data_twist_swap gl hn hm μ J)⟩
theorem heckeCharCompNorm_one (h : k ≤ k') : LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm h (Hecke.one k) = Hecke.one k' := by
  simp only [LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm, Hecke.nm, Hecke.one]
  congr 1
def pr1 (h : k ≤ k') (a : CF k') (ua : a.f.Unitary) : UnitaryCuspFormPair k where
  K := k'
  le := h
  a := a
  b := cf (Hecke.one k').cusp one_pos
  ua := ua
  ub := one_unitary
theorem pair_one_euler_eq_prod_expand (gl : Glob) (h : k ≤ k') (a : CF k') (ua) (v : AutomorphicTensorProduct.Pl k) :
    (pr1 h a ua).eul v = ∏ w ∈ ov h v, expand ℂ (fd h w) (eulerPolynomial₂ (sat (a.f.loc w))) := by
  show ∏ w ∈ ov h v, expand ℂ (fd h w) (eulerPolynomial₂ (tens (sat (a.f.loc w)) (sat ((Hecke.one k').cusp.loc w)))) = _
  simp only [sat_one gl, tens_one]
theorem pair_one_euler_refl (gl : Glob) (a : CF k) (ua) (v : AutomorphicTensorProduct.Pl k) : (pr1 (le_refl k) a ua).eul v = eulerPolynomial₂ (sat (a.f.loc v)) := by
  rw [pair_one_euler_eq_prod_expand gl, placesOver_refl₃, Finset.prod_singleton, fd_refl, expand_one]
theorem euler (gl : Glob) (h : k ≤ k') {p : Cusp k' (Fin 2)} {q : Cusp k (Fin 2)} (η : Hecke k) (up : p.Unitary)
    (ut : ∀ b : Bool, (q.tw (η.pow b.toNat)).Unitary) (hW : IsWeakAutomorphicInduction h {cf p two_pos} (twistOrbitSum η 2 {cf q two_pos})) :
    ∀ᶠ v in cofinite, ∏ _i : _root_.Unit, (pr1 h (cf p two_pos) up).eul v =
      ∏ b : Bool, (pr1 (le_refl k) (cf (q.tw (η.pow b.toNat)) two_pos) (ut b)).eul v := by
  filter_upwards [hW] with v hv
  have o : satI (twistOrbitSum η 2 {cf q two_pos}) v = sat ((q.tw (η.pow (0 : ℕ))).loc v) + sat ((q.tw (η.pow (1 : ℕ))).loc v) := by
    simp [twistOrbitSum, twI, Finset.sum_range_succ, satI]
  rw [o] at hv
  simp only [pair_one_euler_refl gl, Fintype.prod_bool, Finset.univ_unique, Finset.prod_singleton, pair_one_euler_eq_prod_expand gl h]
  simp only [Bool.toNat_true, Bool.toNat_false]
  have e2 : ∀ X Z : Multiset ℂ, eulerPolynomial₂ (X + Z) = eulerPolynomial₂ X * eulerPolynomial₂ Z := fun X Z => by
    simp only [eulerPolynomial₂, Multiset.map_add, Multiset.prod_add]
  rw [mul_comm, ← e2, hv, ← finprod_mem_coe_finset]
  simp only [Finset.mem_coe, mem_placesOver₆]
  refine finprod_mem_congr rfl fun w _ => ?_
  simp [satI]
theorem ind_sgn (χ : Hecke k) [IsEmpty (CP k)] (b : Bool) (h : ∀ w (y : ℝˣ), (χ.re w y : ℂ) = chR b.toNat 0 y) :
    RankinSelbergTheory.Ind χ.cusp (fun _ _ => b.toNat) 0 0 0 := by
  have I := LocalHarmonicAnalysis.locAll.2.1
  refine ⟨fun w => ?_, fun w => isEmptyElim w⟩
  obtain ⟨β, a, ε, -, -, he, hM⟩ := (((I k 1 χ.cusp).1 w).1 _).2 rfl
  have p := Hecke.parR_cusp I χ w b 0 0 fun y => by simpa using h w y
  rw [p] at he
  have ha : ∀ i, a i = (.inl (b, 0), 0) := fun i => by
    have : a i ∈ Finset.univ.val.map a := Multiset.mem_map_of_mem _ (Finset.mem_univ i)
    rw [← he] at this
    exact Multiset.mem_singleton.1 this
  have hs : realInducingCharacter β a ε = fun _ => chR b.toNat 0 := by
    funext i; simp [realInducingCharacter, ha]
  have hst : realStandardModule β a ε = Submodule.span ℂ (principalSeriesKFinite fun _ : Fin 1 => chR b.toNat 0) := by
    unfold realStandardModule
    rw [hs]
    congr 1
    ext f
    exact ⟨(·.1), fun hf => ⟨hf, fun x y _ _ l => absurd l (by simp [Subsingleton.elim x y])⟩⟩
  exact ⟨_, le_rfl, Loc.isGK_span_prin, hst ▸ hM⟩
theorem ind_eta {d : ℕ} {s : G} {σ : k' ≃+* k'} {η : Hecke k} (C : CycExt k k' d s σ η) [IsTotallyComplex k'] [IsEmpty (CP k)]
    (b : Bool) : RankinSelbergTheory.Ind (η.pow b.toNat).cusp (fun _ _ => b.toNat) 0 0 0 := by
  refine ind_sgn _ b fun w y => ?_
  have e2 : (η.pow b.toNat).re w y = η.re w y ^ (b.toNat : ℤ) := by simp [Hecke.re, Hecke.pow]
  rw [e2]
  cases b
  · simp [chR]
  · simpa using QuadraticCharacterInduction.eta_re C w y
theorem iR_mul_iR_succ_eq_iC (e : ℕ) (x : ℂ) : RankinSelbergTheory.iR e x * RankinSelbergTheory.iR (e + 1) x = RankinSelbergTheory.iC 0 x := by
  simp only [RankinSelbergTheory.iR, RankinSelbergTheory.iC, Int.natAbs_zero, Nat.cast_zero, zero_div, add_zero]
  rw [← Complex.Gammaℝ_mul_Gammaℝ_add_one, mul_inv]
  rcases Nat.mod_two_eq_zero_or_one e with h | h
  · rw [h, show (e + 1) % 2 = 1 by omega]; simp
  · rw [h, show (e + 1) % 2 = 0 by omega]; simp [mul_comm]
theorem cm_of [IsTotallyComplex k] (h : Fintype.card (InfinitePlace k) = 1) : IsCMField k := by
  have f : Module.finrank ℚ k = 2 := by
    rw [IsTotallyComplex.finrank]
    have := InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces k
    rw [IsTotallyComplex.nrRealPlaces_eq_zero, h] at this
    omega
  have : Algebra.IsQuadraticExtension ℚ k := { finrank_eq_two' := f }
  have : IsAbelianGalois ℚ k := IsAbelianGalois.of_isCyclic ℚ k
  infer_instance
end AutomorphicTensorProduct.ComplexGammaQuotient
end
end
section
open NumberField Filter Complex Polynomial
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace AutomorphicTensorProduct.ComplexGammaQuotient
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction BaseChangeAndInduction.Ar
variable {k k' : Fld} [NumberField k] [NumberField k']
theorem comb {X0 X1 Y0 Y1 c0 c1 p0 p1 q0 q1 r0 r1 t0 t1 : ℂ} (a : X0 * (p0 * r0) = c0 * Y0 * (q0 * t0))
    (b : X1 * (p1 * r1) = c1 * Y1 * (q1 * t1)) :
    X0 * X1 * ((p0 * p1) * (r0 * r1)) = c0 * c1 * (Y0 * Y1) * ((q0 * q1) * (t0 * t1)) := by
  linear_combination (X1 * (p1 * r1)) * a + (c0 * Y0 * (q0 * t0)) * b
theorem card_par {K : Type} [Field K] [NumberField K] (π : Cusp K (Fin 2)) (w : CP K) : Multiset.card (π.parC w) = 2 := by
  have I := LocalHarmonicAnalysis.locAll.2.1
  obtain ⟨A, -, e, -⟩ := (((I K 2 π).2 w).1 _).2 rfl
  rw [e]; simp
theorem real_case (LG : GammaComparisonOverExtensions) (gl : Glob) (FE : RankinSelbergTheory.GlobalFunctionalEquation₂) (G : RankinSelbergTheory.GodementJacquetGammaFactor) (MS : RankinSelbergTheory.ArchimedeanComponentProperty) (P1h : P1) {s : CharactersWithLocalConditions.G} {σ : k' ≃+* k'}
    {η : Hecke k} (C : CycExt k k' 2 s σ η) [IsTotallyComplex k'] [IsEmpty (CP k)] (w0 : RP k) (hw : ∀ w, w = w0)
    (π : Cusp k (Fin 2)) (π' : Cusp k' (Fin 2)) (e : ℕ) (u₁ u₂ : ℂ) (u : π.Unitary) (u' : π'.Unitary)
    (hM : RankinSelbergTheory.MaassInf π e u₁ u₂) (hu : |(u₁ - u₂).re| < 1) (hW : WBC C.le {cf π two_pos} {cf π' two_pos}) :
    ∀ w, π'.parC w = Y u₁ u₂ := by
  have I := LocalHarmonicAnalysis.locAll.2.1
  have : Subsingleton (RP k) := ⟨fun a b => (hw a).trans (hw b).symm⟩
  have uA : AutomorphicTensorProduct.Unit {cf π two_pos} := fun x hx => by rw [Multiset.mem_singleton.1 hx]; exact u
  have uA' : AutomorphicTensorProduct.Unit {cf π' two_pos} := fun x hx => by rw [Multiset.mem_singleton.1 hx]; exact u'
  obtain ⟨-, -, -, -, hwai⟩ := (P1h k k' 2 s σ η C Nat.prime_two _ _ _ _ uA uA uA' uA').1 hW
  have ue := fun b : Bool => unitary_cyclicChar_pow C Nat.prime_two b.toNat
  have ut : ∀ b : Bool, (π.tw (η.pow b.toNat)).Unitary := fun b => u.tw (ue b)
  obtain ⟨c, hc0, -, -, hinf⟩ := LG k _root_.Unit Bool (fun _ => pr1 C.le (cf π' two_pos) u')
    (fun b => pr1 (le_refl k) (cf (π.tw (η.pow b.toNat)) two_pos) (ut b)) (euler gl C.le η u' ut hwai)
  obtain ⟨x, y, hab⟩ := FE k' 2 1 π' (Hecke.one k').cusp two_pos one_pos u' one_unitary
  have hxy := hab π' (Hecke.one k').cusp u' one_unitary (RankinSelbergTheory.WhittakerModels.same_self _) (RankinSelbergTheory.WhittakerModels.same_self _)
  have ex : ∀ b : Bool, ∃ x' y' : ℂ → ℂ, RankinSelbergTheory.Gam π (η.pow b.toNat).cusp x' y' := fun b => by
    obtain ⟨a₀, b₀, h⟩ := FE k 2 1 π (η.pow b.toNat).cusp two_pos one_pos u (ue b)
    exact ⟨a₀, b₀, h _ _ u (ue b) (RankinSelbergTheory.WhittakerModels.same_self _) (RankinSelbergTheory.WhittakerModels.same_self _)⟩
  choose x' y' hxy' using ex
  have uh1 : UH (Hecke.one k) := (Hecke.unitary_iff _).1 one_unitary
  have idn := hinf (Hecke.one k) (fun _ => x) (fun _ => y) x' y' uh1
    (fun _ => by
      show RankinSelbergTheory.Gam π' ((Hecke.one k').cusp.tw (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm C.le (Hecke.one k))) x y
      rw [heckeCharCompNorm_one, Hecke.one_cusp_twist]; exact hxy)
    (fun b => by
      show RankinSelbergTheory.Gam (π.tw (η.pow b.toNat)) ((Hecke.one k).cusp.tw (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm (le_refl k) (Hecke.one k))) (x' b) (y' b)
      rw [heckeCharCompNorm_one, Hecke.one_cusp_twist]
      exact gam_tw' gl two_pos one_pos _ (by rw [Hecke.one_cusp_twist]; exact hxy' b))
  have gj : ∀ b : Bool, ∃ c : ℂ, c ≠ 0 ∧ ∀ s, x' b s * (RankinSelbergTheory.iR (e + b.toNat) (1 - s - u₁) * RankinSelbergTheory.iR (e + b.toNat) (1 - s - u₂)) =
      c * y' b s * (RankinSelbergTheory.iR (e + b.toNat) (s + u₁) * RankinSelbergTheory.iR (e + b.toNat) (s + u₂)) := fun b => by
    obtain ⟨c, hc, hs⟩ := G k 2 π (η.pow b.toNat).cusp _ _ _ _ _ _ _ _ (x' b) (y' b) two_pos u (ue b) hM (ind_eta C b) (hxy' b)
    refine ⟨c, hc, fun s => ?_⟩
    have := hs s
    simp only [Finset.univ_eq_empty, Finset.prod_empty, mul_one] at this
    rw [Fintype.prod_subsingleton _ w0, Fintype.prod_subsingleton _ w0] at this
    simpa [Fin.prod_univ_two] using this
  choose c' hc' gj using gj
  have h2 : ∀ s, (x' false s * x' true s) * F2 (Y u₁ u₂) s =
      (c' false * c' true) * (y' false s * y' true s) * F1 (Y u₁ u₂) s := fun s => by
    have a := gj false s
    have b := gj true s
    simp only [Bool.toNat_false, Bool.toNat_true, add_zero] at a b
    rw [F2_Y, F1_Y, ← iR_mul_iR_succ_eq_iC e, ← iR_mul_iR_succ_eq_iC e, ← iR_mul_iR_succ_eq_iC e, ← iR_mul_iR_succ_eq_iC e]
    have := comb a b
    linear_combination this
  have mY : IsMeromorphicNowhereLocallyZero fun s => y' false s * y' true s := by
    have := IsMeromorphicNowhereLocallyZero.prod Finset.univ fun b _ => meromorphic_of_gammaFactor₂ (hxy' b)
    simpa [Fintype.prod_bool, mul_comm] using this
  have e2 := eq_of (a := fun s => x' false s * x' true s) (Y u₁ u₂) (c' false * c' true) mY h2
  obtain ⟨D, hD, e1⟩ := gammaFactor_eq_const_mul_gammaQuotient I G π' (Hecke.one k').cusp two_pos u' one_unitary hxy
  rw [archPairParam_one] at e1
  have cf0 := finprod_ne hc0
  have key : MeromorphicEq (fun s => x s / y s) fun s => (∏ᶠ v, c v)⁻¹ * (x' false s * x' true s / (y' false s * y' true s)) := by
    show ∀ᶠ s in codiscrete ℂ, _ = _
    filter_upwards [(meromorphic_of_gammaFactor₂ hxy).ne, mY.ne] with s h3 h4
    have := idn s
    simp only [Fintype.prod_bool, Finset.univ_unique, Finset.prod_const, Finset.card_singleton, pow_one] at this
    have h4a := left_ne_zero_of_mul h4
    have h4b := right_ne_zero_of_mul h4
    field_simp
    linear_combination this
  have e3 : MeromorphicEq (gR (∑ w, π'.parC w)) fun s => (D⁻¹ * ((∏ᶠ v, c v)⁻¹ * (c' false * c' true))) * gR (Y u₁ u₂) s := by
    have h5 := e1.symm.trans (key.trans (MeromorphicEq.mul (MeromorphicEq.rfl (f := fun _ => (∏ᶠ v, c v)⁻¹)) e2))
    have := MeromorphicEq.mul (MeromorphicEq.rfl (f := fun _ => D⁻¹)) h5
    exact (MeromorphicEq.of_eq fun s => by field_simp).trans (this.trans (MeromorphicEq.of_eq fun s => by ring))
  have hX := (main (abs_re_lt_half_of_mem_sum_parameter MS π' two_pos u') hu (mul_ne_zero (inv_ne_zero hD)
    (mul_ne_zero (inv_ne_zero cf0) (mul_ne_zero (hc' _) (hc' _)))) e3).1
  have hc1 : Fintype.card (CP k') = 1 := by
    have := congrArg Multiset.card hX
    rw [Multiset.card_sum] at this
    simp only [card_par, Finset.sum_const, Finset.card_univ, smul_eq_mul] at this
    simp [Y] at this
    omega
  have : Subsingleton (CP k') := Fintype.card_le_one_iff_subsingleton.1 hc1.le
  intro w
  rwa [Fintype.sum_subsingleton _ w] at hX
theorem cplx_case (LG : GammaComparisonOverExtensions) (gl : Glob) (FE : RankinSelbergTheory.GlobalFunctionalEquation₂) (G : RankinSelbergTheory.GodementJacquetGammaFactor) (MS : RankinSelbergTheory.ArchimedeanComponentProperty) (P1h : P1) (WO : WeakLiftFormalProperties) {s : CharactersWithLocalConditions.G} {σ : k' ≃+* k'}
    {η : Hecke k} (C : CycExt k k' 2 s σ η) [IsTotallyComplex k'] [IsTotallyComplex k] (h1 : Fintype.card (InfinitePlace k) = 1)
    (π : Cusp k (Fin 2)) (π' : Cusp k' (Fin 2)) (e : ℕ) (u₁ u₂ : ℂ) (u : π.Unitary) (u' : π'.Unitary)
    (hM : RankinSelbergTheory.MaassInf π e u₁ u₂) (hu : |(u₁ - u₂).re| < 1) (hW : WBC C.le {cf π two_pos} {cf π' two_pos}) :
    ∀ w, π'.parC w = Y u₁ u₂ := by
  intro w
  have uA : AutomorphicTensorProduct.Unit {cf π two_pos} := fun x hx => by rw [Multiset.mem_singleton.1 hx]; exact u
  have uA' : AutomorphicTensorProduct.Unit {cf π' two_pos} := fun x hx => by rw [Multiset.mem_singleton.1 hx]; exact u'
  obtain ⟨w0⟩ := nonempty_complexPlace₂ (K := k)
  have hall : ∀ a b : InfinitePlace k, a = b := fun a b => Fintype.card_le_one_iff.1 h1.le a b
  have hw : ∀ a : CP k, a = w0 := fun a => Subtype.ext (hall _ _)
  have hp := pi_self FE G MS w0 hw π u hM hu
  have hCM : IsCMField k := cm_of h1
  have key := BaseChangeAndInduction.archimedean_embeddingParam_weakBaseChange LG gl FE G MS P1h WO k k' 2 s σ η C Nat.prime_two hCM _ _ uA uA' hW w.1.embedding
  have p1 : pE {cf π' two_pos} w.1.embedding = π'.parC w := by rw [isobaricEmbeddingParam_embedding]; simp [complexPlaceParameters]
  have p0 : pE {cf π two_pos} w0.1.embedding = Y u₁ u₂ := by rw [isobaricEmbeddingParam_embedding]; simpa [complexPlaceParameters] using hp
  rw [p1] at key
  rw [key]
  set ψ := w.1.embedding.comp (incl C.le)
  have hm : InfinitePlace.mk ψ = w0.1 := hall _ _
  rcases InfinitePlace.embedding_mk_eq ψ with e1 | e1
  · rw [hm] at e1; rw [← e1, p0]
  · rw [hm] at e1
    have : ψ = ComplexEmbedding.conjugate w0.1.embedding := by rw [e1]; exact (star_star ψ).symm
    rw [this, isobaricEmbeddingParam_conjugate, p0]
    simp [negateWeights₃, Y]
end AutomorphicTensorProduct.ComplexGammaQuotient
namespace AutomorphicTensorProduct
open BaseChangeAndInduction
theorem maass_archimedean_quadratic_baseChange (LG : GammaComparisonOverExtensions) (gl : Glob) (FE : RankinSelbergTheory.GlobalFunctionalEquation₂) (G : RankinSelbergTheory.GodementJacquetGammaFactor) (MS : RankinSelbergTheory.ArchimedeanComponentProperty) (P1h : P1) (WO : WeakLiftFormalProperties) : BaseChangeAndInduction.Arch2 := by
  intro k k' _ _ s σ η C hc h1 π π' e u₁ u₂ u u' hM hu hW
  refine ComplexGammaQuotient.fin_arch π' u' ?_
  obtain ⟨w0⟩ : Nonempty (InfinitePlace k) := inferInstance
  have hall : ∀ a b : InfinitePlace k, a = b := fun a b => Fintype.card_le_one_iff.1 h1.le a b
  by_cases hr : w0.IsReal
  · have : IsEmpty (AutomorphicRepresentationsGL.CP k) := ⟨fun w => (InfinitePlace.not_isReal_iff_isComplex.2 w.2) (hall w.1 w0 ▸ hr)⟩
    exact ComplexGammaQuotient.real_case LG gl FE G MS P1h C ⟨w0, hr⟩ (fun w => Subtype.ext (hall _ _)) π π' e u₁ u₂ u u' hM hu hW
  · have : IsTotallyComplex k := ⟨fun w => hall w w0 ▸ InfinitePlace.not_isReal_iff_isComplex.1 hr⟩
    exact ComplexGammaQuotient.cplx_case LG gl FE G MS P1h WO C h1 π π' e u₁ u₂ u u' hM hu hW
end AutomorphicTensorProduct
end
end
section
end
