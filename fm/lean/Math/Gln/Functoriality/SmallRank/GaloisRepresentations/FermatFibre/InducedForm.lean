import Gln.Functoriality.SmallRank.GaloisRepresentations.FermatFibre.QuadraticExtension
import Gln.Functoriality.SmallRank.EllipticCurves.TotallyRealModularity.UnitaryHeckeCharacter
import Gln.Functoriality.SmallRank.AutomorphicForms.SatakeForm.UnramifiedParameters
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField Polynomial Filter
open AutomorphicRepresentationsGL (incl CP RP Cusp UC Hecke)
open PolarisedDeformation (pt Sph UnramifiedWithFrobeniusCharpoly c1)
open GaloisComparison (qq)
open TotallyRealModularity.Se (bind_one par_dim sat_card nthRoots_one_eq_singleton exists_nthRoots_two_eq_pair charpoly_two_eq_of_trace_det chi_val l_smul)
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace TotallyRealModularity.D.w.FermatQuadraticExtension
variable {K M : Fld} [NumberField K] [NumberField M] {N : ℕ}
variable {l : ℕ} [Fact l.Prime] {ι : Ql l ≃+* ℂ} {θ : G → (Ol l)ˣ} {σ : Fin 2 → G} {T : Rep 2 (Ol l)} {P : Ideal Zb} {φ : G}
structure DihedralDatumUnramifiedAway (N : ℕ) (K M : Fld) (θ : G → (Ol l)ˣ) (σ : Fin 2 → G) (T : Rep 2 (Ol l)) : Prop where
  cm : CMExtensionUnramifiedAway N K M
  n0 : N ≠ 0
  rep : IsRep (Gal M) (c1 θ)
  unr : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∉ P → (N : Zb) ∉ P → ∀ g ∈ Ine P ⊓ Gal M, θ g = 1
  ht : ∃ w : (Qb →+* Ql l) → ℤ, (∀ j, w j = 0 ∨ w j = 1) ∧ (∀ j c, PolarisedDeformation.GreenbergWilesCohomology.Conj c → w j + w (j.comp (c : Qb →+* Qb)) = 1) ∧
    ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → PadicHodge.D.cris 1 l M P (c1 θ) ∧ PadicHodge.D.dR 1 l M P (c1 θ) fun j => {w j}
  cos : (∀ j, σ j ∈ Gal K) ∧ ∀ g ∈ Gal K, ∃! j, (σ j)⁻¹ * g ∈ Gal M
  ind : TensorProductLifting.IsInd K M σ θ T
  det : ∀ g ∈ Gal K, eps l g * (gen T g).val.det = 1
lemma nat_iff (k : Fld) [NumberField k] (w : AutomorphicTensorProduct.Pl k) : (N : Zb) ∈ (WeilDeligneTheory.ptV k w).P ↔ (N : 𝓞 k) ∈ w.asIdeal := by
  rw [← show (WeilDeligneTheory.ptV k w).P.under (𝓞 k) = w.asIdeal from (WeilDeligneTheory.ptV k w).ov, Ideal.under, Ideal.mem_comap, map_natCast]
lemma nat_iff' (k : Fld) [NumberField k] (P : Ideal Zb) (hP : P.IsMaximal) : (N : Zb) ∈ P ↔ (N : 𝓞 k) ∈ (pl k P hP).asIdeal := by
  rw [pl, ← (pt k P hP).ov, Ideal.under, Ideal.mem_comap, map_natCast]
  exact Iff.rfl
lemma natCast_notMem_place_above [Algebra K M] (inc : RamanujanSelberg.Inc K M) {w : AutomorphicTensorProduct.Pl M} {v : AutomorphicTensorProduct.Pl K} (e : w.under (𝓞 K) = v)
    (hv : (N : Zb) ∉ (WeilDeligneTheory.ptV K v).P) : (N : Zb) ∉ (WeilDeligneTheory.ptV M w).P := fun m => hv <| by
  rw [nat_iff, ← e]
  have := (nat_iff M w).1 m
  simpa [IsDedekindDomain.HeightOneSpectrum.under, Ideal.under, Ideal.mem_comap] using this
theorem form (U : RamanujanSelberg.UnramifiedParameterSatakeMatch) (C : TotallyRealAndCMFunctoriality.FunctorialityTheorems) (cm : CMExtensionUnramifiedAway N K M) [Algebra K M] (inc : RamanujanSelberg.Inc K M) (χ : Cusp M (Fin 1))
    (u : χ.Unitary) (hw : ∀ w, χ.parC w = {(1, 0)} ∨ χ.parC w = {(-1, 0)})
    (sp : ∀ w, (N : Zb) ∉ (WeilDeligneTheory.ptV M w).P → (χ.loc w).Sph) :
    ∃ π : Cusp K (Fin 2), QuaternionJacquetLanglands.IsWeightTwo π ∧ ∀ v, (N : Zb) ∉ (WeilDeligneTheory.ptV K v).P → (π.loc v).Sph ∧ RamanujanSelberg.satR π v =
      ∑ᶠ w ∈ {w : AutomorphicTensorProduct.Pl M | w.under (𝓞 K) = v}, (RamanujanSelberg.satR χ w).bind (nthRoots (w.asIdeal.inertiaDeg (𝓞 K))) := by
  have := cm.tr.2
  have hM := isCMField_quadraticExtension₂ cm
  let c : UC M := ⟨⟨1, χ⟩, one_pos, u⟩
  obtain ⟨S, hS, hR⟩ := C.firstClauseCM K M cm.le hM c
  have re : ∀ v, (TotallyRealAndCMFunctoriality.isobaricLocalParameters S).re v = {(.inr (1, 0), 0)} := fun v => by
    obtain ⟨w, e⟩ := over_inf cm v.1
    have : IsEmpty (RP M) := ⟨fun w => InfinitePlace.not_isReal_iff_isComplex.2 (IsTotallyComplex.isComplex _) w.2⟩
    rw [hR.2 v, e, Finset.sum_singleton, Finset.sum_of_isEmpty, zero_add]
    show AutomorphicRepresentationsGL.weilInductionComplexReal (χ.parC w) = _
    rcases hw w with h | h <;> simp [h, AutomorphicRepresentationsGL.weilInductionComplexReal, SymmetricPowerDeduction.RI.D]
  obtain ⟨v₀⟩ : Nonempty (RP K) := ⟨⟨Classical.choice inferInstance, IsTotallyReal.isReal _⟩⟩
  obtain ⟨⟨⟨⟨n, π⟩, hn, uπ⟩, x⟩, rfl⟩ := bind_one (re v₀) fun p _ e => by
    have := par_dim p.1.1.2 v₀
    rw [show p.1.1.2.parR v₀ = 0 from Multiset.map_eq_zero.1 e] at this
    exact p.1.2.1.ne this
  obtain rfl : x = 0 := hS _ (Multiset.mem_singleton_self _)
  have re' : ∀ v, π.parR v = {(.inr (1, 0), 0)} := fun v => by simpa [TotallyRealAndCMFunctoriality.isobaricLocalParameters, TotallyRealAndCMFunctoriality.cuspidalLocalParameters] using re v
  obtain rfl : 2 = n := by have := par_dim π v₀; rwa [re'] at this
  refine ⟨π, ⟨uπ, re'⟩, fun v hv => ?_⟩
  obtain ⟨u1, u2⟩ := RamanujanSelberg.unramifiedParameterInduction_holds K M cm.le inc (TotallyRealAndCMFunctoriality.cuspidalLocalParameters c).fin v fun w hw' => ⟨ram_one cm inc w (natCast_notMem_place_above inc hw' hv), (U M c w).1.1 (sp w (natCast_notMem_place_above inc hw' hv))⟩
  have e := hR.1 v
  have t := (RamanujanSelberg.parS U K _).1 v (e ▸ u1)
  rw [e, u2] at t
  refine ⟨t.1 _ (Multiset.mem_singleton_self _), ?_⟩
  have t2 := t.2
  simp only [Multiset.singleton_bind, neg_zero, Real.rpow_zero, Complex.ofReal_one, mul_one, Multiset.map_id'] at t2
  refine t2.symm.trans (finsum_mem_congr rfl fun w hw' => ?_)
  rw [(U M c w).2 (sp w (natCast_notMem_place_above inc hw' hv))]
lemma ind_val (D : DihedralDatumUnramifiedAway N K M θ σ T) {g : G} (hg : g ∈ Gal K) (i j) : (gen T g).val i j =
    if (g ∈ Gal M ↔ i = j) then ((θ ((σ i)⁻¹ * g * σ j) : Ol l) : Ql l) else 0 := by
  refine (congrArg Subtype.val (D.ind g hg i j)).trans ?_
  rw [ent_iff D.cm D.cos.1 D.cos.2 hg]
  split_ifs <;> rfl
lemma unram (D : DihedralDatumUnramifiedAway N K M θ σ T) (hP : P.IsMaximal) (hl : (l : Zb) ∉ P) (hN : (N : Zb) ∉ P) : Unram K P T := fun g hg => by
  have m := D.cm.unr P hP hN hg
  refine Units.ext (Matrix.ext fun i j => (D.ind g hg.2 i j).trans ?_)
  rw [ent_iff D.cm D.cos.1 D.cos.2 hg.2]
  by_cases e : i = j
  · subst e
    rw [D.unr _ (LocalLiftingRing.smul_max (σ i)⁻¹ hP) (l_smul hl _) (l_smul hN _) _ ⟨fun a => ?_, (conj_mem_gal_iff₂ D.cm (D.cos.1 i) hg.2).2 m⟩]
    · simp [m]
    · have := Ideal.smul_mem_pointwise_smul_iff (a := (σ i)⁻¹) |>.2 (hg.1 (σ i • a))
      simpa [mul_smul, smul_sub] using this
  · simp [m, e]
theorem frob (D : DihedralDatumUnramifiedAway N K M θ σ T) [Algebra K M] (inc : RamanujanSelberg.Inc K M) {χ : Cusp M (Fin 1)}
    (hχ : ∀ P hP, (N : Zb) ∉ P → Sph χ P ∧ ((l : Zb) ∉ P → UnramifiedWithFrobeniusCharpoly ι M P (c1 θ) (hp2 χ P hP))) (hP : P.IsMaximal) (hl : (l : Zb) ∉ P)
    (hN : (N : Zb) ∉ P) (h : IsFrob K P φ) : (gen T φ⁻¹).val.charpoly.map ι.toRingHom = hs (qq K P)
      (∑ᶠ w ∈ {w : AutomorphicTensorProduct.Pl M | w.under (𝓞 K) = pl K P hP}, (RamanujanSelberg.satR χ w).bind (nthRoots (w.asIdeal.inertiaDeg (𝓞 K)))) := by
  have cm := D.cm
  obtain ⟨h1, h2⟩ := D.cos
  have mx := fun j => LocalLiftingRing.smul_max (σ j)⁻¹ hP
  have fr := fun j => ClassFieldsTheory.A.frob_conj h (h1 j)
  have q : ∀ j, qq K ((σ j)⁻¹ • P) = qq K P := fun j => by
    rw [qq, qq, ← Same.under ⟨_, inv_mem (h1 j), rfl⟩]
  have cv := fun j {ψ} (hψ : IsFrob M ((σ j)⁻¹ • P) ψ) =>
    chi_val (mx j) (hχ _ (mx j) (l_smul hN _)).1 ((hχ _ (mx j) (l_smul hN _)).2 (l_smul hl _)) hψ
  have v := ind_val D (inv_mem h.1)
  rw [over_fin cm inc h1 h2 hP]
  by_cases m : φ ∈ Gal M
  · have s := fun j => frob_spl cm (mx j) (fr j) ((conj_mem_gal_iff₂ cm (h1 j) h.1).2 m)
    choose b e1 e2 using fun j => cv j (s j).2
    have e3 : ∀ j, ι ((gen T φ⁻¹).val j j) = (√(qq K P) : ℝ) * b j := fun j => by
      have := e2 j
      rw [(s j).1, q, pow_one] at this
      simpa [v, m, mul_assoc] using this
    rw [finsum_mem_pair fun e => (same_iff cm h1 h2 hP hN h).1 ((pl_eq_pl_iff_same _ _).1 e) m, inertiaDeg_pl_eq_of_qq_eq_pow cm inc _ (s 0).1,
      inertiaDeg_pl_eq_of_qq_eq_pow cm inc _ (s 1).1, e1, e1, Multiset.singleton_bind, Multiset.singleton_bind, nthRoots_one_eq_singleton, nthRoots_one_eq_singleton]
    exact charpoly_two_eq_of_trace_det ι _ (by rw [e3, e3]) (by rw [e3, e3, v 0 1]; simp [m])
  · have s := frob_in cm (mx 0) (l_smul hN _) (fr 0) (mt (conj_mem_gal_iff₂ cm (h1 0) h.1).1 m)
    obtain ⟨b, e1, e2⟩ := cv 0 s.2
    obtain ⟨r, rfl, er⟩ := exists_nthRoots_two_eq_pair b
    rw [← (pl_eq_pl_iff_same (mx 0) (mx 1)).2 ((same_iff cm h1 h2 hP hN h).2 m), Set.pair_eq_singleton, finsum_mem_singleton,
      inertiaDeg_pl_eq_of_qq_eq_pow cm inc _ s.1, e1, Multiset.singleton_bind, er]
    refine charpoly_two_eq_of_trace_det ι _ (by simp [v, m]) ?_
    have a := fun i j (n : i ≠ j) => (ent_iff cm h1 h2 (inv_mem h.1) i j).2 (by simp [m, n])
    rw [show ((σ 0)⁻¹ * φ * σ 0 * ((σ 0)⁻¹ * φ * σ 0))⁻¹ = ((σ 0)⁻¹ * φ⁻¹ * σ 1) * ((σ 1)⁻¹ * φ⁻¹ * σ 0) by group,
      PolarisedDeformation.hf.c1_hom D.rep _ (a 0 1 (by decide)) _ (a 1 0 (by decide)), s.1, q, Nat.cast_pow,
      Real.sqrt_sq (Nat.cast_nonneg _)] at e2
    have sq : ((√(qq K P) : ℝ) : ℂ) * (√(qq K P) : ℝ) = qq K P := by
      exact_mod_cast Real.mul_self_sqrt (Nat.cast_nonneg _)
    simp only [v, inv_mem_iff, m, false_iff, not_true, if_false, map_zero, zero_ne_one, one_ne_zero, if_true]
    simp only [Units.val_mul, MulMemClass.coe_mul, map_mul, Complex.ofReal_natCast] at e2
    linear_combination -e2 + r * r * sq
lemma prod_one (D : DihedralDatumUnramifiedAway N K M θ σ T) (hP : P.IsMaximal) (hl : (l : Zb) ∉ P) (h : IsFrob K P φ) {s : Multiset ℂ}
    (c : s.card = 2) (e : (gen T φ⁻¹).val.charpoly.map ι.toRingHom = hs (qq K P) s) : s.prod = 1 := by
  obtain ⟨a, b, rfl⟩ := Multiset.card_eq_two.1 c
  have d := D.det _ (inv_mem h.1)
  have e1 := LocalLiftingRing.B.eps_mul (l := l) φ φ⁻¹
  rw [mul_inv_cancel, LocalLiftingRing.B.eps_one, LocalLiftingRing.B.eps_frob hP hl h] at e1
  have d' : (gen T φ⁻¹).val.det = qq K P := by linear_combination (qq K P : Ql l) * d + (gen T φ⁻¹).val.det * e1
  have := congrArg (coeff · 0) e
  have sq : ((√(qq K P) : ℝ) : ℂ) * (√(qq K P) : ℝ) = qq K P := by
    exact_mod_cast Real.mul_self_sqrt (Nat.cast_nonneg _)
  have q0 : (qq K P : ℂ) ≠ 0 := by exact_mod_cast (zero_lt_one.trans (WeilDeligneTheory.one_lt_residueCard₁₃ K P)).ne'
  simp [Matrix.charpoly_fin_two, d', hs] at this
  refine mul_left_cancel₀ q0 ?_
  simp only [Multiset.insert_eq_cons, Multiset.prod_cons, Multiset.prod_singleton]
  linear_combination -this - a * b * sq
lemma ae_off (K : Fld) [NumberField K] (l : ℕ) [Fact l.Prime] : ∀ᶠ v : AutomorphicTensorProduct.Pl K in cofinite, (l : Zb) ∉ (WeilDeligneTheory.ptV K v).P := by
  have n : Ideal.span {(l : 𝓞 K)} ≠ 0 := by simpa using (Fact.out : l.Prime).ne_zero
  refine (Ideal.finite_factors n).subset fun v hv => Ideal.dvd_span_singleton.2 ?_
  rw [← show (WeilDeligneTheory.ptV K v).P.under (𝓞 K) = v.asIdeal from (WeilDeligneTheory.ptV K v).ov, Ideal.under, Ideal.mem_comap, map_natCast]
  simpa using hv
lemma eventually_natCast_notMem_place (K : Fld) [NumberField K] (hN : N ≠ 0) : ∀ᶠ v : AutomorphicTensorProduct.Pl K in cofinite, (N : Zb) ∉ (WeilDeligneTheory.ptV K v).P := by
  have n : Ideal.span {(N : 𝓞 K)} ≠ 0 := by simpa using hN
  refine (Ideal.finite_factors n).subset fun v hv => Ideal.dvd_span_singleton.2 ?_
  rw [← show (WeilDeligneTheory.ptV K v).P.under (𝓞 K) = v.asIdeal from (WeilDeligneTheory.ptV K v).ov, Ideal.under, Ideal.mem_comap, map_natCast]
  simpa using hv
section
open AutomorphicRepresentationsGL WeilDeligneTheory TotallyRealModularity.Ch PolarisedDeformation.quotientKrullDim
theorem exists_unitary_heckeCharacter_unramified_away (ι : Ql l ≃+* ℂ) (D : DihedralDatumUnramifiedAway N K M θ σ T) : ∃ χ : Cusp M (Fin 1), χ.Unitary ∧
    (∀ w, χ.parC w = {(1, 0)} ∨ χ.parC w = {(-1, 0)}) ∧
    ∀ P hP, (N : Zb) ∉ P → Sph χ P ∧ ((l : Zb) ∉ P → UnramifiedWithFrobeniusCharpoly ι M P (c1 θ) (hp2 χ P hP)) := by
  have : NumberField M := { to_finiteDimensional := D.cm.fd }
  obtain ⟨w, h1, h2, hd⟩ := D.ht
  obtain ⟨η, a, ν, hc, hwt, hν, he⟩ := setup ι θ D.rep fun P hP hl => ⟨_, (hd P hP hl).2⟩
  have al := LocalCoefficients.alg_of_wt hwt
  have W := weight_zero_or_one_and_add_conj_eq_one hν he h1 h2 fun P hP hl => (hd P hP hl).2
  have un : ∀ P (hP : P.IsMaximal), (N : Zb) ∉ P → η.Unr (AutomorphicRepresentationsGL.ptk M P hP).v := fun P hP hN => by
    by_cases hl : (l : Zb) ∈ P
    · exact unr_of_cris hν he hP hl (hd P hP hl).1
    · exact unr_off hc hP hl (D.unr P hP hl hN)
  refine ⟨(hf η).cusp, Hecke.unitary_of _ (hf_norm al fun τ => (W τ).2), fun v => ?_, fun P hP hN => ⟨?_, fun hl => ?_⟩⟩
  · have p := (hf η).complexParam_cusp_eq LocalCoefficients.locInf v (a (conjugation₂ v.1.embedding) - a v.1.embedding) 0 fun z => by
      rw [co_eq, ← hf_apply_iE al (fun τ => (W τ).2) v.1.embedding z, iE, embeddingCases_complex]
    rw [p]
    obtain ⟨h3, h4⟩ := W v.1.embedding
    rcases h3 with h3 | h3
    · left; rw [show a (conjugation₂ v.1.embedding) - a v.1.embedding = 1 by omega]
    · right; rw [show a (conjugation₂ v.1.embedding) - a v.1.embedding = -1 by omega]
  · exact ⟨hP, (LocalCoefficients.BaseChangeRankOne.One.sph (LocalCoefficients.BaseChangeRankOne.one_loc _ _)).2 (hf_unr (un P hP hN))⟩
  · refine ⟨fun g hg => c1_one θ (D.unr P hP hl hN g hg), fun φ hφ => ?_⟩
    rw [charpoly1, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, c1_val, TotallyRealModularity.hp2, satake_heckeChar_eq_singleton _ (hf_unr (un P hP hN))]
    simp only [Multiset.map_singleton, Multiset.prod_singleton]
    rw [hf_unif]
    congr 2
    exact frob_eta hc hP hl (un P hP hN) hφ

end
theorem seed_o (U : RamanujanSelberg.UnramifiedParameterSatakeMatch) (C : TotallyRealAndCMFunctoriality.FunctorialityTheorems) (cc : CentralCharacterFromSatake) (D : DihedralDatumUnramifiedAway N K M θ σ T) :
    ∃ π : Cusp K (Fin 2), W2 π ∧ ∀ P hP, (N : Zb) ∉ P → Sph π P ∧ ((l : Zb) ∉ P → UnramifiedWithFrobeniusCharpoly ι K P T (hp2 π P hP)) := by
  have : NumberField M := { to_finiteDimensional := D.cm.fd }
  let _ := (incl D.cm.le).toAlgebra
  have inc : RamanujanSelberg.Inc K M := fun _ => rfl
  obtain ⟨χ, u, hw, hχ⟩ := exists_unitary_heckeCharacter_unramified_away ι D
  have e : ∀ (k : Fld) [NumberField k] (w : AutomorphicTensorProduct.Pl k), pl k _ (WeilDeligneTheory.ptV k w).max = w := fun k _ w =>
    IsDedekindDomain.HeightOneSpectrum.ext (WeilDeligneTheory.ptV k w).ov
  obtain ⟨π, w2, hπ⟩ := form U C D.cm inc χ u hw fun w hN => e M w ▸ (hχ _ (WeilDeligneTheory.ptV M w).max hN).1.2
  have vN : ∀ P hP, (N : Zb) ∉ P → (N : Zb) ∉ (WeilDeligneTheory.ptV K (pl K P hP)).P := fun P hP hN m =>
    hN ((nat_iff K (pl K P hP)).1 m |> fun c => (nat_iff' K P hP).2 c)
  have f : ∀ P hP φ, (N : Zb) ∉ P → (l : Zb) ∉ P → IsFrob K P φ → (gen T φ⁻¹).val.charpoly.map ι.toRingHom =
      hs (qq K P) (RamanujanSelberg.satR π (pl K P hP)) := fun P hP φ hN hl h => (hπ _ (vN P hP hN)).2 ▸ frob D inc hχ hP hl hN h
  refine ⟨π, ⟨w2, cc K 2 π two_pos w2.1 (((ae_off K l).and (eventually_natCast_notMem_place K D.n0)).mono fun v hl => ?_)⟩,
    fun P hP hN => ⟨⟨hP, (hπ _ (vN P hP hN)).1⟩, fun hl => ⟨unram D hP hl hN, fun φ h => f P hP φ hN hl h⟩⟩⟩
  have hP := (WeilDeligneTheory.ptV K v).max
  obtain ⟨φ, h⟩ := WeilDeligneTheory.ex_frob K (WeilDeligneTheory.ptV K v).P
  exact prod_one D hP hl.1 h (sat_card π v (hπ v hl.2).1) (e K v ▸ f _ hP φ hl.2 hl.1 h)
end TotallyRealModularity.D.w.FermatQuadraticExtension
