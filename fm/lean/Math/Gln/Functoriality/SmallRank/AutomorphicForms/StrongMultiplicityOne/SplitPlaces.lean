import Gln.Functoriality.SmallRank.TraceFormula.UnitaryComparison.Statement
import Gln.Functoriality.SmallRank.AutomorphicForms.StrongMultiplicityOne.FrobeniusTraces
import Gln.Functoriality.SmallRank.AutomorphicForms.GeneralLinearGroups.QuadraticExtensions
import Gln.Functoriality.SmallRank.GaloisRepresentations.PotentialAutomorphy.TwistingAndInduction
import Gln.Functoriality.SmallRank.LFunctions.AutomorphicLFunctions.SymmetricSquareIsobaric
import Gln.Functoriality.SmallRank.HeckeAlgebras.Congruences.InducedPrime
section
open scoped Matrix Classical Pointwise NumberField
open CharactersWithLocalConditions AutomorphyLiftingStatement SymmetricPowerDeduction.Loc WeilDeligneTheory NumberField SymmetricPowerDeduction.AutomorphicData Filter AutomorphicRepresentationsGL AutomorphicRepresentationsGL.CM IsDedekindDomain
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryTraceComparison.FrobeniusTraceMultiplicityOne
variable {E : SymmetricPowerDeduction.TotallyRealSubfield} {K : Fld} [NumberField K] [IsCMField K] {s : G} {σ : K ≃+* K} {η : Hecke E.K} {N : ℕ}
theorem Tg_congr_at_place {φ ψ : Fam K} {Q} (hQ : Q.IsMaximal) (h : φ (ptk K Q hQ).v = ψ (ptk K Q hQ).v) (t g) :
    TransportedLocalInvariant φ t Q g = TransportedLocalInvariant ψ t Q g := by rw [TransportedLocalInvariant, TransportedLocalInvariant, dif_pos hQ, dif_pos hQ, h]
variable (C : CycExt E.K K 2 s σ η)
include C
theorem quad' (X : Ctx) (π : Cusp K (Fin N)) (hN : 0 < N) (u : π.Unitary) :
    ∃ M : Multiset (UC E.K), M ≠ 0 ∧ (∀ v, (M.bind fun ρ => ρ.par (.inl v)) = indFin C.le (fam π) v) ∧
      ∀ ρ ∈ M, ∀ (t) (Q : Ideal Zb), Q.IsMaximal → ∀ g ∈ Gal K,
        2 * N * TransportedLocalInvariant (fam ρ.1.2) t Q g = ρ.1.1 * TransportedLocalInvariant (indFin C.le (fam π)) t Q g := by
  have A := X.G.ac _ _ 2 s σ η C Nat.prime_two
  have O := X.K.parOps
  by_cases e : π.cj σ = π
  · obtain ⟨ρ, S⟩ := (A.2.1 N π hN e).1
    have u' := ArthurClozelStrongLifting.unitary_of_isStrongBaseChange X.K X.B X.G.loc.ht X.W hN S u
    refine ⟨{⟨⟨N, ρ⟩, hN, u'⟩, ⟨⟨N, ρ.tw η⟩, hN, u'.tw (eta_spec C X.art).1⟩}, by simp,
      fun v => ?_, fun τ m t Q hQ g hg => ?_⟩
    · rw [← fam_add_tw_eq_indFin_of_isStrongBaseChange C O X.art S]; simp; rfl
    · rw [← fam_add_tw_eq_indFin_of_isStrongBaseChange C O X.art S, Tg_add_fam, Tg_fam_tw_quadratic C O X.art _ _ hQ, if_pos hg]
      simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at m
      rcases m with rfl | rfl
      · ring
      · show _ * TransportedLocalInvariant (fam (ρ.tw η)) t Q g = _
        rw [Tg_fam_tw_quadratic C O X.art _ _ hQ, if_pos hg]; ring
  · obtain ⟨ρ, S, t⟩ := A.2.2 N π hN e
    have p : 0 < N * 2 := by omega
    refine ⟨{⟨⟨_, ρ⟩, p, unitary_of_isStrongAutomorphicInduction X C p hN S u⟩}, by simp, fun v => ?_, fun τ m t Q hQ g hg => ?_⟩
    · rw [← fam_eq_indFin_of_isStrongAutomorphicInduction C O X.art S t]; simp; rfl
    · rw [Multiset.mem_singleton.1 m, ← fam_eq_indFin_of_isStrongAutomorphicInduction C O X.art S ‹_›]
      push_cast; ring
theorem place_smul_eq_conjugate_place {Q : Ideal Zb} (hQ : Q.IsMaximal) :
    (ptk K _ (WeilDeligneTheory.max_smul s⁻¹ hQ)).v = conjPlace K (ptk K Q hQ).v := by
  have := E.tr
  have e : σ = (IsCMField.complexConj K).toRingEquiv := RingEquiv.ext fun a => by
    obtain ⟨w⟩ : Nonempty (InfinitePlace K) := inferInstance
    exact w.embedding.injective ((RingHom.congr_fun (emb_sigma C w.embedding) a).trans
      (IsCMField.complexEmbedding_complexConj K w.embedding a).symm)
  refine HeightOneSpectrum.ext (Ideal.ext fun a => ?_)
  have := GaloisRepresentationBasics.under_tr (P := s⁻¹ • Q) σ C.res a
  rw [smul_inv_smul, e] at this
  exact this
theorem inert {Q : Ideal Zb} (hQ : Q.IsMaximal) (h : conjPlace K (ptk K Q hQ).v = (ptk K Q hQ).v) :
    ∃ u ∈ Gal K, Q = (s * u) • Q := by
  have := WeilDeligneTheory.max_smul s⁻¹ hQ
  obtain ⟨u, hu, e⟩ := trans_primes K Q (s⁻¹ • Q)
    (congrArg HeightOneSpectrum.asIdeal ((place_smul_eq_conjugate_place C hQ).trans h)).symm
  exact ⟨u, hu, by rw [mul_smul, ← e, smul_inv_smul]⟩
theorem phi_not {Q : Ideal Zb} (hQ : Q.IsMaximal) (h : conjPlace K (ptk K Q hQ).v = (ptk K Q hQ).v)
    (r : Ine Q ≤ Gal K) : WeilDeligneTheory.Phi E.K Q ∉ Gal K := fun m => by
  obtain ⟨u, hu, e⟩ := inert C hQ h
  obtain ⟨w, hw, h1⟩ := weil.dense (ptk E.K Q hQ) K inferInstance (s * u)
    ⟨e.symm, mul_mem C.mem (Gal_anti C.le hu)⟩
  have h2 := r (mem_inertia_of_mem_localInertiaGroup (frob_dec (frob_Phi E.K Q) hw))
  have h3 := mul_mem (zpow_mem (inv_mem m) (deg E.K Q w)) h2
  rw [mul_inv_cancel_left] at h3
  exact s_not C (by simpa using mul_mem (mul_mem h3 h1) (inv_mem hu))
theorem Tg_indFin_eq_two_mul_Z (O : T.ParOps) (π : Cusp K (Fin N)) {Q : Ideal Zb} (hQ : Q.IsMaximal)
    (h : conjPlace K (ptk K Q hQ).v = (ptk K Q hQ).v) (u : Unr (π.par (ptk K Q hQ))) (t) {g} (hg : g ∈ Gal K) :
    TransportedLocalInvariant (indFin C.le (fam π)) t Q g = 2 * Z (ptk K Q hQ) (π.par (ptk K Q hQ)) t g := by
  obtain ⟨a, ha, e⟩ := inert C hQ h
  have T := tr2 C (mul_mem C.mem (Gal_anti C.le ha))
  have h1 := GaloisRepresentationBasics.unr_tr (x := ptk K Q hQ) (y := ptk K Q hQ) e T u
  have h2 := Z_tr' (x := ptk K Q hQ) (y := ptk K Q hQ) e T (π.par (ptk K Q hQ)) t g
  rw [GaloisRepresentationBasics.unr_ext h1.1 u h1.2, ← Tg_fam_eq_Z_par O π t hQ, ← Tg_fam_eq_Z_par O π t hQ] at h2
  have h3 := transportedLocalInvariant_conj (fam π) t (WeilDeligneTheory.max_smul s⁻¹ hQ) ha (s⁻¹ * g * s)
  rw [smul_smul, ← _root_.mul_inv_rev, show (s * a)⁻¹ • Q = Q from inv_smul_eq_iff.2 e] at h3
  rw [Tg_indFin_quadratic C _ _ hQ, if_pos hg, ← h3, ← Tg_fam_eq_Z_par O π t hQ, two_mul]
  congr 1
  rw [h2]; congr 1
omit C in
theorem tr_one {M : Multiset (UC E.K)} {φ : Fam E.K} (h : ∀ v, (M.bind fun ρ => ρ.par (.inl v)) = φ v) (A : AutomorphicLFunctionHypotheses) :
    ∀ᶠ v in cofinite, (M.map fun ρ => tr (W0.par ρ) v 1).sum = TransportedLocalInvariant φ 1 (ptV E.K v).P (WeilDeligneTheory.Phi E.K (ptV E.K v).P) := by
  filter_upwards [(eventually_all_finset M.toFinset).2 fun ρ _ => A.par_unr ρ] with v u
  have U : Unr (φ v) := fun a ha => by
    obtain ⟨ρ, m, ha⟩ := Multiset.mem_bind.1 (h v ▸ ha)
    exact u ρ (Multiset.mem_toFinset.2 m) a ha
  have p := weil.phi (ptV E.K v)
  rw [← Z_eq_Tg_at_base_prime]
  refine Eq.trans ?_ (GaloisRepresentationBasics.Z_unr U 1 p.1).symm
  rw [p.2.1, ← h v]
  refine (SymmetricPowerDeduction.trPow_bind M (fun ρ => sat (ρ.par (.inl v))) 1).symm.trans ?_
  simp only [DirichletSeriesPositivity.trPow, sat, Multiset.map_bind, neg_neg, zpow_one, pow_one]
  rfl
omit C in
theorem pure (X : Ctx) {π : Cusp K (Fin N)} (hN : 0 < N) (h : π.IsRegularAlgebraicConjSelfDual) :
    ∃ c : ℝ, ∀ w, ((2 : ℕ) : Zb) ∉ (ptV K w).P → ∀ a ∈ fam π w, a.2 = c := by
  obtain ⟨ι⟩ : Nonempty (Ql 2 ≃+* ℂ) := CellEstimates.HeckeCongruences.exists_iota 2
  obtain ⟨r, g⟩ := X.P.polarizedGaloisRepExistence₂ N ⟨K, inferInstance, π⟩ 2 ι hN (.inl (.inl ⟨inferInstance, h⟩))
  obtain ⟨c, hc⟩ := g.pure
  refine ⟨-(c : ℝ) / 2 - (1 - N) / 2, fun w hw => ?_⟩
  have k : ∀ v P hP ho, ((2 : ℕ) : Zb) ∉ P → ∀ a ∈ Cusp.par ⟨K, inferInstance, v, P, hP, ho⟩ π,
      a.2 = -(c : ℝ) / 2 - (1 - N) / 2 := fun v P hP ho hw a ha => by
    obtain rfl : (ptk K P hP).v = v := HeightOneSpectrum.ext ho
    have := hc P hP hw (a.1, a.2 + (1 - N) / 2)
      (Multiset.mem_of_le (X.K.parOps N (ptk K P hP) π).2.2.2.1.ge (Multiset.mem_map_of_mem _ ha))
    exact eq_sub_of_add_eq this
  exact k _ _ _ _ hw
theorem temp (X : Ctx) {π : Cusp K (Fin N)} (hN : 0 < N) (h : π.IsRegularAlgebraicConjSelfDual) {M : Multiset (UC E.K)}
    (e : ∀ v, (M.bind fun ρ => ρ.par (.inl v)) = indFin C.le (fam π) v) {ρ} (m : ρ ∈ M) :
    TemperedAlmostEverywhere (W := W0) ρ := by
  obtain ⟨c, hc⟩ := pure X hN h
  filter_upwards [GaloisRepresentationBasics.ae_cof (k := E.K) (ae_off 2 Nat.prime_two)] with v hv
  have k : ∀ a ∈ ρ.par (.inl v), a.2 = c := fun a ha => by
    have := Multiset.mem_of_le (e v).le (Multiset.mem_bind.2 ⟨ρ, m, ha⟩)
    simp only [indFin, Multiset.mem_sum, AutomorphicRepresentationsGL.indP, Multiset.mem_bind, Multiset.mem_map] at this
    obtain ⟨w, hw, b, hb, _, -, rfl⟩ := this
    refine hc w (fun x => hv ?_) b hb
    rw [(CM.liesOver_point_of_placeLiesOver ((finite_placeLiesOver C.le v).mem_toFinset.1 hw)).eq, Ideal.mem_pointwise_smul_iff_inv_smul_mem] at x
    exact (map_natCast (MulSemiringAction.toRingHom G Zb _) 2).subst (motive := (· ∈ _)) x
  intro a ha
  have := k (a.1, -a.2) (Multiset.mem_of_le (X.G.exp E ρ (.inl v)).2.le (Multiset.mem_map_of_mem _ ha))
  have := k a ha
  simp only at *; linarith
end UnitaryTraceComparison.FrobeniusTraceMultiplicityOne
namespace UnitaryTraceComparison
open FrobeniusTraceMultiplicityOne
theorem splitStrongMultiplicityOne_holds : SplitStrongMultiplicityOne := fun A _ K _ _ n hn Pi rc => by
  have u := PotentialAutomorphyCyclicTowers.unitary_of_RACSDC rc
  refine ⟨u, fun ρ u' h => ?_⟩
  have X := A.X
  have O := X.K.parOps
  have AX' : AutomorphicLFunctionHypotheses := ⟨X.W, X.B, X.G, O⟩
  have R := fun x => (X.G.recs.1 x)
  have gd := fun (π : Cusp K (Fin n)) w => (X.B.locF _ n π w).1.1
  obtain ⟨E, le, i, -⟩ := exists_plus K
  obtain ⟨s, σ, η, C⟩ := CM.cyc_two X.cyc le i
  obtain ⟨M, M0, e, f⟩ := quad' C X Pi hn u
  obtain ⟨M', -, e', f'⟩ := quad' C X ρ hn u'
  obtain ⟨τ, m⟩ := Multiset.exists_mem_of_ne_zero M0
  have h1 : ∀ᶠ w in cofinite, conjPlace K w ≠ w → fam Pi w = fam ρ w := h.mono fun w h c =>
    ((R (ptV K w)).iso _ _ (Equiv.refl _) _ _ (gd ρ w) ((h c).imp fun _ he g y => he g y)).symm
  have h2 := GaloisRepresentationBasics.cof_ae (k := K) inferInstance h1
  have m' : τ ∈ M' := by
    refine mem_of (W := W0) A.lf A.af (fun S => AX'.zeta A.lf S _ (by norm_num)) m (temp C X hn rc e m) ?_
    filter_upwards [tr_one e AX', tr_one e' AX', GaloisRepresentationBasics.ae_cof (k := E.K)
      ((h2.and (h2.smul s⁻¹)).and (GaloisRepresentationBasics.ae_ram K inferInstance))] with v a b c
    have hQ := (ptV E.K v).max
    refine a.trans (Eq.trans ?_ b.symm)
    rw [Tg_indFin_quadratic C _ _ hQ, Tg_indFin_quadratic C _ _ hQ]
    split_ifs with x
    · have ne := fun y => phi_not C hQ y c.2 x
      rw [Tg_congr_at_place hQ (c.1.1 hQ ne), Tg_congr_at_place (WeilDeligneTheory.max_smul s⁻¹ hQ) (c.1.2 _ fun y => ne ?_)]
      have p := place_smul_eq_conjugate_place C hQ
      change conjPlace K (ptk K _ _).v = (ptk K _ _).v at y
      rw [p, cPl_cPl] at y
      exact y.symm
    · rfl
  refine X.G.smo K n ρ Pi ?_
  filter_upwards [h, GaloisRepresentationBasics.ae_cof (k := K) ((GaloisRepresentationBasics.ae_unr X.B X.G ⟨K, inferInstance, ρ⟩).and
    (GaloisRepresentationBasics.ae_unr X.B X.G ⟨K, inferInstance, Pi⟩))] with w a b
  by_cases c : conjPlace K w = w
  swap; · exact a c
  have hQ := (ptV K w).max
  have ew : (ptk K _ hQ).v = w := HeightOneSpectrum.ext (ptV K w).ov
  have c' : conjPlace K (ptk K _ hQ).v = (ptk K _ hQ).v := by rw [ew, c]
  have := (R (ptk K _ hQ)).inj _ _ _ (gd ρ _) (gd Pi _) (GaloisRepresentationBasics.Z_ext fun t g hg => by
    have hg' : g ∈ Gal K := ((weil.le (ptk K _ hQ)).2 hg).2
    have := (f' τ m' t _ hQ g hg').symm.trans (f τ m t _ hQ g hg')
    rw [Tg_indFin_eq_two_mul_Z C O ρ hQ c' (b.1 hQ).2 t hg', Tg_indFin_eq_two_mul_Z C O Pi hQ c' (b.2 hQ).2 t hg'] at this
    exact mul_left_cancel₀ two_ne_zero (mul_left_cancel₀ (Nat.cast_ne_zero.2 τ.2.1.ne') this))
  exact ew ▸ this
end UnitaryTraceComparison
end
end
section
open scoped Matrix Classical Pointwise NumberField
open CharactersWithLocalConditions AutomorphyLiftingStatement SymmetricPowerDeduction.Loc WeilDeligneTheory NumberField SymmetricPowerDeduction.AutomorphicData Filter AutomorphicRepresentationsGL AutomorphicRepresentationsGL.CM IsDedekindDomain
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryTraceComparison.Arc
variable {K : Fld} [NumberField K] [IsCMField K] {n : ℕ}
theorem central_exponent_zero_of_RACSDC {π : Cusp K (Fin n)} (h : π.IsRegularAlgebraicConjSelfDual) : Cen π.1 0 := by
  obtain ⟨s, hs⟩ := π.2.1
  have h1 : Cen (π.cj (IsCMField.complexConj K).toRingEquiv).1 s := fun φ hφ t g => by
    rw [ArthurClozelStrongLifting.cusp_conj_val] at hφ
    obtain ⟨ψ, hψ, rfl⟩ := hφ
    simp [LinearMap.funLeft_apply, adelicTransport_mul, adelicTransport_adelicScalar, ideleTransport_archIdele, hs ψ hψ]
  have := π.dual.cen_unique (h.2 ▸ h1) (π.cen_dual hs)
  rwa [show s = 0 by linear_combination this / 2] at hs
theorem small_real {E : SymmetricPowerDeduction.TotallyRealSubfield} (hE : AutomorphicRepresentationsGL.Exp) {N : ℕ} (ρ : Cusp E.K (Fin N)) (hN : 0 < N) (u : ρ.Unitary) (φ) :
    ∀ a ∈ ρ.parameterAtEmbedding φ, |a.2.re| < 1 / 2 := fun a ha => by
  have r := E.tr.isReal (InfinitePlace.mk φ)
  rw [Cusp.parameterAtEmbedding, dif_pos r] at ha
  obtain ⟨b, hb, ha⟩ := Multiset.mem_bind.1 ha
  have := (hE E ⟨⟨N, ρ⟩, hN, u⟩ (.inr (InfinitePlace.mk φ))).1 b hb
  obtain ⟨c | c, x⟩ := b
  · rw [Multiset.mem_singleton.1 ha]; simpa using this
  · simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at ha
    rcases ha with rfl | rfl <;> simpa using this
theorem small (X : Ctx) (π : Cusp K (Fin n)) (hN : 0 < n) (u : π.Unitary) (φ) :
    ∀ a ∈ π.parameterAtEmbedding φ, |a.2.re| < 1 / 2 := by
  obtain ⟨E, le, i, -⟩ := exists_plus K
  obtain ⟨s, σ, η, C⟩ := CM.cyc_two X.cyc le i
  have A := X.G.ac _ _ 2 s σ η C Nat.prime_two
  by_cases e : π.cj σ = π
  · obtain ⟨ρ, S⟩ := (A.2.1 n π hN e).1
    rw [S.2.1]
    exact small_real X.G.exp ρ hN (ArthurClozelStrongLifting.unitary_of_isStrongBaseChange X.K X.B X.G.loc.ht X.W hN S u) _
  · obtain ⟨ρ, S, t⟩ := A.2.2 n π hN e
    have p : 0 < n * 2 := by omega
    refine fun a ha => small_real X.G.exp ρ p (unitary_of_isStrongAutomorphicInduction X C p hN S u) (φ.comp (incl C.le)) a ?_
    rw [S.2.1]
    exact Multiset.mem_sum.2 ⟨0, by simp, ha⟩
theorem par_alg {φ : Multiset (ℤ × ℂ)} (hn : Odd n) (hp : pz φ = Finset.univ.val.map fun i => -(((0 : ℤ) : ℂ) + rhoB n i))
    (hq : antiholomorphicExponents φ = Finset.univ.val.map fun i => -(((0 : ℤ) : ℂ) + rhoB n i)) (s : ∀ a ∈ φ, |a.2.re| < 1 / 2) :
    φ = (pz φ).map fun p => (⌊(2 * p).re⌋, 0) := by
  obtain ⟨m, rfl⟩ := hn
  have k : ∀ z ∈ Finset.univ.val.map fun i => -(((0 : ℤ) : ℂ) + rhoB (2 * m + 1) i), ∃ j : ℤ, z = j := fun z hz => by
    obtain ⟨i, -, rfl⟩ := Multiset.mem_map.1 hz
    exact ⟨(i : ℕ) - m, by simp [rhoB]⟩
  rw [pz, Multiset.map_map]
  refine (Multiset.map_id' _).symm.trans (Multiset.map_congr rfl fun a ha => ?_)
  obtain ⟨j, hj⟩ := k _ (Multiset.mem_of_le hp.le (Multiset.mem_map_of_mem _ ha))
  obtain ⟨j', hj'⟩ := k _ (Multiset.mem_of_le hq.le (Multiset.mem_map_of_mem _ ha))
  have e : a.2 = ((j + j' : ℤ) : ℂ) / 2 := by push_cast; linear_combination (hj + hj') / 2
  have b := s a ha
  rw [e, Complex.div_ofNat_re, Complex.intCast_re, abs_div, abs_two, div_lt_div_iff_of_pos_right two_pos] at b
  have z : j + j' = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast b)
  rw [z] at e
  refine Prod.ext ?_ (by simpa using e)
  show a.1 = ⌊(2 * (a.2 + a.1 / 2)).re⌋
  rw [e, show 2 * (((0 : ℤ) : ℂ) / 2 + a.1 / 2) = a.1 by push_cast; ring]; simp
theorem par_eq (X : Ctx) (hN : 0 < n) (hn : Odd n) {π : Cusp K (Fin n)} (h : π.IsRegularAlgebraicConjSelfDual) (h0 : π.Wt 0) (w : CP K) :
    π.parC w = (Finset.univ.val.map fun i => -(((0 : ℤ) : ℂ) + rhoB n i)).map fun p => (⌊(2 * p).re⌋, 0) := by
  obtain ⟨w, hw⟩ := w
  have nr := InfinitePlace.not_isReal_iff_isComplex.2 hw
  have a : ∀ τ, InfinitePlace.mk τ = w → π.inf τ = if τ = w.embedding then pz (π.parC ⟨w, hw⟩) else antiholomorphicExponents (π.parC ⟨w, hw⟩) := by
    rintro τ rfl; rw [Cusp.inf, dif_neg nr]
  have b : ∀ τ, InfinitePlace.mk τ = w → τ = w.embedding → π.parameterAtEmbedding τ = π.parC ⟨w, hw⟩ := by
    rintro τ rfl e; rw [Cusp.parameterAtEmbedding, dif_neg nr, if_pos e]
  have hp := (a _ w.mk_embedding).symm.trans (h0 _).2
  have hq := (a _ ((InfinitePlace.mk_conjugate_eq _).trans w.mk_embedding)).symm.trans (h0 _).2
  rw [if_pos rfl] at hp
  rw [if_neg fun e => nr (InfinitePlace.isReal_iff.2 (ComplexEmbedding.isReal_iff.2 e))] at hq
  have := par_alg hn hp hq (b _ w.mk_embedding rfl ▸ small X π hN (PotentialAutomorphyCyclicTowers.unitary_of_RACSDC h) _)
  exact this.trans (congrArg _ hp)
end UnitaryTraceComparison.Arc
end
end
