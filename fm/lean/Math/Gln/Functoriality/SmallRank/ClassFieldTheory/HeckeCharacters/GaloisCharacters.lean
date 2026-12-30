import Gln.Functoriality.SmallRank.ClassFieldTheory.HeckeCharacters.IdeleNorm
import Gln.Functoriality.SmallRank.GaloisRepresentations.WeilDeligne.InductionMackey
import Gln.Functoriality.SmallRank.GaloisRepresentations.Automorphy.Recognition
open NumberField IsDedekindDomain Matrix Filter Topology
open scoped Classical Pointwise
noncomputable section
namespace AutomorphicRepresentationsGL
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory SymmetricPowerDeduction.Loc
theorem kummerB (H : Subgroup G) (r : Qb) (r0 : r ≠ 0) (h : ∀ g ∈ H, g (r ^ 2) = r ^ 2) :
    ∃ θ : H →* ℂˣ, ∀ g : H, (θ g = 1 ∧ (g : G) r = r) ∨ (θ g = -1 ∧ (g : G) r = -r) := by
  have a : ∀ g : H, (g : G) r = r ∨ (g : G) r = -r := fun g =>
    sq_eq_sq_iff_eq_or_eq_neg.1 (by rw [← map_pow, h g g.2])
  have n : -r ≠ r := fun e => r0 (by linear_combination (-1 / 2 : Qb) * e)
  refine ⟨MonoidHom.mk' (fun g => if (g : G) r = r then 1 else -1) fun g g' => ?_, fun g => ?_⟩
  · rcases a g with e | e <;> rcases a g' with e' | e' <;> simp [e, e', n]
  · rcases a g with e | e <;> simp [e, n]
theorem isCh_resC_of_trivial_on_gal (hW : WeilDeligneTheory.T.Weil) (x : Pt) (χ : Gal x.k →* ℂˣ) (N : Fld) (fd : FiniteDimensional ℚ N)
    (h : ∀ g : Gal x.k, (g : G) ∈ Gal N → χ g = 1) :
    IsCh x.k x.P 1 (restrictConjCharacter x.W 1 (subgroupExtendByZero₃ fun g => (χ g : ℂ))) := by
  have le : x.W ≤ Gal x.k := (hW.le x).2.trans inf_le_right
  refine ⟨(Matrix.scalar (Fin 1)).toMonoidHom.comp ((Units.coeHom ℂ).comp (χ.comp (Subgroup.inclusion le))),
    ⟨N, fd, fun g _ hg => by simp [h (Subgroup.inclusion le g) hg]⟩, ?_⟩
  unfold restrictConjCharacter ch
  congr 1; funext g
  simp only [inv_one, one_mul, mul_one]
  rw [subgroupExtendByZero_of_mem₂ _ (le g.2)]; simp; rfl
theorem conj_ex (k : Fld) (v : InfinitePlace k) : ∃ (c : G) (φ : Qb →+* ℂ), IsConjAt k v c ∧
    (∀ x : k, φ x = v.embedding x) ∧ ∀ z, φ (c z) = starRingEnd ℂ (φ z) := by
  obtain ⟨ψ, h⟩ := exists_ext k v.embedding
  obtain ⟨c, hc⟩ := emb_rel ψ (ComplexEmbedding.conjugate ψ)
  exact ⟨c, ψ, ⟨ψ, (congrArg InfinitePlace.mk (RingHom.ext h)).trans v.mk_embedding, hc⟩, h, hc⟩
theorem conj_ex' (k : Fld) [NumberField k] (w : RP k) : ∃ (c : Gal k) (φ : Qb →+* ℂ), IsConjAt k w.1 c ∧
    (∀ x : k, φ x = reE w x) ∧ ∀ z, φ ((c : G) z) = starRingEnd ℂ (φ z) := by
  obtain ⟨c, φ, h1, h2, h3⟩ := conj_ex k w.1
  have e : ∀ x : k, φ x = reE w x := fun x => (h2 x).trans (InfinitePlace.embedding_of_isReal_apply w.2 x).symm
  exact ⟨⟨c, mem_Gal.2 fun x hx => φ.injective (by rw [h3, e ⟨x, hx⟩, Complex.conj_ofReal])⟩, φ, h1, e, h3⟩
theorem exists_faithful_zmod_character {l : ℕ} [NeZero l] : ∃ e : Multiplicative (ZMod l) →* ℂˣ, ∀ z, e z = 1 ↔ z = 1 :=
  ⟨(ZMod.stdAddChar (N := l)).toMonoidHom.toHomUnits, fun _ => ⟨fun h => ZMod.injective_stdAddChar
    ((congrArg Units.val h).trans (AddChar.map_zero_eq_one _).symm), fun h => h ▸ map_one _⟩⟩
theorem exists_galois_character_prime_order (D : T.DyadicQuadraticCharacter) (K : SymmetricPowerDeduction.TotallyRealSubfield) {l : ℕ} (hl : l.Prime) (h2 : l ≠ 2) :
    ∃ (M : SymmetricPowerDeduction.TotallyRealSubfield) (χ : Gal K.K →* ℂˣ), K.K ≤ M.K ∧ (∀ g, χ g = 1 ↔ (g : G) ∈ Gal M.K) ∧ (∀ g, χ g ^ l = 1) ∧
      ∃ t, χ t ≠ 1 := by
  have : NeZero l := ⟨hl.ne_zero⟩
  have : Fact (1 < l) := ⟨hl.one_lt⟩
  obtain ⟨v₀, hv⟩ : ∃ v₀ : SymmetricPowerDeduction.TotallyRealFieldFinitePlace K, SymmetricPowerDeduction.Dv v₀ 2 := by
    obtain ⟨m, hm, h⟩ := Ideal.exists_le_maximal (Ideal.span {(2 : 𝓞 K.K)}) (by
      rw [Ne, Ideal.span_singleton_eq_top]
      exact fun h => Nat.prime_two.one_lt.ne' (by
        have := (isUnit_map_iff (algebraMap ℤ (𝓞 K.K)) 2).1 (by simpa using h)
        simpa using Int.isUnit_iff_natAbs_eq.1 this))
    exact ⟨⟨m, hm.isPrime, Ring.ne_bot_of_isMaximal_of_not_isField hm (RingOfIntegers.not_isField _)⟩,
      h (Ideal.mem_span_singleton_self _)⟩
  obtain ⟨M, ξ, -, -, t, le, hom, ker, -, -, -, tW, ξt, -⟩ := D K v₀ l hl h2 hv
  have tG : t ∈ Gal K.K := (Subgroup.closure_le (Gal K.K)).2 (fun _ h => h.1) tW
  obtain ⟨e, he⟩ := exists_faithful_zmod_character (l := l)
  let ξ' : Gal K.K →* Multiplicative (ZMod l) := MonoidHom.mk' (fun g => ξ g) fun a b => hom _ a.2 _ b.2
  refine ⟨M, e.comp ξ', le, fun g => (he _).trans (ker g g.2), fun g => ?_, ⟨t, tG⟩, fun h => ?_⟩
  · rw [MonoidHom.comp_apply, ← map_pow, he]
    simpa using pow_card_eq_one (x := ξ' g)
  · exact one_ne_zero (α := ZMod l) (ξt.symm.trans ((he _).1 h))
theorem ker_norm {Γ : Type} [Group Γ] {H N : Subgroup Γ} (χ : H →* ℂˣ) (hχ : ∀ g, χ g = 1 ↔ (g : Γ) ∈ N)
    (le : N ≤ H) : ∀ g ∈ H, ∀ n ∈ N, g * n * g⁻¹ ∈ N := fun g hg n hn =>
  (hχ (⟨g, hg⟩ * ⟨n, le hn⟩ * ⟨g, hg⟩⁻¹)).1 (by
    rw [map_mul, map_mul, (hχ ⟨n, le hn⟩).2 hn, mul_one, ← map_mul, mul_inv_cancel, map_one])
theorem ker_fin {Γ : Type} [Group Γ] {H N : Subgroup Γ} (χ : H →* ℂˣ) (hχ : ∀ g, χ g = 1 ↔ (g : Γ) ∈ N)
    {s Φ φ : Γ} {t : H} (sG : s ∈ H) (pG : Φ ∈ H) (fG : φ ∈ H) (g : χ ⟨Φ, pG⟩ = 1) (i : s * Φ * s⁻¹ * φ ∈ N)
    (h : φ⁻¹ * t ∈ N) : χ t = 1 := by
  have e1 := (hχ (⟨s, sG⟩ * ⟨Φ, pG⟩ * ⟨s, sG⟩⁻¹ * ⟨φ, fG⟩)).2 i
  have e2 := (hχ ((⟨φ, fG⟩ : H)⁻¹ * t)).2 h
  rw [map_mul, map_mul, map_mul, g, mul_one, ← map_mul, mul_inv_cancel, map_one, one_mul] at e1
  rwa [map_mul, map_inv, e1, inv_one, one_mul] at e2
theorem phi_frob (hW : WeilDeligneTheory.T.Weil) (x : Pt) {P : Ideal Zb} {hP : P.IsMaximal}
    {ho : P.under (𝓞 x.k) = x.v.asIdeal} {s φ : G} (sG : s ∈ Gal x.k) (sP : P = s • x.P)
    (fr : IsFrob x.k P φ) : s * Phi x.k x.P * s⁻¹ * φ ∈ LocalInertiaGroup x.k P := by
  let y := WeilDeligneTheory.F.mvP x P hP ho
  have ph := hW.phi x
  have cj := hW.conj x s (s * Phi x.k x.P * s⁻¹) sG
  rw [← sP, show s⁻¹ * (s * Phi x.k x.P * s⁻¹) * s = Phi x.k x.P by group] at cj
  have m1 : s * Phi x.k x.P * s⁻¹ ∈ y.W := cj.1.2 ph.1
  have m2 : φ ∈ y.W := Subgroup.subset_closure fr
  refine (hW.ker y _ (mul_mem m1 m2)).1.1 ?_
  have e : deg y.k y.P (s * Phi x.k x.P * s⁻¹) = -1 := cj.2.trans ph.2.1
  rw [hW.mul y _ m1 _ m2, (hW.ker y _ m2).2.2 fr, e]
  norm_num
theorem frequently_frobenius_character_ne_one (W : WeilGroupTheorems) (k M : Fld) [NumberField k] (fd : FiniteDimensional ℚ M) (le : k ≤ M)
    (χ : Gal k →* ℂˣ) (hχ : ∀ g, χ g = 1 ↔ (g : G) ∈ Gal M) (t) (ht : χ t ≠ 1) :
    ∃ᶠ v in cofinite, ∃ g : Gal k, (g : G) = Phi k (ptV k v).P ∧ χ g ≠ 1 := fun hc => by
  replace hc : {v | ∃ g : Gal k, (g : G) = Phi k (ptV k v).P ∧ χ g ≠ 1}.Finite := hc.subset fun _ => not_not.2
  choose p p1 p2 using fun v => @exists_prime_under (ptV k v).P (ptV k v).max
  have go : GalOver k M := ⟨le, ker_norm χ hχ (gal_anti le)⟩
  obtain ⟨P, hP, o, un, φ, fr, hφ⟩ := W.cheb k M fd go t t.2 ((Set.Finite.toFinset hc).image p) (by
    intro q hq; obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hq; exact p1 v)
  obtain ⟨v, hv⟩ : ∃ v : HeightOneSpectrum (𝓞 k), P.under (𝓞 k) = v.asIdeal := ⟨(ptk k P hP).v, rfl⟩
  have pG : Phi k (ptV k v).P ∈ Gal k := ((W.weil.le (ptV k v)).2 (W.weil.phi _).1).2
  have g : χ ⟨_, pG⟩ = 1 := by
    by_contra c
    refine o _ (Finset.mem_image_of_mem p ((Set.Finite.mem_toFinset hc).2 ⟨_, rfl, c⟩)) ?_
    exact (nat_mem_under k _ _).1 (hv.ge ((ptV k v).ov.le ((nat_mem_under k _ _).2 (p2 v))))
  obtain ⟨s, sG, sP⟩ : ∃ s ∈ Gal k, P = s • (ptV k v).P :=
    ⟨_, W.weil.mv (ptV k v) (ptk k P hP) le_rfl hv⟩
  have i := phi_frob W.weil (ptV k v) (hP := hP) (ho := hv) sG sP fr
  exact ht (ker_fin χ hχ sG pG fr.1 g (un i) hφ)
variable (W : WeilGroupTheorems) (B : Bas) (H : LocalLanglandsGL) (A : T.ArtinFiniteOrderGaloisToHeckeCharacter)
include W B H A
theorem exists_hecke_of_galois_character (k : Fld) [NumberField k] (χ : Gal k →* ℂˣ) (N : Fld) (fd : FiniteDimensional ℚ N)
    (h : ∀ g : Gal k, (g : G) ∈ Gal N → χ g = 1) (r : ℕ) (hr : ∀ g, χ g ^ r = 1) :
    ∃ η : Hecke k, η.cusp.Unitary ∧ (∀ v, DirichletSeriesPositivity.trPow (sat (η.cusp.par (ptV k v))) r = 1) ∧
      (∀ v (g : Gal k), (g : G) = Phi k (ptV k v).P → sat (η.cusp.par (ptV k v)) = {(χ g : ℂ)}) ∧
      ∀ (w : RP k) (c : Gal k), IsConjAt k w.1 c → η.re w (-1) = χ c ∧ ∀ y : ℝˣ, 0 < (y : ℝ) → η.re w y = 1 := by
  obtain ⟨η, -, ⟨s, s0, hs⟩, -, h1, h2⟩ := A.2 k χ N fd h
  have a : ∀ v P hP ho (g : Gal k), (g : G) = Phi k P →
      sat (η.cusp.par ⟨k, inferInstance, v, P, hP, ho⟩) = {(χ g : ℂ)} := fun v P hP ho g e => by
    obtain rfl : v = (ptk k P hP).v := HeightOneSpectrum.ext ho.symm
    refine (congrArg sat ((Hecke.par_cusp B.locF H (ptk k P hP) η).trans (h1 P hP))).trans
      ((satake_characterParam W.weil _ (isCh_resC_of_trivial_on_gal W.weil (ptk k P hP) χ N fd h)).trans ?_)
    rw [restrictConjCharacter_of_mem (W.weil.phi _).1, inv_one, one_mul, mul_one]
    exact congrArg _ (e ▸ subgroupExtendByZero_coe _ g)
  refine ⟨η, η.unitary_iff.2 fun x => (pow_eq_one_iff_of_nonneg (norm_nonneg _) s0.ne').1 (by
    rw [← norm_pow, ← Units.val_pow_eq_pow_val, hs]; simp), fun v => ?_, fun v => a v _ _ _, h2⟩
  refine (congrArg (DirichletSeriesPositivity.trPow · r) (a v _ _ _ ⟨_, ((W.weil.le (ptV k v)).2 (W.weil.phi _).1).2⟩ rfl)).trans ?_
  rw [DirichletSeriesPositivity.trPow, Multiset.map_singleton,
    Multiset.sum_singleton, ← Units.val_pow_eq_pow_val, hr]; rfl
theorem exists_sign (k : Fld) [NumberField k] (j : RP k → Bool) : ∃ η : Hecke k, η.cusp.Unitary ∧
    (∀ v, DirichletSeriesPositivity.trPow (sat (η.cusp.par (ptV k v))) 2 = 1) ∧
    ∀ w, (η.re w (-1) = if j w then -1 else 1) ∧ ∀ y : ℝˣ, 0 < (y : ℝ) → η.re w y = 1 := by
  have o : IsOpen {x : (RP k → ℝ) × (CP k → ℂ) | (∀ w, 0 < x.1 w * if j w then -1 else 1) ∧ ∀ w, x.2 w ≠ 0} := by
    simp only [Set.ofPred_and, Set.ofPred_forall]
    exact (isOpen_iInter_of_finite fun w => isOpen_lt continuous_const (by fun_prop)).inter
      (isOpen_iInter_of_finite fun w => isOpen_ne_fun (by fun_prop) continuous_const)
  obtain ⟨a, ha, ha'⟩ := dense_inf.exists_mem_open o
    ⟨(fun w => if j w then -1 else 1, 1), fun w => by cases hj : j w <;> simp [hj], fun w => one_ne_zero⟩
  have a0 : a ≠ 0 := by
    rintro rfl
    obtain ⟨w⟩ : Nonempty (InfinitePlace k) := inferInstance
    rcases w.isReal_or_isComplex with h | h
    · simpa using ha ⟨w, h⟩
    · simpa using ha' ⟨w, h⟩
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq (a : Qb) two_pos
  have r0 : r ≠ 0 := by rintro rfl; exact a0 (Subtype.ext (by simpa using hr.symm))
  obtain ⟨θ, hθ⟩ := kummerB (Gal k) r r0 fun g hg => by rw [hr]; exact mem_Gal.1 hg _ a.2
  obtain ⟨η, h1, h2, -, h3⟩ := exists_hecke_of_galois_character W B H A k θ _ (fd_adjoin r) (fun g hg => by
    refine ((hθ g).resolve_right fun e => r0 ?_).1
    linear_combination (1 / 2 : Qb) * ((mem_Gal_adjoin.1 hg).symm.trans e.2)) 2 fun g => by
      rcases hθ g with e | e <;> simp [e.1]
  refine ⟨η, h1, h2, fun w => ?_⟩
  obtain ⟨c, φ, c1, c2, c3⟩ := conj_ex' k w
  refine ⟨(h3 w c c1).1.trans ?_, (h3 w c c1).2⟩
  have e : φ r ^ 2 = reE w a := by rw [← map_pow, hr, c2]
  have n := Complex.mul_conj (φ r)
  have p := Complex.normSq_nonneg (φ r)
  have q : 0 < reE w a * if j w then -1 else 1 := ha w
  rw [← c3] at n
  rcases hθ c with ⟨u, s⟩ | ⟨u, s⟩ <;> rw [s] at n <;> rw [u]
  · have : reE w a = Complex.normSq (φ r) := Complex.ofReal_injective (by rw [← e, ← n, sq])
    cases hj : j w
    · rfl
    · simp [hj] at q; linarith
  · have : -reE w a = Complex.normSq (φ r) := Complex.ofReal_injective (by
      rw [Complex.ofReal_neg, ← e, ← n, map_neg]; ring)
    cases hj : j w
    · simp [hj] at q; linarith
    · rfl
theorem exists_odd (D : T.DyadicQuadraticCharacter) (K : SymmetricPowerDeduction.TotallyRealSubfield) {l : ℕ} (hl : l.Prime) (h2 : l ≠ 2) : ∃ η : Hecke K.K,
    η.cusp.Unitary ∧ (∀ v, DirichletSeriesPositivity.trPow (sat (η.cusp.par (pt K v))) l = 1) ∧
    (∀ w, η.re w (-1) = 1 ∧ ∀ y : ℝˣ, 0 < (y : ℝ) → η.re w y = 1) ∧
    ∃ᶠ v in cofinite, DirichletSeriesPositivity.trPow (sat (η.cusp.par (pt K v))) 1 ≠ 1 := by
  obtain ⟨M, χ, le, hχ, hp, t, ht⟩ := exists_galois_character_prime_order D K hl h2
  obtain ⟨η, h1, h3, h4, h5⟩ := exists_hecke_of_galois_character W B H A K.K χ M.K M.fd (fun g => (hχ g).2) l hp
  refine ⟨η, h1, h3, fun w => ?_, (frequently_frobenius_character_ne_one W K.K M.K M.fd le χ hχ t ht).mono fun v ⟨g, e, n⟩ => ?_⟩
  · obtain ⟨c, -, c1, -⟩ := conj_ex' K.K w
    refine ⟨?_, (h5 w c c1).2⟩
    have := hp c
    rwa [← (h5 w c c1).1, ← map_pow, (hl.odd_of_ne_two h2).neg_one_pow] at this
  · rw [h4 v g e, DirichletSeriesPositivity.trPow, Multiset.map_singleton, Multiset.sum_singleton, pow_one]
    exact fun h => n (Units.val_eq_one.1 h)
omit W B H A in
theorem realParam_unitaryCusp (X : GaloisHodgeTateData) {K : SymmetricPowerDeduction.TotallyRealSubfield} (π : UC K.K) (v) :
    SymmetricPowerDeduction.AutomorphicData.reP ((world X).par π) v = π.1.2.parR ⟨v, K.tr.isReal v⟩ := Multiset.map_id' _
theorem heckeF (D : T.DyadicQuadraticCharacter) : T.HeckeF := fun X => by
  refine ⟨fun {F K} h μ r => ?_, fun K => ⟨unitTrivialExponents K.K, fun t _ => have := K.tr; mem_span_unitTrivialExponents t, fun t ht j => ?_⟩,
    fun K j => ?_, fun K l hl h2 => ?_⟩
  · obtain ⟨⟨n, π⟩, p, u⟩ := μ
    obtain rfl : n = 1 := r
    obtain ⟨χ, rfl⟩ := exists_hecke π
    let _ := (incl (k := F.K) (k' := K.K) h).toAlgebra
    refine ⟨⟨⟨1, (χ.nm K.K).cusp⟩, p, (Hecke.unitary_iff _).2 fun x => χ.unitary_iff.1 u _⟩, funext fun w => ?_⟩
    rcases w with w | w
    · exact Hecke.par_nm_of_Ov W B.locF H (liesOver_point_below W.weil h w) χ
    · refine (χ.parR_nm_eq_parR B.locInf ⟨w, K.tr.isReal w⟩ ⟨_, F.tr.isReal _⟩ rfl).trans ?_
      exact (restrictParameter_real (R := rest X) h _ w _).symm
  · have := K.tr
    obtain ⟨χ, u, h⟩ := exists_size ht
    obtain ⟨η, u', -, h'⟩ := exists_sign W B H A K.K fun w => j w.1
    refine ⟨⟨⟨1, (χ.hmul η).cusp⟩, one_pos, (Hecke.unitary_iff _).2 fun x => ?_⟩, rfl, fun v => ?_⟩
    · simp [Hecke.hmul, χ.unitary_iff.1 u, η.unitary_iff.1 u']
    · have e : ∀ w y, (χ.hmul η).re w y = χ.re w y * η.re w y := fun _ _ => rfl
      refine (realParam_unitaryCusp X _ v).trans (Hecke.parR_of B.locInf _ _ _ _ (fun y hy => ?_) ?_)
      · rw [e, (h' _).2 y hy, mul_one, h]
      · rw [e, (h' _).1, show χ.re _ (-1) = 1 from Units.ext (by simp [h]), one_mul]
  · obtain ⟨η, u, h, h'⟩ := exists_sign W B H A K.K fun w => j w.1
    exact ⟨⟨⟨1, η.cusp⟩, one_pos, u⟩, rfl, fun v => (realParam_unitaryCusp X _ v).trans (η.parR_of B.locInf _ _ _
      (fun y hy => by simp [(h' _).2 y hy]) (h' _).1), .of_forall h⟩
  · obtain ⟨η, u, h, h', h''⟩ := exists_odd W B H A D K hl h2
    exact ⟨⟨⟨1, η.cusp⟩, one_pos, u⟩, rfl, fun v => (realParam_unitaryCusp X _ v).trans (η.parR_of B.locInf _ _ _
      (fun y hy => by simp [(h' _).2 y hy]) (h' _).1), .of_forall h, h''⟩
end AutomorphicRepresentationsGL
