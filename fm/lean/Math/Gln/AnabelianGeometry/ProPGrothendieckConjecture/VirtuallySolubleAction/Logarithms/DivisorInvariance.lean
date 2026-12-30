import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.Logarithms.MatrixPowerTangent

noncomputable section
namespace ProPGrothendieck.VirtuallySolubleAction
open MvPowerSeries ProPGrothendieck.IR Filter Topology Multiplicative IsLocalRing Matrix
open scoped MvPowerSeries.WithPiTopology Classical
section
variable {p : ℕ} [hp : Fact p.Prime] {I : Type} [Fintype I]
theorem tendsto_norm_pow_prime_pow_sub_one₂ {κ : ℤ_[p] → ℂ_[p]} (c : Continuous κ) {x : ℂ_[p]} (h : ∀ n : ℕ, κ n = x ^ n) : Tendsto (fun k => ‖x ^ p ^ k - 1‖) atTop (𝓝 0) := by
  have := (c.tendsto 0).comp (tendsto_pow_atTop_nhds_zero_of_norm_lt_one (x := (p : ℤ_[p])) (PadicInt.mem_nonunits.1 PadicInt.irreducible_p.not_isUnit))
  rw [← Nat.cast_zero, h, pow_zero] at this
  exact tendsto_iff_norm_sub_tendsto_zero.1 (this.congr fun k => by rw [← h, Nat.cast_pow]; rfl)
theorem exists_translated_point_eq_zero {f : dvL p I} (pf : Prime f) {a} (d : f ∣ dvD f a) {e : dvL p I →+* ℂ_[p]} (c : Continuous e) (z : e f = 0) {κ : Multiplicative ℤ_[p] →* ℂ_[p]} (cκ : Continuous κ) :
    ∃ e' : dvL p I →+* ℂ_[p], Continuous e' ∧ (∀ i, 1 + e' (X i) = (1 + e (X i)) * κ (ofAdd (a i))) ∧ e' f = 0 := by
  have h (n : ℕ) : κ (ofAdd (n : ℤ_[p])) = κ (ofAdd 1) ^ n := by rw [← map_pow, ← ofAdd_nsmul, nsmul_one]
  obtain ⟨k, l⟩ := ((tendsto_norm_pow_prime_pow_sub_one₂ (cκ.comp continuous_ofAdd) h).eventually_lt_const one_pos).exists
  obtain ⟨E, cE, u, v⟩ := exists_continuous_powerSeries_ringHom_X_eq c (HyperbolicCurves.norm_sub_one_lt_one_of_pow_prime_pow₃ l)
  obtain ⟨τ, T⟩ := exists_isTranslationAlong a
  have w : E ∘ dvB I = κ ∘ ofAdd := PadicInt.denseRange_natCast.equalizer (cE.comp continuous_binomialSeries₂) (cκ.comp continuous_ofAdd) (funext fun n => by simp [binomialSeries_natCast, h, v])
  refine ⟨E.comp τ, cE.comp T.1, fun i => ?_, by simpa [u, z] using map_dvd E (C_dvd_translation_of_dvd_directionalDeriv T pf z d)⟩
  have := congrArg E (T.2.2 i)
  rw [map_mul, u, show E (dvB I _) = _ from congrFun w _] at this
  simpa using this
theorem mem_finiteOrderCharacters_of_pow_eq_one {V : Type} [Group V] [TopologicalSpace V] {ψ : V →* ℂ_[p]} (c : Continuous ψ) {n : ℕ} (n0 : 0 < n) (h : ∀ t, ψ t ^ n = 1) : ψ ∈ FiniteOrderCharacters₂ p V := by
  refine (IsLocallyConstant.iff_eventually_eq _).2 fun x => ?_
  filter_upwards [(c.tendsto x).eventually (((Polynomial.nthRootsFinset n (1 : ℂ_[p])).erase (ψ x)).finite_toSet.isClosed.isOpen_compl.mem_nhds (by simp))] with y m
  simpa [Polynomial.mem_nthRootsFinset n0, h] using m
end
theorem stableDivisorDichotomy_of_finiteOrderZerosOnWalls (mk : FiniteOrderZerosOnWalls) : StableDivisorDichotomy := by
  intro p hp I _ f g Z pf cg hZ st
  refine or_iff_not_imp_left.2 fun nw s cs hs ψ₀ m₀ => ?_
  obtain ⟨-, e₀, c₀, -, z₀⟩ := (hZ _).1 m₀
  have nd (a : ℤ_[p]) (a0 : a ≠ 0) {v} (d : f ∣ dvD f (a • v)) : f ∣ dvD f v := by
    rw [map_smul, smul_eq_C_mul] at d
    exact (pf.dvd_or_dvd d).resolve_left fun w => a0 (padicInt_to_padicComplex_injective (by simpa [z₀, continuous_ringHom_apply_C c₀] using map_dvd e₀ w))
  obtain ⟨m, hm⟩ := exists_direction_map_residue_ne_zero (f := f) fun ⟨q, e⟩ => (pf.irreducible.isUnit_or_isUnit e).elim (fun u => PadicInt.irreducible_p.not_isUnit (by simpa using u.map constantCoeff))
    fun u => (u.map e₀).ne_zero (by simpa [e, hp.out.ne_zero] using z₀)
  obtain ⟨χ, cχ, hχ⟩ := exists_character_single_eq_one_add_X (p := p) (I := I)
  let G : Matrix I I ℤ_[p] := .of fun i j => (g (ofAdd (Pi.single j 1))).toAdd i
  have hG t : g (ofAdd t) = ofAdd (G *ᵥ t) := DFunLike.congr_fun (padicInt_pi_monoidHom_ext_of_continuous (ψ := g.toMonoidHom) (ψ' := G.mulVecLin.toAddMonoidHom.toMultiplicative) cg G.mulVecLin.continuous_on_pi fun i =>
    (mulVec_single_one G i).symm) (ofAdd t)
  have hG' n t : g^[n] (ofAdd t) = ofAdd (G ^ n *ᵥ t) := by
    induction n with
    | zero => simp
    | succ n b => rw [Function.iterate_succ_apply', b, hG, mulVec_mulVec, pow_succ']
  have st' n : ∀ ψ ∈ Z, ∃ ψ' ∈ Z, ∀ t, ψ' t = ψ (g^[n] t) := fun ψ w => by
    induction n with
    | zero => exact ⟨ψ, w, fun _ => rfl⟩
    | succ n b => exact b.elim fun ψ' b => ⟨_, st ψ' b.1, fun t => b.2 _⟩
  obtain ⟨N, N0, A, φ, B, kA, tφ, tB, hB⟩ := exists_tangent_matrix_powers (G := G) (mulVec_surjective_iff_isUnit.1 fun t => ⟨(g.symm (ofAdd t)).toAdd, (hG _).symm.trans (g.apply_symm_apply _)⟩)
  obtain ⟨d, d0⟩ := not_forall.1 (mt MvPowerSeries.ext pf.ne_zero)
  obtain ⟨S, S1, hS⟩ := mk p I Unit (fun _ => f) (fun _ => 1) d (by rw [Fintype.sum_unique, one_mul]; exact (map_ne_zero_iff _ padicInt_to_padicComplex_injective).2 d0)
  have key a τ (T : isTranslationAlong a τ) (h : (τ f).map (residue _) ≠ 0) : f ∣ dvD f (a ᵥ* A) := by
    obtain ⟨n, k⟩ := dvd_pow_of_zeros_over_finite_order_points (B := τ (dvD f (a ᵥ* A) * ∏ y ∈ S, (χ y - 1))) h fun E cE ⟨cv, n, tv⟩ z => by
      set v := E.comp PowerSeries.C
      let e := E.comp τ
      have ce : Continuous e := cE.comp T.1
      let ψ := e.toMonoidHom.comp χ
      have h1 i : 1 + e (X i) = ψ (ofAdd (Pi.single i 1)) := by simp [ψ, hχ]
      have cκ := cE.comp continuous_binomialSeries₂
      have hκ (n : ℕ) : E (dvB I n) = (1 + E PowerSeries.X) ^ n := by simp [binomialSeries_natCast]
      have h2 t : ψ (ofAdd t) = v (χ (ofAdd t)) * E (dvB I (a ⬝ᵥ t)) := DFunLike.congr_fun (padicInt_pi_monoidHom_ext_of_continuous (ψ' := v.toMonoidHom.comp χ * ⟨⟨fun t => E (dvB I (a ⬝ᵥ t.toAdd)), by simp [dvB]⟩, fun x y => by simp [dvB, PowerSeries.binomialSeries_add]⟩)
        (ce.comp cχ) ((cv.comp cχ).mul (cκ.comp (continuous_const.dotProduct continuous_toAdd))) fun i => by
          show E (τ (χ _)) = E (PowerSeries.C (χ _)) * E (dvB I (a ⬝ᵥ Pi.single i 1))
          rw [hχ, T.2.2, map_mul, dotProduct_single_one]) (ofAdd t)
      have h3 k (l : n ≤ k) t : v (χ t) ^ p ^ k = 1 := by
        obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le l
        rw [pow_add, pow_mul, show v (χ t) ^ p ^ n = 1 from DFunLike.congr_fun (padicInt_pi_monoidHom_ext_of_continuous (ψ := v.toMonoidHom.comp χ ^ p ^ n) (ψ' := 1) ((cv.comp cχ).pow _) continuous_const fun i => by simpa [hχ] using tv i) t, one_pow]
      show e _ = 0
      rw [map_mul, map_prod, mul_eq_zero]
      by_cases o : ∃ k, (1 + E PowerSeries.X) ^ p ^ k = 1
      · obtain ⟨k, o⟩ := o
        have w : (fun a => E (dvB I a) ^ p ^ k) = fun _ => 1 := PadicInt.denseRange_natCast.equalizer (cκ.pow _) continuous_const (funext fun n => by simp only [Function.comp, hκ]; rw [pow_right_comm, o, one_pow])
        refine .inr (by_contra fun u => hS ψ (mem_finiteOrderCharacters_of_pow_eq_one (ce.comp cχ) (pow_pos hp.out.pos (k + n)) fun t => ?_) (by simp) (fun y j w => u (Finset.prod_eq_zero j ?_)) e ce h1 (by rwa [Fintype.sum_unique, one_mul]))
        · rw [← ofAdd_toAdd t, h2, mul_pow, h3 _ (by omega), pow_add, pow_mul, show E (dvB I _) ^ p ^ k = 1 from congrFun w _, one_pow, one_mul]
        · rw [map_sub, map_one]; exact sub_eq_zero.2 w
      · have t := (tendsto_norm_pow_prime_pow_sub_one₂ cκ hκ).comp tφ
        refine .inl (norm_le_zero_iff.1 (le_of_tendsto_of_tendsto (((ce.comp (?_ : Continuous fun B => dvD f (a ᵥ* B))).norm.tendsto A).comp tB) t ?_))
        · simp only [directionalDeriv_eq_sum_onePlusXMulPderiv]
          exact continuous_finsetSum _ fun i _ => (WithPiTopology.continuous_C.comp ((continuous_apply i).comp (continuous_const.matrix_vecMul continuous_id))).mul continuous_const
        filter_upwards [t.eventually_lt_const one_pos, tφ.eventually_ge_atTop n] with k l l'
        obtain ⟨j, b⟩ := hB k
        obtain ⟨ψ', u, w⟩ := st' j ψ ((hZ _).2 ⟨ce.comp cχ, e, ce, h1, z⟩)
        obtain ⟨-, e', c', h', z'⟩ := (hZ _).1 u
        refine norm_directionalDeriv_le_of_translate_zero (κ := fun a => E (dvB I a) ^ p ^ φ k) (ε := (1 + E PowerSeries.X) ^ p ^ φ k - 1) ce c' z z' (cκ.pow (p ^ φ k)) (fun n => by simp only [hκ]; rw [add_sub_cancel, pow_right_comm]) l (fun y => o ⟨_, sub_eq_zero.1 y⟩) fun i => ?_
        rw [map_add, map_one, h', w, hG', b, add_mulVec, one_mulVec, smul_mulVec, ofAdd_add, ofAdd_nsmul, map_mul, map_pow, ← h1, h2, mul_pow, h3 _ l', one_mul, dotProduct_mulVec, dotProduct_single_one, map_add, map_one]
    have := map_dvd PowerSeries.constantCoeff k
    rw [map_pow, constantCoeff_translation T, constantCoeff_translation T] at this
    refine (pf.dvd_or_dvd (pf.dvd_of_dvd_pow this)).resolve_right fun w => ?_
    obtain ⟨y, j, w⟩ := pf.exists_mem_finset_dvd w
    refine nw ⟨y, S1 y j, fun ψ u => ?_⟩
    obtain ⟨cψ, e, c, h, z⟩ := (hZ _).1 u
    rw [← padicInt_pi_monoidHom_ext_of_continuous (ψ := e.toMonoidHom.comp χ) (c.comp cχ) cψ fun i => by simpa [hχ] using h i]
    simpa [z, sub_eq_zero] using map_dvd e w
  have k1 y (y0 : ∀ i, (y i : ZMod p) ≠ 0) := (exists_isTranslationAlong _).elim fun τ T => key _ τ T (hm y y0 τ T)
  have k2 l : f ∣ dvD f (l ᵥ* A) := by
    rw [pi_eq_sum_univ' l, sum_vecMul, map_sum]
    refine Finset.dvd_sum fun j _ => ?_
    rw [smul_vecMul, map_smul, smul_eq_C_mul]
    refine (nd (p ^ (m j + 1)) (pow_ne_zero _ (NeZero.ne _)) ?_).mul_left _
    convert (k1 (fun i => 1 + if i = j then p else 0) fun i => by split_ifs <;> simp).sub (k1 1 (by simp)) using 1
    rw [← map_sub, ← sub_vecMul, ← smul_vecMul]
    congr 2
    funext i
    by_cases e : i = j <;> simp [e, mul_add, pow_succ]
  obtain ⟨r, F⟩ := (LinearMap.range A.mulVecLin).smithNormalForm (Pi.basisFun ℤ_[p] I)
  let ξ k := (F.bN.coord k).comp A.mulVecLin.rangeRestrict
  choose t ht using fun k => (F.bN k).2
  have e : s = ∏ k, s.comp ((ξ k).smulRight (t k)).toAddMonoidHom.toMultiplicative := MonoidHom.ext fun x => by
    have := hs (ofAdd (x.toAdd - ∑ k, ξ k x.toAdd • t k)) N N0 (by
      rw [hG', kA]
      have := congrArg Subtype.val (F.bN.sum_repr (A.mulVecLin.rangeRestrict x.toAdd))
      rw [← mulVecLin_apply, map_sub, map_sum, sub_eq_zero]
      rw [Submodule.coe_sum] at this
      simp only [map_smul, ht]
      exact this.symm)
    rw [MonoidHom.finsetProd_apply]
    conv_lhs => rw [← ofAdd_toAdd x, ← sub_add_cancel x.toAdd (∑ k, ξ k x.toAdd • t k), ofAdd_add, map_mul, this, one_mul, ofAdd_sum, map_prod]
    rfl
  rw [e]
  refine Finset.prod_induction _ (fun s => ∀ ψ ∈ Z, ψ * s ∈ Z) (fun a b u v ψ w => mul_assoc ψ a b ▸ v _ (u ψ w)) (by simp) (fun k _ ψ u => ?_) ψ₀ m₀
  obtain ⟨cψ, e, c, h, z⟩ := (hZ _).1 u
  obtain ⟨e', c', h', z'⟩ := exists_translated_point_eq_zero pf (a := fun i => ξ k (Pi.single i 1)) (nd (F.a k) (fun o => F.bN.ne_zero k (Subtype.ext (by simp [F.snf, o]))) (by
    convert k2 fun j => F.bM.repr (Pi.single j 1) (F.f k)
    funext i
    have := F.repr_apply_embedding_eq_repr_smul (A.mulVecLin.rangeRestrict (Pi.single i 1)) (i := k)
    rw [map_smul] at this
    refine this.symm.trans ?_
    rw [pi_eq_sum_univ' (Subtype.val _)]
    simp [vecMul, dotProduct, mul_comm, -smul_single])) c z (κ := s.comp (LinearMap.toSpanSingleton _ _ (t k)).toAddMonoidHom.toMultiplicative) (cs.comp (continuous_ofAdd.comp (continuous_toAdd.smul (continuous_const (y := t k)))))
  exact (hZ _).2 ⟨cψ.mul (cs.comp ((ξ k).smulRight (t k)).continuous_on_pi), e', c', fun i => by rw [h', h]; rfl, z'⟩
end ProPGrothendieck.VirtuallySolubleAction
