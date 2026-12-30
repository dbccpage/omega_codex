import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.Statements.Cocycles

noncomputable section
namespace ProPGrothendieck.VirtuallySolubleAction
open Matrix PowerSeries
open scoped Classical
theorem det_mul_eq_zero_of_cols_mem_span {R J ι : Type} [CommRing R] [Fintype J] [Fintype ι] [DecidableEq ι] (G : ι → J → R) (V : Matrix J (Option ι) R) (L : Matrix (Option ι) J R) (h : ∀ a, (V · a) ∈ Submodule.span R (Set.range G)) : (L * V).det = 0 := by
  choose c k using fun a => (Submodule.mem_span_range_iff_exists_fun R).1 (h a)
  have : V = (of fun j a => Option.elim a 0 (G · j)) * of fun a b => Option.elim a 0 (c b) := Matrix.ext fun j a => by
    simpa [mul_apply, mul_comm] using (congrFun (k a) j).symm
  rw [this, ← Matrix.mul_assoc, det_mul, det_eq_zero_of_row_eq_zero (A := of _) none fun _ => rfl, mul_zero]
theorem isCoprime_add_pow_mul_pow {R : Type} [CommRing R] {x y : R} (c : IsCoprime x y) (n i : ℕ) : IsCoprime (y + x ^ n * x ^ i) (x ^ n * y) := by
  have a := (c.symm.pow_right (n := n)).add_mul_left_left (x ^ i)
  have := ((c.pow_left (m := n)).mul_left (c.pow_left (m := i))).add_mul_left_left 1
  rw [mul_one, add_comm] at this
  exact a.mul_right this
theorem exists_polynomial_fitting_isUnit {C J : Type} [Field C] [Fintype J] (B : Matrix J J C) : ∃ P : Polynomial C, B ^ Fintype.card J * P.aeval B = 0 ∧ ∀ i, IsUnit (P.aeval B + B ^ Fintype.card J * B ^ i) := by
  obtain ⟨m, P, n, e⟩ := WfDvdMonoid.max_power_factor' B.charpoly_monic.ne_zero Polynomial.not_isUnit_X
  obtain ⟨d, l⟩ := Nat.exists_eq_add_of_le' (show m ≤ Fintype.card J by
    have := Polynomial.natDegree_le_of_dvd (Dvd.intro P e.symm) B.charpoly_monic.ne_zero
    rwa [Polynomial.natDegree_X_pow, charpoly_natDegree_eq_dim] at this)
  have z : B ^ Fintype.card J * P.aeval B = 0 := by
    have := B.aeval_self_charpoly
    rw [e, map_mul, Polynomial.aeval_X_pow] at this
    rw [l, pow_add, mul_assoc, this, mul_zero]
  refine ⟨P, z, fun i => ?_⟩
  have c : IsCoprime .X P := Polynomial.irreducible_X.coprime_iff_not_dvd.2 n
  obtain ⟨u, v, w⟩ := isCoprime_add_pow_mul_pow c (Fintype.card J) i
  replace w := congrArg (Polynomial.aeval B) w
  simp only [map_add, map_mul, Polynomial.aeval_X_pow, z, mul_zero, add_zero, map_one] at w
  exact IsUnit.of_mul_eq_one_right _ w
theorem ringHom_comp_mulVec₃ {R S J : Type} [CommRing R] [CommRing S] [Fintype J] (f : R →+* S) (Z : Matrix J J R) (w) : f ∘ (Z *ᵥ w) = Z.map f *ᵥ f ∘ w := funext (f.map_mulVec Z w)
theorem exists_finite_family_span_constantCoeff_mem {C K J ι : Type} [Field C] [CommRing K] [Algebra C K] [Fintype J] [Fintype ι] (π : C⟦X⟧ →ₐ[C] K) {Y : Submodule C (J → C)} (β : Module.Basis ι C Y) {ξ : J → C⟦X⟧} (x : constantCoeff ∘ ξ ∈ Y) (x0 : constantCoeff ∘ ξ ≠ 0)
    {M : Submodule C (J → C⟦X⟧)} (l : ∀ v ∈ Y, ∃ w ∈ M, constantCoeff ∘ w = v) (m : ξ ∈ M) (k : ∀ w ∈ M, constantCoeff ∘ w = 0 → ∃ r : K, π ∘ w = r • π ∘ ξ) :
    ∃ G : ι → J → C⟦X⟧, (∀ i, G i ∈ M ∧ constantCoeff ∘ G i ∈ Y) ∧ ∀ w ∈ M, constantCoeff ∘ w ∈ Y → π ∘ w ∈ Submodule.span K (Set.range fun i => π ∘ G i) := by
  choose G a b using fun i => l _ (β i).2
  let c := (coeff (R := C) 0).compLeft J
  have hc w : c w = constantCoeff ∘ w := funext fun j => by simp [c]
  have s1 (G : ι → J → C⟦X⟧) (b : ∀ i, constantCoeff ∘ G i = β i) (v : Y) : c (β.constr C G v) = v := LinearMap.congr_fun (β.ext (f₁ := c ∘ₗ β.constr C G) (f₂ := Y.subtype) fun i => by simp [hc, b]) v
  have s2 (G : ι → J → C⟦X⟧) (a : ∀ i, G i ∈ M) (v : Y) : β.constr C G v ∈ M := by rw [β.constr_apply_fintype C]; exact sum_mem fun i _ => M.smul_mem _ (a i)
  obtain ⟨φ, h⟩ := Module.Projective.exists_dual_eq_one C (x := (⟨_, x⟩ : Y)) fun e => x0 (congrArg Subtype.val e)
  let σ := β.constr C G + LinearMap.smulRight φ (ξ - β.constr C G ⟨_, x⟩)
  have σ1 v : σ v ∈ M := add_mem (s2 G a v) (M.smul_mem _ (sub_mem m (s2 G a _)))
  have σ2 v : c (σ v) = v := by simp only [σ, LinearMap.add_apply, LinearMap.smulRight_apply, map_add, map_smul, map_sub, s1 G b, hc ξ, sub_self, smul_zero, add_zero]
  have σ3 : σ ⟨_, x⟩ = ξ := by simp only [σ, LinearMap.add_apply, LinearMap.smulRight_apply, h, one_smul, add_sub_cancel]
  have σ4 v : π ∘ σ v ∈ Submodule.span K (Set.range fun i => π ∘ σ (β i)) := by
    show π.toLinearMap.compLeft J (σ v) ∈ _
    rw [← β.sum_repr v, map_sum, map_sum]
    exact sum_mem fun i _ => by rw [map_smul, map_smul]; exact Submodule.smul_of_tower_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  refine ⟨fun i => σ (β i), fun i => ⟨σ1 _, by rw [← hc, σ2]; exact (β i).2⟩, fun w u y => ?_⟩
  obtain ⟨r, e⟩ := k _ (sub_mem u (σ1 ⟨_, y⟩)) (by rw [← hc, map_sub, σ2, hc, sub_self])
  convert add_mem (Submodule.smul_mem _ r (σ4 ⟨_, x⟩)) (σ4 ⟨_, y⟩)
  rw [σ3, ← e]
  exact funext fun j => by simp
theorem twoLinesComparison_holds : TwoLinesComparison := by
  intro C A Γ J _ _ _ _ s e ρ ξ ξ' b Y hs fx b0 ⟨⟨y1, y2⟩, ym⟩ x x0 hM
  by_contra o
  let B := b.sum fun u c => c • ρ u
  have eB : e.mapMatrix B = b.sum fun u c => c • (ρ u).map e := by simp only [B, map_finsuppSum, map_smul]; rfl
  rw [← eB] at y1 ym
  obtain ⟨P, z, un⟩ := exists_polynomial_fitting_isUnit (e.mapMatrix B)
  set N := e.mapMatrix B ^ Fintype.card J with hN
  have cN (Q : Polynomial C) : Q.aeval (e.mapMatrix B) * N = N * Q.aeval (e.mapMatrix B) := by rw [hN, ← Polynomial.aeval_X_pow (R := C), ← map_mul, mul_comm, map_mul]
  let ι := (Algebra.ofId C A).mapMatrix (m := J)
  have eι Z : e.mapMatrix (ι Z) = Z := Matrix.ext fun i j => e.commutes _
  let T := (P.aeval B + ι N).adjugate * ι N
  let β := Module.finBasis C Y
  have se i (Z : Matrix J J A) : (Z.map (s i)).map constantCoeff = e.mapMatrix Z := Matrix.ext fun _ _ => (hs i).2.1 _
  have Bx : B.map (s 0) *ᵥ ξ' 0 = 0 := by
    have : B *ᵥ ξ = 0 := by simp only [B, Finsupp.sum, sum_mulVec, smul_mulVec, fx, ← Finset.sum_smul]; rw [show ∑ u ∈ b.support, b u = 0 from b0, zero_smul]
    have h := ringHom_comp_mulVec₃ (s 0 : A →+* C⟦X⟧) B ξ
    rw [this, RingHom.coe_coe, (hs 0).2.2, mulVec_smul] at h
    exact (smul_eq_zero.1 (h.symm.trans (funext fun _ => map_zero _))).resolve_left X_ne_zero
  let π k := Ideal.Quotient.mkₐ C (Ideal.span {(X : C⟦X⟧) ^ k})
  have : ∀ k : ℕ, ∃ G : Fin (Module.finrank C Y) → _, ∀ S, S = Submodule.span (C⟦X⟧ ⧸ Ideal.span {(X : C⟦X⟧) ^ k}) (Set.range G) → π k ∘ s 0 ∘ ξ ∈ S ∧ (∀ v, (T.map (s 0)).map (π k) *ᵥ v ∈ S) ∧ ∀ u, ∀ v ∈ S, ((ρ u).map (s 0)).map (π k) *ᵥ v ∈ S := fun k => by
    obtain ⟨M, l, m, h⟩ := hM k
    have h' w (u : w ∈ M) (z : constantCoeff ∘ w = 0) : ∃ r : C⟦X⟧ ⧸ Ideal.span {(X : C⟦X⟧) ^ k}, π k ∘ w = r • π k ∘ ξ' 0 := ((h w u).2 z).elim fun r d => ⟨π k r, funext fun j => Ideal.Quotient.eq.2 (Ideal.mem_span_singleton.2 (d j))⟩
    obtain ⟨G, g, sp⟩ := exists_finite_family_span_constantCoeff_mem (π k) β x x0 l m h'
    refine ⟨fun i => π k ∘ G i, ?_⟩
    rintro _ rfl
    refine ⟨?_, fun v => ?_, fun u v m => (Submodule.map_span_le (mulVecLin _) _ _).2 ?_ (Submodule.mem_map_of_mem m)⟩
    · rw [(hs 0).2.2]
      exact Submodule.smul_mem _ (π k X) (sp _ m x)
    · have mB w (u : w ∈ M) : B.map (s 0) *ᵥ w ∈ M := by
        rw [show B.map (s 0) = b.sum fun u c => c • (ρ u).map (s 0) by rw [← AlgHom.mapMatrix_apply]; simp only [B, map_finsuppSum, map_smul]; rfl, Finsupp.sum, sum_mulVec]
        exact sum_mem fun a _ => by rw [smul_mulVec]; exact M.smul_mem _ ((h w u).1 a)
      have mD (Q : Polynomial C) : ∀ w ∈ M, (Q.aeval B).map (s 0) *ᵥ w ∈ M := by
        rw [← AlgHom.mapMatrix_apply, ← Polynomial.aeval_algHom_apply]
        induction Q using Polynomial.induction_on with
        | C a => exact fun w u => by simpa [Algebra.algebraMap_eq_smul_one, smul_mulVec] using M.smul_mem a u
        | add f g a c => exact fun w u => by rw [map_add, add_mulVec]; exact add_mem (a w u) (c w u)
        | monomial n a c => exact fun w u => by rw [pow_succ, ← mul_assoc, map_mul, Polynomial.aeval_X, ← mulVec_mulVec]; exact c _ (mB w u)
      choose w wm wc using fun j => l _ (y1 ⟨Pi.single j 1, rfl⟩)
      let f := (π k).mapMatrix (m := J)
      let f' := f.comp (s 0).mapMatrix
      let W := B.map (s 0) * (of w)ᵀ
      have W1 : f' (P.aeval B) * f W = 0 := by
        have : P.aeval B * B = B * P.aeval B := by simpa using congrArg (Polynomial.aeval B) (mul_comm P .X)
        rw [map_mul, ← mul_assoc, show f (B.map (s 0)) = f' B from rfl, ← map_mul, this, map_mul, mul_assoc]
        refine Matrix.ext_col fun j => ?_
        obtain ⟨r, a⟩ := h' _ (mD P _ (wm j)) (by rw [ringHom_comp_mulVec₃, se, wc, ← Polynomial.aeval_algHom_apply, mulVecLin_apply, mulVec_mulVec, cN, z, zero_mulVec])
        have a1 := ringHom_comp_mulVec₃ (π k).toRingHom ((P.aeval B).map (s 0)) (w j)
        have a2 := ringHom_comp_mulVec₃ (π k).toRingHom (B.map (s 0)) (ξ' 0)
        rw [Bx] at a2
        show f' B *ᵥ (f' (P.aeval B) *ᵥ π k ∘ w j) = 0
        rw [show f' (P.aeval B) *ᵥ π k ∘ w j = _ from a1.symm.trans a, mulVec_smul, show f' B *ᵥ π k ∘ ξ' 0 = 0 from a2.symm, smul_zero]
      have W2 : IsUnit ((s 0).mapMatrix (ι (P.aeval (e.mapMatrix B))) + W) := by
        rw [isUnit_iff_isUnit_det, isUnit_iff_constantCoeff, RingHom.map_det, ← isUnit_iff_isUnit_det, map_add, map_mul]
        convert un 1 using 2
        · exact (se 0 _).trans (eι _)
        · rw [pow_one, ← pow_succ, pow_succ']
          exact congrArg₂ _ (se 0 _) (Matrix.ext fun i j => by simpa [hN] using congrFun (wc j) i)
      obtain ⟨v, rfl⟩ := mulVec_surjective_iff_isUnit.2 (W2.map f) v
      have : f' T * (f' (ι (P.aeval (e.mapMatrix B))) + f W) = (f' (P.aeval B + ι N)).det • f W := by
        rw [mul_add, ← map_mul, mul_assoc, ← map_mul ι, z, map_zero, mul_zero, map_zero, zero_add, map_mul, mul_assoc, ← zero_add (f' (ι N) * _), ← W1, ← add_mul, ← map_add, ← mul_assoc,
          show f' (adjugate _) = (f' _).adjugate from ((π k).comp (s 0)).map_adjugate _, adjugate_mul, smul_mul_assoc, one_mul]
      rw [mulVec_mulVec, map_add]
      refine (congrArg (· *ᵥ v) this).symm.subst (motive := (· ∈ _)) ?_
      rw [smul_mulVec, mulVec_eq_sum]
      refine Submodule.smul_mem _ _ (sum_mem fun j _ => ?_)
      rw [op_smul_eq_smul]
      refine Submodule.smul_mem _ _ (sp (B.map (s 0) *ᵥ w j) (mB _ (wm j)) (y1 ⟨e.mapMatrix B *ᵥ Pi.single j 1, ?_⟩))
      rw [ringHom_comp_mulVec₃, se, wc, mulVecLin_apply, mulVecLin_apply, mulVec_mulVec, mulVec_mulVec, ← pow_succ, pow_succ']
    · rintro _ ⟨i, rfl⟩
      exact (ringHom_comp_mulVec₃ (π k).toRingHom _ (G i)).subst (motive := (· ∈ _)) <| sp _ ((h _ (g i).1).1 u) (by rw [ringHom_comp_mulVec₃, se]; exact y2 u _ (g i).2)
  choose G hG using this
  replace hG := fun k => hG k _ rfl
  let L : Submodule C (J → A) := ⨅ k, ((Submodule.span (C⟦X⟧ ⧸ Ideal.span {(X : C⟦X⟧) ^ k}) (Set.range (G k))).restrictScalars C).comap (((π k).comp (s 0)).toLinearMap.compLeft J)
  have hL y : y ∈ L ↔ ∀ k, ((π k).comp (s 0) : A →+* _) ∘ y ∈ Submodule.span (C⟦X⟧ ⧸ Ideal.span {(X : C⟦X⟧) ^ k}) (Set.range (G k)) := Submodule.mem_iInf _
  have yl : Y ≤ L.map (e.toLinearMap.compLeft J) := ym ⟨by
    rintro _ ⟨v, rfl⟩
    have u := un 0
    rw [pow_zero, mul_one] at u
    set U := P.aeval (e.mapMatrix B) + N with hU
    refine ⟨T *ᵥ (algebraMap C A ∘ (U.det⁻¹ • U *ᵥ v)), (hL _).2 fun k => by rw [ringHom_comp_mulVec₃]; exact (hG k).2.1 _, (ringHom_comp_mulVec₃ (e : A →+* C) _ _).trans ?_⟩
    rw [show (e : A →+* C) ∘ algebraMap C A ∘ _ = _ from funext fun j => e.commutes _, show T.map (e : A →+* C) = U.adjugate * N by
      show e.mapMatrix T = _
      rw [map_mul, e.map_adjugate, map_add, eι, ← Polynomial.aeval_algHom_apply]]
    show _ *ᵥ (U.det⁻¹ • U *ᵥ v) = N *ᵥ v
    rw [mulVec_smul, mulVec_mulVec, mul_assoc, show N * U = U * N by rw [hU, mul_add, add_mul, cN], ← mul_assoc, adjugate_mul, smul_mul_assoc, one_mul, smul_mulVec, inv_smul_smul₀ ((isUnit_iff_isUnit_det _).1 u).ne_zero], by
    rintro u _ ⟨y, m, rfl⟩
    exact ⟨ρ u *ᵥ y, (hL _).2 fun k => by rw [ringHom_comp_mulVec₃]; exact (hG k).2.2 u _ ((hL _).1 m k), ringHom_comp_mulVec₃ (e : A →+* C) _ _⟩⟩
  choose y ym ye using fun i => yl (β i).2
  let V : Matrix J (Option _) A := of fun j a => a.elim (ξ j) (y · j)
  let V' : Matrix J (Option _) C⟦X⟧ := of fun j a => a.elim (ξ' 1 j) (s 1 <| y · j)
  obtain ⟨g, hg⟩ := (toLin' (V'.map constantCoeff)).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 (mulVec_injective_iff.2 (linearIndependent_option.2 (by
    rw [show (V'.map constantCoeff).col ∘ some = Y.subtype ∘ β from funext fun i => funext fun j => ((hs 1).2.1 _).trans (congrFun (ye i) j)]
    exact ⟨β.linearIndependent.map' _ Y.ker_subtype, fun m => o (Submodule.span_le.2 (Set.range_subset_iff.2 fun i => (β i).2) m)⟩))))
  replace hg := congrArg LinearMap.toMatrix' hg
  rw [LinearMap.toMatrix'_comp, LinearMap.toMatrix'_toLin', LinearMap.toMatrix'_id] at hg
  have d0 : ((LinearMap.toMatrix' g).map (algebraMap C A) * V).det = 0 := (hs 0).1 (PowerSeries.ext fun k => by
    rw [map_zero, map_zero]
    refine X_pow_dvd_iff.1 (Ideal.mem_span_singleton.1 (Ideal.Quotient.eq_zero_iff_mem.1 ?_)) k k.lt_succ_self
    show ((π (k + 1)).comp (s 0) : A →+* C⟦X⟧ ⧸ Ideal.span {(X : C⟦X⟧) ^ (k + 1)}) _ = 0
    rw [RingHom.map_det, RingHom.mapMatrix_apply, Matrix.map_mul]
    refine det_mul_eq_zero_of_cols_mem_span (G _) _ _ fun a => ?_
    cases a
    exacts [(hG _).1, (hL _).1 (ym _) _])
  have := RingHom.map_det (s 1 : A →+* C⟦X⟧) ((LinearMap.toMatrix' g).map (algebraMap C A) * V)
  rw [d0, map_zero, RingHom.mapMatrix_apply, Matrix.map_mul, show V.map (s 1 : A →+* C⟦X⟧) = V' * diagonal (α := C⟦X⟧) fun a : Option (Fin (Module.finrank C Y)) => a.elim X 1 from Matrix.ext fun j a => by
    rw [mul_diagonal]
    cases a
    exacts [(congrFun (hs 1).2.2 j).trans (mul_comm _ _), (mul_one _).symm], ← Matrix.mul_assoc, det_mul] at this
  refine mul_ne_zero (fun z => ?_) (by simp [X_ne_zero]) this.symm
  have := congrArg constantCoeff z
  rw [RingHom.map_det, RingHom.mapMatrix_apply, Matrix.map_mul, show Matrix.map (((LinearMap.toMatrix' g).map (algebraMap C A)).map (s 1 : A →+* C⟦X⟧)) constantCoeff = LinearMap.toMatrix' g from Matrix.ext fun _ _ => ((hs 1).2.1 _).trans (e.commutes _), hg] at this
  simp at this
end ProPGrothendieck.VirtuallySolubleAction
