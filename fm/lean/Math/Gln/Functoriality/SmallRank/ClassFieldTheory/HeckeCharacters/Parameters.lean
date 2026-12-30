import Gln.Functoriality.SmallRank.AutomorphicForms.LocalComponents.Conjugation
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspidalBasics.CentralCharacter
import Gln.Functoriality.SmallRank.AutomorphicForms.Definitions.HypothesisBundles
import Gln.Functoriality.SmallRank.GaloisRepresentations.WeilDeligne.PrimitiveTraces
section
open NumberField IsDedekindDomain Matrix Filter Topology
open scoped Classical
noncomputable section
namespace AutomorphicRepresentationsGL
open AdelicSymplecticBasics (Pl Fv toV)
open WeilDeligneTheory SymmetricPowerDeduction.Loc
section gen
variable {K : Type} [Field K] [NumberField K]
def Hecke.hmul (χ η : Hecke K) : Hecke K :=
  ⟨χ.χ * η.χ, χ.cont.mul η.cont, fun a => by simp [χ.triv, η.triv]⟩
def Hecke.co (ω : Hecke K) (w : CP K) : ℂˣ →* ℂˣ :=
  ω.χ.comp ((MonoidHom.inl _ _).comp ((MonoidHom.inr _ _).comp (MonoidHom.mulSingle (fun _ => ℂˣ) w)))
theorem Hecke.re_cont (ω : Hecke K) (w) : Continuous (ω.re w) :=
  ω.cont.comp (f := fun y : ℝˣ => ((Pi.mulSingle (M := fun _ => ℝˣ) w y, 1), 1)) ((Continuous.prodMk (continuous_pi fun w' => by
    by_cases e : w' = w
    · subst e; simpa using continuous_id'
    · simpa [e] using continuous_const) continuous_const).prodMk continuous_const)
theorem Hecke.loc_cont (ω : Hecke K) (v) : Continuous (ω.loc v) := by
  rw [ω.loc_eq]; exact ω.cont.comp (continuous_localIdeleInclusion v)
theorem Hecke.loc_apply (ω : Hecke K) (v x) : ω.loc v x = ω.χ (localIdeleEmbedding₂ v x) := by rw [ω.loc_eq]; rfl
theorem Hecke.cusp_tw (χ η : Hecke K) : χ.cusp.tw η = (χ.hmul η).cusp := Subtype.ext (by
  rw [Cusp.tw_val]
  show Submodule.map _ (Submodule.span _ _) = Submodule.span _ _
  rw [Submodule.map_span, Set.image_singleton]
  congr 2; funext g; simp [mulFn, Hecke.hmul, mul_comm])
theorem Hecke.one_cusp_twist (χ : Hecke K) : (Hecke.one K).cusp.tw χ = χ.cusp := by
  rw [Hecke.cusp_tw]; congr 1; exact Hecke.ext' fun x => by simp [Hecke.hmul, Hecke.one]
theorem Hecke.isChar (χ : Hecke K) : χ.cusp.IsChar χ := rfl
theorem exists_hecke (π : Cusp K (Fin 1)) : ∃ χ : Hecke K, π = χ.cusp :=
  (gl1.2 K π).exists.imp fun _ h => Subtype.ext h
theorem Hecke.hecke_cusp_injective {χ η : Hecke K} (h : χ.cusp = η.cusp) : χ = η :=
  (gl1.2 K χ.cusp).unique χ.isChar (h ▸ η.isChar)
theorem Hecke.unitary_iff (χ : Hecke K) : χ.cusp.Unitary ↔ ∀ x, ‖(χ.χ x : ℂ)‖ = 1 := by
  obtain ⟨s, hs⟩ := χ.exp
  have c : Cen χ.cusp.1 s := fun φ hφ t g => by rw [χ.isChar.isCentralCharacter_of_isChar φ hφ, hs]
  refine ⟨fun ⟨s', h, c'⟩ x => ?_, fun h => ⟨s, ?_, c⟩⟩
  · obtain rfl := χ.cusp.cen_unique c c'
    have e : abI (aI (-(Real.log (abI x) / dK K)) * x) = 1 := by
      have : (dK K : ℝ) ≠ 0 := Nat.cast_ne_zero.2 dK_pos.ne'
      rw [ideleNorm_mul₃, ideleNorm_archimedeanScalar, mul_neg, mul_div_cancel₀ _ this, Real.exp_neg, Real.exp_log (ideleNorm_pos₂ x),
        inv_mul_cancel₀ (ideleNorm_pos₂ x).ne']
    have := χ.unit e
    rwa [map_mul, Units.val_mul, norm_mul, hs, Complex.norm_exp, Complex.re_mul_ofReal, h, zero_mul,
      Real.exp_zero, one_mul] at this
  · simpa [hs, Complex.norm_exp] using h (aI 1)
theorem Hecke.unitary_of (χ : Hecke K) (h : ‖(χ.χ (aI 1) : ℂ)‖ = 1) : χ.cusp.Unitary := by
  obtain ⟨s, hs⟩ := χ.exp
  exact ⟨s, by simpa [hs, Complex.norm_exp] using h, fun φ hφ t g => by rw [χ.isChar.isCentralCharacter_of_isChar φ hφ, hs]⟩
theorem hecke_det_realInclusion (χ : Hecke K) (w) (y : ℝˣ) :
    χ.χ (adelicDet (jR w (GeneralLinearGroup.scalar (Fin 1) y))) = χ.re w y := by
  refine congrArg χ.χ (Prod.ext (Prod.ext (funext fun w' => ?_) (by simp [adelicDet, jR]; rfl)) (by simp [adelicDet, jR]))
  by_cases e : w' = w
  · subst e; simp [adelicDet, jR]
  · simp [adelicDet, jR, e]
theorem hecke_det_complexInclusion (χ : Hecke K) (w) (y : ℂˣ) :
    χ.χ (adelicDet (jC w (GeneralLinearGroup.scalar (Fin 1) y))) = χ.co w y := by
  refine congrArg χ.χ (Prod.ext (Prod.ext (by simp [adelicDet, jC]; rfl) (funext fun w' => ?_)) (by simp [adelicDet, jC]))
  by_cases e : w' = w
  · subst e; simp [adelicDet, jC]
  · simp [adelicDet, jC, e]
theorem Hecke.isLoc (χ : Hecke K) (v : Pl K) :
    χ.cusp.IsLoc v (twC (AutomorphicRepresentationsGL.triv _) ((χ.loc v).comp GeneralLinearGroup.det)) := by
  have hc : Continuous ((χ.loc v).comp (GeneralLinearGroup.det (n := Fin 1))) := (χ.loc_cont v).comp det_cont
  refine ⟨⟨fun ξ => ?_, inferInstanceAs (Nontrivial ℂ), fun V _ =>
    (isSimpleModule_iff_finrank_eq_one (R := ℂ) (M := ℂ)).2 (by simp) |>.eq_bot_or_eq_top V⟩,
    LinearMap.toSpanSingleton ℂ _ fun g => (χ.χ (adelicDet g) : ℂ), fun h => ?_,
    fun y => Submodule.smul_mem _ _ (Submodule.subset_span rfl), fun g y => funext fun h => ?_⟩
  · have o := Subgroup.isOpen_of_mem_nhds (g := 1) ((χ.loc v).comp (GeneralLinearGroup.det (n := Fin 1))).ker
      ((Loc.char_open _ hc).mono fun g hg => Units.ext hg)
    by_cases z : ξ = 0
    · subst z; simp
    · convert o using 1
      ext g
      exact (mul_left_eq_self₀ (M₀ := ℂ) (b := ξ)).trans ((or_iff_left z).trans Units.val_eq_one)
  · exact mul_ne_zero one_ne_zero (χ.χ (adelicDet 1)).ne_zero (congrFun (LinearMap.congr_fun h (1 : ℂ)) 1)
  · have : ∀ y : ℂ, (χ.loc v g.det * y) * χ.χ (adelicDet h) = y * χ.χ (adelicDet (h * finitePlaceEmbeddingGL v g)) := fun y => by
      simp [adelicDet_mul, Loc.adelicDet_finiteEmbedding, χ.loc_apply]; ring
    exact this y
theorem char_real (c : ℝˣ →* ℂˣ) (hc : Continuous c) : ∃ (e : Bool) (t x : ℝ),
    ∀ y : ℝˣ, (c y : ℂ) = chR e.toNat (x + t * Complex.I) y := by
  let E : ℝ → ℝˣ := fun t => Units.mk0 (Real.exp t) (Real.exp_ne_zero t)
  have Ec : Continuous E := Units.isEmbedding_val₀.continuous_iff.2 Real.continuous_exp
  obtain ⟨s, hs⟩ := exists_exp (f := fun t => (c (E t) : ℂ)) (by fun_prop)
    (by rw [show E 0 = 1 from Units.ext Real.exp_zero]; simp) fun s t => by
      rw [show E (s + t) = E s * E t from Units.ext (Real.exp_add _ _)]; simp
  have p : ∀ y : ℝˣ, 0 < (y : ℝ) → (c y : ℂ) = ((y : ℝ) : ℂ) ^ s := fun y hy => by
    rw [show y = E (Real.log y) from Units.ext (Real.exp_log hy).symm, hs]
    show _ = ((Real.exp _ : ℝ) : ℂ) ^ s
    rw [Real.exp_log hy, Complex.cpow_def_of_ne_zero (by simp), Complex.ofReal_log hy.le, mul_comm]
  have q : (c (-1) : ℂ) = 1 ∨ (c (-1) : ℂ) = -1 := mul_self_eq_one_iff.1 (by
    rw [← Units.val_mul, ← map_mul]; simp)
  refine ⟨decide ((c (-1) : ℂ) = -1), s.im, s.re, fun y => ?_⟩
  rw [Complex.re_add_im, chR]
  rcases y.ne_zero.lt_or_gt with h | h
  · rw [show c y = c (-1) * c (-y) by rw [← map_mul]; simp, Units.val_mul, p (-y) (by simpa using h),
      abs_of_neg h, sign_neg h]
    rcases q with q | q
    · rw [q, decide_eq_false (by norm_num)]; simp
    · rw [q]; simp
  · rw [p y h, abs_of_pos h, sign_pos h]; simp
theorem complexCharacter_injective {k k' : ℤ} {u u' : ℂ} (h : ∀ z : ℂˣ, chC k u z = chC k' u' z) : k = k' ∧ u = u' := by
  have a : ∀ k u (t : ℝ), chC k u (Complex.exp t) = Complex.exp (2 * u * t) := fun k u t => by
    rw [Loc.complexChar_eq_zpow_mul_exp _ _ (Complex.exp_ne_zero _), Complex.norm_exp_ofReal, Real.log_exp, Complex.ofReal_exp,
      div_self (Complex.exp_ne_zero _), _root_.one_zpow, one_mul, mul_comm]
  have b : ∀ k u (t : ℝ), chC k u (Complex.exp (t * Complex.I)) = Complex.exp (k * Complex.I * t) := fun k u t => by
    rw [chC, Complex.norm_exp_ofReal_mul_I, Complex.ofReal_one, div_one, Complex.one_cpow, mul_one,
      ← Complex.exp_int_mul]
    congr 1; ring
  refine ⟨?_, mul_left_cancel₀ two_ne_zero (exp_inj fun t => ?_)⟩
  · exact Int.cast_injective (α := ℂ) <| mul_right_cancel₀ Complex.I_ne_zero (exp_inj fun t => by
      rw [← b k u, ← b k' u']; exact h (Units.mk0 _ (Complex.exp_ne_zero _)))
  · rw [← a k u, ← a k' u']; exact h (Units.mk0 _ (Complex.exp_ne_zero _))
variable (B : T.LocInf)
include B
theorem parR_one (w : RP K) : (Hecke.one K).cusp.parR w = {(.inl (false, 0), 0)} := by
  obtain ⟨h1, h2, -, -, h3⟩ := (B K 1 (Hecke.one K).cusp).1 w
  obtain ⟨β, a, ε, d, -, e, -⟩ := (h1 _).2 rfl
  have du : (Hecke.one K).cusp.dual = (Hecke.one K).cusp := Subtype.ext (by
    rw [Cusp.dual_val]
    show Submodule.map _ (Submodule.span _ _) = Submodule.span _ _
    rw [Submodule.map_span, Set.image_singleton]; rfl)
  have u : (Finset.univ : Finset (Fin β.r)) = {β.blk 0} := Finset.eq_singleton_iff_unique_mem.2
    ⟨Finset.mem_univ _, fun i _ => by obtain ⟨j, rfl⟩ := β.surj i; rw [Subsingleton.elim j 0]⟩
  have d1 : (a (β.blk 0)).1.dim ≤ 1 := (d _).ge.trans (by simpa using Fintype.card_subtype_le fun a => β.blk a = β.blk 0)
  have h3 := h3 _ (Hecke.one K).isChar.isCentralCharacter_of_isChar
  rw [du] at h2
  rw [e, u, Finset.singleton_val, Multiset.map_singleton] at h2 h3 ⊢
  generalize a (β.blk 0) = z at *
  obtain ⟨⟨c, t⟩ | c, x⟩ := z
  · have h2 : ((.inl (c, t), x) : SymmetricPowerDeduction.RI × ℝ) = (.inl (c, -t), -x) := Multiset.singleton_inj.1 h2
    simp only [Prod.mk.injEq, Sum.inl.injEq, true_and] at h2
    obtain rfl : t = 0 := by linarith [h2.1]
    obtain rfl : x = 0 := by linarith [h2.2]
    cases c
    · rfl
    · have : (1 : ℂ) = (-1) ^ 1 := by simpa [SymmetricPowerDeduction.detSign, Hecke.one, ZMod.val_one] using h3
      norm_num at this
  · simp [SymmetricPowerDeduction.RI.dim] at d1
theorem Hecke.parR_cusp (χ : Hecke K) (w) (e : Bool) (t x : ℝ)
    (h : ∀ y : ℝˣ, (χ.re w y : ℂ) = chR e.toNat (x + t * Complex.I) y) :
    χ.cusp.parR w = {(.inl (e, t), x)} := by
  rw [← χ.one_cusp_twist, ((B K 1 _).1 w).2.2.2.1 χ e t x fun y => by rw [hecke_det_realInclusion, h], parR_one B]
  exact (Multiset.singleton_bind ..).trans ((Multiset.singleton_bind ..).trans (by simp [locR, SymmetricPowerDeduction.RI.realWeilTensorDecomposition]))
theorem Hecke.exists_complexParam_cusp (χ : Hecke K) (w) : ∃ k u, χ.cusp.parC w = {(k, u)} ∧
    ∀ z : ℂˣ, (χ.co w z : ℂ) = chC k u z := by
  obtain ⟨h1, -, -, h3⟩ := (B K 1 χ.cusp).2 w
  obtain ⟨a, -, e, -⟩ := (h1 _).2 rfl
  refine ⟨(a 0).1, (a 0).2, by simpa using e, fun z => ?_⟩
  rw [← hecke_det_complexInclusion, h3 _ χ.isChar.isCentralCharacter_of_isChar, e]; simp
theorem Hecke.complexParam_cusp_eq (χ : Hecke K) (w k u) (h : ∀ z : ℂˣ, (χ.co w z : ℂ) = chC k u z) :
    χ.cusp.parC w = {(k, u)} := by
  obtain ⟨k', u', e, h'⟩ := χ.exists_complexParam_cusp B w
  obtain ⟨rfl, rfl⟩ := complexCharacter_injective fun z => (h z).symm.trans (h' z)
  exact e
end gen
theorem Hecke.par_cusp (B : T.LocalComponentsAdmissible) (H : LocalLanglandsGL) (x : Pt) (χ : Hecke x.k) :
    χ.cusp.par x = parameterOfQuasicharacter x (χ.loc x.v) := by
  have R := (Classical.epsilon_spec H).1 x
  rw [← R.gl1 _ (χ.loc_cont _)]
  exact (R.iso _ _ (Equiv.refl _) _ _ (χ.isLoc x.v).1 ((B _ _ _ _).2.2.1 _ (χ.isLoc x.v))).symm
variable (hW : WeilDeligneTheory.T.Weil)
include hW
theorem restrictParam_characterParam {x y : Pt} {s} (h : Ov x y s) {n θ} (hθ : IsCh x.k x.P n θ) :
    resP x y s (parameterOfCharacter x θ) = parameterOfCharacter y (restrictConjCharacter y.W s θ) := Z_inj hW y (by
  funext t g
  have := isWeilCharacter_iff.1 hθ
  rw [invariant_parameterOfCharacter hW y (h.res hW this)]
  refine (Z_res hW h _ t g).trans ?_
  congr 1; funext g; exact invariant_parameterOfCharacter hW x this t g)
theorem satake_characterParam (x : Pt) {θ} (hθ : IsCh x.k x.P 1 θ) : sat (parameterOfCharacter x θ) = {θ (Phi x.k x.P)} := by
  have h := isWeilCharacter_iff.1 hθ
  have d : parameterDim (parameterOfCharacter x θ) = 1 := Nat.cast_injective (R := ℂ) (by
    rw [Z_dim hW, invariant_parameterOfCharacter hW x h]
    obtain ⟨ρ, -, rfl⟩ := hθ
    rw [ch, subgroupExtendByZero_of_mem₂ _ (one_mem _)]; exact (congrArg trace ρ.map_one).trans (by simp))
  have z := invariant_parameterOfCharacter hW x h 1 (Phi x.k x.P)
  have l : ∀ a ∈ parameterOfCharacter x θ, a.1.2 = 0 := fun a ha => by
    obtain ⟨c, -, rfl⟩ := Multiset.mem_map.1 ha; rfl
  have p : ∀ a : IrrF x, 1 ≤ (locOf x).dim a := fun a => by
    obtain ⟨n, ρ, -, i, -, e⟩ := a.1.2
    have : a.1.1 1 = n := by
      rw [e, ch, subgroupExtendByZero_of_mem₂ _ (one_mem _)]; exact (congrArg trace ρ.map_one).trans (by simp)
    show 1 ≤ ⌊(a.1.1 1).re⌋₊ * (a.2 + 1)
    rw [this]; simpa using Nat.succ_le_of_lt (Nat.mul_pos i.1 a.2.succ_pos)
  generalize parameterOfCharacter x θ = φ at *
  have c : φ.card ≤ 1 := by
    have := Multiset.card_nsmul_le_sum (s := φ.map fun a => (locOf x).dim a.1) (a := 1) fun _ h => by
      obtain ⟨a, -, rfl⟩ := Multiset.mem_map.1 h; exact p _
    rw [Multiset.card_map, smul_eq_mul, mul_one] at this
    exact this.trans_eq d
  obtain ⟨a, rfl⟩ := Multiset.card_eq_one.1 (le_antisymm c (Multiset.card_pos.2 (by rintro rfl; simp [parameterDim] at d)))
  have z' : (a.1.1.1 * nrm x.k x.P a.2) _ * sg a.1.2 1 = _ := (Multiset.sum_singleton _).symm.trans ((Z_apply x {a} 1 _).symm.trans z)
  rw [l a (Multiset.mem_singleton_self _), symPowTrace_zero, mul_one,
    Pi.mul_apply, nrm, (hW.phi x).2.1] at z'
  rw [← z', sat, Multiset.map_singleton]
  simp [locOf]
theorem satake_localCharacterParam (hR : WeilDeligneTheory.T.Rec) (x : Pt) {c : x.Kˣ →* ℂˣ} (hc : Continuous c) :
    sat (parameterOfQuasicharacter x c) = {(c (weilReciprocityMap x ⟨_, (hW.phi x).1⟩) : ℂ)} := by
  rw [parameterOfQuasicharacter, satake_characterParam hW x ((hR.ch1 x _).2 ⟨c, hc, rfl⟩), chQ, subgroupExtendByZero_of_mem₂ _ (hW.phi x).1]
end AutomorphicRepresentationsGL
end
end
section
open NumberField IsDedekindDomain Matrix Filter Topology
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace AutomorphicRepresentationsGL
variable {K : Type} [Field K] [NumberField K]
abbrev conjugation₂ (τ : K →+* ℂ) : K →+* ℂ := (starRingEnd ℂ).comp τ
def uR : ℝˣ →* ℂˣ := Units.map Complex.ofRealHom.toMonoidHom
def uC : ℂˣ →* ℂˣ := Units.map (starRingEnd ℂ).toMonoidHom
theorem coe_uR (y) : (uR y : ℂ) = (y : ℝ) := rfl
theorem unitsConj_val (y) : (uC y : ℂ) = starRingEnd ℂ y := rfl
theorem uC_involutive (y) : uC (uC y) = y := Units.ext (Complex.conj_conj _)
theorem uC_uR_eq_uR (y) : uC (uR y) = uR y := Units.ext (Complex.conj_ofReal _)
theorem embeddingConj_embeddingConj (τ : K →+* ℂ) : conjugation₂ (conjugation₂ τ) = τ := RingHom.ext fun _ => Complex.conj_conj _
theorem embeddingConj_real (w : RP K) : conjugation₂ w.1.embedding = w.1.embedding := InfinitePlace.isReal_iff.1 w.2
theorem embeddingConj_complex_ne (w : CP K) : conjugation₂ w.1.embedding ≠ w.1.embedding := InfinitePlace.isComplex_iff.1 w.2
theorem mk_embeddingConj (τ : K →+* ℂ) : InfinitePlace.mk (conjugation₂ τ) = InfinitePlace.mk τ := InfinitePlace.mk_conjugate_eq τ
theorem emb_tri (τ : K →+* ℂ) : (∃ w : RP K, τ = w.1.embedding) ∨ (∃ w : CP K, τ = w.1.embedding) ∨
    ∃ w : CP K, τ = conjugation₂ w.1.embedding := by
  rcases (InfinitePlace.mk τ).isReal_or_isComplex with h | h
  · exact .inl ⟨⟨_, h⟩, (InfinitePlace.embedding_mk_eq_of_isReal (InfinitePlace.isReal_mk_iff.1 h)).symm⟩
  · rcases InfinitePlace.mk_eq_iff.1 (InfinitePlace.mk_embedding (InfinitePlace.mk τ)) with e | e
    · exact .inr (.inl ⟨⟨_, h⟩, e.symm⟩)
    · exact .inr (.inr ⟨⟨_, h⟩, e.symm⟩)
section cs
variable {α : Type} (a : RP K → α) (b c : CP K → α)
def embeddingCases (τ : K →+* ℂ) : α := if h : (InfinitePlace.mk τ).IsReal then a ⟨_, h⟩ else
  if τ = (InfinitePlace.mk τ).embedding then b ⟨_, InfinitePlace.not_isReal_iff_isComplex.1 h⟩
  else c ⟨_, InfinitePlace.not_isReal_iff_isComplex.1 h⟩
theorem embeddingCases_real (w : RP K) : embeddingCases a b c w.1.embedding = a w := by
  rw [embeddingCases, dif_pos (by simpa using w.2)]; simp
theorem embeddingCases_complex (w : CP K) : embeddingCases a b c w.1.embedding = b w := by
  rw [embeddingCases, dif_neg (by simpa using w.2), if_pos (by simp)]; simp
theorem embeddingCases_conj (w : CP K) : embeddingCases a b c (conjugation₂ w.1.embedding) = c w := by
  rw [embeddingCases, dif_neg (by simpa [mk_embeddingConj] using w.2), if_neg (by simpa [mk_embeddingConj] using embeddingConj_complex_ne w)]; simp [mk_embeddingConj]
end cs
def embeddingComponent (x : IdeleGroup₃ K) : (K →+* ℂ) → ℂˣ := embeddingCases (fun w => uR (x.1.1 w)) x.1.2 fun w => uC (x.1.2 w)
theorem embeddingComponent_real (x : IdeleGroup₃ K) (w : RP K) : embeddingComponent x w.1.embedding = uR (x.1.1 w) := embeddingCases_real ..
theorem embeddingComponent_complex (x : IdeleGroup₃ K) (w : CP K) : embeddingComponent x w.1.embedding = x.1.2 w := embeddingCases_complex ..
theorem embeddingComponent_complex_conj (x : IdeleGroup₃ K) (w : CP K) : embeddingComponent x (conjugation₂ w.1.embedding) = uC (x.1.2 w) := embeddingCases_conj ..
theorem embeddingComponent_conj (x : IdeleGroup₃ K) (τ) : embeddingComponent x (conjugation₂ τ) = uC (embeddingComponent x τ) := by
  rcases emb_tri τ with ⟨w, rfl⟩ | ⟨w, rfl⟩ | ⟨w, rfl⟩
  · rw [embeddingConj_real, embeddingComponent_real, uC_uR_eq_uR]
  · rw [embeddingComponent_complex_conj, embeddingComponent_complex]
  · rw [embeddingConj_embeddingConj, embeddingComponent_complex_conj, embeddingComponent_complex, uC_involutive]
theorem embeddingComponent_mul (x y : IdeleGroup₃ K) (τ) : embeddingComponent (x * y) τ = embeddingComponent x τ * embeddingComponent y τ := by
  rcases emb_tri τ with ⟨w, rfl⟩ | ⟨w, rfl⟩ | ⟨w, rfl⟩ <;> simp [embeddingComponent_real, embeddingComponent_complex, embeddingComponent_complex_conj]
theorem embeddingComponent_eq_one_of_fst_eq_one {x : IdeleGroup₃ K} (h : x.1 = 1) (τ) : embeddingComponent x τ = 1 := by
  rcases emb_tri τ with ⟨w, rfl⟩ | ⟨w, rfl⟩ | ⟨w, rfl⟩ <;> simp [embeddingComponent_real, embeddingComponent_complex, embeddingComponent_complex_conj, h]
theorem continuous_unitsOfReal : Continuous uR := Continuous.units_map _ Complex.continuous_ofReal
theorem continuous_embeddingComponent (τ : K →+* ℂ) : Continuous fun x => embeddingComponent x τ := by
  rcases emb_tri τ with ⟨w, rfl⟩ | ⟨w, rfl⟩ | ⟨w, rfl⟩ <;> simp only [embeddingComponent_real, embeddingComponent_complex, embeddingComponent_complex_conj]
  · exact continuous_unitsOfReal.comp (by fun_prop)
  · fun_prop
  · exact (Continuous.units_map _ Complex.continuous_conj).comp (by fun_prop)
theorem embeddingComponent_ratI (a : Kˣ) (τ) : (embeddingComponent (principalIdele₂ K a) τ : ℂ) = τ a := by
  rcases emb_tri τ with ⟨w, rfl⟩ | ⟨w, rfl⟩ | ⟨w, rfl⟩
  · rw [embeddingComponent_real]; exact InfinitePlace.embedding_of_isReal_apply w.2 _
  · rw [embeddingComponent_complex]; rfl
  · rw [embeddingComponent_complex_conj]; rfl
theorem idele_ext_embeddingComponent {x y : IdeleGroup₃ K} (h : ∀ τ, embeddingComponent x τ = embeddingComponent y τ) (h' : x.2 = y.2) : x = y :=
  Prod.ext (Prod.ext (funext fun w => Units.ext (Complex.ofReal_injective (by
    rw [← coe_uR, ← coe_uR, ← embeddingComponent_real, h, embeddingComponent_real]))) (funext fun w => by rw [← embeddingComponent_complex, h, embeddingComponent_complex])) h'
theorem continuous_idele_of_embeddingComponent {X : Type} [TopologicalSpace X] {f : X → IdeleGroup₃ K} (h : ∀ τ, Continuous fun x => embeddingComponent (f x) τ)
    (h' : Continuous fun x => (f x).2) : Continuous f := by
  refine Continuous.prodMk (f := fun x => (f x).1) (Continuous.prodMk (f := fun x => (f x).1.1)
    (continuous_pi fun w => ?_) (continuous_pi fun w => by simpa only [embeddingComponent_complex] using h w.1.embedding)) h'
  have := Complex.continuous_re.comp (Units.continuous_val.comp (h w.1.embedding))
  exact Units.isEmbedding_val₀.continuous_iff.2 (this.congr fun x => by simp [embeddingComponent_real, coe_uR])
theorem exists_idele_embeddingComponent_eq (f : (K →+* ℂ) → ℂˣ) (h : ∀ τ, f (conjugation₂ τ) = uC (f τ)) (y : (FiniteAdeles₄ K)ˣ) :
    ∃ x : IdeleGroup₃ K, (∀ τ, embeddingComponent x τ = f τ) ∧ x.2 = y := by
  have r : ∀ w : RP K, ∃ u, uR u = f w.1.embedding := fun w => by
    have e := Complex.conj_eq_iff_re.1 (congrArg Units.val ((h _).symm.trans (congrArg f (embeddingConj_real w))))
    exact ⟨Units.mk0 (f w.1.embedding : ℂ).re fun z => (f _).ne_zero (by rw [← e, z]; simp), Units.ext e⟩
  choose u hu using r
  refine ⟨((u, fun w => f w.1.embedding), y), fun τ => ?_, rfl⟩
  rcases emb_tri τ with ⟨w, rfl⟩ | ⟨w, rfl⟩ | ⟨w, rfl⟩
  · rw [embeddingComponent_real, hu]
  · rw [embeddingComponent_complex]
  · rw [embeddingComponent_complex_conj, h]
def iR (w : RP K) (y : ℝˣ) : IdeleGroup₃ K := ((Pi.mulSingle (M := fun _ => ℝˣ) w y, 1), 1)
def iC (w : CP K) (y : ℂˣ) : IdeleGroup₃ K := ((1, Pi.mulSingle (M := fun _ => ℂˣ) w y), 1)
theorem re_eq (χ : Hecke K) (w y) : χ.re w y = χ.χ (iR w y) := rfl
theorem co_eq (χ : Hecke K) (w y) : χ.co w y = χ.χ (iC w y) := rfl
theorem emb_inj {w w' : InfinitePlace K} (h : w.embedding = w'.embedding ∨ w.embedding = conjugation₂ w'.embedding ∨
    conjugation₂ w.embedding = w'.embedding) : w = w' := by
  rcases h with h | h | h <;> simpa [mk_embeddingConj] using congrArg InfinitePlace.mk h
theorem rc_ne (w : RP K) (w' : CP K) : w.1 ≠ w'.1 := fun e =>
  InfinitePlace.not_isReal_iff_isComplex.2 w'.2 (e ▸ w.2)
theorem embeddingComponent_iR (w : RP K) (y τ) : embeddingComponent (iR w y) τ = if τ = w.1.embedding then uR y else 1 := by
  rcases emb_tri τ with ⟨w', rfl⟩ | ⟨w', rfl⟩ | ⟨w', rfl⟩
  · by_cases e : w' = w
    · subst e; simp [embeddingComponent_real, iR]
    · rw [if_neg fun h => e (Subtype.ext (emb_inj (.inl h)))]; simp [embeddingComponent_real, iR, e]
  · rw [if_neg fun h => rc_ne w w' (emb_inj (.inl h)).symm]; simp [embeddingComponent_complex, iR]
  · rw [if_neg fun h => rc_ne w w' (emb_inj (.inr (.inr h))).symm]; simp [embeddingComponent_complex_conj, iR]
theorem embeddingComponent_iC (w : CP K) (y τ) : embeddingComponent (iC w y) τ =
    (if τ = w.1.embedding then y else 1) * if τ = conjugation₂ w.1.embedding then uC y else 1 := by
  rcases emb_tri τ with ⟨w', rfl⟩ | ⟨w', rfl⟩ | ⟨w', rfl⟩
  · rw [if_neg fun h => rc_ne w' w (emb_inj (.inl h)), if_neg fun h => rc_ne w' w (emb_inj (.inr (.inl h)))]
    simp [embeddingComponent_real, iC]
  · by_cases e : w' = w
    · subst e; simp [embeddingComponent_complex, iC, (embeddingConj_complex_ne w').symm]
    · rw [if_neg fun h => e (Subtype.ext (emb_inj (.inl h))),
        if_neg fun h => e (Subtype.ext (emb_inj (.inr (.inl h))))]
      simp [embeddingComponent_complex, iC, e]
  · by_cases e : w' = w
    · subst e; simp [embeddingComponent_complex_conj, iC, embeddingConj_complex_ne w']
    · rw [if_neg fun h => e (Subtype.ext (emb_inj (.inr (.inr h)))),
        if_neg fun h => e (Subtype.ext (emb_inj (.inl (by simpa [embeddingConj_embeddingConj] using congrArg conjugation₂ h))))]
      simp [embeddingComponent_complex_conj, iC, e]
def iE (φ : K →+* ℂ) (z : ℂˣ) : IdeleGroup₃ K := embeddingCases (fun w => iR w (Units.map Complex.normSq.toMonoidHom z))
  (fun w => iC w z) (fun w => iC w (uC z)) φ
theorem embeddingComponent_iE (φ τ : K →+* ℂ) (z) : embeddingComponent (iE φ z) τ =
    (if τ = φ then z else 1) * if τ = conjugation₂ φ then uC z else 1 := by
  rcases emb_tri φ with ⟨w, rfl⟩ | ⟨w, rfl⟩ | ⟨w, rfl⟩
  · rw [iE, embeddingCases_real, embeddingComponent_iR, embeddingConj_real]
    split_ifs
    · exact Units.ext (Complex.mul_conj _).symm
    · simp
  · rw [iE, embeddingCases_complex, embeddingComponent_iC]
  · rw [iE, embeddingCases_conj, embeddingComponent_iC, embeddingConj_embeddingConj, uC_involutive, mul_comm]
theorem iE_snd_eq_one (φ : K →+* ℂ) (z) : (iE φ z).2 = 1 := by
  rcases emb_tri φ with ⟨w, rfl⟩ | ⟨w, rfl⟩ | ⟨w, rfl⟩
  · rw [iE, embeddingCases_real]; rfl
  · rw [iE, embeddingCases_complex]; rfl
  · rw [iE, embeddingCases_conj]; rfl
theorem embeddingParam_eq_embeddingCases {n} (π : Cusp K (Fin n)) : π.parameterAtEmbedding = embeddingCases (fun w => restrictRealParameterToComplex (π.parR w)) π.parC
    fun w => (π.parC w).map fun a => (-a.1, a.2) := rfl
variable (B : T.LocInf)
include B
theorem Hecke.exists_embeddingParam_cusp (χ : Hecke K) (φ) : ∃ k u, χ.cusp.parameterAtEmbedding φ = {(k, u)} ∧
    ∀ z : ℂˣ, (χ.χ (iE φ z) : ℂ) = chC k u z := by
  rw [embeddingParam_eq_embeddingCases]
  rcases emb_tri φ with ⟨w, rfl⟩ | ⟨w, rfl⟩ | ⟨w, rfl⟩
  · obtain ⟨e, t, x, h⟩ := char_real _ (χ.re_cont w)
    refine ⟨0, x + t * Complex.I, by rw [embeddingCases_real, χ.parR_cusp B w e t x h]; simp [restrictRealParameterToComplex], fun z => ?_⟩
    have p : 0 < Complex.normSq z := Complex.normSq_pos.2 z.ne_zero
    rw [iE, embeddingCases_real, ← re_eq, h]
    show chR _ _ (Complex.normSq z) = _
    rw [chR, chC, sign_pos p, abs_of_pos p, Complex.normSq_eq_norm_sq, Complex.cpow_def_of_ne_zero (by simp),
      Complex.cpow_def_of_ne_zero (by simp), ← Complex.ofReal_log (by positivity),
      ← Complex.ofReal_log (by positivity), Real.log_pow]
    simp; congr 1; ring
  · obtain ⟨k, u, e, h⟩ := χ.exists_complexParam_cusp B w
    exact ⟨k, u, by rw [embeddingCases_complex, e], fun z => by rw [iE, embeddingCases_complex, ← co_eq, h]⟩
  · obtain ⟨k, u, e, h⟩ := χ.exists_complexParam_cusp B w
    exact ⟨-k, u, by rw [embeddingCases_conj, e]; rfl, fun z => by
      rw [iE, embeddingCases_conj, ← co_eq, h, unitsConj_val, Loc.chC_conj _ _ z.ne_zero]⟩
theorem Hecke.embeddingParam_cusp_eq (χ : Hecke K) (φ k u) (h : ∀ z : ℂˣ, (χ.χ (iE φ z) : ℂ) = chC k u z) :
    χ.cusp.parameterAtEmbedding φ = {(k, u)} := by
  obtain ⟨k', u', e, h'⟩ := χ.exists_embeddingParam_cusp B φ
  obtain ⟨rfl, rfl⟩ := complexCharacter_injective fun z => (h z).symm.trans (h' z)
  exact e
end AutomorphicRepresentationsGL
end
end
