import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.AutomorphicCount.Statement
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.UnramifiedCompatibility.Main
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.AlgebraicCharacterExistence
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.ArtinReciprocityProof
import Gln.ArtinConjecture.AllFieldsProofs.AdelicLevels.TwistingCharacter.ConjugateSelfDualDeterminant
import Gln.ArtinConjecture.AllFieldsProofs.AdelicLevels.TwistingCharacter.WeightDivisibility
import Gln.ArtinConjecture.AllFieldsProofs.AdelicLevels.TwistingCharacter.AlgebraicHeckeCharacter
import Gln.ArtinConjecture.AllFieldsProofs.AdelicLevels.TwistingCharacter.ResidueField
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteQuaternionAlgebras.HeckeCharacterExtension
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.DeterminantTwistingCharacter.CharacterOnLocalUnits
open ArtinSoluble ArtinSoluble.L NumberField ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.EveryFieldAutomorphy ArtinAllFieldsProofs.EligibleFormCount
set_option linter.unusedSectionVars false
variable {p : ℕ} [Fact p.Prime] {C : Const p} {k : DworkFamily.St.Fld} [NumberField k] [IsCMField k] {w : ℕ}
  {ι : PadicAlgCl p ≃+* ℂ} {f : RamanujanSelberg.Form k} {r : DworkFamily.St.Rep p C.N}

theorem exists_pow_prime_pow_eq_one_of_norm_sub_one_lt₂ {x : PadicHodge.Qp p} {n : ℕ} (n0 : 0 < n) (e : x ^ n = 1) (h : ‖x - 1‖ < 1) : ∃ i, x ^ p ^ i = 1 := by
  obtain ⟨i, m, hm, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd n0.ne' p (Fact.out : p.Prime).ne_one
  refine ⟨i, ?_⟩
  have hy := Res.norm_sub_pow_lt h (by simp) (p ^ i)
  rw [one_pow] at hy
  by_contra ne
  have g := geom_sum_mul (x ^ p ^ i) m
  rw [← pow_mul, e, sub_self] at g
  have z : ∑ j ∈ Finset.range m, (x ^ p ^ i) ^ j = 0 := (mul_eq_zero.1 g).resolve_right (sub_ne_zero.2 ne)
  have d : ‖∑ j ∈ Finset.range m, ((x ^ p ^ i) ^ j - 1)‖ < 1 := by
    rcases Nat.eq_zero_or_pos m with rfl | m0
    · simp
    obtain ⟨j, hj, le⟩ := IsUltrametricDist.exists_norm_finsetSum_le (Finset.range m) fun j => (x ^ p ^ i) ^ j - 1
    refine le.trans_lt ?_
    have := Res.norm_sub_pow_lt hy (by simp) j
    rwa [one_pow] at this
  rw [Finset.sum_sub_distrib, z, Finset.sum_const, Finset.card_range, nsmul_one, zero_sub, norm_neg,
    ← map_natCast (algebraMap ℚ_[p] (PadicAlgCl p)), norm_algebraMap'] at d
  exact d.ne (Padic.norm_natCast_eq_one_iff.2 ((Nat.Prime.coprime_iff_not_dvd Fact.out).2 hm))

theorem exists_pt (v : RamanujanSelberg.Pl k) : ∃ (P : Ideal CharactersWithLocalConditions.Zb) (hP : P.IsMaximal),
    (AutomorphicRepresentationsGL.ptk k P hP).v = v ∧ v.asIdeal = P.under (𝓞 k) := by
  obtain ⟨q, rfl⟩ := C.Zeta.ArtinReciprocity.place_surjective₂ k v
  exact ⟨q.ideal, q.isMaximal,
    IsDedekindDomain.HeightOneSpectrum.ext ((AutomorphicRepresentationsGL.ptk k q.ideal q.isMaximal).ov.trans rfl), rfl⟩

theorem unr_del (hL : Linked C k w ι f r) {v : RamanujanSelberg.Pl k} (off : (p : 𝓞 k) ∉ v.asIdeal) {P : Ideal DworkFamily.St.Zb}
    (hP : P.IsMaximal) (hv : v.asIdeal = P.under (𝓞 k)) {g : GQ} (hg : g ∈ DworkFamily.St.Ine P ⊓ DworkFamily.St.Gal k) :
    DeterminantWeightDivisibility.del r g = 1 := by
  obtain ⟨-, ψ, hψ, ne, a, ha⟩ := hL.unr v off
  have off' : (p : DworkFamily.St.Zb) ∉ P := fun h => off (by rw [hv]; simpa [Ideal.under_def, Ideal.mem_comap] using h)
  have u := ((ConjugateSelfDualDeterminant.belAtt p k ι f _ P v a (DeterminantWeightDivisibility.bel' hL) hP hv ⟨ψ, hψ, ne, ha⟩).1 off').1 g hg
  rw [show DeterminantWeightDivisibility.del r g = (ArtinGalois.BMid.castRepDimension hL.rank r g).val.det from (DeterminantWeightDivisibility.det_castRep hL.rank r g).symm, u]
  simp

variable (D : AlgebraicHeckeCharacterData.Data C k r w)

theorem val_loc (P : Ideal CharactersWithLocalConditions.Zb) (hP : P.IsMaximal) (x : (AutomorphicRepresentationsGL.ptk k P hP).W) (hx : (x : CharactersWithLocalConditions.G) ∈ DworkFamily.St.Gal k) :
    DeterminantWeightDivisibility.del r (x : CharactersWithLocalConditions.G) = D.j.symm ((D.η.loc (AutomorphicRepresentationsGL.ptk k P hP).v (WeilDeligneTheory.weilReciprocityMap (AutomorphicRepresentationsGL.ptk k P hP) x) : ℂˣ) : ℂ) *
      ∏ τ, (WeilDeligneTheory.R.lAt (D.j.symm.toRingHom.comp τ) (AutomorphicRepresentationsGL.localIdeleEmbedding₂ (AutomorphicRepresentationsGL.ptk k P hP).v (WeilDeligneTheory.weilReciprocityMap (AutomorphicRepresentationsGL.ptk k P hP) x)) : PadicHodge.Qp p) ^
        (-D.a τ) :=
  (D.eq _ hx).symm.trans (D.rchar.loc P hP x)

theorem ord_eq_zero_of_norm_eq_one (v : RamanujanSelberg.Pl k) (u : (AdelicSymplecticBasics.Fv k v)ˣ) (hu : ‖(u : AdelicSymplecticBasics.Fv k v)‖ = 1) : WeilDeligneTheory.E.F.od u = 0 := by
  have n := SymplecticTransfer.norm_of_val _ (WeilDeligneTheory.E.F.valued_eq_exp_neg_ord₂ u)
  have n' : (SymplecticTransfer.qv v : ℝ) ^ (-WeilDeligneTheory.E.F.od u) = 1 := n.symm.trans hu
  have := (zpow_eq_one_iff_right₀ (SymplecticTransfer.residueCard_pos₃ _).le (by exact_mod_cast (SymplecticTransfer.one_lt_residueCard₇ _).ne')).1 n'
  omega

theorem eta_unr (hL : Linked C k w ι f r) {v : RamanujanSelberg.Pl k} (off : (p : 𝓞 k) ∉ v.asIdeal) : D.η.Unr v := fun u hu => by
  obtain ⟨P, hP, rfl, hv⟩ := exists_pt v
  obtain ⟨x, hx⟩ := WeilDeligneTheory.F.rec_surj ClassFieldsTheory.classFieldTheory_of_reciprocity (AutomorphicRepresentationsGL.ptk k P hP) u
  have d0 : WeilDeligneTheory.deg k P (x : CharactersWithLocalConditions.G) = 0 := by
    have h := WeilDeligneTheory.F.ord_weilReciprocityMap ClassFieldsTheory.classFieldTheory_of_reciprocity (AutomorphicRepresentationsGL.ptk k P hP) x
    have z : WeilDeligneTheory.E.F.od u = 0 := ord_eq_zero_of_norm_eq_one _ u hu
    rw [hx] at h
    exact neg_eq_zero.1 (h.symm.trans z)
  have m : (x : CharactersWithLocalConditions.G) ∈ WeilDeligneTheory.LocalInertiaGroup k P := WeilDeligneTheory.isDeg_zero.1 (d0 ▸ WeilDeligneTheory.isDeg_deg x.2)
  have e := val_loc D P hP x m.2
  rw [unr_del hL off hP hv m, hx] at e
  have one : ∀ τ : k →+* ℂ, WeilDeligneTheory.R.lAt (D.j.symm.toRingHom.comp τ) (AutomorphicRepresentationsGL.localIdeleEmbedding₂ (AutomorphicRepresentationsGL.ptk k P hP).v u) = 1 := fun τ =>
    (congrArg _ (WeilDeligneTheory.F.isLocalIdeleAtFinitePlace_unique (AutomorphicRepresentationsGL.isConcentratedAt_localIdeleInclusion _ u) (WeilDeligneTheory.R.localIdele_spec _ u))).trans (WeilDeligneTheory.R.embeddingCharacter_localIdele_eq_one_of_not_mem _ off u)
  have pr : ∏ τ, (WeilDeligneTheory.R.lAt (D.j.symm.toRingHom.comp τ) (AutomorphicRepresentationsGL.localIdeleEmbedding₂ (AutomorphicRepresentationsGL.ptk k P hP).v u) : PadicHodge.Qp p) ^ (-D.a τ) = 1 :=
    Finset.prod_eq_one fun τ _ => (congrArg (fun z : (AutomorphyLiftingStatement.Ql p)ˣ => (z : PadicHodge.Qp p) ^ (-D.a τ)) (one τ)).trans (by simp)
  have e' := e.trans ((congrArg (fun t => _ * t) pr).trans (mul_one _))
  exact Units.ext (D.j.symm.injective (e'.symm.trans (map_one _).symm))

open QuaternionJacquetLanglands.HeckeCharacterExtension₃ (inr UnitIdeles₂ io)
open C.Zeta (emb emb_onto grp)

theorem prod_sub_one_lt {α : Type*} (S : Finset α) (F : α → PadicHodge.Qp p) (h : ∀ a, ‖F a - 1‖ < 1) : ‖∏ a ∈ S, F a - 1‖ < 1 := by
  classical
  induction S using Finset.induction with
  | empty => simp
  | @insert a S ha ih =>
    rw [Finset.prod_insert ha, show F a * ∏ x ∈ S, F x - 1 = (F a - 1) * (∏ x ∈ S, F x - 1) + ((F a - 1) + (∏ x ∈ S, F x - 1)) by ring]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ?_ ((IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt (h a) ih)))
    rw [norm_mul]
    exact mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg _) (h a) ih.le

theorem norm_unit_le (σ : k →+* PadicHodge.Qp p) (e : kˣ) (h : ∀ v : AdelicSymplecticBasics.Pl k, Valued.v ((io k e).val v) = 1) :
    ‖σ e‖ ≤ 1 := by
  have : ∃ a : 𝓞 k, algebraMap (𝓞 k) k a = e :=
    IsDedekindDomain.HeightOneSpectrum.mem_integers_of_valuation_le_one k _ fun v => by
      rw [← IsDedekindDomain.HeightOneSpectrum.valuedAdicCompletion_eq_valuation']
      exact (h v).le
  obtain ⟨a, ha⟩ := this
  rw [← ha]
  exact WeilDeligneTheory.R.norm_int σ a

theorem comm_k (hk : IsGround C k) (a b : GQ) (y : k) : a (b y.1) = b (a y.1) := by
  have := hk.abelian
  have : IsGalois ℚ k := inferInstance
  have e : ∀ (c : GQ) (x : k), c x.1 = (AlgEquiv.restrictNormal c k x).1 := fun c x =>
    (AlgEquiv.restrictNormal_commutes c k x).symm
  rw [e b y, e a, e a y, e b]
  exact congrArg Subtype.val (DFunLike.congr_fun (hk.abelian.toIsMulCommutative.is_comm.comm (AlgEquiv.restrictNormal a k) (AlgEquiv.restrictNormal b k)) y)

omit [IsCMField k] in
theorem loc_val (s : PadicHodge.Γ p) (x : Qb) : s (C.B.j x) = C.B.j (C.B.toZ.loc 1 s x) := by
  obtain ⟨g, hg, e⟩ := C.B.dec₀_spec s
  have h := DeterminantWeightDivisibility.toAbsoluteGalois_decomposition_eq_loc (C := C) (1 : 𝔾 p) s
  rw [C.B.dec_one, hg, map_one] at h
  rw [← e, ← h]
  simp

theorem gal_act (hk : IsGround C k) [IsGalois ℚ k] (σ : k →+* PadicHodge.Qp p) (s : PadicHodge.Γ p) (y : k) :
    s (σ y) = σ (AlgEquiv.restrictNormal (C.B.toZ.loc 1 s) k y) := by
  let φ : k →+* PadicHodge.Qp p := C.B.j.comp (algebraMap k Qb)
  let _ : Algebra k (PadicHodge.Qp p) := φ.toAlgebra
  have : IsScalarTower ℚ k (PadicHodge.Qp p) := IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)
  set ρ := σ.toRatAlgHom.restrictNormal k
  have e : ∀ x, σ x = C.B.j (ρ x).1 := fun x =>
    (AlgHom.restrictNormal_commutes σ.toRatAlgHom k x).symm
  obtain ⟨h, hh⟩ := emb_onto k ((Qb.toC.comp (algebraMap k Qb)).comp ρ.toRingHom)
  have hx : ∀ x : k, h x.1 = (ρ x).1 := fun x => Qb.toC.injective (DFunLike.congr_fun hh x)
  rw [e, e, loc_val, ← hx, ← hx]
  exact congrArg C.B.j ((comm_k hk _ _ y).trans (congrArg h (AlgEquiv.restrictNormal_commutes _ k y).symm))

theorem loc_act (hk : IsGround C k) [IsGalois ℚ k] (g : GQ) (s : PadicHodge.Γ p) (y : k) :
    g (AlgEquiv.restrictNormal (C.B.toZ.loc 1 s) k y).1 = (g * C.B.toZ.loc g s) y.1 := by
  rw [AlgEquiv.mul_apply]
  exact (congrArg g (AlgEquiv.restrictNormal_commutes (C.B.toZ.loc 1 s) k y)).trans (congrArg g (by
    rw [show C.B.toZ.loc g s = g⁻¹ * C.B.toZ.loc 1 s * g by rw [← C.B.toZ.loc_mul_left, one_mul]]
    rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, comm_k hk]
    simp))

omit [IsCMField k] in
theorem fixed_one {s : PadicHodge.Γ p} (mv : ∀ ζ : Qb, IsPrimitiveRoot ζ p → C.B.toZ.loc 1 s ζ ≠ ζ)
    {z : PadicHodge.Qp p} {i : ℕ} (hi : z ^ p ^ i = 1) (fz : s z = z) : z = 1 := by
  induction i generalizing z with
  | zero => simpa using hi
  | succ i ih =>
    refine ih (by_contra fun ne => ?_) fz
    have P : IsPrimitiveRoot (z ^ p ^ i) p := IsPrimitiveRoot.iff_def _ _ |>.2 ⟨by rw [← pow_mul, ← pow_succ]; exact hi,
      fun l hl => ((Nat.coprime_or_dvd_of_prime Fact.out l).resolve_left fun c => ne (by
        have := pow_gcd_eq_one.2 ⟨(by rw [← pow_mul, ← pow_succ]; exact hi : (z ^ p ^ i) ^ p = 1), hl⟩
        rwa [c.gcd_eq_one, pow_one] at this))⟩
    obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Qb p
    obtain ⟨t, -, ht⟩ := (hζ.map_of_injective C.B.j.injective).eq_pow_of_pow_eq_one P.pow_eq_one
    refine mv (ζ ^ t) (IsPrimitiveRoot.of_map_of_injective (f := C.B.j) (by rw [map_pow, ht]; exact P) C.B.j.injective) (C.B.j.injective ?_)
    rw [← loc_val, map_pow, ht, map_pow, fz]

omit [IsCMField k] in
theorem inv_sub_one_of_norm (a : PadicHodge.Qp p) (h : ‖a‖ = 1) : ‖a⁻¹ - 1‖ = ‖a - 1‖ := by
  have a0 : a ≠ 0 := norm_ne_zero_iff.1 (by rw [h]; exact one_ne_zero)
  rw [show a⁻¹ - 1 = a⁻¹ * (1 - a) by rw [mul_sub, mul_one, inv_mul_cancel₀ a0], norm_mul, norm_inv, h, inv_one, one_mul, norm_sub_rev]

theorem localIdele_mem_integral_of_norm_eq_one (v : RamanujanSelberg.Pl k) (u : (AdelicSymplecticBasics.Fv k v)ˣ) (hu : ‖(u : AdelicSymplecticBasics.Fv k v)‖ = 1) : (AutomorphicRepresentationsGL.localIdeleEmbedding₂ v u).2 ∈ UnitIdeles₂ k := by
  refine QuaternionJacquetLanglands.HeckeCharacterExtension₃.mem_unitIdeles_iff₃.2 fun w => ?_
  rcases eq_or_ne w v with rfl | ne
  · rw [(AutomorphicRepresentationsGL.isConcentratedAt_localIdeleInclusion w u).2.1]
    exact WeilDeligneTheory.E.F.mem_localUnits_iff_valued.1 (WeilDeligneTheory.E.F.mem_localUnits_iff_ord.2 (ord_eq_zero_of_norm_eq_one _ u hu))
  · rw [(AutomorphicRepresentationsGL.isConcentratedAt_localIdeleInclusion v u).2.2 w ne, map_one]

theorem eta_open : ∃ B : Subgroup (AutomorphicRepresentationsGL.FiniteAdeles₄ k)ˣ, IsOpen (B : Set (AutomorphicRepresentationsGL.FiniteAdeles₄ k)ˣ) ∧ B ≤ UnitIdeles₂ k ∧ ∀ b ∈ B, D.η.χ (inr b) = 1 := by
  have h := LocalCoefficients.Gal.open_ker (ν := D.η.χ.comp (inr.comp (MonoidHom.snd _ _)))
    (D.η.cont.comp (QuaternionJacquetLanglands.HeckeCharacterExtension₃.cont_inr.comp continuous_snd)) fun x _ => by simp
  obtain ⟨B, hB, hs, le⟩ := QuaternionJacquetLanglands.HeckeCharacterExtension₃.sub_small ((QuaternionJacquetLanglands.HeckeCharacterExtension₃.cont_inr.tendsto' 1 1 (map_one inr)).eventually h)
  exact ⟨B, hB, le, fun b hb => hs hb⟩

theorem eta_fin : ∃ M : ℕ, 0 < M ∧ ∀ b ∈ UnitIdeles₂ k, D.η.χ (inr b) ^ M = 1 := by
  obtain ⟨B, hB, -, h⟩ := eta_open D
  obtain ⟨M, M0, hM⟩ := QuaternionJacquetLanglands.HeckeCharacterExtension₃.pow_small hB
  exact ⟨M, M0, fun b hb => by rw [← map_pow, ← map_pow]; exact h _ (hM b hb)⟩

theorem eta_glob (e : kˣ) : ((D.η.χ (inr (io k e)) : ℂˣ) : ℂ) = ∏ τ : k →+* ℂ, τ e ^ D.a τ := by
  set x : AutomorphicRepresentationsGL.IdeleGroup₃ k := AutomorphicRepresentationsGL.principalIdele₂ k e with hx
  have split : x = (x.1, 1) * inr (io k e) := by
    refine Prod.ext ?_ ?_
    · exact (mul_one _).symm
    · exact (one_mul _).symm
  have t : D.η.χ x = 1 := D.η.triv e
  rw [split, map_mul] at t
  have al := D.alg (x.1, 1) rfl fun v => absurd v.2 (InfinitePlace.not_isReal_iff_isComplex.2 (IsTotallyComplex.isComplex v.1))
  have ii : ∀ τ : k →+* ℂ, ((WeilDeligneTheory.R.archimedeanComponentAt τ (x.1, 1) : ℂˣ) : ℂ) = τ e := fun τ => by
    have p1 : ((WeilDeligneTheory.R.archimedeanComponentAt τ x : ℂˣ) : ℂ) = τ e := WeilDeligneTheory.R.archimedeanComponentAt_principal τ e
    rw [split, map_mul, WeilDeligneTheory.R.iAt_fin τ (x := inr (io k e)) rfl, mul_one] at p1
    exact p1
  rw [eq_inv_of_mul_eq_one_right t, al, Units.val_inv_eq_inv_val, Units.coe_prod, ← Finset.prod_inv_distrib]
  refine Finset.prod_congr rfl fun τ _ => ?_
  rw [Units.val_zpow_eq_zpow_val, ii, zpow_neg, inv_inv]

omit [IsCMField k] in
theorem emb_onto' (τ : k →+* ℂ) : ∃ g : GQ, emb k g = τ := emb_onto k τ

theorem glob_one (hk : IsGround C k) (hw : 2 * (p ^ 2 - 1) ∣ w) {e : kˣ} (he : io k e ∈ UnitIdeles₂ k) :
    ∏ τ : k →+* ℂ, τ e ^ D.a τ = 1 := by
  obtain ⟨M, M0, hM⟩ := eta_fin D
  have hM' := congrArg (fun t : ℂˣ => (t : ℂ)) (hM _ he)
  simp only [Units.val_pow_eq_pow_val, Units.val_one, eta_glob D e] at hM'
  refine D.j.symm.injective ?_
  rw [map_one, map_prod]
  simp only [map_zpow₀]
  set z := ∏ τ : k →+* ℂ, D.j.symm (τ e) ^ D.a τ with hz
  have zM : z ^ M = 1 := by
    rw [hz, ← map_one D.j.symm, ← hM', map_pow, map_prod]
    simp only [map_zpow₀]
  have n1 : ∀ τ : k →+* ℂ, ‖D.j.symm (τ e)‖ = 1 := fun τ => by
    have hi := fun v => QuaternionJacquetLanglands.HeckeCharacterExtension₃.mem_unitIdeles_iff₃.1 he v
    refine le_antisymm ?_ ?_
    · exact norm_unit_le (D.j.symm.toRingHom.comp τ) e hi
    · have := norm_unit_le (D.j.symm.toRingHom.comp τ) e⁻¹ fun v => QuaternionJacquetLanglands.HeckeCharacterExtension₃.mem_unitIdeles_iff₃.1 (by rw [map_inv]; exact inv_mem he) v
      rw [Units.val_inv_eq_inv_val, map_inv₀, norm_inv] at this
      exact (inv_le_one₀ (norm_pos_iff.2 ((map_ne_zero _).2 ((map_ne_zero _).2 e.ne_zero)))).1 this
  have one_mod : ‖z - 1‖ < 1 := by
    have key : ∀ τ : k →+* ℂ, ‖D.j.symm (τ e) ^ D.a τ - 1‖ < 1 := fun τ => by
      obtain ⟨g, rfl⟩ := emb_onto' τ
      rw [D.wt]
      obtain ⟨c, rfl⟩ := hw
      have q := Res.lAt_cong hk (D.j.symm.toRingHom.comp (emb k g)) (WeilDeligneTheory.principalIdele₄ k e)
        (by rw [WeilDeligneTheory.R.lAt_principal]; exact n1 _)
      rw [WeilDeligneTheory.R.lAt_principal] at q
      change ‖D.j.symm (emb k g e) ^ (p ^ 2 - 1) - 1‖ < 1 at q
      set y := D.j.symm (emb k g e)
      have hy : ‖y ^ (p ^ 2 - 1)‖ = 1 := by rw [norm_pow, n1, one_pow]
      rw [show ((2 * (p ^ 2 - 1) * c : ℕ) : ℤ) * D.m g = ((p ^ 2 - 1 : ℕ) : ℤ) * (2 * c * D.m g) by push_cast; ring,
        zpow_mul, zpow_natCast]
      have P : ∀ n : ℕ, ‖(y ^ (p ^ 2 - 1)) ^ n - 1‖ < 1 := fun n => by
        simpa using Res.norm_sub_pow_lt q (by simp) n
      obtain ⟨n, hn | hn⟩ := Int.eq_nat_or_neg (2 * c * D.m g)
      · rw [hn, zpow_natCast]; exact P n
      · rw [hn, zpow_neg, zpow_natCast, inv_sub_one_of_norm _ (by rw [norm_pow, hy, one_pow])]
        exact P n
    rw [hz]
    exact prod_sub_one_lt _ _ key
  obtain ⟨i, hi⟩ := exists_pow_prime_pow_eq_one_of_norm_sub_one_lt₂ M0 zM one_mod
  obtain ⟨s, sr, mv⟩ := RootFixingElement.exists_inertia_moving_primitiveRoot C.B
  have fz : s z = z := by
    rw [hz, map_prod]
    simp only [map_zpow₀]
    have := hk.abelian
    have : IsGalois ℚ k := inferInstance
    let γ : k ≃ₐ[ℚ] k := AlgEquiv.restrictNormal (C.B.toZ.loc 1 s) k
    have act : ∀ σ : k →+* PadicHodge.Qp p, ∀ y : k, s (σ y) = σ (γ y) := fun σ y => gal_act hk σ s y
    have inv : ∀ τ : k →+* ℂ, D.a (τ.comp γ.toRingEquiv.toRingHom) = D.a τ := fun τ => by
      obtain ⟨g, rfl⟩ := emb_onto' τ
      rw [← D.fix g s sr]
      refine congrArg D.a (RingHom.ext fun y => ?_)
      exact congrArg Qb.toC (loc_act hk g s y)
    refine Finset.prod_bij' (fun τ _ => τ.comp γ.toRingEquiv.toRingHom) (fun τ _ => τ.comp γ.symm.toRingEquiv.toRingHom)
      (fun _ _ => Finset.mem_univ _) (fun _ _ => Finset.mem_univ _) (fun τ _ => RingHom.ext fun y => by simp)
      (fun τ _ => RingHom.ext fun y => by simp) fun τ _ => ?_
    rw [inv]
    exact congrArg (· ^ D.a τ) (act (D.j.symm.toRingHom.comp τ) e)
  exact fixed_one mv hi fz

theorem exists_phi (hk : IsGround C k) (hw : 2 * (p ^ 2 - 1) ∣ w) : ∃ φ : AutomorphicRepresentationsGL.Hecke k, (∀ x, φ.χ (x, 1) = 1) ∧
    IsOpen {t | φ.χ (1, t) = 1} ∧ ∀ (v : RamanujanSelberg.Pl k) (u : (AdelicSymplecticBasics.Fv k v)ˣ), ‖(u : AdelicSymplecticBasics.Fv k v)‖ = 1 →
      φ.loc v u = (D.η.loc v u)⁻¹ := by
  obtain ⟨B, hB, le, hb⟩ := eta_open D
  obtain ⟨φ, h1, h2, h3⟩ := QuaternionJacquetLanglands.HeckeCharacterExtension₃.exists_heckeCharacter_extension (UnitIdeles₂ k).subtype
    ((D.η.χ.comp (inr.comp (UnitIdeles₂ k).subtype))⁻¹) B hB fun e x b bB h => by
    have hx : io k e ∈ UnitIdeles₂ k := by
      rw [mul_assoc, mul_eq_one_iff_eq_inv] at h
      rw [h]
      exact inv_mem (mul_mem x.2 (le bB))
    have t := congrArg (fun z => D.η.χ (inr z)) h
    simp only [map_mul, map_one, hb b bB, mul_one] at t
    have g1 : D.η.χ (inr (io k e)) = 1 := Units.ext ((eta_glob D e).trans (glob_one D hk hw hx))
    rw [g1, one_mul] at t
    simp [MonoidHom.inv_apply, show ((UnitIdeles₂ k).subtype x) = (x : (AutomorphicRepresentationsGL.FiniteAdeles₄ k)ˣ) from rfl] at t ⊢
    exact t
  refine ⟨φ, h1, h3, fun v u hu => ?_⟩
  have m : (AutomorphicRepresentationsGL.localIdeleEmbedding₂ v u).2 ∈ UnitIdeles₂ k := localIdele_mem_integral_of_norm_eq_one v u hu
  rw [AutomorphicRepresentationsGL.Hecke.loc_apply, AutomorphicRepresentationsGL.Hecke.loc_apply]
  exact h2 ⟨_, m⟩

end ArtinAllFieldsProofs.DeterminantTwistingCharacter.CharacterOnLocalUnits
