import Gln.ArtinConjecture.AllFieldsProofs.EveryField.Automorphy.CohomologyComparison.LevelStatements
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.TotallyComplexCohomology.PrincipalLevel
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical
namespace ArtinAllFieldsProofs.EfAuto.CohomologyComparison
open ArtinAllFields.Ch ArtinAllFields.Cx CategoryTheory

section Gen
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] {N : ℕ}

theorem exists_spherical_action_of_level (L : ArithmeticGroupCohomology.Level ℂ (ArithmeticGroupCohomology.GLa E N)) (S : Finset (AdelicSymplecticBasics.Pl E))
    (hK : ∀ v ∉ S, ∀ x ∈ L.K, ArithmeticGroupCohomology.localComponentGL v x ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin N))
    (hL : ∀ v ∉ S, ∀ k ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin N), ArithmeticGroupCohomology.localToAdelicGL v k ∈ L.K)
    (hχ : ∀ x, L.χ x = 1) : ∃ a : L.Act (AutomorphicCohomology.TS S N), AutomorphicCohomology.IsSph a := by
  have hres : ∀ v ∉ S, L.res (ArithmeticGroupCohomology.localToAdelicGL v) = ArithmeticGroupCohomology.Level.triv ℂ (SymplecticTransfer.IntegralGLSubgroup v (Fin N)) := fun v hv => by
    refine ArtinGaloisProofs.t5_step.PrincipalLevelLocalComponents.level_eq _ _ (Subgroup.ext fun x => ⟨fun h => ?_, fun h => hL v hv x h⟩) fun k => hχ _
    have := hK v hv _ h
    rwa [ArtinGaloisProofs.t5_step.PrincipalLevelLocalComponents.cmp_loc] at this
  have hf : ∀ v ∉ S, ∀ x ∈ L.K, ∃ k, ArithmeticGroupCohomology.localToAdelicGL v k ∈ L.K ∧ ∀ h, Commute (x * (ArithmeticGroupCohomology.localToAdelicGL v k)⁻¹) (ArithmeticGroupCohomology.localToAdelicGL v h) :=
    fun v hv x hx => ⟨ArithmeticGroupCohomology.localComponentGL v x, hL v hv _ (hK v hv x hx), fun h => ArtinGaloisProofs.t5_step.PrincipalLevelLocalComponents.comm_of (by
      rw [map_mul, map_inv, ArtinGaloisProofs.t5_step.PrincipalLevelLocalComponents.cmp_loc, mul_inv_cancel]) h⟩
  have pl : ∀ v ∉ S, ∀ k k' : ℕ, _ := fun v hv k k' => ArtinGaloisProofs.t5_step.PrincipalLevelLocalComponents.place (N := N) L v (hf v hv) (hres v hv)
    (UnitaryTraceFormula.tk v N k) (UnitaryTraceFormula.tk v N k') (ArtinGaloisProofs.t5_step.PrincipalLevelLocalComponents.heckeElement_isDiag v k) (ArtinGaloisProofs.t5_step.PrincipalLevelLocalComponents.heckeElement_isDiag v k')
  let o : {v : AdelicSymplecticBasics.Pl E // v ∉ S} × Fin N → MonoidAlgebra ℂ (ArithmeticGroupCohomology.GLa E N) := fun p =>
    ArithmeticGroupCohomology.dbl ℂ (ArithmeticGroupCohomology.localToAdelicGL p.1.1) (SymplecticTransfer.IntegralGLSubgroup p.1.1 (Fin N)) (UnitaryTraceFormula.tk p.1.1 N (p.2.val + 1))
  have mem : ∀ p, o p ∈ L.hecke := fun p => (pl p.1.1 p.1.2 _ (p.2.val + 1)).1
  have comm : ∀ p p', o p * o p' - o p' * o p ∈ L.ideal := fun p p' => by
    obtain ⟨⟨v, hv⟩, i⟩ := p
    obtain ⟨⟨v', hv'⟩, i'⟩ := p'
    by_cases e : v = v'
    · subst e
      exact (pl v hv (i.val + 1) (i'.val + 1)).2
    · show ArithmeticGroupCohomology.dbl ℂ (ArithmeticGroupCohomology.localToAdelicGL v) _ _ * ArithmeticGroupCohomology.dbl ℂ (ArithmeticGroupCohomology.localToAdelicGL v') _ _ - ArithmeticGroupCohomology.dbl ℂ (ArithmeticGroupCohomology.localToAdelicGL v') _ _ * ArithmeticGroupCohomology.dbl ℂ (ArithmeticGroupCohomology.localToAdelicGL v) _ _ ∈ L.ideal
      rw [ArtinGaloisProofs.t5_step.PrincipalLevelLocalComponents.dbl_map _ _ _ (ArtinGaloisProofs.t5_step.PrincipalLevelLocalComponents.orb_fin v _ (ArtinGaloisProofs.t5_step.PrincipalLevelLocalComponents.heckeElement_isDiag v _)),
        ArtinGaloisProofs.t5_step.PrincipalLevelLocalComponents.dbl_map _ _ _ (ArtinGaloisProofs.t5_step.PrincipalLevelLocalComponents.orb_fin v' _ (ArtinGaloisProofs.t5_step.PrincipalLevelLocalComponents.heckeElement_isDiag v' _)),
        ArtinGaloisProofs.t5_step.PrincipalLevelLocalComponents.mapDomain_mul_mapDomain_comm₅ _ _ (fun a b => ArtinGaloisProofs.t5_step.PrincipalLevelLocalComponents.loc_comm (Ne.symm e) a b), sub_self]
      exact zero_mem _
  obtain ⟨a, -, ha⟩ := (ArithmeticGroupCohomology.actMk ℂ (ArithmeticGroupCohomology.GLa E N) _ L).1 o mem comm
  refine ⟨a, fun p => ?_⟩
  show a.op (MvPolynomial.X p) - o p ∈ L.ideal
  rw [ha p, sub_self]
  exact zero_mem _

end Gen

section Cmp
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] {N : ℕ}

theorem ev_idem_eq_ite (T : Set (Pl E)) (v : AdelicSymplecticBasics.Pl E) :
    AutomorphicRepresentationsGL.ev v (ArtinSoluble.Z.K.idem T) = if v ∈ T then 1 else 0 := by
  split_ifs with h
  · show (if v ∈ T then (1 : AdelicSymplecticBasics.Fv E v) else 0) = 1
    rw [if_pos h]
  · show (if v ∈ T then (1 : AdelicSymplecticBasics.Fv E v) else 0) = 0
    rw [if_neg h]

theorem componentGL_val_apply (v : AdelicSymplecticBasics.Pl E) (g : GA E N) (i j : Fin N) :
    (ArithmeticGroupCohomology.localComponentGL v g).val i j = AutomorphicRepresentationsGL.ev v (g.val i j) := rfl

theorem mix_val_eq_idem_smul_add (T : Set (Pl E)) (a b : GA E N) :
    (mix T (a, b)).val = ArtinSoluble.Z.K.idem T • a.val + ArtinSoluble.Z.K.idem Tᶜ • b.val := rfl

theorem componentGL_mix (T : Set (Pl E)) (a b : GA E N) (v : AdelicSymplecticBasics.Pl E) :
    ArithmeticGroupCohomology.localComponentGL v (mix T (a, b)) = if v ∈ T then ArithmeticGroupCohomology.localComponentGL v a else ArithmeticGroupCohomology.localComponentGL v b := by
  ext i j
  have e1 := ev_idem_eq_ite T v
  have e2 := ev_idem_eq_ite Tᶜ v
  split_ifs with h
  · rw [componentGL_val_apply, componentGL_val_apply, mix_val_eq_idem_smul_add, Matrix.add_apply, Matrix.smul_apply,
      Matrix.smul_apply, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul, e1, e2, if_pos h,
      if_neg (fun h' => h' h), one_mul, zero_mul, add_zero]
  · rw [componentGL_val_apply, componentGL_val_apply, mix_val_eq_idem_smul_add, Matrix.add_apply, Matrix.smul_apply,
      Matrix.smul_apply, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul, e1, e2, if_neg h,
      if_pos (show v ∈ Tᶜ from h), one_mul, zero_mul, zero_add]

end Cmp

section Lev
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] {N : ℕ}

theorem componentGL_part (T : Set (Pl E)) (g : GA E N) (v : AdelicSymplecticBasics.Pl E) :
    ArithmeticGroupCohomology.localComponentGL v (part T g) = if v ∈ T then ArithmeticGroupCohomology.localComponentGL v g else 1 := by
  rw [show part T g = mix T (g, 1) from rfl, componentGL_mix, map_one]

theorem componentGL_contra_eq_one (v : AdelicSymplecticBasics.Pl E) (g : GA E N) (h : ArithmeticGroupCohomology.localComponentGL v g = 1) :
    ArithmeticGroupCohomology.localComponentGL v (contra g) = 1 := by
  have hi : ArithmeticGroupCohomology.localComponentGL v g⁻¹ = 1 := by rw [map_inv, h, inv_one]
  have key : (contra g).val = (g⁻¹ : GA E N).val.transpose := rfl
  refine Units.ext (Matrix.ext fun i j => ?_)
  have := congrArg (fun x : GL (Fin N) (AdelicSymplecticBasics.Fv E v) => x.val j i) hi
  simp only [componentGL_val_apply] at this
  rw [componentGL_val_apply, key, Matrix.transpose_apply, this]
  simp [Matrix.one_apply, eq_comm]

theorem componentGL_nat_of_notMem {p : ℕ} (X : Side p E) (g : GA E N) (v : AdelicSymplecticBasics.Pl E) (hv : v ∉ X.P) :
    ArithmeticGroupCohomology.localComponentGL v (X.nat g) = ArithmeticGroupCohomology.localComponentGL v g := by
  rw [show X.nat g = mix X.P (contra g, g) from rfl, componentGL_mix, if_neg hv]

end Lev

section Cong
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] {N : ℕ}

theorem ev_one_apply_eq_one_apply (v : AdelicSymplecticBasics.Pl E) (i j : Fin N) :
    AutomorphicRepresentationsGL.ev v ((1 : Matrix (Fin N) (Fin N) (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) i j) = (1 : Matrix (Fin N) (Fin N) (AdelicSymplecticBasics.Fv E v)) i j := by
  rw [Matrix.one_apply, Matrix.one_apply]
  split_ifs <;> simp

theorem localGL_val_apply (v : AdelicSymplecticBasics.Pl E) (g : GL (Fin N) (AdelicSymplecticBasics.Fv E v)) (i j : Fin N) :
    (ArithmeticGroupCohomology.localToAdelicGL v g).val i j = AutomorphicRepresentationsGL.upd v ((1 : Matrix (Fin N) (Fin N) (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) i j) (g.val i j) := rfl

theorem valued_natCast_eq_one_of_notMem (p : ℕ) (v : AdelicSymplecticBasics.Pl E) (hv : (p : NumberField.RingOfIntegers E) ∉ v.asIdeal) :
    Valued.v (p : AdelicSymplecticBasics.Fv E v) = 1 := by
  have h1 : (((p : E) : AdelicSymplecticBasics.Fv E v)) = (p : AdelicSymplecticBasics.Fv E v) := by
    rw [← map_natCast (algebraMap E (AdelicSymplecticBasics.Fv E v)) p]
    rfl
  rw [← h1, DerivedPatching.FractionalIdealFiniteness.val_coe v (p : E),
    show (p : E) = algebraMap (NumberField.RingOfIntegers E) E (p : NumberField.RingOfIntegers E) by simp,
    IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap,
    (IsDedekindDomain.HeightOneSpectrum.intValuation_eq_one_iff_mem_primeCompl v _).mpr hv]

theorem mem_cong_of_integral_of_sub_one (p : ℕ) (c : GA E N) (h1 : ∀ i j, c.val i j ∈ ArtinSoluble.Z.K.Ad.integralFiniteAdeles₈ E)
    (h2 : ∀ i j, (c⁻¹ : GA E N).val i j ∈ ArtinSoluble.Z.K.Ad.integralFiniteAdeles₈ E)
    (h3 : ∀ i j, ∃ r ∈ ArtinSoluble.Z.K.Ad.integralFiniteAdeles₈ E, c.val i j - (1 : Matrix (Fin N) (Fin N) (Af E)) i j = r * (p : Af E)) :
    c ∈ cong p E N := by
  let M : Matrix (Fin N) (Fin N) (ArtinSoluble.Z.K.Ad.integralFiniteAdeles₈ E) := fun i j => ⟨c.val i j, h1 i j⟩
  let M' : Matrix (Fin N) (Fin N) (ArtinSoluble.Z.K.Ad.integralFiniteAdeles₈ E) := fun i j => ⟨(c⁻¹ : GA E N).val i j, h2 i j⟩
  have hM : M.map (ArtinSoluble.Z.K.Ad.integralFiniteAdeles₈ E).subtype = c.val := rfl
  have hM' : M'.map (ArtinSoluble.Z.K.Ad.integralFiniteAdeles₈ E).subtype = (c⁻¹ : GA E N).val := rfl
  have inj : Function.Injective (fun A : Matrix (Fin N) (Fin N) (ArtinSoluble.Z.K.Ad.integralFiniteAdeles₈ E) => A.map (ArtinSoluble.Z.K.Ad.integralFiniteAdeles₈ E).subtype) :=
    Matrix.map_injective Subtype.val_injective
  have e1 : M * M' = 1 := inj (by
    show (M * M').map (ArtinSoluble.Z.K.Ad.integralFiniteAdeles₈ E).subtype = (1 : Matrix (Fin N) (Fin N) (ArtinSoluble.Z.K.Ad.integralFiniteAdeles₈ E)).map (ArtinSoluble.Z.K.Ad.integralFiniteAdeles₈ E).subtype
    rw [Matrix.map_mul, hM, hM', Matrix.map_one _ (map_zero _) (map_one _)]
    exact c.mul_inv)
  have e2 : M' * M = 1 := inj (by
    show (M' * M).map (ArtinSoluble.Z.K.Ad.integralFiniteAdeles₈ E).subtype = (1 : Matrix (Fin N) (Fin N) (ArtinSoluble.Z.K.Ad.integralFiniteAdeles₈ E)).map (ArtinSoluble.Z.K.Ad.integralFiniteAdeles₈ E).subtype
    rw [Matrix.map_mul, hM, hM', Matrix.map_one _ (map_zero _) (map_one _)]
    exact c.inv_mul)
  let u : GL (Fin N) (ArtinSoluble.Z.K.Ad.integralFiniteAdeles₈ E) := ⟨M, M', e1, e2⟩
  refine ⟨u, ?_, Units.ext hM⟩
  rw [SetLike.mem_coe, MonoidHom.mem_ker]
  refine Units.ext (Matrix.ext fun i j => ?_)
  show Ideal.Quotient.mk _ (M i j) = (1 : Matrix (Fin N) (Fin N) (_ ⧸ Ideal.span {(p : ArtinSoluble.Z.K.Ad.integralFiniteAdeles₈ E)})) i j
  have e3 : (1 : Matrix (Fin N) (Fin N) (_ ⧸ Ideal.span {(p : ArtinSoluble.Z.K.Ad.integralFiniteAdeles₈ E)})) i j =
      Ideal.Quotient.mk _ ((1 : Matrix (Fin N) (Fin N) (ArtinSoluble.Z.K.Ad.integralFiniteAdeles₈ E)) i j) := by
    rw [Matrix.one_apply, Matrix.one_apply]
    split_ifs <;> simp
  rw [e3, Ideal.Quotient.eq, Ideal.mem_span_singleton']
  obtain ⟨r, hr, e⟩ := h3 i j
  refine ⟨⟨r, hr⟩, Subtype.ext ?_⟩
  have e4 : (((1 : Matrix (Fin N) (Fin N) (ArtinSoluble.Z.K.Ad.integralFiniteAdeles₈ E)) i j : ArtinSoluble.Z.K.Ad.integralFiniteAdeles₈ E) : Af E) =
      (1 : Matrix (Fin N) (Fin N) (Af E)) i j := by
    rw [Matrix.one_apply, Matrix.one_apply]
    split_ifs <;> simp
  push_cast
  rw [e4, ← e]

theorem cmp_cong (p : ℕ) (v : AdelicSymplecticBasics.Pl E) (c : GA E N) (hc : c ∈ cong p E N) :
    ArithmeticGroupCohomology.localComponentGL v c ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin N) := by
  obtain ⟨u, -, rfl⟩ := hc
  refine Subgroup.subset_closure ⟨fun i j => ?_, fun i j => ?_⟩
  · rw [UnitarySimilitudeShimura.B1.norm_le_one_iff]
    exact (u.val i j).2 v
  · rw [← map_inv, UnitarySimilitudeShimura.B1.norm_le_one_iff]
    exact ((u⁻¹).val i j).2 v

end Cong

section Loc
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] {N : ℕ}

theorem update_mem_ints_of_valued_le_one (v : AdelicSymplecticBasics.Pl E) (a : AutomorphicRepresentationsGL.FiniteAdeles₄ E) (x : AdelicSymplecticBasics.Fv E v) (ha : a ∈ ArtinSoluble.Z.K.Ad.integralFiniteAdeles₈ E)
    (hx : Valued.v x ≤ 1) : AutomorphicRepresentationsGL.upd v a x ∈ ArtinSoluble.Z.K.Ad.integralFiniteAdeles₈ E := fun w => by
  show Valued.v (AutomorphicRepresentationsGL.ev w (AutomorphicRepresentationsGL.upd v a x)) ≤ 1
  by_cases h : w = v
  · subst h
    rw [AutomorphicRepresentationsGL.ev_update_self]
    exact hx
  · rw [AutomorphicRepresentationsGL.ev_update_ne h]
    exact ha w

theorem one_apply_mem_ints (i j : Fin N) : (1 : Matrix (Fin N) (Fin N) (AutomorphicRepresentationsGL.FiniteAdeles₄ E)) i j ∈ ArtinSoluble.Z.K.Ad.integralFiniteAdeles₈ E := by
  rw [Matrix.one_apply]
  split_ifs
  · exact (ArtinSoluble.Z.K.Ad.integralFiniteAdeles₈ E).one_mem
  · exact (ArtinSoluble.Z.K.Ad.integralFiniteAdeles₈ E).zero_mem

theorem localGL_mem_cong (p : ℕ) [Fact p.Prime] (v : AdelicSymplecticBasics.Pl E) (hv : (p : NumberField.RingOfIntegers E) ∉ v.asIdeal)
    (g : GL (Fin N) (AdelicSymplecticBasics.Fv E v)) (hg : SymplecticTransfer.IsIntegralMatrix₃ v (g : Matrix (Fin N) (Fin N) (AdelicSymplecticBasics.Fv E v)))
    (hg' : SymplecticTransfer.IsIntegralMatrix₃ v ((g⁻¹ : GL (Fin N) (AdelicSymplecticBasics.Fv E v)) : Matrix (Fin N) (Fin N) (AdelicSymplecticBasics.Fv E v))) :
    ArithmeticGroupCohomology.localToAdelicGL v g ∈ cong p E N := by
  have := SymplecticTransfer.localField_charZero v
  have hp0 : (p : AdelicSymplecticBasics.Fv E v) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have hvp := valued_natCast_eq_one_of_notMem p v hv
  refine mem_cong_of_integral_of_sub_one p _ (fun i j => ?_) (fun i j => ?_) (fun i j => ?_)
  · rw [localGL_val_apply]
    exact update_mem_ints_of_valued_le_one v _ _ (one_apply_mem_ints i j) ((UnitarySimilitudeShimura.B1.norm_le_one_iff _).1 (hg i j))
  · rw [← map_inv, localGL_val_apply]
    exact update_mem_ints_of_valued_le_one v _ _ (one_apply_mem_ints i j) ((UnitarySimilitudeShimura.B1.norm_le_one_iff _).1 (hg' i j))
  · have hd : Valued.v (g.val i j - (1 : Matrix (Fin N) (Fin N) (AdelicSymplecticBasics.Fv E v)) i j) ≤ 1 := by
      refine (Valuation.map_sub _ _ _).trans (max_le ((UnitarySimilitudeShimura.B1.norm_le_one_iff _).1 (hg i j)) ?_)
      rw [Matrix.one_apply]
      split_ifs <;> simp
    refine ⟨AutomorphicRepresentationsGL.upd v 0 ((g.val i j - (1 : Matrix (Fin N) (Fin N) (AdelicSymplecticBasics.Fv E v)) i j) * (p : AdelicSymplecticBasics.Fv E v)⁻¹),
      update_mem_ints_of_valued_le_one v _ _ (ArtinSoluble.Z.K.Ad.integralFiniteAdeles₈ E).zero_mem ?_, ?_⟩
    · rw [map_mul, map_inv₀, hvp, inv_one, mul_one]
      exact hd
    · refine ArtinSoluble.Z.K.Ad.ev_ext fun w => ?_
      change AutomorphicRepresentationsGL.ev w _ = AutomorphicRepresentationsGL.ev w _
      rw [localGL_val_apply, map_sub, map_mul, map_natCast]
      by_cases h : w = v
      · subst h
        rw [AutomorphicRepresentationsGL.ev_update_self, AutomorphicRepresentationsGL.ev_update_self, ev_one_apply_eq_one_apply, inv_mul_cancel_right₀ hp0]
      · rw [AutomorphicRepresentationsGL.ev_update_ne h, AutomorphicRepresentationsGL.ev_update_ne h, map_zero, zero_mul, sub_self]

theorem loc_cong (p : ℕ) [Fact p.Prime] (v : AdelicSymplecticBasics.Pl E) (hv : (p : NumberField.RingOfIntegers E) ∉ v.asIdeal)
    (k : GL (Fin N) (AdelicSymplecticBasics.Fv E v)) (hk : k ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin N)) : ArithmeticGroupCohomology.localToAdelicGL v k ∈ cong p E N := by
  have : SymplecticTransfer.IntegralGLSubgroup v (Fin N) ≤ (cong p E N).comap (ArithmeticGroupCohomology.localToAdelicGL v) :=
    (Subgroup.closure_le _).2 fun g hg => localGL_mem_cong p v hv g hg.1 hg.2
  exact this hk

end Loc

theorem sphExistJ_holds : SphExistJ := by
  intro p N _ E _ X T J Sj hT hCO hS
  have hPT : ∀ w, w ∈ X.P → w ∈ T := fun w hw => by
    obtain ⟨θ, n, -, -, hP⟩ := X.quad
    rw [hP] at hw
    exact (hT w).2 hw.1
  have hvT : ∀ v : AdelicSymplecticBasics.Pl E, v ∉ Sj → v ∉ T := fun v hv h => hv (hS v h)
  have hvP : ∀ v : AdelicSymplecticBasics.Pl E, v ∉ Sj → v ∉ X.P := fun v hv h => hvT v hv (hPT v h)
  refine exists_spherical_action_of_level (dualTwistLevel (N := N) X T J) Sj (fun v hv x hx => ?_) (fun v hv k hk => ?_) (fun _ => rfl)
  · obtain ⟨y, hy, rfl⟩ := Subgroup.mem_map.1 hx
    rw [componentGL_nat_of_notMem X y v (hvP v hv)]
    have hle : J ⊔ (cong p E N).map (part Tᶜ) ≤ (SymplecticTransfer.IntegralGLSubgroup v (Fin N)).comap (ArithmeticGroupCohomology.localComponentGL v) := by
      refine sup_le (fun j hj => ?_) ((Subgroup.map_le_iff_le_comap).2 fun c hc => ?_)
      · show ArithmeticGroupCohomology.localComponentGL v j ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin N)
        rw [← hCO.at_ j hj, componentGL_part, if_neg (hvT v hv)]
        exact one_mem _
      · show ArithmeticGroupCohomology.localComponentGL v (part Tᶜ c) ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin N)
        rw [componentGL_part, if_pos (show v ∈ Tᶜ from hvT v hv)]
        exact cmp_cong p v c hc
    exact hle hy
  · have hp : (p : NumberField.RingOfIntegers E) ∉ v.asIdeal := fun h => hvT v hv ((hT v).2 h)
    have e1 : part Tᶜ (ArithmeticGroupCohomology.localToAdelicGL v k) = ArithmeticGroupCohomology.localToAdelicGL v k := ArtinGaloisProofs.t5_step.PrincipalLevelLocalComponents.gl_ext fun w => by
      rw [componentGL_part]
      split_ifs with h
      · rfl
      · have hw : w ≠ v := fun e => h (e ▸ hvT v hv)
        rw [ArtinGaloisProofs.t5_step.PrincipalLevelLocalComponents.cmp_loc_ne hw]
    have e2 : X.nat (ArithmeticGroupCohomology.localToAdelicGL v k) = ArithmeticGroupCohomology.localToAdelicGL v k := ArtinGaloisProofs.t5_step.PrincipalLevelLocalComponents.gl_ext fun w => by
      rw [show X.nat (ArithmeticGroupCohomology.localToAdelicGL v k) = mix X.P (contra (ArithmeticGroupCohomology.localToAdelicGL v k), ArithmeticGroupCohomology.localToAdelicGL v k) from rfl, componentGL_mix]
      split_ifs with h
      · have hw : w ≠ v := fun e => hvP v hv (e ▸ h)
        rw [componentGL_contra_eq_one w _ (ArtinGaloisProofs.t5_step.PrincipalLevelLocalComponents.cmp_loc_ne hw k), ArtinGaloisProofs.t5_step.PrincipalLevelLocalComponents.cmp_loc_ne hw]
      · rfl
    refine Subgroup.mem_map.2 ⟨ArithmeticGroupCohomology.localToAdelicGL v k, Subgroup.mem_sup_right (Subgroup.mem_map.2
      ⟨ArithmeticGroupCohomology.localToAdelicGL v k, loc_cong p v hp k hk, e1⟩), e2⟩

end ArtinAllFieldsProofs.EfAuto.CohomologyComparison
