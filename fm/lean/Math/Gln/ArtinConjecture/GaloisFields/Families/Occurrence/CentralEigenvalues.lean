import Gln.ArtinConjecture.GaloisFields.Statements.CohomologyComparison.HeckeOperators
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.GaloisFields.Families.LevelComparison.NebentypusKernelLevels
import Gln.ArtinConjecture.GaloisFields.ClassFieldTheory.UnitImage.ClassNumberPower
import Gln.ArtinConjecture.GaloisFields.Families.Occurrence.ProductLevel
import Gln.ArtinConjecture.GaloisFields.Families.Occurrence.CentralActionOnCohomology
set_option autoImplicit false
set_option linter.unusedSectionVars false
open NumberField IsDedekindDomain CategoryTheory
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.ProductLevelOccurrence
open ArtinGalois.Fam
open DworkFamily.St (Fld Qb Zb Ql)

def sc {R : Type} [CommRing R] (m : ℕ) : Rˣ →* GL (Fin m) R := Units.map (Matrix.scalar (Fin m)).toMonoidHom

theorem sc_val {R : Type} [CommRing R] {m : ℕ} (c : Rˣ) : (sc m c).val = Matrix.diagonal fun _ => (c : R) := rfl

theorem sc_comm {R : Type} [CommRing R] {m : ℕ} (c : Rˣ) (g : GL (Fin m) R) : sc m c * g = g * sc m c :=
  Units.ext (Matrix.scalar_commute (c : R) (fun _ => Commute.all _ _) g.val)

theorem sc_map {R R' : Type} [CommRing R] [CommRing R'] {m : ℕ} (φ : R →+* R') (c : Rˣ) :
    Matrix.GeneralLinearGroup.map φ (sc m c) = sc m (Units.map φ.toMonoidHom c) := by
  apply Units.ext
  show (sc m c).val.map φ = _
  rw [sc_val, sc_val, Matrix.diagonal_map (map_zero φ)]
  rfl

theorem th_sc {R : Type} [CommRing R] {m : ℕ} (c : Rˣ) : inverseTransposeHom₄ (sc m c) = sc m c⁻¹ := by
  apply Units.ext
  show (sc m c)⁻¹.val.transpose = _
  rw [← map_inv, sc_val, Matrix.diagonal_transpose]

theorem tensorPowerDetRep_sc {L : Type} [Field L] (n m k : ℕ) (c : Lˣ) :
    tensorPowerDetRep L n m k (sc n c) = ((c : L) ^ m * ((c : L) ^ n) ^ (-(k : ℤ))) • LinearMap.id := by
  apply PiTensorProduct.ext
  ext f
  simp only [LinearMap.compMultilinearMap_apply, LinearMap.smul_apply, LinearMap.id_apply]
  unfold tensorPowerDetRep
  simp only [MonoidHom.comp_apply, PiTensorProduct.mapMonoidHom_apply, PiTensorProduct.map_tprod]
  have hs := (PiTensorProduct.tprod L).map_smul_univ
    (Sum.elim (fun _ : Fin m => (c : L)) fun _ : Unit => ((c : L) ^ n) ^ (-(k : ℤ))) f
  rw [Fintype.prod_sum_type] at hs
  simp only [Sum.elim_inl, Sum.elim_inr, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    Fintype.card_unit, pow_one] at hs
  rw [← hs]
  congr 1
  funext j
  rcases j with j | j
  · show Matrix.toLin' (sc n c).val (f (.inl j)) = _
    exact funext fun i => Matrix.mulVec_diagonal (fun _ => (c : L)) (show Fin n → L from f (.inl j)) i
  · show (((Matrix.GeneralLinearGroup.det (sc n c)) ^ (-(k : ℤ)) : Lˣ) : L) • (f (.inr j)) = _
    rw [Units.val_zpow_eq_zpow_val, Matrix.GeneralLinearGroup.val_det_apply, sc_val, Matrix.det_diagonal,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rfl

theorem weyl_sc {L : Type} [Field L] [CharZero L] {n : ℕ} {a : Fin n → ℤ} (W : WeylData L n a) (ha : ∑ i, a i = 0)
    (c : Lˣ) : W.ξ (sc n c) = 1 := by
  have h := W.lw (sc n c) fun i j hij => by rw [sc_val, Matrix.diagonal_apply_ne _ hij.ne]
  rw [tensorPowerDetRep_sc, LinearMap.smul_apply, LinearMap.id_apply] at h
  simp only [sc_val, Matrix.diagonal_apply_eq] at h
  have hp : ∀ s : Finset (Fin n), (∏ i ∈ s, (c : L) ^ a i) = (c : L) ^ (∑ i ∈ s, a i) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert x s hx ih => rw [Finset.prod_insert hx, Finset.sum_insert hx, zpow_add₀ c.ne_zero, ih]
  rw [hp, ha, zpow_zero, one_smul] at h
  have h1 := sub_eq_zero.2 h
  nth_rewrite 2 [← one_smul L W.v] at h1
  rw [← sub_smul, smul_eq_zero, or_iff_left W.ne, sub_eq_zero] at h1
  show tensorPowerDetRep L n W.m W.k (sc n c) = 1
  rw [tensorPowerDetRep_sc, h1, one_smul]
  rfl

variable {B : Base} {D : Datum B}

theorem basic_sum (τ : D.F →+* Ql B.p) : ∑ i, (basic D).l τ i = 0 := by
  have h : ∀ m : ℕ, 2 * (∑ i ∈ Finset.range m, (i : ℤ)) = (m : ℤ) * (m - 1) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih => rw [Finset.sum_range_succ, mul_add, ih]; push_cast; ring
  have h2 : ∑ i : Fin B.p, ((B.b : ℤ) - i.val) = 0 := by
    rw [Fin.sum_univ_eq_sum_range (fun i => (B.b : ℤ) - (i : ℤ)) B.p, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_range, nsmul_eq_mul]
    have := h B.p
    have hp : (B.p : ℤ) = 2 * B.b + 1 := by exact_mod_cast B.hp
    rw [hp] at this ⊢
    nlinarith
  show ∑ i : Fin B.p, ((B.b : ℤ) - i.val - B.κ * ((B.b : ℤ) - i.val)) = 0
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, h2, mul_zero, sub_zero]

theorem sigma_sc {V : Type} [AddCommGroup V] [Module ℂ V] {σ : Representation ℂ (GL (Fin D.N) D.K) V}
    (hσ : ArtinGalois.CuspidalCohomologyInputs.SigOfV D (basic D) σ) (c : D.Kˣ) : σ (sc D.N c) = 1 := by
  obtain ⟨W, e, -, he⟩ := hσ
  have hW : weylModuleRationalRepresentation D W (sc D.N c) = 1 := by
    show (PiTensorProduct.mapMonoidHom (R := Ql B.p) (s := fun i : Fac D => TensorPowerDetModel (Ql B.p) D.N (W i.tau).m))
      (fun i : Fac D => (W i.tau).ξ (embeddingFactorHom D i (diagonalPadicEmbedding D (sc D.N c)))) = 1
    have : (fun i : Fac D => (W i.tau).ξ (embeddingFactorHom D i (diagonalPadicEmbedding D (sc D.N c)))) = 1 := by
      funext i
      have hh : ∃ d, embeddingFactorHom D i (diagonalPadicEmbedding D (sc D.N c)) = sc D.N d := by
        have h0 : Matrix.GeneralLinearGroup.map i.2.1 (diagonalPadicEmbedding D (sc D.N c) i.1) =
            sc D.N (Units.map i.2.1.toMonoidHom (Units.map (algebraMap D.K (i.1.1.adicCompletion D.K)).toMonoidHom c)) := by
          show Matrix.GeneralLinearGroup.map i.2.1 (Matrix.GeneralLinearGroup.map _ (sc D.N c)) = _
          rw [sc_map, sc_map]
        unfold embeddingFactorHom
        split_ifs
        · exact ⟨_, h0⟩
        · exact ⟨_, (congrArg inverseTransposeHom₄ h0).trans (th_sc _)⟩
      obtain ⟨d, hd⟩ := hh
      rw [hd]
      exact weyl_sc _ (basic_sum _) d
    rw [this, map_one]
  refine LinearMap.ext fun v => e.injective (Subtype.ext ?_)
  rw [he, hW]
  rfl

theorem exists_pow {U' : Subgroup (FiniteAdelicGL₁₁ D)} {Uw : ∀ w : RamanujanSelberg.Pl D.K, Subgroup (GL (Fin D.N) (w.adicCompletion D.K))}
    {S : Set (RamanujanSelberg.Pl D.K)} (hL : ArtinGalois.CuspidalCohomologyInputs.Lev D U' Uw S) {z : FiniteAdelicGL₁₁ D} (hz : ∀ u, atW D u z ∈ RamanujanSelberg.KO u D.N) :
    ∃ m, 0 < m ∧ z ^ m ∈ U' := by
  obtain ⟨hP, hS, hKO, hoc, -⟩ := hL
  have h : ∀ u, ∃ m, 0 < m ∧ atW D u z ^ m ∈ Uw u := by
    intro u
    have he : (RamanujanSelberg.KO u D.N : Set (GL (Fin D.N) (u.adicCompletion D.K))) =
        (ArtinGaloisProofs.DoubleCosetLeftReps.IntegralGeneralLinear₄ u D.N : Set (GL (Fin D.N) (u.adicCompletion D.K))) := by
      ext g
      rw [SetLike.mem_coe, ArtinGaloisProofs.NebentypusLocalLevels.mem_maximalCompact_iff_mem_integralGL₂]
      constructor
      · exact fun h => ⟨fun i j => (HeightOneSpectrum.mem_adicCompletionIntegers _ _ _).2 (h.1 i j),
          fun i j => (HeightOneSpectrum.mem_adicCompletionIntegers _ _ _).2 (h.2 i j)⟩
      · exact fun h => ⟨fun i j => (HeightOneSpectrum.mem_adicCompletionIntegers _ _ _).1 (h.1 i j),
          fun i j => (HeightOneSpectrum.mem_adicCompletionIntegers _ _ _).1 (h.2 i j)⟩
    have : CompactSpace (RamanujanSelberg.KO u D.N) :=
      isCompact_iff_compactSpace.1 (he ▸ (ArtinGaloisProofs.DoubleCosetLeftReps.isOpen_and_isCompact_KO (v := u) (n := D.N)).2)
    have ho : IsOpen (((Uw u).subgroupOf (RamanujanSelberg.KO u D.N) : Subgroup (RamanujanSelberg.KO u D.N)) : Set (RamanujanSelberg.KO u D.N)) :=
      (hoc u).1.preimage continuous_subtype_val
    have := ((Uw u).subgroupOf (RamanujanSelberg.KO u D.N)).quotient_finite_of_isOpen ho
    obtain ⟨m, hm, -, hmem⟩ :=
      ((Uw u).subgroupOf (RamanujanSelberg.KO u D.N)).exists_pow_mem_of_index_ne_zero Subgroup.index_ne_zero_of_finite ⟨_, hz u⟩
    exact ⟨m, hm, hmem⟩
  choose m hm0 hm using h
  refine ⟨∏ u ∈ hS.toFinset, m u, Finset.prod_pos fun u _ => hm0 u,
    (hP.1 _).2 fun u => ⟨atW D u (z ^ ∏ u ∈ hS.toFinset, m u), ?_, rfl⟩⟩
  show atW D u (z ^ _) ∈ Uw u
  rw [map_pow]
  by_cases hu : u ∈ S
  · obtain ⟨d, hd⟩ := Finset.dvd_prod_of_mem m (hS.mem_toFinset.2 hu)
    rw [hd, pow_mul]
    exact pow_mem (hm u) d
  · rw [hKO u hu]
    exact pow_mem (hz u) _

theorem localComponent_of_isLoc_central {w : RamanujanSelberg.Pl D.K} {ϖ : (w.adicCompletion D.K)ˣ} {t : FiniteAdelicGL₁₁ D} (ht : ArtinGalois.CohomologicalHeckeSystems.IsLoc D w D.N ϖ t) :
    atW D w t = sc D.N ϖ ∧ ∀ u, u ≠ w → atW D u t = 1 := by
  refine ⟨Units.ext (Matrix.ext fun a b => ?_), fun u hu => Units.ext (Matrix.ext fun a b => ?_)⟩
  · refine (ht a b w).trans ?_
    rw [sc_val, Matrix.diagonal_apply, dif_pos ⟨rfl, a.isLt⟩]
  · refine (ht a b u).trans ?_
    rw [Units.val_one, Matrix.one_apply, dif_neg fun h => hu h.1]

theorem atW_iK_scalar (c : D.Kˣ) (u : RamanujanSelberg.Pl D.K) :
    atW D u (iK D (sc D.N c)) = sc D.N (Units.map (algebraMap D.K (u.adicCompletion D.K)).toMonoidHom c) := by
  exact (congrArg (atW D u) (sc_map _ c)).trans (sc_map _ _)

theorem t_pow {U' : Subgroup (FiniteAdelicGL₁₁ D)} {Uw : ∀ w : RamanujanSelberg.Pl D.K, Subgroup (GL (Fin D.N) (w.adicCompletion D.K))}
    {S : Set (RamanujanSelberg.Pl D.K)} (hL : ArtinGalois.CuspidalCohomologyInputs.Lev D U' Uw S) {w : RamanujanSelberg.Pl D.K} {ϖ : (w.adicCompletion D.K)ˣ} {t : FiniteAdelicGL₁₁ D}
    (hϖ : Valued.v (ϖ : w.adicCompletion D.K) = WithZero.exp (-1 : ℤ)) (ht : ArtinGalois.CohomologicalHeckeSystems.IsLoc D w D.N ϖ t) :
    (∀ g, t * g = g * t) ∧ ∃ k, 0 < k ∧ ∃ c : D.Kˣ, ∃ u ∈ U', t ^ k = iK D (sc D.N c) * u := by
  obtain ⟨h1, h2⟩ := localComponent_of_isLoc_central ht
  have hsc : ∀ u, ∃ d, atW D u t = sc D.N d ∧ Valued.v (d : u.adicCompletion D.K) =
      if u = w then WithZero.exp (-1 : ℤ) else 1 := by
    intro u
    by_cases hu : u = w
    · subst hu; exact ⟨ϖ, h1, by rw [if_pos rfl, hϖ]⟩
    · exact ⟨1, by rw [h2 u hu, map_one], by rw [if_neg hu, Units.val_one, map_one]⟩
  refine ⟨fun g => ArtinGaloisProofs.DoubleCosetLeftReps.adelicGroup_ext_localComponent fun u => ?_, ?_⟩
  · obtain ⟨d, hd, -⟩ := hsc u
    show atW D u (t * g) = atW D u (g * t)
    rw [map_mul, map_mul, hd, sc_comm]
  obtain ⟨α, hα⟩ := ArtinGaloisProofs.UnramifiedZpCharacter.exists_gen (k := D.K) w
  have hα0 : (α : D.K) ≠ 0 := fun h => by
    have := ArtinGaloisProofs.UnramifiedZpCharacter.val_at hα
    rw [h] at this
    exact WithZero.exp_ne_zero (this.symm.trans (map_zero _))
  let z : FiniteAdelicGL₁₁ D := (iK D (sc D.N (Units.mk0 (α : D.K) hα0)))⁻¹ * t ^ classNumber D.K
  have hz : ∀ u, atW D u z ∈ RamanujanSelberg.KO u D.N := by
    intro u
    obtain ⟨d, hd, hdv⟩ := hsc u
    rw [ArtinGaloisProofs.NebentypusLocalLevels.mem_maximalCompact_iff_mem_integralGL₂, map_mul, map_inv, map_pow, atW_iK_scalar, hd, ← map_inv, ← map_pow, ← map_mul]
    apply ArtinGaloisProofs.DoubleCosetSumOperator.mem_integralPoints_of_diagonal_unit _ _ (sc_val _)
    intro _
    rw [Units.val_mul, Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val, map_mul, map_inv₀, map_pow, hdv]
    show (Valued.v (((α : D.K)) : u.adicCompletion D.K))⁻¹ * _ = 1
    by_cases hu : u = w
    · subst hu
      rw [if_pos rfl, ArtinGaloisProofs.UnramifiedZpCharacter.val_at hα, ← WithZero.exp_nsmul]
      simp [-WithZero.inv_exp, WithZero.exp_neg]
    · rw [if_neg hu, ArtinGaloisProofs.UnramifiedZpCharacter.val_ne hα hu]
      simp
  obtain ⟨m, hm, hmem⟩ := exists_pow hL hz
  refine ⟨classNumber D.K * m, Nat.mul_pos Fintype.card_pos hm, (Units.mk0 (α : D.K) hα0) ^ m, z ^ m, hmem, ?_⟩
  rw [map_pow, map_pow, pow_mul, ← Commute.mul_pow ?_]
  · simp [z]
  · refine ArtinGaloisProofs.DoubleCosetLeftReps.adelicGroup_ext_localComponent fun u => ?_
    refine ((map_mul (atW D u) _ z).trans ?_).trans (map_mul (atW D u) z _).symm
    rw [atW_iK_scalar]
    exact sc_comm _ _

theorem central_root {U' : Subgroup (FiniteAdelicGL₁₁ D)} {Uw : ∀ w : RamanujanSelberg.Pl D.K, Subgroup (GL (Fin D.N) (w.adicCompletion D.K))}
    {S : Set (RamanujanSelberg.Pl D.K)} (hL : ArtinGalois.CuspidalCohomologyInputs.Lev D U' Uw S) {V : Type} [AddCommGroup V] [Module ℂ V]
    {σ : Representation ℂ (GL (Fin D.N) D.K) V} (hσ : ArtinGalois.CuspidalCohomologyInputs.SigOfV D (basic D) σ)
    {w : RamanujanSelberg.Pl D.K} {ϖ : (w.adicCompletion D.K)ˣ} {t : FiniteAdelicGL₁₁ D}
    (hϖ : Valued.v (ϖ : w.adicCompletion D.K) = WithZero.exp (-1 : ℤ)) (ht : ArtinGalois.CohomologicalHeckeSystems.IsLoc D w D.N ϖ t)
    {ψ : Rep.of (DiagonalInvariantFunctionsRep D U' σ) ⟶ Rep.of (DiagonalInvariantFunctionsRep D U' σ)} (hψ : ArtinGalois.CohomologicalHeckeSystems.IsDoubleCosetHeckeOperator₃ D U' σ t ψ)
    {i : ℕ} {x : HcV D U' σ i} (hx : x ≠ 0) {a : ℂ} (he : ArtinGalois.CohomologicalHeckeSystems.CohomologyEndomorphism₂ D U' σ ψ i x = a • x) :
    ∃ k, 0 < k ∧ a ^ k = 1 := by
  obtain ⟨hc, k, hk, c, u, hu, htk⟩ := t_pow hL hϖ ht
  have hψ' : ∀ (F : LevelInvariantFunctions₂ D (R := ℂ) (M := V) U') (g : FiniteAdelicGL₁₁ D),
      ((ψ.hom F : LevelInvariantFunctions₂ D (R := ℂ) (M := V) U') : FiniteAdelicGL₁₁ D → V) g = (F : FiniteAdelicGL₁₁ D → V) (g * t) := by
    intro F g
    rw [hψ F g]
    have ho : MulAction.orbit U' (t : FiniteAdelicGL₁₁ D ⧸ U') = {(t : FiniteAdelicGL₁₁ D ⧸ U')} := by
      refine Set.eq_singleton_iff_unique_mem.2 ⟨MulAction.mem_orbit_self _, ?_⟩
      rintro _ ⟨v, rfl⟩
      show ((v.1 * t : FiniteAdelicGL₁₁ D) : FiniteAdelicGL₁₁ D ⧸ U') = _
      rw [← hc, QuotientGroup.eq]
      simp
    rw [ho, finsum_mem_singleton]
    obtain ⟨v, hv⟩ := QuotientGroup.mk_out_eq_mul U' t
    show F.1 (g * Quotient.out (t : FiniteAdelicGL₁₁ D ⧸ U')) = _
    rw [hv, ← mul_assoc]
    exact F.2 _ v.2 _
  have hit : ∀ m : ℕ, ∃ Ψ : Rep.of (DiagonalInvariantFunctionsRep D U' σ) ⟶ Rep.of (DiagonalInvariantFunctionsRep D U' σ),
      (∀ (F : LevelInvariantFunctions₂ D (R := ℂ) (M := V) U') (g : FiniteAdelicGL₁₁ D),
        ((Ψ.hom F : LevelInvariantFunctions₂ D (R := ℂ) (M := V) U') : FiniteAdelicGL₁₁ D → V) g = (F : FiniteAdelicGL₁₁ D → V) (g * t ^ m)) ∧
      ArtinGalois.CohomologicalHeckeSystems.CohomologyEndomorphism₂ D U' σ Ψ i x = a ^ m • x := by
    intro m
    induction m with
    | zero =>
      refine ⟨𝟙 _, fun F g => by rw [pow_zero, mul_one]; rfl, ?_⟩
      unfold ArtinGalois.CohomologicalHeckeSystems.CohomologyEndomorphism₂
      rw [CategoryTheory.Functor.map_id, pow_zero, one_smul]
      rfl
    | succ m ih =>
      obtain ⟨Ψ, h1, h2⟩ := ih
      refine ⟨Ψ ≫ ψ, fun F g => ?_, ?_⟩
      · show ((ψ.hom (Ψ.hom F) : LevelInvariantFunctions₂ D (R := ℂ) (M := V) U') : FiniteAdelicGL₁₁ D → V) g = _
        rw [hψ', h1, mul_assoc, ← pow_succ']
      · unfold ArtinGalois.CohomologicalHeckeSystems.CohomologyEndomorphism₂ at h2 he ⊢
        rw [CategoryTheory.Functor.map_comp]
        refine (congrArg _ h2).trans ?_
        exact (map_smul _ _ _).trans ((congrArg (a ^ m • ·) he).trans ((smul_smul _ _ _).trans (by rw [pow_succ])))
  obtain ⟨Ψ, h1, h2⟩ := hit k
  have hz : ∀ g, sc D.N c⁻¹ * g = g * sc D.N c⁻¹ := sc_comm _
  have heq : Ψ = cAct (sc D.N c⁻¹) hz (Rep.of (DiagonalInvariantFunctionsRep D U' σ)) := by
    apply Rep.hom_ext
    refine Representation.IntertwiningMap.ext (LinearMap.ext fun F => Subtype.ext (funext fun g => ?_))
    refine (h1 F g).trans ?_
    show F.1 (g * t ^ k) = σ (sc D.N c⁻¹) (F.1 ((iK D (sc D.N c⁻¹))⁻¹ * g))
    rw [sigma_sc hσ, Module.End.one_apply, ← map_inv, ← map_inv, inv_inv, htk, ← mul_assoc]
    refine (F.2 u hu _).trans (congrArg F.1 ?_)
    refine ArtinGaloisProofs.DoubleCosetLeftReps.adelicGroup_ext_localComponent fun v => ?_
    show atW D v (g * _) = atW D v (_ * g)
    rw [map_mul, map_mul, atW_iK_scalar, sc_comm]
  refine ⟨k, hk, ?_⟩
  have h3 : ArtinGalois.CohomologicalHeckeSystems.CohomologyEndomorphism₂ D U' σ Ψ i x = x := by
    unfold ArtinGalois.CohomologicalHeckeSystems.CohomologyEndomorphism₂
    rw [heq]
    exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (map_cAct _ hz _ i)) x
  rw [h3] at h2
  have h4 := sub_eq_zero.2 h2.symm
  nth_rewrite 2 [← one_smul ℂ x] at h4
  rw [← sub_smul, smul_eq_zero, or_iff_left hx] at h4
  exact sub_eq_zero.1 h4

end ArtinGaloisProofs.ProductLevelOccurrence
