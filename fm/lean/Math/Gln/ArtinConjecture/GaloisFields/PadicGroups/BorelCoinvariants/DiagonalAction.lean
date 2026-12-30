import Gln.ArtinConjecture.GaloisFields.PadicGroups.BorelCoinvariants.CommutativeAlgebraCharacters
import Gln.ArtinConjecture.GaloisFields.PadicGroups.JacquetEigenspace.JacquetExactness
import Gln.ArtinConjecture.GaloisFields.PadicGroups.PrincipalSeries.JacquetImage
import Gln.Functoriality.SmallRank.PadicGroups.JacquetModules.Admissibility
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspFormVectors.LocalHeckeOperators
import Gln.Functoriality.SmallRank.PadicGroups.JacquetModules.CuspidalSupport
import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.LocalField
import Gln.ArtinConjecture.GaloisFields.PadicGroups.JacquetEigenspace.FiniteDimensional
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.BorelFunctionalGoodOrdering
open ArtinGalois.CyclicBaseChangeInputs ArtinGalois.ParahoricJacquetModule ArtinGalois.PrincipalSeriesJacquet ArtinGaloisProofs.JacquetOperatorsCommute ArtinGaloisProofs.GenEigenPartAdditive SymplecticTransfer AdelicSymplecticBasics LocalHarmonicAnalysis LocalHarmonicAnalysis.Jac
variable {x : LocalCorrespondence.LF} {n : ℕ} (σ : LocalCorrespondence.Irr x n)

abbrev BorelCoinvariantModule : Type := σ.V ⧸ cvU σ.π

def dd : (Fin n → x.Kˣ) →* GL (Fin n) x.K where
  toFun := diagonalGL₂
  map_one' := Units.ext <| Matrix.ext fun a b => by simp [diagonalGL₂, diagonal, one_apply]
  map_mul' d e := Units.ext <| by simp [diagonalGL₂, diagonal_mul_diagonal]

theorem diagonalGL_val₅ (d : Fin n → x.Kˣ) : (dd d).val = diagonal fun a => (d a : x.K) := rfl

theorem isU_conj_diagonal (d : Fin n → x.Kˣ) {g : GL (Fin n) x.K} (hg : IsUpperUnitriangularMatrix₅ g.val) : IsUpperUnitriangularMatrix₅ (dd d * g * (dd d)⁻¹).val := by
  have e : ((dd d)⁻¹).val = diagonal fun a => ((d a)⁻¹ : x.Kˣ).val := by
    rw [← map_inv]; rfl
  simp only [Units.val_mul, e, diagonalGL_val₅]
  refine ⟨fun a => ?_, fun a b h => ?_⟩
  · rw [mul_diagonal, diagonal_mul, hg.1, mul_one]; exact Units.mul_inv _
  · rw [mul_diagonal, diagonal_mul, hg.2 a b h, mul_zero, zero_mul]

theorem cvU_le_comap_diagonal (d : Fin n → x.Kˣ) : cvU σ.π ≤ (cvU σ.π).comap (σ.π (dd d)) := Submodule.span_le.2 <| by
  rintro _ ⟨g, a, hg, rfl⟩
  refine Submodule.subset_span ⟨_, σ.π (dd d) a, isU_conj_diagonal d hg, ?_⟩
  simp only [map_sub, ← Module.End.mul_apply, ← map_mul, mul_assoc, inv_mul_cancel, mul_one]

def D0 : (Fin n → x.Kˣ) →* Module.End ℂ (BorelCoinvariantModule σ) where
  toFun d := (cvU σ.π).mapQ _ (σ.π (dd d)) (cvU_le_comap_diagonal σ d)
  map_one' := LinearMap.ext fun z => by obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ z; simp
  map_mul' d e := LinearMap.ext fun z => by obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ z; simp

theorem D0_mk (d : Fin n → x.Kˣ) (a : σ.V) :
    D0 σ d (Submodule.Quotient.mk a) = Submodule.Quotient.mk (σ.π (dd d) a) := rfl

variable (i : ℕ) (χ : x.K →*₀ ℂ)

def TwistedDiagonalAction : (Fin n → x.Kˣ) →* Module.End ℂ (BorelCoinvariantModule σ) where
  toFun d := (χ (secondBlockDet i (dd d)))⁻¹ • D0 σ d
  map_one' := by rw [map_one (dd (x := x) (n := n)), det2_one, map_one, inv_one, one_smul, map_one]
  map_mul' d e := by
    rw [map_mul (dd (x := x) (n := n)), det2_mul (show dd d ∈ Lev x n i from diag_lev i d), map_mul, mul_inv, map_mul, smul_mul_smul_comm]

theorem Dt_apply_eq_inv_character_smul (d : Fin n → x.Kˣ) (z : BorelCoinvariantModule σ) : TwistedDiagonalAction σ i χ d z = (χ (secondBlockDet i (dd d)))⁻¹ • D0 σ d z := rfl

def DiagonalGeneratedAlgebra (T : Set (Fin n → x.Kˣ)) : Subalgebra ℂ (Module.End ℂ (BorelCoinvariantModule σ)) := Algebra.adjoin ℂ (TwistedDiagonalAction σ i χ '' T)

theorem Dt_mem_DA {T : Set (Fin n → x.Kˣ)} {d : Fin n → x.Kˣ} (h : d ∈ T) : TwistedDiagonalAction σ i χ d ∈ DiagonalGeneratedAlgebra σ i χ T :=
  Algebra.subset_adjoin ⟨d, h, rfl⟩

theorem mul_comm_of_mem_DA {T S : Set (Fin n → x.Kˣ)} {a b : Module.End ℂ (BorelCoinvariantModule σ)} (ha : a ∈ DiagonalGeneratedAlgebra σ i χ T) (hb : b ∈ DiagonalGeneratedAlgebra σ i χ S) :
    a * b = b * a := by
  refine Algebra.commute_of_mem_adjoin_of_forall_mem_commute hb ?_
  rintro _ ⟨e, -, rfl⟩
  refine (Algebra.commute_of_mem_adjoin_of_forall_mem_commute ha ?_).symm
  rintro _ ⟨d, -, rfl⟩
  exact (Commute.all e d).map (TwistedDiagonalAction σ i χ)

theorem cyclotomicLogKernel_le_cvU : UnipotentCoinvariantKernel σ.π i ≤ cvU σ.π := Submodule.span_le.2 <| by
  rintro _ ⟨u, a, rfl⟩
  refine Submodule.subset_span ⟨RamanujanSelberg.uni u, a, ⟨fun b => ?_, fun b c h => ?_⟩, rfl⟩
  · simp only [RamanujanSelberg.uni, RamanujanSelberg.blk, Matrix.add_apply, Matrix.of_apply]
    split_ifs with h
    · omega
    · simp
  · simp only [RamanujanSelberg.uni, RamanujanSelberg.blk, Matrix.add_apply, Matrix.of_apply]
    split_ifs with h'
    · have : c.val < b.val := h
      omega
    · simp [one_apply, h.ne']

def jacquetToBorelCoinvariants : JacquetModuleOfRep σ.π i →ₗ[ℂ] BorelCoinvariantModule σ := (UnipotentCoinvariantKernel σ.π i).mapQ (cvU σ.π) LinearMap.id fun _ h => cyclotomicLogKernel_le_cvU σ i h

theorem borelQuotientMap_mk (a : σ.V) : jacquetToBorelCoinvariants σ i (Submodule.Quotient.mk a) = Submodule.Quotient.mk a := rfl

theorem borelQuotient_surjective : Function.Surjective (jacquetToBorelCoinvariants σ i) := fun z => by
  obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ z; exact ⟨_, borelQuotientMap_mk σ i a⟩

theorem borelQuotient_tauG_diagonal (d : Fin n → x.Kˣ) (z : JacquetModuleOfRep σ.π i) :
    jacquetToBorelCoinvariants σ i (twistedLeviActionOnJacquet σ.π i χ ⟨dd d, diag_lev i d⟩ z) = TwistedDiagonalAction σ i χ d (jacquetToBorelCoinvariants σ i z) := by
  obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ z
  rw [twistedLeviActionOnJacquet_apply, map_smul, leviActionOnJacquetModule_mk, borelQuotientMap_mk, borelQuotientMap_mk, Dt_apply_eq_inv_character_smul, D0_mk]

theorem secondBlockDet_of_upperUnitriangular {g : GL (Fin n) x.K} (hg : IsUpperUnitriangularMatrix₅ g.val) : secondBlockDet i g = 1 := by
  rw [secondBlockDet, Matrix.det_of_upperTriangular]
  swap
  · exact fun a b h => hg.2 _ _ h
  exact Finset.prod_eq_one fun a _ => hg.1 _

theorem borelQuotient_tauG_unipotent (u : Lev x n i) (hu : IsUpperUnitriangularMatrix₅ u.1.val) (z : JacquetModuleOfRep σ.π i) : jacquetToBorelCoinvariants σ i (twistedLeviActionOnJacquet σ.π i χ u z) = jacquetToBorelCoinvariants σ i z := by
  obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ z
  rw [twistedLeviActionOnJacquet_apply, secondBlockDet_of_upperUnitriangular i hu, map_one, inv_one, one_smul, leviActionOnJacquetModule_mk, borelQuotientMap_mk, borelQuotientMap_mk]
  exact (Submodule.Quotient.eq _).2 (Submodule.subset_span ⟨u.1, a, hu, rfl⟩)

def LeviUnipotentSpan : Submodule ℂ (JacquetModuleOfRep σ.π i) :=
  Submodule.span ℂ {z | ∃ (u : Lev x n i) (y : JacquetModuleOfRep σ.π i), IsUpperUnitriangularMatrix₅ u.1.val ∧ twistedLeviActionOnJacquet σ.π i χ u y - y = z}

theorem mem_NL_of_borelQuotient_eq_zero {z : JacquetModuleOfRep σ.π i} (h : jacquetToBorelCoinvariants σ i z = 0) : z ∈ LeviUnipotentSpan σ i χ := by
  obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ z
  rw [borelQuotientMap_mk, Submodule.Quotient.mk_eq_zero] at h
  refine (Submodule.span_le (p := (LeviUnipotentSpan σ i χ).comap (UnipotentCoinvariantKernel σ.π i).mkQ)).2 ?_ h
  rintro _ ⟨g, a, hg, rfl⟩
  let L : Matrix (Fin n) (Fin n) x.K := Matrix.of fun b c => if b.val < i ∧ ¬ c.val < i then 0 else g.val b c
  have hL : IsUpperUnitriangularMatrix₅ L := ⟨fun b => by simp [L, hg.1], fun b c h => by simp [L, hg.2 b c h]⟩
  obtain ⟨l, hl⟩ : IsUnit L := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_of_upperTriangular (M := L) (fun a b h => hL.2 _ _ h)]
    simp [hL.1]
  have hlev : l ∈ Lev x n i := fun b c hbc => by
    rw [hl]
    by_cases hb : b.val < i
    · simp [L, hb, hbc.1 hb]
    · have hc : c.val < i := by by_contra hc; exact hb (hbc.2 hc)
      have : c < b := by rw [Fin.lt_def]; omega
      simp [L, hb, hg.2 b c this]
  let u : RamanujanSelberg.Blk n i → x.K := fun p => (l⁻¹ * g).val p.1.1 p.1.2
  have he : l⁻¹ * g = RamanujanSelberg.uni u := by
    refine Units.ext <| Matrix.ext fun b c => ?_
    simp only [RamanujanSelberg.uni, RamanujanSelberg.blk, Matrix.add_apply, Matrix.of_apply]
    have e : (l⁻¹ * g).val = 1 + (l⁻¹).val * (g.val - L) := by
      rw [Matrix.mul_sub, ← hl, ← Units.val_mul l⁻¹ l, inv_mul_cancel, Units.val_one, Units.val_mul]; abel
    split_ifs with hbc
    · simp [u, one_apply, show b ≠ c by rintro rfl; omega]
    · rw [e, Matrix.add_apply, add_zero, add_eq_left, Matrix.mul_apply]
      refine Finset.sum_eq_zero fun d _ => ?_
      by_cases hd : d.val < i ∧ ¬ c.val < i
      · have hb : ¬ b.val < i := fun hb => hbc ⟨hb, not_lt.1 hd.2⟩
        have h0 : (l⁻¹).val b d = 0 := (Lev x n i).inv_mem hlev b d (iff_of_false hb (not_not.2 hd.1))
        rw [h0, zero_mul]
      · rw [Matrix.sub_apply, show L d c = g.val d c from if_neg hd, sub_self, mul_zero]
  have eg : g = l * RamanujanSelberg.uni u := by rw [← he, mul_inv_cancel_left]
  have hlU : IsUpperUnitriangularMatrix₅ (⟨l, hlev⟩ : Lev x n i).1.val := by rw [hl]; exact hL
  rw [SetLike.mem_coe, Submodule.mem_comap]
  refine Submodule.subset_span ⟨⟨l, hlev⟩, Submodule.Quotient.mk a, hlU, ?_⟩
  rw [twistedLeviActionOnJacquet_apply, secondBlockDet_of_upperUnitriangular i hlU, map_one, inv_one, one_smul, leviActionOnJacquetModule_mk, Submodule.mkQ_apply, ← Submodule.Quotient.mk_sub,
    Submodule.Quotient.eq, eg, map_mul, Module.End.mul_apply]
  have : σ.π (RamanujanSelberg.uni u) a - a ∈ UnipotentCoinvariantKernel σ.π i := Submodule.subset_span ⟨u, a, rfl⟩
  have h2 := neg_mem (show σ.π l (σ.π (RamanujanSelberg.uni u) a - a) ∈ UnipotentCoinvariantKernel σ.π i from stableG σ.π ⟨l, hlev⟩ this)
  convert h2 using 1
  simp

theorem norm_le_exp {z : x.K} {m : ℕ} (h : Valued.v z ≤ WithZero.exp (-(m : ℤ))) :
    ‖z‖ ≤ (qv x.v)⁻¹ ^ m := by
  by_cases h0 : z = 0
  · rw [h0, norm_zero]; exact pow_nonneg (inv_residueCard_pos₂ x.v).le m
  · obtain ⟨k, hk⟩ : ∃ k, Valued.v z = WithZero.exp k :=
      ⟨_, (WithZero.exp_log ((Valuation.ne_zero_iff _).2 h0)).symm⟩
    rw [hk, WithZero.exp_le_exp] at h
    rw [SymplecticTransfer.norm_of_val x.v hk, inv_pow, ← zpow_natCast, ← _root_.zpow_neg]
    exact zpow_le_zpow_right₀ (one_lt_residueCard₇ x.v).le h

theorem near_one {S : Set (GL (Fin n) x.K)} (hS : IsOpen S) (h1 : (1 : GL (Fin n) x.K) ∈ S) :
    ∃ m : ℕ, 0 < m ∧ ∀ g : GL (Fin n) x.K, (∀ a b, Valued.v ((g.val - 1) a b) ≤ WithZero.exp (-(m : ℤ))) → g ∈ S := by
  obtain ⟨m, hm⟩ := exists_principalCongruenceSubgroupGL (v := x.v) (ι := Fin n) (hS.mem_nhds h1)
  exact ⟨m + 1, m.succ_pos, fun g hg => hm g (principalCongruenceSubgroupGL_anti m.le_succ
    ((mem_principalCongruenceSubgroupGL_pos m.succ_pos).2 fun a b => norm_le_exp (hg a b)))⟩

theorem irreducible_smooth : IsUnipotentSmooth σ.π := fun y => by
  obtain ⟨m, -, hm⟩ := near_one (σ.smooth y) (by simp)
  refine ⟨m, fun g hg hb => hm g fun a b => ?_⟩
  by_cases e : a = b
  · subst e; simp [hg.1]
  · simpa [one_apply, e] using hb a b e

theorem cv_unipotent_mu_eq : SymplecticTransfer.LB.cv (H := GL (Fin n) (Fv x.F x.v)) σ.π ((glD x.v (Fin n)).U (ArtinGaloisProofs.PrincipalSeriesFiniteLength₂.mu n)) = cvU σ.π := by
  have key : ∀ g : GL (Fin n) (Fv x.F x.v), g ∈ (glD x.v (Fin n)).U (ArtinGaloisProofs.PrincipalSeriesFiniteLength₂.mu n) ↔ IsUpperUnitriangularMatrix₅ (x := x) g.val := fun g => by
    change g ∈ unipotentRadicalGL (ArtinGaloisProofs.PrincipalSeriesFiniteLength₂.mu n) (Fv x.F x.v) ↔ _
    rw [mem_unipotentRadicalGL]
    constructor
    · exact fun h => ⟨fun a => by rw [h a a le_rfl, one_apply_eq],
        fun a b hab => by rw [h a b (by simpa [ArtinGaloisProofs.PrincipalSeriesFiniteLength₂.mu] using hab.le), one_apply_ne hab.ne']⟩
    · intro h a b hab
      have : b ≤ a := by simpa [ArtinGaloisProofs.PrincipalSeriesFiniteLength₂.mu] using hab
      rcases this.eq_or_lt with rfl | h'
      · rw [h.1, one_apply_eq]
      · rw [h.2 a b h', one_apply_ne h'.ne']
  refine le_antisymm (SymplecticTransfer.LB.coinvariantsKer_le₂ fun a ha ξ => Submodule.subset_span ⟨a, ξ, (key a).1 ha, rfl⟩) (Submodule.span_le.2 ?_)
  rintro _ ⟨g, a, hg, rfl⟩
  exact SymplecticTransfer.LB.action_sub_mem_coinvariantsKer ((key g).2 hg) a

theorem finiteDimensional_borelCoinvariants : FiniteDimensional ℂ (BorelCoinvariantModule σ) := by
  have ha := ArtinGaloisProofs.JacquetAdmissibility.admis' σ
  let J := (glD x.v (Fin n)).jac σ.π (ArtinGaloisProofs.PrincipalSeriesFiniteLength₂.mu n)
  obtain ⟨hs, hfd⟩ := (glD x.v (Fin n)).jac_adm (μ := ArtinGaloisProofs.PrincipalSeriesFiniteLength₂.mu n) ha trivial
  obtain ⟨hne, hirr⟩ := ArtinGaloisProofs.JacquetAdmissibility.irred' σ
  obtain ⟨y0, hy0⟩ := exists_ne (0 : σ.V)
  have hfg : IsFinitelyGeneratedRep (G := GL (Fin n) (Fv x.F x.v)) σ.π := by
    refine ⟨{y0}, (hirr _ (gen_inv _)).resolve_left fun e => hy0 ?_⟩
    rw [← Submodule.mem_bot ℂ, ← e]; exact mem_gen' (by simp)
  obtain ⟨S, hS⟩ := (glD x.v (Fin n)).jac_fg (μ := ArtinGaloisProofs.PrincipalSeriesFiniteLength₂.mu n) trivial ha.1 hfg
  let H : Subgroup ((glD x.v (Fin n)).L (ArtinGaloisProofs.PrincipalSeriesFiniteLength₂.mu n)) := ⨅ s ∈ S, ArtinGaloisProofs.JacquetEigenFiniteDim.vectorStabilizer₈ J s
  have hH : IsOpen (H : Set ((glD x.v (Fin n)).L (ArtinGaloisProofs.PrincipalSeriesFiniteLength₂.mu n))) := by
    simp only [H, Subgroup.coe_iInf]
    exact S.finite_toSet.isOpen_biInter fun s _ => hs s
  obtain ⟨W, hW, hfix⟩ := hfd H hH
  have hc : ∀ a b : (glD x.v (Fin n)).L (ArtinGaloisProofs.PrincipalSeriesFiniteLength₂.mu n), a * b = b * a := fun a b => by
    have hd : ∀ c : (glD x.v (Fin n)).L (ArtinGaloisProofs.PrincipalSeriesFiniteLength₂.mu n), c.1.val = diagonal fun k => c.1.val k k := fun c =>
      Matrix.ext fun p q => by
        by_cases e : p = q
        · subst e; simp
        · rw [diagonal_apply_ne _ e]; exact mem_weightLeviGL.1 c.2 p q fun h => e (ArtinGaloisProofs.PrincipalSeriesFiniteLength₂.mu_inj h)
    refine Subtype.ext (Units.ext ?_)
    change a.1.val * b.1.val = b.1.val * a.1.val
    rw [hd a, hd b, diagonal_mul_diagonal, diagonal_mul_diagonal]
    simp [mul_comm]
  have htop : W = ⊤ := eq_top_iff.2 <| hS ▸ Submodule.span_le.2 (by
    rintro _ ⟨g, s, hsS, rfl⟩
    refine hfix _ fun h hh => ?_
    have h2 : J h s = s := (Subgroup.mem_iInf.1 (Subgroup.mem_iInf.1 hh s) hsS)
    change J h (J g s) = J g s
    rw [← Module.End.mul_apply, ← map_mul, hc, map_mul, Module.End.mul_apply, h2])
  subst htop
  have := Module.Finite.equiv (Submodule.topEquiv (R := ℂ)
    (M := σ.V ⧸ SymplecticTransfer.LB.cv (H := GL (Fin n) (Fv x.F x.v)) σ.π ((glD x.v (Fin n)).U (ArtinGaloisProofs.PrincipalSeriesFiniteLength₂.mu n))))
  exact Module.Finite.equiv (Submodule.quotEquivOfEq _ _ (cv_unipotent_mu_eq σ))

end ArtinGaloisProofs.BorelFunctionalGoodOrdering
