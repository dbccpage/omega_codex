import Gln.ArtinConjecture.GaloisFields.PadicGroups.BorelCoinvariants.DiagonalAction
import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.ParahoricEigenline.JacquetProjection
import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.SatakeIsomorphism.HeckeEigenvalues
import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Mathlib.Algebra.Group.Units.Hom
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Finset
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.BorelFunctionalGoodOrdering
open ArtinGalois.CyclicBaseChangeInputs ArtinGalois.ParahoricJacquetModule ArtinGalois.PrincipalSeriesJacquet ArtinGaloisProofs.JacquetOperatorsCommute ArtinGaloisProofs.GenEigenPartAdditive SymplecticTransfer AdelicSymplecticBasics LocalHarmonicAnalysis LocalHarmonicAnalysis.Sph
variable {x : LocalCorrespondence.LF} {n m : ℕ}

theorem sphericalFunction_unipotent_mul_diagonal_mul {t : Fin m → ℂ} {u : GL (Fin m) x.K} (hu : UniT u) (μ : Fin m → ℤ) {k : GL (Fin m) x.K}
    (hk : k ∈ IntegralGLSubgroup x.v (Fin m)) : iwasawaSphericalFunction (v := x.v) t (u * tμ m x.v μ * k) = δnh x.v μ * ∏ a, t a ^ μ a :=
  isPhi_iwasawaSphericalFunction t u μ k hk hu

theorem satake [NeZero m] {V M : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup M] [Module ℂ M]
    (π : GL (Fin m) x.K →* Module.End ℂ V) (q : V →ₗ[ℂ] M) (hq : ∀ u a, IsUpperUnitriangularMatrix₅ u.val → q (π u a) = q a) {y : V}
    (hy : ∀ k ∈ IntegralGLSubgroup x.v (Fin m), π k y = y) {r : ℕ} (hr : r ≤ m) {J : Finset (GL (Fin m) x.K)}
    (hJ : DefiniteUnitaryGroup.IsReps (IntegralGLSubgroup x.v (Fin m)) (tμ m x.v (ind (UnitarySimilitudeShimura.HeckePolynomialTransfer.Lj m r))) J) :
    q (∑ h ∈ J, π h y) = (δnh x.v (ind (UnitarySimilitudeShimura.HeckePolynomialTransfer.Lj m r)) : ℂ) •
      ∑ S ∈ powersetCard r univ, ((δnh x.v (ind S) : ℂ))⁻¹ • q (π (tμ m x.v (ind S)) y) := by
  choose u μ k hk hu he using fun h : GL (Fin m) x.K => iwasawa_GL (v := x.v) h
  let δ : (Fin m → ℤ) → ℂ := fun μ => (δnh x.v μ : ℂ)
  let e : (Fin m → ℤ) → ((Fin m → ℂˣ) →* ℂ) := fun ν =>
    { toFun := fun t => ∏ a, (t a : ℂ) ^ ν a
      map_one' := by simp
      map_mul' := fun s t => by simp [mul_zpow, Finset.prod_mul_distrib] }
  have hinj : Function.Injective e := fun ν ν' h => funext fun a => by
    have h' := DFunLike.congr_fun h (Pi.mulSingle a (Units.mk0 (2 : ℂ) two_ne_zero))
    simp only [e, MonoidHom.coe_mk, OneHom.coe_mk] at h'
    rw [Finset.prod_eq_single a (fun b _ hb => by simp [hb]) (by simp),
      Finset.prod_eq_single a (fun b _ hb => by simp [hb]) (by simp)] at h'
    simp only [Pi.mulSingle_eq_same, Units.val_mk0] at h'
    have h2 : ((2 : ℝ) : ℂ) ^ ν a = ((2 : ℝ) : ℂ) ^ ν' a := by simpa using h'
    rw [← Complex.ofReal_zpow, ← Complex.ofReal_zpow, Complex.ofReal_inj] at h2
    exact zpow_right_injective₀ two_pos (by norm_num) h2
  have hli := (linearIndependent_monoidHom (Fin m → ℂˣ) ℂ).comp e hinj
  let f : (Fin m → ℤ) →₀ ℂ := ∑ h ∈ J, Finsupp.single (μ h) (δ (μ h))
  let g : (Fin m → ℤ) →₀ ℂ := ∑ S ∈ powersetCard r univ, Finsupp.single (ind S) (δ (ind (UnitarySimilitudeShimura.HeckePolynomialTransfer.Lj m r)))
  have hfg : f = g := hli <| funext fun t => by
    have ht : ∀ a, (t a : ℂ) ≠ 0 := fun a => (t a).ne_zero
    have := (ArtinGaloisProofs.a12_satake.isHeckeEigenfunction_sphericalFunction (v := x.v) ht).2 r hr J hJ 1
    have h1 : iwasawaSphericalFunction (v := x.v) (fun a => (t a : ℂ)) 1 = 1 := by
      have hu1 : UniT (1 : GL (Fin m) x.K) := fun a b _ => rfl
      simpa [tμ_zero, δnh] using sphericalFunction_unipotent_mul_diagonal_mul (t := fun a => (t a : ℂ)) hu1 0 (one_mem _)
    simp only [one_mul, h1, mul_one] at this
    have hl : ∑ h ∈ J, δ (μ h) * e (μ h) t = ∑ S ∈ powersetCard r univ, δ (ind (UnitarySimilitudeShimura.HeckePolynomialTransfer.Lj m r)) * e (ind S) t := by
      refine Eq.trans (Finset.sum_congr rfl fun h _ => ?_) (this.trans ?_)
      · conv_rhs => rw [he h, sphericalFunction_unipotent_mul_diagonal_mul (hu h) (μ h) (hk h)]
        rfl
      · rw [ArtinGaloisProofs.a12_satake.cc, Finset.mul_sum]
        refine Finset.sum_congr rfl fun S _ => ?_
        congr 1
        simp only [e, MonoidHom.coe_mk, OneHom.coe_mk]
        rw [← Finset.prod_subset (Finset.subset_univ S) (fun a _ ha => by simp [ind, ha])]
        exact Finset.prod_congr rfl fun a ha => by simp [ind, ha]
    simpa [f, g, map_sum, Finsupp.linearCombination_single, Finset.sum_apply] using hl
  let Q : (Fin m → ℤ) → M := fun ν => (δ ν)⁻¹ • q (π (tμ m x.v ν) y)
  have hQ := congrArg (Finsupp.linearCombination ℂ Q) hfg
  simp only [f, g, map_sum, Finsupp.linearCombination_single] at hQ
  rw [map_sum, Finset.smul_sum]
  refine Eq.trans (Finset.sum_congr rfl fun h _ => ?_) hQ
  have hδ : δ (μ h) ≠ 0 := Complex.ofReal_ne_zero.2 (δnh_pos _).ne'
  simp only [Q, smul_smul, mul_inv_cancel₀ hδ, one_smul]
  conv_lhs => rw [he h, map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply, hy _ (hk h)]
  exact hq _ _ ⟨fun a => by rw [hu h a a le_rfl, one_apply_eq],
    fun a b hab => by rw [hu h a b hab.le, one_apply_ne hab.ne']⟩

theorem emb_diagonal_eq_diagonal_extend (f : Fin m ↪ Fin n) (d : Fin m → x.Kˣ) : emb f (dd d) = dd (Function.extend f d fun _ => 1) := by
  refine Units.ext (Matrix.ext fun a b => ?_)
  by_cases h : (∃ i, f i = a) ∧ ∃ j, f j = b
  · obtain ⟨⟨i, rfl⟩, j, rfl⟩ := h
    rw [emb_in, diagonalGL_val₅, diagonalGL_val₅, diagonal_apply, diagonal_apply, f.injective.extend_apply]
    simp [f.injective.eq_iff]
  · rw [emb_out f _ a b h, diagonalGL_val₅, diagonal_apply, one_apply]
    split_ifs with hab
    · subst hab
      rw [Function.extend_apply' _ _ _ fun ha => h ⟨ha, ha⟩]; simp
    · rfl

variable {i : ℕ} {f : Fin m ↪ Fin n} {e : Prop}

def ListsBlock (i : ℕ) (f : Fin m ↪ Fin n) (e : Prop) : Prop := ∀ a : Fin n, (a.val < i ↔ e) ↔ ∃ j, f j = a

theorem emb_lev (hB : ListsBlock i f e) (g : GL (Fin m) x.K) : emb f g ∈ Lev x n i :=
  emb_one (P := fun a b z => (a.val < i ↔ ¬ b.val < i) → z = 0)
    (fun a b h => one_apply_ne fun hab => by subst hab; tauto)
    fun a b h => absurd h (by have := (hB (f a)).2 ⟨a, rfl⟩; have := (hB (f b)).2 ⟨b, rfl⟩; tauto)

theorem emb_mem_integralGL {g : GL (Fin m) x.K} (hg : g ∈ RamanujanSelberg.KO x.v m) : emb f g ∈ RamanujanSelberg.KO x.v n := by
  obtain ⟨h1, h2⟩ := ArtinGaloisProofs.f43.mem_integralGL_iff_hasIntegralEntries.1 hg
  refine ArtinGaloisProofs.f43.mem_integralGL_iff_hasIntegralEntries.2 ⟨?_, ?_⟩
  · exact emb_one (P := fun _ _ z => Valued.v z ≤ 1) (fun a b => by rw [one_apply]; split_ifs <;> simp) h1
  · rw [← map_inv]
    exact emb_one (P := fun _ _ z => Valued.v z ≤ 1) (fun a b => by rw [one_apply]; split_ifs <;> simp) h2

theorem emb_mem_integralLevi (hB : ListsBlock i f e) {g : GL (Fin m) x.K} (hg : g ∈ RamanujanSelberg.KO x.v m) : emb f g ∈ IntegralLeviSubgroup i :=
  ArtinGaloisProofs.f43.mem_integralLevi_iff.2 ⟨emb_lev hB g, emb_mem_integralGL hg⟩

def embL (hB : ListsBlock i f e) : GL (Fin m) x.K →* Lev x n i := (emb f).codRestrict _ (emb_lev hB)

theorem blk_ex (hB : ListsBlock i f e) {k : GL (Fin n) x.K} (hk : k ∈ IntegralLeviSubgroup i) :
    ∃ a : GL (Fin m) x.K, a ∈ RamanujanSelberg.KO x.v m ∧ ∀ p q, a.val p q = k.val (f p) (f q) := by
  have key : ∀ g h : GL (Fin n) x.K, IsLev i g → g * h = 1 →
      (g.val.submatrix f f * h.val.submatrix f f : Matrix (Fin m) (Fin m) x.K) = 1 := fun g h hg eq1 => by
    refine Matrix.ext fun p q => ?_
    have h1 := congrFun (congrFun (congrArg (fun w : GL (Fin n) x.K => w.val) eq1) (f p)) (f q)
    simp only [Units.val_mul, Units.val_one, Matrix.mul_apply, one_apply] at h1
    rw [Matrix.mul_apply, one_apply]
    refine Eq.trans (Fintype.sum_of_injective f f.injective _ _ (fun c hc => ?_) fun c => rfl) (h1.trans ?_)
    · have := (hB (f p)).2 ⟨p, rfl⟩
      have := mt (hB c).1 (by simpa using hc)
      rw [hg (f p) c (by tauto), zero_mul]
    · simp [f.injective.eq_iff]
  obtain ⟨hl, hK⟩ := ArtinGaloisProofs.f43.mem_integralLevi_iff.1 hk
  refine ⟨⟨k.val.submatrix f f, (k⁻¹).val.submatrix f f, key _ _ hl (mul_inv_cancel k),
    key _ _ ((ArtinGaloisProofs.f43.TwoBlockLeviSubgroup i).inv_mem hl) (inv_mul_cancel k)⟩, ?_, fun p q => rfl⟩
  obtain ⟨h1, h2⟩ := ArtinGaloisProofs.f43.mem_integralGL_iff_hasIntegralEntries.1 hK
  exact ArtinGaloisProofs.f43.mem_integralGL_iff_hasIntegralEntries.2 ⟨fun p q => h1 _ _, fun p q => h2 _ _⟩

theorem dia_eq_diagonal_ite (r : ℕ) (ϖ : x.Kˣ) : (RamanujanSelberg.blockScalarDiagonal r ϖ : GL (Fin m) x.K) = dd fun j => if j.val < r then ϖ else 1 :=
  Units.ext <| Matrix.ext fun a b => by
    rw [diagonalGL_val₅]; simp only [RamanujanSelberg.blockScalarDiagonal, diagonal_apply]; split_ifs <;> simp

theorem blockOperator_eq_satake_sum [NeZero m] (σ : LocalCorrespondence.Irr x n) (χ : x.K →*₀ ℂ) (hB : ListsBlock i f e) (hf : StrictMono f) {ϖ : x.Kˣ}
    (hu : RamanujanSelberg.Unif x.v ϖ) {r : ℕ} (hr : r ≤ m) {p : Fin n → Prop} (hp : ∀ j, p (f j) ↔ j.val < r)
    (hp' : ∀ a, p a → ∃ j, f j = a) {y : JacquetModuleOfRep σ.π i}
    (hy : ∀ k ∈ LeviIntegralPoints₃ x n i, twistedLeviActionOnJacquet σ.π i χ k y = y) :
    jacquetToBorelCoinvariants σ i (ArtinGaloisProofs.f43.LeviHeckeOnJacquet σ i χ hu p y) = (δnh x.v (ind (UnitarySimilitudeShimura.HeckePolynomialTransfer.Lj m r)) : ℂ) • ∑ S ∈ powersetCard r univ,
      ((δnh x.v (ind S) : ℂ))⁻¹ • TwistedDiagonalAction σ i χ (Function.extend f (fun a => unif x.v ^ ind S a) fun _ => 1) (jacquetToBorelCoinvariants σ i y) := by
  obtain ⟨k1, k2, J, h1, h2, he, hJ⟩ : ∃ (k1 k2 : GL (Fin m) x.K) (J : Finset (GL (Fin m) x.K)),
      k1 ∈ RamanujanSelberg.KO x.v m ∧ k2 ∈ RamanujanSelberg.KO x.v m ∧
      (RamanujanSelberg.blockScalarDiagonal r ϖ : GL (Fin m) x.K) = k1 * tμ m x.v (ind (UnitarySimilitudeShimura.HeckePolynomialTransfer.Lj m r)) * k2 ∧
      DefiniteUnitaryGroup.IsReps (RamanujanSelberg.KO x.v m) (tμ m x.v (ind (UnitarySimilitudeShimura.HeckePolynomialTransfer.Lj m r)) : GL (Fin m) x.K) J := RamanujanSelberg.HeckeCosetSatake.exists_heckeDoubleCoset_reps (n := m) ϖ hu r hr
  have hd : emb f (RamanujanSelberg.blockScalarDiagonal r ϖ) = ArtinGaloisProofs.f43.dg ϖ p := by
    rw [dia_eq_diagonal_ite, emb_diagonal_eq_diagonal_extend]
    refine congrArg diagonalGL₂ (funext fun a => ?_)
    by_cases ha : ∃ j, f j = a
    · obtain ⟨j, rfl⟩ := ha
      rw [f.injective.extend_apply]; simp [hp]
    · rw [Function.extend_apply' _ _ _ ha, if_neg (mt (hp' a) ha)]
  have hcomm : ∀ k ∈ IntegralLeviSubgroup i, ∃ a : GL (Fin m) x.K, a ∈ RamanujanSelberg.KO x.v m ∧ (emb f a * ArtinGaloisProofs.f43.dg ϖ p)⁻¹ * (k * ArtinGaloisProofs.f43.dg ϖ p) ∈ IntegralLeviSubgroup i := fun k hk => by
    obtain ⟨a, ha, hak⟩ := blk_ex hB hk
    refine ⟨a, ha, ?_⟩
    have hz : (emb f a)⁻¹ * k ∈ IntegralLeviSubgroup i := mul_mem (inv_mem (emb_mem_integralLevi hB ha)) hk
    have hone : ∀ u v : Fin m, ((emb f a)⁻¹ * k).val (f u) (f v) = (1 : Matrix (Fin m) (Fin m) x.K) u v := fun u v => by
      rw [← map_inv, Units.val_mul, Matrix.mul_apply, ← Units.val_one, ← inv_mul_cancel a, Units.val_mul, Matrix.mul_apply]
      refine (Fintype.sum_of_injective f f.injective _ _ (fun c hc => ?_) fun c => by rw [emb_in, hak]).symm
      rw [emb_out f _ _ _ (fun h => hc h.2), one_apply_ne (fun h => hc ⟨u, h⟩), zero_mul]
    suffices hcm : (emb f a)⁻¹ * k * ArtinGaloisProofs.f43.dg ϖ p = ArtinGaloisProofs.f43.dg ϖ p * ((emb f a)⁻¹ * k) by
      have : (emb f a * ArtinGaloisProofs.f43.dg ϖ p)⁻¹ * (k * ArtinGaloisProofs.f43.dg ϖ p) = (emb f a)⁻¹ * k := by
        rw [_root_.mul_inv_rev, mul_assoc, ← mul_assoc _ k, hcm, inv_mul_cancel_left]
      rw [this]; exact hz
    refine Units.ext (Matrix.ext fun b c => ?_)
    rw [Units.val_mul _ (ArtinGaloisProofs.f43.dg ϖ p), Units.val_mul (ArtinGaloisProofs.f43.dg ϖ p), ArtinGaloisProofs.f43.uniformizerDiagonal_val₂, mul_diagonal, diagonal_mul, mul_comm]
    by_cases hbc : b.val < i ↔ c.val < i
    · by_cases hb : ∃ j, f j = b
      · obtain ⟨j', hj'⟩ : ∃ j, f j = c := (hB c).1 (by have := (hB b).2 hb; tauto)
        obtain ⟨j, rfl⟩ := hb
        subst hj'
        rw [hone j j', one_apply]
        split_ifs with h
        · subst h; rfl
        · simp
      · have hc : ¬ ∃ j, f j = c := fun hc => hb ((hB b).1 (by have := (hB c).2 hc; tauto))
        simp [ArtinGaloisProofs.f43.dv, mt (hp' b) hb, mt (hp' c) hc]
    · have : ((emb f a)⁻¹ * k).val b c = 0 := (ArtinGaloisProofs.f43.mem_integralLevi_iff.1 hz).1 b c (by tauto)
      rw [this, mul_zero, mul_zero]
  have horb : (ArtinGaloisProofs.f43.orb_finite (i := i) hu p).toFinset = J.image fun j => (QuotientGroup.mk (emb f j) : GL (Fin n) x.K ⧸ IntegralLeviSubgroup i) := by
    ext c
    rw [Set.Finite.mem_toFinset, Finset.mem_image]
    constructor
    · rintro ⟨⟨k, hk⟩, rfl⟩
      obtain ⟨a, ha, hz⟩ := hcomm k hk
      obtain ⟨j, ⟨hj, hj2⟩, -⟩ := hJ.2 (a * k1) (mul_mem ha h1) k2 h2
      refine ⟨j, hj, QuotientGroup.eq.2 ?_⟩
      have e' : a * k1 * tμ m x.v (ind (UnitarySimilitudeShimura.HeckePolynomialTransfer.Lj m r)) * k2 = a * RamanujanSelberg.blockScalarDiagonal r ϖ := by rw [he]; group
      rw [e'] at hj2
      have := mul_mem (emb_mem_integralLevi hB hj2) hz
      rw [map_mul, map_mul, map_inv, hd] at this
      change (emb f j)⁻¹ * (k * ArtinGaloisProofs.f43.dg ϖ p) ∈ IntegralLeviSubgroup i
      convert this using 1
      group
    · rintro ⟨j, hj, rfl⟩
      obtain ⟨u, hu', w, hw, rfl⟩ := hJ.1 j hj
      refine ⟨⟨emb f (u * k1⁻¹), emb_mem_integralLevi hB (mul_mem hu' (inv_mem h1))⟩, QuotientGroup.eq.2 ?_⟩
      change (emb f (u * k1⁻¹) * ArtinGaloisProofs.f43.dg ϖ p)⁻¹ * emb f (u * tμ m x.v (ind (UnitarySimilitudeShimura.HeckePolynomialTransfer.Lj m r)) * w) ∈ IntegralLeviSubgroup i
      rw [← hd, ← map_mul, ← map_inv, ← map_mul]
      refine emb_mem_integralLevi hB ?_
      convert mul_mem (inv_mem h2) hw using 1
      rw [he]; group
  have hinj : Set.InjOn (fun j => (QuotientGroup.mk (emb f j) : GL (Fin n) x.K ⧸ IntegralLeviSubgroup i)) ↑J := fun a ha b hb h => by
    refine RamanujanSelberg.HeckeCosetSatake.inj_on hJ ha hb (QuotientGroup.eq.2 ?_)
    have h' := QuotientGroup.eq.1 h
    rw [← map_inv, ← map_mul] at h'
    obtain ⟨q1, q2⟩ := ArtinGaloisProofs.f43.mem_integralGL_iff_hasIntegralEntries.1 (ArtinGaloisProofs.f43.mem_integralLevi_iff.1 h').2
    rw [← map_inv] at q2
    exact ArtinGaloisProofs.f43.mem_integralGL_iff_hasIntegralEntries.2 ⟨fun u v => by have := q1 (f u) (f v); rwa [emb_in] at this,
      fun u v => by have := q2 (f u) (f v); rwa [emb_in] at this⟩
  have hval : ArtinGaloisProofs.f43.LeviHeckeOnJacquet σ i χ hu p y = ∑ j ∈ J, twistedLeviActionOnJacquet σ.π i χ (embL hB j) y := by
    refine (LinearMap.sum_apply _ _ _).trans ?_
    rw [horb, Finset.sum_image hinj]
    refine Finset.sum_congr rfl fun j _ => ?_
    obtain ⟨⟨l, hl⟩, hl'⟩ := QuotientGroup.mk_out_eq_mul (IntegralLeviSubgroup (x := x) (n := n) i) (emb f j)
    obtain ⟨hl1, hl2⟩ := ArtinGaloisProofs.f43.mem_integralLevi_iff.1 hl
    change Quotient.out _ = emb f j * l at hl'
    have hjl : emb f j * l ∈ Lev x n i := mul_mem (emb_lev hB j) hl1
    conv_rhs => rw [← hy ⟨l, hl1⟩ (Subgroup.mem_subgroupOf.2 hl2), ← Module.End.mul_apply, ← map_mul]
    obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    refine (LinearMap.smul_apply _ _ _).trans ?_
    rw [hl']
    refine (congrArg _ (ArtinGaloisProofs.f43.jacquetAction_mk hjl z)).trans ?_
    rw [twistedLeviActionOnJacquet_apply, leviActionOnJacquetModule_mk]
    rfl
  have hs := satake ((twistedLeviActionOnJacquet σ.π i χ).comp (embL hB)) (jacquetToBorelCoinvariants σ i) (fun u a h => borelQuotient_tauG_unipotent σ i χ _ (h.embed hf) a)
    (fun k hk => hy _ (Subgroup.mem_subgroupOf.2 (emb_mem_integralGL (by rw [RamanujanSelberg.HeckeCosetSatake.integralGeneralLinearAt_eq_integralGL]; exact hk)))) hr
    (by rw [← RamanujanSelberg.HeckeCosetSatake.integralGeneralLinearAt_eq_integralGL]; exact hJ)
  rw [hval]
  refine hs.trans (congrArg _ (Finset.sum_congr rfl fun S _ => congrArg _ ?_))
  rw [← borelQuotient_tauG_diagonal]
  have : embL (x := x) hB (tμ m x.v (ind S)) = ⟨dd (Function.extend f (fun a => unif x.v ^ ind S a) fun _ => 1), diag_lev i _⟩ :=
    Subtype.ext (emb_diagonal_eq_diagonal_extend f _)
  rw [MonoidHom.comp_apply, this]

end ArtinGaloisProofs.BorelFunctionalGoodOrdering
