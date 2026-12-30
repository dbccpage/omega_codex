import Gln.ArtinConjecture.GaloisFields.Statements.GLnCohomology.TotallyComplex
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.GaloisFields.HomologicalAlgebra.ShapiroLemma.DoubleCosetCochains
import Gln.ArtinConjecture.GaloisFields.ClassFieldTheory.PadicAvatar.TeichmullerLifts
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspFormVectors.HeckeSums
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspFormVectors.LocalHeckeOperators
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain Matrix CategoryTheory
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.CochainHeckeOperator
open ArtinGalois.Z groupCohomology

variable {K : Type} [Field K] [NumberField K] {N : ℕ}

theorem placeEmbedding_val (w : RamanujanSelberg.Pl K) (h : GL (Fin N) (w.adicCompletion K)) (u : RamanujanSelberg.Pl K) (a b : Fin N) :
    (cpt u (finitePlaceInclusion₂ w h)).val a b = (1 : Matrix (Fin N) (Fin N) (u.adicCompletion K)) a b +
      RestrictedProduct.single (fun x : RamanujanSelberg.Pl K => x.adicCompletionIntegers K) w
        (h.val a b - (1 : Matrix (Fin N) (Fin N) (w.adicCompletion K)) a b) u := by
  show ((RamanujanSelberg.finitePlaceEmbedding w h).val a b).2 u = _
  rw [RamanujanSelberg.HeckeSumCosetOrbit.finiteInclusion_val_apply]
  refine congrArg (· + _) (?_ : ((1 : Matrix (Fin N) (Fin N) (RamanujanSelberg.Ad K)) a b).2 u = _)
  by_cases hab : a = b
  · subst hab; simp only [Matrix.one_apply_eq]; rfl
  · simp only [Matrix.one_apply_ne hab]; rfl

theorem placeComponent_placeEmbedding_self (w : RamanujanSelberg.Pl K) (h : GL (Fin N) (w.adicCompletion K)) : cpt w (finitePlaceInclusion₂ w h) = h :=
  Units.ext (Matrix.ext fun a b => by rw [placeEmbedding_val, RestrictedProduct.single_eq_same, add_sub_cancel])

theorem placeComponent_placeEmbedding_of_ne {w u : RamanujanSelberg.Pl K} (e : u ≠ w) (h : GL (Fin N) (w.adicCompletion K)) : cpt u (finitePlaceInclusion₂ w h) = 1 :=
  Units.ext (Matrix.ext fun a b => by rw [placeEmbedding_val, RestrictedProduct.single_eq_of_ne _ _ e, add_zero]; rfl)

theorem finiteAdelicGL_ext_placeComponent {g h : FiniteAdelicGeneralLinear₂ K N} (e : ∀ v, cpt v g = cpt v h) : g = h := AutomorphicRepresentationsGL.Loc.gl_ext e

theorem placeEmbedding_mul (w : RamanujanSelberg.Pl K) (x y : GL (Fin N) (w.adicCompletion K)) :
    (finitePlaceInclusion₂ w (x * y) : FiniteAdelicGeneralLinear₂ K N) = finitePlaceInclusion₂ w x * finitePlaceInclusion₂ w y := by
  show GeneralLinearGroup.map _ (RamanujanSelberg.finitePlaceEmbedding w (x * y)) = _
  rw [map_mul]; exact map_mul _ _ _

theorem placeEmbedding_inv (w : RamanujanSelberg.Pl K) (x : GL (Fin N) (w.adicCompletion K)) : (finitePlaceInclusion₂ w x⁻¹ : FiniteAdelicGeneralLinear₂ K N) = (finitePlaceInclusion₂ w x)⁻¹ := by
  show GeneralLinearGroup.map _ (RamanujanSelberg.finitePlaceEmbedding w x⁻¹) = _
  rw [map_inv]; exact map_inv _ _

theorem placeEmbedding_comm_of_component_eq_one (w : RamanujanSelberg.Pl K) (x : GL (Fin N) (w.adicCompletion K)) (g : FiniteAdelicGeneralLinear₂ K N) (hg : cpt w g = 1) :
    g * finitePlaceInclusion₂ w x = finitePlaceInclusion₂ w x * g := finiteAdelicGL_ext_placeComponent fun v => by
  by_cases hv : v = w
  · subst hv; simp [hg]
  · simp [placeComponent_placeEmbedding_of_ne hv]

theorem single_smul {p : ℕ} [Fact p.Prime] {ι : ℂ →+* ℂ_[p]} {e : (K →+* ℂ) → FiniteAdeles₈ K →+* ℂ_[p]}
    (he : ∀ σ, Continuous (e σ) ∧ ∀ x : K, e σ (algebraMap K (FiniteAdeles₈ K) x) = ι (σ x)) (σ : K →+* ℂ) {w : RamanujanSelberg.Pl K}
    (hw : (p : 𝓞 K) ∉ w.asIdeal) (h : GL (Fin N) (w.adicCompletion K)) :
    GeneralLinearGroup.map (e σ) (finitePlaceInclusion₂ w h) = 1 := by
  refine Units.ext (Matrix.ext fun a b => ?_)
  have hs : e σ (ArtinGaloisProofs.LocalIdeleConjugation.sg w 1) = 0 := ArtinGaloisProofs.LocalIdeleConjugation.apply_sg_one_eq_zero_of_notMem (j := ι) he σ hw
  have k : ((finitePlaceInclusion₂ w h).val a b - (1 : Matrix (Fin N) (Fin N) (FiniteAdeles₈ K)) a b) * (1 - ArtinGaloisProofs.LocalIdeleConjugation.sg w 1) = 0 :=
    AutomorphicRepresentationsGL.ext_ev fun v => by
      by_cases hv : v = w
      · subst hv; simp [ArtinGaloisProofs.LocalIdeleConjugation.eval_finiteAdeleSingle_self]
      · have := congrArg (fun x : GL (Fin N) (v.adicCompletion K) => x.val a b) (placeComponent_placeEmbedding_of_ne hv h)
        rw [map_mul, map_sub, show AutomorphicRepresentationsGL.ev v ((finitePlaceInclusion₂ w h).val a b) = _ from this, map_zero]
        refine mul_eq_zero.2 (Or.inl (sub_eq_zero.2 ?_))
        by_cases hab : a = b
        · subst hab
          exact (Matrix.one_apply_eq _).trans ((map_one (AutomorphicRepresentationsGL.ev v)).symm.trans (congrArg _ (Matrix.one_apply_eq _).symm))
        · exact (Matrix.one_apply_ne hab).trans ((map_zero (AutomorphicRepresentationsGL.ev v)).symm.trans (congrArg _ (Matrix.one_apply_ne hab).symm))
  have := congrArg (e σ) k
  rw [map_mul, map_sub, map_sub, map_one, hs, sub_zero, mul_one, map_zero, sub_eq_zero] at this
  refine this.trans ?_
  by_cases hab : a = b
  · subst hab; simp only [Matrix.one_apply_eq]; exact (map_one _).trans (Matrix.one_apply_eq _).symm
  · simp only [Matrix.one_apply_ne hab]; exact (map_zero _).trans (Matrix.one_apply_ne hab).symm

theorem V_trivial {K : IntermediateField ℚ ArtinSoluble.Qb} [NumberField K] {p : ℕ} [Fact p.Prime] {ι : ℂ →+* ℂ_[p]} {k : (K →+* ℂ) → Fin N → ℤ} {O : Subring ℂ_[p]}
    {δ : Type} [Fintype δ] [DecidableEq δ] {V : FiniteAdelicGeneralLinear₂ K N → Matrix δ δ ℂ_[p]} (hV : IsLat ι k O V) {w : RamanujanSelberg.Pl K}
    (hw : (p : 𝓞 K) ∉ w.asIdeal) (h : GL (Fin N) (w.adicCompletion K)) :
    V (finitePlaceInclusion₂ w h) = V 1 ∧ ∃ V₀ : Matrix δ δ O, V₀.map O.subtype = V 1 := by
  obtain ⟨-, hint, d, ξ, e, X, Y, -, he, -, -, hf⟩ := hV
  have h1 := hint 1 fun v => by rw [map_one]; exact one_mem _
  refine ⟨?_, Matrix.of fun a b => ⟨V 1 a b, h1 a b⟩, rfl⟩
  have key : ∀ σ, GeneralLinearGroup.map (e σ) (finitePlaceInclusion₂ w h)⁻¹ = GeneralLinearGroup.map (e σ) (1 : FiniteAdelicGeneralLinear₂ K N)⁻¹ := fun σ => by
    rw [map_inv, map_inv, map_one, single_smul he σ hw h]
  simp only [hf, key]

section op
variable {R M : Type} [CommRing R] [AddCommGroup M] [Module R M] {U : Subgroup (FiniteAdelicGeneralLinear₂ K N)} (ρ : Representation R U M)
  (w : RamanujanSelberg.Pl K)

def opH (O : Finset (GL (Fin N) (w.adicCompletion K) ⧸ RamanujanSelberg.KO w N))
    (hO : ∀ k ∈ RamanujanSelberg.KO w N, ∀ c ∈ O, k • c ∈ O)
    (hU : ∀ k ∈ RamanujanSelberg.KO w N, finitePlaceInclusion₂ w k ∈ U) (hw : ∀ u ∈ U, cpt w u ∈ RamanujanSelberg.KO w N)
    (hρ : ∀ k (hk : k ∈ RamanujanSelberg.KO w N) x, ρ ⟨finitePlaceInclusion₂ w k, hU k hk⟩ x = x) : EquivariantFunctions₃ U ρ →ₗ[R] EquivariantFunctions₃ U ρ where
  toFun f := ⟨fun g => ∑ c ∈ O, f.1 (g * finitePlaceInclusion₂ w c.out), fun u g => by
    obtain ⟨k, hk⟩ : ∃ k, cpt w u.1 = k := ⟨_, rfl⟩
    have hkK : k ∈ RamanujanSelberg.KO w N := hk ▸ hw _ u.2
    obtain ⟨u', hu⟩ : ∃ u' : U, u = ⟨finitePlaceInclusion₂ w k, hU k hkK⟩ * u' := ⟨_, (mul_inv_cancel_left _ u).symm⟩
    have hu1 : u.1 = finitePlaceInclusion₂ w k * u'.1 := congrArg Subtype.val hu
    have hu' : cpt w u'.1 = 1 := by
      have := congrArg (cpt w) hu1
      rw [map_mul, placeComponent_placeEmbedding_self, hk] at this
      exact mul_left_cancel (this.symm.trans (mul_one k).symm)
    have hρu : ρ u⁻¹ = ρ u'⁻¹ := by
      refine LinearMap.ext fun x => ?_
      have e : u'⁻¹ = u⁻¹ * ⟨finitePlaceInclusion₂ w k, hU k hkK⟩ := by rw [hu, _root_.mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one]
      rw [e, map_mul, Module.End.mul_apply, hρ _ hkK]
    show ∑ c ∈ O, f.1 (g * u.1 * finitePlaceInclusion₂ w c.out) = ρ u⁻¹ (∑ c ∈ O, f.1 (g * finitePlaceInclusion₂ w c.out))
    rw [map_sum]
    refine Finset.sum_nbij' (fun c => k • c) (fun c => k⁻¹ • c) (fun c hc => hO k hkK c hc)
      (fun c hc => hO _ (inv_mem hkK) c hc) (fun c _ => inv_smul_smul k c) (fun c _ => smul_inv_smul k c) fun c _ => ?_
    obtain ⟨⟨k', hk'⟩, e⟩ : ∃ k' : RamanujanSelberg.KO w N, k * c.out = (k • c).out * k'.1 := by
      refine ⟨⟨(k • c).out⁻¹ * (k * c.out), QuotientGroup.eq.1 ?_⟩, (mul_inv_cancel_left _ _).symm⟩
      rw [QuotientGroup.out_eq']
      exact (congrArg (k • ·) (QuotientGroup.out_eq' c)).symm.trans rfl
    have e2 : g * u.1 * finitePlaceInclusion₂ w c.out = g * finitePlaceInclusion₂ w (k • c).out * (⟨finitePlaceInclusion₂ w k', hU k' hk'⟩ * u' : U).1 := by
      show g * u.1 * finitePlaceInclusion₂ w c.out = g * finitePlaceInclusion₂ w (k • c).out * (finitePlaceInclusion₂ w k' * u'.1)
      rw [hu1, mul_assoc g, mul_assoc (finitePlaceInclusion₂ w k), placeEmbedding_comm_of_component_eq_one w _ _ hu', ← mul_assoc (finitePlaceInclusion₂ w k), ← placeEmbedding_mul, e,
        placeEmbedding_mul]
      simp only [mul_assoc]
    rw [e2, f.2, hρu]
    have e3 : (⟨finitePlaceInclusion₂ w k', hU k' hk'⟩ * u' : U)⁻¹ = u'⁻¹ * ⟨finitePlaceInclusion₂ w k'⁻¹, hU _ (inv_mem hk')⟩ := by
      refine Subtype.ext ?_
      show (finitePlaceInclusion₂ w k' * u'.1)⁻¹ = u'.1⁻¹ * finitePlaceInclusion₂ w k'⁻¹
      rw [_root_.mul_inv_rev, placeEmbedding_inv]
    rw [e3, map_mul, Module.End.mul_apply, hρ _ (inv_mem hk')]⟩
  map_add' f f' := Subtype.ext (funext fun g => Finset.sum_add_distrib)
  map_smul' r f := Subtype.ext (funext fun g => by
    show ∑ c ∈ O, r • f.1 (g * finitePlaceInclusion₂ w c.out) = r • ∑ c ∈ O, f.1 (g * finitePlaceInclusion₂ w c.out)
    exact Finset.smul_sum.symm)

theorem exists_hecke (hU : ∀ k ∈ RamanujanSelberg.KO w N, finitePlaceInclusion₂ w k ∈ U) (hw : ∀ u ∈ U, cpt w u ∈ RamanujanSelberg.KO w N)
    (hρ : ∀ k (hk : k ∈ RamanujanSelberg.KO w N) x, ρ ⟨finitePlaceInclusion₂ w k, hU k hk⟩ x = x) (j : ℕ) :
    ∃ t : LevelCochainComplex₄ U ρ ⟶ LevelCochainComplex₄ U ρ, IsHecke w j t := by
  obtain ⟨ϖ₀, h₀⟩ : ∃ ϖ, RamanujanSelberg.Unif w ϖ := by
    obtain ⟨q, hq⟩ := w.valuation_exists_uniformizer K
    have h : Valued.v (q : w.adicCompletion K) = WithZero.exp (-1 : ℤ) := by
      rw [HeightOneSpectrum.valuedAdicCompletion_eq_valuation', hq]
    exact ⟨Units.mk0 _ fun h0 => by rw [h0, map_zero] at h; exact WithZero.exp_ne_zero h.symm, h⟩
  let t₀ : GL (Fin N) (w.adicCompletion K) := RamanujanSelberg.blockScalarDiagonal j ϖ₀
  have hfin : (MulAction.orbit (RamanujanSelberg.KO w N) (t₀ : GL (Fin N) (w.adicCompletion K) ⧸ RamanujanSelberg.KO w N)).Finite := by
    have ho : IsOpen (RamanujanSelberg.KO w N : Set (GL (Fin N) (w.adicCompletion K))) := by rw [RamanujanSelberg.HeckeCosetSatake.integralGeneralLinearAt_eq_integralGL]; exact SymplecticTransfer.integralGLSubgroup_open
    have hc : IsCompact (RamanujanSelberg.KO w N : Set (GL (Fin N) (w.adicCompletion K))) := by rw [RamanujanSelberg.HeckeCosetSatake.integralGeneralLinearAt_eq_integralGL]; exact SymplecticTransfer.integralGLSubgroup_compact
    have : DiscreteTopology (GL (Fin N) (w.adicCompletion K) ⧸ RamanujanSelberg.KO w N) := QuotientGroup.discreteTopology ho
    refine ((hc.image (continuous_quotient_mk'.comp (continuous_mul_const t₀))).finite_of_discrete).subset ?_
    rintro _ ⟨k, rfl⟩
    exact ⟨k, k.2, rfl⟩
  have horb : ∀ k ∈ RamanujanSelberg.KO w N, ∀ c ∈ hfin.toFinset, k • c ∈ hfin.toFinset := fun k hk c hc => by
    rw [Set.Finite.mem_toFinset] at hc ⊢
    exact MulAction.mem_orbit_of_mem_orbit (⟨k, hk⟩ : RamanujanSelberg.KO w N) hc
  let H := opH ρ w hfin.toFinset horb hU hw hρ
  have hint : ∀ γ, H ∘ₗ EquivariantFunctionsRep₂ U ρ γ = EquivariantFunctionsRep₂ U ρ γ ∘ₗ H := fun γ => LinearMap.ext fun f => Subtype.ext <| funext fun g => by
    show ∑ c ∈ hfin.toFinset, f.1 (_ * (g * finitePlaceInclusion₂ w c.out)) = ∑ c ∈ hfin.toFinset, f.1 (_ * g * finitePlaceInclusion₂ w c.out)
    simp [mul_assoc]
  refine ⟨cochainsMap (MonoidHom.id _) (Rep.ofHom ⟨H, hint⟩), fun ϖ hϖ q c γ g => ?_⟩
  have hco : ((RamanujanSelberg.blockScalarDiagonal j ϖ : GL (Fin N) (w.adicCompletion K)) : _ ⧸ RamanujanSelberg.KO w N) = (t₀ : _ ⧸ RamanujanSelberg.KO w N) := by
    have e : ϖ = ϖ₀ * (ϖ₀⁻¹ * ϖ) := by simp
    rw [e, RamanujanSelberg.HeckeSumCosetOrbit.blockScalarDiagonal_mul_local]
    refine QuotientGroup.mk_mul_of_mem _ (RamanujanSelberg.HeckeSumCosetOrbit.blockScalarDiagonal_mem_integralGeneralLinearAt w j _ ?_)
    rw [Units.val_mul, map_mul, Units.val_inv_eq_inv_val, map_inv₀, show Valued.v ϖ.val = _ from hϖ,
      show Valued.v ϖ₀.val = _ from h₀]
    simp
    all_goals (first | rfl | assumption | exact Subsingleton.elim _ _ | infer_instance | fun_prop | (simp; done) | ring1 | omega | positivity | (norm_num; done) | (ext; simp; done) | (congr 1; done) | (simp_all; done) | exact Measurable.aemeasurable (by first | assumption | fun_prop | solve_by_elim))
  rw [hco, finsum_mem_eq_finite_toFinset_sum _ hfin]
  rfl

end op
end ArtinGaloisProofs.CochainHeckeOperator
