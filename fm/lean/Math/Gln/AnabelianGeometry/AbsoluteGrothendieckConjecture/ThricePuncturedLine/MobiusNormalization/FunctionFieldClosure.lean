import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ThricePuncturedLine.MobiusNormalization.CoordinateProperties
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MarkedLineExtensions.LineInertia.Main

namespace AbsoluteGrothendieck.ThricePuncturedLine
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.L0 AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch AbsoluteGrothendieck.CrossedProductTowers.LN AbsoluteGrothendieck.PuncturedLineInertia AbsoluteGrothendieck.PuncturedLineInertia.In AbsoluteGrothendieck.PuncturedLineInertia.LineGaloisGroup Topology
open AbsoluteGrothendieck.LocalLinesDensityOne (Geo)
noncomputable section
variable {p : ℕ} [Fact p.Prime] {d : Fin 3 → Option (Qb p)} {t : RatFuncAlgClosure p}

theorem lb_ex (h : Transcendental ℚ_[p] t) : ∃ (_ : Algebra (RatFunc ℚ_[p]) (RatFuncAlgClosure p))
    (_ : IsScalarTower ℚ_[p] (RatFunc ℚ_[p]) (RatFuncAlgClosure p)), algebraMap (RatFunc ℚ_[p]) (RatFuncAlgClosure p) RatFunc.X = t := by
  let φ : RatFunc ℚ_[p] →ₐ[ℚ_[p]] RatFuncAlgClosure p := RatFunc.liftAlgHom (Polynomial.aeval t) fun q hq => by
    rw [Submonoid.mem_comap, mem_nonZeroDivisors_iff_ne_zero]
    exact fun e => h ⟨q, nonZeroDivisors.ne_zero hq, e⟩
  letI : Algebra (RatFunc ℚ_[p]) (RatFuncAlgClosure p) := φ.toRingHom.toAlgebra
  refine ⟨this, IsScalarTower.of_algebraMap_eq fun c => (φ.commutes c).symm, ?_⟩
  show φ RatFunc.X = t
  have h1 := RatFunc.liftAlgHom_apply_div (Polynomial.aeval t) (fun q hq => by
    rw [Submonoid.mem_comap, mem_nonZeroDivisors_iff_ne_zero]
    exact fun e => h ⟨q, nonZeroDivisors.ne_zero hq, e⟩) Polynomial.X 1
  rw [map_one, map_one, div_one, div_one, RatFunc.algebraMap_X, Polynomial.aeval_X] at h1
  exact h1

variable [Algebra (RatFunc ℚ_[p]) (RatFuncAlgClosure p)] [IsScalarTower ℚ_[p] (RatFunc ℚ_[p]) (RatFuncAlgClosure p)]

theorem fixes_algebraMap_ratFunc_mobiusCoord (T : RatFuncAlgClosure p ≃+* RatFuncAlgClosure p)
    (h1 : T (algebraMap (RatFunc ℚ_[p]) (RatFuncAlgClosure p) RatFunc.X) = algebraMap (RatFunc ℚ_[p]) (RatFuncAlgClosure p) RatFunc.X)
    (h2 : ∀ c : ℚ_[p], T (algebraMap ℚ_[p] (RatFuncAlgClosure p) c) = algebraMap ℚ_[p] (RatFuncAlgClosure p) c) (f : RatFunc ℚ_[p]) :
    T (algebraMap (RatFunc ℚ_[p]) (RatFuncAlgClosure p) f) = algebraMap (RatFunc ℚ_[p]) (RatFuncAlgClosure p) f := by
  have h : T.toRingHom.comp (algebraMap (RatFunc ℚ_[p]) (RatFuncAlgClosure p)) = algebraMap (RatFunc ℚ_[p]) (RatFuncAlgClosure p) := by
    refine IsLocalization.ringHom_ext (nonZeroDivisors (Polynomial ℚ_[p])) (Polynomial.ringHom_ext (fun c => ?_) ?_)
    · have h3 := h2 c
      rw [IsScalarTower.algebraMap_apply ℚ_[p] (RatFunc ℚ_[p]) (RatFuncAlgClosure p)] at h3
      simpa using h3
    · simpa using h1
  exact RingHom.congr_fun h f

theorem isAlgClosure_ratFunc_of_mobius (hd : Function.Injective d) (h : lb_Mob d (algebraMap (RatFunc ℚ_[p]) (RatFuncAlgClosure p) RatFunc.X)) :
    IsAlgClosure (RatFunc ℚ_[p]) (RatFuncAlgClosure p) := by
  let S := algebraicClosure (RatFunc ℚ_[p]) (RatFuncAlgClosure p)
  have hC : ∀ c : Qb p, cst p c ∈ S := fun c => mem_algebraicClosure_iff'.2
    (lb_alg.2 ⟨c, rfl⟩ : IsAlgebraic ℚ_[p] (cst p c)).isIntegral.tower_top
  have hq : ∀ c : ℚ_[p], algebraMap ℚ_[p] (RatFuncAlgClosure p) c ∈ S := fun c => hC _
  have hX : algebraMap (RatFunc ℚ_[p]) (RatFuncAlgClosure p) RatFunc.X ∈ S := S.algebraMap_mem _
  have hT : tt p ∈ S := by
    obtain ⟨a, b, a', b', e⟩ := lb_tt hd h
    rw [e]
    exact div_mem (sub_mem (mul_mem hX (hq _)) (hq _)) (sub_mem (mul_mem hX (hq _)) (hq _))
  have hP : ∀ f : Polynomial (Qb p),
      algebraMap (RatFunc (Qb p)) (RatFuncAlgClosure p) (algebraMap _ (RatFunc (Qb p)) f) ∈ S := fun f => by
    induction f using Polynomial.induction_on' with
    | add a b ha hb => rw [map_add, map_add]; exact add_mem ha hb
    | monomial n a =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, RatFunc.algebraMap_C, RatFunc.algebraMap_X,
        map_mul, map_pow]
      exact mul_mem (hC a) (pow_mem hT n)
  have hR : ∀ f : RatFunc (Qb p), algebraMap (RatFunc (Qb p)) (RatFuncAlgClosure p) f ∈ S := fun f => by
    rw [← RatFunc.num_div_denom f, map_div₀]
    exact div_mem (hP _) (hP _)
  refine ⟨inferInstance, ⟨fun z => ?_⟩⟩
  obtain ⟨q, hq1, hq2⟩ : IsIntegral (RatFunc (Qb p)) z := Algebra.IsIntegral.isIntegral z
  let f : RatFunc (Qb p) →+* S := (algebraMap (RatFunc (Qb p)) (RatFuncAlgClosure p)).codRestrict S hR
  have h1 : IsIntegral S z := ⟨q.map f, hq1.map f, by rw [Polynomial.eval₂_map]; exact hq2⟩
  exact (isIntegral_trans (R := RatFunc ℚ_[p]) z h1).isAlgebraic

def lb_psi (h : lb_Mob d (algebraMap (RatFunc ℚ_[p]) (RatFuncAlgClosure p) RatFunc.X)) {T : RatFuncAlgClosure p ≃+* RatFuncAlgClosure p} {σ : padicAbsGaloisGroup p}
    (hT : isConstantsLift T σ) : RatFuncAlgClosure p ≃ₐ[RatFunc ℚ_[p]] RatFuncAlgClosure p :=
  AlgEquiv.ofRingEquiv (f := T) (fixes_algebraMap_ratFunc_mobiusCoord T (fixes_mobiusCoord_of_fixes_coord h T hT.1 fun c => by rw [lb_q, hT.2, σ.commutes])
    fun c => by rw [lb_q, hT.2, σ.commutes])

theorem lb_geo (hd : Function.Injective d) (h : lb_Mob d (algebraMap (RatFunc ℚ_[p]) (RatFuncAlgClosure p) RatFunc.X))
    (γ : Geo ℚ_[p] (RatFuncAlgClosure p)) : isConstantsLift (γ : RatFuncAlgClosure p ≃ₐ[RatFunc ℚ_[p]] RatFuncAlgClosure p).toRingEquiv 1 :=
  ⟨fixes_coord_of_fixes_mobiusCoord hd h _ (γ.1.commutes _) fun c => γ.2 _ (isAlgebraic_algebraMap c),
    fun c => γ.2 _ (lb_alg.2 ⟨c, rfl⟩)⟩

def lb_phi (hd : Function.Injective d) (h : lb_Mob d (algebraMap (RatFunc ℚ_[p]) (RatFuncAlgClosure p) RatFunc.X)) :
    Geo ℚ_[p] (RatFuncAlgClosure p) →* RatFuncAbsGaloisGroup p :=
  MonoidHom.mk' (fun γ => geometricElementOfIdentityLift (lb_geo hd h γ)) fun _ _ => AlgEquiv.ext fun _ => rfl

theorem lb_phi_apply (hd : Function.Injective d) (h : lb_Mob d (algebraMap (RatFunc ℚ_[p]) (RatFuncAlgClosure p) RatFunc.X))
    (γ : Geo ℚ_[p] (RatFuncAlgClosure p)) (z : RatFuncAlgClosure p) : lb_phi hd h γ z = (γ : RatFuncAlgClosure p ≃ₐ[RatFunc ℚ_[p]] RatFuncAlgClosure p) z := rfl

theorem lb_phi_surj (hd : Function.Injective d) (h : lb_Mob d (algebraMap (RatFunc ℚ_[p]) (RatFuncAlgClosure p) RatFunc.X)) :
    Function.Surjective (lb_phi hd h) := fun γ =>
  ⟨⟨lb_psi h (geometric_automorphism_lifts_one γ), fun z hz => by
    obtain ⟨c, rfl⟩ := lb_alg.1 hz
    exact galois_fixes_const₂ p γ c⟩, AlgEquiv.ext fun _ => rfl⟩

theorem lb_phi_cont (hd : Function.Injective d) (h : lb_Mob d (algebraMap (RatFunc ℚ_[p]) (RatFuncAlgClosure p) RatFunc.X)) :
    Continuous (lb_phi hd h) := by
  have := isAlgClosure_ratFunc_of_mobius hd h
  have := IsAlgClosure.isAlgebraic (R := RatFunc ℚ_[p]) (K := RatFuncAlgClosure p)
  refine continuous_galoisHom_of_stabilizer_mem_nhds _ fun x => ?_
  exact ((continuous_subtype_val (p := fun γ => γ ∈ Geo ℚ_[p] (RatFuncAlgClosure p))).continuousAt
    (x := (1 : Geo ℚ_[p] (RatFuncAlgClosure p)))).preimage_mem_nhds (algEquiv_stabilizer_mem_nhds_one (K := RatFunc ℚ_[p]) x)

end
end AbsoluteGrothendieck.ThricePuncturedLine
