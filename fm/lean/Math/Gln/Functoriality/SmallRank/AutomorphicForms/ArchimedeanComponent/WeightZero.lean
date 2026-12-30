import Gln.Functoriality.SmallRank.AutomorphicForms.ArchimedeanComponent.CoefficientMaps
import Gln.Functoriality.SmallRank.AutomorphicForms.ArchimedeanComponent.UnitaryStructure
import Gln.Functoriality.SmallRank.AutomorphicForms.StrongMultiplicityOne.SplitPlaces
import Gln.Functoriality.SmallRank.TraceFormula.UnitaryComparison.Statement
import Gln.Functoriality.SmallRank.RealGroups.LanglandsClassification.Main
open NumberField Set Filter Topology Function MeasureTheory Matrix
open scoped ComplexConjugate InnerProductSpace Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryTraceComparison.Arc
open SymplecticTransfer LocalHarmonicAnalysis LocalHarmonicAnalysis.NumberFieldFlath LocalHarmonicAnalysis.GlobalFlathSymplectic AutomorphicRepresentationsGL ContinuousLinearMap
section abs
variable {H G G1 : Type} [Group H] [TopologicalSpace H] [Group G] [TopologicalSpace G] [Group G1] [TopologicalSpace G1]
theorem down {π : URep H} {X : URep G1} {j : G1 →* H} (hX : BoundedIntertwiners X (ur π) j ≠ ⊥)
    (dec : ∀ h, ∃ g c, (∀ a, c * j a = j a * c) ∧ h = c * j g) {A : URep G} {ι : G →* G1}
    (h : BoundedIntertwiners A (ur π) (j.comp ι) ≠ ⊥) : BoundedIntertwiners A (ur X) ι ≠ ⊥ := fun z => h (eq_bot_iff.2 fun S hS => by
  obtain ⟨T, hT, T0⟩ := (Submodule.ne_bot_iff _).1 hX
  obtain ⟨x, hx⟩ := DFunLike.ne_iff.1 T0
  refine ContinuousLinearMap.ext fun u => total π {y | ∃ c x, (∀ a, c * j a = j a * c) ∧ y = π.ρ c (T x)} ?_
    ⟨1, x, by simp, ((ur π).one _).symm⟩ hx ?_
  · rintro g _ ⟨c, x, hc, rfl⟩
    obtain ⟨g', c', a, e⟩ := dec (g * c)
    exact Submodule.subset_span ⟨c', X.ρ g' x, a, by rw [hT, ← (ur π).mul, ← (ur π).mul, e]⟩
  · rintro _ ⟨c, x, hc, rfl⟩
    have m : (ur π).L c ∘L T ∈ BoundedIntertwiners X (ur π) j := fun g u => by
      show π.ρ c (T _) = π.ρ _ (π.ρ c _)
      rw [hT, ← (ur π).mul, ← (ur π).mul, hc]; rfl
    have : adjoint ((ur π).L c ∘L T) ∘L S ∈ BoundedIntertwiners A (ur X) ι := fun g u =>
      (congrArg _ (hS g u)).trans (adj_tw _ _ _ (m _) _)
    have := congrArg (fun y => ⟪x, y⟫_ℂ) (DFunLike.congr_fun (z.le this) u)
    simp only [ContinuousLinearMap.comp_apply, adjoint_inner_right, _root_.zero_apply,
      inner_zero_right] at this
    exact this)
theorem hom_comp {A A' : URep G} {π : URep H} {j : G →* H} (h : BoundedIntertwiners A (ur A') (MonoidHom.id G) ≠ ⊥)
    (h' : BoundedIntertwiners A' (ur π) j ≠ ⊥) : BoundedIntertwiners A (ur π) j ≠ ⊥ := by
  have := A.nontriv
  obtain ⟨a, ha⟩ := exists_ne (0 : A.E)
  obtain ⟨x, hx⟩ := hom_co h a
  exact hom_ne_bot_of_unitaryEquiv (unitaryEquiv_of_coefficient_eq A A' ha hx) h'
end abs
section gen
variable {K : Type} [Field K] [NumberField K] {n : ℕ} {π : Cusp K (Fin n)}
theorem homG_ne_bot_of_occursIn_cusp {G : Type} [Group G] [TopologicalSpace G] (X : URep G) (i : G →* AutomorphicRepresentationsGL.GA K (Fin n)) (D : Dat π) (s0 : D.s = 0)
    {nrm : (AutomorphicRepresentationsGL.GA K (Fin n) → ℂ) → ENNReal} (hn : ∀ φ : π.1, ‖D.i φ‖ = (nrm φ.1).toReal) (h : OccursIn X i π.1 nrm) :
    BoundedIntertwiners X (ur D.E) i ≠ ⊥ := by
  obtain ⟨X₀, j, x0, h⟩ := h
  let f : X₀ →ₗᵢ[ℂ] D.E.E := ⟨D.i ∘ₗ (j ∘ₗ X₀.subtype).codRestrict _ fun y => (h _ y.2).1, fun y =>
    (hn _).trans ((congrArg _ (h _ y.2).2.1).trans (by simp))⟩
  obtain ⟨y, hy, y0⟩ := (Submodule.ne_bot_iff _).1 x0
  refine hom_gns X _ i (x := f ⟨y, hy⟩) y0 fun g => ?_
  have : D.E.ρ (i g) (f ⟨y, hy⟩) = f ⟨_, ((h y hy).2.2 g).1⟩ := by
    have := D.eqv (i g) ⟨_, (h y hy).1⟩
    rw [s0, zero_mul, Complex.exp_zero, one_smul] at this
    exact this.symm.trans (congrArg D.i (Subtype.ext ((h y hy).2.2 g).2.symm))
  exact (congrArg _ this).trans (f.inner_map_map _ _)
theorem loc_comp (hI : T.LocInf) (D : Dat π) (s0 : D.s = 0) (w : CP K) :
    ∃ (A : URep (GL (Fin n) ℂ)) (a : A.E), a ≠ 0 ∧ BoundedIntertwiners A (ur D.E) (jC w) ≠ ⊥ ∧ Ch (fun _ : GL (Fin n) ℂ => 1) ∧
      HasComplexParameter (MonoidHom.id _) (LinearMap.range (cf A (fun _ => 1) a)) (π.parC w) := by
  obtain ⟨A, χ, a, hA, e, hχ, a0, hs⟩ := arch' D tp ((MonoidHom.inr _ _).comp (MonoidHom.mulSingle (fun _ => GL (Fin n) ℂ) w))
      ((Pi.evalMonoidHom _ w).comp (MonoidHom.snd _ _)) (continuous_fst.comp (continuous_complexPlaceEmbedding w))
      ((continuous_apply w).comp continuous_snd) (by simp)
      (fun a b h => Prod.ext (by simp) (funext fun u => by
        by_cases e : u = w
        · subst e; simp [show b.2 u = 1 from h]
        · simp [e])) (fun k hk => ⟨one_mem _, fun u _ => by
        by_cases e : u = w
        · subst e; simpa using hk
        · simp [e]⟩)
      (fun k hk => hk.2 w trivial) (e := (Fintype.card (Fin n) * dK K : ℝ)⁻¹ * 2) fun g => by
      rw [tG, ideleNorm_eq_prod, div_eq_inv_mul, Finset.prod_eq_single (s := Finset.univ) w (fun u _ e => by simp [adelicDet, e]) (by simp)]
      simp [adelicDet, finiteIdelicNorm_one, mul_assoc]
  obtain rfl : χ = fun _ => 1 := funext fun g => by rw [e, s0, zero_mul, Complex.exp_zero]
  refine ⟨A, a, a0, hA, hχ, ?_⟩
  have ir := irrGK_range_coefficient A hχ a0
  have m : Maps (jC w) (LinearMap.range (cf A (fun _ => 1) a)) π.1 := by
    obtain ⟨φ, h1, h0⟩ := D.ex tp
    by_contra c
    refine h0 (Subtype.ext ((Submodule.span_le (p := ⊥)).2 ?_ (hs h1)))
    rintro _ ⟨T, t, -, f, hf, rfl⟩
    by_contra z
    exact c ⟨T, t, f, hf, z⟩
  exact (LocalHarmonicAnalysis.Lr.parC_iff_eq_of_irrGK_maps hI ⟨ir, m⟩ _).2 rfl
end gen
section cm
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
  {B : Type} [DivisionRing B] [Algebra E B] [StarRing B] [StarModule E B] (A : Arch n (E := E) B)
def qA : (A.I → GL (Fin n) ℂ) →* (CP E → GL (Fin n) ℂ) := MonoidHom.pi fun w =>
  (if A.φ (A.ix w) = coE w then MonoidHom.id _ else GeneralLinearGroup.map (starRingEnd ℂ)).comp
    (Pi.evalMonoidHom (fun _ => GL (Fin n) ℂ) (A.ix w))
def iH : (A.I → GL (Fin n) ℂ) →* AutomorphicRepresentationsGL.GA E (Fin n) := (MonoidHom.inl _ _).comp ((MonoidHom.inr _ _).comp (qA A))
theorem iH_eq : iA A = iH A := funext fun g => Prod.ext (Prod.ext rfl (funext fun w => by
  show ite _ _ _ = (ite _ _ _ : _ →* _) (g (A.ix w))
  split_ifs <;> rfl)) rfl
theorem qA_bijective : Bijective (qA A) := by
  have sp : ∀ w : CP E, InfinitePlace.mk (A.φ (A.ix w)) = w.1 := fun w => (A.bij.2 w.1).choose_spec
  have b : Bijective A.ix := ⟨fun w w' e => Subtype.ext (by rw [← sp, ← sp, e]), fun i =>
    ⟨⟨_, IsTotallyComplex.isComplex (InfinitePlace.mk (A.φ i))⟩, A.bij.1 (sp _)⟩⟩
  have c : Bijective (GeneralLinearGroup.map (n := Fin n) (starRingEnd ℂ)) :=
    Involutive.bijective fun g => Units.ext (Matrix.ext fun a b => Complex.conj_conj _)
  refine (Bijective.piMap (f := fun w : CP E => ⇑(if A.φ (A.ix w) = coE w then MonoidHom.id _ else
    GeneralLinearGroup.map (n := Fin n) (starRingEnd ℂ))) fun w => ?_).comp
    ((Equiv.ofBijective _ b).symm.arrowCongr (Equiv.refl (GL (Fin n) ℂ))).bijective
  split_ifs
  exacts [bijective_id, c]
theorem in_X {π : Cusp E (Fin n)} (D : Dat π) {X : URep (A.I → GL (Fin n) ℂ)} (hX : BoundedIntertwiners X (ur D.E) (iH A) ≠ ⊥) (w : CP E)
    {Y : URep (GL (Fin n) ℂ)} (h : BoundedIntertwiners Y (ur D.E) (jC w) ≠ ⊥) : BoundedIntertwiners Y (ur X)
      ((MulEquiv.ofBijective _ (qA_bijective A)).symm.toMonoidHom.comp (MonoidHom.mulSingle (fun _ => GL (Fin n) ℂ) w)) ≠ ⊥ := by
  refine down hX (fun g => ?_) (by
    convert h using 2
    exact MonoidHom.ext fun g => congrArg (fun x => (((1, x), 1) : AutomorphicRepresentationsGL.GA E (Fin n)))
      ((MulEquiv.ofBijective _ (qA_bijective A)).apply_symm_apply _))
  obtain ⟨x, hx⟩ := (qA_bijective A).2 g.1.2
  refine ⟨x, (1, g.2), fun a => Prod.ext (by simp) (by simp [iH]), Prod.ext (Prod.ext (funext fun u => ?_) ?_) ?_⟩
  · exact absurd u.2 (InfinitePlace.not_isReal_iff_isComplex.2 (IsTotallyComplex.isComplex _))
  · simp [iH, hx]
  · simp [iH]
end cm
end UnitaryTraceComparison.Arc
namespace UnitaryTraceComparison
open Arc LocalHarmonicAnalysis LocalHarmonicAnalysis.NumberFieldFlath LocalHarmonicAnalysis.GlobalFlathSymplectic AutomorphicRepresentationsGL
theorem tArchEq : TArchEq := fun H k _ _ n B _ _ _ _ A hn od Pi rc w0 => ⟨central_exponent_zero_of_RACSDC rc, by
  rintro Pi' rc' w0' X X' ⟨μ, D, hμ, hD, o⟩ ⟨μ', D', hμ', hD', o'⟩
  obtain ⟨d, s0, nd⟩ := dat' Pi (central_exponent_zero_of_RACSDC rc) μ D hμ hD
  obtain ⟨d', s0', nd'⟩ := dat' Pi' (central_exponent_zero_of_RACSDC rc') μ' D' hμ' hD'
  rw [iH_eq] at o o'
  have h := homG_ne_bot_of_occursIn_cusp X _ d s0 nd o
  have h' := homG_ne_bot_of_occursIn_cusp X' _ d' s0' nd' o'
  choose Y a a0 y c p using loc_comp H.B.locInf d s0
  refine unitaryEquiv_of_forall_factor_hom_ne_bot _ (MulEquiv.ofBijective _ (qA_bijective A)).symm.surjective Y X X' (fun w => in_X A d h w (y w))
    fun w => in_X A d' h' w ?_
  obtain ⟨Y', a', a0', y', -, p'⟩ := loc_comp H.B.locInf d' s0' w
  rw [par_eq H.X hn od rc' w0', ← par_eq H.X hn od rc w0] at p'
  refine hom_comp (hom_of_maps _ _ (c w) (a0 w) a0' (LocalHarmonicAnalysis.temperedParameterInjective n _ _ _ _ _ (a0 w) a0' (fun x hx => ?_) (p w) p')) y'
  rw [par_eq H.X hn od rc w0] at hx
  obtain ⟨_, -, rfl⟩ := Multiset.mem_map.1 hx
  rfl⟩
end UnitaryTraceComparison
