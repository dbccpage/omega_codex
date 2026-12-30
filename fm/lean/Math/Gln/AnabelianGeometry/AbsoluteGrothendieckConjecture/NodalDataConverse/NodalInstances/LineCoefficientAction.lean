import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalDataConverse.NodalInstances.LineFinitePlaces
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedLine.LineGroup.GaloisClosureAutomorphisms
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalDataConverse.ExistenceStatement

namespace AbsoluteGrothendieck.NodalDataConverse.In
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch AbsoluteGrothendieck.PuncturedLineInertia.LineGaloisGroup AbsoluteGrothendieck.MarkedGraphOfGroups Topology
open AbsoluteGrothendieck.L0 (Qb)
noncomputable section
variable {p : ℕ} [Fact p.Prime]

def in_act : padicAbsGaloisGroup p →* RingAut (RatFunc (Qb p)) :=
  MonoidHom.mk' ratFuncCoefficientwiseAction fun σ τ => RingEquiv.ext fun z =>
    RingHom.congr_fun (ratFunc_ringHom_ext (ratFuncCoefficientwiseAction (σ * τ)).toRingHom ((ratFuncCoefficientwiseAction σ).toRingHom.comp (ratFuncCoefficientwiseAction τ).toRingHom)
      (by change ratFuncCoefficientwiseAction _ _ = ratFuncCoefficientwiseAction σ (ratFuncCoefficientwiseAction τ _); rw [ratFuncGaloisAction_X, ratFuncGaloisAction_X, ratFuncGaloisAction_X])
      fun c => by change ratFuncCoefficientwiseAction _ _ = ratFuncCoefficientwiseAction σ (ratFuncCoefficientwiseAction τ _); rw [ratFuncGaloisAction_C, ratFuncGaloisAction_C, ratFuncGaloisAction_C]; rfl) z

theorem in_semi (σ : padicAbsGaloisGroup p) (s : Qb p) :
    ratFuncCoefficientwiseAction σ (algebraMap (Qb p) (RatFunc (Qb p)) s) = algebraMap (Qb p) (RatFunc (Qb p)) (σ s) := ratFuncGaloisAction_C σ s

theorem in_u_fix (σ : padicAbsGaloisGroup p) (j : ℕ) : ratFuncCoefficientwiseAction σ (in_u (j : Qb p)) = in_u (j : Qb p) := by
  rw [in_u, map_sub, ratFuncGaloisAction_X, in_semi, map_natCast]

theorem stabilizer_polynomial_mem_nhds_one (f : Polynomial (Qb p)) : {σ : padicAbsGaloisGroup p | ratFuncCoefficientwiseAction σ (algebraMap _ (RatFunc (Qb p)) f) =
    algebraMap _ (RatFunc (Qb p)) f} ∈ 𝓝 (1 : padicAbsGaloisGroup p) := by
  induction f using Polynomial.induction_on' with
  | add f g hf hg =>
    filter_upwards [hf, hg] with σ h1 h2
    rw [map_add, map_add, h1, h2]
  | monomial m a =>
    filter_upwards [algEquiv_stabilizer_mem_nhds_one (K := ℚ_[p]) a] with σ h1
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, RatFunc.algebraMap_X, RatFunc.algebraMap_C, map_mul,
      map_pow, ratFuncGaloisAction_X, ratFuncGaloisAction_C, h1]

theorem stabilizer_ratFunc_mem_nhds_one (z : RatFunc (Qb p)) : {σ : padicAbsGaloisGroup p | ratFuncCoefficientwiseAction σ z = z} ∈ 𝓝 (1 : padicAbsGaloisGroup p) := by
  filter_upwards [stabilizer_polynomial_mem_nhds_one z.num, stabilizer_polynomial_mem_nhds_one z.denom] with σ h1 h2
  rw [← RatFunc.num_div_denom z, map_div₀, h1, h2]

theorem in_open (z : RatFunc (Qb p)) : IsOpen {σ : padicAbsGaloisGroup p | ratFuncCoefficientwiseAction σ z = z} := by
  let U : Subgroup (padicAbsGaloisGroup p) := (MulAction.stabilizer (RingAut (RatFunc (Qb p))) z).comap in_act
  exact Subgroup.isOpen_of_mem_nhds U (g := 1) (stabilizer_ratFunc_mem_nhds_one z)

abbrev lineCurveNatPoints (Γ : Subgroup (padicAbsGaloisGroup p)) {J : Type} (f : J → ℕ) : MarkedFunctionFieldAction p Γ J where
  M := RatFunc (Qb p)
  b c := ratFuncFinitePlace (f c : Qb p)
  a := in_act.comp Γ.subtype

theorem lineCurveNatPoints_valid_genus_zero (Γ : Subgroup (padicAbsGaloisGroup p)) {J : Type} {f : J → ℕ} (hf : Function.Injective f) :
    (lineCurveNatPoints Γ f).IsMarkedCurveOfGenus 0 :=
  ⟨genus_ratFunc_eq_zero, fun _ _ e => hf (Nat.cast_injective (ratFuncFinitePlace_injective e)),
    fun σ => ⟨in_semi σ.1, fun c z => mem_ratFuncFinitePlace_iff_map_mem (ratFuncCoefficientwiseAction σ.1) σ.1 (in_semi σ.1) (in_u_fix σ.1 (f c)) z⟩,
    fun z => (in_open z).preimage continuous_subtype_val⟩

theorem lineCurveNatPoints_par (Γ : Subgroup (padicAbsGaloisGroup p)) {J : Type} (f : J → ℕ) (c : J) :
    (lineCurveNatPoints Γ f).Par c (in_u (f c : Qb p)) := ⟨isUniformizer_ratFuncFinitePlace _, fun σ => in_u_fix σ.1 _⟩

variable (p)
theorem in_dat : ExistsCompleteCurveInstance p := by
  intro Γ k n S h θ hg hθ
  let f : GraphFlag k n → ℕ := fun b => (Fintype.equivFin (GraphFlag k n) b).1
  have hf : Function.Injective f := Fin.val_injective.comp (Fintype.equivFin _).injective
  refine ⟨⟨fun v => lineCurveNatPoints Γ fun b : S.Fa v => f b.1, h, fun _ b => in_u (f b.1 : Qb p), θ⟩,
    ⟨fun v => ?_, fun e => ⟨lineCurveNatPoints_par Γ _ _, lineCurveNatPoints_par Γ _ _, hθ e⟩⟩, rfl, rfl⟩
  rw [hg]
  exact lineCurveNatPoints_valid_genus_zero Γ (hf.comp Subtype.val_injective)

end
end AbsoluteGrothendieck.NodalDataConverse.In
