import Gln.GaussianModel.FiniteCovers.InfinitePlace.WeilFormulaBound
import Gln.GaussianModel.QuaternionForms.LocalFactors.ExplicitFormulaFields

noncomputable section
namespace FiniteCoverTheory.Infinity
open QuaternionForms QuaternionForms.Cone QuaternionForms.Translations GaussianFoundations.Laurent MeasureTheory Set Function Filter
open GaussianFoundations (Flow)
open scoped ENNReal NNReal
variable {K : Type} [CField K] {α : Translations K Flow.line} {Z : Flow} {X : α.Extension Z} {κ : Measure Z}

def toUnitary (ρ : GaussianFoundations.Zeros.URep Z) : Z →ₜ* Matrix.unitaryGroup ρ.ι ℂ :=
  ⟨ρ.hom.codRestrict _ fun z => by rw [Matrix.mem_unitaryGroup_iff, ← ρ.unitary, ← map_mul, mul_inv_cancel, map_one], ρ.continuous.subtype_mk _⟩

theorem exists_factor {p : Nat.Primes} (ρ : GaussianFoundations.Zeros.URep Z) (j : WeilGroup p × S3 →ₜ* Z) {θ : WeilGroup p} (d : WeilGroup.deg θ = 1) :
    ∃ M, FactorOf (WeilGroup.Basic p) (fun x => ρ.char (j x)) M := by
  let e := Matrix.toEuclideanCLM (𝕜 := ℂ) (n := ρ.ι)
  let π : Representation ℂ (WeilGroup p × S3) (EuclideanSpace ℂ ρ.ι) := ⟨⟨fun x => (e (ρ.hom (j x))).1, by simp⟩, by simp⟩
  convert Factors.exists_prime (π := π) ⟨fun x => ContinuousLinearMap.norm_map_of_mem_unitary (Unitary.map_mem e (toUnitary ρ (j x)).2),
    fun y => (PiLp.continuous_toLp 2 _).comp ((ρ.continuous.comp j.2).matrix_mulVec continuous_const)⟩ d with _ x
  exact (Matrix.trace_toLin_eq _ (EuclideanSpace.basisFun ρ.ι ℂ).toBasis).symm

variable (X) in
structure AtInfinity where
  o : α.Place
  isOver : o.IsOver none
  C : o.Completion
  T : Largest C
  w : T.M.G ≃ₜ* WeilReal
  u (σ) : (w σ).1.1 = T.Y.u σ
  l : Localisation X T.M

theorem nonempty_atInfinity [α.Integral] (H : α.Hypothesis) (X : α.Extension Z) : Nonempty (AtInfinity X) :=
  have ⟨_, A⟩ := α.arithmetic
  have ⟨o, h⟩ := A.exists_place none
  have ⟨C⟩ := A.nonempty_completion o
  have ⟨T, w, _, u⟩ := exists_largest_infinity C H.infinity h
  ⟨o, h, C, T, w, u, T.localisation X⟩

namespace AtInfinity
variable (I : AtInfinity X)

def ι : WeilReal →ₜ* Z := ⟨.mk' (fun x => I.l.r (I.w.symm x)) (by simp), continuous_subtype_val.comp ((map_continuous I.l.r).comp I.w.symm.continuous)⟩

theorem ι_apply (x) : I.ι x = I.l.r (I.w.symm x) := rfl
@[simp] theorem ι_w (σ) : I.ι (I.w σ) = I.l.r σ := by simp [ι_apply]
theorem pos_r (σ) : Z.pos (I.l.r σ) = pos σ := I.l.r.pos_map σ
theorem pos_ι : ∀ x, Z.pos (I.ι x) = WeilReal.pos x := I.w.surjective.forall.2 fun σ => by rw [ι_w, pos_r, Factors.pos_eq (I.u σ)]
theorem above : I.l.o.IsOver none := I.l.above.isOver.2 I.isOver

theorem exists_ι {z} (m : z ∈ I.l.o.D) : ∃ x, I.ι x = z := let ⟨σ, e⟩ := I.l.surjective ⟨z, m⟩; ⟨I.w σ, by simp [e]⟩

theorem image_inertia : I.T.Y.image (inertia _) = Spin.pin := by
  rw [I.T.Y.image_of_bot I.T.bot]
  refine le_antisymm (Subgroup.map_le_iff_le_comap.2 fun σ _ => (Factors.mem_weil (I.u σ)).1 (I.w σ).2) fun q m => ?_
  obtain ⟨σ, e⟩ := I.w.surjective (Factors.polar (1, ⟨q, m⟩))
  have z : pos σ = 0 := by rw [← Factors.pos_eq (I.u σ), e, Factors.pos_eq (Factors.coe_polar _)]; rfl
  exact ⟨σ, z, Subtype.ext (show (I.T.Y.rot σ).1 = _ by simpa [e, Shape.u, z, Factors.coe_polar] using (I.u σ).symm)⟩

theorem isLocalMap : α.IsLocalMap X.β X.i ⊤ (·.1.1) I.ι :=
  ⟨_, I.C, _, I.w, I.l.e, I.isOver, I.T.top, ⟨_, _, I.T.obeys, I.T.bot, I.u⟩, I.l.base, by simpa using I.l.equivariant⟩

theorem exists_of_isLocalMap [α.Integral] {ι : WeilReal →ₜ* Z} (h : α.IsLocalMap X.β X.i ⊤ (·.1.1) ι) :
    ∃ (I : AtInfinity X) (g : Z), ∀ x, ι x = g * I.ι x * g⁻¹ := by
  obtain ⟨o, C, M, w, e, h, top, ⟨Δ, Y, y, bot, u⟩, base, act⟩ := h
  let T : Largest C := ⟨M, top, Δ, Y, y, bot⟩
  have l : Localisation X M := T.localisation X
  obtain ⟨g, -, c⟩ := X.out.conjugate l.e e fun a => by rw [base, l.base]
  refine ⟨⟨o, h, C, T, w, u, l⟩, g, fun x => ?_⟩
  have same (a) : X.β (ι x * g) a = X.β (g * l.r (w.symm x)) a := l.e.injective (by
    simpa only [c, l.equivariant, X.β.mul_apply, w.apply_symm_apply] using (act (w.symm x) a).symm)
  exact eq_mul_inv_of_mul_eq (mul_inv_eq_one.1 (X.β.faithful _ fun a => by rw [X.β.mul_apply, same]; exact X.β.inv_apply_apply ..))

variable (A : Arithmetic X.β κ)
include A

theorem periods {E : Type} [OpField E] (z : Special X.L E) : (∀ σ ∈ X.β.periods z, Z.pos σ = 0 ∨ ∃ p : Nat.Primes, Z.pos σ ∈ Spot.periods p) ∨
    ∃ g, ∀ σ ∈ X.β.periods z, ∃ x, σ = g * I.ι x * g⁻¹ := by
  by_cases n : X.β.periods z = ⊥
  · simp [n]
  have := A.closed
  obtain ⟨o, e⟩ := A.curve.some.exists_place n
  rw [show X.β.periods z = o.D from periods_congr ((congrArg Special.finite e.symm).trans (Special.finite_map ..))]
  obtain ⟨_ | p, h⟩ := A.exists_spot o
  · obtain ⟨g, rfl⟩ := A.conjugate I.above h
    exact .inr ⟨g, fun σ m => (I.exists_ι ((Place.mem_D_smul _).1 m)).imp fun x e => by simp [e, mul_assoc]⟩
  · exact .inl fun σ m => .inr ⟨p, Eq.subset h ⟨⟨σ, m⟩, rfl⟩⟩

theorem equation [α.Integral] (H : α.Hypothesis) {ρ a gamma} (t : IsTerms κ ρ a) (f : FactorOf WeilReal.Basic (fun x => ρ.char (I.ι x)) gamma) :
    ∃ M r, HasEquation gamma M r ∧ (∀ p : Nat.Primes, ∃ χ, FactorOf (WeilGroup.Basic p) χ (M p)) ∧ ∀ p s, 1 < s.re → M p s = GaussianFoundations.Statement.factorAt a p s := by
  have (p : Nat.Primes) : ∃ M, (∃ χ, FactorOf (WeilGroup.Basic p) χ M) ∧ ∀ s, 1 < s.re → M s = GaussianFoundations.Statement.factorAt a p s := by
    obtain ⟨_, B⟩ := α.arithmetic
    obtain ⟨o, h⟩ := B.exists_place p
    obtain ⟨C⟩ := B.nonempty_completion o
    obtain ⟨T⟩ := H.largest C h
    obtain ⟨w, u⟩ := H.exists_product T h
    have l := T.localisation X
    obtain ⟨D, μ, S, -, e⟩ := A.exists_splits (l.above.isOver.2 h) l.B
    have loc := e ▸ l.local h T.obeys
    have deg (σ) : pos σ = WeilGroup.deg (w σ).1 * Real.log p := by
      have := congrArg (Real.log ‖·‖) (u σ).2
      simp [WeilGroup.weilToQuaternion, norm_smul, Real.log_rpow (x := p) (mod_cast p.2.pos)] at this; linarith
    obtain ⟨θ, q⟩ := (Spot.cyclic loc.periods).exists_frobenius
    obtain ⟨M, f⟩ := exists_factor ρ ⟨.mk' (fun x => l.r (w.symm x)) (by simp), continuous_subtype_val.comp ((map_continuous l.r).comp w.symm.continuous)⟩
      (Int.cast_eq_one.1 ((mul_eq_right₀ (log_prime_pos p).ne').1 ((deg θ).symm.trans q)))
    exact ⟨M, ⟨_, f⟩, fun s z => Factors.factor_prime t S A.full T.bot loc w (u · |>.1) deg f
      (fun σ => congrArg (ρ.char <| l.r ·) (w.symm_apply_apply σ).symm) (by linarith)⟩
  choose M a b using this
  obtain ⟨D, μ, S, -, e⟩ := A.exists_splits I.above I.l.B
  obtain ⟨r, -, k⟩ := Factors.hasEquation t
    (Factors.arch_real t S A.full I.T.bot (e ▸ I.l.local I.isOver I.T.obeys) I.u I.image_inertia f fun σ => congrArg ρ.char (I.ι_w σ).symm) b
  exact ⟨M, r, k, a, b⟩

end AtInfinity
end FiniteCoverTheory.Infinity
