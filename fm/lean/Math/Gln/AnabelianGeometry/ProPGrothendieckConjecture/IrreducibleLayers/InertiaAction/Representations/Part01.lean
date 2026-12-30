import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.InertiaAction.Statements.AdmissibleFunctions

noncomputable section
namespace ProPGrothendieck.IR.J2
open Filter Topology Matrix Module Polynomial
open ProPGrothendieck.SurfaceGroupOuterActions (bc)
open scoped Kronecker
theorem isSemisimple_of_injective_intertwiner {K V W : Type} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W] [FiniteDimensional K W] {f : End K V} {g : End K W} (a : V →ₗ[K] W) (i : Function.Injective a)
    (h : ∀ v, a (f v) = g (a v)) (s : g.IsSemisimple) : f.IsSemisimple := by
  have k : ∀ (P : K[X]) v, a (aeval f P v) = aeval g P (a v) := fun P => by
    induction P using Polynomial.induction_on with
    | C c => simp
    | add _ _ x y => simp [x, y]
    | monomial n c x => exact fun v => by rw [pow_succ, ← mul_assoc, map_mul, map_mul (aeval g), aeval_X, aeval_X, End.mul_apply, End.mul_apply, x, h]
  exact End.isSemisimple_of_squarefree_aeval_eq_zero s.minpoly_squarefree (LinearMap.ext fun v => i (by rw [k, minpoly.aeval]; simp))
theorem fn_of (k1 : K1) (fl : NaturalFamilyIsFunctional) : NaturalFamilyIsPoint := by
  intro p _ Γ _ _ _ z h
  obtain ⟨-, k2, k3, -⟩ := k1 p Γ
  obtain ⟨ζ, z0, hz⟩ := fl p Γ z fun ι κ _ _ _ _ ρ ρ' A c c' => (h ι κ ρ ρ' c c').2.2.1 A
  have ge : ∀ {f g}, f =ᶠ[𝓝 1] g → ζ f = ζ g := fun e => sub_eq_zero.1 ((map_sub ζ _ _).symm.trans (z0 _ (e.mono fun _ => sub_eq_zero.2)))
  have sp := fun f m => k2 ⊥ inferInstance f m (.of_forall fun x o => by rw [Subgroup.mem_bot.1 o, mul_one])
  refine ⟨ζ, ⟨?_, z0, fun f a g b => ?_, fun m ρ o => ?_⟩, hz⟩
  · have := (hz Unit 1 continuous_const).trans (h Unit Unit 1 1 continuous_const continuous_const).2.1
    exact (congrArg ζ (funext fun _ => (map_one (algebraMap ℚ_[p] ℂ_[p])).symm)).trans (congrFun (congrFun this ()) ())
  · refine Submodule.span_induction₂ (p := fun f g _ _ => ζ (f * g) = ζ f * ζ g) ?_ (by simp) (by simp) (fun _ _ _ _ _ _ x y => by simp only [add_mul, map_add, x, y])
      (fun _ _ _ _ _ _ x y => by simp only [mul_add, map_add, x, y]) (fun _ _ _ _ _ x => by rw [smul_mul_assoc, map_smul, map_smul, x, smul_mul_assoc])
      (fun _ _ _ _ _ x => by rw [mul_smul_comm, map_smul, map_smul, x, mul_smul_comm]) (sp f a) (sp g b)
    rintro f g ⟨m, ρ, i, k, c, -, e⟩ ⟨m', ρ', i', k', c', -, e'⟩
    let r : Γ →* Matrix (Fin m × Fin m') (Fin m × Fin m') ℚ_[p] := ⟨⟨fun x => ρ x ⊗ₖ ρ' x, by simp⟩, fun x y => by simp [mul_kronecker_mul]⟩
    have := (hz _ r (continuous_matrix fun a b => (c.matrix_elem a.1 b.1).mul (c'.matrix_elem a.2 b.2))).trans ((h _ _ ρ ρ' c c').2.2.2 r fun _ => rfl)
    rw [← hz _ ρ c, ← hz _ ρ' c'] at this
    rw [ge (e.mul e'), ge e, ge e']
    exact (congrArg ζ (funext fun _ => (map_mul (algebraMap ℚ_[p] ℂ_[p]) _ _).symm)).trans (congrFun (congrFun this (i, i')) (k, k'))
  obtain ⟨k, r, A, B, c, e, f⟩ := k3 m ρ o
  have a : bc A * mz ζ ρ = mz ζ r * bc A := by
    ext i j
    simp only [mul_apply, mz, of_apply, map_apply, mul_comm (ζ _), ← smul_eq_mul, ← map_smul, ← map_sum]
    refine ge (f.mono fun x o => ?_)
    simpa [mul_apply, mul_comm, Algebra.smul_def] using congrArg (algebraMap ℚ_[p] ℂ_[p]) (congrFun (congrFun o.1 i) j)
  refine isSemisimple_of_injective_intertwiner (toLin' (bc A)) (Function.LeftInverse.injective (g := toLin' (bc B)) fun v => ?_) (fun v => by rw [← toLin'_mul_apply, a, toLin'_mul_apply]) (hz _ r c ▸ (h _ _ r r c c).1)
  rw [← toLin'_mul_apply, ← Matrix.map_mul, e]
  simp
end ProPGrothendieck.IR.J2
