import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedLine.Curves.CuspRootsOfUnity

namespace AbsoluteGrothendieck.PuncturedLineGroup.Cv
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion
open AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch AbsoluteGrothendieck.CurveSurfaceGroup AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.RootsOfUnityAtCusps
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem exists_compatible_primitiveRoots_of_generators {k : Type} [Field k] [CharZero k] [IsAlgClosed k] {M : Type} [Field M] [Algebra (RatFunc k) M]
    [FiniteDimensional (RatFunc k) M] [Algebra k M] [IsScalarTower k (RatFunc k) M]
    {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] {g n : ℕ} {α β : Fin g → F} {x : Fin n → F}
    {b : Fin n → Place k M} {ρ : GaM M →* F} (hP : MarkSys p α β x) (hb : Function.Injective b) (hc : Continuous ρ)
    (hin : ∀ (V : Place k M) (O' : ValuationSubring (AlgebraicClosure M)) (δ : GaM M), (∀ d : Fin n, b d ≠ V) →
      Ine V O' δ → ρ δ = 1)
    (hO : ∀ c : Fin n, ∃ O' : ValuationSubring (AlgebraicClosure M),
      O'.comap (algebraMap M (AlgebraicClosure M)) = (b c).1 ∧
      ∀ f : F, (∃ γ : GaM M, Ine (b c) O' γ ∧ ρ γ = f) ↔ f ∈ Cyc (x c)) :
    ∃ ε : ℕ → k, (∀ e : ℕ, IsPrimitiveRoot (ε e) (p ^ e) ∧ ε (e + 1) ^ p = ε e) ∧
      ∀ c : Fin n, ∃ (O : ValuationSubring (AlgebraicClosure M)) (γ : GaM M),
      O.comap (algebraMap M (AlgebraicClosure M)) = (b c).1 ∧ (∀ z : AlgebraicClosure M, z ∈ O ↔ γ z ∈ O) ∧
      IsConj (ρ γ) (x c) ∧ ∀ (t : M) (e : ℕ) (r : AlgebraicClosure M), IsUnif (b c) t →
        r ^ p ^ e = algebraMap M (AlgebraicClosure M) t →
        γ r = algebraMap M (AlgebraicClosure M) (algebraMap k M (ε e)) * r := by
  have : CharZero M := charZero_of_injective_algebraMap (algebraMap k M).injective
  have := isGalois_of_isAlgClosure_charZero₂ M (AlgebraicClosure M)
  have pos : ∀ e : ℕ, 0 < p ^ e := fun e => pow_pos (Fact.out : p.Prime).pos e
  choose O hO1 hO2 using hO
  choose γ hγ1 hγ2 using fun c : Fin n => (hO2 c (x c)).2 (Malnormality.self_mem_procyclic _)
  have hA : ∀ (e : ℕ) (c : Fin n), ∃ ζ : k, nu_A (b c) (γ c) (p ^ e) ζ := fun e c => by
    obtain ⟨P, _, _, t, t1, t2⟩ := exists_finite_quotient_orderOf_cusp hP e c
    refine nu_prim (hγ1 c) (pos e) (t.comp ρ) (t1.comp_continuous hc) (by rw [MonoidHom.comp_apply, hγ2, t2])
      fun δ hδ => ?_
    rw [MonoidHom.comp_apply, MonoidHom.comp_apply, hγ2]
    exact Malnormality.procyclic_le_of_isClosed₄ (W := (Subgroup.zpowers (t (x c))).comap t)
      (isOpen_compl_iff.1 (t1 ((Subgroup.zpowers (t (x c)) : Set P)ᶜ)))
      (Subgroup.mem_zpowers _) ((hO2 c _).1 ⟨δ, hδ, rfl⟩)
  choose ζ hζ using hA
  let c0 : Fin n := ⟨0, hP.1⟩
  have he : ∀ (e : ℕ) (c : Fin n), ζ e c = ζ e c0 := fun e c => by
    classical
    by_cases hcc : c = c0
    · rw [hcc]
    obtain ⟨t, t1, t2⟩ := exists_locallyConstant_character_cusp_values hP (e := e) (Pi.single c0 1 - Pi.single c 1) (by simp [Finset.sum_sub_distrib])
    refine nu_eq (pos e) hb (hζ e) hcc (t.comp ρ) (t1.comp_continuous hc) (fun V O' δ hV hδ => ?_)
      fun d => by rw [MonoidHom.comp_apply, hγ2, t2]
    rw [MonoidHom.comp_apply, hin V O' δ hV hδ, map_one]
  have hu : ∀ (c : Fin n) (t : M) (e : ℕ) (r : AlgebraicClosure M), IsUnif (b c) t →
      r ^ p ^ e = algebraMap M (AlgebraicClosure M) t → γ c r = algebraMap k (AlgebraicClosure M) (ζ e c0) * r :=
    fun c t e r ht hr => by rw [(hζ e c).2 t r ht.1 hr, ord_unif _ ht, zpow_one, he]
  refine ⟨fun e => ζ e c0, fun e => ⟨(hζ e c0).1, ?_⟩, fun c => ⟨O c, γ c, hO1 c, (hγ1 c).2, by rw [hγ2],
    fun t e r ht hr => ?_⟩⟩
  · obtain ⟨t, ht⟩ := exists_isUnif_thm (b c0)
    obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap M (AlgebraicClosure M) t) (pos (e + 1))
    have hr' : (r ^ p) ^ p ^ e = algebraMap M (AlgebraicClosure M) t := by
      rw [← pow_mul, ← pow_succ', hr]
    refine eq_of_algebraMap_mul_eq (nu_ne (pos e) ht.1 hr') ?_
    rw [← hu c0 t e _ ht hr', map_pow (γ c0), hu c0 t _ r ht hr, mul_pow, map_pow]
  · rw [hu c t e r ht hr, IsScalarTower.algebraMap_apply k M (AlgebraicClosure M)]

end
end AbsoluteGrothendieck.PuncturedLineGroup.Cv
