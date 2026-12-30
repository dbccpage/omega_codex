import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Families.LocalValues.ClassesModuloPowersEnv
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Statements.PeriodBound.ValuesAtPoint
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Families.LocalValues.LowFamiliesEnv
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Families.CoverFamilies.Main

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace TranscendenceDegreeOne.E
open AbcFoundations HCone HeightLimitLattices HeightLimitLattices.Gr HeightLimitLattices.WF FiniteLengthSystem PeriodBoundConeSystems JetModuleSystems JetModuleSystems.Vl JetModuleSystems.UltrafilterModuleSystem PP Classical
open MumfordTateTateForms.N (mx Tri)
open MumfordTateTateForms.LU (PadicSubfieldElementCondition)
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid
open JetModuleSystems.S MumfordTateTateForms.LG TranscendenceDegreeOne.E.Cx TranscendenceDegreeOne.E.Cx.Pt
open MvPowerSeries (coeff constantCoeff)
variable {K₀ : IntermediateField ℚ ℂ} {n g : ℕ} {Φ : Raw K₀ n g} {K : IntermediateField ℚ ℂ} [NumberField K]
  {A : Arith} {l k δ : ℕ} {Ax : Type} [Fintype Ax] [DecidableEq Ax] {p : ℕ} [Fact p.Prime] {c : Cx A Φ K l k δ Ax} {π : c.Pt p}
theorem tri_le {R G ι σ B B' : Type} [CommRing R] [Group G] [Fintype ι] [Fintype σ] [Fintype B] [Fintype B'] [DecidableEq ι] [DecidableEq σ] [DecidableEq B] [DecidableEq B'] [Nonempty ι]
    {M : FiniteLengthSystem.{0} R} (α : FiniteLengthSystem.Act G M) {o o' t : Fin n → ℕ} (f : B' ≃ B) (d : ExponentBox₅ o' ≃ ExponentBox₅ o × ExponentBox₅ t) (h : ∀ x i, (x i : ℕ) = (d x).1 i + o i * (d x).2 i) (Y : M.Sub σ)
    (H : B' → ι → σ → PS n R) {Θ : B → Matrix (ι × ExponentBox₅ o) (σ × ExponentBox₅ o) R} {Θ' : B' → Matrix (ι × ExponentBox₅ o') (σ × ExponentBox₅ o') R} (a : ∀ q y x, Θ (f q) y x = jm o (H q y.1 x.1) y.2 x.2)
    (a' : ∀ q y x, Θ' q y x = jm o' (H q y.1 x.1) y.2 x.2) : cpS (ExponentBox₅ t) (Sub.pi fun q => ((cpS _ Y).map (Θ q) : M.Sub _)) ≤ gradedTranslateSubmodule α (fun y => lex y.2) (fun _ => 1)
      ((Sub.pi fun q => ((cpS _ Y).map (Θ' q) : M.Sub _)).map (mx R fun x => (((x.1.1, (d x.1.2).1), f x.2), (d x.1.2).2)) : M.Sub _) := by
  refine (Sub.map_one _).ge.trans (pi_map_le fun c => pi_map_le (f.surjective.forall.2 fun q => ?_))
  rw [Sub.map_map]
  refine pi_map_le fun x => le_trans ?_ ((α.one _ _).ge.trans (le_grR (α := α) (ρ := fun _ => 1) (d := fun y => lex y.2) (((Classical.arbitrary ι, x), f q), c)))
  have m : ∀ y c i, mon (d.symm (y, c)) i = y i + o i * c i := fun y c i => by simpa using h (d.symm (y, c)) i
  refine ((Sub.map_mono _ (le_gradedPiece (d := fun _ => lex c) le_rfl fun _ _ => mem_vanishingOnSubmodule.2 fun _ n => (n rfl).elim)).trans (map_gradedPiece_le_of_triangular (t := .of fun z s =>
    if z.1.2 = f q then jm o' (H q z.1.1.1 s) (d.symm (z.1.1.2, z.2)) (d.symm (x, c)) else 0) fun ⟨⟨⟨i, y⟩, q'⟩, c'⟩ s => ⟨fun l => ?_, ?_⟩)).trans (gradedPiece_mono₂ ?_)
  rotate_left
  · rw [of_apply, jetMatrix_apply₂, if_neg (c := mon _ ≤ _) fun v => l.not_ge (lex_le fun i => ?_), ite_self]
    have := v i; rw [m, m] at this
    exact Nat.le_of_lt_succ (Nat.lt_of_mul_lt_mul_left (a := o i) (by have := (y i).2; change o i * c i < o i * c' i + o i; change _ ≤ (y i : ℕ) + o i * c' i at *; omega))
  · have : jm o' (H q i s) (d.symm (y, c)) (d.symm (x, c)) = jm o (H q i s) y x := by
      rw [jetMatrix_apply₂, jetMatrix_apply₂]
      exact if_congr (forall_congr' fun i => by rw [m, m]; exact add_le_add_iff_right _) (congrArg (coeff · _) (Finsupp.ext fun i => by
        rw [Finsupp.tsub_apply, m, m]; exact Nat.add_sub_add_right ..)) rfl
    by_cases u : c' = c <;> by_cases u' : q' = f q <;> simp [Matrix.mul_apply, one_apply, lex_inj, u, u', a, this]
  · refine le_trans ?_ (le_pi_map _ q)
    rw [Sub.map_map]
    refine le_trans (congrArg (Sub.map · _) ?_).le (le_pi_map (S := fun _ => Y) _ (d.symm (x, c)))
    ext ⟨⟨⟨i, y⟩, q'⟩, c'⟩ s
    rw [of_apply, of_apply, Matrix.mul_apply, Finset.sum_eq_single (i, d.symm (y, c')) (fun z _ v => by
      rw [of_apply, mx, if_neg fun e => v (by simp only [Prod.mk.injEq] at e; exact Prod.ext e.1.1.1.symm (d.eq_symm_apply.2 (Prod.ext e.1.1.2.symm e.2.symm))), zero_mul]) (by simp)]
    simp [mx, a']
variable {ι κ Sh : ExponentialSizeIndexSets c.b} {e e' : BoxSides c.b c.V} {m m' : ℕ → ℕ} {u : c.S.X ((ι.mul c.β).mul e.ix)} {u' : c.S.X ((ι.mul c.β).mul e'.ix)} {Λ : π.Loc} {z z' : π.w.S.X (Λ.I ι)}
theorem rep_ge {P : π.w.S.SubobjectSequence ι} {s} (h : cl ι P ≤ s) : ∃ y, cl ι y = s ∧ ∀ j, P j ≤ y j :=
  let ⟨y, a⟩ := cl_surj s; ⟨fun j => P j ⊔ y j, Cov.cl_sup.trans (by rw [a]; exact sup_eq_right.2 h), fun _ => le_sup_left⟩
variable (u u') in
structure IsLinked₂ : Prop where
  nice : c.cov.Nice
  cg : c.cov.CoverFamilyCondition e u
  gd : ∀ t F, c.cov.Gd e (u.step t) F → c.cov.Gd e' (u'.step t) F
  val : ∀ t, val (u'.step t) = val (u.step t)
theorem IsLinked₂.refl (f : Fam e u) : IsLinked₂ u u := ⟨f.1.nice coverFamily_domination, nearModules_of_domination @independentMultiplesContained_holds coverFamily_domination _ _ (tendsto_atTop_mono' _ c.H₀_ge
  ((tendsto_pow_atTop two_ne_zero).comp (tendsto_natCast_atTop_atTop.comp c.τ_top))) _ _ _ f, fun _ _ => id, fun _ => rfl⟩
theorem IsLinked₂.up (h : Cx.Up u u') : IsLinked₂ u u' := let ⟨f, _, q, a⟩ := h
  ⟨(IsLinked₂.refl f).nice, (IsLinked₂.refl f).cg, fun _ _ g => a ▸ g.up q, fun _ => a ▸ (val_op q).trans (UltrafilterModuleSystem.value_step_copy _)⟩

end TranscendenceDegreeOne.E
