import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Families.LocalValues.NearModulesEnv
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Statements.PeriodBound.ValuesAtPoint
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Families.Branches.SumOfCopies
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Families.LocalValues.CancellationEnv

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace TranscendenceDegreeOne.E
open AbcFoundations HCone HeightLimitLattices HeightLimitLattices.Gr HeightLimitLattices.WF FiniteLengthSystem PeriodBoundConeSystems JetModuleSystems JetModuleSystems.Vl JetModuleSystems.UltrafilterModuleSystem PP Classical
open MumfordTateTateForms.N (mx Tri)
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid
open JetModuleSystems.S MumfordTateTateForms.LG MumfordTateTateForms.LG.Raw Rc Cx Cx.Pt
open MvPowerSeries (coeff constantCoeff)
namespace Dd
open X
section
variable {b : Base} {R G : ℕ → Type} [∀ j, CommRing (R j)] [∀ j, Group (G j)] {S : UltrafilterModuleSystem b R G} {ι ι' κ κ' : ExponentialSizeIndexSets b} {T : Type} [Countable T]
def enc (T : Type) [Countable T] : T ↪ ℕ := ⟨_, (exists_injective_nat T).choose_spec⟩
variable (S) in
def gk (y : ∀ j, ι.ι j → T) (ρ : ∀ j, T → G j) : S.X ι → S.X ι := S.gr (fun j a => enc T (y j a)) fun j a => ρ j (y j a)
variable {y : ∀ j, ι.ι j → T} {y' : ∀ j, κ.ι j → T} {ρ : ∀ j, T → G j} {θ : Mat R κ ι}
theorem key_reindexing_map_property : IsConstantOnFibres (fun j a => enc T (y j a)) fun j a => ρ j (y j a) := fun j _ _ h => congrArg (ρ j) ((enc T).injective h)
theorem keyGraded_op_comm (q : S.AsymptoticMatrixCondition θ) (h : ∀ᶠ j in (b.U : Filter ℕ), ∀ a x, θ j a x ≠ 0 → y' j a = y j x) (x) : gk S y' ρ (S.op θ x) = S.op θ (gk S y ρ x) :=
  (lw S).gr_op _ _ _ _ θ θ key_reindexing_map_property key_reindexing_map_property q (h.mono fun j h => ⟨fun a x => ⟨fun l => by_contra fun n => l.ne (congrArg _ (h a x n)), by
    split_ifs with u; exacts [rfl, by_contra fun n => u (congrArg _ (h a x n))]⟩, fun a x n => congrArg _ (h a x n)⟩) x
theorem graded_eq_keyGraded {d : IndexDegree ι} {ρ' : Rg G ι} {x} (g : S.gr d 1 x = x) (h : ∀ j a a', d j a = d j a' → y j a = y j a') (f : IsConstantOnFibres d ρ') (e : ∀ᶠ j in (b.U : Filter ℕ), ∀ a, ρ' j a = ρ j (y j a)) :
    S.gr d ρ' x = gk S y ρ x := by
  rw [gk, ← congrArg (S.gr _ fun j a => ρ j (y j a)) g, (lw S).gr_gr _ _ _ _ (fb _) key_reindexing_map_property fun j a a' l => congrArg _ (h j a a' l), mul_one]
  exact congrFun ((lw S).gr_congr _ _ _ _ (e.mono fun j e => ⟨fun _ _ => .rfl, funext e⟩) f fun j a a' l => congrArg _ (h j a a' l)) x
theorem cj (E : IndexEquiv₂ ι ι') (E' : IndexEquiv₂ κ κ') {θ' : Mat R κ' ι'} (q : S.AsymptoticMatrixCondition θ') (h : ∀ᶠ j in (b.U : Filter ℕ), ∀ y x, θ j y x = θ' j (E' j y) (E j x)) :
    S.AsymptoticMatrixCondition θ ∧ ∀ z, om S E' (S.op θ z) = S.op θ' (om S E z) :=
  have q' : S.AsymptoticMatrixCondition θ := (((UltrafilterModuleSystem.AsymptoticMatrixCondition.equiv fun j => (E' j).symm).mul q).mul (.equiv E)).nr (.of_eq (h.mono fun j h => by
    rw [MumfordTateTateForms.N.mul_functionMatrix, MumfordTateTateForms.N.indexMatrix_equiv_mul_eq_submatrix]; ext y x; exact (h y x).symm))
  ⟨q', op_op_eq_of_mul_eq₂ (.equiv E') q' q (.equiv E) (h.mono fun j h => by rw [MumfordTateTateForms.N.mul_functionMatrix, MumfordTateTateForms.N.indexMatrix_equiv_mul_eq_submatrix]; ext y x; simp [h])⟩
theorem itw (E : IndexEquiv₂ ι ι) (E' : IndexEquiv₂ κ κ) (q : S.AsymptoticMatrixCondition θ) (h : ∀ᶠ j in (b.U : Filter ℕ), ∀ a x, (θ j a x ≠ 0 → y' j a = y j x) ∧ θ j a x = θ j (E' j a) (E j x)) (x) :
    dist (om S E' (gk S y' ρ (S.op θ x))) (S.op θ x) = dist (om S E (gk S y ρ x)) x := by
  rw [keyGraded_op_comm q (h.mono fun _ h a x => (h a x).1), (cj E E' q (h.mono fun _ h a x => (h a x).2)).2, ((lw S).op_iso _ q).1.dist_eq]
theorem sim_of {V : Type} [Fintype V] [DecidableEq V] {a a' : BoxSides b V} {m : ℕ → ℕ} (h : ∀ v, Tendsto (fun j => (a.e j v / m j : ℝ)) b.U (𝓝 1))
    (h' : ∀ v, Tendsto (fun j => (a'.e j v / m j : ℝ)) b.U (𝓝 1)) : a.ix.Sim a'.ix := by
  have := (tendsto_finset_prod Finset.univ fun v _ => (h' v).div (h v) one_ne_zero).const_sub 1
  simp only [div_one, Finset.prod_const_one, sub_self, Pi.div_apply] at this
  refine this.congr' ((eventually_all.2 fun v => (h v).eventually_ne one_ne_zero).mono fun j z => ?_)
  have := (a.ix.pos j).ne'
  beta_reduce
  rw [sub_div, div_self this, Finset.prod_congr rfl fun v _ => div_div_div_cancel_right₀ (fun e => z v (by rw [e, div_zero])) _ _]
  simp [Finset.prod_div_distrib]
theorem all_seq {I : ℕ → Type} [∀ j, Nonempty (I j)] {P : ∀ j, I j → Prop} (h : ∀ q : ∀ j, I j, ∀ᶠ j in (b.U : Filter ℕ), P j (q j)) : ∀ᶠ j in (b.U : Filter ℕ), ∀ q, P j q :=
  (h fun j => epsilon fun q => ¬P j q).mono fun j h q => by_contra fun n => epsilon_spec (p := fun q => ¬P j q) ⟨q, n⟩ h
theorem eventually_choose {I : ℕ → Type} [∀ j, Nonempty (I j)] {P : ∀ j, I j → Prop} {F : Filter ℕ} : (∀ᶠ j in F, ∃ q, P j q) ↔ ∃ q : ∀ j, I j, ∀ᶠ j in F, P j (q j) :=
  ⟨fun h => ⟨fun j => epsilon (P j), h.mono fun _ => epsilon_spec⟩, fun ⟨_, h⟩ => h.mono fun _ h => ⟨_, h⟩⟩
end
section
variable {R I J J' L a : Type} [CommRing R] [Fintype I] [Fintype J] [Fintype J'] [Fintype a] [DecidableEq I] [DecidableEq a]
variable (I a) in
abbrev o1 (t : Matrix L J R) : Matrix (I × L × a) (I × J × a) R := (1 : Matrix I I R) ⊗ₖ (t ⊗ₖ (1 : Matrix a a R))
variable (a) in
def bg (t : I → I → Matrix L J R) : Matrix (I × L × a) (I × J × a) R := fun y x => if y.2.2 = x.2.2 then t y.1 x.1 y.2.1 x.2.1 else 0
theorem o1_mul {X : Type} (t : Matrix L J R) (s : Matrix (I × J × a) X R) (y x) : (o1 I a t * s) y x = ∑ v, t y.2.1 v * s (y.1, v, y.2.2) x := by
  simp [Matrix.mul_apply, sum_prod_type, one_apply]
theorem lift_mul_blockMatrix (t : Matrix L J R) (s : I → I → Matrix J J' R) : o1 I a t * bg a s = bg a fun i i' => t * s i i' := by
  ext y x; rw [o1_mul]; by_cases h : y.2.2 = x.2.2 <;> simp [bg, h, Matrix.mul_apply]
theorem blockMatrix_mul_lift (t : Matrix J J' R) (s : I → I → Matrix L J R) : bg a s * o1 I a t = bg a fun i i' => s i i' * t := by
  ext y x; by_cases h : y.2.2 = x.2.2 <;> simp [bg, h, Matrix.mul_apply, sum_prod_type, one_apply]
theorem o1_ne {t : Matrix L J R} {y x} (h : o1 I a t y x ≠ 0) : y.2.2 = x.2.2 := by_contra fun n => h (by simp [one_apply, n])
end
variable {b : Base} {A : Arith} {dg : Degree A} {K : Type} [Field K] [NumberField K] {p : ℕ} [Fact p.Prime] {W : BoundedHeightWordSystem dg b (cF K)}
  {io : K →+* ℂ_[p]} {r : ℕ → ℕ} {m : LevelwiseModuleStructure W.L} {o : Pw io r} {w : FixedPlaceWindow m o} {ι κ μ : ExponentialSizeIndexSets b}
theorem lift {j} {I J : Type} (t : Matrix I J K) : ∃ s : Matrix I J ((PadicFieldIntegerSubring (o.k j)).comap io), o.PadicMatrixCondition j (t.map io) →
    s.map (Subring.subtype _) = t ∧ s.map (o.ρ j) = (t.map io).map (o.rd j) := by
  by_cases h : o.PadicMatrixCondition j (t.map io)
  exacts [⟨fun a b => ⟨t a b, h a b⟩, fun _ => ⟨rfl, Matrix.ext fun a b => (o.ρ_eq j _).trans (Pw.placeReduction_eq_projection _).symm⟩⟩, ⟨0, fun k => (h k).elim⟩]
theorem red_op {t : Mat (fun _ => K) κ ι} {T T' : Mat o.O μ _} (s : ι.Sim κ) (q : w.S.AsymptoticMatrixCondition T') (h : ∀ᶠ j in (b.U : Filter ℕ), o.PadicMatrixCondition j ((t j).map io) ∧ T j * ((t j).map io).map (o.rd j) = T' j) :
    m.ms.AsymptoticMatrixCondition t ∧ ∀ x, w.S.op T (w.D.red (m.ms.op t x)) = w.S.op T' (w.D.red x) := by
  choose u a using fun j => lift (o := o) (j := j) (t j)
  have e := h.mono fun j h => (show T' j = T j * (u j).map (o.ρ j) by rw [(a j h.1).2, h.2])
  obtain ⟨q₁, q₂⟩ := (q.nr (.of_eq e)).of_mul s
  obtain ⟨c, d⟩ := (gradingProjectionStatement_holds w.D).op _ _ u q₂
  have e' := h.mono fun j h => (a j h.1).1
  exact ⟨c.nr (.of_eq e'), fun x => by rw [opc c e', d, ← (lw _).op_mul _ _ q₁ q₂, opc q e]⟩
theorem red_into {𝒜 : RenamingMatrixPairSets (fun _ => K) CoverAuxTypeFamily κ ι} {x y} (h : m.ms.Into 𝒜 x y) {μ'} {𝒱 : RenamingMatrixPairSets o.O CoverAuxTypeFamily μ' ι} {T : Mat o.O μ κ} {θ : Mat o.O μ μ'} {z} (q : w.S.AsymptoticMatrixCondition T) (q' : w.S.AsymptoticMatrixCondition θ)
    (e : w.S.op θ z = w.S.op T (w.D.red y)) (k : ∀ᶠ j in (b.U : Filter ℕ), ∀ s ∈ 𝒱 j, s.1 = 1 ∧ θ j * s.2 ∈ Submodule.span (o.O j)
      {u | ∃ t, (1, t) ∈ 𝒜 j ∧ o.PadicMatrixCondition j (t.map io) ∧ u = T j * (t.map io).map (o.rd j)}) : w.S.Into 𝒱 (w.D.red x) z := by
  have a := (gradingProjectionStatement_holds w.D).into _ _ _ _ _ h
  rw [← renaming_one_apply₂ (w.D.red x), ← (lw _).op_one (w.S.ren 1 _)] at a
  have a' := UltrafilterModuleSystem.Into.conj 1 1 UltrafilterModuleSystem.AsymptoticMatrixCondition.one q a
  rw [renaming_one_apply₂, ← e] at a'
  refine into_cancel q' (a'.sp (𝒱' := RenamingMatrixPairSets.sp _) (.of_forall fun _ => le_rfl)) (k.mono fun j k s n => Submodule.span_mono ?_ (k s n).2)
  rintro _ ⟨t, v, i, rfl⟩
  obtain ⟨u, c⟩ := lift (o := o) (j := j) t
  exact ⟨(1, _), ⟨1, u, (c i).1.symm ▸ v, rfl⟩, Prod.ext (by simp [(k s n).1]) ((Matrix.mul_one _).trans (congrArg _ (c i).2))⟩
end Dd

end TranscendenceDegreeOne.E
