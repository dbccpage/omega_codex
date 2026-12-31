import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.MeasureTheory.HullPoints.JetsAtOnePlace
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.MeasureTheory.HullPoints.PolynomialTranslations

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace TranscendenceDegreeOne.E
open AbcFoundations HCone HeightLimitLattices PeriodBoundConeSystems Classical JetModuleSystems JetModuleSystems.S
open JetTheory (NameSampleSpace Ren coord iv nm FZ Loc Indep finsetBoxSum variableMap₂ FunOf pair FixX IndepF)
open MumfordTateTateForms.AS (hd)
open MumfordTateTateForms.N (mx)
open PeriodBoundJetGap (Fld)
variable {k : ℕ} {ℛ 𝒞 : Type} [Fintype ℛ] [DecidableEq ℛ] [Fintype 𝒞] [DecidableEq 𝒞] {A : Arith} {𝕂 : Fld} {V : Type} [Fintype V]
open JetTheory.FiniteVariables U MvPolynomial TN
namespace Rc
variable {c : Rc A 𝕂 k ℛ 𝒞} {σ : Type} [Fintype σ] {v : Win c.F} {G G' : Nam V σ} {ι : ExponentialSizeIndexSets c.b} {a : BoxSides c.b V} {y y' : c.K.S.X (c.O a)}
  {Γ Γ' Γ'' : ℕ → Type} {R R₁ R₂ : ∀ j, NameSampleSpace → Γ j} {R' R₁' : ∀ j, NameSampleSpace → Γ' j} {g : ℕ → Ren}
theorem AlmostEverywhereEqual.of_eq (h : ∀ᶠ j in c.UU, Loc (R j) ∧ R j = R₁ j) : c.AlmostEverywhereEqual R R₁ := fun _ e => h.mono fun _ h => ⟨h.1, h.2 ▸ h.1, (prob_eq_zero_of_forall_not fun ω => by simp [h.2]).trans_le e.le⟩
theorem AlmostEverywhereEqual.rfl (h : ∀ᶠ j in c.UU, Loc (R j)) : c.AlmostEverywhereEqual R R := .of_eq (h.mono fun _ h => ⟨h, _root_.rfl⟩)
theorem AlmostEverywhereEqual.symm (h : c.AlmostEverywhereEqual R R₁) : c.AlmostEverywhereEqual R₁ R := fun ε e => (h ε e).mono fun _ h => ⟨h.2.1, h.1, (prob_congr₂ fun _ => ne_comm).trans_le h.2.2⟩
theorem AlmostEverywhereEqual.trans (h : c.AlmostEverywhereEqual R R₁) (h' : c.AlmostEverywhereEqual R₁ R₂) : c.AlmostEverywhereEqual R R₂ := fun ε e => ((h _ (half_pos e)).and (h' _ (half_pos e))).mono fun j h =>
  ⟨h.1.1, h.2.2.1, (U.parts_lemma121 _ (R₁ j) _).trans (by linarith [h.1.2.2, h.2.2.2])⟩
theorem AlmostEverywhereEqual.ae_eq_rename_reading (h : c.AlmostEverywhereEqual R R₁) (g) : c.AlmostEverywhereEqual (vm g R) (vm g R₁) := fun ε e => (h ε e).mono fun _ h => ⟨h.1.variableMap₅ _, h.2.1.variableMap₅ _, (U.parts_lemma122 _ h.1 h.2.1).trans_le h.2.2⟩
theorem AlmostEverywhereEqual.two (h : c.AlmostEverywhereEqual R R₁) (h' : c.AlmostEverywhereEqual R' R₁') (f : ∀ j, Γ j → Γ' j → Γ'' j) : c.AlmostEverywhereEqual (fun j ω => f j (R j ω) (R' j ω)) fun j ω => f j (R₁ j ω) (R₁' j ω) :=
  fun ε e => ((h _ (half_pos e)).and (h' _ (half_pos e))).mono fun j h => ⟨JetTheory.Vars.loc₂ h.1.1 h.2.1 _, JetTheory.Vars.loc₂ h.1.2.1 h.2.2.1 _,
    (JetTheory.Vars.prob_le_add₃ (B := fun ω => R j ω ≠ R₁ j ω) (C := fun ω => R' j ω ≠ R₁' j ω) fun ω a b => by simp_all).trans (by linarith [h.1.2.2, h.2.2.2])⟩
theorem AlmostEverywhereEqual.comp (h : c.AlmostEverywhereEqual R R₁) (f : ∀ j, Γ j → Γ' j) : c.AlmostEverywhereEqual (fun j ω => f j (R j ω)) fun j ω => f j (R₁ j ω) := h.two h fun j a _ => f j a
abbrev Vsn (G : Nam V σ) (s : IntegerPointFamily V ι) : IntegerVariableFamily ι (TaylorIndex₂ k V σ) := fun j r => taylorCoeffAt₂ (G j) (s j r)
def nodeValuesModPlace (v : Win c.F) (y : c.K.S.X (c.O a)) := (c.pl v).S.op (evG _ a) (c.red v y)
def IsLocalReading (y : c.K.S.X (c.O a)) (z : ∀ v, (c.pl v).S.X (c.O a)) : Prop := y ∈ c.BoundedElements₂ c.LevelNaturalBound _ ∧ ∀ᶠ v in c.most, nodeValuesModPlace v y = z v
theorem moD : c.most ≤ Most c.b c.F (c.hb c.LevelNaturalBound) := most_le 1 (.of_forall fun _ => by simp)
theorem WindowInRange.ev_iso (I : c.WindowInRange v) (q : SideCondition a) : Iso ((c.pl v).S.op (evG _ a)) := Sys.op_iso _ _ (I.admissible_gridEvaluation q)
theorem IsG.rq {δ} (h : IsG δ G a y) : IsLocalReading y fun v => zp v δ (Vsn G (associatedPoint _ a)) := ⟨boundedElements_mono 1 c.sc_D' _ h.1, h.2.2⟩
namespace IsLocalReading
variable {z z'} (h : IsLocalReading y z) (h' : IsLocalReading y' z') (q : SideCondition a)
include h
theorem congr (e : ∀ᶠ v in c.most, c.WindowInRange v → z v = z' v) : IsLocalReading y z' := ⟨h.1, by filter_upwards [h.2, e, most_in] with v a e i using a.trans (e i)⟩
include q
theorem isLocalReading_renaming (g) : IsLocalReading (c.K.S.ren g y) fun v => (c.pl v).S.ren g (z v) := ⟨c.g.toGlobalLocalConeSystem.rename_mem₂ _ _ _ _ h.1, (h.2.and most_in).mono fun v a => by
  beta_reduce
  rw [← a.1, nodeValuesModPlace, nodeValuesModPlace, Sys.rename_operator_comm _ _ _ (a.2.admissible_gridEvaluation q)]; exact congrArg _ (c.g.toGlobalLocalConeSystem.reduce_rename₂ _ _ _ _)⟩
theorem smul (r : ℝ≥0) : IsLocalReading (r • y) fun v => r • z v := ⟨(c.isCone_boundCone _ _).smul r h.1, (h.2.and most_in).mono fun v a => by
  beta_reduce
  rw [← a.1, nodeValuesModPlace, nodeValuesModPlace, (c.red_sh v _).2.2, (a.2.ev_iso q).smul]⟩
theorem nrm : ∀ᶠ v in c.most, nrm y = nrm (z v) := (h.2.and most_in).mono fun v a => by rw [← a.1, nodeValuesModPlace, (a.2.ev_iso q).nrm_eq, (c.red_sh v _).2.1]
include h'
theorem dist : ∀ᶠ v in c.most, dist y y' = dist (z v) (z' v) := by
  filter_upwards [h.2, h'.2, most_in, red_iso moD h.1 h'.1] with v a a' i e
  rw [← a, ← a', nodeValuesModPlace, nodeValuesModPlace, (i.ev_iso q).dist_eq, e]
theorem eq (e : ∀ᶠ v in c.most, c.WindowInRange v → z v = z' v) : y = y' := let ⟨_, a⟩ := ((h.congr e).dist h' q).exists; dist_eq_zero.1 (a.trans (dist_self _))
theorem ip : ∀ᶠ v in c.most, ip y y' = ip (z v) (z' v) := by
  filter_upwards [h.dist h' q, h.nrm q, h'.nrm q] with v a b b'
  rw [HCone.ip, HCone.ip, a, b, b']
theorem box : IsLocalReading (y ⊞₂ y') fun v => z v ⊞₂ z' v := ⟨(c.isCone_boundCone _ _).box h.1 h'.1, by
  filter_upwards [h.2, h'.2, most_in, red_box moD h.1 h'.1] with v a a' i e
  rw [← a, ← a', nodeValuesModPlace, e, (i.ev_iso q).box]; rfl⟩
omit h h'
theorem bS {y : ℕ → c.K.S.X (c.O a)} {z : ℕ → ∀ v, (c.pl v).S.X (c.O a)} (h : ∀ i, IsLocalReading (y i) (z i)) (M) : IsLocalReading (boxSum y M) fun v => boxSum (z · v) M := by
  induction M with
  | zero => simpa [boxSum, HCone.zero_smul] using (h 0).smul q 0
  | succ M ih => exact ih.box (h M) q
theorem pt {C} {Y : ∀ j, NameSampleSpace → Γ j} (e : c.HasLogEntropyBound C Y) : IsLocalReading (a := a) (c.K.pt _ Y) fun v => (c.pl v).pt _ Y := have p := pt_low e.1 e.2
  ⟨p.2.1, most_in.mono fun v i => (congrArg _ (p.2.2 v)).trans (Sys.par_op _ _ _ _ (i.admissible_gridEvaluation q) (p.1 _) (p.1 _) (.of_forall fun _ _ _ _ => rfl))⟩
end IsLocalReading
theorem NameConditionAtPlace.hq (h : NameConditionAtPlace v G) (I : c.WindowInRange v) (s : IntegerPointFamily V ι) : IntegerFamilyCondition v (Vsn G s) := ae_all ((h.hat I).mono fun _ a _ => a _)
theorem Gd.hq (h : c.Gd G) (I : c.WindowInRange v) (s : IntegerPointFamily V ι) : IntegerFamilyCondition v (Vsn G s) := (h.1 v I).hq I s
theorem Gd.ae (h : c.Gd G) : c.AlmostEverywhereEqual G G := let ⟨v, I⟩ := (most_in (c := c)).exists; .rfl ((h.1 v I).choose_spec.mono fun _ a => a.2.2.1)
theorem AlmostEverywhereEqual.nq (h : c.AlmostEverywhereEqual G G') (I : c.WindowInRange v) (s : IntegerPointFamily V ι) : EqModPowUpToSmallEntropy v (Vsn G s) (Vsn G' s) := nearlyEq_of_prob_ne_small I fun α ε e => ae_all ((h ε e).mono fun j h r =>
  have f := fun G : NameSampleSpace → σ → PolynomialsIn V => funOf_comp G fun G => eval (s j r) (hd (mon α.2) (G α.1))
  ⟨h.1.funOf (f _), h.2.1.funOf (f _), (JetTheory.Vars.prob_mono₄ fun _ => mt fun e => by simp only [taylorCoeffAt₂, e]).trans h.2.2⟩)
end Rc
section
variable {σ : Type}
theorem taylorCoeff_add (G R : NameSampleSpace → σ → PolynomialsIn V) (s) (y : TaylorIndex₂ k V σ) (ω) : taylorCoeffAt₂ (G + R) s y ω = taylorCoeffAt₂ G s y ω + taylorCoeffAt₂ R s y ω := by simp [taylorCoeffAt₂, hd]
theorem taylorCoeff_C (x : NameSampleSpace → σ → ℤ) (s) (y : TaylorIndex₂ k V σ) (ω) : taylorCoeffAt₂ (fun ω p => C (x ω p)) s y ω = if ∑ u, (y.2 u : ℕ) = 0 then x ω y.1 else 0 := by
  rw [taylorCoeffAt₂, ← coeff_translate₂, aeval_C, algebraMap_eq, coeff_C]; exact if_congr (by simp [Finsupp.ext_iff, mon, eq_comm (a := 0)]) rfl rfl
theorem taylorCoeff_shift (G : Nam V σ) (t j s) : taylorCoeffAt₂ (k := k) (shiftName t G j) s = taylorCoeffAt₂ (G j) fun u => t j u + s u := funext₂ fun y ω => by
  simpa only [taylorCoeffAt₂, shiftName, ← coeff_translate₂, Int.cast_natCast, Pi.add_def, add_comm (s _)] using congrArg (·.coeff (mon y.2)) (translate_comp_translate₂ s (t j ·) (G j ω y.1))
theorem dp_le {o} {d : σ → ℕ} (h : HullContext.DepthCondition k d) (y : TaylorIndex₂ k V σ) : dp o d y ≤ 2 * k := by unfold dp; split_ifs; exacts [Nat.zero_le _, (Nat.sub_le _ _).trans (h _)]
end
theorem HullContext.Hul.rq {c : Rc A 𝕂 k ℛ 𝒞} {h : HullContext c V} (H : h.Hul) {σ : Type} [Fintype σ] (o) {d : σ → ℕ} {G} (l : HullContext.DepthCondition k d) (g : c.Gd G) :
    Rc.IsLocalReading (h.hp o d G) fun v => Rc.zp v (dp o d) (Rc.Vsn G (Rc.associatedPoint _ h.e)) := (H.ex o d G l g).1.rq

end TranscendenceDegreeOne.E
