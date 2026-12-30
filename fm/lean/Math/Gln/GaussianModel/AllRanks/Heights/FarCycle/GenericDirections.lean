import Gln.GaussianModel.AllRanks.Heights.FarCycle.SiteForms
import Gln.GaussianModel.AllRanks.ShtukaField.GenericDirections
import Gln.GaussianModel.AllRanks.ShtukaField.FlowAtFarPoint
import Gln.GaussianModel.AllRanks.RestrictionOfScalars.LinearDirections

noncomputable section

namespace Grand.FarCycle
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology Far Finset
open GaussianFoundations.Motives (Qbar)
open scoped Matrix

variable {τ : Scale} {L : Lin} [World L] {W : AllFields τ L} (N m : ℕ) [HasField N] [rank : Fact (frank N = m + 1)]

def clearedCoords : (Fin N → ℚ) →ₗ[ℚ] Fin (m + 1) → Fld N := (latticeDenominator N : Fld N) • LinearMap.funLeft ℚ _ (Fin.cast rank.out.symm) ∘ₗ (restrictionCoordinates N).symm.toLinearMap

def toDir : (Fin (m + 1) → Qbar) →ₗ[Qbar] Fin N → Qbar := linDir N ∘ₗ ((latticeDenominator N : Qbar) • LinearMap.funLeft Qbar Qbar (Fin.cast rank.out))

variable {N m} {g : GL (Fin N) 𝔸}

theorem clearedCoords_apply (t j) : clearedCoords N m t j = latticeDenominator N * (restrictionCoordinates N).symm t (j.cast rank.out.symm) := rfl

theorem clearedCoords_injective : Function.Injective (clearedCoords N m) := fun s t h => (restrictionCoordinates N).symm.injective <| funext fun j => by
  simpa [clearedCoords_apply, latticeDenominator_ne_zero] using congrFun h (j.cast rank.out)

theorem linearIndependent_clearedCoords {ι : Type*} {t : ι → Fin N → ℚ} (h : LinearIndependent (Fld N) fun j => (restrictionCoordinates N).symm (t j)) :
    LinearIndependent (Fld N) fun j => clearedCoords N m (t j) :=
  h.map' ((latticeDenominator N : Fld N) • LinearMap.funLeft (Fld N) (Fld N) (Fin.cast rank.out.symm)) <| LinearMap.ker_eq_bot'.2 fun x e => funext fun j => by
    simpa [latticeDenominator_ne_zero] using congrFun e (j.cast rank.out)

theorem site_toDir (β t) : FarPoint.site ⟨g, toDir N m β⟩ t = ∑ j, embeddingInAlgebraicClosure₂ N (clearedCoords N m t j) * β j := by
  obtain ⟨x, rfl⟩ := (restrictionCoordinates N).surjective t
  simp only [FarPoint.site, ← Rat.smul_def]
  refine (sum_linDir N x _).trans (Fintype.sum_equiv (finCongr rank.out) _ _ fun j => ?_)
  simp [clearedCoords_apply, algebraMap_eq_fieldEmb]; ring

theorem mem_linearAt_iff (l : g ∈ linearGL N) {α} : α ∈ linearAt g ↔ ∃ β, toDir N m β = α := by
  have e (c t) : ∑ i, (mult N c *ᵥ t) i • α i = ∑ i, t i • (α ᵥ* (mult N c).map (↑)) i := by
    simp only [Matrix.mulVec, Matrix.vecMul, dotProduct, sum_smul, smul_sum]
    rw [sum_comm]; congr! 2; simp [Rat.smul_def]; ring
  trans IsLinDir N α
  · simp only [mem_linearAt, multAt_of_mem l, isLinDir_iff, e, algebraMap_eq_fieldEmb]
    exact forall_congr' fun c => ⟨fun h t => by simp [h, mul_sum], fun h => funext fun i => by simpa [Pi.single_apply] using h (Pi.single i 1)⟩
  refine ⟨?_, fun ⟨_, h⟩ => ⟨_, h⟩⟩
  rintro ⟨β, rfl⟩
  exact ⟨fun j => (latticeDenominator N : Qbar)⁻¹ * β (j.cast rank.out.symm), congrArg (linDir N) (by ext; simp [latticeDenominator_ne_zero])⟩

namespace Base
variable (C : Base W (embeddingInAlgebraicClosure₂ N) (Fin m)) (i : Fin m) (g : GL (Fin N) 𝔸)

def fieldDirection (k : ℕ) (j : Fin N) : Fld N := C.siteAt k (clearedCoords N m (Pi.single j 1))

def point (k : ℕ) : FarPoint N := ⟨g, (embeddingInAlgebraicClosure₂ N <| C.fieldDirection k ·)⟩

theorem isIntegral_fieldDirection (k j) : IsIntegral ℤ (C.fieldDirection k j) := C.isIntegral_siteAt (fun a => by
  convert latticeDenominator_restrictionCoordinates_symm (n := N) (Pi.single j 1) (a.cast rank.out.symm)
  rw [clearedCoords_apply]; congr! 3; simp [Pi.single_apply]) k

theorem point_eq (k) : C.point g k = ⟨g, toDir N m (C.dir k ·)⟩ := congrArg (FarPoint.mk g) <| funext fun j => by
  simpa [FarPoint.site, Pi.single_apply, fieldDirection, siteAt_apply, apply_ite] using (site_toDir (g := g) (C.dir k ·) (Pi.single j 1)).symm

theorem site_point (k t) : (C.point g k).site t = embeddingInAlgebraicClosure₂ N (C.siteAt k (clearedCoords N m t)) := by simp [point_eq, site_toDir, siteAt_apply]

variable {g} in
theorem isLinear_point (l : g ∈ linearGL N) (k) : (C.point g k).IsLinear := C.point_eq g k ▸ ⟨isStable_of_mem l, (mem_linearAt_iff l).2 ⟨_, rfl⟩⟩

omit rank in
theorem eventually_dir {P : (Fin (m + 1) → Qbar) → Prop} (o : LineOpen P) (smul : ∀ a ≠ (0 : Qbar), ∀ α, P α → P (a • α)) {α} (h : P α) :
    ∀ᶠ k in C.𝒱 i, P (C.dir k ·) := by
  classical
  have line {α} (h : P α) β (c₀ : Qbar) : ∀ᶠ c : ℤ in atTop, P (α + (c - c₀) • β) :=
    atTop_le_cofinite (((sub_left_injective (b := c₀)).comp Int.cast_injective).tendsto_cofinite.eventually (o α h β))
  have (S : Finset (Fin m)) : ∃ α, P α ∧ α 0 = 1 ∧ ∀ j ∈ S, ∃ z : ℤ, z = α j.succ := by
    induction S using Finset.induction with
    | empty =>
      obtain ⟨c, h, z⟩ := ((o α h 1).and (eventually_cofinite_ne (-α 0))).exists
      replace z : α 0 + c ≠ 0 := by grind
      exact ⟨_, smul _ (inv_ne_zero z) _ h, by simp [-smul_add, z], by simp⟩
    | insert j S new ih =>
      obtain ⟨α, a, one, h⟩ := ih
      obtain ⟨z, b⟩ := (line a (Pi.single j.succ 1) (α j.succ)).exists
      exact ⟨_, b, by simpa, forall_mem_insert .. |>.2 ⟨⟨z, by simp⟩, fun l k => by simpa [ne_of_mem_of_not_mem k new] using h l k⟩⟩
  obtain ⟨α, h, one, int⟩ := this univ
  choose x e using fun j => int j (mem_univ j)
  replace h : P fun j => (Fin.cons (α := fun _ => ℤ) 1 x j : ℤ) := by convert h with j; cases j using Fin.cases <;> simp [one, e]
  have count : IsCount fun x : Fin m → ℤ => if P fun j => (Fin.cons (α := fun _ => ℤ) 1 x j : ℤ) then 0 else 1 := by
    refine ⟨fun _ => by positivity, fun a b c₀ t l => ?_⟩
    split_ifs at l with p
    · refine (line p (Fin.cons 0 (b ·)) c₀).mono fun c h => (ite_eq_left ?_).trans_lt l
      convert h with j; cases j using Fin.cases <;> simp; ring
    · exact .of_forall fun _ => by split <;> linarith
  filter_upwards [(C.tendsto_count i count).eventually_lt_const (u := 1) ((count.iInf_le _).trans_lt ((ite_eq_left h).trans_lt one_pos))] with k l
  exact by_contra fun n => l.ne (ite_eq_right n)

theorem eventually_injOn {S : Set (Fin N → ℚ)} (f : S.Finite) : ∀ᶠ k in C.𝒱 i, S.InjOn (C.point g k).site :=
  f.eventually_all.2 fun t _ => f.eventually_all.2 fun u _ => (eq_or_ne t u).elim (fun e => .of_forall fun _ _ => e) fun n =>
    (C.eventually_siteAt_ne i (sub_ne_zero.2 (clearedCoords_injective.ne n))).mono fun k h e => (h (by simpa [site_point, sub_eq_zero, (embeddingInAlgebraicClosure₂ N).injective.eq_iff] using e)).elim

omit [HasField N] in
theorem count_smul (t : FarTest L N) {a : Qbar} (z : a ≠ 0) (α) : FarPoint.count W ⟨g, a • α⟩ t = FarPoint.count W ⟨g, α⟩ t := by
  have (w : Pos) : Alike (FarPoint.model W ⟨g, α⟩ w) (FarPoint.model W ⟨g, a • α⟩ w) :=
    FarPoint.alike_smul ⟨g, α⟩ (l := fun l => l) (w := w) ((levels W).frame (w * density g)).toActs z (by simp) (by simp) fun _ _ _ => by simp
  rw [FarPoint.count, FarPoint.count, SameCounts.of_alike _ this t]

variable {g} in
theorem tendsto_least (lin : g ∈ linearGL N) (t : FarTest L N) : Tendsto (fun k => (C.point g k).count W t) (C.𝒱 i) (𝓝 (leastCount W t g)) := by
  refine tendsto_order.2 ⟨fun _ l => .of_forall fun k => l.trans_le ((C.point g k).leastCount_le W t (C.isLinear_point lin k).mem), fun r l => ?_⟩
  obtain ⟨⟨α, mem⟩, h⟩ := exists_lt_of_ciInf_lt l
  obtain ⟨β, rfl⟩ := (mem_linearAt_iff (m := m) lin).1 mem
  simp only [point_eq]
  exact C.eventually_dir i (P := fun β => FarPoint.count W ⟨g, toDir N m β⟩ t < r)
    (fun _ h γ => by simpa only [map_add, map_smul] using lineOpen_count_lt W t g r _ h (toDir N m γ)) (fun _ z α h => by rwa [map_smul, count_smul g t z]) h

theorem slack_fieldDirection {c : ℝ} (p : 0 ≤ c) : ∀ᶠ k in C.𝒱 i, c * (1 + ∑ j, NumberField.house (C.fieldDirection k j)) ≤ Real.exp (C.unit k) := by
  filter_upwards [eventually_all.2 fun j => C.eventually_house_le i (clearedCoords N m (Pi.single j 1)) (c := (N + 1) * c) (by positivity),
    (Real.tendsto_exp_atTop.comp (C.tendsto_unit i)).eventually_ge_atTop ((N + 1) * c)] with k h l
  have := sum_le_sum (s := univ) fun j _ => h j
  simp only [← mul_sum, sum_const, card_fin, nsmul_eq_mul, Function.comp] at this l
  exact le_of_mul_le_mul_left (a := (N + 1 : ℝ)) (by unfold fieldDirection; linarith) (by positivity)

end Base

end Grand.FarCycle
