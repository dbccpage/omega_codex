import Gln.GaussianModel.AllRanks.Weight.Quotient

noncomputable section

namespace Grand.FunField

open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Set Filter Topology MeasureTheory

variable {E E' : Type} [VField E] [VField E'] {G : Maass.HaarGroup} {F : FunField (lin E) G} {a b d : 𝒪 E} {s r η : ℝ}

def Space.rksQuot (x : F.Space) (s : ℝ) (B : F.K.Sub Unit) (a : 𝒪 E) : ℝ :=
  letI := x.exists_point.choose_spec.choose; letI y := x.exists_point.choose_spec.choose_spec.choose; Grand.rksQuot s (y.pt B) (y.hom a)

@[simp] theorem VPoint.rksQuot_space (x : F.VPoint E') (s B a) : x.space.rksQuot s B a = rksQuot s (x.pt B) (x.hom a) := by
  let := x.space.exists_point.choose_spec.choose
  exact rksQuot_eq_of_lenQuot (by simp) (by simp) (fun s => congrArg (·.lenQuot s B a) x.space.exists_point.choose_spec.choose_spec.choose_spec) s

namespace System

variable (S : F.System) (x : F.Space)

def tail (a : 𝒪 E) (s : ℝ) (x : F.Space) : ℝ := 1 - x.rksQuot s S.B a / S.unit

theorem tail_space (y : F.VPoint E') : S.tail a s y.space = 1 - rksQuot s (y.pt S.B) (y.hom a) / S.unit := by simp [tail]

theorem pt_le (y : F.VPoint E') : y.pt S.B ≤ linEmb y.hom.toOpHom S.N := y.pt_emb S.N ▸ y.pt.mono S.lt.le

theorem exc_linEmb_pt_eq_unit (y : F.VPoint E') : exc (linEmb y.hom.toOpHom S.N) (y.pt S.B) = S.unit := by simp [excess_of_ge₂ (S.pt_le y), unit]

theorem tail_le_one : S.tail a s x ≤ 1 := by
  obtain ⟨_, _, y, rfl⟩ := x.exists_point
  simp [tail, div_nonneg, S.unit_pos.le]

theorem tail_nonneg (l : ran (a : E) ≤ S.N) : 0 ≤ S.tail a s x := by
  obtain ⟨_, _, y, rfl⟩ := x.exists_point
  rw [tail_space, sub_nonneg, div_le_one S.unit_pos, ← S.exc_linEmb_pt_eq_unit y]
  exact (rksQuot_le_exc_ran ..).trans (excess_mono₃ (by simpa using (linEmb y.hom.toOpHom).mono l) le_rfl)

theorem antitone_tail (a : 𝒪 E) : Antitone (S.tail a · x) := fun s r l => by
  obtain ⟨_, _, y, rfl⟩ := x.exists_point
  have := S.unit_pos
  simp only [tail_space]; gcongr

theorem tail_of_neg (l : s < 0) : S.tail a s x = 1 := by
  obtain ⟨_, _, y, rfl⟩ := x.exists_point
  simp [tail, rksQuot_eq_zero (a := y.hom a) (r := 0) (by simp) l]

theorem tail_le_of_dvd (h : a ∣ b) : S.tail a s x ≤ S.tail b s x := by
  obtain ⟨_, _, y, rfl⟩ := x.exists_point
  simp only [tail_space]
  exact sub_le_sub_left (div_le_div_of_nonneg_right (rksQuot_le_of_divides ((𝒪.coe_divides.2 h).map _) ..) S.unit_pos.le) _

theorem tendsto_tail (a : 𝒪 E) (y : F.VPoint E') : Tendsto (S.tail a · y.space) atTop (𝓝 (1 - exc (ran (y.hom a)) (y.pt S.B) / S.unit)) := by
  simpa only [tail_space] using ((tendsto_rksQuot ..).div_const _).const_sub _

theorem exponent_eq (l : 0 ≤ η) : S.exponent a η x = ∫ s in 0..η, S.tail a s x := by
  obtain ⟨_, _, y, rfl⟩ := x.exists_point
  simp only [tail_space]
  rw [intervalIntegral.integral_sub (by simp) ((monotone_rksQuot ..).intervalIntegrable.div_const _), intervalIntegral.integral_div]
  simp [exponent_apply, lenQuot, ← intervalIntegral.integral_of_le l]

theorem exponent_nonneg (l : ran (a : E) ≤ S.N) (p : 0 ≤ η) : 0 ≤ S.exponent a η x :=
  S.exponent_eq x p ▸ intervalIntegral.integral_nonneg p fun _ _ => S.tail_nonneg x l

theorem exponent_le : S.exponent a η x ≤ η := by
  obtain ⟨_, _, y, rfl⟩ := x.exists_point
  simp [exponent_apply, div_nonneg, S.unit_pos.le]

end System

end Grand.FunField
