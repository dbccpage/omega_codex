import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Pole.Character
open scoped Matrix
noncomputable section
namespace ArtinAllFields.EF.MC.CohomologyPosition
open ArtinSoluble ArtinSoluble.L ArtinSoluble.L.Blk ArtinSoluble.CA IsLocalRing Filter Topology
variable {p : ℕ} [Fact p.Prime] {K : PField p} [FiniteDimensional ℚ_[p] K] {ι Λ A : Type} [Fintype ι] [DecidableEq ι] [CommRing Λ] [IsCNL Λ]
  [CommRing A] [IsCNL A] {t : Bool} {j : Unr p →+* Λ} {f : Λ →+* A} {r : MatRep K.fixingSubgroup ι Λ} {T : Λ}

theorem exists_par (h : AtEdge f r) : ∃ T, IsPar f r T := let ⟨_, c⟩ := Fn.exists_chr h; ⟨_, c.par⟩
theorem IsPar.mem (P : IsPar f r T) : T ∈ nonunits Λ := by obtain ⟨χ, c, rfl⟩ := Fn.par_iff.1 P; exact c.one _
theorem IsPar.unit (P : IsPar f r T) (hp : p ≠ 2) (h : AtEdge f r) : IsUnit (f T) := by obtain ⟨χ, c, rfl⟩ := Fn.par_iff.1 P; exact c.unit hp h.char
theorem exists_det (h : AtEdge f r) : ∃ g, IsUnit (f (r g - 1).det) :=
  let ⟨_, c⟩ := Fn.exists_chr h; let ⟨w, _, u⟩ := c.ne; ⟨weilToGalois w, by simpa only [one_smul] using c.det u⟩

variable (j) in
theorem IsPar.isUnit (P : IsPar f r T) (h : AtEdge f r) {a : Λ} (u : IsUnit (f a)) :
    ∀ᶠ k in atTop, ∀ x : BanachPoint j T, x.Close f k → IsUnit (x.e a) := by
  obtain ⟨n, b, m⟩ := h.curve a u T P.mem
  filter_upwards [eventually_gt_atTop n] with k hk x cl
  have := Coef.complete p (R := x.R)
  obtain ⟨y, e⟩ : x.e T ^ n ∣ x.e (T ^ n - a * b) := (x.scale.unit.pow n).dvd
  have pos := norm_pos_iff.2 x.scale.unit.ne_zero
  have lt := (cl _ m).trans_lt (pow_lt_pow_right_of_lt_one₀ pos x.scale.lt hk)
  rw [e, StrictBoundaryNorm.scale_pow_mul x.scale, mul_lt_iff_lt_one_right (pow_pos pos n)] at lt
  exact isUnit_of_dvd_unit ⟨x.e b, by simp [mul_sub, ← e]⟩ ((x.scale.unit.pow n).mul (isUnit_one_sub_of_norm_lt_one lt))

theorem Kills.change {T' n c} (k : Kills t j f r T' n c) (m : f (T' - T) ∈ nonunits A) : Kills t j f r T n c := by
  filter_upwards [k, eventually_gt_atTop 1] with k h hk x cl o z i
  have := Coef.complete p (R := x.R)
  have := Coef.ultra p (R := x.R)
  obtain ⟨s, e⟩ := StrictBoundaryNorm.scale_of_close (y := x.e T') x.scale
    (by rw [← map_sub]; exact (cl _ m).trans_lt (pow_lt_self_of_lt_one₀ (norm_pos_iff.2 x.scale.unit.ne_zero) x.scale.lt hk))
  rw [BanachPoint.Close, ← e] at cl
  rw [BanachPoint.IsPositionCocycle, BanachPoint.ctr, ← e] at i
  exact h ⟨x.R, x.e, x.point, x.unr, s⟩ cl o z i

theorem IsPar.formAt (P : IsPar f r T) {c} (k : IsForm t j f r c) : FormAt t j f r T c := by
  obtain _ | ⟨⟨i⟩⟩ := isEmpty_or_nonempty ι
  · rw [Subsingleton.elim c 0]; exact fun _ => zero_mem _
  obtain ⟨T', P', k⟩ := k
  obtain ⟨χ, a, rfl⟩ := Fn.par_iff.1 P
  obtain ⟨χ', b, rfl⟩ := Fn.par_iff.1 P'
  refine fun n => SetLike.le_def.1 (sup_le_sup_right (Submodule.span_mono (Set.image_mono fun c h => ?_)) _) (k n)
  exact Kills.change h fun u => by simpa using congrFun₂ (a.eq_zero b (X := 1) (g := weilToGalois (Fn.gen K)) (by simp) (by rwa [sub_sub_sub_cancel_right] at u)) i i

end ArtinAllFields.EF.MC.CohomologyPosition
