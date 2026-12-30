import Gln.GaussianModel.AllRanks.EntryTimes.Atoms
import Gln.GaussianModel.AllRanks.EntryTimes.Analysis.Integrals
import Gln.GaussianModel.AllRanks.Chain.Measures

noncomputable section

namespace Grand.Entry

open MeasureTheory 𝔸 Set Real
open scoped SchwartzMap

variable {n : ℕ} {c : Chain n} {N : Window} {t τ w h R : ℝ} {x : N.Point n} {d k D M : ℕ} {f : 𝓢(Euc (Fin n), ℝ)} {u u' v : Fin n → 𝔸}
  {φ : Test (Fin n) ℝ} {y : Fin n → 𝔸f}

def bump (f : 𝓢(Euc (Fin n), ℝ)) (M : ℕ) (u : Fin n → 𝔸) : Test (Fin n) ℝ := Test.translate u (Test.cell f 0 M)

theorem bump_zero : bump f M 0 = Test.cell f 0 M := by ext; simp [bump]

theorem gap_eq : gap f M u = bump f M 0 - bump f M u := by rw [bump_zero]; rfl

theorem bump_add : bump f M (u + u') = Test.translate u (bump f M u') := by ext; simp [bump, sub_sub]

theorem bump_apply [NeZero M] :
    bump f M u v = (lattice (Fin n) M : Set (Fin n → 𝔸f)).indicator (fun _ => f (real v - real u)) (finite v - finite u) := by
  classical simp [bump, Test.cell_apply, NeZero.ne, indicator]

theorem bump_of_mem [NeZero M] (h : finite v - finite u ∈ lattice (Fin n) M) : bump f M u v = f (real v - real u) := by
  simp [bump, Test.cell_apply, NeZero.ne, h]

theorem bump_of_notMem [NeZero M] (h : finite v - finite u ∉ lattice (Fin n) M) : bump f M u v = 0 := by
  simp [bump, Test.cell_apply, NeZero.ne, h]

@[simp] theorem bump_self [NeZero M] : bump f M u u = f 0 := by rw [bump_of_mem] <;> simp

@[simp] theorem bump_real [NeZero M] (v) : bump f M 0 (vec v 0) = f v := by rw [bump_of_mem] <;> simp

theorem bump_congr [NeZero M] (e : real u = real u') (h : finite u - finite u' ∈ lattice (Fin n) M) : bump f M u = bump f M u' := by
  ext v
  have := add_mem_cancel_right h (y := finite v - finite u)
  rw [sub_add_sub_cancel] at this
  classical simp [bump, Test.cell_apply, NeZero.ne, this, e]

theorem bump_neg [NeZero M] (even : ∀ u, f (-u) = f u) (v) : bump f M (-u) v = bump f M u (-v) := by
  rw [bump, bump, Test.translate_apply, Test.translate_apply, ← neg_add', sub_neg_eq_add]
  classical simp only [Test.cell_apply _ _ (NeZero.ne (M : ℚ)), sub_zero, map_neg, neg_mem_iff, even]

theorem IsBump.bump_nonneg [NeZero M] (h : IsBump w f) (u v) : 0 ≤ bump f M u v := by
  by_cases m : finite v - finite u ∈ lattice (Fin n) M
  exacts [bump_of_mem m ▸ h.nonneg _, (bump_of_notMem m).ge]

@[simp] theorem integral_bump_sub (f : 𝓢(Euc (Fin n), ℝ)) (M u u') : ∫ x, (bump f M u - bump f M u') x = 0 := by
  simp only [Test.sub_apply]
  rw [integral_sub (Test.integrable _) (Test.integrable _)]
  simp only [bump, Test.translate_apply, integral_sub_right_eq_self, sub_self]

@[simp] theorem integral_gap (f : 𝓢(Euc (Fin n), ℝ)) (M u) : ∫ x, gap f M u x = 0 := by rw [gap_eq, integral_bump_sub]

structure Lives (M : ℕ) (w : ℝ) (u : Fin n → 𝔸) (φ : Test (Fin n) ℝ) : Prop where
  abs_le (x : Fin n → 𝔸) : |φ x| ≤ 1
  mem {x : Fin n → 𝔸} : φ x ≠ 0 → finite x - finite u ∈ lattice (Fin n) M
  near {x : Fin n → 𝔸} : φ x ≠ 0 → ‖real x - real u‖ ≤ w

theorem lives_bump [NeZero M] (le : ∀ u, |f u| ≤ 1) (s : ∀ u, w ≤ ‖u‖ → f u = 0) (u) : Lives M w u (bump f M u) := by
  have mem {x} (h : bump f M u x ≠ 0) := not_imp_comm.1 bump_of_notMem h
  refine ⟨fun x => ?_, mem, fun h => le_of_not_ge fun l => h ((bump_of_mem (mem h)).trans (s _ l))⟩
  by_cases h : bump f M u x = 0
  · simp [h]
  · exact bump_of_mem (mem h) ▸ le _

theorem IsBump.abs_le (h : IsBump w f) (u) : |f u| ≤ 1 := (abs_of_nonneg (h.nonneg u)).trans_le (h.le_one u)

theorem IsBump.lives (h : IsBump w f) (M) [NeZero M] (u) : Lives M w u (bump f M u) := lives_bump h.abs_le (fun _ => h.support) u

open Classical in
theorem mirror_cell [NeZero M] (even : ∀ u, f (-u) = f u) (ξ) : Test.mirror (bump f M 0) ξ =
    ((M : ℝ) ^ n)⁻¹ * if finite ξ ∈ lattice (Fin n) (M : ℚ)⁻¹ then cosine f ((-2 * π) • innerSL ℝ (real ξ)) else 0 := by
  have e : Test.toComplex (bump f M 0) = Test.cell (f.postcompCLM Complex.ofRealCLM) 0 M := by
    ext x
    simp [bump_zero, Test.cell_apply, NeZero.ne, apply_ite Complex.ofReal]
  rw [Test.mirror_apply, e, Test.transform_cell, Test.smul_apply, Test.cell_apply _ _ (by simp [NeZero.ne]), SchwartzMap.fourier_coe,
    show ⇑(f.postcompCLM Complex.ofRealCLM) = fun u => (f u : ℂ) from rfl, fourier_eq_cosine f.integrable even, Complex.smul_re]
  simp [apply_ite Complex.re]

theorem IsBump.mirror_gap_nonneg [NeZero M] (h : IsBump w f) (u ξ) : 0 ≤ Test.mirror (gap f M u) ξ := by
  have p : 0 ≤ Test.mirror (bump f M 0) ξ := by
    rw [mirror_cell h.even]
    exact mul_nonneg (by positivity) (by split_ifs; exacts [h.definite _, le_rfl])
  have e := Chain.mirror_translate_add (bump f M 0) u ξ
  rw [← bump_add, ← bump_add, add_zero, add_zero, Chain.mirror_of_neg (bump_neg h.even)] at e
  rw [gap_eq, map_sub, Test.sub_apply]
  nlinarith [(Complex.re_le_norm (psi (ξ ⬝ᵥ u))).trans_eq (Circle.norm_coe _)]

theorem mass_gap_nonneg (h : IsBump w f) (M' M : ℕ) [NeZero M'] (t u) : 0 ≤ c.mass M' t (gap f M u) := by
  obtain rfl | _ := eq_zero_or_neZero M
  · simp [gap]
  · exact c.mass_nonneg_of_mirror M' t (h.mirror_gap_nonneg u)

theorem tailPart_gap_nonneg (h : IsBump w f) (M u) : 0 ≤ c.late (gap f M u) := by
  obtain rfl | _ := eq_zero_or_neZero M
  · simp [gap]
  · exact c.tailPart_nonneg (integral_gap ..) fun ξ _ => h.mirror_gap_nonneg u ξ

theorem tailPart_gap_eq_zero_of_mem_core (h : u ∈ c.core) : c.late (gap f M u) = 0 := by rw [gap, map_sub, c.tailPart_translate_of_mem_core h, sub_self]

theorem mass_bump_nonneg [NeZero M] (h : IsBump w f) (M' t u) : 0 ≤ c.mass M' t (bump f M u) := integral_nonneg (h.bump_nonneg u)

theorem mass_bump_neg [NeZero M] (h : IsBump w f) (t u) : c.mass 1 t (bump f M (-u)) = c.mass 1 t (bump f M u) := by
  apply le_antisymm <;> rw [← sub_nonneg, ← map_sub] <;>
    exact c.mass_nonneg_of_mirror 1 t (by simp [Chain.mirror_of_neg (bump_neg h.even)])

variable (c) in
theorem hasTotal_mass (M) [NeZero M] (h : ∫ x, φ x = 0) : HasTotal (fun t => c.mass M t φ) (φ 0) (c.G φ - c.late φ) := by
  obtain ⟨τ, m⟩ := c.nonempty_times M
  rw [c.G_eq M τ h, add_sub_cancel_right]
  exact hasTotal_split (c.integrableOn_Iic M m φ) (c.integrableOn_Ioi M τ h)

variable (c) in
theorem hasTotal_gap [NeZero M] (M') [NeZero M'] (h : IsBump w f) (far : bump f M u 0 = 0) :
    HasTotal (fun t => c.mass M' t (gap f M u)) 1 (c.G (gap f M u) - c.late (gap f M u)) :=
  (hasTotal_mass c M' (integral_gap ..)).congr (fun _ => rfl) (by simp [gap_eq, far, h.zero]) rfl

theorem gap_congr [NeZero M] (v : Euc (Fin n)) {y y'} (h : y - y' ∈ lattice (Fin n) M) : gap f M (vec v y) = gap f M (vec v y') := by
  rw [gap_eq, gap_eq, bump_congr (u := vec v y) (u' := vec v y') rfl h]

theorem exists_cells (hd : d ≠ 0) (a : N.Cell n) : ∃ s : Finset (Fin n → 𝔸f), s.Nonempty ∧ ∀ (c : Chain n) f (u : Euc (Fin n)),
    (fun y => c.G (gap f (d * N.mod) (vec u y))) '' {y | N.InCell y a} = (fun y => c.G (gap f (d * N.mod) (vec u y))) '' s := by
  classical
  have : NeZero d := ⟨hd⟩
  refine ⟨Finset.univ.image fun t : Fin n → ZMod d => N.lift a + Test.cellPoint N.mod t, by simp, fun c f u => subset_antisymm ?_ (image_mono ?_)⟩
  · rintro _ ⟨y, h, rfl⟩
    obtain ⟨t, m, -⟩ := existsUnique_cellPoint (NeZero.ne (N.mod : ℚ)) h d
    exact ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ t), congrArg c.G (gap_congr u (by rwa [← sub_sub, mul_comm, Nat.cast_mul])).symm⟩
  · simp [range_subset_iff, Window.InCell, cellPoint_mem]

theorem exists_entry_eq (hd : d ≠ 0) (a : N.Cell n) : ∃ (s : Finset (Fin n → 𝔸f)) (hs : s.Nonempty),
    ∀ (c : Chain n) w u, entry c N d w (u, a) = s.inf' hs fun y => c.G (gap (round _ w) (d * N.mod) (vec u y)) := by
  obtain ⟨s, hs, H⟩ := exists_cells hd a
  exact ⟨s, hs, fun c w u => by rw [entry, H, Finset.inf'_eq_csInf_image]⟩

variable (c) in
theorem isLeast_entry (hd : d ≠ 0) (w) (x : N.Point n) :
    IsLeast ((fun y => c.G (gap (round _ w) (d * N.mod) (vec x.1 y))) '' {y | N.InCell y x.2}) (entry c N d w x) := by
  obtain ⟨s, hs, H⟩ := exists_cells hd x.2
  rw [entry, H]
  exact ⟨(hs.to_set.image _).csInf_mem (toFinite _), fun _ => csInf_le (Set.toFinite _).bddBelow⟩

theorem entry_le_G (hd : d ≠ 0) (e : real u = x.1) (h : N.InCell (finite u) x.2) : entry c N d w x ≤ c.G (gap (round _ w) (d * N.mod) u) :=
  (isLeast_entry c hd w x).2 ⟨_, h, by simp [← e]⟩

variable (c) in
theorem exists_entry_eq_G (hd : d ≠ 0) (w) (x : N.Point n) :
    ∃ u, real u = x.1 ∧ N.InCell (finite u) x.2 ∧ entry c N d w x = c.G (gap (round _ w) (d * N.mod) u) :=
  have ⟨y, h, e⟩ := (isLeast_entry c hd w x).1
  ⟨vec x.1 y, rfl, h, e.symm⟩

theorem entry_one (w x) : entry c N 1 w x = c.G (gap (round _ w) N.mod (N.point x)) := by
  obtain ⟨y, h, e⟩ := (isLeast_entry c one_ne_zero w x).1
  rw [← e, one_mul]
  exact congrArg c.G (gap_congr _ h)

theorem inCell_of_sub {y'} {a : N.Cell n} (h : N.InCell y a) (m : y' - y ∈ lattice (Fin n) (d * N.mod : ℕ)) : N.InCell y' a :=
  h.of_sub (lattice_le_of_dvd (dvd_mul_left ..) m)

theorem IsBump.far [NeZero d] (h : IsBump w f) (e : real u = x.1) (m : N.InCell (finite u) x.2) (far : ¬Within w x 0) :
    bump f (d * N.mod) u 0 = 0 := by_contra fun ne =>
  far ⟨(inCell_of_sub m ((h.lives _ u).mem ne)).unique (by simp [Window.inCell_zero]), by simpa [e] using (h.lives _ u).near ne⟩

structure Gauged (c : Chain n) (k : ℕ) (h : ℝ) : Prop where
  pos : 0 < h
  le (φ : Test (Fin n) ℝ) : |c.G φ| ≤ φ.gauge k * h

theorem level_bump_dvd (m : finite u ∈ lattice (Fin n) (D : ℚ)⁻¹) (dv : M ∣ D) : (bump f M u).level ∣ D :=
  Test.level_translate_dvd (Test.level_cell_dvd f (zero_mem _) dv) m

variable (n k) in
theorem exists_abs_entry_le : ∃ C > 0, ∀ {c : Chain n} {N : Window} {d : ℕ} {h w R : ℝ} {x : N.Point n}, Gauged c k h → d ≠ 0 → 0 < w → w ≤ 1 → w⁻¹ ≤ R →
    d * N.size ≤ R → ‖x.1‖ ≤ R → |entry c N d w x| ≤ C * R ^ (3 * k) * h := by
  have := Schwartz.size_nonneg k (round (Euc (Fin n)) 1)
  refine ⟨2 * 8 ^ k * (Schwartz.size k (round (Euc (Fin n)) 1) + 1), by positivity, fun {c N d h w R x} g hd hw w1 wR dR xR => ?_⟩
  obtain ⟨u, e, m, eq⟩ := exists_entry_eq_G c hd w x
  have R1 : 1 ≤ R := ((one_le_inv₀ hw).2 w1).trans wR
  have ne : d * N.size ≠ 0 := mul_ne_zero hd N.size_ne_zero
  have dv : d * N.mod ∣ d * N.size := mul_dvd_mul_left d (Dvd.intro_left _ N.den_mul_mod)
  have s (u : Fin n → 𝔸) (l : ‖real u‖ ≤ R) : (bump (round _ w) (d * N.mod) u).seminorm k ≤
      (R + R) ^ k * (((1 + 0 + 1) * (R + R)) ^ k * (Schwartz.size k (round (Euc (Fin n)) 1) + 1)) := by
    grw [bump, Test.seminorm_translate_le, Test.seminorm_cell_le, size_stretch_le hw (a := 0) (f := round _ 1) (by simp [round_apply hw.ne'])]
    gcongr <;> simp
  refine eq ▸ (g.le _).trans (mul_le_mul_of_nonneg_right ?_ g.pos.le)
  grw [gap_eq, Test.gauge_le (Test.level_sub_dvd (level_bump_dvd (by simp) dv)
    (level_bump_dvd (lattice_inv_le (.mul_left (Dvd.intro _ N.den_mul_mod) d) ne m.mem) dv)) ne (Test.seminorm_sub_le ..), s 0 (by simp; linarith),
    s u (e ▸ xR), Nat.cast_mul, dR]
  rw [show (8 : ℝ) = 2 * 4 by norm_num, mul_pow 2]
  exact le_of_eq (by ring)

variable (n k) in
theorem exists_z_le : ∃ C > 0, ∀ {c : Chain n} {h : ℝ}, Gauged c k h → c.z ≤ C * h := by
  have := (Chain.shrink 2 (Chain.origin n)).gauge_nonneg k
  refine ⟨((Chain.shrink 2 (Chain.origin n)).gauge k + 1) / log 2, by positivity, fun {c h} g => ?_⟩
  have := g.pos
  rw [Chain.z, div_mul_eq_mul_div]
  gcongr
  exact max_le ((neg_le_abs _).trans ((g.le _).trans (by gcongr; simp))) (by positivity)

end Grand.Entry
