import Gln.GaussianModel.ArthurParameters.Degeneration.FormalChart.CoreEmbedding

noncomputable section
namespace ArthurParameters.Cut
open RamanujanBound Variety Function Jet HahnSeries
variable {k : Type} [Field k] (X : Variety k) [IsDomain X.A] {T : Cone k}

abbrev Sec : Type := Sat (1 : X.Form)
abbrev sec : X.G → Submodule k (Sec X) := Sat.deg 1
abbrev toSec : X.A →ₐ[k] Sec X := Sat.of 1

variable {X}

abbrev van (x : X.Point) : Ideal (Sec X) := Sat.ideal 1 x

namespace Chart
open Cone (expand_spec expand_germ germ_mem value)
variable (ψ : Chart X T) {a : X.A} {g : X.G} {x : X.Point} {f f' : Sec X} {m n : ℤ} {u : T.Sec}

theorem exists_pull : ∃ φ : Sec X →ₐ[k] T.Formal, (∀ a, φ (toSec X a) = ψ.hom a) ∧ ∀ {g f}, f ∈ sec X g → φ f ∈ T.formalDegree (ψ.deg g) :=
  exists_sections 1 ψ.hom ψ.deg ψ.hom_mem fun y hy => ⟨ψ.pt y, Ideal.one_notMem _, fun b n h =>
    let ⟨s, p, m, q, e, r⟩ := ψ.exists_frac b.mem n y; ⟨s, ⟨_, m, q⟩, rfl, mt (r y hy p).2 h, e⟩⟩

@[irreducible] def pull : Sec X →ₐ[k] T.Formal := ψ.exists_pull.choose

@[simp] theorem pull_toSec (a : X.A) : ψ.pull (toSec X a) = ψ.hom a := by rw [pull]; exact ψ.exists_pull.choose_spec.1 a
theorem pull_mem (h : f ∈ sec X g) : ψ.pull f ∈ T.formalDegree (ψ.deg g) := by rw [pull]; exact ψ.exists_pull.choose_spec.2 h

theorem mem_van {y : T.B.Point} (hy : y ∈ T.B.zeros T.core) (h : f ∈ sec X g) : f ∈ van (ψ.pt y) ↔ value hy (ψ.pull f) = 0 := by
  obtain ⟨s, n, a, e⟩ := Sat.exists_den f (ψ.pt y).ideal.one_notMem
  rw [Sat.mem_ideal (Ideal.one_notMem _) n e, ψ.mem_pt_iff hy (Sat.num_mem s.mem h e), ← pull_toSec, ← e, map_mul, map_mul, pull_toSec]
  exact mul_eq_zero_iff_left (mt (ψ.mem_pt_iff hy s.mem).2 n)

theorem exists_series : ∃ φ : Sec X →+* LaurentSeries T.Sec, ∀ {g f}, f ∈ sec X g → φ f = T.expand (ψ.deg g) (ψ.pull f) :=
  exists_ringHom (sec X) (fun g f => T.expand (ψ.deg g) (ψ.pull f)) (by simpa using expand_germ (γ := 0) (w := 0) (SetLike.one_mem_graded T.sec))
    (fun _ _ a _ b => by rw [map_add, Cone.expand_add (ψ.pull_mem a) (ψ.pull_mem b)])
    fun _ _ _ a _ b => by rw [map_add, map_mul, Cone.expand_mul (ψ.pull_mem a) (ψ.pull_mem b)]

@[irreducible] def series : Sec X →+* LaurentSeries T.Sec := ψ.exists_series.choose

theorem series_eq (h : f ∈ sec X g) : ψ.series f = T.expand (ψ.deg g) (ψ.pull f) := by rw [series]; exact ψ.exists_series.choose_spec h

theorem series_algebraMap (c : k) : ψ.series (algebraMap k _ c) = single 0 (algebraMap k _ c) := by
  rw [ψ.series_eq (SetLike.algebraMap_mem_graded _ c), ← expand_germ (γ := 0) (w := 0) (SetLike.algebraMap_mem_graded T.sec c)]; simp

def coeff (n : ℤ) : Sec X →ₗ[k] T.Sec where
  toFun f := (ψ.series f).coeff n
  map_add' := by simp
  map_smul' c f := by simp [Algebra.smul_def, series_algebraMap]

theorem coeff_apply : ψ.coeff n f = (ψ.series f).coeff n := rfl

def fil (n : ℤ) : Submodule k (Sec X) where
  __ := (above n).toAddSubmonoid.comap ψ.series
  smul_mem' c f h j l := ((ψ.coeff j).map_smul c f).trans (smul_eq_zero_of_right c (h j l))

theorem coeff_mem (h : f ∈ sec X g) (n : ℤ) : ψ.coeff n f ∈ T.sec (ψ.deg g, n) := by
  rw [coeff_apply, ψ.series_eq h]; exact (expand_spec (ψ.pull_mem h) n).1

theorem fil_low (h : f ∈ sec X g) : f ∈ ψ.fil (T.low (ψ.deg g)) := fun j l => by_contra fun n => (Cone.low_le (ψ.coeff_mem h j) n).not_gt l

theorem one_mem_fil : 1 ∈ ψ.fil 0 := by simpa using ψ.fil_low (SetLike.one_mem_graded _)
@[simp] theorem coeff_one : ψ.coeff 0 1 = 1 := by simp [coeff_apply]

variable {ψ}

theorem mem_fil : f ∈ ψ.fil n ↔ ∀ j < n, ψ.coeff j f = 0 := .rfl
theorem mem_fil' : f ∈ ψ.fil n ↔ ψ.series f ∈ above n := .rfl
theorem fil_mono (h : f ∈ ψ.fil n) (l : m ≤ n) : f ∈ ψ.fil m := above_mono h l
theorem fil_succ (h : f ∈ ψ.fil n) (z : ψ.coeff n f = 0) : f ∈ ψ.fil (n + 1) := above_succ h z
theorem fil_mul (p : f ∈ ψ.fil m) (q : f' ∈ ψ.fil n) : f * f' ∈ ψ.fil (m + n) := by rw [mem_fil', map_mul]; exact above_mul p q
theorem fil_pow (p : f ∈ ψ.fil m) (j : ℕ) : f ^ j ∈ ψ.fil (j * m) := by rw [mem_fil', map_pow]; exact (above_pow p j).1

theorem coeff_mul (p : f ∈ ψ.fil m) (q : f' ∈ ψ.fil n) : ψ.coeff (m + n) (f * f') = ψ.coeff m f * ψ.coeff n f' := by
  rw [coeff_apply, map_mul]; exact coeff_mul_above p q

theorem coeff_pow (p : f ∈ ψ.fil m) (j : ℕ) : ψ.coeff (j * m) (f ^ j) = ψ.coeff m f ^ j := by rw [coeff_apply, map_pow]; exact (above_pow p j).2

theorem fil_of_jet {j : ℕ} (h : f ∈ sec X g) (z : tr T.core j (ψ.pull f) = 0) : f ∈ ψ.fil (T.low (ψ.deg g) + T.unit * j) := by
  rw [mem_fil', ψ.series_eq h]; exact Cone.expand_above (ψ.pull_mem h) z

theorem lead_of_jet {j : ℕ} (h : f ∈ sec X g) (hu : u ∈ T.sec (ψ.deg g, n)) (e : tr T.core j (ψ.pull f) = tr T.core j (T.germ u))
    (l : n < T.low (ψ.deg g) + T.unit * j) : f ∈ ψ.fil n ∧ ψ.coeff n f = u := by
  have := Cone.expand_above (sub_mem (ψ.pull_mem h) (germ_mem hu)) ((map_sub ..).trans (sub_eq_zero.2 e))
  rw [Cone.expand_sub (ψ.pull_mem h) (germ_mem hu), expand_germ hu, ← ψ.series_eq h] at this
  exact ⟨fun i p => by simpa [p.ne] using this i (p.trans l), by simpa [sub_eq_zero, coeff_apply] using this n l⟩

variable (ψ)

theorem exists_depth (γ : T.B.G) (j : ℕ) : ∃ N, ∀ g, ψ.deg g = γ → ∀ f ∈ sec X g, f ∈ ψ.fil N → tr T.core j (ψ.pull f) = 0 :=
  (T.exists_depth γ j).imp fun N H g e f h z => by subst e; exact H _ (ψ.pull_mem h) (ψ.series_eq h ▸ mem_fil'.1 z)

theorem mem_van_iff {y : T.Pt} (c : y.Core) (h : f ∈ sec X g) : f ∈ van (ψ.pt y.base) ↔ ∀ n, ψ.coeff n f ∈ y.ideal := by
  obtain ⟨N, H⟩ := T.exists_depth (ψ.deg g) 1
  have key (t : Finset ℤ) (l : .Icc (T.low (ψ.deg g)) N ⊆ t) : f ∈ van (ψ.pt y.base) ↔ ∑ n ∈ t, ψ.coeff n f ∈ y.ideal := by
    obtain ⟨m, e⟩ : T.germ (∑ n ∈ t, ψ.coeff n f) ∈ T.formalDegree (ψ.deg g) ∧ T.expand (ψ.deg g) (T.germ (∑ n ∈ t, ψ.coeff n f)) = ∑ n ∈ t, single n (ψ.coeff n f) := by
      clear l
      induction t using Finset.cons_induction with
      | empty => exact ⟨by simp, (expand_germ (w := 0) (zero_mem _)).trans (by simp)⟩
      | cons n t _ ih =>
        rw [Finset.sum_cons, Finset.sum_cons, map_add, Cone.expand_add (germ_mem (ψ.coeff_mem h n)) ih.1, ih.2, expand_germ (ψ.coeff_mem h n)]
        exact ⟨add_mem (germ_mem (ψ.coeff_mem h n)) ih.1, rfl⟩
    have := H _ (sub_mem (ψ.pull_mem h) m) fun j p => by
      rw [Cone.expand_sub (ψ.pull_mem h) m, e, ← ψ.series_eq h]
      rw [coeff_sub, coeff_sum, Finset.sum_eq_single j (fun _ _ n => coeff_single_of_ne n.symm), coeff_single_same, coeff_apply, sub_self]
      exact fun q => (coeff_single_same ..).trans (ψ.fil_low h j (not_le.1 fun r => q (l (Finset.mem_Icc.2 ⟨r, p.le⟩))))
    rw [ψ.mem_van c h, ← Cone.value_germ c, Cone.value_congr c (sub_eq_zero.1 ((map_sub ..).symm.trans this))]
  exact ⟨fun m n => y.mem_of_sum_mem (Prod.mk_right_injective _) (fun n _ => ψ.coeff_mem h n) ((key _ (Finset.subset_insert n _)).1 m) (Finset.mem_insert_self ..),
    fun m => (key _ subset_rfl).2 (sum_mem fun n _ => m n)⟩

def leads (x : X.Point) : Ideal T.Sec := .span {u | ∃ g n, ∃ f ∈ sec X g, f ∈ van x ∧ f ∈ ψ.fil n ∧ ψ.coeff n f = u}

def initial (x : X.Point) : Ideal T.B.A := .span {a | ∃ d, a ∈ T.part d ∧ T.toSec a ∈ ψ.leads x}

instance : T.B.Homog (ψ.initial x) := T.B.homog_span fun _ ⟨_, h, _⟩ => ⟨_, T.part_le _ h⟩
instance homog_initial : T.stack.Homog (ψ.initial x) := T.stack.homog_span fun _ ⟨d, h, _⟩ => ⟨d, h⟩

theorem initial_le : ψ.initial x ≤ (ψ.leads x).comap T.toSec := Ideal.span_le.2 fun _ ⟨_, _, h⟩ => h

end Chart
end ArthurParameters.Cut
