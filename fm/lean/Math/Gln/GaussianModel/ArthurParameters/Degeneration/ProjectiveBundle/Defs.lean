import Gln.GaussianModel.ArthurParameters.Degeneration.ProjectiveBundle.SemistablePart
import Gln.GaussianModel.ArthurParameters.Degeneration.Gluing.Covering

noncomputable section
namespace ArthurParameters.Cut
open RamanujanBound Variety Carrier Total Filter
variable {k : Type} [Field k] {X : Variety k} {Γ : Type} [Group Γ] {C : X.Covering Γ} {T : Bool → Cone k} {𝒦 : Carrier C T}

variable (𝒦) in
structure Datum where
  R : 𝒦.Rees
  good : R.Good
  h : Bool → R.M.G
  e : R.M.G
  polarised : R.Polarised h fun i => h i + e
  A : ℕ
  A_pos : 0 < A
  h_fst (i : Bool) : (h i).1 = A • 𝒦.L i
  e_fst : e.1 = 𝒦.L false + 𝒦.L true
  n : ℕ

namespace Datum
variable (D : Datum 𝒦) {θ : D.R.M.G × ℤ}

instance : Fact D.R.Good := ⟨D.good⟩

abbrev Var : Type := Bool × Fin (D.n + 1)

def d (s : D.Var) : D.R.M.G := D.h s.1 + D.e

def fst : D.R.M.G →+ X.G := .fst X.G (𝒦.Sites → ℤ)

def lattice : AddSubgroup D.R.M.G := (Submodule.span ℤ (.range 𝒦.L)).toAddSubgroup.comap D.fst

theorem L_mem (i : Bool) : 𝒦.L i ∈ (Submodule.span ℤ (.range 𝒦.L)).toAddSubgroup := Submodule.subset_span ⟨i, rfl⟩

theorem h_mem (i : Bool) : D.h i ∈ D.lattice := AddSubgroup.mem_comap.2 (Set.mem_of_eq_of_mem (D.h_fst i) (nsmul_mem (L_mem i) _))

theorem e_mem : D.e ∈ D.lattice := AddSubgroup.mem_comap.2 (Set.mem_of_eq_of_mem D.e_fst (add_mem (L_mem _) (L_mem _)))

def HasNonvanishingVariable (P : (bundle D.d θ).Point) (i : Bool) : Prop := ∃ l, var D.d θ (i, l) ∉ P.ideal

def Deep (P : (bundle D.d θ).Point) : Prop := ∀ γ ∈ D.lattice, ∀ᶠ j : ℕ in atTop, inl D.d θ γ + j • omega D.d θ ∈ P.cone

def Lies (P : (bundle D.d θ).Point) (y : D.R.M.Point) : Prop := ∀ a, const D.d θ a ∈ P.ideal ↔ a ∈ y.ideal

variable {D} {P : (bundle D.d θ).Point} {y : D.R.M.Point} {x : X.Point} {g : D.R.M.G} {i : Bool}

theorem Lies.cone (h : D.Lies P y) : g ∈ y.cone → inl D.d θ g ∈ P.cone := fun ⟨_, m, n⟩ => ⟨_, const_mem m, (h _).not.2 n⟩

theorem HasNonvanishingVariable.cone : D.HasNonvanishingVariable P i → omega D.d θ - inl D.d θ (D.h i + D.e) ∈ P.cone := fun ⟨l, n⟩ => ⟨_, var_mem (i, l), n⟩

theorem exists_coeff {j : ℕ} (h : inl D.d θ g + j • omega D.d θ ∈ P.cone) : ∃ b : Bool → ℕ, b true + b false = j ∧ (∀ i, b i ≠ 0 → D.HasNonvanishingVariable P i) ∧
    ∃ a ∈ D.R.M.deg (g + j • D.e + ∑ i, b i • D.h i), const D.d θ a ∉ P.ideal := by
  obtain ⟨α, s, live, a, m, n⟩ := exists_monomial (P := P) (g := g) (j := j) (by simpa using h)
  obtain rfl := Nat.cast_injective s
  refine ⟨fun i => ∑ l, α (i, l), by simp [Fintype.sum_prod_type], fun i h => (Finset.exists_ne_zero_of_sum_ne_zero h).imp fun l h => live _ h.2, a, ?_, n⟩
  convert m using 2
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, d, ← Finset.sum_smul]; module

theorem deep_of_inner (h : D.Lies P y) (live : D.HasNonvanishingVariable P i) {q : ℕ} (p : 0 < q) (c : q • omega D.d θ - inl D.d θ g ∈ P.cone) (inn : D.R.Inner y g) :
    D.Deep P := fun γ m => eventually_of_residues p fun r => by
  obtain ⟨b, e⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).1 (add_mem m (nsmul_mem (add_mem (D.h_mem i) D.e_mem) r))
  filter_upwards [inn b (γ + r • (D.h i + D.e)).2] with j z
  have z : j • g + (γ + r • (D.h i + D.e)) ∈ y.cone := by rwa [e] at z
  convert add_mem (h.cone z) (add_mem (nsmul_mem c j) (nsmul_mem live.cone r)) using 1
  simp only [map_add, map_nsmul]; module

theorem deep (h : D.Lies P y) (o : D.R.Over y x) (z : x ∈ C.Z) (live : D.HasNonvanishingVariable P i) (other : ∀ c : 𝒦.Site i, x ∈ (𝒦.chart c).core → D.HasNonvanishingVariable P !i) :
    D.Deep P := by
  by_cases l : D.HasNonvanishingVariable P !i
  · have all : D.HasNonvanishingVariable P false ∧ D.HasNonvanishingVariable P true := by cases i <;> exact ⟨‹_›, ‹_›⟩
    refine deep_of_inner (g := D.h false + D.e + (D.h true + D.e)) h live two_pos ?_ (D.polarised.both o z)
    convert add_mem all.1.cone all.2.cone using 1
    simp only [map_add]; module
  exact deep_of_inner (g := D.h i + D.e) h live one_pos (by simpa using live.cone) (D.polarised.one i o z fun c m => l (other c m))

theorem Deep.stable (h : D.Deep P) : omega D.d θ ∈ stable P :=
  let ⟨j, m, p⟩ := ((h 0 (zero_mem _)).and (eventually_gt_atTop 0)).exists; ⟨j, p, by simpa using m⟩

theorem cone_of_over (o : D.R.Over y x) {g : X.G} : g ∈ x.cone → D.R.rational.deg g ∈ y.cone := fun ⟨_, m, n⟩ => ⟨_, D.R.map_mem m, (o.mem _).not.2 n⟩

@[simp] theorem fst_deg (g : X.G) : D.fst (D.R.rational.deg g) = g := rfl

variable [X.Projective]

instance : AddGroup.FG (bundle D.d θ).G :=
  have := Projective.fg_group (X := X)
  have : AddGroup.FG (𝒦.Sites → ℤ) := Module.Finite.iff_addGroup_fg.1 inferInstance
  inferInstanceAs (AddGroup.FG ((X.G × (𝒦.Sites → ℤ)) × ℤ))

variable (D)

theorem exists_theta : ∃ θ : (bundle D.d 0).G, ∀ P : (bundle D.d 0).Point,
    (θ ∈ stable P → omega D.d 0 - inl D.d 0 D.e ∈ stable P ∧ omega D.d 0 ∈ Total.inner P (omega D.d 0 - inl D.d 0 D.e) ∧
      ¬ D.R.M.irr ≤ P.ideal.comap (const D.d 0) ∧ ∀ g, g ∈ Total.inner P θ) ∧
    ∀ y x i, D.Lies P y → D.R.Over y x → D.HasNonvanishingVariable P i → D.Deep P → θ ∈ stable P := by
  obtain ⟨g, ample, proper⟩ := D.polarised.proper
  let ω := omega D.d 0
  let ι := inl D.d 0
  obtain ⟨A, first⟩ := exists_step (ω - ι D.e) ω
  obtain ⟨B, second⟩ := exists_step (A • (ω - ι D.e) + ω) (ι (D.R.rational.deg g))
  obtain ⟨θ, last⟩ := exists_general (B • (A • (ω - ι D.e) + ω) + ι (D.R.rational.deg g))
  refine ⟨θ, fun P => ⟨fun s => ?_, fun y x i lies o live deep => ?_⟩⟩
  · obtain ⟨s, all⟩ := (last P).1 s
    obtain ⟨a, b⟩ := (first P).1.1 ((second P).1.1 s).1
    refine ⟨a, b, proper _ inferInstance Homog.out ?_ ?_, all⟩
    · obtain ⟨j, p, m⟩ := a
      obtain ⟨b, e, -, f, m, n⟩ := exists_coeff (P := P) (g := -(j • D.e)) (j := j) (by convert m using 1; simp only [map_neg, map_nsmul, ω, ι]; module)
      exact ⟨b, fun z => by simp [z] at e; omega, f, by rwa [neg_add_cancel, zero_add] at m, n⟩
    obtain ⟨j, p, m⟩ := s
    obtain ⟨b, -, -, f, m, n⟩ := exists_coeff (P := P) (g := j • D.R.rational.deg g - (j * B * A) • D.e) (j := j * B * (A + 1))
      (by convert m using 1; simp only [map_sub, map_nsmul, ω, ι]; module)
    generalize eq : j • D.R.rational.deg g - (j * B * A) • D.e + (j * B * (A + 1)) • D.e + ∑ i, b i • D.h i = γ at m
    have : D.fst γ = j • g + ∑ i, (b i * D.A + j * B) • 𝒦.L i := by
      simp only [← eq, Fintype.sum_bool, map_add, map_sub, map_nsmul, fst_deg, show ∀ i, D.fst (D.h i) = _ from D.h_fst, show D.fst D.e = _ from D.e_fst]
      module
    exact ⟨j, _, γ.2, p, f, by rw [← this]; exact m, n⟩
  have s₁ : ω - ι D.e ∈ stable P := by
    obtain ⟨j, p, m⟩ := D.polarised.off i o
    convert add_mem (stable_of_mem live.cone) (show ι (D.h i) ∈ stable P from ⟨j, p, map_nsmul ι .. ▸ lies.cone m⟩) using 1
    simp only [map_add, ω, ι]; module
  have s₂ := (first P).1.2 ⟨s₁, inner_of_stable deep.stable⟩
  obtain ⟨j, m, p⟩ := ((ample x 0).and (eventually_gt_atTop 0)).exists
  have s₃ := (second P).1.2 ⟨s₂, inner_of_stable ⟨j, p, by simpa only [zero_add, map_nsmul] using lies.cone (cone_of_over o m)⟩⟩
  obtain ⟨le, neg⟩ := (second P).2 s₃
  have negω := le ((first P).2 s₂).2
  refine (last P).2 s₃ fun γ => ?_
  obtain ⟨γ, l, rfl⟩ := exists_eq γ
  obtain ⟨a, b, rfl⟩ : ∃ a b : ℕ, l = a - b := ⟨l.toNat, (-l).toNat, by omega⟩
  obtain ⟨j, m⟩ := (ample x (D.fst γ)).exists
  obtain ⟨q, m'⟩ := (deep (γ - D.R.rational.deg (D.fst γ)) (AddSubgroup.mem_comap.2 (by rw [map_sub, fst_deg, sub_self]; exact zero_mem _))).exists
  convert add_mem (inner_of_stable (add_mem (stable_of_mem (add_mem (lies.cone (cone_of_over o m)) m')) (nsmul_mem deep.stable a)))
    (add_mem (nsmul_mem neg j) (nsmul_mem negω (q + b))) using 1
  simp only [map_add, map_sub, map_nsmul, ω, ι]; module

irreducible_def theta : D.R.M.G × ℤ := D.exists_theta.choose

abbrev W : Variety k := bundle D.d D.theta

abbrev ω : D.W.G := omega D.d D.theta

variable {D}

theorem stable_of_deep {P : (bundle D.d 0).Point} (h : D.Lies P y) (o : D.R.Over y x) (live : D.HasNonvanishingVariable P i) (deep : D.Deep P) : D.theta ∈ stable P := by
  rw [theta_def]; exact (D.exists_theta.choose_spec P).2 y x i h o live deep

theorem spec (P : D.W.Point) : D.ω - inl D.d _ D.e ∈ stable P ∧ D.ω ∈ Total.inner P (D.ω - inl D.d _ D.e) ∧
    ¬ D.R.M.irr ≤ P.ideal.comap (const D.d _) ∧ ∀ g, g ∈ Total.inner P D.theta := by
  have z := (stable P).zero_mem
  have := (D.exists_theta.choose_spec (change P 0 z)).1
  rw [← theta_def] at this
  obtain ⟨a, b, c, d⟩ := this ((stable_change z _).2 (self_stable P))
  exact ⟨(stable_change z ((0, 1) - (D.e, 0))).1 a, (inner_change z (0, 1) ((0, 1) - (D.e, 0))).1 b, fun l => c fun f m => (const_change z f).2 (l m),
    fun g => (inner_change z g _).1 (d g)⟩

variable (D)

theorem orbifold : Orbifold D.W D.theta where
  fg_zero := fg_zero D.R.fg_zero
  fg_group := inferInstance
  free := self_stable
  ample P g := let ⟨N, m, p, h⟩ := (spec P).2.2.2 g; ⟨m, m * N, p, by rwa [smul_add, add_comm, ← mul_smul] at h⟩
  irrelevant p m := Ideal.le_radical (mem_irr p m)

def proj : Map D.W D.R.M := ⟨const D.d D.theta, inl D.d D.theta, const_mem, by
  have : D.W.Homog (D.R.M.irr.map (const D.d D.theta)) := .of_mod <| D.W.O.homog_of_le fun _ h =>
    Ideal.map_le_iff_le_comap.2 <| le_of_forms fun s hs => h _ _ (const_mem s.mem) (Ideal.mem_map_of_mem _ hs)
  exact (zeros_eq_empty_iff (I := D.R.M.irr.map (const D.d D.theta))).1
    (Set.eq_empty_of_forall_notMem fun P m => (spec P).2.2.1 (Ideal.map_le_iff_le_comap.1 m))⟩

instance : D.proj.Linear := ⟨(const D.d D.theta).commutes⟩

variable {D}

theorem ideal_proj (P : D.W.Point) : (D.proj.pt P).ideal = P.ideal.comap (const D.d D.theta) := core_eq (I := P.ideal.comap (const D.d D.theta))

theorem lies (P : D.W.Point) : D.Lies P (D.proj.pt P) := fun a => (SetLike.ext_iff.1 (ideal_proj P) a).symm

theorem exists_hasNonvanishingVariable (P : D.W.Point) : ∃ i, D.HasNonvanishingVariable P i := by
  obtain ⟨j, p, m⟩ := (spec P).1
  obtain ⟨b, e, live, -⟩ := exists_coeff (P := P) (g := -(j • D.e)) (j := j) (by convert m using 1; simp only [map_neg, map_nsmul]; module)
  obtain h | h : b true ≠ 0 ∨ b false ≠ 0 := by omega
  all_goals exact ⟨_, live _ h⟩

theorem stable_proj_on_end {P : D.W.Point} (dead : ¬ D.HasNonvanishingVariable P !i) :
    D.h i ∈ stable (D.proj.pt P) ∧ ∃ N : ℕ, N • D.h i + (D.h i + D.e) ∈ stable (D.proj.pt P) := by
  have key {a c : ℕ} : a • (D.ω - inl D.d _ D.e) + c • D.ω ∈ stable P → a • D.h i + c • (D.h i + D.e) ∈ stable (D.proj.pt P) := fun ⟨j, p, m⟩ => by
    obtain ⟨b, e, live, f, m, n⟩ := exists_coeff (P := P) (g := -((j * a) • D.e)) (j := j * (a + c))
      (by convert m using 1; simp only [map_neg, map_nsmul]; module)
    have z := not_not.1 (mt (live !i) dead)
    refine ⟨j, p, f, ?_, (lies P f).not.1 n⟩
    convert m using 2
    cases i <;> simp only [Bool.not] at z <;> simp only [z, add_zero, zero_add] at e <;> simp only [Fintype.sum_bool, z, e] <;> module
  exact ⟨by simpa using key (a := 1) (c := 0) (by simpa using (spec P).1),
    (spec P).2.1.imp fun N h => by simpa only [one_smul] using key (a := N) (c := 1) (by rwa [one_smul])⟩

theorem stable_of_mem_Z {P : D.W.Point} (z : D.proj.pt P ∈ D.R.Z) (dead : ¬ D.HasNonvanishingVariable P !i) : D.h i + D.e ∈ stable (D.proj.pt P) :=
  let ⟨a, _, b⟩ := stable_proj_on_end dead; D.polarised.deep z a b

theorem live_not_of_mem_core {P : D.W.Point} {c : 𝒦.Sites} (z : D.proj.pt P ∈ D.R.Z) (m : x ∈ (𝒦.chart c.2).core) (o : D.R.Over y x) (l : y ≤ D.proj.pt P) :
    D.HasNonvanishingVariable P !c.1 := by_contra fun dead =>
  let ⟨j, p, f, d, n⟩ := stable_of_mem_Z z dead; D.polarised.base c o m ⟨j, p, f, d, fun h => n (l h)⟩

theorem live_of_mem_divisor {P : D.W.Point} {c : 𝒦.Sites} (m : D.proj.pt P ∈ D.R.D c) : D.HasNonvanishingVariable P c.1 := by_contra fun dead => by
  obtain ⟨j, p, h⟩ := (stable_proj_on_end (P := P) (i := !c.1) (by simpa)).1
  have : ∑ i, (Pi.single (!c.1) j : Bool → ℕ) i • D.h i ∈ (D.proj.pt P).cone := by
    rwa [Fintype.sum_eq_single (!c.1) fun i n => by rw [Pi.single_eq_of_ne n, zero_smul], Pi.single_eq_same]
  simpa [p.ne'] using D.polarised.own m this

theorem deep_of_over {P : D.W.Point} (o : D.R.Over (D.proj.pt P) x) (z : x ∈ C.Z) : D.Deep P :=
  let ⟨i, live⟩ := exists_hasNonvanishingVariable P; deep (lies P) o z live fun c m => live_not_of_mem_core (c := ⟨i, c⟩) (.inr ⟨x, z, o⟩) m o le_rfl

theorem omega_stable {P : D.W.Point} (z : D.proj.pt P ∈ D.R.Z) : D.ω ∈ stable P := by
  obtain ⟨c, m⟩ | ⟨x, z, o⟩ := id z; swap
  · exact (deep_of_over o z).stable
  have live := live_of_mem_divisor m
  by_cases l : D.HasNonvanishingVariable P !c.1
  · have all : D.HasNonvanishingVariable P false ∧ D.HasNonvanishingVariable P true := by obtain ⟨_ | _, _⟩ := c <;> exact ⟨‹_›, ‹_›⟩
    obtain ⟨b, n, h : ∑ i, b i • (D.h i + D.e) ∈ _⟩ := D.polarised.mixed m
    refine ⟨b false + b true, Nat.pos_of_ne_zero fun z => n (funext (Bool.forall_bool.2 (by simpa using z))), ?_⟩
    convert add_mem ((lies P).cone h) (add_mem (nsmul_mem all.1.cone (b false)) (nsmul_mem all.2.cone (b true))) using 1
    simp only [Fintype.sum_bool, map_add, map_nsmul]; module
  obtain ⟨j, p, h⟩ := stable_of_mem_Z z l
  refine ⟨j, p, ?_⟩
  convert add_mem ((lies P).cone h) (nsmul_mem live.cone j) using 1
  simp only [map_nsmul]; module

end Datum
end ArthurParameters.Cut
