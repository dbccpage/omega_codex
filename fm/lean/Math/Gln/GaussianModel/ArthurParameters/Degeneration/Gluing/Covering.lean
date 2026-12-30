import Gln.GaussianModel.ArthurParameters.Degeneration.ReesDegeneration.Defs
import Gln.GaussianModel.ArthurParameters.Degeneration.Stack.Restriction
import Gln.GaussianModel.ArthurParameters.Degeneration.Stack.Smooth

noncomputable section
namespace ArthurParameters.Cut.Glue
open RamanujanBound Variety Carrier
variable {k : Type} [Field k] {X : Variety k} {Γ : Type} [Group Γ] {C : X.Covering Γ} {T : Bool → Cone k} {𝒦 : Carrier C T} (R : 𝒦.Rees)

def all : R.M.Form := ∏ c, R.form c

def Off (y : R.M.Point) : Prop := ∀ c, R.t c ∉ y.ideal

def base [X.Integral] (y : R.M.Point) : X.Point := Classical.epsilon (R.Over y)

open Classical in
def sheet [X.Integral] (c : 𝒦.Sites) (y : R.M.Point) : Γ := if y ∈ R.D c then 1 else 𝒦.sheet c.2 (base R y)

instance (I : Ideal X.A) [X.Homog I] : R.M.Homog (I.map R.ring) := .of_mod <|
  R.M.O.homog_of_le fun _ h => Ideal.map_le_iff_le_comap.2 <| le_of_forms fun s hs => h _ _ (R.map_mem s.mem) (Ideal.mem_map_of_mem _ hs)

variable {R} {y y' : R.M.Point} {x x' : X.Point} {c : 𝒦.Sites}

theorem all_notMem : (all R).val ∉ y.ideal ↔ Off R y := by
  rw [all, Form.val_prod, y.isPrime.prod_mem_iff]; exact not_exists.trans (forall_congr' fun c => by simp)

theorem Off.prod_notMem (h : Off R y) (α : 𝒦.Sites → ℕ) : ∏ c, R.t c ^ α c ∉ y.ideal :=
  prod_mem (S := y.ideal.primeCompl) fun c _ => _root_.pow_mem (h c) _

theorem Off.mono (h : Off R y') (l : y ≤ y') : Off R y := fun c m => h c (l m)

theorem over_le (h : R.Over y x) (h' : R.Over y' x') (l : y ≤ y') : x ≤ x' := fun a m => (h'.mem a).1 (l ((h.mem a).2 m))

theorem exists_clear (h : R.Over y x) {g} {f : R.M.A} (d : f ∈ R.M.deg g) : ∃ (s : X.A) (a : X.Form) (α β : 𝒦.Sites → ℕ),
    R.ring s * ∏ c, R.t c ^ α c ∉ y.ideal ∧ (R.ring s * ∏ c, R.t c ^ α c) * f = R.ring a.val * ∏ c, R.t c ^ β c := by
  obtain ⟨s, m, n⟩ := x.exists_form
  obtain ⟨j, α, β, a, d, e⟩ := R.clear s d m
  exact ⟨s.val ^ j, ⟨_, a, d⟩, α, β, y.isPrime.mul_notMem (fun m => n (x.isPrime.mem_of_pow_mem j ((h.mem _).1 m))) (Off.prod_notMem h.off α),
    by rwa [map_pow]⟩

theorem exists_mem_map (h : R.Over y x) (h' : R.Over y' x') {f : R.M.A} (m : f ∈ y.ideal) : ∃ b ∉ y'.ideal, b * f ∈ x.ideal.map R.ring := by
  obtain ⟨s, p⟩ := R.M.O.exists_form_of_deg (x := y') (S := x.ideal.map R.ring) (T := y.ideal) (fun g f d m => by
    obtain ⟨s, a, α, β, n, e⟩ := exists_clear h' d
    exact ⟨_, n, Set.mem_of_eq_of_mem e (Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ ((h.mem _).1
      ((y.isPrime.mem_or_mem (e ▸ y.ideal.mul_mem_left _ m)).resolve_right (Off.prod_notMem h.off β)))))⟩) m
  exact ⟨_, p⟩

theorem le_of_over (h : R.Over y x) (h' : R.Over y' x') (l : x ≤ x') : y ≤ y' := fun _ m =>
  let ⟨_, n, e⟩ := exists_mem_map h h' m
  (y'.isPrime.mem_or_mem (Ideal.map_le_iff_le_comap.2 (fun a m => (h'.mem a).2 (l m)) e)).resolve_left n

theorem prod_mem_deg (α : 𝒦.Sites → ℕ) : ∏ c, R.t c ^ α c ∈ R.M.deg ((0, fun c => -α c) : 𝒦.Deg) := by
  refine (congrArg R.M.deg (?_ : ∑ c, α c • ((0, -Pi.single c 1) : 𝒦.Deg) = _)).le (SetLike.prod_pow_mem_graded R.M.deg _ _ _ fun c _ => R.t_mem c)
  refine Prod.ext (by simp [Prod.fst_sum]) (funext fun c => ?_)
  simp [Prod.snd_sum, Pi.single_apply]

theorem exists_fraction (h : R.Over y x) (f : R.M.A) :
    ∃ e p : MvPolynomial 𝒦.Sites X.A, e.eval₂ R.ring R.t ∉ y.ideal ∧ e.eval₂ R.ring R.t * f = p.eval₂ R.ring R.t := by
  have mono (s : X.A) (α : 𝒦.Sites → ℕ) : ∃ p : MvPolynomial 𝒦.Sites X.A, p.eval₂ R.ring R.t = R.ring s * ∏ c, R.t c ^ α c :=
    ⟨.C s * ∏ c, .X c ^ α c, by simp⟩
  refine R.M.O.induction (fun g f d => ?_) (fun f g ⟨a, p, n, e⟩ ⟨b, q, n', e'⟩ =>
    ⟨a * b, b * p + a * q, by simpa using y.isPrime.mul_notMem n n', by simp [← e, ← e']; ring⟩) f
  obtain ⟨s, a, α, β, n, e⟩ := exists_clear h d
  obtain ⟨⟨p, hp⟩, q, hq⟩ := And.intro (mono s α) (mono a.val β)
  exact ⟨p, q, hp ▸ n, by rwa [hp, hq]⟩

open MvPolynomial in
theorem coeff_mem (P : Ideal R.M.A) [h : P.IsPrime] [R.M.Homog P] (off : ∀ c, R.t c ∉ P) {p : MvPolynomial 𝒦.Sites X.A}
    (z : p.eval₂ R.ring R.t ∈ P) (α) : R.ring (p.coeff α) ∈ P := by
  by_cases ne : p.coeff α = 0
  · simp [ne]
  refine X.O.mem_of_proj_mem (S := P.comap R.ring) fun g => ?_
  by_cases ne' : X.O.proj g (p.coeff α) = 0
  · exact ne' ▸ zero_mem _
  have := R.M.O.mem_of_sum_mem (S := P) (t := p.support.sigma fun α => X.O.degrees (p.coeff α))
    (e := fun i => ((i.2, R.low i.2) + (0, fun c => -(i.1 c : ℤ)) : 𝒦.Deg)) (x := fun i => R.ring (X.O.proj i.2 (p.coeff i.1)) * ∏ c, R.t c ^ i.1 c)
    (fun ⟨α, g⟩ ⟨β, g'⟩ (e : (_ : 𝒦.Deg) = _) => by
      obtain rfl : g = g' := by simpa using congrArg Prod.fst e
      obtain rfl : α = β := Finsupp.ext fun c => by simpa using congrFun (congrArg Prod.snd e) c
      rfl)
    (fun i _ => R.M.mul_mem (R.map_mem (X.O.proj_mem ..)) (prod_mem_deg _) rfl)
    (by simpa only [Finset.sum_sigma, ← Finset.sum_mul, ← map_sum, X.O.sum_proj, eval₂_eq'] using! z) (i := ⟨α, g⟩)
    (Finset.mem_sigma.2 ⟨mem_support_iff.2 ne, X.O.mem_degrees.2 ne'⟩)
  exact (h.mem_or_mem this).resolve_right (prod_mem (S := P.primeCompl) fun c _ => _root_.pow_mem (off c) _)

theorem smoothAt_ring (h : R.Over y x) : SmoothAt y.ideal (R.ring : X.A →+* R.M.A) :=
  .of_poly R.t (exists_fraction h) fun _ z => MvPolynomial.ext _ _ fun α => R.injective (Eq.trans (coeff_mem ⊥ R.t_ne z α) (map_zero _).symm)

theorem comap_over (h : R.Over y x) : x.ideal = y.ideal.comap (R.ring : X.A →+* R.M.A) := Ideal.ext fun a => (h.mem a).symm

variable [X.Integral]

theorem base_eq (h : R.Over y x) : base R y = x :=
  Point.ext ((comap_over (Classical.epsilon_spec (p := R.Over y) ⟨x, h⟩)).trans (comap_over h).symm)

theorem sheet_of_mem (h : y ∈ R.D c) : sheet R c y = 1 := ite_eq_left h

theorem sheet_of_over (h : R.Over y x) : sheet R c y = 𝒦.sheet c.2 x := (ite_eq_right (h.off c)).trans (congrArg _ (base_eq h))

variable [G : Fact R.Good]

theorem Off.over (h : Off R y) : R.Over y (base R y) := Classical.epsilon_spec (G.out.down y h)

omit [X.Integral] in
theorem off_of_le (l : y ≤ y') (h : y' ∈ R.D c) (n : y ∉ R.D c) : Off R y := fun _ m => n (G.out.apart (l m) h ▸ m)

theorem zeros_eq : R.M.zeros (.span {(all R).val} * C.I.map R.ring) = R.Z := Set.ext fun y => by
  have e {x} (o : R.Over y x) : C.I.map R.ring ≤ y.ideal ↔ x ∈ C.Z := Ideal.map_le_iff_le_comap.trans (forall₂_congr fun a _ => o.mem a)
  have a : (all R).val ∈ y.ideal ↔ ∃ c, y ∈ R.D c := not_iff_not.1 (all_notMem.trans not_exists.symm)
  rw [zeros_mul, Set.mem_union, mem_zeros, Ideal.span_singleton_le_iff_mem, a]
  exact ⟨fun h => or_iff_not_imp_left.2 fun n => have o := Off.over (not_exists.1 n); ⟨_, (e o).1 (h.resolve_left n), o⟩,
    .imp_right fun ⟨_, z, o⟩ => (e o).2 z⟩

open Classical in
variable (R) in
def move (y y' : R.M.Point) : Γ := if h : ∃ c, y' ∈ R.D c then sheet R h.choose y else C.move (base R y) (base R y')

theorem move_of_mem (h : y' ∈ R.D c) : move R y y' = sheet R c y := by
  have e : ∃ c, y' ∈ R.D c := ⟨c, h⟩
  rw [move, dite_eq_left e, G.out.apart e.choose_spec h]

omit G in
theorem Off.move (h : Off R y') : move R y y' = C.move (base R y) (base R y') := dite_eq_right (not_exists.2 h)

omit G in
theorem Off.mem_Z (h : Off R y) (z : y ∈ R.Z) : base R y ∈ C.Z :=
  let ⟨_, m, o⟩ := z.resolve_left (not_exists.2 h); base_eq o ▸ m

theorem move_sheet {w : R.M.Point} (z : y ∈ R.Z) (l : y ≤ y') (l' : y' ≤ w) (h : w ∈ R.D c) : move R y y' * sheet R c y' = sheet R c y := by
  by_cases m : y' ∈ R.D c
  · rw [move_of_mem m, sheet_of_mem m, mul_one]
  have o' := off_of_le l' h m
  have o := o'.mono l
  have a := over_le o.over o'.over l
  obtain ⟨x, m, b⟩ := G.out.meets o'.over l' h
  have z := o.mem_Z z
  rw [o'.move, sheet_of_over o.over, sheet_of_over o'.over, ← 𝒦.move_sheet _ z (a.trans b) m, ← 𝒦.move_sheet _ (C.mem_Z_of_le z a) b m,
    ← mul_assoc, C.move_mul z a b]

variable (R)

def covering : R.M.Covering Γ where
  I := .span {(all R).val} * C.I.map R.ring
  move := move R
  move_mul {y y' w} z l l' := by
    rw [zeros_eq] at z
    by_cases! h : ∃ c, w ∈ R.D c
    · obtain ⟨c, h⟩ := h
      rw [move_of_mem h, move_of_mem h, move_sheet z l l' h]
    have o' := Off.mono h l'
    have o := o'.mono l
    rw [o'.move, Off.move h, Off.move h, C.move_mul (o.mem_Z z) (over_le o.over o'.over l) (over_le o'.over (Off.over h) l')]

theorem covering_Z : (covering R).Z = R.Z := zeros_eq

instance [C.Smooth] : (covering R).Smooth := ⟨fun _ z => ((covering_Z R).le z).elim (fun ⟨_, h⟩ => G.out.smooth h)
  fun ⟨x, z, o⟩ => (smoothAt_ring o).isSmoothAt R.ring.commutes (Covering.Smooth.out x z) (comap_over o)⟩

def edge : Ideal R.M.A := R.M.irr * Ideal.span {(all R).val}

instance : R.M.Homog (edge R) := by unfold edge; infer_instance

omit [X.Integral] G in
theorem edge_fg : Ideal.FG (edge R) := IsNoetherian.noetherian _

abbrev part : Variety k := R.M.withIrr (edge R) (edge_fg R)

instance : IsNoetherianRing (part R).A := inferInstanceAs (IsNoetherianRing R.M.A)

abbrev inclusion : Map (part R) R.M := R.M.openMap _ _ (Ideal.mul_le_inf.trans (inf_le_left.trans Ideal.le_radical))

omit [X.Integral] G in
theorem mem_inclusion {y : (part R).Point} {a : R.M.A} : a ∈ ((inclusion R).pt y).ideal ↔ a ∈ y.ideal := SetLike.ext_iff.1 (Stack.ideal_pt_open y) a

omit [X.Integral] G in
theorem off_inclusion (y : (part R).Point) : Off R ((inclusion R).pt y) := all_notMem.1 fun m =>
  y.relevant (le_trans (α := Ideal R.M.A) (Ideal.mul_le_inf.trans (inf_le_right.trans ((Ideal.span_singleton_le_iff_mem _).2 m))) fun _ => (mem_inclusion R).1)

omit [X.Integral] G in
variable {R} in
theorem Off.exists_pt (h : Off R y) : ∃ w, (inclusion R).pt w = y := Stack.exists_pt_open _ _ fun m =>
  (y.isPrime.mul_le.1 m).elim y.relevant fun m => all_notMem.2 h (m (Ideal.mem_span_singleton_self _))

instance [C.Smooth] : ((covering R).comap (inclusion R)).Smooth := ⟨fun y z => by
  have (q : Ideal R.M.A) (_ : q.IsPrime) (e : ((inclusion R).pt y).ideal = q) : Algebra.IsSmoothAt k q := by
    subst e; exact Covering.Smooth.out _ (((covering R).hom (inclusion R)).mem_Z.1 z)
  exact this _ y.isPrime (Stack.ideal_pt_open y)⟩

def down : Map (part R) X := ⟨(R.ring : X.A →+* R.M.A), R.rational.deg, R.map_mem, by
  refine (mul_comm R.M.irr _).trans_le ((zeros_subset_iff (I := X.irr.map R.ring)).1 fun y m => (Ideal.span_singleton_le_iff_mem _).2 ?_)
  by_contra n
  exact (base R y).relevant fun a h => ((all_notMem.1 n).over.mem a).1 (m (Ideal.mem_map_of_mem _ h))⟩

instance : (down R).Linear := ⟨R.ring.commutes⟩

theorem over_down (y : (part R).Point) : R.Over ((inclusion R).pt y) ((down R).pt y) := by
  have o := (off_inclusion R y).over
  convert o
  exact Point.ext_forms fun s => ((down R).mem_pt s.mem).trans (.trans (SetLike.ext_iff.1 (Stack.ideal_pt_open y) _).symm (o.mem _))

def toBase : ((covering R).comap (inclusion R)).Hom C where
  toMap := down R
  mem_Z {y} := by
    rw [((covering R).hom (inclusion R)).mem_Z, covering_Z]
    exact ⟨fun z => base_eq (over_down R y) ▸ (off_inclusion R y).mem_Z z, fun z => .inr ⟨_, z, over_down R y⟩⟩
  move_eq {y z} _ _ := (off_inclusion R z).move.trans (congrArg₂ _ (base_eq (over_down R y)) (base_eq (over_down R z)))

variable {R} in
theorem pull_over [X.Projective] [C.Smooth] {H : Type} [AddCommGroup H] [Module ℂ H] (ρ : Representation ℂ Γ H) (o : R.Over y x) (m : H) :
    ((covering R).hom (inclusion R)).pull ((covering R).gen ρ y m) = (toBase R).pull (C.gen ρ x m) := by
  obtain ⟨y, rfl⟩ := Off.exists_pt o.off
  refine (Stack.pull_open_gen y m).trans (Stack.pull_gen (toBase R) (Map.flatOn_of_stalks fun w _ => ?_) ((base_eq (over_down R y)).symm.trans (base_eq o)) (fun w a h => ?_) m).symm
  · have (q : Ideal R.M.A) (_ : q.IsPrime) (e : ((inclusion R).pt w).ideal = q) : SmoothAt q (R.ring : X.A →+* R.M.A) := by
      subst e; exact smoothAt_ring (over_down R w)
    exact (this _ w.isPrime (Stack.ideal_pt_open w)).flat
  obtain ⟨b, n, e⟩ := exists_mem_map o (over_down R w) ((mem_inclusion R).2 h)
  exact ⟨b, fun m => n ((mem_inclusion R).2 m), e⟩

end ArthurParameters.Cut.Glue
