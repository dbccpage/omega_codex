import Gln.GaussianModel.Ramanujan.FormalSchemes.Completion.Main

noncomputable section
namespace ArthurParameters.Carrier.Flags
open TopologicalSpace Filter RamanujanBound Variety Formal Formal.Example
variable {k : Type} [Field k] [IsAlgClosed k] {X : Variety k} [X.Projective]

variable (X) in
structure Data where
  w : X.G ≃+ ℤ
  polarises : X.Polarises (w.symm 1)
  c : ℕ
  ι : Type
  s : ι → X.Form
  t : ι → Fin c → X.A
  mem (i j) : t i j ∈ X.deg (w.symm 1 + (s i).deg)
  q : Fin c → ℕ
  pos (j) : 0 < q j
  I : Ideal X.A
  [homog : X.Homog I]
  cover {x} : x ∈ X.zeros I → ∃ i, (s i).val ∉ x.ideal
  le_span {i x} : x ∈ X.zeros I → (s i).val ∉ x.ideal → I ≤ x.near (Ideal.span (.range fun j => t i j ^ q j))
  pow_mem {i x} (j) : x ∈ X.zeros I → (s i).val ∉ x.ideal → t i j ^ q j ∈ x.near I
  agree {i i' x} (j) : x ∈ X.zeros I → (s i).val ∉ x.ideal → (s i').val ∉ x.ideal →
    ((s i').val * t i j) ^ q j - ((s i).val * t i' j) ^ q j ∈ x.near (Ideal.span ((fun l => t i l ^ q l) '' Set.Iio j))
  dim_eq : X.dim = 2 + c
  dim_le : ∀ x ∈ X.zeros I, x.dim ≤ 2
  smooth : X.SmoothAlong I
  weakLef : X.WeakLefschetz₃ I

attribute [instance] Data.homog

namespace Data
variable (D : Data X) (p : ℕ)

omit [IsAlgClosed k] [X.Projective] in
theorem exists_pos (x : X.Point) (s : X.Form) : ∃ v : X.Form, v.val ∉ x.ideal ∧ ∃ n : ℕ, 0 < n ∧ D.w (s * v).deg = n := by
  obtain ⟨n, ⟨v, m, h⟩, pos⟩ := ((D.polarises.ample x (-s.deg)).and (eventually_gt_atTop 0)).exists
  exact ⟨⟨_, v, m⟩, h, n, pos, by simp⟩

omit [IsAlgClosed k] [X.Projective] in
theorem polarises_of_pos {g : X.G} (h : 0 < D.w g) : X.Polarises g := by
  convert D.polarises.nsmul (n := (D.w g).toNat) (by omega) using 1
  exact D.w.injective (by simp [h.le])

theorem eq_opens {s : X.Form} {U : Opens (Pt D.I)} (b : (rings D.I D.w).IsBasic (toSec ⊤ s.val) U) : U = opens D.I s :=
  SetLike.ext fun x => (b x).trans (by simp [value_eq_zero s.mem])

def IsChart (U : Opens (Pt D.I)) : Prop := ∃ s : X.Form, U = opens D.I s ∧ s.IsChart ∧ ∃ B : X.PBasis p X.dim, B.s.val ∣ s.val ∧ ∃ i, U ≤ opens D.I (D.s i)

open Classical in
def eqn (U : Opens (Pt D.I)) (j : Fin D.c) : Sec U :=
  if h : ∃ i, U ≤ opens D.I (D.s i) then (toSec U (D.t h.choose j) * (exists_inv D.w h.choose_spec).choose) ^ D.q j else 0

section
variable {D p} {U V : Opens (Pt D.I)} (h : D.IsChart p U)
include h
omit [IsAlgClosed k]

omit [X.Projective] in
theorem IsChart.eqn : ∃ i, U ≤ opens D.I (D.s i) ∧ ∃ v, (v ∈ piece D.w U (-D.w (D.s i).deg) ∧ toSec U (D.s i).val * v = 1) ∧
    ∀ j, D.eqn U j = (toSec U (D.t i j) * v) ^ D.q j :=
  let ⟨_, _, _, _, _, h⟩ := h; ⟨_, h.choose_spec, _, (exists_inv D.w h.choose_spec).choose_spec, fun _ => dite_eq_left h⟩

theorem IsChart.mem_of_near {K : Ideal (Sec U)} {a : X.A} (near : ∀ x ∈ U, a ∈ x.1.near (K.comap (toSec U))) : toSec U a ∈ K := by
  obtain ⟨s, rfl, c, -⟩ := h
  obtain ⟨m, e⟩ := exists_pow_mem (I := D.I) (N := 1) (J := D.I ⊔ X.core (Submodule.comap (LinearMap.toSpanSingleton X.A X.A a) (K.comap (toSec _))))
    (Ideal.le_radical c.mem_irr) (by simp) fun x m => (near x m).imp fun u h => ⟨h.1, Ideal.mem_sup_right ((mem_core u.mem).2 h.2)⟩
  obtain ⟨u, hu, v, hv, e⟩ := Submodule.mem_sup.1 e
  refine (K.unit_mul_mem_iff_mem (isUnit_toSec D.w (s := ⟨_, _, X.O.proj_mem (m • s.deg) v⟩) fun x n z => n (x.1.isPrime.mem_of_pow_mem m ?_))).1
    (by simpa using core_le (X.O.proj_mem_of_mem hv (m • s.deg)))
  rw [← X.O.proj_of_mem (X.pow_mem s.mem m), ← e, map_add]
  exact add_mem (x.2.1 (X.O.proj_mem_of_mem hu _)) z

omit h [X.Projective] in
theorem span_le {i v} (inv : toSec U (D.s i).val * v = 1) (e : ∀ j, D.eqn U j = (toSec U (D.t i j) * v) ^ D.q j) (S : Set (Fin D.c)) :
    Ideal.span ((fun j => D.t i j ^ D.q j) '' S) ≤ (Ideal.span (D.eqn U '' S)).comap (toSec U) :=
  Ideal.span_le.2 <| Set.forall_mem_image.2 fun j m => (Ideal.mul_unit_mem_iff_mem (Ideal.span _) ((IsUnit.of_mul_eq_one_right _ inv).pow (D.q j))).1
    (Ideal.subset_span ⟨j, m, by simp [e, mul_pow]⟩)

theorem IsChart.span_eq : Ideal.span (.range (D.eqn U)) = D.I.map (toSec U) := by
  obtain ⟨i, l, v, inv, e⟩ := h.eqn
  refine le_antisymm (Ideal.span_le.2 (Set.range_subset_iff.2 fun j => ?_)) (Ideal.map_le_iff_le_comap.2 fun a m => h.mem_of_near fun x hx =>
    Point.near_mono (by simpa using span_le inv.2 e .univ) (D.le_span x.2.1 (l hx) m))
  rw [e, mul_pow, ← map_pow]
  exact Ideal.mul_mem_right _ _ (h.mem_of_near fun x hx => Point.near_mono Ideal.le_comap_map (D.pow_mem j x.2.1 (l hx)))

theorem IsChart.agree (h' : D.IsChart p V) (l : U ≤ V) (j) : res l (D.eqn V j) - D.eqn U j ∈ Ideal.span (D.eqn U '' Set.Iio j) := by
  obtain ⟨⟨i, li, v, ⟨-, inv⟩, e⟩, i', li', v', ⟨-, inv'⟩, e'⟩ := And.intro h.eqn h'.eqn
  replace inv' := congrArg (res l) inv'
  rw [map_mul, map_one, res_toSec] at inv'
  have key {R : Type} [CommRing R] (f : X.A →+* R) {s s' : X.A} {v v' : R} (a : f s * v = 1) (b : f s' * v' = 1) (t t' : X.A) (q : ℕ) :
      f ((s' * t) ^ q - (s * t') ^ q) ∣ (f t' * v') ^ q - (f t * v) ^ q := ⟨-(v * v') ^ q, by
    simp only [map_sub, map_pow, map_mul]
    linear_combination (f t * v) ^ q * congr($b ^ q) - (f t' * v') ^ q * congr($a ^ q)⟩
  have m := h.mem_of_near fun x hx => Point.near_mono (span_le inv e (.Iio j)) (D.agree (i := i) (i' := i') j x.2.1 (li hx) (li' (l hx)))
  rw [e j, e' j, map_pow, map_mul, res_toSec]
  exact Ideal.mem_of_dvd _ (key (toSec U).toRingHom inv inv' (D.t i j) (D.t i' j) (D.q j)) m

end

variable [Fact p.Prime] [CharP k p] [X.Integral]

theorem exists_pBasis (x : Pt D.I) : ∃ B : X.PBasis p X.dim, x ∈ opens D.I B.s ∧ B.s.IsChart := by
  obtain ⟨d, B, h⟩ := x.1.exists_pBasis (p := p) (D.smooth.regular _ x.2.1)
  obtain rfl := B.eq_dim h.1
  exact ⟨B, h⟩

abbrev space : Space k p where
  toRings := rings D.I D.w
  d := X.dim
  r := 2
  c := D.c
  d_eq := D.dim_eq
  two_le := le_rfl
  connected := connected D.w D.weakLef
  IsChart := D.IsChart p
  weight := D.q
  weight_pos := D.pos
  t := D.eqn
  t_mem j h := by
    obtain ⟨i, -, v, ⟨m, -⟩, e⟩ := h.eqn
    simpa [e] using SetLike.pow_mem_graded (D.q j) (SetLike.mul_mem_graded (toSec_mem D.w (D.mem i j)) m)
  t_res l j a b := b.agree a l j
  exists_unit := by rintro _ ⟨s, rfl, c, -⟩; exact exists_units D.I D.w c 1
  noetherian := by rintro _ ⟨s, rfl, c, -⟩; exact (isCompletion D.I D.w c).noetherian
  complete h := by rw [h.span_eq]; obtain ⟨s, rfl, c, -⟩ := h; have := (isCompletion D.I D.w c).complete; rwa [← ideal₀_eq D.w c] at this
  exists_basis := by rintro _ ⟨s, rfl, c, B, h, -⟩; exact (exists_basis D.I D.w c B h).elim fun _ h => ⟨_, h⟩
  finiteType h := by rw [h.span_eq]; obtain ⟨s, rfl, c, -⟩ := h; exact finiteType D.w c
  exists_point φ h := by rw [h.span_eq]; obtain ⟨s, rfl, c, -⟩ := h; exact exists_point D.w c φ
  exists_basic := by
    rintro _ f ⟨s, rfl, c, B, h, i, l⟩ hf
    obtain ⟨-, a, -, -, b⟩ := exists_basic c hf 0
    exact ⟨_, ⟨_, rfl, c.mul a, B, h.mul_right _, i, fun x m => l ((b x).1 m).1⟩, b⟩
  exists_function := by
    rintro _ V x h ⟨s, rfl, c, -⟩ m
    obtain ⟨t, -, ht, l⟩ := exists_opens (V.2.eventually_mem m)
    obtain ⟨u, hu, unit⟩ := exists_units D.I D.w c (-D.w t.deg)
    exact ⟨u * toSec _ t.val, by simpa using SetLike.mul_mem_graded hu (toSec_mem D.w t.mem),
      by simp [value_ne_zero.2 ht, (unit.map (ev h)).ne_zero], fun y h n => l y (value_ne_zero.1 fun z => n (by simp [z]))⟩
  fraction l _ _ N h hf b hg := by
    obtain ⟨s, rfl, c, B, h, i, li⟩ := h
    obtain ⟨-, a, -, -, b'⟩ := exists_basic c hf 0
    rw [IsChart.span_eq ⟨_, SetLike.ext fun x => (b x).trans (b' x).symm, c.mul a, B, h.mul_right _, i, l.trans li⟩]
    exact basic_fraction c hf l b hg N
  kernel l _ _ N h hf b hg := by
    rw [h.span_eq]
    obtain ⟨s, rfl, c, B, h, i, li⟩ := h
    obtain ⟨-, a, -, -, b'⟩ := exists_basic c hf 0
    rw [IsChart.span_eq ⟨_, SetLike.ext fun x => (b x).trans (b' x).symm, c.mul a, B, h.mul_right _, i, l.trans li⟩]
    exact basic_kernel c hf l b hg
  ample {U x} m := by
    obtain ⟨i, hi⟩ := D.cover x.2.1
    obtain ⟨t, -, ht, l⟩ := exists_opens ((U ⊓ opens D.I (D.s i)).2.eventually_mem ⟨m, hi⟩)
    obtain ⟨B, hB, c⟩ := D.exists_pBasis p x
    obtain ⟨v, hv, n, pos, e⟩ := D.exists_pos x.1 (B.s * t)
    exact ⟨n, pos, _, regular_value D.w (B.s * t * v).mem e, opens D.I (B.s * t * v), by rw [opens_mul, opens_mul]; exact fun y h => (l y h.1.2).1,
      ⟨_, rfl, (c.mul t).mul v, B, (dvd_mul_right ..).mul_right _, i, by rw [opens_mul, opens_mul]; exact fun y h => (l y h.1.2).2⟩,
      x.1.isPrime.mul_notMem (x.1.isPrime.mul_notMem hB ht) hv, fun _ => value_ne_zero.symm⟩
  finite := by
    obtain ⟨e, n, s, hs, h⟩ := (D.polarises.ample.dim_lt_iff (isClosed_zeros D.I)).1 fun x z => Nat.lt_succ_of_le (D.dim_le x z)
    exact ⟨e, n.bot_lt, _, fun i => regular_value D.w (hs i) (by simp), fun m pos b =>
      integral D.polarises n.bot_lt hs (fun x => (h x.1 x.2.1).imp fun i => (value_eq_zero (hs i)).not.2) pos⟩
  proper := proper D.polarises

def model [IsDomain X.A] : (D.space p).GoodModel where
  X := X
  weight := D.w
  weight_injective := D.w.injective
  polarises := D.polarises_of_pos
  exists_pos := ⟨D.w.symm 1, by simp⟩
  ring := toSec ⊤
  ring_injective := (injective_iff_map_eq_zero _).2 fun a z => by
    obtain ⟨x⟩ := (connected D.w D.weakLef).toNonempty
    obtain ⟨s, hs, e⟩ := Mod.near_of_forall (N := X.O) (S := ⊥) (m := a) x.2.1 fun n => by
      simpa using algebraMap_mem_small.1 (mem_fil.1 (show toSec ⊤ a ∈ fil ⊤ n from z ▸ zero_mem _) x trivial)
    exact (mul_eq_zero.1 e).resolve_left fun z => hs (z ▸ zero_mem _)
  ring_mem := toSec_mem D.w
  pt := Subtype.val
  mem_pt s x := by simp [value_eq_zero s.mem]
  I := D.I
  isEmbedding := .subtypeVal
  range_pt := Subtype.range_coe_subtype
  map_ideal h := h.span_eq.symm
  fraction := by
    intro U t g f N h pos b hf
    rw [Space.ideal, h.span_eq]
    obtain ⟨s, rfl, c, -⟩ := h
    obtain ⟨m, a, ha, e⟩ := exists_fraction ((D.polarises_of_pos pos).mem_radical t.mem) (D.eq_opens b).ge hf N
    replace ha : a ∈ X.deg (g + m • t.deg) := by simpa using ha
    exact ⟨m, a, ha, mem_pow_of_fil c (sub_mem (SetLike.mul_mem_graded (SetLike.pow_mem_graded m (toSec_mem D.w t.mem)) hf)
      (by simpa [add_comm] using toSec_mem (U := opens D.I s) D.w ha)) e⟩
  kernel {U s a} N c pos b h := by
    obtain rfl := D.eq_opens b
    rw [Space.ideal, c.span_eq] at h
    exact exists_pow_mul_mem ((D.polarises_of_pos pos).mem_radical s.mem) (pow_le_fil h)
  smooth := D.smooth
  dim_eq := rfl
  weakLef := D.weakLef

end Data
end ArthurParameters.Carrier.Flags
