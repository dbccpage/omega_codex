import Gln.GaussianModel.ArthurParameters.Degeneration.ProjectiveBundle.Defs
import Gln.GaussianModel.Ramanujan.Variety.Dimension.Constructions

noncomputable section
namespace ArthurParameters.Cut.Datum
open RamanujanBound Variety Carrier Total Glue
variable {k : Type} [Field k] {X : Variety k} [X.Projective] {Γ : Type} [Group Γ] {C : X.Covering Γ} {T : Bool → Cone k} {𝒦 : Carrier C T}
  (D : Datum 𝒦)
set_option linter.unusedSectionVars false

def s (i : Bool) : D.R.M.A := (D.polarised.unit i).choose

theorem s_mem (i : Bool) : D.s i ∈ D.R.M.deg (D.h i) := (D.polarised.unit i).choose_spec.1

abbrev v (i : Bool) (l : Fin (D.n + 1)) : D.W.A := var D.d D.theta (i, l)

def eqn (l : Fin (D.n + 1)) : D.W.A := D.proj.ring (D.s false) * D.v false l - D.proj.ring (D.s true) * D.v true l

theorem term_mem (i : Bool) (l : Fin (D.n + 1)) : D.proj.ring (D.s i) * D.v i l ∈ D.W.deg (D.ω - D.proj.deg D.e) :=
  D.W.mul_mem (D.proj.map_mem (D.s_mem i)) (var_mem _) (by simp only [proj, d, map_add]; abel)

theorem eqn_mem (l : Fin (D.n + 1)) : D.eqn l ∈ D.W.deg (D.ω - D.proj.deg D.e) := sub_mem (D.term_mem _ _) (D.term_mem _ _)

structure Graph (P : D.W.Point) (y : D.R.M.Point) (S : Set (Fin (D.n + 1))) : Prop where
  lies (a : D.R.M.A) : D.proj.ring a ∈ P.ideal ↔ a ∈ y.ideal
  eqn (l) : D.eqn l ∈ P.ideal
  dead (l) : l ∉ S → D.v true l ∈ P.ideal
  free (p : MvPolynomial S D.R.M.A) : p.eval₂ D.proj.ring (D.v true ·.1) ∈ P.ideal → ∀ α, p.coeff α ∈ y.ideal

variable {D} {P : D.W.Point} {y : D.R.M.Point} {x : X.Point} {S : Set (Fin (D.n + 1))} {J : Ideal D.W.A}

theorem s_notMem {i : Bool} {c : 𝒦.Site i} (m : x ∈ (𝒦.chart c).core) (o : D.R.Over y x) : D.s i ∉ y.ideal :=
  (D.polarised.unit i).choose_spec.2 c y (.inr ⟨x, m, o⟩)

theorem mem_of_fst {S : AddSubgroup D.R.M.G} (h : ∀ c, (D.R.form c).deg ∈ S) {g : D.R.M.G} (z : D.fst g = 0) : g ∈ S := by
  have (g : 𝒦.Deg) (z : g.1 = 0) : g = ∑ c, -g.2 c • ((0, -Pi.single c 1) : 𝒦.Deg) :=
    Prod.ext (by simp [Prod.fst_sum, z]) (funext fun c => by simp [Prod.snd_sum, Pi.single_apply])
  exact Set.mem_of_eq_of_mem (this g z) (sum_mem (S := S) fun c _ => zsmul_mem (h c) _)

theorem reduce (eqn : ∀ l, D.eqn l ∈ J) (dead : ∀ l ∉ S, D.v true l ∈ J) (F : D.W.A) :
    ∃ (j : ℕ) (p : MvPolynomial S D.R.M.A), D.proj.ring (D.s false) ^ j * F - p.eval₂ D.proj.ring (D.v true ·.1) ∈ J := by
  simp only [← Ideal.Quotient.eq, map_mul, map_pow]
  let q := Ideal.Quotient.mk J
  let B (F : D.W.A) := ∃ (j : ℕ) (p : MvPolynomial S D.R.M.A), q (D.proj.ring (D.s false)) ^ j * q F = q (p.eval₂ D.proj.ring (D.v true ·.1))
  have one l : ∃ p : MvPolynomial S D.R.M.A, q (p.eval₂ D.proj.ring (D.v true ·.1)) = q (D.v true l) := by
    by_cases h : l ∈ S
    exacts [⟨.X ⟨l, h⟩, by simp⟩, ⟨0, by simp [q, Ideal.Quotient.eq_zero_iff_mem.2 (dead l h)]⟩]
  have var : ∀ s : D.Var, B (D.v s.1 s.2)
    | (true, l) => let ⟨p, e⟩ := one l; ⟨0, p, by simp [e]⟩
    | (false, l) => let ⟨p, e⟩ := one l; ⟨1, .C (D.s true) * p, by simpa [e] using Ideal.Quotient.eq.2 (eqn l)⟩
  have add (F G : D.W.A) : B F → B G → B (F + G) := fun ⟨i, p, a⟩ ⟨j, r, b⟩ =>
    ⟨i + j, .C (D.s false) ^ j * p + .C (D.s false) ^ i * r, by simp [← a, ← b]; ring⟩
  have mul (F G : D.W.A) : B F → B G → B (F * G) := fun ⟨i, p, a⟩ ⟨j, r, b⟩ => ⟨i + j, p * r, by simp [← a, ← b]; ring⟩
  have const a : B (D.proj.ring a) := ⟨0, .C a, by simp⟩
  exact MvPolynomial.induction_on (motive := B) F const add fun _ s h => mul _ _ h (var s)

theorem Graph.exists_mem (h : D.Graph P y S) (eqn : ∀ l, D.eqn l ∈ J) (dead : ∀ l ∉ S, D.v true l ∈ J) (base : ∀ a ∈ y.ideal, D.proj.ring a ∈ J)
    {F : D.W.A} (m : F ∈ P.ideal) : ∃ j : ℕ, D.proj.ring (D.s false) ^ j * F ∈ J := by
  obtain ⟨j, p, a, b⟩ := reduce (J := J ⊓ P.ideal) (S := S) (fun l => ⟨eqn l, h.eqn l⟩) (fun l n => ⟨dead l n, h.dead l n⟩) F
  exact ⟨j, (J.sub_mem_iff_left (sum_mem fun α _ => J.mul_mem_right _ (base _ (h.free p ((P.ideal.sub_mem_iff_right (P.ideal.mul_mem_left _ m)).1 b) α)))).1 a⟩

theorem Graph.var_notMem_ideal_of_graph (h : D.Graph P y S) {l} (m : l ∈ S) : D.v true l ∉ P.ideal := fun z =>
  y.ideal.one_notMem (by simpa using h.free (.X ⟨l, m⟩) (by simpa) (.single ⟨l, m⟩ 1))

theorem exists_graph {c : 𝒦.Site false} (m : x ∈ (𝒦.chart c).core) (o : D.R.Over y x) (last : Fin.last _ ∈ S) : ∃ P, D.Graph P y S := by
  classical
  let K := y.ideal.ResidueField
  let κ := algebraMap D.R.M.A K
  have ker a : κ a = 0 ↔ a ∈ y.ideal := Ideal.algebraMap_residueField_eq_zero
  have ne := (ker _).not.2 (s_notMem m o)
  let u (s : D.Var) : MvPolynomial S K := .C (bif s.1 then 1 else κ (D.s true) / κ (D.s false)) * if h : s.2 ∈ S then .X ⟨_, h⟩ else 0
  obtain ⟨ev, e₁, e₂⟩ : ∃ ev : (bundle D.d 0).A →+* MvPolynomial S K, (∀ a, ev (const D.d 0 a) = .C (κ a)) ∧ ∀ s, ev (var D.d 0 s) = u s :=
    ⟨MvPolynomial.eval₂Hom (MvPolynomial.C.comp κ) u, MvPolynomial.eval₂Hom_C _ _, MvPolynomial.eval₂Hom_X' _ _⟩
  have := RingHom.ker_isPrime ev
  let P : (bundle D.d 0).Point := .of (RingHom.ker ev) fun l => (RingHom.ker ev).one_notMem (l (mem_irr
    one_pos ((congrArg (total D.d).deg (one_nsmul (0 : D.R.M.G × ℤ))).ge (total D.d).one_mem)))
  have mem {g a} (h : a ∈ (bundle D.d 0).deg g) : a ∈ P.ideal ↔ ev a = 0 := mem_core h
  have lies : D.Lies P y := fun a => ⟨fun h => by simpa [e₁, ker] using show ev _ = 0 from core_le h,
    fun h => le_of_forms (J := P.ideal.comap (const D.d 0)) (fun s h => (mem (const_mem s.mem)).2 (by simpa [e₁, ker])) h⟩
  have live : D.HasNonvanishingVariable P true := ⟨Fin.last _, by simp [mem (var_mem _), e₂, u, last]⟩
  have deep := deep lies o (𝒦.core_subset c m) live fun d m => ⟨Fin.last _, by simp [mem (var_mem _), e₂, u, last, ne, ker, s_notMem m o]⟩
  refine ⟨change P _ (stable_of_deep lies o live deep), lies, fun l => (mem (D.eqn_mem l)).2 ?_, fun l n => (mem (var_mem _)).2 (by simp [e₂, u, n]),
    fun p h α => (ker _).1 ?_⟩
  · change ev (const D.d 0 _ * var D.d 0 _ - const D.d 0 _ * var D.d 0 _) = 0
    simp only [map_sub, map_mul, e₁, e₂, u, ← mul_assoc]
    simp only [← map_mul, Bool.cond_true, Bool.cond_false, mul_div_cancel₀ _ ne, mul_one, sub_self]
  have : ev.comp (MvPolynomial.eval₂Hom (const D.d 0 : D.R.M.A →+* _) fun l : S => var D.d 0 (true, l)) = MvPolynomial.map κ :=
    MvPolynomial.ringHom_ext (by simp [e₁]) (by simp +contextual [e₂, u])
  have z : p.map κ = 0 := (RingHom.congr_fun this p).symm.trans (core_le h)
  rw [← MvPolynomial.coeff_map, z]; rfl

theorem off_of_eqn (h : ∀ l, D.eqn l ∈ P.ideal) : Off D.R (D.proj.pt P) := fun c m => by
  obtain ⟨l, n⟩ := live_of_mem_divisor (c := c) m
  have a := P.isPrime.mul_notMem ((lies P _).not.2 ((D.polarised.unit c.1).choose_spec.2 c.2 _ (.inl m))) n
  have b : D.proj.ring (D.s !c.1) ∈ P.ideal := (lies P _).2 <| by_contra fun n => by
    have : ∑ i, (Pi.single (!c.1) 1 : Bool → ℕ) i • D.h i ∈ (D.proj.pt P).cone := by
      rw [Fintype.sum_eq_single (!c.1) fun i n => by rw [Pi.single_eq_of_ne n, zero_smul], Pi.single_eq_same, one_smul]
      exact ⟨_, D.s_mem _, n⟩
    simpa using D.polarised.own m this
  obtain ⟨_ | _, c⟩ := c
  exacts [a ((P.ideal.sub_mem_iff_left (P.ideal.mul_mem_right _ b)).1 (h l)), a ((P.ideal.sub_mem_iff_right (P.ideal.mul_mem_right _ b)).1 (h l))]

variable (D) in
structure Target where
  c : 𝒦.Site false
  x : X.Point
  mem : x ∈ (𝒦.chart c).core
  y : D.R.M.Point
  above : D.R.Over y x
  z : D.W.Point
  graph : D.Graph z y .univ

namespace Target
variable [X.Integral] (N : D.Target)

abbrev V : Variety k := D.W.cut N.z.ideal

abbrev i : Map N.V D.W := D.W.cutMap N.z.ideal

variable {N} (w : N.V.Point)

theorem mem_pt {w : N.V.Point} {a : D.W.A} : a ∈ (N.i.pt w).ideal ↔ N.i.ring a ∈ w.ideal := SetLike.ext_iff.1 (ideal_pt_cut _ _ w) a

theorem mem_proj {w : N.V.Point} {a : D.R.M.A} : a ∈ (D.proj.pt (N.i.pt w)).ideal ↔ N.i.ring (D.proj.ring a) ∈ w.ideal := (lies _ a).symm.trans mem_pt

theorem ring_eq_zero {a : D.W.A} (h : a ∈ N.z.ideal) : N.i.ring a = 0 := Ideal.Quotient.eq_zero_iff_mem.2 h

theorem le_pt : N.z ≤ N.i.pt w := fun _ h => mem_pt.2 (ring_eq_zero h ▸ zero_mem _)

theorem off : Off D.R (D.proj.pt (N.i.pt w)) := off_of_eqn fun l => le_pt w (N.graph.eqn l)

variable (N) in
def toPart : Map N.V (part D.R) := (D.proj.comp N.i).toWithIrr _ _ <| zeros_eq_empty_iff.1 <| Set.eq_empty_of_forall_notMem fun w m => by
  have := (D.proj.comp N.i).le_pt.2 m
  rw [Map.pt_comp] at this
  exact ((Point.isPrime _).mul_le.1 this).elim (Point.relevant _) fun m => all_notMem.2 (off w) (m (Ideal.mem_span_singleton_self _))

variable (N) in
def toX : Map N.V X := (down D.R).comp N.toPart

theorem over_pt : D.R.Over (D.proj.pt (N.i.pt w)) (N.toX.pt w) := by
  have o := (off w).over
  convert o
  exact Point.ext_forms fun s => (N.toX.mem_pt s.mem).trans (mem_proj.symm.trans (o.mem _))

theorem le_toX : N.x ≤ N.toX.pt w := over_le N.above (over_pt w) fun a m => (lies _ a).1 (le_pt w ((N.graph.lies a).2 m))

theorem mem_core : N.toX.pt w ∈ (𝒦.chart N.c).core := D.good.closed ⟨_, N.c⟩ (le_toX w) N.mem

theorem unit (j : ℕ) : N.i.ring (D.proj.ring (D.s false) ^ j) ∉ w.ideal := fun m =>
  s_notMem (mem_core w) (over_pt w) (mem_proj.2 (w.isPrime.mem_of_pow_mem j (map_pow N.i.ring .. ▸ m)))

theorem exists_ring_var_notMem_ideal : ∃ l, N.i.ring (D.v true l) ∉ w.ideal :=
  (live_not_of_mem_core (c := ⟨_, N.c⟩) (.inr ⟨_, 𝒦.core_subset _ (mem_core w), over_pt w⟩) (mem_core w) (over_pt w) le_rfl).imp fun _ => mem_pt.not.1

theorem exists_sub (o : D.R.Over (D.proj.pt P) x) (g : D.W.G) : ∃ b ∈ P.cone, g + b ∈ P.cone := by
  let U : AddSubgroup D.W.G := ⟨⟨⟨{g | ∃ b ∈ P.cone, g + b ∈ P.cone}, fun ⟨a, p, q⟩ ⟨b, p', q'⟩ => ⟨_, add_mem p p', add_add_add_comm _ a _ b ▸ add_mem q q'⟩⟩,
    0, zero_mem _, by simp⟩, fun ⟨b, p, q⟩ => ⟨_, q, by rwa [neg_add_cancel_left]⟩⟩
  have cone {g} (h : g ∈ P.cone) : g ∈ U := ⟨0, zero_mem _, by rwa [add_zero]⟩
  obtain ⟨h, ample⟩ := X.exists_ample
  have base (g) : inl D.d D.theta g ∈ U := by
    obtain ⟨j, a, b⟩ := ((ample x (D.fst g)).and (ample x 0)).exists
    have := mem_of_fst (S := U.comap (inl D.d D.theta)) (g := g - D.R.rational.deg (D.fst g))
      (fun c => cone ((lies P).cone ⟨_, D.R.t_mem c, o.off c⟩)) (by rw [map_sub, fst_deg, sub_self])
    convert add_mem (AddSubgroup.mem_comap.1 this) (sub_mem (cone ((lies P).cone (cone_of_over o a))) (cone ((lies P).cone (cone_of_over o b)))) using 1
    simp only [map_add, map_sub, map_zero]; abel
  obtain ⟨g, j, rfl⟩ := exists_eq g
  obtain ⟨i, live⟩ := exists_hasNonvanishingVariable P
  exact U.add_mem (base g) (zsmul_mem (by simpa only [sub_add_cancel] using add_mem (cone live.cone) (base (D.h i + D.e))) j)

instance : Algebra.FiniteType k N.V.A := inferInstanceAs (Algebra.FiniteType k (D.W.A ⧸ N.z.ideal))

instance : N.V.Projective where
  noetherian := inferInstance
  finiteType := inferInstance
  fg_zero := D.orbifold.fg_zero.map _
  fg_group := D.orbifold.fg_group
  exists_polarises := ⟨D.theta, fun w g => (eventually_mem (X := D.W) (self_stable (N.i.pt w)) (spec _).2.2.2 (exists_sub (over_pt w)) g).mono fun _ => N.i.mem_cone,
    fun p ⟨_, m, e⟩ => e ▸ Ideal.le_radical (Ideal.mem_map_of_mem _ (mem_irr p m))⟩

variable (N) in
def toCut : Map N.V (X.cut N.x.ideal) := N.toX.toCut _ fun a m => ring_eq_zero ((N.graph.lies _).2 ((N.above.mem a).2 m))

instance : N.toX.Linear := ⟨fun c => (congrArg (D.proj.comp N.i).ring (D.R.ring.commutes c)).trans (Map.Linear.commutes c)⟩

instance : N.toCut.Linear := ⟨Map.Linear.commutes (f := N.toX)⟩

theorem smoothAt : SmoothAt w.ideal N.toCut.ring := by
  have l₁ : N.x.ideal ≤ N.y.ideal.comap (D.R.ring : X.A →+* D.R.M.A) := (comap_over N.above).le
  have l₂ : N.y.ideal ≤ N.z.ideal.comap D.proj.ring := fun a => (N.graph.lies a).2
  let q : Ideal (D.W.A ⧸ N.z.ideal) := w.ideal
  have : q.IsPrime := w.isPrime
  have a := SmoothAt.of_quot (q := q) l₂ _ (fun F => let ⟨j, p, h⟩ := reduce N.graph.eqn N.graph.dead F
    ⟨.C (D.s false) ^ j, p, by rw [MvPolynomial.eval₂_pow, MvPolynomial.eval₂_C]; exact ⟨unit w j, h⟩⟩) N.graph.free
  have b := SmoothAt.of_quot (q := q.comap (Ideal.quotientMap _ _ l₂)) l₁ D.R.t (fun f => let ⟨e, p, n, h⟩ := exists_fraction (over_pt w) f
    ⟨e, p, mem_proj.not.1 n, by simp [h]⟩) fun p m α => (N.above.mem _).1 (coeff_mem _ N.above.off m α)
  have e : (Ideal.quotientMap _ _ l₂).comp (Ideal.quotientMap _ _ l₁) = N.toCut.ring := Ideal.Quotient.ringHom_ext rfl
  exact e ▸ a.comp b rfl

theorem smooth (h : (X.cut N.x.ideal).SmoothAlong ⊥) : N.V.SmoothAlong ⊥ := fun w _ =>
  N.toCut.isSmoothAt (smoothAt w).smooth (h _ (bot_le (α := Ideal _)))

end Target
end ArthurParameters.Cut.Datum
