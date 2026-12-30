import Gln.GaussianModel.ArthurParameters.Chow.Degree
import Gln.GaussianModel.ArthurParameters.BottSamelson.LefschetzFormula

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace ArthurParameters.Chow
open RamanujanBound Variety Set
open Function (Injective Surjective Bijective Exact)
open Filter Module
variable {k : Type} [Field k]

section
variable {X : Variety k} [X.Projective] {U V : X.Mod} {d : ℕ}

theorem euler_eq_of_finrank [Module.Finite X.A U] [Module.Finite X.A V] (e : ∀ g, finrank k (U.deg g) = finrank k (V.deg g)) : U.euler = V.euler := by
  funext g
  obtain ⟨h, pol⟩ := Projective.exists_polarises (X := X)
  have key (V : X.Mod) [Module.Finite X.A V] := (Mod.IsCoherentSupportedIn.of_finite (V := V) (subset_univ _)).1.exists_polynomial (fun x _ => x.dim_le) g h
  obtain ⟨⟨P, -, p⟩, Q, -, q⟩ := And.intro (key U) (key V)
  obtain rfl := Polynomial.eq_of_infinite_eval_eq P Q <| ((Nat.frequently_atTop_iff_infinite.1
    ((pol.eventually_good U g).and (pol.eventually_good V g)).frequently).image (Nat.cast_injective (R := ℚ)).injOn).mono <| by
    rintro _ ⟨n, ⟨a, b⟩, rfl⟩
    exact ((p n).symm.trans (by rw [natCast_zsmul, a.euler, b.euler, e])).trans (q n)
  simpa using (p 0).trans (q 0).symm

theorem on_of_euler (c : X.Coherent U) (o : V.IsCoherentSupportedIn (upTo d)) (e : U.euler = V.euler) : U.IsCoherentSupportedIn (upTo d) := ⟨c, fun x m => not_lt.1 fun lt => by
  obtain ⟨_, ⟨y, s, rfl⟩, top⟩ := BddAbove.exists_isGreatest_of_nonempty (S := Point.dim '' X.supp U) ⟨X.dim, forall_mem_image.2 fun x _ => x.dim_le⟩ ⟨_, x, m, rfl⟩
  obtain ⟨h, amp⟩ := X.exists_ample
  refine (c.fwdDiff_euler_pos (.replicate y.dim h) (by simp [amp]) (fun x m => by simpa using top ⟨x, m, rfl⟩) ⟨y, s, by simp⟩ 0).ne' ?_
  rw [e, o.1.fwdDiff_euler _ fun z a => by simpa using (Nat.lt_of_le_of_lt (o.2 a) lt).trans_le (top ⟨x, m, rfl⟩)]; rfl⟩

theorem degree_of_euler [IsAlgClosed k] (a : U.IsCoherentSupportedIn (upTo d)) (b : V.IsCoherentSupportedIn (upTo d)) (e : U.euler = V.euler) : degree (cycle X d U) = degree (cycle X d V) :=
  Sym.linear_ext fun l => by
    rw [degree_prod, degree_prod]
    obtain rfl | ne := eq_or_ne l.length d
    · rw [number_cycle l a, number_cycle l b, e]
    have {V : X.Mod} (o : V.IsCoherentSupportedIn (upTo d)) := number_eq_zero l (on_mono (cycle_on o) fun _ m q => ne (q.trans m.2))
    rw [this a, this b]

end

theorem finrank_split {M N : Type} [AddCommGroup M] [Module k M] [AddCommGroup N] [Module k N] (f : M →ₗ[k] N) (V : Submodule k M) [Module.Finite k V] :
    finrank k V = finrank k (V.map f) + finrank k ↥(V ⊓ f.ker) := by
  rw [← (f.domRestrict V).finrank_range_add_finrank_ker, LinearMap.range_domRestrict, LinearMap.ker_domRestrict, ← Submodule.finrank_map_subtype_eq,
    Submodule.map_comap_subtype]

variable {X : Variety k} {P : Type} [AddCommGroup P] [DecidableEq P] [IsAddTorsionFree P] (T : Word.Action P X) (I : Ideal X.A) (g : X.G) (n : P) (L : Set P)

def term : Module.End k X.A := T.stack.O.proj (g, n)

def without : Submodule k X.A := ⟨⟨⟨{a | a ∈ X.deg g ∧ a ∈ I ∧ ∀ m ∈ L, term T g m a = 0},
  by simp +contextual [add_mem]⟩, by simp⟩, by simp +contextual [Submodule.smul_of_tower_mem]⟩

theorem mem_without {a} : a ∈ without T I g L ↔ a ∈ X.deg g ∧ a ∈ I ∧ ∀ m ∈ L, term T g m a = 0 := .rfl

theorem term_mem (a) : term T g n a ∈ T.part (g, n) := T.stack.O.proj_mem (g, n) a

variable {T g} in
theorem term_of_ne {h a} (m : a ∈ X.deg h) (ne : h ≠ g) : term T g n a = 0 := by
  suffices term T g n a = term T g n (X.O.proj g a) by rwa [X.O.proj_of_ne m ne, map_zero] at this
  refine T.stack.O.induction (P := fun a : X.A => term T g n a = term T g n (X.O.proj g a)) (fun d (a : X.A) m => ?_) (fun _ _ p q => by simp only [map_add, p, q]) a
  dsimp only
  rw [X.O.proj_eq_ite (T.part_le d m)]
  split_ifs with e
  exacts [rfl, (T.stack.O.proj_of_ne (g := (g, n)) m fun q => e (congrArg Prod.fst q)).trans (map_zero _).symm]

section
variable [LinearOrder P] [IsOrderedAddMonoid P]

@[irreducible] def initial : Ideal X.A := .span {b | ∃ g n, ∃ a ∈ without T I g (Iio n), term T g n a = b}

instance homog_initial : T.stack.Homog (initial (X := X) T I) := by rw [initial]; exact T.stack.homog_span fun _ ⟨g, n, a, _, e⟩ => ⟨(g, n), e ▸ term_mem T g n a⟩
instance : X.Homog (initial T I) := @Word.Action.homog _ _ _ _ _ _ _ T _ (homog_initial T I)

variable {T I g n} in
theorem term_mem_initial {a} (m : a ∈ without T I g (Iio n)) : term T g n a ∈ initial T I := by rw [initial]; exact Ideal.subset_span ⟨g, n, a, m, rfl⟩

variable {T I g n} in
theorem mem_without_of_mem {a} (d : a ∈ T.part (g, n)) (m : a ∈ I) : a ∈ without T I g (Iio n) :=
  ⟨T.part_le _ d, m, fun j (l : j < n) => T.stack.O.proj_of_ne (h := (g, n)) (g := (g, j)) d fun e => l.ne' (congrArg Prod.snd e)⟩

variable {T I} in
theorem exists_of_mem_initial {b} (m : b ∈ initial T I) (g n) : term T g n b ∈ (without T I g (Iio n)).map (term T g n) := by
  rw [initial] at m
  induction m using Submodule.span_induction generalizing g n with
  | mem b m =>
    obtain ⟨h, j, a, m, rfl⟩ := m
    by_cases e : (h, j) = (g, n)
    · cases e; exact ⟨a, m, (T.stack.O.proj_of_mem (term_mem ..)).symm⟩
    · exact ⟨0, zero_mem _, (map_zero _).trans (T.stack.O.proj_of_ne (term_mem ..) e).symm⟩
  | zero => simp only [map_zero, zero_mem]
  | add _ _ _ _ p q => rw [map_add]; exact add_mem (p g n) (q g n)
  | smul c b _ p =>
    refine T.stack.O.induction (P := fun c : X.A => term T g n (c * b) ∈ _) (fun ⟨h, j⟩ (c : X.A) d => ?_) (fun _ _ p q => by simpa only [add_mul, map_add] using add_mem p q) c
    have mul (n a) : term T g n (c * a) = c * term T (g - h) (n - j) a := T.stack.O.proj_smul d (g, n) a
    obtain ⟨a, ⟨deg, m, z⟩, e⟩ := p (g - h) (n - j)
    exact ⟨c * a, ⟨X.mul_mem (T.part_le _ d) deg (add_sub_cancel ..), I.mul_mem_left c m, fun i l => by rw [mul, z _ (by simpa using l), mul_zero]⟩, by rw [mul, mul, e]⟩

theorem map_initial : (without T (initial T I) g (Iio n)).map (term T g n) = (without T I g (Iio n)).map (term T g n) :=
  le_antisymm (Submodule.map_le_iff_le_comap.2 fun _ m => exists_of_mem_initial m.2.1 g n) <| Submodule.map_le_iff_le_comap.2 fun a m =>
    ⟨term T g n a, mem_without_of_mem (term_mem ..) (term_mem_initial m), T.stack.O.proj_of_mem (term_mem ..)⟩

variable [X.Projective]

theorem euler_initial [X.Homog I] : (X.O.quot (initial T I)).euler = (X.O.quot I).euler := euler_eq_of_finrank fun g => by
  have : Module.Finite k (X.deg g) := .of_fg (X.fg_deg g)
  have finite (J L) : Module.Finite k (without T J g L) := Submodule.finiteDimensional_of_le (S₂ := X.deg g) fun _ => And.left
  obtain ⟨s, span⟩ := X.fg_deg g
  let W := {n | ∃ a ∈ X.deg g, term T g n a ≠ 0}
  have fin : W.Finite := (s.biUnion fun a => (T.stack.O.degrees a).image Prod.snd).finite_toSet.subset fun n ⟨a, m, ne⟩ => by
    obtain ⟨b, m, ne⟩ := not_subset.1 fun h => ne (Submodule.span_le (p := (term T g n).ker).2 h (span.ge m))
    exact Finset.mem_biUnion.2 ⟨b, m, Finset.mem_image.2 ⟨(g, n), T.stack.O.mem_degrees.2 ne, rfl⟩⟩
  have eq (t : Finset P) (up : ∀ i ∈ t, ∀ j ∈ W, i ≤ j → j ∈ t) : finrank k (without T (initial T I) g {n | n ∉ t}) = finrank k (without T I g {n | n ∉ t}) := by
    induction t using Finset.induction_on_min with
    | empty =>
      have top (J) : without T J g {n | n ∉ (∅ : Finset P)} = ⊥ := eq_bot_iff.2 fun a m => T.stack.O.mem_of_proj_mem (S := ⊥) fun ⟨h, n⟩ => by
        obtain rfl | ne := eq_or_ne g h
        exacts [m.2.2 n (by simp), term_of_ne n m.1 ne]
      rw [top, top]
    | insert n t lt ih =>
      have A (J) : without T J g {i | i ∉ insert n t} = without T J g (Iio n) := Submodule.ext fun a => and_congr_right fun m => and_congr_right fun _ =>
        ⟨fun z i l => z i (by grind), fun z i no => by_contra fun ne => ne (z i (not_le.1 fun l => no (up n (by simp) i ⟨a, m, ne⟩ l)))⟩
      have B (J) : without T J g {i | i ∉ insert n t} ⊓ (term T g n).ker = without T J g {i | i ∉ t} := by
        ext; simp only [Submodule.mem_inf, mem_without, LinearMap.mem_ker]; grind
      rw [finrank_split (term T g n), finrank_split (term T g n) (without T I g _), B, B, A, A, map_initial, ih fun i a j b l =>
        (Finset.mem_insert.1 (up i (by simp [a]) j b l)).resolve_left ((lt i a).trans_le l).ne']
  have quot (J) [X.Homog J] : finrank k (X.deg g) = finrank k ((X.O.quot J).deg g) + finrank k (without T J g {n | n ∉ fin.toFinset}) := by
    rw [finrank_split (J.mkQ.restrictScalars k), show X.deg g ⊓ (J.mkQ.restrictScalars k).ker = without T J g {n | n ∉ fin.toFinset} from
      Submodule.ext fun a => and_congr_right fun m =>
        (Submodule.Quotient.mk_eq_zero J).trans (and_iff_left fun n l => by_contra fun ne => l (fin.mem_toFinset.2 ⟨a, m, ne⟩)).symm]
  have := quot I; have := quot (initial T I); have := eq fin.toFinset (by simp +contextual)
  omega

theorem initial_on (x : X.Point) : (X.O.quot (initial T x.ideal)).IsCoherentSupportedIn (upTo x.dim) :=
  on_of_euler (Mod.IsCoherentSupportedIn.of_finite (subset_univ _)).1 (sheaf_on (x := x) isUpperSet_upTo (le_refl x.dim)) (euler_initial T _)

theorem degree_initial [IsAlgClosed k] (x : X.Point) : degree (cycle X x.dim (X.O.quot (initial T x.ideal))) = degree (.single x 1) := by
  rw [degree_of_euler (initial_on T x) (sheaf_on (x := x) isUpperSet_upTo (le_refl x.dim)) (euler_initial T _), cycle_sheaf rfl]

end

theorem exists_invariant [IsAlgClosed k] [X.Projective] (J : Ideal X.A) [h : T.stack.Homog J] {z} (o : z ∈ on (X.zeros J)) :
    ∃ z' ∈ on (X.zeros J ∩ range T.point), degree z' = degree z := on_mem (N := (on (X.zeros J ∩ range T.point)).map degree) degree o fun x le => by
  obtain ⟨_, _⟩ := exists_linearOrder P
  refine ⟨_, on_mono (cycle_on (initial_on T x)) fun y ⟨m, dim⟩ => ?_, degree_initial T x⟩
  have m : initial T x.ideal ≤ y.ideal := (supp_quot_ring (I := initial T x.ideal)).le m
  refine ⟨(@le_of_forms _ _ T.stack J _ h fun s a => ?_).trans m, .of (X := T.stack) y.ideal y.relevant, Point.eq_of_dim_le (core_le (X := T.stack)) ?_⟩
  · exact mem_of_eq_of_mem (s := (initial T x.ideal : Set X.A)) (T.stack.O.proj_of_mem s.mem).symm
      (term_mem_initial (g := s.deg.1) (n := s.deg.2) (mem_without_of_mem s.mem (le a)))
  · exact dim ▸ (initial_on T x).2 ((supp_quot_ring (I := initial T x.ideal)).ge ((@le_core _ _ T.stack _ _ (homog_initial T _)).2 m))

end ArthurParameters.Chow
