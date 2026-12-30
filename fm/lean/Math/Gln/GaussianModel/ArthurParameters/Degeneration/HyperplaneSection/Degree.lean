import Gln.GaussianModel.ArthurParameters.Degeneration.ProjectiveBundle.CoveringClass
import Gln.GaussianModel.ArthurParameters.Degeneration.HyperplaneSection.DetectingSubvariety
import Gln.GaussianModel.Ramanujan.Cycles.Degree.Points

noncomputable section
namespace ArthurParameters.Cut
open RamanujanBound Variety Carrier Total Glue Covering
open Test (twist)
variable {k : Type} [Field k] {X Y W : Variety k} {Γ H : Type} [Group Γ] [AddCommGroup H] [Module ℂ H] {C : X.Covering Γ} {ρ : Representation ℂ Γ H}
set_option linter.unusedSectionVars false

theorem Hyper.exists_hom {D : Y.Covering Γ} {E : W.Covering Γ} (f : D.Hom C) (F : E.Hom C) (g : Map W Y) (e : f.toMap.comp g = F.toMap) :
    ∃ g' : E.Hom D, g'.toMap = g ∧ f.comp g' = F :=
  have pt w : F.pt w = f.pt (g.pt w) := by rw [← Map.pt_comp, e]
  ⟨⟨g, fun {w} => by rw [F.mem_Z, f.mem_Z, pt], fun {w w'} z l => by
    rw [F.move_eq z l, pt, pt, f.move_eq (f.mem_Z.2 (pt w ▸ F.mem_Z.1 z)) (g.pt_mono l)]⟩, rfl, Covering.Hom.ext congr(($e).ring) congr(($e).deg)⟩

theorem Hyper.twist_sub_gen [X.Projective] {x y : X.Point} (z : x ∈ C.Z) (l : x ≤ y) (s : X.Form) (n : s.val ∉ x.ideal) (h : s.val ∈ y.ideal)
    (ge : ∀ w : X.Point, ∀ a ∈ y.ideal, ∃ b ∉ w.ideal, ∃ c, s.val * c - b * a ∈ x.ideal) (m : H) :
    twist s.deg (C.gen ρ x m) - C.gen ρ x m = twist s.deg (C.gen ρ y (ρ (C.move x y)⁻¹ m)) := by
  have d := mem_dom_spread (ρ := ρ) z m
  have d' := isUpperSet_dom l d
  let u : Mod.coker (x.sheaf.mul s) ⟶ y.sheaf.twist s.deg := ⟨Submodule.liftQ _ (Submodule.factor (Point.le_def.1 l)) (by
    rintro _ ⟨⟨a⟩, rfl⟩; exact (Submodule.Quotient.mk_eq_zero _).2 (y.ideal.mul_mem_right a h)), by rintro g _ ⟨_, ⟨a, m, rfl⟩, rfl⟩; exact ⟨a, m, rfl⟩⟩
  have inj : X.InjOn .univ u.hom := injOn_iff.2 <| by
    rintro w - ⟨⟨a⟩⟩ z
    obtain ⟨b, n, c, e⟩ := ge w a ((Submodule.Quotient.mk_eq_zero _).1 z)
    exact ⟨b, n, (Submodule.Quotient.mk_eq_zero _).2 ⟨Submodule.Quotient.mk c, (Submodule.Quotient.eq _).2 e⟩⟩
  have surj : X.SurjOn .univ u.hom := .of_surjective (by rintro ⟨a⟩; exact ⟨Submodule.Quotient.mk (Submodule.Quotient.mk a), rfl⟩)
  have reg : X.InjOn .univ (x.sheaf.mul s).hom := .of_injective <| (injective_iff_map_eq_zero _).2 <| by
    rintro ⟨a⟩ z; exact (Submodule.Quotient.mk_eq_zero _).2 ((x.isPrime.mem_or_mem ((Submodule.Quotient.mk_eq_zero _).1 z)).resolve_left n)
  rw [gen_eq_of z, Test.twist_sub_of (x.over.on_dom d), of_null (Tor.null_of_disjoint (V := Mod.ker _) (injOn_iff_disjoint.1 reg)), sub_zero,
    (isAdditive_of ..).of_isoOn (((x.over.on_dom d).twist _).quot _) u fun w m => ⟨inj w m, surj w m⟩, ← Test.twist_of (y.over.on_dom d'), of_sheaf d']
  rfl

namespace Datum
variable [X.Projective] [X.Integral] [C.Smooth] {T : Bool → Cone k} {𝒦 : Carrier C T} {D : Datum 𝒦}

theorem Graph.le {P Q : D.W.Point} {y y' : D.R.M.Point} {S S'} (h : D.Graph P y S) (h' : D.Graph Q y' S') (l : y ≤ y') (s : S' ⊆ S)
    (n : D.s false ∉ y'.ideal) : P ≤ Q := fun _ m =>
  let ⟨j, e⟩ := h.exists_mem h'.eqn (fun l n => h'.dead l fun m => n (s m)) (fun a m => (h'.lies a).2 (l m)) m
  (Q.isPrime.mem_or_mem e).resolve_left fun m => n ((h'.lies _).1 (Q.isPrime.mem_of_pow_mem j m))

namespace Target
variable (N : D.Target)

abbrev cover : N.V.Covering Γ := D.cover.comap N.i

abbrev hom : N.cover.Hom D.cover := D.cover.hom N.i

variable {N}

theorem mem_Z (w : N.V.Point) : w ∈ N.cover.Z := N.hom.mem_Z.2 (Datum.mem_Z.2 (.inr ⟨_, 𝒦.core_subset _ (mem_core w), over_pt w⟩))

theorem isMax_of_graph {w : N.V.Point} {y x} (o : D.R.Over y x) (max : IsMax x) (h : D.Graph (N.i.pt w) y {l | D.n ≤ l.1}) : IsMax w := fun w' l => by
  rw [← pt_cut_le] at l ⊢
  let q := Ideal.Quotient.mk (N.i.pt w).ideal
  have one (s : D.Var) : ∃ a, q (D.proj.ring (D.s false)) * q (var D.d D.theta s) = q (D.proj.ring a) * q (D.v true (.last _)) := by
    obtain ⟨i, l⟩ := s
    obtain ⟨a, e⟩ : ∃ a, q (D.proj.ring (D.s false)) * q (D.v i l) = q (D.proj.ring a) * q (D.v true l) := by
      cases i; exacts [⟨_, Ideal.Quotient.eq.2 (h.eqn l)⟩, ⟨_, rfl⟩]
    obtain rfl | n := eq_or_ne l (.last _)
    exacts [⟨a, e⟩, ⟨0, e.trans (by simp [q, Ideal.Quotient.eq_zero_iff_mem.2 (h.dead l (Fin.val_lt_last n).not_ge)])⟩]
  choose a e using one
  refine Point.le_def.2 (le_of_forms fun F m => ?_)
  obtain ⟨g, j, d⟩ := exists_eq F.deg
  obtain ⟨b, z⟩ := deg_le (V := ((LinearMap.mulRight k (q (D.v true (.last _)) ^ j.toNat) ∘ₗ ((Ideal.Quotient.mkₐ k _).comp (const D.d D.theta)).toLinearMap).range).comap
    (LinearMap.mulLeft k (q (D.proj.ring (D.s false)) ^ j.toNat) ∘ₗ (Ideal.Quotient.mkₐ k _).toLinearMap)) (fun α s b _ => ⟨b * ∏ s, a s ^ α s, by
      change q (D.proj.ring (b * ∏ s, a s ^ α s)) * q (D.v true (.last _)) ^ j.toNat =
        q (D.proj.ring (D.s false)) ^ j.toNat * q (D.proj.ring b * ∏ s, var D.d D.theta s ^ α s)
      simp only [← s, Int.toNat_natCast, map_mul, map_prod, map_pow, ← Finset.prod_pow_eq_pow_sum]
      rw [mul_assoc, mul_left_comm _ (q _), ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
      simp only [← mul_pow, e]⟩) (d ▸ F.mem)
  replace z : D.proj.ring b * D.v true (.last _) ^ j.toNat - D.proj.ring (D.s false) ^ j.toNat * F.val ∈ (N.i.pt w).ideal := Ideal.Quotient.eq.1 z
  obtain ⟨i, n⟩ := exists_ring_var_notMem_ideal w'
  obtain rfl : i = .last _ := by_contra fun ne => n (mem_pt.1 (l (h.dead i (Fin.val_lt_last ne).not_ge)))
  have hb := (lies _ b).1 (((Point.isPrime _).mem_or_mem ((Submodule.sub_mem_iff_left _ (Ideal.mul_mem_left _ _ m)).1 (l z))).resolve_right
    fun m => n (mem_pt.1 ((Point.isPrime _).mem_of_pow_mem _ m)))
  have le := le_of_over (over_pt w') o (max (over_le o (over_pt w') fun a m => (lies _ a).1 (l ((h.lies a).2 m))))
  exact ((Point.isPrime _).mem_or_mem ((Submodule.sub_mem_iff_right _ (Ideal.mul_mem_right _ _ ((h.lies b).2 (le hb)))).1 z)).resolve_left (mem_pt.not.2 (unit w _))

variable (N) in
theorem exists_hom : ∃ g : N.cover.Hom (C.comap (X.cutMap N.x.ideal)), g.toMap = N.toCut ∧ ∀ [(C.comap (X.cutMap N.x.ideal)).Smooth] (Ξ) (ξ : C.Test ρ),
    ((covering D.R).hom (inclusion D.R)).pull Ξ = (toBase D.R).pull ξ → N.hom.pull (D.hom.pull Ξ) = g.pull ((C.hom (X.cutMap N.x.ideal)).pull ξ) := by
  obtain ⟨f, p, q⟩ := Hyper.exists_hom ((covering D.R).hom (inclusion D.R)) (D.hom.comp N.hom) N.toPart rfl
  obtain ⟨g, p', q'⟩ := Hyper.exists_hom (C.hom (X.cutMap N.x.ideal)) ((toBase D.R).comp f) N.toCut
    ((Map.cutMap_toCut ..).trans (congrArg (down D.R).comp p.symm))
  exact ⟨g, p', fun Ξ ξ e => by rw [← Stack.pull_comp, ← q, Stack.pull_comp, e, ← Stack.pull_comp, ← q', Stack.pull_comp]⟩

theorem exists_point [(C.comap (X.cutMap N.x.ideal)).Smooth] (g : N.cover.Hom (C.comap (X.cutMap N.x.ideal))) (e : g.toMap = N.toCut) {x : (X.cut N.x.ideal).Point} (max : IsMax x) (m : H) :
    ∃ w γ, IsMax w ∧ ((twist (N.hom.deg (D.line true)) - 1) ^ D.n : Module.End ℂ (N.cover.Test ρ)) (g.pull (gen _ ρ x m)) = N.cover.gen ρ w (ρ γ m) := by
  have le := le_pt_cut x
  have core := D.good.closed ⟨_, N.c⟩ le N.mem
  obtain ⟨y, o⟩ := D.good.up ((X.cutMap N.x.ideal).pt x)
  have mem a : a ∈ ((X.cutMap N.x.ideal).pt x).ideal ↔ (X.cutMap N.x.ideal).ring a ∈ x.ideal := SetLike.ext_iff.1 (ideal_pt_cut _ _ x) a
  have point {j} (l : j ≤ D.n) : ∃ w : N.V.Point, D.Graph (N.i.pt w) y {l | j ≤ l.1} := by
    obtain ⟨P, h⟩ := exists_graph (S := {l | j ≤ l.1}) core o l
    obtain ⟨w, rfl⟩ := (range_pt_cut D.W N.z.ideal).ge (N.graph.le h (le_of_over N.above o le) (Set.subset_univ _) (s_notMem core o))
    exact ⟨w, h⟩
  have chain j (l : j ≤ D.n) : ∃ w γ d, D.Graph (N.i.pt w) y {l | j ≤ l.1} ∧
      ((twist (N.hom.deg (D.line true)) - 1) ^ j : Module.End ℂ (N.cover.Test ρ)) (g.pull (gen _ ρ x m)) = twist d (N.cover.gen ρ w (ρ γ m)) := by
    induction j with
    | zero =>
      obtain ⟨w, h⟩ := point l
      refine ⟨w, 1, 0, h, (Stack.pull_gen (y := w) g (e ▸ Map.flatOn_of_stalks fun w _ => (smoothAt w).flat) ?_ ?_ m).trans (by simp)⟩
      · refine pt_cut_injective _ _ (Point.ext_forms fun s => ?_)
        rw [e, ← Map.pt_comp, Map.mem_pt _ s.mem, ← o.mem, ← h.lies, mem_pt]; rfl
      rintro w' ⟨F⟩ m
      rw [e]
      obtain ⟨j, z⟩ := h.exists_mem (J := Ideal.comap N.i.ring (w'.near (x.ideal.map N.toCut.ring)))
        (fun l => Ideal.mem_comap.2 (ring_eq_zero (N.graph.eqn l) ▸ zero_mem _)) (by simp) (fun a m => by
          obtain ⟨s, n, z⟩ := D.R.M.O.exists_form_of_deg (S := ((X.cutMap N.x.ideal).pt x).ideal.map D.R.ring) (T := y.ideal)
            (fun _ _ _ => exists_mem_map o (over_pt w')) m
          refine ⟨N.i.form (D.proj.form s), mem_proj.not.1 n, Set.mem_of_eq_of_mem (map_mul (D.proj.comp N.i).ring s.val a).symm ?_⟩
          exact (Ideal.map_le_iff_le_comap (K := (x.ideal.map N.toCut.ring).comap (D.proj.comp N.i).ring)).2
            (fun a m => Ideal.mem_map_of_mem N.toCut.ring ((mem a).1 m)) z) (mem_pt.2 m)
      obtain ⟨s, n, z⟩ := z
      exact ⟨_, w'.isPrime.mul_notMem n (unit w' j), Set.mem_of_eq_of_mem (mul_assoc s.val _ (N.i.ring F)) z⟩
    | succ j ih =>
      obtain ⟨w, γ, d, h, z⟩ := ih (by omega)
      obtain ⟨w', h'⟩ := point l
      have le := (pt_cut_le _ _).1 (h.le h' le_rfl (fun _ => Nat.le_of_succ_le) (s_notMem core o))
      let i : Fin (D.n + 1) := ⟨j, by omega⟩
      have := Hyper.twist_sub_gen (ρ := ρ) (mem_Z w) le (N.i.form ⟨D.line true, D.v true i, var_mem (true, i)⟩) (mem_pt.not.1 (h.var_notMem_ideal_of_graph (le_refl j)))
        (mem_pt.1 (h'.dead i j.not_succ_le_self)) (by
          rintro u ⟨F⟩ m
          obtain ⟨r, z⟩ := h'.exists_mem (J := .span {D.v true i} ⊔ (N.i.pt w).ideal) (fun l => Ideal.mem_sup_right (h.eqn l))
            (fun l (n : ¬ j + 1 ≤ l.1) => (eq_or_ne l i).elim (· ▸ Ideal.mem_sup_left (Ideal.mem_span_singleton_self _)) fun ne =>
              Ideal.mem_sup_right (h.dead l fun (m : j ≤ l.1) => ne (Fin.ext (show l.1 = j by omega))))
            (fun a m => Ideal.mem_sup_right ((h.lies a).2 m)) (mem_pt.2 m)
          obtain ⟨a, b, m, e⟩ := Ideal.mem_span_singleton_sup.1 z
          exact ⟨_, unit u r, N.i.ring a, (mem_pt (a := D.v true i * a - D.proj.ring (D.s false) ^ r * F)).1 (by simpa [← e, mul_comm a])⟩) (ρ γ m)
      refine ⟨w', (N.cover.move w w')⁻¹ * γ, d + N.hom.deg (D.line true), h', ?_⟩
      rw [pow_succ', Module.End.mul_apply, z, LinearMap.sub_apply, Test.twist_comm, Module.End.one_apply, ← map_sub, ← Test.twist_twist, map_mul]
      exact congrArg _ this
  obtain ⟨w, γ, d, h, z⟩ := chain _ le_rfl
  have max := isMax_of_graph o (by rwa [← Point.dim_eq_zero, dim_pt_cut, Point.dim_eq_zero]) h
  exact ⟨w, γ, max, z.trans (by simpa [Point.dim_eq_zero.2 max, sub_eq_zero] using Test.twist_gen_sub (C := N.cover) (ρ := ρ) d w (ρ γ m))⟩

variable (N) in
theorem exists_detected [IsGround k] (smooth : (X.cut N.x.ideal).SmoothAlong ⊥) (Ξ : Bool → (covering D.R).Test ρ) (ξ : Bool → C.Test ρ)
    (supp : ∀ i, Ξ i ∈ Stack.supported _ ρ {y | ∃ c, if c.1 = i then y ∈ Glue.above D.R c else y ∈ D.R.D c})
    (zero : ∑ i, ((twist (-(D.h (!i) + D.e)) - 1) ^ (D.n + 1) : Module.End ℂ ((covering D.R).Test ρ)) (Ξ i) = 0)
    (pull : ∀ i, ((covering D.R).hom (inclusion D.R)).pull (Ξ i) = (toBase D.R).pull (ξ i))
    (small : ∀ i, (C.hom (X.cutMap N.x.ideal)).pull (ξ i) ∈ below _ ρ 1) (ne : C.against ρ N.x (∑ i, ξ i) ≠ 0) :
    ∃ φ : D.cover.Test ρ, twist D.ω φ = φ ∧ N.hom.pull φ ∈ below _ ρ 1 ∧ N.cover.degreeOn ρ N.V.generic (N.hom.pull φ) ≠ 0 := by
  have : (C.comap (X.cutMap N.x.ideal)).Smooth := ⟨fun x _ => smooth x (bot_le (α := Ideal _))⟩
  obtain ⟨g, hg, e⟩ := N.exists_hom (ρ := ρ)
  have fixed i γ : N.hom.deg (D.proj.deg γ) ∈ Stack.fixing (N.hom.pull (D.hom.pull (Ξ i))) := by
    rw [e _ _ (pull i), ← sub_add_cancel γ (D.R.rational.deg (D.fst γ)), map_add, map_add]
    refine add_mem (mem_of_fst (S := (Stack.fixing _).comap (N.hom.deg.comp D.proj.deg))
      (fun c => Stack.mem_fixing (N.i.form (D.proj.form (D.R.form c))) fun w _ => mem_proj.not.1 (off w c)) (by rw [map_sub, fst_deg, sub_self])) ?_
    have := Test.twist_sub_mem (j := 0) ((X.cutMap N.x.ideal).deg (D.fst γ)) (small i)
    rw [below_zero] at this
    replace this := congrArg g.pull (sub_eq_zero.1 this)
    rw [g.pull_twist] at this
    exact Set.mem_of_eq_of_mem congr(($hg).deg (D.fst γ)).symm this
  obtain ⟨φ, fix, eq⟩ : ∃ φ : D.cover.Test ρ, twist D.ω φ = φ ∧
      N.hom.pull φ = ((twist (N.hom.deg (D.line true)) - 1) ^ D.n : Module.End ℂ (N.cover.Test ρ)) (N.hom.pull (D.hom.pull (∑ i, Ξ i))) :=
    ⟨_, sub_eq_zero.1 (D.twist_solution Ξ supp zero), by
      simp only [map_sum]; exact Finset.sum_congr rfl fun i _ => D.pull_quotient N.hom (fixed i _) (fixed i _)⟩
  have z : generic _ ∈ (C.comap (X.cutMap N.x.ideal)).Z := (C.hom _).mem_Z.2 (by simpa using 𝒦.core_subset _ N.mem)
  obtain ⟨x, -, max, pt⟩ := Covering.exists_point (C.comap (X.cutMap N.x.ideal)) ρ (generic _)
  rw [e _ (∑ i, ξ i) (by simp only [map_sum, pull]),
    ← point_degreeOn z generic_le (t := Hom.pull _ (∑ i, ξ i)) (by rw [map_sum]; exact sum_mem fun i _ => small i), pt] at eq
  obtain ⟨w, γ, max, eq'⟩ := exists_point (ρ := ρ) g hg max ((C.comap (X.cutMap N.x.ideal)).spread ρ (generic _) (C.against ρ N.x (∑ i, ξ i)) x)
  refine ⟨φ, fix, ?_⟩
  rw [eq.trans eq']
  refine ⟨gen_mem_below (by simp [Point.dim_eq_zero.2 max]) _, ?_⟩
  rw [← point_of_isMax max, (compatible_move (mem_Z _) fun w _ => generic_le w).degree_point (mem_Z w)]
  have inj γ {m : H} (h : m ≠ 0) : ρ γ m ≠ 0 := (map_ne_zero_iff _ (ρ.apply_bijective γ).1).2 h
  exact inj _ (inj _ (inj _ ne))

end Target
end Datum
end ArthurParameters.Cut
