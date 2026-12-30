import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.ParallelSolutions.AlgebraUnits
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Representability.DeformationProblems
noncomputable section
namespace ArtinAllFields.EF.LocalAtP
open ArtinSoluble ArtinSoluble.CA Gal RankInduction₂ RankInduction₂.Rep Filter IsLocalRing
open scoped Classical Matrix
variable {p : ℕ} [Fact p.Prime] {D : Setting p} {J R R' Λ Λ' : Type} {n : ℕ} [CommRing R] [CommRing R'] [CommRing Λ] [CommRing Λ'] [Algebra Λ R] [Algebra Λ' R']
  {d : Exp J n} {l : J → R} {H : Subgroup (𝔾 p)} {S T : D.K.Lev} {P : Pl D J n R} {Q : Loc D.K n R}

section
variable {F : Type} [FunLike F R R'] [RingHomClass F R R'] (f : F)
theorem Pl.co_map (P : Pl D J n R) (a) : (P.map f).co a = f (P.co a) := by obtain a | a | a := a <;> simp [co, sol_co_map, Matrix.one_apply]
theorem Pl.co_of (c a) : (of c : Pl D J n R).co a = c a := by obtain a | a | a := a <;> simp [co, of, sol_co_of]
theorem Pl.of_co (P : Pl D J n R) : of P.co = P := by
  obtain ⟨s, l, r⟩ := P
  simp only [of, co, Sum.elim_inl, Sum.elim_inr, sol_of_co, mk.injEq, true_and]
  ext; simp
theorem Pl.co_inj {P Q : Pl D J n R} : P = Q ↔ ∀ a, P.co a = Q.co a := (Function.LeftInverse.injective of_co).eq_iff.symm.trans funext_iff
theorem Pl.map_of (c) : (of c : Pl D J n R).map f = of fun a => f (c a) := co_inj.2 fun a => by simp only [co_map, co_of]
end

variable [Fintype J]

variable (d) in
abbrev LocUnits (Q : Loc D.K n R) (l : J → R) : Prop := ∀ v g, IsScaledMulUnit d Q.t l (Q.c v g).y

variable (d) in
structure Pl.Units (P : Pl D J n R) : Prop where
  c : LocUnits d P.toLoc P.l
  r : ∀ g, IsScaledMulUnit d P.t P.l (P.r g)
  j : ∀ v, IsScaledMulUnit d P.t P.l (P.j v).y

theorem Pl.Units.map (u : P.Units d) (f : R →+* R') : (P.map f).Units d := ⟨fun v g => (u.c v g).map f, fun g => (u.r g).map f, fun v => (u.j v).map f⟩

theorem Exp.Ok.locUnits (ok : d.Ok) [IsLocalRing R] (m : ∀ a, Q.co a ∈ maximalIdeal R) : LocUnits d Q l := fun v g => ok.unit_of_res fun i k => m (.c v g (.y i k))

theorem Exp.Ok.units (ok : d.Ok) [IsLocalRing R] (m : ∀ a, P.co a ∈ maximalIdeal R) : P.Units d :=
  ⟨ok.locUnits fun a => m (.inl (.loc a)), fun g => ok.unit_of_res fun i k => m (.inr (.inr (g, i, k))), fun v => ok.unit_of_res fun i k => m (.inl (.j v (.y i k)))⟩

theorem map_chart (f : R →+* R') {t} (η : Fin (n + 1) → R) (y : Mat n R) :
    (1 + ∑ i, η i • (scaledMul d t l (y - 1))^[i] 1).map f = 1 + ∑ i, f (η i) • (scaledMul d (f ∘ t) (f ∘ l) (y.map f - 1))^[i] 1 := by
  simp only [show y.map f - 1 = (y - 1).map f by simp [Matrix.map_sub], ← map_dpow]
  ext; simp [Matrix.sum_apply, Matrix.one_apply]

section
variable (ok : d.Ok) (f : R →+* R') (c : ∀ {T : Type} [TopologicalSpace T] {u : T → R}, IsCont Λ u → IsCont Λ' fun t => f (u t))
include ok c

theorem IsPlainLocalData.map (s : IsPlainLocalData d H Λ Q l) : IsPlainLocalData d H Λ' (Q.map f) (f ∘ l) where
  δ_mul v g h i := (congrArg f (s.δ_mul v g h i)).trans (f.map_mul ..)
  δ_cont v i := c (s.δ_cont v i)
  δ_tors v g i m := (congrArg f (s.δ_tors v g i m)).trans f.map_one
  c_e v g := by ext; simp [s.c_e]
  c_one v := by simp [s.c_one]
  c_mul v g h := (congrArg (·.map f) (s.c_mul v g h)).trans (map_scaledMul f)
  c_cont v i k := c (s.c_cont v i k)
  link v m g h e := ⟨(congrArg (·.map f) (s.link v m g h e).1).trans (ok.map_star f (s.unit_c ..)), congrArg (f ∘ ·) (s.link v m g h e).2⟩

theorem IsPlainSolution.map (s : IsPlainSolution d H Λ S P) (u : ∀ v, IsScaledMulUnit d P.t P.l (P.j v).y) : IsPlainSolution d H Λ' S (P.map f) where
  toIsPlainLocalData := s.1.map ok f c
  junk g m := by simp [s.junk g m]
  mul g a h b := by simpa only [map_scaledMul, ok.map_star f (s.unit_r ok h)] using! congrArg (·.map f) (s.mul g a h b)
  cont i k := c (s.cont i k)
  x g := by ext <;> simp [s.x]
  unr g m := by simp [s.unr g m]
  chart v := (congrArg (·.map f) (s.chart v)).trans (map_chart ..)
  η_zero v m := by ext; simp [s.η_zero v m]
  j_e v := by ext; simp [s.j_e]
  frame v g := by simpa only [map_scaledMul] using! congrArg (·.map f) (s.frame v g)
  j_link v m := by simpa only [map_scaledMul, ok.map_star f (u _)] using! congrArg (·.map f) (s.j_link v m)
end

section
variable (ok : d.Ok) {ι : Type*} {C A : ι → Type} [∀ i, CommRing (C i)] [∀ i, CommRing (A i)] [∀ i, Algebra (A i) (C i)] (f : ∀ i, R →+* C i)
  (eq : ∀ {x y}, (∀ i, f i x = f i y) → x = y) (c : ∀ {T : Type} [TopologicalSpace T] {u : T → R}, (∀ i, IsCont (A i) fun t => f i (u t)) → IsCont Λ u)

include eq in
theorem mat_of_maps {x y : Mat n R} (e : ∀ i, x.map (f i) = y.map (f i)) : x = y := Matrix.ext fun a k => eq fun i => congrFun₂ (e i) a k

include eq in
theorem zero_of_maps {σ : Type} {x : σ → R} (e : ∀ i, f i ∘ x = 0) : x = 0 := funext fun a => eq fun i => (congrFun (e i) a).trans (f i).map_zero.symm

include ok eq c

theorem IsPlainLocalData.of_maps (u : LocUnits d Q l) (s : ∀ i, IsPlainLocalData d H (A i) (Q.map (f i)) (f i ∘ l)) : IsPlainLocalData d H Λ Q l where
  δ_mul v g h k := eq fun i => ((s i).δ_mul v g h k).trans ((f i).map_mul ..).symm
  δ_cont v k := c fun i => (s i).δ_cont v k
  δ_tors v g k m := eq fun i => ((s i).δ_tors v g k m).trans (f i).map_one.symm
  c_e v g := zero_of_maps f eq fun i => (s i).c_e v g
  c_one v := mat_of_maps f eq fun i => by simpa using (s i).c_one v
  c_mul v g h := mat_of_maps f eq fun i => ((s i).c_mul v g h).trans (map_scaledMul _).symm
  c_cont v a k := c fun i => (s i).c_cont v a k
  link v m g h e := ⟨mat_of_maps f eq fun i => ((s i).link v m g h e).1.trans (ok.map_star _ (u _ h)).symm, funext fun k => eq fun i => congrFun ((s i).link v m g h e).2 k⟩

theorem IsPlainSolution.of_maps (u : P.Units d) (s : ∀ i, IsPlainSolution d H (A i) S (P.map (f i))) : IsPlainSolution d H Λ S P where
  toIsPlainLocalData := .of_maps ok f eq c u.c fun i => (s i).1
  junk g m := mat_of_maps f eq fun i => by simpa using (s i).junk g m
  mul g a h b := mat_of_maps f eq fun i => by simpa only [map_scaledMul, ok.map_star _ (u.r h)] using! (s i).mul g a h b
  cont a k := c fun i => (s i).cont a k
  x g := El.ext (mat_of_maps f eq fun i => congrArg El.y ((s i).x g)) (zero_of_maps f eq fun i => congrArg El.e ((s i).x g))
  unr g m := mat_of_maps f eq fun i => by simpa using (s i).unr g m
  chart v := mat_of_maps f eq fun i => by rw [map_chart]; exact (s i).chart v
  η_zero v m := zero_of_maps f eq fun i => (s i).η_zero v m
  j_e v := zero_of_maps f eq fun i => (s i).j_e v
  frame v g := mat_of_maps f eq fun i => by simpa only [map_scaledMul] using! (s i).frame v g
  j_link v m := mat_of_maps f eq fun i => by simpa only [map_scaledMul, ok.map_star _ (u.j _)] using! (s i).j_link v m
end

theorem IsPlainLocalData.zero (ok : d.Ok) : IsPlainLocalData d H Λ (.of fun _ : LCo D.K n => 0) l := by
  constructor <;> simp [Loc.of, Par.of, of_zero, ok.one_mul, ok.star_one, IsCont.const]

theorem IsPlainSolution.zero (ok : d.Ok) : IsPlainSolution d H Λ S (.of fun _ => (0 : R)) := by
  have z : (.of fun _ _ => 0 : Mat n R) = 0 := rfl
  refine ⟨.zero ok, ?_, ?_, ?_, fun _ => of_zero.trans (El.ext (add_zero _).symm rfl), ?_, ?_, fun _ _ => rfl, ?_, ?_, ?_⟩ <;>
    simp [Pl.of, Sol.of, Loc.of, of_zero, ok.one_mul, ok.star_one, IsCont.const, z]

theorem IsPlainSolution.mono (h : IsPlainSolution d H Λ S P) (l : S ≤ T) : IsPlainSolution d H Λ T P :=
  { h with unr := fun g ⟨w, a, b⟩ => h.unr g ⟨w, mt (l ·) a, b⟩, η_zero := fun v a => h.η_zero v fun m => a (T.mem_primes.2 (l (S.mem_primes.1 m))) }

theorem IsPlainSolution.mul_K (s : IsPlainSolution d H Λ S P) (le : D.K.G ≤ H) (g h : D.K.G) : P.r ↑(g * h) = P.mul d (P.r g) (P.r h) :=
  (s.mul g (le g.2) h (le h.2)).trans (by rw [star_of_mem (D.K.le g.2)])

theorem IsPlainSolution.cont_K (s : IsPlainSolution d H Λ S P) (le : D.K.G ≤ H) (i k) : IsCont Λ fun g : D.K.G => P.r g i k :=
  ((s.cont i k).comp (continuous_inclusion (s := D.K.G) (t := (H : Set (𝔾 p))) le) :)

namespace Tr

theorem mat_one (ok : d.Ok) [IsLocalRing R] (ch : (p : R) = 0) (nil : maximalIdeal R ^ 2 = ⊥) {G : Type} [Group G] [TopologicalSpace G] {s : Set G} (h : Gens p s)
    {y : G → Mat n R} {t} (c : ∀ i k, IsCont R (y · i k)) (mul : ∀ g k, y (g * k) = scaledMul d t l (y g) (y k))
    (m : ∀ g i k, (y g - 1) i k ∈ maximalIdeal R) (z : ∀ g ∈ s, ∀ i k, (y g - 1) i k = 0) (g) : y g = 1 := by
  refine sub_eq_zero.1 (Matrix.ext fun i k => h.add (u := fun g => (y g - 1) i k) ch nil ((c i k).sub (.const _)) (z · · i k) (fun a b => ?_) g)
  have e (x y : Mat n R) : scaledMul d t l (x + 1) (y + 1) - 1 = x + y + scaledMul d t l x y := by simp only [dmul_add_right, dmul_add_left, ok.one_mul, ok.mul_one]; abel
  simpa only [sub_add_cancel, ← mul, Matrix.add_apply, dmul_apply_eq_sum (x := y a - 1), mul_assoc, mul_eq nil (m _ _ _) (m _ _ _), mul_zero, Finset.sum_const_zero, add_zero]
    using congrFun₂ (e (y a - 1) (y b - 1)) i k

local macro "finitely" : term => `(Eventually.exists (f := atTop) (by simp only [eventually_and, eventually_all, Univ.ev_mem, implies_true, and_self]))

variable (D H) in
theorem rigid_isPlainLocalData (ok : d.Ok) : Rep.Rigid p (fun B _ (P : Loc D.K n B) => P.co) fun B _ P => ∃ l, IsPlainLocalData d H B P l := by
  choose s _ h using fun v : WildPrime D.K => gens_dec v.1
  obtain ⟨A, r⟩ := rigid_par n D.K
  obtain ⟨C, w, t, c⟩ : ∃ C : Finset (LCo D.K n), (∀ a : A, .par a ∈ C) ∧ (∀ j, .t j ∈ C) ∧ ∀ v (g : s v) a, .c v g a ∈ C := finitely
  exact ⟨C, fun B _ _ P ch nil m ⟨l, k⟩ z => fun
    | .par a => r B P.1 ch nil (fun a => m (.par a)) (fun v i => ⟨(k.δ_mul v · · i), k.δ_cont v i, (k.δ_tors v · i)⟩) (fun a b => z _ (w ⟨a, b⟩)) a
    | .t j => z _ (t j)
    | .c v g a => Rep.eq_one.1 (El.ext (mat_one ok ch nil (h v) (y := fun g => (P.c v g).y) (k.c_cont v) (k.c_mul v) (fun g i k => m (.c v g (.y i k)))
        (fun g a i k => z _ (c v ⟨g, a⟩ (.y i k))) g) (k.c_e v g)) a⟩

variable (S) in
theorem rigid_isPlainSolution (ok : d.Ok) (le : D.K.G ≤ H) : Rep.Rigid p (fun B _ (P : Pl D J n B) => P.co) fun B _ => IsPlainSolution d H B S := by
  obtain ⟨s, _, h⟩ := gens_lev S
  obtain ⟨A, r⟩ := rigid_isPlainLocalData D H ok
  have := Subgroup.quotient_finite_of_isOpen D.K.G D.K.K.isOpen
  obtain ⟨C, w, η, j, l, x, q⟩ : ∃ C : Finset (SCo D.K n ⊕ J ⊕ 𝔾 p × Fin (n + 1) × Fin (n + 1)), (∀ a : A, .inl (.loc a) ∈ C) ∧
    (∀ (v : S.primes.subtype (¬ Wild ·)) i, .inl (.η v i) ∈ C) ∧ (∀ v a, .inl (.j v a) ∈ C) ∧ (∀ a, .inr (.inl a) ∈ C) ∧
    (∀ (g : s) a, .inr (.inr (g.1.1, a)) ∈ C) ∧ ∀ (g : 𝔾 p ⧸ D.K.G) a, .inr (.inr (g.out, a)) ∈ C := finitely
  refine ⟨C, fun B _ _ P ch nil m k z => ?_⟩
  have one := mat_one ok ch nil h (y := fun g => P.r g.1) (k.cont_K le) (k.mul_K le) (fun g i k => m (.inr (.inr (g, i, k))))
    fun g a i j => a.elim (fun a => z _ (x ⟨g, a⟩ (i, j))) fun a => by simp [k.unr g a]
  have all (g) : P.r g = 1 := by
    refine (em (g ∈ H)).elim (fun a => ?_) fun a => k.junk g (.inl a)
    obtain ⟨u, e⟩ := QuotientGroup.mk_out_eq_mul D.K.G g
    have : P.r (g : 𝔾 p ⧸ D.K.G).out = 1 := sub_eq_zero.1 (Matrix.ext fun i j => z _ (q g (i, j)))
    rwa [e, k.mul g a u (le u.2), one, ok.star_one, Pl.mul, ok.mul_one] at this
  exact fun
    | .inl (.loc a) => r B P.toLoc ch nil (fun a => m (.inl (.loc a))) ⟨_, k.1⟩ (fun a b => z _ (w ⟨a, b⟩)) a
    | .inl (.x g a) => Rep.eq_one.1 ((k.x g).trans (El.ext (all _) rfl)) a
    | .inl (.η v i) => if a : v.1 ∈ S.primes then z _ (η ⟨v, Finset.mem_subtype.2 a⟩ i) else congrFun (k.η_zero v a) i
    | .inl (.j v a) => z _ (j v a)
    | .inr (.inl a) => z _ (l a)
    | .inr (.inr a) => by simp [Pl.co, all]

theorem ev_mem (x : R) : ∀ᶠ s : Finset R in atTop, x ∈ Submodule.span Λ (s : Set R) := (Univ.ev_mem x).mono fun _ m => Submodule.subset_span m

theorem ev_cont {T : Type} [TopologicalSpace T] {u : T → R} (c : IsCont Λ u) (a) : ∀ᶠ s : Finset R in atTop, ∀ t, u t - a ∈ Submodule.span Λ (s : Set R) := by
  obtain ⟨_, ⟨s, rfl⟩, m, -⟩ := c.sub (.const a)
  exact (eventually_ge_atTop s).mono fun _ l t => Submodule.span_mono l (m t)

theorem ev_loc (k : IsPlainLocalData d H Λ Q l) : ∀ᶠ s : Finset R in atTop, ∀ a, Sum.elim Q.co l a ∈ Submodule.span Λ (s : Set R) := by
  filter_upwards [ev_mem (Λ := Λ) Q.w, eventually_all.2 fun a => ev_mem (Λ := Λ) (Sum.elim Q.t l a), eventually_all.2 fun a : _ × _ => ev_cont (k.δ_cont a.1 a.2) 1,
    eventually_all.2 fun a : _ × _ × _ => ev_cont (k.c_cont a.1 a.2.1 a.2.2) ((1 : Mat n R) a.2.1 a.2.2)] with s w t δ c
  rintro (((_ | ⟨v, g, i⟩) | j | ⟨v, g, ⟨i, j⟩ | j⟩) | a)
  exacts [w, δ (v, i) g, t (.inl j), c (v, i, j) g, by simp [Loc.co, ElementCoordinate.val, k.c_e], t (.inr a)]

end Tr

theorem IsPlainLocalData.fg [IsNoetherianRing Λ] (k : IsPlainLocalData d H Λ Q l) : (Submodule.span Λ (.range (Sum.elim Q.co l))).FG :=
  let ⟨s, h⟩ := (Tr.ev_loc k).exists; .of_le ⟨s, rfl⟩ (Submodule.span_le.2 (Set.range_subset_iff.2 h))

theorem IsPlainSolution.fg [IsNoetherianRing Λ] (k : IsPlainSolution d H Λ S P) : (Submodule.span Λ (.range P.co)).FG := by
  obtain ⟨s, l, r, j, η⟩ := ((Tr.ev_loc k.1).and ((eventually_all.2 fun a : _ × _ => Tr.ev_cont (k.cont a.1 a.2) ((1 : Mat n R) a.1 a.2)).and
    ((eventually_all.2 fun a : _ × ElementCoordinate n => Tr.ev_mem (Λ := Λ) (a.2.val (P.j a.1))).and
      (eventually_all.2 fun a : S.primes.subtype (¬ Wild ·) × _ => Tr.ev_mem (Λ := Λ) (P.η a.1 a.2))))).exists
  have r (g i j) : (P.r g - 1) i j ∈ Submodule.span Λ (s : Set R) := if m : g ∈ H then r (i, j) ⟨g, m⟩ else by simp [k.junk g (.inl m)]
  refine .of_le ⟨s, rfl⟩ (Submodule.span_le.2 (Set.range_subset_iff.2 ?_))
  rintro ((a | ⟨g, a⟩ | ⟨v, i⟩ | ⟨v, a⟩) | a | a)
  · exact l (.inl a)
  · show a.val (P.x g) ∈ _
    rw [k.x]; cases a
    exacts [r _ _ _, zero_mem _]
  · exact if a : v.1 ∈ S.primes then η (⟨v, Finset.mem_subtype.2 a⟩, i) else by simp [Pl.co, Sol.co, k.η_zero v a]
  exacts [j (v, a), l (.inr a), r _ _ _]

end ArtinAllFields.EF.LocalAtP
