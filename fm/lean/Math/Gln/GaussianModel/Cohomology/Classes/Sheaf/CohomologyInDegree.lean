import Gln.GaussianModel.Cohomology.Classes.Sheaf.ExactSequences

noncomputable section
namespace RamanujanBound.Variety.Rep
open CategoryTheory Function GaussianCohomology TensorProduct

structure Space (Λ M : Type) [Ring Λ] [AddCommGroup M] [Module Λ M] : Prop where
  finite : Module.Finite Λ M
  projective : Module.Projective Λ M

namespace Space
variable {Λ A B C D E : Type} [Ring Λ] [AddCommGroup A] [Module Λ A] [AddCommGroup B] [Module Λ B] [AddCommGroup C] [Module Λ C]
  [AddCommGroup D] [Module Λ D] [AddCommGroup E] [Module Λ E] {a : A →ₗ[Λ] B} {b : B →ₗ[Λ] C} {c : C →ₗ[Λ] D} {d : D →ₗ[Λ] E}

theorem of_subsingleton (_ : Subsingleton A) : Space Λ A := ⟨inferInstance, inferInstance⟩
theorem congr (h : Space Λ A) (e : A ≃ₗ[Λ] B) : Space Λ B := let ⟨_, _⟩ := h; ⟨.equiv e, .of_equiv e⟩

theorem middle (i : Injective a) (e : Exact a b) (s : Surjective b) : Space Λ A → Space Λ C → Space Λ B := fun ⟨_, _⟩ ⟨_, _⟩ =>
  let ⟨l, h⟩ := Module.projective_lifting_property b .id s
  congr ⟨inferInstance, inferInstance⟩ (e.splitSurjectiveEquiv i ⟨l, h⟩).1.symm

variable [RegularRing Λ]

theorem range (e : Exact b c) : Space Λ C → Space Λ D → Space Λ b.range := fun ⟨_, _⟩ ⟨_, _⟩ =>
  e.linearMap_ker_eq ▸ ⟨inferInstance, inferInstance⟩

theorem left (i : Injective a) (e : Exact a b) (hB : Space Λ B) (hC : Space Λ C) : Space Λ A :=
  (range e hB hC).congr (LinearEquiv.ofInjective a i).symm

theorem finite_of (bc : Exact b c) (cd : Exact c d) (hB : Space Λ B) (hD : Space Λ D) (hE : Space Λ E) : Module.Finite Λ C :=
  have := hB.finite; have := (range cd hD hE).finite
  .of_exact (f := b) (g := c.rangeRestrict) (fun x => Subtype.ext_iff.trans (bc x)) c.surjective_rangeRestrict

theorem five (ab : Exact a b) (bc : Exact b c) (cd : Exact c d) (_ : Module.Finite Λ A) (hB : Space Λ B) (hD : Space Λ D) (hE : Space Λ E) : Space Λ C := by
  refine middle (a := b.range.subtype) (b := c.rangeRestrict) Subtype.val_injective bc.linearMap_rangeRestrict c.surjective_rangeRestrict
    (congr ?_ b.quotKerEquivRange) (range cd hD hE)
  obtain ⟨_, _⟩ := hB
  exact ab.linearMap_ker_eq ▸ ⟨inferInstance, inferInstance⟩

omit [RegularRing Λ] in
theorem subsingleton (e : Exact a b) (_ : Subsingleton A) (_ : Subsingleton C) : Subsingleton B :=
  Surjective.subsingleton (f := a) fun x => (e x).1 (Subsingleton.elim ..)

end Space

variable {k : Type} [Field k] {X : Variety k} {Λ : Type} [Ring Λ] [Algebra k Λ] {E F G : X.Rep Λ} {u : E ⟶ F} {v : F ⟶ G} {g h : X.G} {i n : ℕ}

variable (E F G g) in
structure Long where
  a (i : ℕ) : (E.H i).Part g →ₗ[Λ] (F.H i).Part g
  b (i : ℕ) : (F.H i).Part g →ₗ[Λ] (G.H i).Part g
  δ (i : ℕ) : (G.H i).Part g →ₗ[Λ] (E.H (i + 1)).Part g
  inj : Injective (a 0)
  ab (i : ℕ) : Exact (a i) (b i)
  bδ (i : ℕ) : Exact (b i) (δ i)
  δa (i : ℕ) : Exact (δ i) (a (i + 1))

def delta (s : X.ShortExact u.mod.hom v.mod.hom) (i : ℕ) : G.H i ⟶ E.H (i + 1) := ⟨s.delta i, fun r c =>
  (s.mapH_δ s (E.act r) (F.act r) (G.act r) (fun m => (u.comm r m).symm) (fun m => (v.comm r m).symm) c).symm⟩

def long (s : X.ShortExact u.mod.hom v.mod.hom) (g : X.G) : Long E F G g :=
  ⟨fun i => (mapH u i).part g, fun i => (mapH v i).part g, fun i => (delta s i).part g, part_injective s.injective g,
    fun i => part_exact (s.exact₂ i) g, fun i => part_exact (s.exact₃ i) g, fun i => part_exact (s.exact₁ i) g⟩

namespace Short
variable (s : E.Short F G)
include s

theorem long (g : X.G) : Nonempty (Long E F G g) := by
  obtain ⟨_, _, _, u, v, s, x, y, z⟩ := s
  have l := Rep.long (.of_exact s.inj s.exact s.surj) g
  have x (i : ℕ) := (x.symm.nonempty_cohomology_part_equiv i g).some
  have y (i : ℕ) := (y.symm.nonempty_cohomology_part_equiv i g).some
  have z (i : ℕ) := (z.symm.nonempty_cohomology_part_equiv i g).some
  have key {A B C A' B' C' : Type} [AddCommGroup A] [Module Λ A] [AddCommGroup B] [Module Λ B] [AddCommGroup C] [Module Λ C] [AddCommGroup A']
      [Module Λ A'] [AddCommGroup B'] [Module Λ B'] [AddCommGroup C'] [Module Λ C'] {a : A →ₗ[Λ] B} {b : B →ₗ[Λ] C} (e : Exact a b)
      (x : A ≃ₗ[Λ] A') (y : B ≃ₗ[Λ] B') (z : C ≃ₗ[Λ] C') : Exact (y.1 ∘ₗ a ∘ₗ x.symm.1) (z.1 ∘ₗ b ∘ₗ y.symm.1) :=
    e.of_ladder_linearEquiv_of_exact (e₁ := x) (e₂ := y) (e₃ := z) (by ext; simp) (by ext; simp)
  exact ⟨_, _, _, (y 0).injective.comp (l.inj.comp (x 0).symm.injective), fun i => key (l.ab i) (x i) (y i) (z i),
    fun i => key (l.bδ i) (y i) (z i) (x (i + 1)), fun i => key (l.δa i) (z i) (x (i + 1)) (y (i + 1))⟩

theorem bot₁ (a : G.cohomologyDegreePart i g = ⊥) (b : F.cohomologyDegreePart (i + 1) g = ⊥) : E.cohomologyDegreePart (i + 1) g = ⊥ :=
  degreeCohomology_eq_bot_iff.2 (Space.subsingleton ((s.long g).some.δa i) (degreeCohomology_eq_bot_iff.1 a) (degreeCohomology_eq_bot_iff.1 b))

theorem bot₂ (a : E.cohomologyDegreePart i g = ⊥) (b : G.cohomologyDegreePart i g = ⊥) : F.cohomologyDegreePart i g = ⊥ :=
  degreeCohomology_eq_bot_iff.2 (Space.subsingleton ((s.long g).some.ab i) (degreeCohomology_eq_bot_iff.1 a) (degreeCohomology_eq_bot_iff.1 b))

theorem bot₃ (a : F.cohomologyDegreePart i g = ⊥) (b : E.cohomologyDegreePart (i + 1) g = ⊥) : G.cohomologyDegreePart i g = ⊥ :=
  degreeCohomology_eq_bot_iff.2 (Space.subsingleton ((s.long g).some.bδ i) (degreeCohomology_eq_bot_iff.1 a) (degreeCohomology_eq_bot_iff.1 b))

end Short

theorem _root_.RamanujanBound.Variety.Mod.degreeCohomology_eq_bot_of_width_le [X.Projective] (M : X.Mod) (l : X.width ≤ i) (g : X.G) : M.cohomologyDegreePart i g = ⊥ :=
  eq_bot_iff.2 fun c _ => H_eq_zero_of_cover X.coordinates.val (fun j => X.ample_pol.affine (X.coordinates.mem j))
    (fun P _ h => X.coordinates.irr_le.trans (P.2.radical_le_iff.2 (Ideal.span_le.2 (Set.range_subset_iff.2 h)))) (by simpa) c

theorem bijective_toCohomology_part (h : E.Good g) : Bijective (E.toH.part g) :=
  ⟨fun m n e => Part.ext (h.bijOn.injOn m.2 n.2 (congrArg Part.val e)), fun c => let ⟨m, hm, e⟩ := h.exists c.2; ⟨⟨m, hm⟩, Part.ext e⟩⟩

theorem Fine.space (h : E.Fine g) : ∀ i, Space Λ ((E.H i).Part g)
  | 0 => ⟨h.finite, h.projective⟩
  | i + 1 => .of_subsingleton (degreeCohomology_eq_bot_iff.1 (h.higher i))

theorem Fine.of (z : ∀ i, E.cohomologyDegreePart (i + 1) g = ⊥) (s : Space Λ ((E.H 0).Part g)) : E.Fine g := ⟨z, s.1, s.2⟩

theorem Fine.of_good (h : E.Good g) (f : Module.Finite Λ (E.Part g)) (p : Module.Projective Λ (E.Part g)) : E.Fine g :=
  .of h.higher (.congr ⟨f, p⟩ (.ofBijective _ (bijective_toCohomology_part h)))

theorem Fine.good (h : E.Fine g) : (E.H 0).Good g := Mod.good_H.2 h.higher

def shiftH (E F : X.Rep Λ) (e : E ≃ₗ[X.A] F) (comm : ∀ r m, e (E.act r m) = F.act r (e m)) (mem : ∀ g m, e m ∈ F.deg (g + h) ↔ m ∈ E.deg g) (i : ℕ) (g : X.G) :
    (E.H i).Part g ≃ₗ[Λ] (F.H i).Part (g + h) where
  toFun c := ⟨X.mapH i e.toLinearMap c.1, Mod.mapH_mem (M := E.toMod) (N := F.toMod) (fun g m => (mem g m).2) c.2⟩
  invFun c := ⟨X.mapH i e.symm.toLinearMap c.1, (E.toMod.H i).mem_of_eq
    (Mod.mapH_mem (M := F.toMod) (N := E.toMod) (e := -h) (fun g m hm => (mem _ _).1 (by simpa using hm)) c.2) (add_neg_cancel_right g h)⟩
  left_inv c := Part.ext (by simp [mapH_mapH])
  right_inv c := Part.ext (by simp [mapH_mapH])
  map_add' _ _ := Part.ext (by simp)
  map_smul' r c := Part.ext ((mapH_mapH e.toLinearMap (E.act r) c.1).trans
    (congr(X.mapH i $(LinearMap.ext (f := e.toLinearMap ∘ₗ E.act r) (g := F.act r ∘ₗ e.toLinearMap) (comm r)) c.1).trans (mapH_mapH (F.act r) e.toLinearMap c.1).symm))

def twistH (E : X.Rep Λ) (h : X.G) (i : ℕ) (g : X.G) : ((E.twist h).H i).Part g ≃ₗ[Λ] (E.H i).Part (g + h) :=
  shiftH (E.twist h) E (.refl X.A E) (fun _ _ => rfl) (fun _ _ => .rfl) i g

theorem degreeCohomology_twist_eq_bot_iff (E : X.Rep Λ) (h : X.G) : (E.twist h).cohomologyDegreePart i g = ⊥ ↔ E.cohomologyDegreePart i (g + h) = ⊥ :=
  (degreeCohomology_eq_bot_iff (E := E.twist h)).trans ((E.twistH h i g).toEquiv.subsingleton_congr.trans degreeCohomology_eq_bot_iff.symm)

@[simp] theorem fine_twist : (E.twist h).Fine g ↔ E.Fine (g + h) :=
  ⟨fun f => .of (fun i => (E.degreeCohomology_twist_eq_bot_iff h).1 (f.higher i)) ((f.space 0).congr (E.twistH ..)),
    fun f => .of (fun i => (E.degreeCohomology_twist_eq_bot_iff h).2 (f.higher i)) ((f.space 0).congr (E.twistH ..).symm)⟩

@[simp] theorem regularFrom_twist {a : X.G} : (E.twist a).RegularFrom h g ↔ E.RegularFrom h (g + a) :=
  forall_congr' fun _ => by rw [fine_twist, add_right_comm]

theorem Fine.cast (f : E.Fine g) (e : g = h := by first | rfl | abel | module) : E.Fine h := e ▸ f
theorem RegularFrom.cast {a : X.G} (r : E.RegularFrom h g) (e : g = a := by first | rfl | abel | module) : E.RegularFrom h a := e ▸ r
theorem RegularFrom.fine (r : E.RegularFrom h g) : E.Fine g := (r 0).cast (by simp)
theorem RegularFrom.add (r : E.RegularFrom h g) (n : ℕ) : E.RegularFrom h (g + n • h) := fun m => (r (n + m)).cast (by module)
theorem RegularFrom.nsmul (r : E.RegularFrom h g) (n : ℕ) : E.RegularFrom (n • h) g := fun m => (r (m * n)).cast (by module)
theorem RegularFrom.isSheaf (r : E.RegularFrom h g) (hh : X.Ample h) : E.IsSheaf := ⟨h, g, hh, r⟩

theorem IsSheaf.twist (s : E.IsSheaf) (g : X.G) : (E.twist g).IsSheaf :=
  let ⟨h, a, hh, r⟩ := s; ⟨h, a - g, hh, regularFrom_twist.2 (r.cast (by simp))⟩

theorem like_twist (E : X.Rep Λ) (g h l : X.G) (e : g + h = l := by first | rfl | abel | module) : ((E.twist g).twist h).Like (E.twist l) :=
  like_of_iso (E.twistTwist g h l e)

theorem like_twist_zero (E : X.Rep Λ) (e : g = 0 := by simp) : (E.twist g).Like E := e ▸ like_of_iso E.twistZero

@[simp] theorem isSheaf_twist : (E.twist g).IsSheaf ↔ E.IsSheaf :=
  ⟨fun s => ((E.like_twist g (-g) 0 (by simp)).trans (E.like_twist_zero rfl)).isSheaf (s.twist _), (·.twist g)⟩

theorem IsFree.twist (s : E.IsFree) (g : X.G) : (E.twist g).IsFree :=
  let ⟨V, _, _, _, _, f, p, a, e⟩ := s; ⟨V, _, _, _, ‹_›, f, p, a + g, (e.twist g).trans ((X.O.times Λ V).like_twist a g _ rfl)⟩

theorem Syzygy.twist (s : E.Syzygy n) (g : X.G) : (E.twist g).Syzygy n := by
  induction n generalizing E with
  | zero => exact IsSheaf.twist s g
  | succ n ih => exact let ⟨_, _, s, l, q⟩ := s; ⟨_, _, s.twist g, l.twist g, ih q⟩

theorem fine_of_null (n : X.Null E) (g : X.G) : E.Fine g :=
  .of (fun _ => Null.H_eq_bot n _ g) (.of_subsingleton (degreeCohomology_eq_bot_iff.1 (Null.H_eq_bot n _ g)))

theorem isSheaf_of_null [X.Projective] (h : X.Null E) : E.IsSheaf := ⟨_, 0, X.ample_pol, fun _ => fine_of_null h _⟩

section
variable (M : X.Mod) (Λ) (V : Type) [AddCommGroup V] [Module k V] [Module Λ V] [IsScalarTower k Λ V]

def timesH (i : ℕ) : (M.H i).times Λ V ≅ (M.times Λ V).H i := isoOfBijective
  ⟨⟨X.toTensorH M i k V, fun hx => Mod.times_induction (M := M.H i) hx
    (fun _ hc v => (Mod.mapH (M := M) (N := M.copies V) ⟨(AlgebraTensorModule.mk k X.A M V).flip v, fun h => Mod.tmul_mem_times h v⟩ i).map_mem hc)
      fun _ _ a b => by rw [map_add]; exact add_mem a b⟩,
    fun r x => x.inductionOn (fun c v => (mapH_mapH (M.actTimes Λ V r) ((AlgebraTensorModule.mk k X.A M V).flip v) c).symm)
      fun _ _ a b => by simp only [map_add, a, b]⟩ (toTensorH_bijective ..)

def timesPartH (i : ℕ) (g : X.G) : V ⊗[k] M.cohomologyDegreePart i g ≃ₗ[Λ] ((M.times Λ V).H i).Part g := (M.H i).timesPart Λ V g ≪≫ₗ partEquiv (timesH Λ M V i) g

variable {M}

theorem degreeCohomology_times_eq_bot (z : M.cohomologyDegreePart i g = ⊥) : (M.times Λ V).cohomologyDegreePart i g = ⊥ :=
  have := Submodule.subsingleton_iff_eq_bot.2 z
  degreeCohomology_eq_bot_iff.2 (timesPartH Λ M V i g).symm.subsingleton

def powerEquiv (W : Type) [AddCommGroup W] [Module k W] [Module.Finite k W] : V ⊗[k] W ≃ₗ[Λ] Fin (Module.finrank k W) → V :=
  ((Module.finBasis k W).equivFun.lTensor V ≪≫ₗ piScalarRight k k V _).toAddEquiv.toLinearEquiv fun r x =>
    x.inductionOn (fun v w => funext fun j => by simp [smul_tmul', smul_comm r]) fun _ _ a b => by simp only [smul_add, map_add, a, b]

def powerH [X.Projective] (c : X.Coherent M) (i : ℕ) (g : X.G) : ((M.times Λ V).H i).Part g ≃ₗ[Λ] Fin (M.h i g) → V :=
  have : Module.Finite k (M.cohomologyDegreePart i g) := c.finite_H i g
  (timesPartH Λ M V i g).symm ≪≫ₗ powerEquiv Λ V (M.cohomologyDegreePart i g)

theorem space_times [X.Projective] (s : Space Λ V) (c : X.Coherent M) (i : ℕ) (g : X.G) : Space Λ (((M.times Λ V).H i).Part g) :=
  let ⟨_, _⟩ := s
  .congr ⟨inferInstance, .of_equiv (DFinsupp.linearEquivFunOnFintype (R := Λ))⟩ (powerH Λ V c i g).symm

end

variable [RegularRing Λ]

theorem fine_ker (s : X.ShortExact u.mod.hom v.mod.hom) (a : F.Fine g) (b : G.Fine g) (onto : Surjective ((mapH v 0).part g)) : E.Fine g := by
  let l := long s g
  refine .of (fun i => ?_) (.left l.inj (l.ab 0) (a.space 0) (b.space 0))
  cases i with
  | succ i => exact s.bot₁ (b.higher i) (a.higher _)
  | zero =>
    refine degreeCohomology_eq_bot_iff.2 (subsingleton_of_forall_eq 0 fun x => ?_)
    obtain ⟨y, rfl⟩ := (l.δa 0 x).1 ((degreeCohomology_eq_bot_iff.1 (a.higher 0)).elim ..)
    exact (l.bδ 0 y).2 (onto y)

theorem Short.space₁ (s : E.Short F G) (a : ∀ i, Space Λ ((F.H i).Part g)) (b : ∀ i, Space Λ ((G.H i).Part g)) (i : ℕ) : Space Λ ((E.H i).Part g) :=
  let ⟨l⟩ := s.long g
  match i with
  | 0 => .left l.inj (l.ab 0) (a 0) (b 0)
  | i + 1 => .five (l.bδ i) (l.δa i) (l.ab _) (a i).1 (b i) (a _) (b _)

theorem Short.fine₂ (s : E.Short F G) (a : E.Fine g) (b : G.Fine g) : F.Fine g :=
  let ⟨l⟩ := s.long g
  .of (fun i => s.bot₂ (a.higher i) (b.higher i))
    (.middle l.inj (l.ab 0) (fun x => (l.bδ 0 x).1 ((degreeCohomology_eq_bot_iff.1 (a.higher 0)).elim ..)) (a.space 0) (b.space 0))

theorem Short.fine₃ (s : E.Short F G) (a : E.Fine g) (b : F.Fine g) : G.Fine g :=
  let ⟨l⟩ := s.long g
  .of (fun i => s.bot₃ (b.higher i) (a.higher _)) (.five (l.ab 0) (l.bδ 0) (l.δa 0) a.finite (b.space 0) (a.space 1) (b.space 1))

variable [X.Projective] {K L : ℕ → X.Rep Λ} (s : ∀ j, (K (j + 1)).Short (L j) (K j))
include s

theorem space_of_resolution (h : ∀ j i, Space Λ (((L j).H i).Part g)) (j i : ℕ) : Space Λ (((K j).H i).Part g) := by
  obtain ⟨n, hn⟩ : ∃ n, X.width ≤ i + n := ⟨X.width, by omega⟩
  induction n generalizing i j with
  | zero => exact .of_subsingleton (degreeCohomology_eq_bot_iff.1 (Mod.degreeCohomology_eq_bot_of_width_le _ hn g))
  | succ n ih =>
    have l (j : ℕ) := ((s j).long g).some
    have ih (j : ℕ) := ih j (i + 1) (by omega)
    exact .five ((l j).ab i) ((l j).bδ i) ((l j).δa i) (Space.finite_of ((l _).bδ i) ((l _).δa i) (h _ _) (ih _) (h _ _)) (h _ _) (ih _) (h _ _)

omit [RegularRing Λ] in
theorem degreeCohomology_eq_bot_of_resolution (h : ∀ j < X.width, ∀ i, (L j).cohomologyDegreePart (i + 1) g = ⊥) (i : ℕ) : (K 0).cohomologyDegreePart (i + 1) g = ⊥ := by
  suffices ∀ n j i, j + n = X.width → j ≤ i → (K j).cohomologyDegreePart (i + 1) g = ⊥ from this X.width 0 i (by simp) (by simp)
  intro n
  induction n with
  | zero => exact fun j i _ _ => Mod.degreeCohomology_eq_bot_of_width_le _ (by omega) g
  | succ n ih => exact fun j i _ _ => (s j).bot₃ (h j (by omega) i) (ih _ _ (by omega) (by omega))

end RamanujanBound.Variety.Rep
