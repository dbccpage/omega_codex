import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Words.Spans

noncomputable section

namespace FormsAsCovers.Summit.Far.Words

open FormsAsCovers.Bound.Flat Function Orders

variable {G Λ A B ι : Type} {V V' : Values} {S : Set G} {η δ a c : ℝ} {C : NNReal} {t t' t'' : System G → ℝ}

theorem Near.trans (h : Near S η t t') (k : Near S δ t' t'') : Near S (η + δ) t t'' := ⟨h.onto.trans k.onto, by linarith [h.len, k.len]⟩

theorem Ops.IsHom.near {X Y : Ops G V} {f} (h : X.IsHom Y S f) (a : X.space.dim f.ker ≤ η) (b : codim f ≤ η) : Near S η X.type Y.type :=
  ⟨h.onto.weaken b, by rw [type_one, type_one]; linarith [codim_eq f, codim_nonneg f]⟩

@[simp] theorem System.subst_univ (p : System G) : p.subst (keep .univ) = p := by simp only [System.subst, keep_eq (mem_polys _)]

theorem Onto.comap {X : Ops G V} {Y : Ops G V'} (h : Onto S η X.type Y.type) (j : A → G) (m : ∀ a, j a ∈ S) : Onto .univ η (X.comap j).type (Y.comap j).type := fun p => by
  have e {V} (X : Ops G V) := ((X.mask S).type_subst (ω := (X.comap j).op) (.of <| j ·) (by simp [m]) p).trans (X.type_mask _)
  have := h (p.subst (FreeRing.lift (.of <| j ·)))
  rw [← e, ← e, Ops.type_one, Ops.type_one] at this
  rwa [p.subst_univ, Ops.type_one, Ops.type_one]

open CategoryTheory Limits RamanujanBound in
theorem finite_pi [Fintype ι] (W : ι → Mod ℤ V) : moduleLength V.R (∀ i, (W i).M) ≠ ⊤ :=
  have := Abelian.hasFiniteBiproducts (C := (BigLength.finite V.R).FullSubcategory)
  ((BigLength.finite V.R).prop_of_iso ((BigLength.finite V.R).ι.mapBiproduct (W · |>.toAct.X) ≪≫ ModuleCat.biproductIsoPi _) (⨁ (W · |>.toAct.X)).2).ne

abbrev Ops.pi [Fintype ι] (W : ι → Ops G V) : Ops G V := ⟨⟨∀ i, (W i).M, finite_pi (W · |>.space), Int.castRingHom _⟩, fun g => .piMap (W · |>.op g)⟩

theorem Ops.isHom_single [Fintype ι] [DecidableEq ι] (W : ι → Ops G V) (i) : (W i).IsHom (pi W) .univ (.single V.R (W · |>.M) i) := fun g _ x =>
  funext fun j => (Pi.apply_single (fun k => (W k).op g) (fun _ => map_zero _) i x j).symm

theorem Ops.IsHom.mask {X Y : Ops G V} {f} (h : X.IsHom Y S f) : (X.mask S).IsHom (Y.mask S) .univ f := fun g _ v => by by_cases m : g ∈ S <;> simp [m, h g]

theorem Ops.dim_pi [Fintype ι] (W : ι → Ops G V) (U : ∀ i, Submodule V.R (W i).M) : (pi W).space.dim (.pi .univ U) = ∑ i, (W i).space.dim (U i) := by
  classical
  suffices ∀ s : Finset ι, (pi W).space.dim (.pi .univ fun i => if i ∈ s then U i else ⊥) = ∑ i ∈ s, (W i).space.dim (U i) by simpa using this .univ
  intro s
  induction s using Finset.induction with
  | empty => simpa using (pi W).space.dim_bot
  | insert i s no h =>
    rw [Finset.sum_insert no, ← h, ← sub_eq_iff_eq_add]
    convert (Mod.dim_map (A := (pi W).space) (B := (W i).space) (.proj i) _).symm using 2
    · congr 1; ext x; simp only [Submodule.mem_inf, Submodule.mem_pi]
      exact ⟨fun m => ⟨fun j t => by have := m j t; by_cases j = i <;> aesop, by simpa [no] using m i trivial⟩, fun m j t => by have := m.1 j t; by_cases j = i <;> aesop⟩
    · refine le_antisymm (fun x m => ⟨Pi.single i x, fun j _ => ?_, by simp⟩) (Submodule.map_le_iff_le_comap.2 fun x m => by simpa using m i trivial)
      obtain rfl | ne := eq_or_ne j i <;> simp [*]

theorem Ops.len_pi [Fintype ι] (W : ι → Ops G V) : (pi W).space.len = ∑ i, (W i).space.len :=
  (pi W).space.dim_top.symm.trans (by simpa using dim_pi W fun _ => ⊤)

theorem Ops.type_pi [Fintype ι] (W : ι → Ops G V) : (pi W).type = ∑ i, (W i).type := funext fun p => by
  have hom (i) : (pi W).IsHom (W i) .univ (.proj i) := fun _ _ _ => rfl
  rw [Finset.sum_apply]
  refine .trans (congrArg (pi W).space.dim (le_antisymm (b := Submodule.pi .univ (W · |>.solved p)) (fun x m i _ => (hom i).solved_le p ⟨x, m, rfl⟩) fun x m => ?_)) (dim_pi W (W · |>.solved p))
  choose v a b using fun i => mem_solved.1 (m i trivial)
  have app (y x i) : (pi W).act y x i = (W i).act y (x i) := (hom i).act y x
  exact mem_solved.2 ⟨fun j i => v i j, fun k => funext fun i => (Finset.sum_apply ..).trans (.trans (by simp [app]) (a i k)),
    funext fun i => (Finset.sum_apply ..).trans (by simpa [app] using b i)⟩

namespace Rule

variable (R : Rule A B) {X Y Z : Ops A V}

def len (X : Ops A V) : ℝ := ((R.nonempty fun _ : Unit => X).choose.obj ()).space.len

theorem type_single (L : Layout G A B) (m) (X : Ops G V) : R.type L [m] X (.image 1) = R.len (X.comap (L.arr m)) := Ops.type_one

theorem len_eq {X : ι → Ops A V} {s : Stage .univ B X} (h : R.IsLift s) {i} {Y : Ops A V'} (p : 0 < a) (e : (X i).type = a • Y.type) : (s.obj i).space.len = a * R.len Y := by
  simpa [len] using congrFun (R.unique h (R.nonempty fun _ : Unit => Y).choose_spec id 0 (i' := ()) (X i).op Y.op rfl rfl (fun _ n => (n rfl).elim) (fun _ n => (n rfl).elim) p e) (.image 1)

theorem len_congr {Y : Ops A V'} (p : 0 < a) (e : X.type = a • Y.type) : R.len X = a * R.len Y := R.len_eq (R.nonempty _).choose_spec p e

theorem len_mem : R.len X ∈ Set.Icc 0 (R.C * X.space.len) := ⟨Mod.len_nonneg _, R.len_le (R.nonempty _).choose_spec ()⟩

theorem len_exact {f g} (p : X.IsHom Y .univ f) (q : Y.IsHom Z .univ g) (e : Exact f g) (o : Surjective g) : R.len Y - R.len Z ∈ Set.Icc 0 (R.len X) := by
  have key {W : Fin 3 → Ops A V} {f g} (p : (W 0).IsHom (W 1) .univ f) (q : (W 1).IsHom (W 2) .univ g) (e : Exact f g) (o : Surjective g) :
      R.len (W 1) - R.len (W 2) ∈ Set.Icc 0 (R.len (W 0)) := by
    obtain ⟨s, h⟩ := R.nonempty W
    have eq (i) : R.len (W i) = (s.obj i).space.len := by simpa using (R.len_eq h one_pos (one_smul ℝ (W i).type).symm).symm
    have := codim_eq (s.map 1 2 g)
    rw [codim_onto _ (s.onto q o), (s.exact p q e o).linearMap_ker_eq, ← Submodule.map_top] at this
    simp only [eq]
    constructor <;> linarith [dim_map_le (s.map 0 1 f) ⊤, (s.obj 0).space.dim_top, (s.obj 1).space.dim_nonneg (.map (s.map 0 1 f) ⊤)]
  exact key (W := ![X, Y, Z]) p q e o

theorem len_le_of_onto {f} (h : X.IsHom Y .univ f) (o : Surjective f) : R.len Y ≤ R.len X :=
  sub_nonneg.1 (R.len_exact (Ops.Stable.bot.comap h).subtype h (LinearMap.exact_subtype_ker_map f) o).1

variable (η c) in
def Hall (P : Ops Λ V) (X : Ops A V) (j : P.M →ₗ[V.R] X.M) : Prop :=
  ∀ ⦃U⦄, P.Stable U → ∀ ⦃W⦄ (h : X.Stable W), U ≤ W.comap j → R.len h.quot ≤ c * (P.space.len - P.space.dim U) + η

theorem hall_of_cover [Fintype ι] {P : ι → Ops Λ V} {X : ι → Ops A V} {j : ∀ i, _} (h : ∀ i, R.Hall η c (P i) (X i) (j i)) (pos : 0 ≤ c) {Q : Ops Λ V} {k}
    {g : ∀ i, _} {f : ∀ i, _} (p : ∀ i, (P i).IsHom Q .univ (g i)) (q : ∀ i, (X i).IsHom Y .univ (f i)) (comm : ∀ i x, k (g i x) = f i (j i x)) :
    R.Hall (Fintype.card ι * η + R.C * (Y.space.len - Y.space.dim (⨆ i, (f i).range))) c Q Y (k : Q.M →ₗ[V.R] Y.M) := by
  classical
  suffices ∀ (s : Finset ι) ⦃U⦄, Q.Stable U → ∀ ⦃W⦄ (h : Y.Stable W), U ≤ W.comap k →
      R.len h.quot ≤ c * (Q.space.len - Q.space.dim U) + (s.card * η + R.C * (Y.space.len - Y.space.dim (W ⊔ ⨆ i ∈ s, (f i).range))) from
    fun U u W w l => (this .univ u w l).trans (by rw [Finset.card_univ]; gcongr; exact Y.space.dim_mono (by simp))
  intro s
  induction s using Finset.induction with
  | empty => intro U _ W w _; simpa [w.len_quot] using add_le_add (mul_nonneg pos (sub_nonneg.2 (Q.space.dim_le U))) (R.len_mem (X := w.quot)).2
  | insert i s no ih =>
    intro U u W w l
    have w' : Y.Stable (W ⊔ (f i).range) := w.sup (Submodule.map_top (f i) ▸ Ops.Stable.top.map (q i))
    have a := ih (u.sup (Ops.Stable.top.map (p i))) w' (sup_le (l.trans (Submodule.comap_mono le_sup_left))
      (Submodule.map_le_iff_le_comap.2 fun x _ => Submodule.mem_sup_right ⟨_, (comm i x).symm⟩))
    have b := h i (u.comap (p i)) (w.comap (q i)) fun x m => show f i (j i x) ∈ W from comm i x ▸ l m
    have e := (R.len_exact ((q i).quot (w.comap (q i)) w le_rfl) (Ops.IsHom.one.quot w w' le_sup_left) (LinearMap.exact_iff.2 (by
      rw [Submodule.ker_mapQ, Submodule.range_mapQ]; exact (Submodule.map_sup ..).trans (by simp))) (Submodule.factor_surjective le_sup_left)).2
    have d := Mod.dim_map (g i) (U.comap (g i))
    rw [Submodule.map_comap_eq, inf_eq_right.2 (LinearMap.ker_le_comap _), inf_comm] at d
    rw [Submodule.map_top, Q.space.dim_sup, d, show Q.space.dim (g i).range = _ by simpa using Mod.dim_map (g i) ⊤] at a
    rw [Finset.iSup_insert, ← sup_assoc, Finset.card_insert_of_notMem no, Nat.cast_succ]
    linarith

end Rule

end FormsAsCovers.Summit.Far.Words
