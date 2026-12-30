import Gln.GaussianModel.Varieties.Heart.Toric.Main

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Arakelov.Theta.Exist
open CategoryTheory Limits Real RamanujanBound RamanujanBound.Axes.Large GaussianVarieties.Heart
open RamanujanBound.Axes (space lines cohomologyLength_twist₂)
open FormsAsCovers.Hall.Angles (RankFn dim_rankFn)
open FormsAsCovers.Hall.Angles.Free (cohomologyLength_shift_obj)

section
variable {C D : Type*} [Category C] [Category D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
  (F : FormsAsCovers.Hall.Angles.RankFn D)

theorem rank_iso {Φ Ψ : C ⥤ D} (e : Φ ≅ Ψ) {X Y} (f : X ⟶ Y) : F.r (Φ.map f) = F.r (Ψ.map f) := by
  rw [← F.comp_iso _ (e.hom.app _), e.hom.naturality, F.iso_comp]

theorem exists_ladder {A B E A' B' E' : D} {a : A ⟶ B} {b : B ⟶ E} {a' : A' ⟶ B'} {b' : B' ⟶ E'} (t : IsTri a b) (t' : IsTri a' b') {f g} (h : b ≫ g = f ≫ b') :
    ∃ l, a ≫ f = l ≫ a' ∧ ∀ (n : ℤ) {X} (k : X ⟶ A), k ≫ a = 0 → F.r ((k ≫ l)⟦n⟧') ≤ F.r (g⟦-1 + n⟧') := by
  obtain ⟨_, t⟩ := t
  obtain ⟨_, t'⟩ := t'
  obtain ⟨l, p, q⟩ := Pretriangulated.complete_distinguished_triangle_morphism₁ _ _ t t' f g h
  refine ⟨l, p, fun n X k z => ?_⟩
  obtain ⟨u, rfl⟩ := Pretriangulated.Triangle.coyoneda_exact₂ _ (Pretriangulated.inv_rot_of_distTriang _ t) k z
  have : _ ≫ l = g⟦(-1 : ℤ)⟧' ≫ _ := ((Pretriangulated.invRotate D).map (Pretriangulated.Triangle.homMk _ _ l f g p h q)).comm₁
  rw [Category.assoc]; erw [this]
  rw [Functor.map_comp, Functor.map_comp, rank_iso F (shiftFunctorAdd D (-1) n)]
  exact (F.right ..).trans (F.left ..)
end

variable {R : Type} [Ring R] [Norm R] [GaussianCohomology.Neumann R] {r : ℕ} [NeZero r] {s : Scale r} {θ : ℝ} {X : (lines r).Mod R}

def Low (s : Scale r) (θ : ℝ) (X : (lines r).Large R) : Prop := ∃ h, (s.lines R).below θ ⟨X, h⟩

theorem Low.of_iso {X Y : (lines r).Large R} (h : Low s θ X) (e : X ≅ Y) : Low s θ Y := ⟨(isFin _).prop_of_iso e h.1, h.2.of_iso (ObjectProperty.isoMk _ e)⟩

theorem Low.turn {X : (lines r).Large R} (h : Low s θ X) {a : Fin r → ℤ} (l : ∀ i, |a i| ≤ s.v + 1) : Low s (θ + π) (((lines r).twist R a).obj X) :=
  ⟨KeepsFin.fin h.1, ((s.turns_twist R (M := s.v + 1) l).1 h.2).mono (by
    have := s.le; have := pi_gt_three; push_cast; rw [div_self (by positivity)]; linarith)⟩

theorem Low.twist {X : (lines r).Large R} (h : Low s θ X) {a : Fin r → ℤ} (l : 0 ≤ a) : Low s θ (((lines r).twist R a).obj X) := by
  let S : AddSubmonoid (Fin r → ℤ) := ⟨⟨{a | ∀ X : (lines r).Large R, Low s θ X → Low s θ (((lines r).twist R a).obj X)},
    fun {a b} p q X h => (q _ (p X h)).of_iso (((lines r).twistAdd R a b _ (by simp [add_comm])).app X)⟩, fun X h => h.of_iso (((lines r).twistZero R).app X).symm⟩
  have this (i) : Pi.single i 1 ∈ S := fun X h => by
    have p := h.turn (a := -Pi.single i 1) fun j => by simp [Pi.single_apply]; grind
    have := preservesBinaryBiproducts_of_preservesBiproducts (isFin ((lines r).Large R)).ι
    have q : Low s θ (X ⊞ X) := Low.of_iso ⟨_, h.2.biprod h.2⟩ ((isFin _).ι.mapBiprod ..)
    have t : IsExt (D := (lines r).Mod R) ⟨_, p.1⟩ ⟨_, q.1⟩ ⟨_, KeepsFin.fin h.1⟩ := (isExt_map_iff (isFin _).ι).1 (Lines.koszul i X)
    exact ⟨_, t.rot.below₂ q.2 (p.2.shift 1)⟩
  lift a to Fin r → ℕ using l
  rw [show (fun i => (a i : ℤ)) = ∑ i, a i • Pi.single i 1 by ext; simp [Pi.single_apply]]
  exact (S.sum_mem (t := .univ) fun i _ => S.nsmul_mem (this i) (a i)) X h

theorem low_built {S : (lines r).Large R → Prop} {X} (h : Built S X) (a) (k : ∀ X, S X → Low s θ (((lines r).twist R a).obj X)) :
    Low s θ (((lines r).twist R a).obj X) := by
  induction h with
  | of h => exact k _ h
  | zero h => exact Low.of_iso ⟨_, Slicing.below.zero (isZero_zero ((lines r).Mod R))⟩ (((isFin _).ι.map_isZero (isZero_zero _)).iso (Functor.map_isZero _ h))
  | ext t _ _ p q =>
    replace t := t.map ((lines r).twist R a)
    obtain ⟨_, _, _, d⟩ := id t
    exact ⟨(isFin _).ext_of_isTriangulatedClosed₂ _ d p.1 q.1, IsExt.below₂ (A := (⟨_, p.1⟩ : (lines r).Mod R)) (C := ⟨_, q.1⟩) ((isExt_map_iff (isFin _).ι).1 t) p.2 q.2⟩
  | shift _ p => exact Low.of_iso ⟨_, p.2.shift 1⟩ (((isFin _).ι.commShiftIso (1 : ℤ)).app ⟨_, p.1⟩ ≪≫ ((((lines r).twist R a).commShiftIso (1 : ℤ)).app _).symm)
  | retract e _ p =>
    replace e := e.map ((lines r).twist R a)
    exact ⟨Axes.isFin_of_retract e p.1, p.2.retract ⟨ObjectProperty.homMk e.i, ObjectProperty.homMk e.r, ObjectProperty.hom_ext _ e.retract⟩⟩

variable (R s) in
abbrev ranks := gauge R s 0 fun _ : Unit × Fin 2 => 0

theorem centred : Centred s 0 (ranks R s) := centred_gauge fun _ => Nat.zero_le _

theorem ranks_eq {E E' : (space r).Mod R} (f : E ⟶ E') : (ranks R s).r f = 2 * ((s.lines R).rankFn 0).r ((Up R r).map f) := by
  have := rank_iso (((s.lines R).rankFn 0).comap (Up R r)) (Φ := Twist R r 0) (Ψ := 𝟭 _)
    (NatIso.ofComponents (fun X => ObjectProperty.isoMk _ (((space r).twistZero R).app X.obj)) fun f => ObjectProperty.hom_ext _ (((space r).twistZero R).hom.naturality f.hom)) f
  simpa [GaussianVarieties.Heart.gauge, sumRank] using this

theorem dim_low (start : s.b₀ = 0) {E : (space r).Mod R} (h : ∀ b ≥ 0, ∀ j ≥ 0, E.obj.hl b j = 0) : (ranks R s).dim E = 0 := by
  have := s.le; have := pi_gt_three
  rw [← (ranks R s).dim_iso (shiftNegShift E (1 : ℤ))]
  exact centred.below ((below_of_hl_eq_zero fun n _ j _ => (cohomologyLength_shift_obj ..).trans (h n (by omega) _ (by omega))).shifted 1)

variable (r) in
theorem exists_cut : ∃ M : ℕ, ∀ (s : Scale r) (q : ℕ) (e b : ℤ) (E : (space r).Mod R), s.b₀ = 0 → M ≤ e ∨ 0 < q ∧ M ≤ e + s.v → b + r < e →
    ∃ (Q : (space r).Mod R) (g : E ⟶ Q), (∀ a ≥ b, ∀ j > 0, Q.obj.hl a j = 0) ∧ (ranks R s).r (g⟦-1 + -(q : ℤ)⟧') = 0 ∧
      ((ranks R s).comap (Twist R r e)).r g = ((ranks R s).comap (Twist R r e)).dim E := by
  obtain ⟨M, built⟩ := Axes.exists_built_up_push r
  refine ⟨M, fun s q e b E start l o => ?_⟩
  have := s.le; have := pi_gt_three; have : 0 ≤ q * π := by positivity
  have cut := (s.lines R).isCut (-(π / 2) - q * π) ((Up R r).obj E)
  let B := (s.lines R).lo (-(π / 2) - q * π) ((Up R r).obj E)
  let A := (FinPart.map ((lines r).toSpace.push R)).obj B
  obtain ⟨a, u, w⟩ : ∃ (a : A ⟶ E) (u : B ⟶ _), u ≫ (Up R r).map a = (s.lines R).loι _ _ :=
    ⟨ObjectProperty.homMk (((Axes.upAdj r R).homEquiv _ _).symm ((s.lines R).loι _ ((Up R r).obj E)).hom), ObjectProperty.homMk ((Axes.upAdj r R).unit.app _),
      ObjectProperty.hom_ext _ (((Axes.upAdj r R).homEquiv _ _).apply_symm_apply _)⟩
  obtain ⟨C, c, t⟩ := IsTri.cone a
  obtain ⟨Q, f, harmless, conn, -⟩ := (FormsAsCovers.Hall.Angles.Free.exists_connective (space r) (b + r)).choose_spec R C
  refine ⟨Q, c ≫ f, fun a _ => conn a (by simpa), ?_, (FormsAsCovers.Hall.Angles.RankFn.comp_inj _ _ (harmless.inj ⟨fun Y h => ?_, fun a W _ _ j l => ?_⟩)).trans
    (FormsAsCovers.Hall.Angles.RankFn.inj _ t ?_)⟩
  · obtain ⟨v, k⟩ := cut.1.desc ((Up R r).map (c ≫ f)) (by rw [← w, Category.assoc, ← Functor.map_comp, t.zero_assoc]; simp)
    rw [ranks_eq]
    refine mul_eq_zero_of_right _ ((rank_iso _ ((Up R r).commShiftIso (-1 + -(q : ℤ))) _).trans (le_antisymm ?_ (FormsAsCovers.Hall.Angles.RankFn.nonneg ..)))
    rw [Functor.comp_map, ← k, Functor.map_comp]
    exact (FormsAsCovers.Hall.Angles.RankFn.left ..).trans ((FormsAsCovers.Hall.Angles.RankFn.le_tgt ..).trans_eq ((dim_rankFn ..).trans
      ((s.lines R).rk_of_above (a := π / 2) (cut.3.shift _ (by push_cast; linarith)))))
  · rw [FormsAsCovers.Hall.Angles.RankFn.comap_dim]; exact dim_low start fun n _ j l => (cohomologyLength_twist₂ ..).trans (h _ (by simp; omega) j l)
  · rw [FormsAsCovers.Hall.Angles.RankFn.comap_dim]
    exact centred.above (above_of_hl_eq_zero (j := 1) fun n _ i _ => (cohomologyLength_twist₂ ..).trans ((cohomologyLength_shift_obj ..).trans (cohomologyLength_of_obj_eq_zero _ _ (.inl (by omega)))))
  rw [FormsAsCovers.Hall.Angles.RankFn.comap_dim, ← FormsAsCovers.Hall.Angles.RankFn.r_id, ranks_eq, CategoryTheory.Functor.map_id]
  refine mul_eq_zero_of_right _ ((dim_rankFn ..).trans ((s.lines R).rk_of_below (a := -(π / 2)) ((low_built (built R B.obj) (e • 1) ?_).2.of_iso (upTwist e A))))
  rintro _ ⟨p, a, small, rfl⟩
  have h : Low s (-(π / 2) - q * π) (((Lines.perm p).push R).obj B.obj) := ⟨_, ((Lines.turns_perm s.point p).1 cut.2).mono⟩
  refine Low.of_iso ?_ (((lines r).twistAdd R a (e • 1) (a + e • 1) (by simp [add_comm])).app _).symm
  obtain l | ⟨pos, l⟩ := l
  · exact Low.twist ⟨_, h.2.mono⟩ fun i => by have := small i; simp; grind
  have : 1 * π ≤ q * π := by gcongr; exact_mod_cast pos
  replace h := h.turn (a := fun _ => -s.v) (by simp)
  exact (Low.twist (a := a + e • 1 + fun _ : Fin r => (s.v : ℤ)) ⟨_, h.2.mono⟩ fun i => by have := small i; simp; grind).of_iso (((lines r).twistAdd R _ _ _ (by ext; simp)).app _)

end Arakelov.Theta.Exist
