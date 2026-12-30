import Gln.GaussianModel.Ramanujan.Module.ProductOfLines.Defs

noncomputable section

namespace FormsAsCovers.Hall.Angles.OnLines

open CategoryTheory Limits RamanujanBound RamanujanBound.Lines RamanujanBound.Axes RamanujanBound.Axes.Large Real Finset
open scoped UpperHalfPlane

variable {r : ℕ} {R : Type} [Ring R] [BigLength R] {I : Finset (Fin r)} {j : Fin r} {t : Fin r → ℤ}
  {D : Type*} [Category D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
  {T : Type*} [Category T] [Preadditive T] [HasZeroObject T] [HasShift T ℤ] [∀ n : ℤ, (shiftFunctor T n).Additive] [Pretriangulated T]

theorem exists_adds [IsTriangulated D] [IsTriangulated T] {ι : D → (lines r).Mod R} {κ : T → (lines r).Mod R} {τ : (Fin r → ℍ) → Stability T}
    {i : T ⥤ D} {U : D ⥤ T} {s : D ⥤ D} [i.Full] [i.Faithful] [U.CommShift ℤ] [U.IsTriangulated] [s.CommShift ℤ] [s.IsTriangulated]
    [s.IsEquivalence] (h : IsFamily (I.erase j) κ τ) (m : j ∈ I) (L : IsLine i U s) (S : ∀ E, Splits j (ι E) (κ (U.obj (s.obj E))) (κ (U.obj E)))
    (c : ∀ {ρ : Slicing D} {ε}, ρ.Turns (standard r R) ι ε → ρ.Complete fun E => ‖ι E‖) : ∃ σ, IsFamily I ι σ ∧ ∀ z, (σ z).Adds (τ z) U s (z j) := by
  have ex (ρ : Set.range τ) (w : ℍ) : ∃ σ : Stability D, σ.Adds ρ.1 U s w := by
    obtain ⟨_, z, rfl⟩ := ρ
    have c := c (ρ := L.glue (τ z)) ⟨.mono (fun _ E b => (S E).isBelow (h.raises z b.1) (h.raises z b.2)) (le_max_left _ _),
      .mono (fun _ E b => (S E).isAbove (h.lowers z b.1) (h.lowers z b.2)) (le_max_right _ _)⟩
    have n := (τ z).isNorm
    have N : IsNorm fun E => (τ z).mass ((s ⋙ U).obj E) + (τ z).mass (U.obj E) := by
      refine ⟨fun t => by linarith [n.le_add (t.map (s ⋙ U)), n.le_add (t.map U)], fun A => ?_, ?_⟩
      · exact congrArg₂ _ ((n.iso (((s ⋙ U).commShiftIso (1 : ℤ)).app A)).trans (n.shift_one _))
          ((n.iso ((U.commShiftIso (1 : ℤ)).app A)).trans (n.shift_one _))
      · intro A
        rw [add_eq_zero_iff_of_nonneg (n.nonneg _) (n.nonneg _), n.eq_zero, n.eq_zero]
        exact ⟨fun h => L.isZero h.1 h.2, fun h => ⟨(s ⋙ U).map_isZero h, U.map_isZero h⟩⟩
    obtain ⟨C, p, k⟩ := exists_total_le r
    have q := massBound_pos (I.erase j) z
    refine (Slicing.pair (L.turns₀ _) (L.turns₁ _) (c.of_le (c := C * massBound (I.erase j) z) (c' := C * massBound (I.erase j) z) N
      (fun E => ?_) fun E => ?_) (w.im_pos.trans_le (im_le_norm' w)) (w.im_pos.trans_le (im_le_norm w))
      ((low_neg w).le.trans (top_nonneg w)) (top_lt w)).imp fun _ h => h.1 <;> rw [Functor.comp_obj]
    · linear_combination (k R (ι E)).2 + C * ((S E).total_eq + (h.mass z (U.obj (s.obj E))).2 + (h.mass z (U.obj E)).2)
    · linear_combination massBound (I.erase j) z * ((k R (ι E)).1 - (S E).total_eq) + (h.mass z (U.obj (s.obj E))).1 + (h.mass z (U.obj E)).1
  choose σ a using ex
  refine ⟨fun z => σ ⟨τ z, z, rfl⟩ (z j), h.add m S (fun z => a ⟨τ z, z, rfl⟩ _) fun e => ?_, fun z => a ⟨τ z, z, rfl⟩ _⟩
  simp only [e j m, h.congr fun i m => e i (mem_of_mem_erase m)]

def Positive (σ : (Fin r → ℍ) → Stability (Lines.Part R I)) : Prop := ∀ (k : Fin r → ℕ) (z) (E : Lines.Part R I),
  (∀ a : Fin r → ℤ, (∀ i ∉ I, a i = 1) → ∀ n, (n < 0 ∨ ∃ i ∈ I, a i + k i = 0) → E.obj.obj.hl a n = 0) → ∀ θ < 0, (σ z).above θ E

theorem cohomologyLength_eq_zero_of_eq_one_off {E : Lines.Part R I} {a n} (m : a ∈ box r 0) (h : (∀ i ∉ I, a i = 1) → E.obj.obj.hl a n = 0) : E.obj.obj.hl a n = 0 :=
  by_contra fun c => c (h fun i k => (Lines.mem_box.1 m i).resolve_left fun z => c (E.2 i k a z n))

theorem positive_base : Positive fun _ => base r R := fun _ _ _ h _ l => standard_above.2 fun a m n k =>
  cohomologyLength_eq_zero_of_eq_one_off m fun e => h a e n (.inl (Int.cast_lt_zero.1 (neg_of_mul_neg_left (k.trans_lt l) pi_pos.le)))

theorem Positive.add (m : j ∈ I) {τ} {σ : (Fin r → ℍ) → Stability (Lines.Part R I)} {U : Lines.Part R I ⥤ Lines.Part R (I.erase j)} [U.CommShift ℤ]
    [U.IsTriangulated] (p : Positive τ) (h : IsFamily (I.erase j) (fun E : Lines.Part R (I.erase j) => E.obj) τ)
    (L : IsLine (Part.incl R I j) U (Part.lower R m)) (S : ∀ E, Splits j E.obj (U.obj ((Part.lower R m).obj E)).obj (U.obj E).obj)
    (add : ∀ z, (σ z).Adds (τ z) U (Part.lower R m) (z j)) : Positive σ := by
  intro k z E v θ l
  induction e : k j generalizing k z E with
  | zero =>
    refine (add z).above (.zero (.of_full_of_faithful_of_isZero (along R _).ι _ (isZero_of_box fun a b n => cohomologyLength_eq_zero_of_eq_one_off b fun o => ?_)))
      (p k z _ (fun a o n w => ?_) _ (by linarith [top_nonneg (z j)]))
    · rw [(S E).eq₀ a (o j (by simp))]
      exact v _ (by simp [Pi.single_apply]; grind) n (.inr ⟨j, m, by simp [e, o j]⟩)
    · rw [(S E).eq₁ a (o j (by simp))]
      exact v a (by grind) n (w.imp_right (.imp fun _ u => ⟨mem_of_mem_erase u.1, u.2⟩))
  | succ n ih =>
    have := add (Function.update z j ((1 : ℝ) +ᵥ z j))
    rw [h.congr (z' := z) fun i m => Function.update_of_ne (ne_of_mem_erase m) .., Function.update_self] at this
    rw [(add z).eq_comap L this]
    refine ih (Function.update k j n) _ ((Part.lower R m).obj E) (fun a o c w => ?_) (by simp)
    refine (congr_fun (cohomologyLength_twist_lines ..) c).trans (v _ (fun i u => ?_) c (w.imp_right (.imp fun i u => ⟨u.1, ?_⟩))) <;> simp [Pi.single_apply] <;> grind

variable (R I t) in
structure Component where
  C : (lines r).Mod R ⥤ Lines.Part R I
  [shift : C.CommShift ℤ]
  [tri : C.IsTriangulated]
  L : Lines.Part R I ⥤ (lines r).Mod R
  [full : L.Full]
  [faithful : L.Faithful]
  adj : L ⊣ C
  cohomologyLength_forward (E) (a : Fin r → ℤ) : (∀ i ∉ I, a i = 1) → (C.obj E).obj.obj.hl a = E.obj.hl (a + t)
  cohomologyLength_backward (E a) : (L.obj E).obj.hl a = E.obj.obj.hl (a + -t)

attribute [instance] Component.shift Component.tri Component.full Component.faithful

namespace Component

variable (r R) in
abbrev all : Component (r := r) R univ 0 where
  C := toPart r R
  L := (along R univ).ι
  adj := .mkOfHomEquiv { homEquiv A E := (InducedCategory.homEquiv (X := A) (Y := (toPart r R).obj E)).symm }
  cohomologyLength_forward := by simp
  cohomologyLength_backward := by simp

variable (c : Component R I t) {m : j ∈ I} {U : Lines.Part R I ⥤ Lines.Part R (I.erase j)} [U.CommShift ℤ] [U.IsTriangulated]
  (l : IsLine (Part.incl R I j) U (Part.lower R m)) (S : ∀ E, Splits j E.obj (U.obj ((Part.lower R m).obj E)).obj (U.obj E).obj)

abbrev one : Component R (I.erase j) t where
  C := c.C ⋙ U
  L := Part.incl R I j ⋙ c.L
  adj := l.adj.comp c.adj
  cohomologyLength_forward E a h := ((S _).eq₁ a (h j (by simp))).trans (c.cohomologyLength_forward E a (by grind))
  cohomologyLength_backward _ := c.cohomologyLength_backward _

abbrev zero : Component R (I.erase j) (t - Pi.single j 1) where
  C := c.C ⋙ Part.lower R m ⋙ U
  L := (Part.incl R I j ⋙ (Part.lower R m).inv) ⋙ c.L
  adj := (l.adj.comp (Part.lower R m).asEquivalence.symm.toAdjunction).comp c.adj
  cohomologyLength_forward E a h := ((S _).eq₀ a (h j (by simp))).trans ((c.cohomologyLength_forward E _ (by simp [Pi.single_apply]; grind)).trans (congrArg _ (by abel)))
  cohomologyLength_backward E a := funext fun n => by
    refine .trans ?_ (cohomologyLength_congr₂ (((along R I).ι ⋙ (isFin _).ι).mapIso ((Part.lower R m).asEquivalence.counitIso.app ((Part.incl R I j).obj E))) ..)
    refine congr_fun ((c.cohomologyLength_backward _ a).trans (.trans (congrArg _ ?_) (cohomologyLength_twist_lines (-Pi.single j 1) (a + -(t - Pi.single j 1)) _).symm)) n
    abel

theorem exists_lift {E A B} {f : A ⟶ c.C.obj E} {g : _ ⟶ B} (s : IsTri f g) :
    ∃ (Y : _) (u : E ⟶ Y) (e : B ≅ c.C.obj Y), g ≫ e.hom = c.C.map u ∧ ‖Y‖ ≤ ‖c.L.obj A‖ + ‖E‖ := by
  obtain ⟨f, rfl⟩ := (c.adj.homEquiv A E).surjective f
  obtain ⟨Y, u, k⟩ := IsTri.cone f
  obtain ⟨e, w⟩ := s.cone_unique ((k.map c.C).iso_comp (c.adj.unit.app A))
  exact ⟨Y, u, e, w, FinPart.isNorm.le₃ k.isExt⟩

theorem isBelow {σ} (h : IsFamily I (fun E : Lines.Part R I => E.obj) σ) (p : ∀ i, (if i ∈ I then 0 else -1) ≤ t i) (z) {E : (lines r).Mod R} {k : ℤ}
    (v : ∀ b ≥ 0, ∀ n > k, E.obj.hl b n = 0) : (σ z).below (k * π + ∑ i ∈ I, top (z i)) (c.C.obj E) := by
  refine (σ z).below_iff.2 fun B b => (Perp.map_iff (along R I).ι).1 (Slicing.below.perp (σ := standard r R) (a := k * π) ?_ (h.lowers z b))
  refine standard_below.2 fun a m n l => cohomologyLength_eq_zero_of_eq_one_off m fun e => ?_
  rw [c.cohomologyLength_forward E a e]
  refine v _ (fun i => ?_) n (Int.cast_lt.1 (lt_of_mul_lt_mul_right l pi_pos.le))
  have := Lines.mem_box.1 m i
  have := p i
  simp; grind

end Component

theorem exists_norm_le (t : Fin r → ℤ) : ∃ C : ℕ, ∀ (R : Type) [Ring R] [BigLength R] (A E : (lines r).Mod R),
    (∀ a ∈ box r 0, ∀ n, A.obj.hl a n ≤ E.obj.hl (a + t) n) → ‖A‖ ≤ C * ‖E‖ := by
  obtain ⟨C, p, h⟩ := exists_total_le r
  choose D k using exists_sizeAt_le (r := r)
  refine ⟨⌈C * ∑ a ∈ box r 0, D (a + t)⌉₊, fun R _ _ A E l => ?_⟩
  have := FinPart.norm_nonneg E
  grw [← Nat.le_ceil, (h R A).2, mul_assoc, sum_mul, total]
  gcongr with a m
  exact (ENNReal.toReal_mono (tsum_ne_top _ _) (ENNReal.tsum_le_tsum (l a m))).trans (k _ R E)

variable (I t) in
theorem exists_lift_cut (z) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (R : Type) [Ring R] [BigLength R] (c : Component R I t) (σ), IsFamily I (fun E : Lines.Part R I => E.obj) σ →
    ∀ E θ, ∃ (Y : _) (u : E ⟶ Y) (e : _ ≅ _), (σ z).hiπ θ (c.C.obj E) ≫ e.hom = c.C.map u ∧ ‖Y‖ ≤ C * ‖E‖ := by
  obtain ⟨C, p, h⟩ := exists_total_le r
  obtain ⟨A, a⟩ := exists_norm_le (-t)
  obtain ⟨B, b⟩ := exists_norm_le t
  have := massBound_pos I z
  refine ⟨A * B * (C * massBound I z) ^ 2 + 1, by positivity, fun R _ _ c σ f E θ => ?_⟩
  obtain ⟨Y, u, e, w, l⟩ := c.exists_lift ((σ z).isTri θ (c.C.obj E))
  refine ⟨Y, u, e, w, ?_⟩
  grw [l, a R (c.L.obj _) _ fun a _ n => (congr_fun (c.cohomologyLength_backward _ a) n).le, (h R ((σ z).lo θ _).obj).2, (f.mass z _).2, Stability.mass_lo_le, (f.mass z _).1,
    (h R _).1, b R (c.C.obj E).obj E fun a m n => le_of_not_gt fun k => (zero_le.trans_lt k).ne' (cohomologyLength_eq_zero_of_eq_one_off m fun o => (k.ne' (congr_fun (c.cohomologyLength_forward E a o) n)).elim)]
  linarith

end FormsAsCovers.Hall.Angles.OnLines
