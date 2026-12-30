import Gln.GaussianModel.Cohomology.Complexes.Support.TruncationWithSupports
import Gln.GaussianModel.Cohomology.Complexes.SheafComparison.Main
import Gln.GaussianModel.Ramanujan.Variety.GradedModule.Free

noncomputable section
namespace GaussianCohomology.Cut
open CategoryTheory Limits Function Filter Real RamanujanBound RamanujanBound.Variety Cx ZeroObject
open scoped ENNReal
set_option backward.isDefEq.respectTransparency false

variable {k : Type} [Field k] {X Y : Variety k} [X.Projective] [Y.Projective] {R : Type} [Ring R] [Norm R] [Neumann R] [Algebra k R]
  {E : Cx X R} {V W : X.Mod} {j : ℤ}

theorem Tensor.isTri_ker (T : Tensor E) (u : V ⟶ W) (n : X.Null (W ⧸ u.hom.range)) : IsTri (T.T.map (V.incl u.hom.ker)) (T.T.map u) := by
  have : IsIso (T.T.map (W.incl u.hom.range)) := (T.tri (W.shortExact_sub u.hom.range)).isIso_left.2 (T.null n)
  have := (T.tri (Mod.shortExact (u := V.incl u.hom.ker) (v := Mod.toImage u) Subtype.val_injective
    (fun m => Subtype.ext_iff.trans (Mod.exact_incl u m)) (Mod.toImage_surjective u))).comp_iso (T.T.map (W.incl u.hom.range))
  rwa [← Functor.map_comp] at this

theorem Tensor.isTri_onto (T : Tensor E) (u : V ⟶ W) (s : Surjective u.hom) : IsTri (T.T.map (V.incl u.hom.ker)) (T.T.map u) :=
  T.tri (Mod.shortExact Subtype.val_injective (Mod.exact_incl u) s)

theorem exists_cohomologyLength_le_mul_esize (a : X.G) : ∃ C : ℕ, ∀ {R : Type} [Ring R] [Norm R] [Neumann R] [Algebra k R] (E : Cx X R) (j), E.hl a j ≤ C * esize E :=
  ((polar X).axes.exists_tsum_cohomologyLength_le a).imp fun _ h R _ _ _ _ E j => ((polar X).cohomologyDim_toLarge E a j).ge.trans ((ENNReal.le_tsum j).trans (h R _))

theorem exists_cohomologyLength_tensor_le (V : X.Mod) [f : Module.Finite X.A V] (a : X.G) (n : ℕ) : ∃ C : ℕ, ∀ {R : Type} [Ring R] [Norm R] [Neumann R] [Algebra k R]
    {E : Cx X R} (T : Tensor E) {m : ℤ}, (∀ j > m, E.ExactAt j) → ∀ j > m + X.width + 1 - n, (T.T.obj V).hl a j ≤ C * esize E := by
  induction n generalizing V with
  | zero => exact ⟨0, fun T _ h j l => ((polar X).cohomologyLength_eq_zero_of_exactAt (fun i _ _ => T.exactAt h V i (by omega)) a).trans_le (by simp)⟩
  | succ n ih =>
    obtain ⟨_, d, u, s⟩ := V.exists_finite_free
    obtain ⟨C, h⟩ := ih (Mod.ker u)
    choose c b using fun i => exists_cohomologyLength_le_mul_esize (a + d i)
    refine ⟨∑ i, c i + C, fun {R _ _ _ _ E} T _ z j l => ?_⟩
    have e := (T.T ⋙ (polar X).toLarge R).mapIso (Mod.freeIsoPi d ≪≫ (Mod.biproductIso _).symm) ≪≫ Functor.mapBiproduct ..
    have : (T.T.obj (X.free d)).hl a j = ∑ i, E.hl (a + d i) j := by simpa [cohomologyLength_congr (T.twist _)] using Axes.Large.cohomologyLength_congr₂ e a j
    grw [cohomologyLength_right_le_add (T.isTri_onto u s).isExt, this, h T z (j + 1) (by omega), Finset.sum_le_sum fun i _ => b i E j]
    simp [add_mul, Finset.sum_mul]

theorem Derived.ExactAt.push {P : Cx Y R} (h : P.ExactAt j) (f : Map Y X) [f.Linear] [f.Affine] : ((Cx.push R f).obj P).ExactAt j :=
  (negligible X R).prop_of_iso ((Serre.homologyIso (repPushforwardFunctor R f) j).app P.cx).symm (negligible.push f h)

variable (f : Map Y X) [f.Linear] [Immersion f]

theorem exists_restrict (m n : ℤ) : ∃ C : ℕ, ∀ {R : Type} [Ring R] [Norm R] [Neumann R] [Algebra k R] {E : Cx X R} (T : Tensor E), isFin _ E →
    (∀ j > m, E.ExactAt j) → ∃ (K P G : Cx Y R) (η : E ⟶ (push R f).obj P), IsPull f η ∧ IsTri (T.T.map (X.O.incl (idealOf f)) ≫ T.unit.hom) η ∧
      IsExt K P G ∧ isFin _ K ∧ esize K ≤ C * esize E ∧ ∀ j > n, G.ExactAt j := by
  obtain ⟨C, _, S, r⟩ := exists_resolution Y 0 (m + X.width + 1) n
  choose a e using Immersion.deg (f := f)
  choose c b using fun p : Y.G × ℤ => exists_cohomologyLength_le_mul_esize (a p.1)
  choose c' b' using fun p : Y.G × ℤ => exists_cohomologyLength_tensor_le (X.O.sub (idealOf f)) (a p.1) (m + X.width + 1 - p.2).toNat
  refine ⟨C * ∑ p ∈ S, (c p + c' p), fun {R _ _ _ _ E} T fin z => ?_⟩
  obtain ⟨P, i, pull⟩ := T.pull f
  have t : IsTri (T.T.map (X.O.incl (idealOf f)) ≫ T.unit.hom) (T.unit.inv ≫ T.T.map (structureSheafUnit f) ≫ i.hom) :=
    (T.isTri_ker (structureSheafUnit f) Immersion.null).of_iso (.refl _) T.unit i (Category.id_comp _).symm
  have l (p : Y.G × ℤ) : P.hl p.1 p.2 ≤ (c p + c' p) * esize E := by
    grw [← e p.1, ← cohomologyLength_push f, cohomologyLength_right_le_add t.isExt, b p E, b' p T z _ (by omega), add_mul]
  obtain ⟨K, G, s, cell, size, d⟩ := r R P (fun _ _ j h => by
    rw [← e (_ • Y.pol), ← cohomologyLength_push f, ← cohomologyLength_congr i]; exact (polar X).cohomologyLength_eq_zero_of_exactAt (fun i _ _ => T.exactAt z _ i (by grind)) _)
    fun g j => ne_top_of_le_ne_top (ENNReal.mul_ne_top (by simp) fin.ne) (l (g, j))
  exact ⟨K, P, G, _, pull, t, s, cell.isFin, by grw [size, Finset.sum_le_sum fun p _ => l p]; simp [Finset.sum_mul, mul_assoc], fun j _ => d.exactAt (by grind)⟩

theorem Polar.Standard.exists_degree {v : ℕ} {σ : Stability (FiniteComplexes X R)} (h : (polar X).Standard (scale _ v) σ) (θ : ℝ) : ∃ m : ℤ,
    (∀ E, σ.below θ E → ∀ j > m, E.obj.ExactAt j) ∧ ∀ E, σ.above θ E → ∀ j ≤ m - (2 * X.width + 5 : ℕ), E.obj.ExactAt j := by
  have p := (le_div_iff₀ pi_pos).1 (Int.floor_le (θ / π))
  have q := (div_lt_iff₀ pi_pos).1 (Int.lt_floor_add_one (θ / π))
  refine ⟨⌊θ / π⌋ + X.width + 3, fun E b j l => h.exactAt_of_below b j ?_, fun E a j l => h.exactAt_of_above a j ?_⟩ <;>
    rify at l ⊢ <;> nlinarith [two_le_pi]

theorem eventually_perp (V : X.Mod) [f : Module.Finite X.A V] : ∀ᶠ v in atTop, ∀ {R : Type} [Ring R] [Norm R] [Neumann R] [Algebra k R] {σ : Stability (FiniteComplexes X R)},
    (polar X).Standard (scale _ v) σ → ∀ {E B : FiniteComplexes X R} {θ} (T : Tensor E.obj), σ.below θ E → σ.above (θ + 1 / 10) B → Perp (T.T.obj V) B.obj := by
  suffices ∀ n : ℕ, ∀ᶠ v in atTop, ∀ {R : Type} [Ring R] [Norm R] [Neumann R] [Algebra k R] {σ : Stability (FiniteComplexes X R)},
      (polar X).Standard (scale _ v) σ → ∀ {E B : FiniteComplexes X R} {θ} (T : Tensor E.obj), σ.below θ E → σ.above (θ + 1 / 10) B →
        ∀ m : ℤ, (∀ j > m, E.obj.ExactAt j) → (∀ j ≤ m - n, B.obj.ExactAt j) → Perp (T.T.obj V) B.obj from
    (this _).mono fun v H R _ _ _ _ σ h E B θ T b a => have ⟨m, p, q⟩ := h.exists_degree θ; H h T b a m (p E b) (q B a.mono)
  intro n
  induction n generalizing V with
  | zero => exact .of_forall fun _ _ _ _ _ _ _ _ _ _ _ T _ _ m p q => Derived.perp m (T.exactAt p V) fun j _ => q j (by omega)
  | succ n ih =>
    obtain ⟨_, d, u, s⟩ := V.exists_finite_free
    filter_upwards [ih (Mod.ker u), eventually_all.2 fun i => eventually_gentle (d i)] with v H g R _ _ _ _ σ h E B θ T b a m p q
    have e := T.T.mapIso (Mod.freeIsoPi d ≪≫ (Mod.biproductIso _).symm) ≪≫ Functor.mapBiproduct ..
    refine (T.isTri_onto u s).isExt.rot.perp_left (.of_iso (fun w => biproduct.hom_ext' _ _ fun i => ?_) e.symm (.refl _)) ((Perp.shift_iff 1).2 ?_)
    · exact ((FinPart.perp_iff.1 (((g i h).below b).perp a)).of_iso (T.twist (d i)).symm (.refl _) _).trans comp_zero.symm
    · exact (H h T b (a.shift (-1)) m p fun j _ => (Derived.exactAt_shift.2 (q _ (by omega))).of_iso (B.shiftIso (-1)).symm).of_iso (.refl _) (B.shiftIso _)

theorem Tensor.map_eq_zero (T : Tensor E) {n : ℕ} {d : Fin n → X.G} (u : X.free d ⟶ X.O) (h : ∀ m, u m ∈ ann (𝟙 E)) : T.T.map u = 0 := by
  have key {a : X.G} (v : X.O.twist a ⟶ X.O) (h : v 1 ∈ ann (𝟙 E)) : T.T.map v = 0 := by
    let s : X.Form := ⟨-a, v 1, v.map_mem (show 1 ∈ X.deg (-a + a) by simpa using X.one_mem)⟩
    have z := ((mem_ann (s := s)).1 h).eq (add_neg_cancel a)
    have := T.mul s (add_neg_cancel a) (v ≫ X.O.twistZero.inv) fun (m : X.A) => (congrArg v (mul_one m).symm).trans ((v.hom.map_smul m 1).trans (mul_comm m _))
    rw [CategoryTheory.Functor.map_id, Category.id_comp] at z
    rwa [z, comp_zero, Preadditive.IsIso.comp_right_eq_zero, Functor.map_comp, Preadditive.IsIso.comp_right_eq_zero] at this
  let e := Mod.biproductIso _ ≪≫ (Mod.freeIsoPi d).symm
  rw [← Preadditive.IsIso.comp_left_eq_zero (T.T.map e.hom), ← Functor.map_comp, ← Category.id_comp (e.hom ≫ u), ← biproduct.total,
    Preadditive.sum_comp, Functor.map_sum]
  exact Finset.sum_eq_zero fun i _ => by rw [Category.assoc, Functor.map_comp, key (_ ≫ e.hom ≫ u) (h _), comp_zero]

theorem eventually_push : ∀ᶠ v in atTop, ∀ {R : Type} [Ring R] [Norm R] [Neumann R] [Algebra k R] {σ : Stability (FiniteComplexes X R)}, (polar X).Standard (scale _ v) σ →
    ∀ {E : FiniteComplexes X R} {θ}, σ.Between θ (θ + 1 / 10) E → idealOf f ≤ ann (𝟙 E.obj) → ∃ F, Nonempty (E ≅ (FinPart.map (push R f)).obj F) := by
  obtain ⟨_, d, u, s⟩ := (X.O.sub (idealOf f)).exists_finite_free
  filter_upwards [eventually_perp (X.O.sub (idealOf f)), eventually_perp (Mod.ker u),
    ((polar X).comap f (Immersion.polarises X.polarises_pol)).eventually_standard] with v p₀ p₁ ex R _ _ _ _ σ h E θ thin kill
  have := two_le_pi
  obtain ⟨τ, h'⟩ := ex R
  obtain ⟨m, lo, -⟩ := h.exists_degree (θ + 1 / 10)
  obtain ⟨n, -, hi⟩ := h.exists_degree (θ - 3 / 2)
  obtain ⟨T⟩ := nonempty_tensor (lo E thin.below)
  obtain ⟨K, P, G, η, -, t, ⟨i, _, t'⟩, fin, -, low⟩ := (exists_restrict f m (n - (2 * X.width + 6))).choose_spec T E.2 (lo E thin.below)
  obtain ⟨ρ, e⟩ := t.desc (𝟙 _) <| (T.isTri_onto u s).cancel_right
    ((Perp.shift_iff 1).2 ((p₁ h T thin.below (thin.above.shift (-1))).of_iso (.refl _) (E.shiftIso _))) <| by
      rw [Category.comp_id, ← Functor.map_comp_assoc, T.map_eq_zero _ fun m => kill (u m).2, zero_comp, comp_zero]
  obtain ⟨_, _, tρ⟩ := IsTri.cocone ρ
  obtain ⟨_, _, o, -⟩ := t.octahedral_cocone tρ (e ▸ IsTri.zero_id (isZero_zero _) _)
  obtain ⟨_, ti⟩ := (t'.map (push R f)).inv
  obtain ⟨N, _, tN⟩ := IsTri.cocone (ObjectProperty.homMk ((push R f).map i ≫ ρ) : (FinPart.map (push R f)).obj ⟨K, fin⟩ ⟶ E)
  obtain ⟨_, _, o', -⟩ := ti.octahedral_cocone tρ (FinPart.isTri_iff.1 tN)
  have cut : σ.Cuts (θ - 3 / 2) N _ E := ⟨tN.isExt, σ.below_iff.2 fun B a => FinPart.perp_iff.2 <| o'.isExt.perp_left
    (Derived.perp _ (fun j _ => Derived.exactAt_shift.2 ((low _ (by omega)).push f)) (hi B a)) <| o.isExt.rot.perp_left (.zero_left (isZero_zero _)) <|
      (Perp.shift_iff 1).2 ((p₀ h T thin.below (a.shift (-1))).of_iso (.refl _) (B.shiftIso _)), thin.above.mono⟩
  have turn := h.turns_push h' ((polar X).over_comap f _)
  have a := turn.above (τ.above_hi (θ - 1) ⟨K, fin⟩)
  have x := (((τ.isExt (θ - 1) ⟨K, fin⟩).map (FinPart.map (push R f))).hi_of_above (a.mono (θ := θ - 3 / 2))).1.iso₂ cut.hiIso
  exact ⟨_, x.nonempty_iso₂₃ (((turn.below (τ.below_lo (θ - 1) _)).hi _).isZero (x.above₁ thin.above a))⟩

end GaussianCohomology.Cut
