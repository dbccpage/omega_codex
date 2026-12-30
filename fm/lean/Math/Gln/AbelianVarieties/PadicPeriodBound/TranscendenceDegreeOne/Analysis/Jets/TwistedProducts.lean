import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Analysis.Jets.JetsAtReading
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Heights.ComplexPlace.ComplexModules
import Gln.AbelianVarieties.PadicPeriodBound.JetModuleSystems.ModuleSystems.Main

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace TranscendenceDegreeOne.E
open AbcFoundations HCone HeightLimitLattices HeightLimitLattices.Gr HeightLimitLattices.WF FiniteLengthSystem PeriodBoundConeSystems JetModuleSystems Classical
open PeriodBoundJetGap (Fld)
open MumfordTateTateForms.N (Up Lo mx Tri)
open JetModuleSystems.S MumfordTateTateForms.LG MumfordTateTateForms.LG.Raw
section
variable {b : Base} {R G : ℕ → Type} [∀ j, CommRing (R j)] [∀ j, Group (G j)] {S : UltrafilterModuleSystem b R G} {ι κ ι' κ' : ExponentialSizeIndexSets b} {C : ℝ}
theorem rel_mp {j} (l : (card (ι.ι j) : ℝ) ≤ C * card (κ.ι j)) (θ : Matrix (κ.ι j) (ι.ι j) (R j)) (x y) : ValLat.rel (S.mp θ x) (S.mp θ y) ≤ C * ValLat.rel x y := by
  have a := length_eq_map_add_ker θ (S.e (x ⊔ y))
  have c := length_eq_map_add_ker θ (S.e y)
  have m : S.e y ≤ S.e (x ⊔ y) := S.e.monotone le_sup_right
  have d := sub_length_mono (inf_le_inf_right (PP.Sub.comap θ ⊥) m)
  rw [ValLat.rel_eq_sup, ValLat.rel_eq_sup, ← S.mp_sup, S.val_e, S.val_e, S.val_e, S.val_e, S.e_mp, S.e_mp, ← mul_sub, ← mul_sub, ← mul_assoc]
  exact mul_le_mul (by rwa [← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ (κ.pos j) (ι.pos j), one_mul]) (by linarith)
    (sub_nonneg.2 (sub_length_mono (PP.Sub.map_mono _ m))) (mul_nonneg (pos_of_mul_pos_left ((ι.pos j).trans_le l) (κ.pos j).le).le (inv_pos.2 (ι.pos j)).le)
theorem rel_cls (l : ∀ᶠ j in (b.U : Filter ℕ), (card (ι.ι j) : ℝ) ≤ C * card (κ.ι j)) (θ : Mat R κ ι) (x y : ∀ j, S.T ι j) :
    ValLat.rel ((S.U κ).cls fun j => S.mp (θ j) (x j)) ((S.U κ).cls fun j => S.mp (θ j) (y j)) ≤ C * ValLat.rel ((S.U ι).cls x) ((S.U ι).cls y) :=
  le_of_tendsto_of_tendsto ((S.U κ).tendsto_rel _ _) (((S.U ι).tendsto_rel _ _).const_mul C) (l.mono fun _ l => rel_mp l _ _ _)
theorem le_rel {N : Type} [RkLat N] {x y : N} (h : ValLat.rel x y ≤ 0) : x ≤ y := sup_eq_right.1 (ValLat.eq_of_d1 (by
  rw [ValLat.d1_eq, ValLat.rel_of_le (le_sup_right (a := x)), add_zero, ValLat.rel_eq_sup, sup_right_idem, ← ValLat.rel_eq_sup]
  exact h.antisymm (ValLat.rel_nonneg _ _)))
theorem img_step (l : ∀ᶠ j in (b.U : Filter ℕ), (card (ι.ι j) : ℝ) ≤ C * card (κ.ι j)) {θ : Mat R κ ι} {θ' : Mat R ι κ} {𝒱 𝒱' x y}
    (e : ∀ᶠ j in (b.U : Filter ℕ), θ j * θ' j = 1 ∧ (1, θ j) ∈ 𝒱 j ∧ (1, θ' j) ∈ 𝒱' j) (h : S.Into 𝒱 x y) (h' : S.Into 𝒱' y x) (a : ℝ) :
    ∃ u, (S.U ι).cls u = x.step a ∧ ((S.U κ).cls fun j => S.mp (θ j) (u j)) = y.step a := by
  obtain ⟨u, v, p, q, r⟩ := (UltrafilterModuleSystem.into_iff.1 h a).eq
  obtain ⟨v', u', q', p', r'⟩ := (UltrafilterModuleSystem.into_iff.1 h' a).eq
  refine ⟨u, p, le_antisymm (q ▸ S.cls_le ((e.and r).mono fun j a => ?_)) (le_trans (q' ▸ S.cls_le ((e.and r').mono fun j a => ?_))
    (le_rel ((rel_cls l θ u' u).trans (by rw [p, p', ValLat.rel_of_le le_rfl, mul_zero]))))⟩
  · simpa only [S.e_mp, rnR, (S.a j).one] using a.2 _ a.1.2.1
  · have := PP.Sub.map_mono (θ j) (a.2 _ a.1.2.2)
    rwa [rnR, (S.a j).one, PP.Sub.map_map, a.1.1, PP.Sub.map_one, ← S.e_mp] at this
theorem quasiInvertible_of_summand {t : Mat R κ ι} {t' : Mat R κ' ι'} (q : S.AsymptoticMatrixCondition t) (s : ι'.Sim κ') (p : 0 < C) (h : ∀ᶠ j in (b.U : Filter ℕ), (card (ι.ι j) : ℝ) ≤ C * card (ι'.ι j) ∧
    ∃ (u : Matrix (ι'.ι j) (ι.ι j) (R j)) (u' : Matrix (ι.ι j) (ι'.ι j) (R j)) (w : Matrix (κ.ι j) (κ'.ι j) (R j)), u * u' = 1 ∧ w * t' j = t j * u') : S.AsymptoticMatrixCondition t' :=
  UltrafilterModuleSystem.AsymptoticMatrixCondition.iff.2 ⟨s, (UltrafilterModuleSystem.AsymptoticMatrixCondition.iff.1 q).2.of_abs C p (h.mono fun j ⟨l, u, u', w, e, f⟩ => by
    have a := (S.rk_mul u' u).2.1
    have c := (S.rk_mul (t' j) w).2.1
    have d := (S.rk_mul u' (t j)).2.2
    rw [e, S.rk_one] at a
    rw [f] at c
    have z := sub_nonneg.2 (S.rk_le (t j)).1
    rw [abs_of_nonneg z, abs_of_nonneg (sub_nonneg.2 (S.rk_le _).1)]
    nlinarith [mul_le_mul (show card (ι'.ι j) - S.rk (t' j) ≤ card (ι.ι j) - S.rk (t j) by linarith) l (ι.pos j).le z])⟩
end
section
variable {A : Arith} {dg : Degree A} {b : Base} {F : Fld} {W : BoundedHeightWordSystem dg b F} {ι κ : ExponentialSizeIndexSets b} {H : ℕ → ℝ} {C : ℝ}
open GK in
theorem low_image_of_card_le (θ : Mat (fun j => 𝓞 (F.L j)) κ ι) (C₀ : ℝ) (h : Bud b H) (q : ∀ᶠ j in (b.U : Filter ℕ), (card (ι.ι j) : ℝ) ≤ C * card (κ.ι j))
    (s : ∀ᶠ j in (b.U : Filter ℕ), HasEntriesOfHouseLe (C₀ * H j) (θ j)) : W.Lw H fun j (_ : Unit) => W.L.mp (PeriodBoundConeSystems.up (θ j)) := by
  obtain ⟨T, ⟨C', H', Fl⟩, -⟩ := head.2.2.2 A dg
  obtain ⟨c, ⟨hc, hc'⟩, c0⟩ := (((eventually_size_bound_atTop W.small ι).and (eventually_size_bound_atTop W.small κ)).and (eventually_ge_atTop 0)).exists
  have D := mul_nonneg (zero_le_one.trans H'.one_le) c0
  have k := abs_nonneg C₀
  refine fun a => ⟨C * |a| + |C₀| + 19 * (C + 1) * C' * c, ?_⟩
  filter_upwards [hc, hc', s, q] with j u u' s n _ x hx
  rw [low W h] at hx ⊢
  obtain ⟨p, p'⟩ := H_le h j
  rw [e_mp]
  have l := mapL T H' (Fl _) (head.2.2.1 _) (heightBound_mono u le_rfl p) (heightBound_mono u' le_rfl p) (hs_abs s p') hx.1
  have m := mul_le_mul_of_nonneg_left (Wa.subobject_length_le_card₂ ((W.L.e x).map (ratM (PeriodBoundConeSystems.up (θ j))) : A.M.Sub _)) (mul_nonneg k p')
  have t := mul_le_mul_of_nonneg_left (two (X := B (F.L j)) ((one_mul _).trans_le n)) p'
  have r := mul_le_mul (le_abs_self a) t (by positivity) (abs_nonneg a)
  exact ⟨Arith.word_map _ hx.1, by linarith [hx.2, mul_le_mul_of_nonneg_left t D]⟩
theorem img_low (m : LevelwiseModuleStructure W.L) (θ : Mat (fun j => 𝓞 (F.L j)) κ ι) (C₀ : ℝ) (h : Bud b H) (p : 0 < C) (q : ∀ᶠ j in (b.U : Filter ℕ), (card (ι.ι j) : ℝ) ≤ C * card (κ.ι j))
    (s : ∀ᶠ j in (b.U : Filter ℕ), HasEntriesOfHouseLe (C₀ * H j) (θ j)) {θ' : Mat F.L ι κ} {𝒱 𝒱' x y} (e : ∀ᶠ j in (b.U : Filter ℕ), PeriodBoundConeSystems.up (θ j) * θ' j = 1 ∧
      (1, PeriodBoundConeSystems.up (θ j)) ∈ 𝒱 j ∧ (1, θ' j) ∈ 𝒱' j) (i : m.ms.Into 𝒱 x y) (i' : m.ms.Into 𝒱' y x) (k : x ∈ W.K H ι) : y ∈ W.K H κ := fun a ε z => by
  obtain ⟨u, e₁, e₂⟩ := img_step q e i i' a
  obtain ⟨_, ⟨u', c, rfl, l⟩, d⟩ := k a (ε / C) (by positivity)
  obtain ⟨c', l'⟩ := low_image_of_card_le (W := W) θ C₀ h q s c
  refine ⟨_, ⟨_, c', rfl, (l.and l').mono fun j a => a.2 () _ a.1⟩, ?_⟩
  have r := rel_cls (S := m.ms) q (fun j => PeriodBoundConeSystems.up (θ j)) u u'
  have r' := rel_cls (S := m.ms) q (fun j => PeriodBoundConeSystems.up (θ j)) u' u
  rw [e₁, e₂] at r r'
  rw [lt_div_iff₀ p, ValLat.d1_eq] at d
  rw [ValLat.d1_eq]
  exact lt_of_le_of_lt (by linarith [r, r']) d
variable {et : ℕ → ℝ} {t t' : ComplexMatrixFamily κ ι}
theorem Tame.congr (h : Tame et t) (e : ∀ᶠ j in (b.U : Filter ℕ), t j = t' j) : Tame et t' :=
  ⟨h.1, h.2.imp fun _ h ε p => ((h ε p).and e).mono fun _ a => a.2 ▸ a.1⟩
theorem tame_ent {t t' : ComplexMatrixFamily ι ι} (B : Bud b et) (h : ∀ᶠ j in (b.U : Filter ℕ), t' j * t j = 1 ∧ ∀ x y, ‖t j x y‖ ≤ Real.exp (C * et j) ∧ ‖t' j x y‖ ≤ Real.exp (C * et j)) :
    Tame et t := by
  obtain ⟨c, s⟩ := ι.small
  refine ⟨ExponentialSizeIndexSets.Sim.refl ι, C + 2 * |c|, fun ε p => (h.and s).mono fun j ⟨⟨e, a⟩, s⟩ => ?_⟩
  have z := (mul_pos p (ι.pos j)).le
  have := mul_le_mul (le_abs_self c) (GK.H_le B j).1 (zero_le_one.trans (b.ge j)) (abs_nonneg c)
  have u := (MumfordTateTateForms.N.up_of_entries fun x y => (a x y).2).mul (t j)
  rw [e, Matrix.one_mul] at u
  exact ⟨(MumfordTateTateForms.N.up_of_entries fun x y => (a x y).1).mono z (by linarith), u.mono z (by linarith)⟩
theorem Tame.mul {μ : ExponentialSizeIndexSets b} {s : ComplexMatrixFamily μ κ} (h' : Tame et s) (h : Tame et t) : Tame (ι := ι) (κ := μ) et fun j => s j * t j := by
  obtain ⟨a, c, h⟩ := h
  obtain ⟨a', c', h'⟩ := h'
  refine ⟨ExponentialSizeIndexSets.Sim.trans a a', c' + c, fun ε p => ?_⟩
  filter_upwards [h (ε / 3) (by positivity), h' (ε / 3) (by positivity), ExponentialSizeIndexSets.Sim.le a] with j u u' l
  have v := u'.1.mul (t j)
  have v' := u'.2.mul (t j)
  rw [Matrix.one_mul] at v v'
  exact ⟨(v.trans u.1).mono (by nlinarith [l.1]) (by linarith), (u.2.trans v').mono (by nlinarith [l.1]) (by linarith)⟩
end
variable {K₀ : IntermediateField ℚ ℂ} {n g : ℕ} {Φ : Raw K₀ n g} {K : IntermediateField ℚ ℂ} [NumberField K] {A : Arith} {l k δ : ℕ} {Ax : Type} [Fintype Ax]
  [DecidableEq Ax] {c : Cx A Φ K l k δ Ax} {ι κ ν μ : ExponentialSizeIndexSets c.b}
namespace Cx
variable {et : ℕ → ℝ} {t t' : ComplexMatrixFamily ι ι} {C : ℝ}
theorem tw_ent (B : Bud c.b et) (h : ∀ᶠ j in c.UU, t' j * t j = 1 ∧ ∀ x y, ‖t j x y‖ ≤ Real.exp (C * et j) ∧ ‖t' j x y‖ ≤ Real.exp (C * et j)) : IsInvertibleWithSmallEntries et t :=
  ⟨tame_ent B h, (tame_ent B (h.mono fun _ a => ⟨mul_eq_one_comm.1 a.1, fun x y => (a.2 x y).symm⟩)).congr (h.mono fun _ a => (inv_eq_left_inv a.1).symm),
    h.mono fun _ a => .of_mul_eq_one_right _ a.1⟩
theorem IsInvertibleWithSmallEntries.mul (h : IsInvertibleWithSmallEntries et t) (h' : IsInvertibleWithSmallEntries et t') : IsInvertibleWithSmallEntries (ι := ι) et fun j => t j * t' j :=
  ⟨h.1.mul h'.1, (h'.2.1.mul h.2.1).congr (.of_forall fun _ => (Matrix.mul_inv_rev _ _).symm), (h.2.2.and h'.2.2).mono fun _ a => a.1.mul a.2⟩
end Cx

end TranscendenceDegreeOne.E
