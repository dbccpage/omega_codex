import Gln.AbelianVarieties.PadicPeriodBound.JetModuleSystems.Truncation.OrthogonalDegrees
import Gln.AbelianVarieties.PadicPeriodBound.JetModuleSystems.ModuleSystems.FoundationStatement

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace JetModuleSystems
open AbcFoundations HCone HeightLimitLattices HeightLimitLattices.Gr HeightLimitLattices.WF FiniteLengthSystem PeriodBoundConeSystems
open PeriodBoundJetGap (Fld)
open MumfordTateTateForms.N (Rel Up Lo Sol mx Tri)
open PP Classical PeriodBoundGradedLattices.Gr PeriodBoundConeSystems.GB PeriodBoundConeSystems.Ga
namespace Ct
variable {A : Arith} {dg : Degree A}
section
variable {r : ℝ} {ι ν R : Type} [Fintype ι] [Fintype ν] [Fintype R] {ρ : ν → GG Name} {X Y : Obj A (ι × R)}
theorem copyObject_add_morphism (o : (X.add Y).IsAdmissibleObject) : Obj.Mor r 0 (cpO ρ (X.add Y)) ((cpO ρ X).add (cpO ρ Y)) := by
  refine morphism_of_reindex (admissibility_holds₂ o) (Sum.elim (fun p : X.ι × ν => (Sum.inl p.1, p.2)) fun p : Y.ι × ν => (Sum.inr p.1, p.2)) (fun x hx => ?_)
    (fun x => ?_) (fun x => funext fun k => ?_) r
  · have a := fun q => Sub.mem_oplus.1 (((A.act.hom (ρ q)).app_oplus X.S Y.S).le (Sub.mem_pi.1 hx q))
    exact Sub.mem_oplus.2 ⟨Sub.mem_pi.2 fun q => (a q).1, Sub.mem_pi.2 fun q => (a q).2⟩
  · erw [add_Q, copy_quadratic_form_eq_sum, copy_quadratic_form_eq_sum, copy_quadratic_form_eq_sum]
    rw [← Finset.sum_add_distrib, Finset.mul_sum]; rfl
  · erw [add_a, copy_mulVec_apply, add_a, Pi.add_apply, copy_mulVec_apply, copy_mulVec_apply]; rfl
theorem mor_copies_truncatedObject {K : ℕ} {d : ι → ℕ} (o : (truncatedObject r K (fun k => d k.1) X).IsAdmissibleObject) :
    Obj.Mor r 0 (cpO ρ (truncatedObject r K (fun k => d k.1) X)) (truncatedObject r K (fun k => d k.1.1) (cpO ρ X)) := by
  refine morphism_of_reindex (admissibility_holds₂ o) (fun p : (X.ι × ν) × Fin K => ((p.1.1, p.2), p.1.2)) (fun x hx => ?_) (fun x => ?_) (fun x => funext fun k => ?_) r
  · have a := fun q => Sub.mem_pi.1 (((A.act.hom (ρ q)).app_pi fun _ : Fin K => X.S).le (Sub.mem_pi.1 hx q))
    exact Sub.mem_pi.2 fun c => Sub.mem_pi.2 fun q => a q c
  · erw [cut_Q (X := cpO ρ X), copy_quadratic_form_eq_sum]
    refine Eq.trans ?_ (Finset.sum_congr rfl fun q _ => (cut_Q (X := X) _).symm)
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [augmentedForm_apply, copy_quadratic_form_eq_sum, euclidean_eq_sum_copies, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [augmentedForm_apply]
    refine congrArg₂ (· + ·) rfl (congrArg (Real.exp (2 * r) * euc _ ·) (funext fun k => ?_))
    unfold pv; erw [copy_mulVec_apply]; rfl
  · erw [cut_a (X := cpO ρ X), copy_mulVec_apply, cut_a (X := X)]
    rw [Finset.sum_apply, Finset.sum_apply]
    exact Finset.sum_congr rfl fun c _ => by unfold pv; erw [copy_mulVec_apply]; rfl
theorem tri_real {κ P : Type} {d' : κ → ℕ} {d : ι → ℕ} {t t₀ : P → Matrix κ ι ℂ} (k : ∀ p, Tri d' d (t p) (t₀ p)) :
    Tri (fun x => d' x.1) (fun x => d x.1) (realMatrixOfComplexFamily t) (realMatrixOfComplexFamily t₀) := fun a c =>
  ⟨fun l => by simp [realMatrixOfComplexFamily, (k _ _ _).1 l, realOrImaginaryPart], by by_cases e : d' a.1 = d c.1 <;> simp [realMatrixOfComplexFamily, (k _ _ _).2, e, realOrImaginaryPart]⟩
end
open Sight Scale
variable {b : Base} {F : Fld} {W : BoundedHeightWordSystem dg b F} {W₀ : BoundedHeightWordSystem dg b Rat} {S : Sight b F} (V : LV W W₀ S) (V₀ : LV W W₀ (lo S)) {ι κ μ ν : ExponentialSizeIndexSets b}
def OkK (S : Sight b F) (d : ∀ j, ι.ι j → ℕ) (K : ℕ → ℕ) : Prop := ∀ᶠ j in (b.U : Filter ℕ), (∀ a, d j a < K j) ∧
  K j * (b.H₀ j ^ 2 + Real.log (S.r j)) ≤ S.et j
abbrev cu (K : ℕ → ℕ) (d : ∀ j, ι.ι j → ℕ) (X : ∀ j, Obj A (ι.ι j × S.P j × Bool)) (j : ℕ) := truncatedObject (S.r j) (K j) (fun k => d j k.1) (X j)
variable {d : ∀ j, ι.ι j → ℕ} {d' : ∀ j, κ.ι j → ℕ} {K K' : ℕ → ℕ} {X Y : Seq A (amb V.fit ι)}
theorem OkK.max (k : OkK S d K) (k' : OkK S d' K') : OkK S d (fun j => max (K j) (K' j)) ∧ OkK S d' fun j => max (K j) (K' j) := by
  constructor <;> filter_upwards [k, k'] with j k k' <;> refine ⟨fun a => ?_, by rcases max_choice (K j) (K' j) with e | e <;> rw [e]; exacts [k.2, k'.2]⟩
  exacts [lt_max_of_lt_left (k.1 a), lt_max_of_lt_right (k'.1 a)]
variable {V}
theorem adm_cut {fit : S.Fit} {X : Seq A (amb fit ι)} (k : OkK S d K) (x : Adm X) : Adm (k := amb V₀.fit ι) (cu K d X) := by
  obtain ⟨T, ⟨C, H, -⟩, -⟩ := head.2.2.2 A dg
  obtain ⟨c, bu⟩ := GB.exists_eventually_size_bound W.small ι
  refine ⟨x.1.mono fun j o => (cut_len T H o).1, NormalizedTendsto.squeeze (s := sc V₀.fit ι) (NormalizedTendsto.mul₀ (s := sc fit ι) x.2 (1 + |c|)) ?_⟩
  filter_upwards [k, bu, NormalizedTendsto.eventually_le x.2 one_pos] with j ⟨_, l⟩ bu k
  have r1 := (S.one_le_placeWeight j).trans (S.le j)
  have q := bu.log
  rw [GB.card_eq S] at q
  rw [abs_of_nonneg (errorTerm_nonneg (sq_nonneg _) _)]
  change er (S.et j) (card (X j).ι) ≤ 1 * (S.r j * (card (ι.ι j × S.P j × Bool) : ℝ)) at k
  change er (b.H₀ j ^ 2) (card ((X j).ι × Fin (K j))) ≤ _ * er (S.et j) (card (X j).ι)
  have m := mu_nonneg (card (X j).ι)
  have h1 := b.ge j
  have lr := Real.log_nonneg r1
  have n0 := Nat.cast_nonneg (α := ℝ) (card (X j).ι)
  have K0 := Nat.cast_nonneg (α := ℝ) (K j)
  have w0 := Nat.cast_nonneg (α := ℝ) (card (ι.ι j × S.P j × Bool))
  rw [er] at k
  rw [er, er, mu, card_prod, Fintype.card_fin]; push_cast
  generalize mu (card (X j).ι) = u at *
  generalize (card (X j).ι : ℝ) = n, (K j : ℝ) = K, (card (ι.ι j × S.P j × Bool) : ℝ) = w, b.H₀ j = H, S.r j = r, S.et j = e at *
  have p := mul_nonneg n0 K0
  have H2 : H ≤ H ^ 2 := by nlinarith
  have a := mul_le_mul_of_nonneg_left l n0
  have a' : n * K ≤ r * w := by nlinarith [mul_le_mul_of_nonneg_left (show 1 ≤ H ^ 2 + Real.log r by linarith) p]
  have g : Real.log (2 * (n * K) + 2) ≤ Real.log r + |c| * (H ^ 2 + Real.log r) := by
    refine (Real.log_le_log (by positivity) (show _ ≤ r * (2 * w + 2) by linarith)).trans ?_
    rw [Real.log_mul (by positivity) (by positivity)]
    linarith [mul_le_mul (le_abs_self c) (show H ≤ H ^ 2 + Real.log r by linarith) (by linarith) (abs_nonneg c)]
  nlinarith [mul_le_mul_of_nonneg_left g p, mul_le_mul_of_nonneg_left a (abs_nonneg c), mul_nonneg (abs_nonneg c) m]
variable (V) in
theorem val_cut (k : OkK S d K) (x : Adm X) : val ((V₀.Λ ι).cls (cu K d X)) = val ((V.Λ ι).cls X) := by
  obtain ⟨T, ⟨C, H, -⟩, -⟩ := head.2.2.2 A dg
  exact ((V₀.Λ ι).val_cls _ (adm_cut V₀ k x)).unique (NormalizedTendsto.of_near (s := sc V₀.fit ι) ((V.Λ ι).val_cls _ x) ((adm_cut V₀ k x).sm.mu (16 * C))
    ((x.1.and k).mono fun j o => (cut_len T H o.1).2 fun a => o.2.1 a.1))
theorem truncation_class_mono (k : OkK S d K) (k' : OkK S d K') (x : Adm X) (y : Adm Y) (l : (V.Λ ι).cls X ≤ (V.Λ ι).cls Y) :
    (V₀.Λ ι).cls (cu K d X) ≤ (V₀.Λ ι).cls (cu K' d Y) := by
  have M := morLaws formLaws A
  have m := (k.max k').1
  have e : ∀ {K₁} {Z : Seq A (amb V.fit ι)}, OkK S d K₁ → (∀ j, K₁ j ≤ max (K j) (K' j)) → Adm Z →
      (V₀.Λ ι).cls (cu (fun j => max (K j) (K' j)) d Z) = (V₀.Λ ι).cls (cu K₁ d Z) := fun k₁ l z =>
    ValLat.eq_of_le_of_val_le (big_le _ .zero (adm_cut V₀ m z) (adm_cut V₀ k₁ z) ((z.1.and k₁).mono fun j o =>
      cut_less o.1 (fun a => o.2.1 a.1) (l j))) (by rw [val_cut V V₀ m z, val_cut V V₀ k₁ z])
  have i : ∀ {Z : Seq A (amb V.fit ι)}, Adm Z → (∀ j, (Z j).IsAdmissibleObject → Obj.Mor (S.r j) 1 (Z j) ((X j).add (Y j))) → _ ≤ _ := fun z k =>
    big_le (V₀.Λ ι) (Lt.zero.add zero_le_two) (adm_cut V₀ m z) (adm_cut V₀ m (x.add M y)) (z.1.mono fun j o => by
      rw [zero_add]; exact cut_mor o (k j o))
  rw [← e k (fun _ => le_max_left _ _) x, ← e k' (fun _ => le_max_right _ _) y]
  exact (i x fun _ => M.inl _).trans (ValLat.eq_of_le_of_val_le (i y fun _ => M.inr _) (by
    rw [val_cut V V₀ m y, val_cut V V₀ m (x.add M y), (V.Λ ι).cls_add _ _ x y, sup_eq_right.2 l])).ge
variable (V)
def grV (f : Few S d) : LengthPreservingMonotoneMap (V.Λ ι).W (V₀.Λ ι).W :=
  have LL := fun s => ((head.2.2.2 A dg).2.2 s).2
  have hw : ∀ x, val ((V₀.Λ ι).cls (cu f.choose d ((V.Λ ι).rep x))) = val x := fun x => by
    rw [val_cut V V₀ f.choose_spec ((V.Λ ι).rep_adm x), (V.Λ ι).cls_rep]
  ⟨⟨fun x => (V₀.Λ ι).cls (cu f.choose d ((V.Λ ι).rep x)), fun x y l => truncation_class_mono V₀ f.choose_spec f.choose_spec ((V.Λ ι).rep_adm x)
    ((V.Λ ι).rep_adm y) (by rwa [(V.Λ ι).cls_rep, (V.Λ ι).cls_rep])⟩, hw,
    RkLat.eq_top_of_val ((mass_one LL V₀.Λ ι).trans ((mass_one LL V.Λ ι).symm.trans (hw ⊤).symm)).le⟩
variable {V}
theorem gr_cls (f : Few S d) (k : OkK S d K) (x : Adm X) : (grV V V₀ f).f ((V.Λ ι).cls X) = (V₀.Λ ι).cls (cu K d X) :=
  le_antisymm (truncation_class_mono V₀ f.choose_spec k ((V.Λ ι).rep_adm _) x ((V.Λ ι).cls_rep _).le)
    (truncation_class_mono V₀ k f.choose_spec x ((V.Λ ι).rep_adm _) ((V.Λ ι).cls_rep _).ge)
variable (V) in
theorem val_lo (x : Adm X) : val ((V₀.Λ ι).cls X) = val ((V.Λ ι).cls X) :=
  tendsto_nhds_unique ((V₀.Λ ι).val_cls X (adm_lo (S := S) x)) ((V.Λ ι).val_cls _ x)
theorem gr_self (f : Few S d) (x : Adm X) (D : ∀ j, (X j).ι → ℕ) (g : ∀ j, IsGradedObject (fun k => d j k.1) (X j) (D j) ∧
    ∀ q, (X j).S.map (prj (D j · = q)) ≤ (X j).S) : (grV V V₀ f).f ((V.Λ ι).cls X) = (V₀.Λ ι).cls X := by
  obtain ⟨K, k⟩ := id f
  rw [gr_cls V₀ f k x]
  exact (ValLat.eq_of_le_of_val_le (big_le _ .zero (adm_lo x) (adm_cut V₀ k x) ((x.1.and k).mono fun j o =>
    gr_mor o.1 (g j).1 (fun a => o.2.1 a.1) (g j).2)) (by rw [val_cut V V₀ k x, val_lo V V₀ x])).symm
theorem gr_zero (f : Few S (ι := ι) 0) (x : Adm X) : (grV V V₀ f).f ((V.Λ ι).cls X) = (V₀.Λ ι).cls X :=
  gr_self V₀ f x (fun _ _ => 0) fun j => ⟨⟨fun c v => by
    by_cases e : 0 = c
    · rw [show pv _ v = v from funext fun _ => if_pos e, show pv _ v = 0 from funext fun _ => if_neg fun n => n e, map_zero, add_zero]
    · rw [show pv _ v = 0 from funext fun _ => if_neg e, show pv _ v = v from funext fun _ => if_pos e, map_zero, zero_add], fun _ _ _ => rfl⟩, fun q => by
    rintro _ ⟨v, m, rfl⟩
    rw [act_prj]
    by_cases e : 0 = q
    · rwa [show pv _ v = v from funext fun _ => if_pos e]
    · rw [show pv _ v = 0 from funext fun _ => if_neg e]; exact Submodule.zero_mem _⟩
theorem cls_ind {S : Sight b F} {fit : S.Fit} (Λ : Lim dg (amb fit ι)) {p : Λ.W → Prop} (h : ∀ X, Adm X → p (Λ.cls X)) (x) : p x :=
  Λ.cls_rep x ▸ h _ (Λ.rep_adm x)
theorem copy_inf₂ {S : Sight b F} (V : LV W W₀ S) (ρ : RenamingFamily ν) : (cpY V ρ ι).Inf := Ga.inf_of_sup (cls_ind _ fun X x => cls_ind _ fun Y y => by
  have M := morLaws formLaws A
  refine le_antisymm ?_ ((cpY V ρ ι).f.monotone.le_map_sup _ _)
  rw [← (V.Λ ι).cls_add _ _ x y]
  refine (copy_class_le_of_morphism V ρ (x.add M y) ((admissible_copy V ρ x).add M (admissible_copy V ρ y)) fun j => copyObject_add_morphism).trans_eq ?_
  rw [(V.Λ _).cls_add _ _ (admissible_copy V ρ x) (admissible_copy V ρ y), cpY, (exists_copy_valuation_map V ρ ι).choose_spec _ x, (exists_copy_valuation_map V ρ ι).choose_spec _ y])
theorem graded_class_eq {S : Sight b F} (V : LV W W₀ S) (s : ℕ → ℕ → GG Name) {u : ∀ j, W.L.T ι j} (w : ∀ j, A.Word (W.L.e (u j))) :
    Adm (k := amb V.fit ι) (fun j => twO (s j) (redL (S.σ j) (W.L.e (u j))) fun p => d j p.1) ∧
    (V.rd ι).f ((um (W.L.U ι) (W.L.U ι) fun j => W.L.grV ι j (d j) fun a => s j (d j a)).f ((W.L.U ι).cls u)) =
      (V.Λ ι).cls fun j => twO (s j) (redL (S.σ j) (W.L.e (u j))) fun p => d j p.1 := by
  have e := fun j => W.L.e_gr (d j) (fun a => s j (d j a)) (u j) fun _ _ => congrArg (s j)
  have := V.reduction_class₂ ι (fun j => (W.L.grV ι j (d j) fun a => s j (d j a)).f (u j)) (.of_forall fun j => e j ▸ gr_word _ _ (w j))
  rw [ultraproductMap_class]
  simp only [e] at this
  exact this
end Ct

end JetModuleSystems
