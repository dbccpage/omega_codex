import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Wild.Square.GeometricData.Prerequisites
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Wild.Square.TestProducts.SquareConditions
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.FibreSquare.ChartApproximation
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.ShtukaModels.SymmetryGroup

noncomputable section

namespace FormsAsCovers.Summit.Far.Halves

open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent Grand Grand.Limit Filter Topology Set Robustness Robustness.Polytopes Counted Diagonal.True OpHom
open Grand.Variety (emb late)
open FormsAsCovers.Cover.Model (Special)
open FormsAsCovers.Blur.True (thetas)
open Kept (port exponents Outline)
open Robustness.Whole (Charts)
open scoped Pointwise Grand.Volume
open FormsAsCovers.Graph (Meets IsGauss)
open NumberField Total

variable {L : Lin} [World L] [Arith L] {n d o : ℕ} [HasField n] [NeZero n] {𝓖 : Grand.Setting L n}

set_option maxHeartbeats 1000000

theorem spread_single {J B : Type} [DecidableEq J] [DecidableEq B] [Fintype B] (𝓕 : J → Powers.Factor) (g : B → J) (b) (ψ : (𝓕 (g b)).E) :
    Powers.expMap 𝓕 g (Pi.single b ψ) = Pi.single (g b) ψ := (Fintype.sum_eq_single b (by simp +contextual)).trans (by simp)

theorem smul_fixed {g : Special n} {ψ : Exponent n} (h : g = 1 ∨ ψ = 0) : resGL n g.toGL • ψ = ψ := by obtain rfl | rfl := h <;> simp

theorem exp_eq_single_of_heq {ι : Type} [Fintype ι] {W : Source d} (H : W.Fibres 𝓖 ι) (i φ) (ψ : (W.𝓕 (H.index i)).E) : HEq φ ψ → (port H i).exp φ = Pi.single (H.index i) ψ :=
  (show ∀ (p q) (e : p = q) (x : Kept.Port W (H.index i) p) (φ ψ), HEq φ ψ → (e ▸ x : Kept.Port W _ q).exp φ = x.exp ψ by rintro _ _ rfl _ _ _ ⟨⟩; rfl) _ _ (H.eq i) _ φ ψ

variable [IsPrincipalIdealRing (𝓞 (Fld n))] [IsGauss (Fld n)] {𝓗 : Grand.Setting L (Graph.base n)} {S : Surface L n} {T : Total 𝓖 𝓗 S}

theorem exponentMap_apply (i j : Fin 2) (b ψ) : Square.expo 𝓖 𝓗 S (u := 1) i ψ (.at' j b) = if b = some true → i = j then ψ b else 0 := by
  simp only [Square.expo, Powers.expMap, AddMonoidHom.mk'_apply, Finset.sum_apply]
  refine (Fintype.sum_eq_single b fun _ k => Pi.single_eq_of_ne' (mt (congrArg Sigma.fst) k) _).trans ?_
  split_ifs with h
  · have (f g : b = some true → Fin 2) (e : f = g) : (Pi.single (M := fun j => (Square.kinds 𝓖 𝓗 S 1 j).E) ⟨b, f⟩ (ψ b)) ⟨b, g⟩ = ψ b := e ▸ Pi.single_eq_same ..
    convert! this _ _ (funext h)
  exact Pi.single_eq_of_ne' (fun e => h (congrFun (eq_of_heq (Sigma.mk.inj e).2))) _

theorem expo_proj_eq_self {j : Fin 2} {ψ : ∀ j, (Square.kinds 𝓖 𝓗 S 1 j).E} (z : ∀ i ≠ j, ψ (.at' i (some true)) = 0) : Square.expo 𝓖 𝓗 S j (fun b => ψ (.at' j b)) = ψ := funext fun x => by
  obtain ⟨i, b, rfl⟩ : ∃ i b, .at' i b = x := ⟨_, _, x.at_copy⟩
  rw [exponentMap_apply]
  split_ifs with h
  · exact eq_of_heq (congr_arg_heq ψ (congrArg (Sigma.mk b) (funext h)))
  obtain ⟨rfl, ne⟩ := Classical.not_imp.1 h
  exact (z i (Ne.symm ne)).symm

variable {h : T.HasSquare}

theorem exp_fibres_eq_single (i : Fin 2) (ψ : Exponent n) : (port h.fibres i).exp ψ = Pi.single (M := fun j => (Square.kinds 𝓖 𝓗 S 1 j).E) (.at' i (some true)) ψ :=
  exp_eq_single_of_heq h.fibres i ψ ψ .rfl

theorem exp_base (i : Fin 2) (ψ) : h.fibres.hom.exp ψ = Square.expo 𝓖 𝓗 S (u := 1) i (h.full.hom.exp ψ) :=
  (expMap_expMap (Square.kinds 𝓖 𝓗 S 1) (.at' 0) Total.Core.lower ψ).symm.trans <| funext fun x => by
  obtain ⟨j, b, rfl⟩ : ∃ i b, .at' i b = x := ⟨_, _, Square.Index.at_copy x⟩
  refine (exponentMap_apply 0 j b (h.full.hom.exp ψ)).trans (.trans ?_ (exponentMap_apply ..).symm)
  obtain rfl | ne := eq_or_ne b (some true)
  exacts [(ite_eq_right_iff.2 fun _ => exp_fibre h.full ψ).trans (ite_eq_right_iff.2 fun _ => exp_fibre h.full ψ).symm, by simp [ne]]

theorem descends_twin {u} (k : (T.innerBase h.full).Descends u) (i) : u ∘ Twin.π (b := T.under) i = u ∘ Twin.π 0 := funext fun p => eq_of_forall_dist_le fun ε z => by
  have same (i) : (T.innerBase h.full).val (Twin.π i p) = (HasSquare.val T p).comp h.fibres.hom.exp :=
    AddMonoidHom.ext fun ψ => ((congrArg _ (exp_base i ψ)).trans (HasSquare.val_expo_eq_val_proj p i _)).symm
  obtain ⟨δ, pos, small⟩ := exists_pos_mul_lt z (Graph.weak (Twin.π i p) + Graph.weak (Twin.π 0 p))
  obtain ⟨Δ, -, l⟩ := k.limit δ pos
  refine abs_le.2 ⟨?_, ?_⟩ <;> linarith! [abs_le.1 (same i ▸ l (Twin.π i p)), abs_le.1 (same 0 ▸ l (Twin.π 0 p))]

abbrev double {A B} (a : h.Above A B) : Power (W := T.counted) (W' := h.counted) h.full.fibres h.fibres a.places (Total.turn ·⁻¹) where
  f := h.hom
  beside := h.beside
  pr := Twin.π
  sym := h.symmetry
  total := A
  toSlow := a.over.hom
  pr_action _ _ _ := rfl
  injective | ⟨_, _⟩, ⟨_, _⟩, e => by congr 1; exact funext e
  val_exp i p := HasSquare.val_expo_eq_val_proj p i
  back _ := ⟨2, two_pos, fun p => ⟨.diag _ p, rfl, show Twin.weak _ ≤ _ by simp [Twin.weak]⟩⟩
  exp_inclusion i ψ := (spread_single (Square.kinds 𝓖 𝓗 S 1) (.at' i) (some true) ψ).trans (exp_fibres_eq_single i ψ).symm
  apart ne _ := (exponentMap_apply ..).trans (ite_eq_right (ne <| · rfl))
  proj_base _ _ := id
  base := h.exp_index
  isLabel := h.isLabel
  one := h.symmetry_one
  mul := h.symmetry_mul
  wide _ := h.symmetry_wide
  const g := Total.label_const (h.isLabel g)
  sym_low g ψ z := funext fun x => by
    obtain ⟨i, b, rfl⟩ : ∃ i b, .at' i b = x := ⟨_, _, Square.Index.at_copy x⟩
    refine (congrFun (DFunLike.congr_fun (h.exists_symmetry g).choose_spec.2 ψ) _).trans ?_
    obtain _ | _ | _ := b
    exacts [rfl, rfl, smul_fixed (z i)]
  sym_inclusion g i ψ := (congrArg _ (exp_fibres_eq_single i ψ)).trans <| .trans (funext fun x => (congrFun (DFunLike.congr_fun (h.exists_symmetry g).choose_spec.2 _) x).trans
    (Pi.apply_single (fun j : Square.Index 1 => Cover.Model.moves 𝓖 𝓗 S.factor (g j.copy) j.1) (fun _ => map_zero _) (.at' i (some true)) ψ x)) (exp_fibres_eq_single i _).symm
  val_sym := h.val_symmetry
  bound g := (T.bound_turn g⁻¹).imp fun _ => .imp_right (· · |>.2)

theorem suits_above {A B A' B'} (a : h.Above A B) (b : h.Above A' B') : Suits a.places B' := ⟨b.places.dense, b.places.vol_eq⟩

theorem model_above {A B A' B'} (a : h.Above A B) (b : h.Above A' B') : (suits_above a b).places.model = b.model := rfl

variable (h) in
theorem eventually_double (gen : Powers.HasGenerators S.F.consts) (C) :
    ∃ Γ : Set (Special n), Γ.Countable ∧ ∀ ⦃o⦄, HasGauge h.full o → ∀ᶠ A in T.counted.aligned, ∀ᶠ B in h.counted.aligned, ∀ a : h.Above A B,
    ∃ R : Far.ModelWithoutLines o 𝓖 a.places.model (Total.turn ·⁻¹) (fun p => (T.place (Twin.π 0 p)).1.det),
      R.Γ ⊆ Γ ∧ IsTrueBase h.full R.toFooted (Twin.π 0) ∧ ∃ G, IsReady (double a) C R.toFooted G fun i => majorant ∘ Twin.π (1 - i) := by
  let B := T.innerBase h.full
  obtain ⟨⟨Γ, count, ready⟩, A₀, ⟨low, dense⟩, flow_over_base⟩ := And.intro (true_square (layered T.rank h.full.left) gen h) (((eventually_legs h.full).and
    (B.counted.eventually_dense (inner_dense h.full))).and (eventually_flow_over_base (P' := Twin T.under) (W := h.counted) (W₀ := B.counted) h.fibres h.fibres.hom rfl C)).exists
  refine ⟨Γ ∪ Γ⁻¹, count.union (count.preimage inv_injective), fun o large => ?_⟩
  filter_upwards [B.eventually_hom A₀, aligned_le T.eventually_inscribes, @Whole.eventually_exceeds _ _ _ _ _ (T.toBase h.full) C.V C.chart.finite]
  rintro A ⟨f₀, -⟩ inscribes box
  filter_upwards [A₀.eventually_maps (W' := h.counted) h.fibres.hom, aligned_le (ready (Γ ∪ Γ⁻¹) subset_union_left (count.union (count.preimage inv_injective)) C),
    aligned_le (Kept.eventually_isEven (W := h.counted) h.fibres)] with B₀ maps ready even a
  obtain ⟨⟨r, good, s, x, y⟩, ⟨u, p, first⟩, v, q, second⟩ := And.intro (ready a) (And.intro f₀.weak (a.over.hom 0).weak)
  have same (p ψ) := (congrArg (HasSquare.val T p) (exp_base (h := h) 0 ψ)).trans (HasSquare.val_expo_eq_val_proj p 0 _)
  have val (ψ) : (HasSquare.val T · (h.fibres.hom.exp ψ)) = B.pull (B.counted.val · ψ) ∘ Twin.π 0 :=
    funext fun p => (same p ψ).trans (congrFun (Base.descends_unit (B := B) ψ).pull_eq.symm _)
  let f : A₀.model.Hom a.places.model (B.pull · ∘ Twin.π 0) := ⟨⟨fun _ => f₀.isPull.apply _, fun c => (a.over.hom 0).isPull.convex (f₀.isPull.convex c)⟩, h.fibres.hom.change,
    (maps · |>.exp), (maps · |>.chart), fun _ ψ => val ψ.1, u * v, mul_pos p q, fun x => (first _).trans ((mul_le_mul_of_nonneg_left (second x) p.le).trans (mul_assoc ..).ge)⟩
  obtain ⟨R, eq, ⟨-, group⟩, label, k⟩ := exists_polarisationWithoutLines_over h.full large (π := Twin.π 0) (f := f) low count r (flow_over_base (Y := a.places) good s r.Φ f x y rfl val)
    (fun p => ⟨.diag _ p, rfl⟩) (fun _ => ⟨_, fun _ => rfl⟩) (fun g m φ => by
      erw [(B₀.piece m).x φ, (h.symmetry _).change_x, (h.symmetry _).change_x, (h.exists_symmetry g).choose_spec.2, (h.exists_symmetry g⁻¹).choose_spec.2]
      exact congrArg _ (funext fun _ => moves_inv ..)) (fun g x => by simp [Total.turn, Twin.π]) (T.pulls_turn ·⁻¹) T.glides_twin T.envelops_twin
    (y ▸ flow_const h.full h.fibres.hom fun p _ => h.fibres.flow p _)
  have size := Base.descends_size (B := B)
  obtain ⟨base, G, slow⟩ := exists_isSlow h.full (H' := h.fibres) (Y := a.places) (R := R.toFooted) f (eq.trans x) k dense
    (fun p => (le_add_of_nonneg_right (majorant_pos _).le).trans p.majorant_eq.ge) even (a.over.inscribes inscribes rfl) h.exp_index
    (fun ψ z => ((mem_lower h.full fun b => ψ (.at' 0 b)).2 (z 0)).imp fun _ e p => (congrArg _ (expo_proj_eq_self (j := 0) fun i _ => z i).symm).trans
      ((HasSquare.val_expo_eq_val_proj p 0 _).trans (congrArg _ e.symm))) (fun _ φ => h.exp_index φ.1) (fun a => ⟨a, h.fibres.hom.change_emb a⟩)
    ((box (good.fibred a.places s).isPolytope_cube (Finset.sum_nonneg fun _ _ => le_sup_right) (div_pos (good.box_pos a.places s) (by positivity)) size.1 size.2).imp fun x =>
      .imp le_of_lt fun k => (k.pull (a.over.hom 0)).mono fun p => le_of_eq (congrArg (x * · - _) ((Finset.sum_apply ..).trans
        (Finset.sum_congr rfl fun _ _ => congrArg (max · 0) (same p _).symm))))
  refine ⟨R, group.le, base, G, slow, congrFun label, congrArg (·.e) (eq.trans x), fun i => ⟨_, size.1, (descends_twin (h := h) size i).trans base.size_eq.symm⟩,
    fun i => .inr ⟨1 - i, by omega, rfl, rfl⟩, fun i p => by fin_cases i <;> simp [Twin.majorant_eq, add_comm], fun i => .of_forall fun _ s E m => ?_⟩
  obtain ⟨M, l⟩ := Divisors.exists_le (Kind.convex m)
  refine ⟨2 * |M|, by positivity, .of_nonneg fun p => ?_⟩
  have eq := rest_congr (p := p) (q := .diag _ (Twin.π (1 - i) p)) m fun ψ z => by
    rw [← expo_proj_eq_self (j := 1 - i) (ψ := ψ) fun j ne => by obtain rfl : j = i := (by omega); exact z]
    exact (HasSquare.val_expo_eq_val_proj ..).trans (HasSquare.val_expo_eq_val_proj (.diag _ (Twin.π (1 - i) p)) ..).symm
  have := (le_of_abs_le (l (.diag _ (Twin.π (1 - i) p)))).trans (mul_le_mul_of_nonneg_right (le_abs_self M) (majorant_pos _).le)
  rw [← eq, Twin.majorant_eq] at this
  change 0 ≤ 2 * |M| * (majorant (Twin.π (1 - i) p) + R.size p) - E p
  linarith [show E p ≤ |M| * (majorant (Twin.π (1 - i) p) + majorant (Twin.π (1 - i) p)) from this, mul_nonneg (abs_nonneg M) (R.size_nonneg p)]

end FormsAsCovers.Summit.Far.Halves
