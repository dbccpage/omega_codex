import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DivisorClasses.Conorm.PrincipalDivisors

namespace AbsoluteGrothendieck.CurvePicardCorrespondences
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.ClassGroupPTorsion.C
open AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch (ord deg Dv IsRiemannGenus)
noncomputable section

variable {k : Type} [Field k] [IsAlgClosed k] {k' : Type} [Field k'] [IsAlgClosed k'] {X : Cv k} {Z : Cv k'}

def MapsConstantsToConstants {k k' : Type} [Field k] [Field k'] {X : Cv k} {Z : Cv k'} (a : X.F →+* Z.F) : Prop :=
  ∀ c : k, ∃ d : k', a (algebraMap k X.F c) = algebraMap k' Z.F d

omit [IsAlgClosed k] [IsAlgClosed k'] in
theorem cst_of_semi {a : X.F →+* Z.F} {τ : k → k'} (h : Semi (X := X) (Y := Z) τ a) : MapsConstantsToConstants a :=
  fun c => ⟨τ c, h c⟩

omit [IsAlgClosed k] [IsAlgClosed k'] in
theorem map_mem_place_iff_of_comap_eq {a : X.F →+* Z.F} {W : Place k' Z.F} {V : Place k X.F} (h : W.1.comap a = V.1) (f : X.F) :
    a f ∈ W.1 ↔ f ∈ V.1 := by
  rw [← h]; exact ValuationSubring.mem_comap.symm

theorem one_le_ord_map_of_isUnif {a : X.F →+* Z.F} {W : Place k' Z.F} {V : Place k X.F} (h : W.1.comap a = V.1) {t : X.F}
    (ht : IsUnif V t) : 1 ≤ ord W (a t) := by
  have h2 : ¬ 0 ≤ ord W (a t)⁻¹ := by
    rw [← map_inv₀, ← mem_iff_ord, map_mem_place_iff_of_comap_eq h, mem_iff_ord, ord_inv, ord_unif V ht]; norm_num
  rw [ord_inv] at h2
  omega

theorem ord_map_eq_ord_map_unif_mul_ord {a : X.F →+* Z.F} {W : Place k' Z.F} {V : Place k X.F} (h : W.1.comap a = V.1) {t : X.F}
    (ht : IsUnif V t) (f : X.F) : ord W (a f) = ord W (a t) * ord V f := by
  by_cases hf : f = 0
  · subst hf; simp [ord_zero]
  have ht0 : t ≠ 0 := ht.1
  set n := ord V f
  have htn : t ^ n ≠ 0 := zpow_ne_zero _ ht0
  set u := f / t ^ n with hu
  have hu0 : u ≠ 0 := div_ne_zero hf htn
  have hou : ord V u = 0 := by
    rw [hu, ord_div V hf htn, ord_zpow, ord_unif V ht]; ring
  have hm1 : a u ∈ W.1 := (map_mem_place_iff_of_comap_eq h _).2 (by rw [mem_iff_ord, hou])
  have hm2 : a u⁻¹ ∈ W.1 := (map_mem_place_iff_of_comap_eq h _).2 (by rw [mem_iff_ord, ord_inv, hou]; norm_num)
  rw [mem_iff_ord] at hm1 hm2
  rw [map_inv₀, ord_inv] at hm2
  have hou' : ord W (a u) = 0 := by omega
  have hfu : f = u * t ^ n := by rw [hu, div_mul_cancel₀ _ htn]
  have hu0' : a u ≠ 0 := (_root_.map_ne_zero _).mpr hu0
  have htn' : a (t ^ n) ≠ 0 := (_root_.map_ne_zero _).mpr htn
  rw [hfu, map_mul, ord_mul W hu0' htn', hou', map_zpow₀, ord_zpow]
  ring

omit [IsAlgClosed k] [IsAlgClosed k'] in
theorem place_comap_eq_top_of_forall_ne {a : X.F →+* Z.F} (ha : MapsConstantsToConstants a) {W : Place k' Z.F}
    (h : ∀ V : Place k X.F, W.1.comap a ≠ V.1) : W.1.comap a = ⊤ := by
  by_contra hne
  refine h ⟨W.1.comap a, fun c => ?_, hne⟩ rfl
  obtain ⟨d, hd⟩ := ha c
  rw [ValuationSubring.mem_comap, hd]
  exact W.2.1 d

omit [IsAlgClosed k] in
theorem ord_map_eq_zero_of_comap_eq_top {a : X.F →+* Z.F} {W : Place k' Z.F} (h : W.1.comap a = ⊤) (f : X.F) : ord W (a f) = 0 := by
  have hm : ∀ g : X.F, 0 ≤ ord W (a g) := fun g => by
    rw [← mem_iff_ord, ← ValuationSubring.mem_comap, h]; exact ValuationSubring.mem_top g
  have h1 := hm f
  have h2 := hm f⁻¹
  rw [map_inv₀, ord_inv] at h2
  omega

def chosenUniformiser (V : Place k X.F) : X.F := (cutex_exists_isUnif V).choose

theorem isUnif_uniformizer (V : Place k X.F) : IsUnif V (chosenUniformiser V) := (cutex_exists_isUnif V).choose_spec

theorem e_indep {a : X.F →+* Z.F} {W : Place k' Z.F} {V : Place k X.F} (h : W.1.comap a = V.1) {t : X.F}
    (ht : IsUnif V t) : ord W (a t) = ord W (a (chosenUniformiser V)) := by
  rw [ord_map_eq_ord_map_unif_mul_ord h (isUnif_uniformizer V) t, ord_unif V ht, mul_one]

open Classical in
def placeConorm (a : X.F →+* Z.F) (V : Place k X.F) : Dv k' Z.F :=
  Finsupp.ofSupportFinite (fun W : Place k' Z.F => if W.1.comap a = V.1 then ord W (a (chosenUniformiser V)) else 0)
    ((ord_finite (k := k') (a (chosenUniformiser V))).subset fun W hW => by
      rw [Function.mem_support] at hW ⊢
      intro h0
      exact hW (by rw [h0, ite_self]))

theorem con1_over {a : X.F →+* Z.F} {W : Place k' Z.F} {V : Place k X.F} (h : W.1.comap a = V.1) :
    placeConorm a V W = ord W (a (chosenUniformiser V)) := if_pos h

theorem con1_not {a : X.F →+* Z.F} {W : Place k' Z.F} {V : Place k X.F} (h : W.1.comap a ≠ V.1) :
    placeConorm a V W = 0 := if_neg h

theorem con1_nonneg (a : X.F →+* Z.F) (V : Place k X.F) (W : Place k' Z.F) : 0 ≤ placeConorm a V W := by
  by_cases h : W.1.comap a = V.1
  · rw [con1_over h]; exact zero_le_one.trans (one_le_ord_map_of_isUnif h (isUnif_uniformizer V))
  · rw [con1_not h]

theorem finite_places_over_of_ringHom (a : X.F →+* Z.F) (V : Place k X.F) : {W : Place k' Z.F | W.1.comap a = V.1}.Finite :=
  (ord_finite (k := k') (a (chosenUniformiser V))).subset fun W hW => by
    have := one_le_ord_map_of_isUnif (W := W) hW (isUnif_uniformizer V)
    rw [Function.mem_support]; omega

def divisorConorm₂ (a : X.F →+* Z.F) : Dv k X.F →+ Dv k' Z.F :=
  Finsupp.liftAddHom fun V : Place k X.F => zmultiplesHom (Dv k' Z.F) (placeConorm a V)

theorem con_single (a : X.F →+* Z.F) (V : Place k X.F) (n : ℤ) :
    divisorConorm₂ a (Finsupp.single V n) = n • placeConorm a V := by
  rw [divisorConorm₂, Finsupp.liftAddHom_apply_single, zmultiplesHom_apply]

theorem con_over {a : X.F →+* Z.F} {W : Place k' Z.F} {V : Place k X.F} (h : W.1.comap a = V.1) {t : X.F}
    (ht : IsUnif V t) (E : Dv k X.F) : divisorConorm₂ a E W = ord W (a t) * E V := by
  induction E using Finsupp.induction_linear with
  | zero => simp
  | add D E hD hE => rw [map_add, Finsupp.add_apply, Finsupp.add_apply, hD, hE, mul_add]
  | single U n =>
    rw [con_single, Finsupp.smul_apply, smul_eq_mul]
    by_cases hU : U = V
    · subst hU
      rw [con1_over h, Finsupp.single_eq_same, e_indep h ht, mul_comm]
    · rw [con1_not (fun h' => hU (Subtype.ext (h'.symm.trans h))), Finsupp.single_eq_of_ne (Ne.symm hU)]
      simp

theorem con_none {a : X.F →+* Z.F} {W : Place k' Z.F} (h : ∀ V : Place k X.F, W.1.comap a ≠ V.1)
    (E : Dv k X.F) : divisorConorm₂ a E W = 0 := by
  induction E using Finsupp.induction_linear with
  | zero => simp
  | add D E hD hE => rw [map_add, Finsupp.add_apply, hD, hE, add_zero]
  | single U n => rw [con_single, Finsupp.smul_apply, con1_not (h U), smul_zero]

theorem pull_iff_eq_divisorConorm (a : X.F →+* Z.F) (E : Dv k X.F) (D : Dv k' Z.F) : Pull a E D ↔ D = divisorConorm₂ a E := by
  constructor
  · intro h
    refine Finsupp.ext fun W => ?_
    by_cases hW : ∃ V : Place k X.F, W.1.comap a = V.1
    · obtain ⟨V, hV⟩ := hW
      rw [(h W).1 V _ hV (isUnif_uniformizer V), con_over hV (isUnif_uniformizer V)]
    · rw [(h W).2 fun V hV => hW ⟨V, hV⟩, con_none fun V hV => hW ⟨V, hV⟩]
  · rintro rfl W
    exact ⟨fun V t hV ht => con_over hV ht E, fun hW => con_none hW E⟩

theorem conorm_dv {a : X.F →+* Z.F} (ha : MapsConstantsToConstants a) (f : X.F) : divisorConorm₂ a (dv k f) = dv k' (a f) := by
  refine Finsupp.ext fun W => ?_
  by_cases hW : ∃ V : Place k X.F, W.1.comap a = V.1
  · obtain ⟨V, hV⟩ := hW
    rw [con_over hV (isUnif_uniformizer V), principalDivisor_apply₂, principalDivisor_apply₂, ord_map_eq_ord_map_unif_mul_ord hV (isUnif_uniformizer V) f]
  · rw [con_none fun V hV => hW ⟨V, hV⟩, principalDivisor_apply₂, ord_map_eq_zero_of_comap_eq_top (place_comap_eq_top_of_forall_ne ha fun V hV => hW ⟨V, hV⟩)]

theorem con_isDiv {a : X.F →+* Z.F} (ha : MapsConstantsToConstants a) {f : X.F} {E : Dv k X.F} (h : IsDiv X f E) :
    IsDiv Z (a f) (divisorConorm₂ a E) := by
  obtain ⟨h0, rfl⟩ := (isDiv_iff_ne_zero_and_eq_div f E).1 h
  rw [conorm_dv ha]
  exact isDiv_dv_of_ne_zero ((_root_.map_ne_zero a).2 h0)

theorem con_nonneg (a : X.F →+* Z.F) {E : Dv k X.F} (hE : ∀ V : Place k X.F, 0 ≤ E V) (W : Place k' Z.F) :
    0 ≤ divisorConorm₂ a E W := by
  by_cases hW : ∃ V : Place k X.F, W.1.comap a = V.1
  · obtain ⟨V, hV⟩ := hW
    rw [con_over hV (isUnif_uniformizer V)]
    exact mul_nonneg (zero_le_one.trans (one_le_ord_map_of_isUnif hV (isUnif_uniformizer V))) (hE V)
  · rw [con_none fun V hV => hW ⟨V, hV⟩]

theorem exists_place_below_of_surjective_constants {a : X.F →+* Z.F} (ha : MapsConstantsToConstants a)
    (hs : ∀ d : k', ∃ c : k, a (algebraMap k X.F c) = algebraMap k' Z.F d) (W : Place k' Z.F) :
    ∃ V : Place k X.F, W.1.comap a = V.1 := by
  by_contra hW
  have ht := place_comap_eq_top_of_forall_ne ha fun V hV => hW ⟨V, hV⟩
  have hm : a (algebraMap (RatFunc k) X.F RatFunc.X) ∈ W.1 := by
    rw [← ValuationSubring.mem_comap, ht]; exact ValuationSubring.mem_top _
  obtain ⟨d, hd⟩ := exists_value_thm W hm
  obtain ⟨c, hc⟩ := hs d
  rw [← hc, ← map_sub, val_lt_one_iff, ord_map_eq_zero_of_comap_eq_top ht, map_eq_zero, sub_eq_zero] at hd
  rcases hd with hd | hd
  · exact trans_X (k := k) (F := X.F) (by rw [hd]; exact isAlgebraic_algebraMap c)
  · omega

end
end AbsoluteGrothendieck.CurvePicardCorrespondences
