import Gln.ArtinConjecture.AllFields.Complexes.ZetaOperator.AmalgamCycle.CoveringCupProduct
import Gln.ArtinConjecture.AllFields.Complexes.ZetaOperator.AmalgamCycle.EquivariantRecursion
import Gln.ArtinConjecture.AllFields.Complexes.ZetaOperator.Shapiro
noncomputable section
open scoped Classical
namespace ArtinAllFields.Zeta.AmalgamCycle
open Ch ArtinAllFields.Cx AmalgamFibre Shuffle
open ArtinSoluble.Z.K (map_cob cob_map cob_smul cob_congr cob_mem cob_sub cob_cob cob_cons)
attribute [-simp] Subgroup.coe_subtype
variable {p n q r : ℕ} [Fact p.Prime] {K R : Type} [Field K] [NumberField K] [CommRing R] [Algebra ℤ_[p] R] {X : Side p K} {S : Set (Pl K)}
  {M : Type} [AddCommGroup M] [Module R M] (κ : X.KroneckerData R) (a : GA K n × GA K 1) (T : Set (Fin (n + 1)))

variable (X S) in
abbrev transl : Subgroup (grp X S a) := (Aff.levi.comp (grp X S a).subtype).ker

def Over (s : List (CoveringVertex n K)) (x : (cov (R := R) 1 T (transl X S a)).Ch) : Prop :=
  ∀ (M : Type) [AddCommGroup M] [Module R M] (F : _ → M), F [] = 0 → C κ 1 T _ F x = F s

variable {κ a T}

theorem inv_nil {F : List (CoveringVertex n K) → M} (h : F [] = 0) : Inv (R := R) 1 (transl X S a) F := ⟨h, fun g m s => by simp [show g.1.m = 1 from m]⟩

variable (X S) in
structure IsTwistedInvariantCochain (χ : (Af K)ˣ →* Rˣ) (F : List (CoveringVertex n K) → M) : Prop where
  nil : F [] = 0
  inv : ∀ u ∈ units X S, ∀ s, (χ (toH S u) : R) • F (s.map (Prod.map id (u * ·))) = F s

theorem fixes_one {x : GA K 1} {u} : Fixes X S x u ↔ u ∈ units X S := by
  have : x⁻¹ * X.emb u = X.emb u * x⁻¹ := Units.ext (Matrix.ext fun i j => by simp [Matrix.mul_apply, i.eq_zero, j.eq_zero, mul_comm, -Matrix.coe_units_inv])
  simp [Fixes, this, units]

theorem IsTwistedInvariantCochain.toInv (lev : IsLev p S) {χ : (Af K)ˣ →* Rˣ} {F : List (CoveringVertex n K) → M} (h : IsTwistedInvariantCochain X S χ F) : Inv χ (fibGrp X S a) F := ⟨h.nil, fun g m s => by
  simp only [mvL, show g.1.m.1 = 1 from m, one_smul]; exact h.inv _ (fixes_one.1 (Lat.fixes g.2).2) s⟩

section
variable (lev : IsLev p S) (tr : (cov (R := R) 1 T (transl X S a)).IsTrace (deg K * n) (val S a κ) ⊤)
include lev tr

theorem C_vertex (y : M) (x) : C κ 1 T (transl X S a) (e1 · • y) x = (Sys.desc _ (val S a κ) x : R) • y := by
  induction x using Sys.Ch.ind with
  | add x y a b => simp only [map_add, a, b, add_smul]
  | of s φ m =>
    have e (t : List (CoveringVertex n K)) : e1 t = if t.length = 1 then 1 else 0 := by rcases t with _ | ⟨_, _ | _⟩ <;> simp
    rw [(inv_nil (by simp)).C_of lev m, tr.desc_of m]
    by_cases l : s.length = deg K * n + 1; simp [cupCoveringVertex, cup, e, l]
    simp only [tr.deg _ l _ m, cupCoveringVertex, cup, e]; rw [if_neg (by simp; omega)]; simp

theorem exists_over (s) : ∃ x, Over (S := S) κ a T s x := by
  obtain rfl | ⟨s, j, rfl⟩ := s.eq_nil_or_concat'; exact ⟨0, fun _ _ _ _ h => by simp [h]⟩
  have h := isMap_mapCoveringVertex (R := R) (χ := 1) (T := T) (Δ := transl X S a) (f := fun _ => j) fun g m _ => by simp [show g.1.m = 1 from m]
  have i : (cov (R := R) 1 T (transl X S a)).IsMap _ id id id := isMap_mapCoveringVertex (f := id) fun _ _ _ => rfl
  obtain ⟨z, c, o⟩ := tr.surj 1 trivial
  obtain ⟨w, e⟩ := (h.prism i (valid_cov lev) (valid_cov lev) fun t ne φ m =>
    have k := uni_le (R := R) (χ := 1) (T := T) (Δ := transl X S a) (s := t) (t := t.map (mapCoveringVertex fun _ => j) ++ t.map id) (by simpa)
      fun _ => by simp only [List.forall_mem_append, List.forall_mem_map]; exact and_self_iff
    ⟨k.1.ge m, (k.2.ge ·)⟩).cycle c
  rw [show Sys.map _ (cov (R := R) 1 T (transl X S a)) id id = LinearMap.id from Sys.hom_ext fun _ _ _ m => by simp [i.map_of m]] at e
  have b : (Sys.desc _ (val S a κ) (d w) : R) = 0 := by
    clear e
    induction w using Sys.Ch.ind with
    | add x y a b => simp [a, b]
    | of s φ m => rw [tr.desc_d (valid_cov lev) m, tr.closed _ _ m]
  suffices ∀ z : (cov (R := R) 1 T (transl X S a)).Ch, ∃ x, ∀ (M : Type) [AddCommGroup M] [Module R M] (F : _ → M), F [] = 0 → C κ 1 T (transl X S a) F x =
      (Sys.desc _ (val S a κ) (Sys.map _ (cov (R := R) 1 T (transl X S a)) (mapCoveringVertex fun _ => j) id z) : R) • F (s ++ [j]) by
    simpa [e, b, o, Over] using this z
  intro z
  induction z using Sys.Ch.ind with
  | add x y a b => exact let ⟨x, a⟩ := a; let ⟨y, b⟩ := b; ⟨x + y, fun M _ _ F h => by simp [a M F h, b M F h, add_smul]⟩
  | of t φ m =>
    by_cases ne : t = []; exact ⟨0, by simp [ne]⟩
    rw [h.map_of m, tr.desc_of (h.sub _ ne _ m)]
    by_cases l : t.length = deg K * n + 1; swap; exact ⟨0, by rw [tr.deg _ (by simpa) _ (h.sub _ ne _ m)]; simp⟩
    have k := (uni_le (R := R) (χ := 1) (T := T) (Δ := transl X S a) (s := t) (t := s.map (fun i => mapCoveringVertex (fun _ => i) (t.head ne)) ++ t.map (mapCoveringVertex fun _ => j)) (by simp [ne]) fun _ => by
      simp only [List.forall_mem_append, List.forall_mem_map]; exact and_iff_right_of_imp fun h _ _ => h _ (List.head_mem ne)).1.ge m
    refine ⟨_, fun M _ _ F hF => ((inv_nil hF).C_of lev k).trans ?_⟩
    simp only [cupCoveringVertex, cup, List.length_append, List.length_map, l, Nat.add_sub_cancel, show s.length + (deg K * n + 1) - deg K * n = s.length + 1 by omega]
    rw [List.drop_left' (by simp)]; congr 2
    obtain ⟨x, t, rfl⟩ := List.exists_cons_of_ne_nil ne
    simp [List.take_append, Function.comp_def, pr, mapCoveringVertex]

theorem exists_fill (s) {y : (cov (R := R) 1 T (transl X S a)).Ch} (c : d y = 0)
    (h : ∀ (M : Type) [AddCommGroup M] [Module R M] (F : _ → M), F [] = 0 → C κ 1 T _ F y = cob F s) : ∃ x, d x = y ∧ Over κ a T s x := by
  choose σ hσ using exists_over lev tr
  have D := (valid_cov (R := R) (χ := 1) (T := T) (Δ := transl X S a) lev).isDifferentialGraded₂
  have z (M : Type) [AddCommGroup M] [Module R M] (F : _ → M) (n : F [] = 0) : C κ 1 T _ F (y - d (σ s)) = 0 := by
    rw [map_sub, h M F n, (inv_nil n).C_d lev, hσ s M _ rfl, sub_self]
  obtain ⟨x, e, o⟩ : ∃ x, d x = y - d (σ s) ∧ (Sys.desc _ (val S a κ) x : R) = 0 := by
    obtain ⟨x, e⟩ := tr.inj (y - d (σ s)) (by simp [c, D.dd]) (by
      have := z R (e1 · • 1) (by simp); rwa [C_vertex lev tr, smul_eq_mul, mul_one] at this)
    obtain ⟨w, a, b⟩ := tr.surj (Sys.desc _ (val S a κ) x) trivial
    exact ⟨x - w, by simp [e, a, b]⟩
  have j : CoveringVertex n K := default
  refine ⟨σ s + x - d (C κ 1 T _ (fun t => σ (j :: t) - e0 t • σ [j]) x), by simp [e, D.dd], fun M _ _ F n => ?_⟩
  have n' : cob F [j] = 0 := by simp [cob_cons, n]
  have k : F = fun t => cob F (j :: t) + (cob (fun t => F (j :: t) - e0 t • F [j]) t + e1 t • F [j]) := by simp [cob_cons, cob_sub, cob_e0]
  rw [map_sub, map_add, hσ s M F n, (inv_nil n).C_d lev, (inv_nil (by simp)).map_C lev, add_sub_assoc, add_eq_left, sub_eq_zero]
  conv_lhs => rw [k]
  rw [(inv_nil n').C_add lev (inv_nil (by simp)), (inv_nil (by simp)).C_add lev (inv_nil (by simp)), C_vertex lev tr, o,
    ← (inv_nil (F := fun t => F (j :: t) - e0 t • F [j]) (by simp)).C_d lev, e, z _ _ (by simp)]
  simp [hσ _ M (cob F) rfl, n']

theorem exists_step (v : CoveringVertex n K) (s) {y : (cov (R := R) 1 T (transl X S a)).Ch} (c : d y = 0)
    (h : ∀ (M : Type) [AddCommGroup M] [Module R M] (F : _ → M), F [] = 0 → C κ 1 T _ F y = cob F (v :: s))
    (dg : y ∈ DifferentialGrading.X ((v :: s).length - 1 + (deg K * n : ℕ) - 1)) (m : y ∈ car 1 T _ ((v :: s).map Prod.fst)) :
    ∃ x ∈ DifferentialGrading.X ((v :: s).length - 1 + (deg K * n : ℕ)), x ∈ car 1 T _ ((v :: s).map Prod.fst) ∧ d x = y ∧ Over κ a T (v :: s) x := by
  obtain ⟨x, e, o⟩ := exists_fill lev tr _ c h
  have D := (valid_cov (R := R) (χ := 1) (T := T) (Δ := transl X S a) lev).isDifferentialGraded₂
  obtain ⟨ρ, hom, im, fix, k⟩ := exists_retr κ 1 T lev (Δ := transl X S a) (fun g m => congrArg Prod.fst m) v.1 (s.map Prod.fst)
  refine ⟨ρ (D.part ((v :: s).length - 1 + (deg K * n : ℕ)) x), by simpa only [add_zero] using hom.deg (D.part_mem _ x), im _,
    by rw [hom.comm, D.d_part, e, D.part_self dg, fix _ m], fun M _ _ F hF => ?_⟩
  have P (F : _ → M) (h : F [] = 0) (i : ℕ) x : C κ 1 T _ F (D.part (i - 1 + (deg K * n : ℕ)) x) = C κ 1 T _ (fun t => if t.length = i then F t else 0) x := by
    induction x using Sys.Ch.ind with
    | add x y a b => simp only [map_add, a, b]
    | of t φ m =>
      rw [D.part_apply _ (Sys.of_mem (n := t.length - 1) (by simp)), apply_ite (C κ 1 T _ F), (inv_nil h).C_of lev m, (inv_nil (by simp [h])).C_of lev m]
      by_cases u : t.length - deg K * n = 0; simp [cupCoveringVertex, cup, u, h]
      simp only [cupCoveringVertex, cup, smul_ite, smul_zero, map_zero, List.length_map, List.length_take]; exact if_congr (by omega) rfl rfl
  rw [k (inv_nil hF), P (fun t => F (t.map _)) hF, o _ _ (by simp), if_pos rfl,
    List.map_congr_left (f := flagRetraction v.1 (s.map Prod.fst)) (g := id) fun j m => flagRetraction_fix (List.mem_map_of_mem (List.mem_map_of_mem (l := v :: s) m)), List.map_id]

end

theorem _root_.ArtinAllFields.Zeta.AmalgamFibre.exists_sec (lev : IsLev p S) (nil : IsNilpotent (p : R)) (pos : n ≠ 0) (χ : (Af K)ˣ →* Rˣ) (a : GA K n × GA K 1) (κ : X.KroneckerData R) (b : Bool) :
    ∃ e, IsSec S χ a {endPos n b} κ e := by
  have tr := isTrace_val 1 a κ lev nil pos b
  generalize ({endPos n b} : Set _) = T at tr
  let ι := Aff.levi.comp (grp X S a).subtype
  obtain ⟨τ, hτ⟩ := (valid_uni (R := R) 1 a T lev).exists_deck (transl X S a).subtype ι.rangeRestrict Subtype.val_injective (by simp [ι]) ι.rangeRestrict_surjective
  have fr : IsFree fun γ : ι.range => mvL γ.1 := ⟨by simp, by simp [mvL, mul_smul, mul_assoc], fun γ j h =>
    Subtype.ext (Prod.ext (mul_eq_right.1 (congrArg (·.1.g) h)) (mul_eq_right.1 (congrArg (·.2) h)))⟩
  obtain ⟨e, n0, eq, k⟩ := fr.exists_rec τ (fun s y x => x ∈ DifferentialGrading.X (s.length - 1 + (deg K * n : ℕ)) ∧ x ∈ car 1 T _ (s.map Prod.fst) ∧ d x = y ∧ Over κ a T s x)
    (ι.rangeRestrict_surjective.forall.2 fun g s y x ⟨h, m, c, o⟩ => ⟨by simpa using (hτ g).2.1.deg h,
      by rw [(hτ g).1]; exact carrier_mono₂ (by simp [Function.comp_def, mvL, ι]) (deck_mem_car_map_smul lev g m), by rw [(hτ g).2.1.comm, c], fun M _ _ F n => by
        rw [(hτ g).1, (inv_nil n).C_deck lev g (inv_nil (by simp [n])), o _ _ (by simp [n])]; exact one_smul R _⟩)
    ⟨zero_mem _, zero_mem _, map_zero _, fun _ _ _ _ h => by simp [h]⟩ (by
      rintro H (_ | ⟨v, s⟩) - ne ih; exact (ne rfl).elim
      refine exists_step lev tr v s ?_ (fun M _ _ F n => ?_) (cob_mem fun t _ l => by convert (ih t l).1 using 2; omega)
        (cob_mem fun t u l => carrier_mono₂ (List.map_subset _ u) (ih t l).2.1) <;> rw [map_cob]
      exacts [(cob_congr fun t _ l => (ih t l).2.2.1).trans cob_cob, cob_congr fun t _ l => (ih t l).2.2.2 M F n])
  have i₁ : (cov (R := R) 1 T (transl X S a)).IsMap (cov χ T (transl X S a)) id id id :=
    ⟨fun _ _ => rfl, fun _ _ => ⟨by simp, by simp⟩, fun g _ _ _ _ => by ext; simp [wt, show g.1.1.m = 1 from g.2], by simp, by simp⟩
  have i₂ : (cov χ T (transl X S a)).IsMap (cover X S χ a T) (fun g => ⟨g, congrArg Prod.fst g.2⟩) id id :=
    ⟨fun _ _ => rfl, i₁.lin, fun _ _ _ _ _ => rfl, by simp, by simp⟩
  have h₁ := i₁.isHom (valid_cov lev) (valid_cov lev)
  let I := inc _ (cover X S χ a T) ∘ₗ inc (cov (R := R) 1 T (transl X S a)) (cov χ T (transl X S a))
  have hom : IsHom 0 I := (i₂.isHom (valid_cov lev) (valid_cov lev)).comp h₁
  have of {s φ} (m : φ ∈ (cov (R := R) 1 T (transl X S a)).sub s) : I (Sys.of _ s φ) = Sys.of _ s φ := by
    simp only [I, LinearMap.comp_apply, i₁.map_of m, List.map_id, id, i₂.map_of m]
  have : (fibGrp X S a).Normal := MonoidHom.normal_ker _
  refine ⟨fun s => I (e s), by simp [n0], fun s => by simpa using hom.deg (k s).1,
    fun s => map_mem_of_mem_car I (k s).2.1 fun t h φ m => Submodule.subset_span ⟨t, φ, by simpa using h, (of m).symm⟩, fun g s => ?_,
    fun s => by rw [hom.comm, (k s).2.2.1, map_cob], fun j => ⟨_, by rw [h₁.comm, (k _).2.2.1]; simp [cob_cons, n0], rfl⟩, fun M _ _ F n inv s => ?_⟩
  · rw [show e (s.map (Prod.map (g.1.m.1 • ·) (g.1.m.2 * ·))) = _ from eq (ι.rangeRestrict g) s, (hτ g).1]
    induction e s using Sys.Ch.ind with
    | add x y a b => simp only [map_add, smul_add, a, b]
    | of t φ m =>
      have u : _ ∈ (uni (R := R) X S 1 a T).sub (t.map (AmalgamVertex.move g)) := (valid_uni 1 a T lev).sub_act g _ _ m
      rw [of m, deck_of lev, deck_of lev, of u, ← ((cover X S χ a T).isCo_of.lin _).smul _ _ u]; congr 1; ext; simp [wt, toH, mul_assoc]
  · rw [← (k s).2.2.2 M F n]
    induction e s using Sys.Ch.ind with
    | add x y a b => simp only [map_add, a, b]
    | of t φ m => rw [of m, (inv_nil n).C_of lev m]; exact (IsTwistedInvariantCochain.toInv lev ⟨n, inv⟩).C_of lev m

end ArtinAllFields.Zeta.AmalgamCycle
