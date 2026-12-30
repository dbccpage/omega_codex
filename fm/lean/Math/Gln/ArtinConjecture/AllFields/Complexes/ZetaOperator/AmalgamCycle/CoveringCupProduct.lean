import Gln.ArtinConjecture.AllFields.Complexes.ZetaOperator.AmalgamFibreDefs
import Gln.ArtinConjecture.AllFields.Complexes.ZetaOperator.AmalgamBasic
noncomputable section
open scoped Classical
namespace ArtinAllFields.Zeta.AmalgamCycle
open Ch ArtinAllFields.Cx AmalgamFibre
open ArtinSoluble.Z.K (map_cob cob_map cob_smul cob_congr cob_mem)
variable {p n q r : ℕ} [Fact p.Prime] {K R : Type} [Field K] [NumberField K] [CommRing R] [Algebra ℤ_[p] R] {X : Side p K} {S : Set (Pl K)}
  {M N : Type} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  (κ : X.KroneckerData R) (χ : (Af K)ˣ →* Rˣ) {a : GA K n × GA K 1} (T : Set (Fin (n + 1))) (Δ : Subgroup (grp X S a))

variable (n K) in
abbrev CoveringVertex : Type := SubspaceFlagVertex K n × GeneralLinearOver K 1

def pr (x : AmalgamVertex n K) : CoveringVertex n K := (x.v, x.u)
def mvL (m : GeneralLinearOver K n × GeneralLinearOver K 1) : CoveringVertex n K → CoveringVertex n K := Prod.map (m.1 • ·) (m.2 * ·)
@[simp] theorem leviMove_one : mvL (1 : GeneralLinearOver K n × GeneralLinearOver K 1) = id := by ext1; simp [mvL]

abbrev cov := (uni X S χ a T).res Δ.subtype

structure Inv (F : List (CoveringVertex n K) → M) : Prop where
  nil : F [] = 0
  inv : ∀ g ∈ Δ, ∀ s, (χ (toH S g.1.m.2) : R) • F (s.map (mvL g.1.m)) = F s

variable (S a) in
def cupCoveringVertex (F : List (CoveringVertex n K) → M) := cup (deg K * n) (fun t (c : R) => c • F (t.map pr)) (val S a κ)

def C (F : List (CoveringVertex n K) → M) : (cov χ T Δ).Ch →ₗ[R] M := Sys.desc _ (cupCoveringVertex S κ a F)

def car (s : List (SubspaceFlagVertex K n)) : Submodule R (cov χ T Δ).Ch := Sys.chainsOnVertices _ {x : AmalgamVertex n K | x.v.fl ∈ s.map (·.fl)}

def mapCoveringVertex (f : CoveringVertex n K → CoveringVertex n K) (x : AmalgamVertex n K) : AmalgamVertex n K := ⟨(f (pr x)).1, (f (pr x)).2, x.k, x.t⟩

def flagRetraction (v : SubspaceFlagVertex K n) (s : List (SubspaceFlagVertex K n)) (j : CoveringVertex n K) : CoveringVertex n K :=
  ({ (if j.1.fl ∈ (v :: s).map (·.fl) then j.1 else v) with g := j.1.g }, j.2)

theorem flagRetraction_fix {v : SubspaceFlagVertex K n} {s} {j : CoveringVertex n K} (h : j.1.fl ∈ (v :: s).map (·.fl)) : flagRetraction v s j = j := by simp only [flagRetraction, if_pos h]

variable {κ χ T Δ} {F : List (CoveringVertex n K) → M}

theorem Inv.post (h : Inv χ Δ F) (f : M →ₗ[R] N) : Inv χ Δ fun s => f (F s) := ⟨by simp [h.nil], fun g m s => by rw [← map_smul, h.inv g m]⟩
theorem Inv.cob (h : Inv χ Δ F) : Inv χ Δ (cob F) := ⟨rfl, fun g m s => by simp only [cob_map, ← cob_smul, h.inv g m]⟩

theorem carrier_mono₂ {t s} (h : t ⊆ s) : car χ T Δ t ≤ car χ T Δ s :=
  Submodule.span_mono fun _ ⟨r, φ, k, e⟩ => ⟨r, φ, fun i m => List.map_subset _ h (k i m), e⟩

theorem map_mem_of_mem_car {s} (f : (cov χ T Δ).Ch →ₗ[R] M) {P : Submodule R M} {x} (m : x ∈ car χ T Δ s)
    (h : ∀ t : List (AmalgamVertex n K), (∀ y ∈ t, y.v.fl ∈ s.map (·.fl)) → ∀ φ ∈ (cov χ T Δ).sub t, f ((cov χ T Δ).of t φ) ∈ P) : f x ∈ P := by
  refine (Submodule.span_le (p := P.comap f)).2 ?_ m
  rintro _ ⟨t, φ, k, rfl⟩
  by_cases u : φ ∈ (cov χ T Δ).sub t; exact h t k φ u
  rw [Sys.of_eq_zero (.inr (.inl u))]; exact zero_mem _

theorem uni_le {s t : List (AmalgamVertex n K)} (ne : t ≠ []) (h : ∀ P : _ → _ → Prop, (∀ x ∈ t, P x.k x.t) ↔ ∀ x ∈ s, P x.k x.t) :
    (cov χ T Δ).sub t = (cov χ T Δ).sub s ∧ (cov χ T Δ).null t = (cov χ T Δ).null s := by
  have e b : AtEnd b t ↔ AtEnd b s := h fun k _ => k = endPos n b
  have o : AmalgamFibre.Ok X S a T t ↔ AmalgamFibre.Ok X S a T s := by
    have k (x : AmalgamVertex n K) := h fun k u => x.k.1 ≤ k.1 + 1 ∧ (x.t.1 = u.1 ∨ AtEnd true s) ∧ (x.t.2 = u.2 ∨ AtEnd false s)
    simp only [AmalgamFibre.Ok, e, k]
    exact h fun k u => k ∈ T ∧ IsInt X S a u ∧ ∀ y ∈ s, k.1 ≤ y.k.1 + 1 ∧ (u.1 = y.t.1 ∨ AtEnd true s) ∧ (u.2 = y.t.2 ∨ AtEnd false s)
  have u : supp X S t = supp X S s := Set.ext fun w => forall_congr' fun b =>
    imp_congr (e b) (not_iff_not.1 (by simp only [not_exists, not_and]; exact h fun _ u => idem (if b then S \ X.P else X.P) • (w - Kron.pt X.P u) ≠ 0))
  simp only [Sys.res_sub, Sys.res_null, uni_sub, uni_null, o, u, and_self]

theorem isMap_mapCoveringVertex {f : CoveringVertex n K → CoveringVertex n K} (h : ∀ g ∈ Δ, ∀ j, f (mvL g.1.m j) = mvL g.1.m (f j)) : (cov χ T Δ).IsMap (cov χ T Δ) id (mapCoveringVertex f) id :=
  have k (s : List (AmalgamVertex n K)) (ne : s ≠ []) := uni_le (χ := χ) (T := T) (Δ := Δ) (s := s) (t := s.map (mapCoveringVertex f)) (by simpa) fun _ => List.forall_mem_map
  ⟨fun g x => AmalgamVertex.ext (congrArg Prod.fst (h g g.2 (pr x))) (congrArg Prod.snd (h g g.2 (pr x))) rfl rfl, fun _ _ => ⟨by simp, by simp⟩, by simp,
    fun s ne _ m => (k s ne).1.ge m, fun s ne _ _ m => (k s ne).2.ge m⟩

variable (lev : IsLev p S)
include lev

theorem valid_cov : (cov χ T Δ).Valid := (valid_uni χ a T lev).res _ Subtype.val_injective

theorem val_co (κ : X.KroneckerData R) (a : GA K n × GA K 1) (T) : (uni (R := R) X S 1 a T).IsCo (val S a κ) ∧
    ∀ s, ∀ φ ∈ (uni (R := R) X S 1 a T).sub s, cob (val S a κ · φ) s = 0 := by
  rw [ParabolicAmalgam.val_eq]
  exact ⟨(ParabolicAmalgam.isDistributionCocycle_kc κ).isCo_uni lev.wild, fun _ _ => (ParabolicAmalgam.isDistributionCocycle_kc κ).uni_closed⟩

theorem cupCoveringVertex_move (nil : F [] = 0) (g : grp X S a) {s φ} (m : φ ∈ (uni X S χ a T).sub s) :
    cupCoveringVertex S κ a F (s.map (AmalgamVertex.move g)) ((uni X S χ a T).ρ g φ) = cupCoveringVertex S κ a (fun t => (χ (toH S g.1.m.2) : R) • F (t.map (mvL g.1.m))) s φ := by
  by_cases ne : s = []; simp [ne, cupCoveringVertex, cup, nil]
  have v := valid_uni (X := X) (1 : _ →* Rˣ) a T lev
  have m' := v.sub_anti (t := s.drop (s.length - (deg K * n + 1))) (by have := List.length_pos_of_ne_nil ne; simp; omega) (List.drop_subset _ _) m
  have c := (val_co lev κ a T).1
  have e : (uni X S χ a T).ρ g φ = (χ (toH S g.1.m.2) : R) • (uni X S 1 a T).ρ g φ := by ext; simp [wt, toH, mul_assoc]
  have k := (c.lin _).smul (χ (toH S g.1.m.2) : R) _ (v.sub_act g _ _ m')
  rw [c.inv g _ _ m' (v.sub_act g _ _ m'), ← e] at k
  simp only [cupCoveringVertex, cup, List.length_map, ← List.map_drop, ← List.map_take, List.map_map]
  rw [smul_comm, smul_smul]; exact congrArg (· • _) k

theorem Inv.isCo (h : Inv χ Δ F) : (cov χ T Δ).IsCo (cupCoveringVertex S κ a F) := by
  have v := valid_uni (X := X) (1 : _ →* Rˣ) a T lev
  have c := (val_co lev κ a T).1
  have k {s : List (AmalgamVertex n K)} (ne : s ≠ []) : s.drop (s.length - (deg K * n + 1)) ≠ [] := by have := List.length_pos_of_ne_nil ne; simp; omega
  have l {s} (ne : s ≠ []) := v.sub_anti (k ne) (List.drop_subset _ _)
  refine ⟨by simp [cupCoveringVertex, cup, h.nil], fun s => .of_comb fun r x hx y hy => ?_, fun s x m z => ?_,
    fun g s x m _ => (cupCoveringVertex_move lev h.nil g.1 m).trans (by simp only [h.inv _ g.2])⟩ <;> (by_cases ne : s = []; simp [ne, cupCoveringVertex, cup, h.nil])
  · simp only [cupCoveringVertex, cup, (c.lin _).comb r (l ne hx) (l ne hy), add_smul, smul_assoc]
  · simp only [cupCoveringVertex, cup, c.null _ _ (l ne m) (v.null_anti (k ne) (List.drop_subset _ _) z), zero_smul]

theorem Inv.C_of (h : Inv χ Δ F) {s φ} (m : φ ∈ (cov χ T Δ).sub s) : C κ χ T Δ F (Sys.of _ s φ) = cupCoveringVertex S κ a F s φ := (h.isCo lev).desc_of m

theorem Inv.map_C (h : Inv χ Δ F) (f : M →ₗ[R] N) (x) : f (C κ χ T Δ F x) = C κ χ T Δ (fun s => f (F s)) x := by
  induction x using Sys.Ch.ind with
  | add x y a b => simp only [map_add, a, b]
  | of s φ m => rw [h.C_of lev m, (h.post f).C_of lev m]; exact f.map_smul _ _

theorem Inv.C_add {G} (h : Inv χ Δ F) (k : Inv χ Δ G) (x) : C κ χ T Δ (fun s => F s + G s) x = C κ χ T Δ F x + C κ χ T Δ G x := by
  have u : Inv χ Δ fun s => F s + G s := ⟨by simp [h.nil, k.nil], fun g m s => by rw [smul_add, h.inv g m, k.inv g m]⟩
  induction x using Sys.Ch.ind with
  | add x y a b => simp only [map_add, a, b]; abel
  | of s φ m => rw [h.C_of lev m, k.C_of lev m, u.C_of lev m]; exact smul_add _ _ _

theorem Inv.C_d (h : Inv χ Δ F) (x) : C κ χ T Δ F (d x) = C κ χ T Δ (Ch.cob F) x := by
  induction x using Sys.Ch.ind with
  | add x y a b => simp only [map_add, a, b]
  | of s φ m =>
    by_cases ne : s = []; simp [ne]
    rw [h.cob.C_of lev m]
    refine ((h.isCo lev).desc_d (valid_cov lev) m).trans ((coboundary_alexanderWhitney₂ _ (m := fun t u => (val S a κ u φ : R) • F (t.map pr)) (by ext; simp [h.nil]) s).trans ?_)
    have z := (val_co lev κ a T).2 (s.drop (s.length - (deg K * n + 1 + 1))) φ
      ((valid_cov lev).sub_anti (by have := List.length_pos_of_ne_nil ne; simp; omega) (List.drop_subset _ _) m)
    have k (y : M) := (map_cob (LinearMap.toSpanSingleton R M y) _ _).symm.trans (congrArg _ z)
    simp only [LinearMap.toSpanSingleton_apply, zero_smul] at k
    simp only [aw, k, smul_zero, add_zero, cupCoveringVertex, cup, cob_smul, cob_map]

theorem Inv.C_deg [DifferentialGrading M] (h : Inv χ Δ F) (hM : IsDifferentialGraded R M) (k : ∀ s, F s ∈ DifferentialGrading.X (s.length - 1 + (deg K * n : ℕ))) : Deg 0 (C κ χ T Δ F) :=
  fun i _ => Sys.mem_of_deg _ fun s φ m l => by
    rw [h.C_of lev m]
    refine hM.smul_mem _ ?_
    by_cases u : s.length - deg K * n = 0; simp [u, h.nil]
    convert k _ using 2; simp only [List.length_map, List.length_take]; omega

theorem deck_of [Δ.Normal] (g s φ) : (uni X S χ a T).deck Δ.subtype g (Sys.of _ s φ) = (cov χ T Δ).of (s.map (AmalgamVertex.move g)) ((uni X S χ a T).ρ g φ) :=
  (valid_uni χ a T lev).deck_of _ (by simpa) _ _ _

theorem Inv.C_deck [Δ.Normal] (h : Inv χ Δ F) (g : grp X S a) (k : Inv χ Δ fun t => (χ (toH S g.1.m.2) : R) • F (t.map (mvL g.1.m))) (x) :
    C κ χ T Δ F (Sys.deck _ _ g x) = C κ χ T Δ (fun t => (χ (toH S g.1.m.2) : R) • F (t.map (mvL g.1.m))) x := by
  induction x using Sys.Ch.ind with
  | add x y a b => simp only [map_add, a, b]
  | of s φ m => rw [deck_of lev, k.C_of lev m, ← cupCoveringVertex_move lev h.nil g m]; exact h.C_of lev ((valid_uni χ a T lev).sub_act g _ _ m)

theorem deck_mem_car_map_smul [Δ.Normal] (g : grp X S a) {s x} (m : x ∈ car χ T Δ s) : Sys.deck _ _ g x ∈ car χ T Δ (s.map (g.1.m.1 • ·)) :=
  map_mem_of_mem_car _ m fun t k φ _ => Submodule.subset_span ⟨_, _, List.forall_mem_map.2 fun y u => by
    obtain ⟨v, m, e⟩ := List.mem_map.1 (k y u)
    exact List.mem_map.2 ⟨_, List.mem_map_of_mem m, congrArg (Set.image (CoordSubspace.move g.1.m.1)) e⟩, (deck_of lev g t φ).symm⟩

variable (χ T Δ) in
theorem exists_deck [Δ.Normal] : ∃ τ : Representation R (grp X S a) (cov χ T Δ).Ch, ∀ g, τ g = Sys.deck _ _ g ∧ IsHom 0 (τ g) :=
  let ⟨τ, h⟩ := (valid_uni χ a T lev).exists_deck Δ.subtype (QuotientGroup.mk' Δ) Subtype.val_injective (by simp) (QuotientGroup.mk'_surjective _)
  ⟨τ.comp (QuotientGroup.mk' Δ), fun g => ⟨(h g).1, (h g).2.1⟩⟩

variable (κ χ T) in
theorem exists_retr (le : Δ ≤ fibGrp X S a) (v s) : ∃ ρ : Module.End R (cov χ T Δ).Ch, IsHom 0 ρ ∧ (∀ x, ρ x ∈ car χ T Δ (v :: s)) ∧
    (∀ x ∈ car χ T Δ (v :: s), ρ x = x) ∧ ∀ {M : Type} [AddCommGroup M] [Module R M] {F : _ → M}, Inv χ Δ F →
      ∀ x, C κ χ T Δ F (ρ x) = C κ χ T Δ (fun t => F (t.map (flagRetraction v s))) x := by
  have e g (m : g ∈ Δ) j : flagRetraction v s (mvL g.1.m j) = mvL g.1.m (flagRetraction v s j) := by
    simp only [mvL, Prod.map, show g.1.m.1 = 1 from le m, one_smul]; rfl
  have h := isMap_mapCoveringVertex (χ := χ) (T := T) e
  refine ⟨_, h.isHom (valid_cov lev) (valid_cov lev), fun x => ?_, fun x m => ?_, fun {M} _ _ F k x => ?_⟩
  · induction x using Sys.Ch.ind with
    | add x y a b => rw [map_add]; exact add_mem a b
    | of t φ m =>
      refine Submodule.subset_span ⟨_, _, List.forall_mem_map.2 fun y _ => ?_, (h.map_of m).symm⟩
      simp only [mapCoveringVertex, flagRetraction, Set.mem_setOf_eq]; split_ifs with u; exacts [u, List.mem_cons_self]
  · refine sub_eq_zero.1 (map_mem_of_mem_car (P := ⊥) (Sys.map _ (cov χ T Δ) (mapCoveringVertex (flagRetraction v s)) id - LinearMap.id) m fun t k φ u => sub_eq_zero.2 ?_)
    rw [h.map_of u, List.map_congr_left (g := id) fun y m => by rw [mapCoveringVertex, flagRetraction_fix (k y m)]; rfl, List.map_id]; rfl
  · have k' : Inv χ Δ fun t => F (t.map (flagRetraction v s)) := ⟨k.nil, fun g m t => by
      rw [← k.inv g m (t.map (flagRetraction v s))]; simp only [List.map_map, Function.comp_def, e g m]⟩
    induction x using Sys.Ch.ind with
    | add x y a b => simp only [map_add, a, b]
    | of t φ m =>
      by_cases ne : t = []; simp [ne]
      rw [h.map_of m, k.C_of lev (h.sub _ ne _ m), k'.C_of lev m]
      simp only [cupCoveringVertex, cup, val, List.length_map, ← List.map_drop, ← List.map_take, List.map_map]; rfl

end ArtinAllFields.Zeta.AmalgamCycle
