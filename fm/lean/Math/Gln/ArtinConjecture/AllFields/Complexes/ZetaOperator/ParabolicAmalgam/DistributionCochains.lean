import Gln.ArtinConjecture.AllFields.Complexes.ZetaOperator.ParabolicAmalgam.Group
import Gln.ArtinConjecture.AllFields.Chains.CapProduct
noncomputable section
open scoped Classical
namespace ArtinAllFields.Zeta.ParabolicAmalgam
open Matrix Ch ArtinAllFields.Cx Lc AmalgamFibre Topology
open Blk (ad LeviBlockGroup val_ad)
open ArtinSoluble.Z.K.Ad (integralFiniteAdeles₈ ev_ext ev_idem)
open Kron (IsTest IsDist)
attribute [-simp] coe_units_inv
variable {p n e : ℕ} [Fact p.Prime] {K R W V : Type} [Field K] [NumberField K] [CommRing R] [Algebra ℤ_[p] R] [AddCommGroup W] [Module R W]
  [AddCommGroup V] [Module R V] {X : Side p K} {S : Set (Pl K)} {χ : (Af K)ˣ →* Rˣ} {a : LeviBlockGroup n (Af K)} {T : Set (Fin (n + 1))} {b : Bool}
  {s t : List (AmalgamVertex n K)} {g : Aff n K} {A A' : GA K n} {c c' : List (AmalgamVertex n K) → Set (Fin n → Af K) → R} {φ ψ : (Fin n → Af K) → W}

@[simp] theorem fixes_univ {γ} : Fixes X .univ A γ := by simp [Fixes, Lat.mem]
@[simp] theorem isInt_univ {u} : IsInt X .univ a u := by simp [IsInt]
theorem grp_univ : g ∈ grp X .univ a := by simp [grp_iff]

variable (X T s) in
abbrev IsRationalAmalgamSimplex : Prop := Ok X .univ 1 T s

theorem al_of_ok (h : Ok X S a T s) : IsRationalAmalgamSimplex X T s := fun x m => ⟨(h x m).1, isInt_univ, (h x m).2.2⟩

variable (X T c) in
structure IsCh : Prop where
  nil : c [] = 0
  dist : ∀ s, IsRationalAmalgamSimplex X T s → IsDist .univ (c s)
  supp : ∀ s U, IsRationalAmalgamSimplex X T s → IsTest .univ U → Disjoint U (supp X .univ s) → c s U = 0
  sym : ∀ (g : Aff n K) s U, IsRationalAmalgamSimplex X T s → IsTest .univ U → eps p X.P R (princ (onW g.m).det) * c (s.map (.move g)) (g.mv X '' U) = c s U

variable (X T c) in
structure IsDistributionCocycle : Prop extends IsCh X T c where
  deg : ∀ s, s.length ≠ deg K * n + 1 → c s = 0
  closed : ∀ s U, IsRationalAmalgamSimplex X T s → IsTest .univ U → cob (c · U) s = 0

def kc (κ : X.KroneckerData R) (s : List (AmalgamVertex n K)) := κ.c (Fin n) (s.map AmalgamVertex.kron)

theorem kron_allowed (h : Ok X S a T s) {ε : Kˣ →* R} : (Kron.aff (Fin n) X.P ε).allowed (s.map AmalgamVertex.kron) := by
  simp only [Kron.aff, List.forall_mem_map]
  intro x i y j
  obtain ⟨-, u, v⟩ := (h x i).2.2 y j
  by_cases k : y.k = 0
  · rcases u with u | u
    · simp [AmalgamVertex.kron, Kron.along, k, u]
    · obtain rfl : n = 0 := by simpa [endPos, k] using u y j
      simp [AmalgamVertex.kron, Kron.along, k]
  · simp [AmalgamVertex.kron, Kron.along, k, v.resolve_right fun f => k (f y j)]

theorem kron_move (x : AmalgamVertex n K) : (x.move g).kron = (Kron.actVx (onW g.m) x.kron.1, g.t + Kron.actRat (onW g.m) x.kron.2) := by
  refine Prod.ext (Prod.ext (map_mul onW g.m (x.v.g, x.u)) ?_) rfl
  by_cases k : x.k = 0
  · ext; simp only [Kron.actVx, Kron.mem_map_gl]; simp [AmalgamVertex.kron, k]
  · simp [Kron.actVx, AmalgamVertex.kron, k]

theorem isCh_map_kron_of_isCochain {c} (k : (Kron.aff (Fin n) X.P ((Units.coeHom R).comp ((eps p X.P R).comp princ))).IsCochain c) : IsCh X T fun s => c (s.map AmalgamVertex.kron) :=
  { nil := k.nil
    dist _ h := k.dist _ (kron_allowed h)
    supp s U h u z := by
      rcases eq_or_ne s [] with rfl | ne
      · exact congrFun k.nil U
      obtain ⟨x, m⟩ := List.exists_mem_of_ne_nil s ne
      refine k.supp _ U (kron_allowed h) u (Set.disjoint_right.2 fun w l => Set.disjoint_right.1 z fun b e => ⟨x, m, funext fun i => ?_⟩)
      have := l _ (List.mem_map_of_mem m)
      simp only [Kron.stable, List.forall_mem_map] at this
      cases b
      · simpa [AmalgamVertex.kron] using this.1 (Pi.single i 1) fun y j => by simp [AmalgamVertex.kron, e y j, endPos]
      · simpa [AmalgamVertex.kron, Set.compl_eq_univ_diff] using this.2 (Pi.single i 1) fun y j => by simp [AmalgamVertex.kron, e y j, endPos, i.pos.ne']
    sym g s U h u := by
      have := k.sym _ (.inr ⟨g.t, rfl⟩) _ _ (kron_allowed (ok_map_move_of_mem_grp (g := ⟨0, g.m⟩) grp_univ h))
        (u.image (Kron.actHomeo X.P (onW g.m)) (Set.mapsTo_univ ..))
      refine .trans (congrArg _ ?_) (k.sym _ (.inl ⟨onW g.m, rfl⟩) _ U (kron_allowed h) u)
      unfold Aff.mv
      simpa [kc, Function.comp_def, kron_move, Set.image_image, -Set.image_add_left, Prod.map] using this }

theorem isDistributionCocycle_map_kron {c} (k : (Kron.aff (Fin n) X.P ((Units.coeHom R).comp ((eps p X.P R).comp princ))).IsCocycle e c) (h : e = deg K * n) :
    IsDistributionCocycle X T fun s => c (s.map AmalgamVertex.kron) :=
  ⟨isCh_map_kron_of_isCochain k.1, fun s l => k.deg _ (by rwa [h, List.length_map]), fun _ U h u => (ArtinSoluble.Z.K.cob_map ..).symm.trans (k.closed _ U (kron_allowed h) u)⟩

theorem isDistributionCocycle_kc (κ : X.KroneckerData R) : IsDistributionCocycle X T (kc κ) := isDistributionCocycle_map_kron (κ.cocycle (Fin n)) (by simp [mul_comm])

variable (S A c) in
def latticeIntegral (s : List (AmalgamVertex n K)) (φ : (Fin n → Af K) → W) : W := integ (c s) (onLat S A φ)

theorem val_eq (κ : X.KroneckerData R) : val (W := W) S a κ = latticeIntegral S (ad false a) (kc κ) := by
  refine funext₂ fun s φ => congrArg (integ _) (funext fun w => ?_)
  have this (j) : (a.2⁻¹.val * replicateRow (Fin 1) w * a.1.val) 0 j = ((ad false a)⁻¹.val *ᵥ w) j := by
    rw [← map_inv, val_ad]; simp [mul_apply, mulVec, dotProduct, mul_right_comm]
  simp only [stdTest, onLat, mem_latt_iff_inv_mulVec_mem, Fin.forall_fin_one, Matrix.smul_apply, smul_eq_mul, idem_mem, this, ite_smul, one_smul, zero_smul]

theorem latticeIntegral_zero₂ (X : Side p K) : latticeIntegral (W := W) S A c s 0 = 0 := by
  have u : IsUnit ((2 : ℕ) : R) := by
    rw [← map_natCast (algebraMap ℤ_[p] R)]
    exact .map _ (PadicInt.isUnit_iff.2 (PadicInt.norm_natCast_eq_one_iff.2 ((Nat.coprime_primes Fact.out Nat.prime_two).2 X.odd)))
  rw [← u.smul_eq_zero, Nat.cast_smul_eq_nsmul, two_nsmul, add_eq_zero_iff_eq_neg, latticeIntegral, integ, ← finsum_neg_distrib, ← finsum_comp_equiv (Equiv.neg W)]
  simp [Set.preimage, onLat, eq_comm (a := (0 : W))]

theorem gval_eq_zero_of_apply_eq_zero (h : c s = 0) : latticeIntegral S A c s φ = 0 := by simp [latticeIntegral, integ, h]

theorem supp_univ_le : supp X .univ s ⊆ supp X S s := fun w h b e => (h b e).imp fun x k => ⟨k.1, by
  cases b
  · exact k.2
  · simpa [smul_smul, idem_mul, ← Set.inter_diff_assoc] using congrArg (idem S • ·) k.2⟩

theorem mv_mem_latt_iff_of_latt_eq {w} (h : Kron.pt X.P g.t ∈ latticeOffS S A') (k : latticeOffS S (X.emb (onW g.m) * A) = latticeOffS S A') : g.mv X w ∈ latticeOffS S A' ↔ w ∈ latticeOffS S A := by
  rw [Aff.mv, add_mem_cancel_left h, ← k, act_eq, mulVec_mem_latt_mul_iff]

theorem mv_mem_latt_iff_of_mem_grp (hw : wild p K ⊆ S) (h : g ∈ grp X S a) (w) : g.mv X w ∈ latticeOffS S (ad false a) ↔ w ∈ latticeOffS S (ad false a) := by
  rw [grp_iff] at h
  refine mv_mem_latt_iff_of_latt_eq (pt_mem hw h.1) ?_
  rw [onW_eq_ad_false, emb_ad, ← map_mul]
  exact latt_ad_eq_of_inv_mul_mem_lat hw ((fixes_mul h.2.1).2 (by simp)) ((fixes_mul h.2.2).2 (by simp))

theorem latt_ad_le_of_integral {a₁ : GA K n} (le : ∀ i j, idem Sᶜ * (a.1⁻¹ * a₁).val i j ∈ integralFiniteAdeles₈ K) : latticeOffS S (ad false a) ≤ latticeOffS S (ad false (a₁, a.2)) :=
  latt_le_of_inv_mul_integral fun i j => by rw [← map_inv, ← map_mul, val_ad]; simpa [-transpose_mul] using idem_mem.1 (le j i)

theorem fibGrp_mv_mem_latt_iff (hw : wild p K ⊆ S) {a₁ : GA K n} (le : ∀ i j, idem Sᶜ * (a.1⁻¹ * a₁).val i j ∈ integralFiniteAdeles₈ K) (g : fibGrp X S a) (w) :
    g.1.1.mv X w ∈ latticeOffS S (ad false (a₁, a.2)) ↔ w ∈ latticeOffS S (ad false (a₁, a.2)) := by
  have h := grp_iff.1 g.1.2
  refine mv_mem_latt_iff_of_latt_eq (latt_ad_le_of_integral le (pt_mem hw h.1)) ?_
  rw [onW_eq_ad_false, emb_ad, ← map_mul]
  exact latt_ad_eq_of_inv_mul_mem_lat hw (by simp [show g.1.1.m.1 = 1 from g.2]) ((fixes_mul h.2.2).2 (by simp))

namespace IsCh
variable (h : IsCh X T c)
include h

theorem val_add (o : IsRationalAmalgamSimplex X T s) (i : IsSchwartzOnS S φ) (j : IsSchwartzOnS S ψ) : latticeIntegral S A c s (φ + ψ) = latticeIntegral S A c s φ + latticeIntegral S A c s ψ :=
  .trans (congrArg (integ _) (funext fun _ => ite_add_zero)) (integ_add (h.dist s o) (i.isSchwartz_onLat A) (j.isSchwartz_onLat A))

theorem val_map (o : IsRationalAmalgamSimplex X T s) (i : IsSchwartzOnS S φ) (L : W →ₗ[R] V) : (latticeIntegral S A c s fun w => L (φ w)) = L (latticeIntegral S A c s φ) :=
  .trans (congrArg (integ _) (funext fun _ => by simp [onLat, apply_ite L])) (integ_map (h.dist s o) (i.isSchwartz_onLat A) L)

theorem val_smul (o : IsRationalAmalgamSimplex X T s) (i : IsSchwartzOnS S φ) (r : R) : latticeIntegral S A c s (r • φ) = r • latticeIntegral S A c s φ := h.val_map o i (r • .id)

theorem val_null (o : IsRationalAmalgamSimplex X T s) (i : IsSchwartzOnS S φ) (z : ∀ w ∈ AmalgamFibre.supp X S s, φ w = 0) : latticeIntegral S A c s φ = 0 :=
  integ_eq_zero (i.isSchwartz_onLat A) fun U u l => h.supp s U o u (Set.disjoint_left.2 fun w m k => l m (by simp [onLat, z w (supp_univ_le k)]))

theorem val_move (o : IsRationalAmalgamSimplex X T s) (i : IsSchwartzOnS S φ) (l : ∀ w, g.mv X w ∈ latticeOffS S A' ↔ w ∈ latticeOffS S A) :
    latticeIntegral S A' c (s.map (.move g)) (fun w => wt X S χ g.m • φ (g⁻¹.mv X w)) = (χ (part S (princ g.m.2.det)) : R) • latticeIntegral S A c s φ := by
  have o' := ok_map_move_of_mem_grp (g := g) grp_univ o
  refine (h.val_smul o' (i.mv X g⁻¹) _).trans ?_
  rw [wt, mul_smul, latticeIntegral, latticeIntegral, ← integ_congr (i.isSchwartz_onLat A) fun U u _ => h.sym g s U o u,
    integ_mul_left (by simpa using (h.dist _ o').empty) (i.isSchwartz_onLat A), ← integ_image (e := g.mv X) (mvHomeo X g).surjective]
  congr 3; funext; simp [onLat, l]

theorem val_cob (o : IsRationalAmalgamSimplex X T s) (i : IsSchwartzOnS S φ) : cob (latticeIntegral S A c · φ) s = latticeIntegral S A (fun s U => cob (c · U) s) s φ :=
  (integ_cob (fun t l => h.dist t (admissible_mono l o)) (i.isSchwartz_onLat A)).symm

theorem uni_lin : LinOn ((uni X S χ a T).sub s) (latticeIntegral S A c s) := .of_comb fun r φ i ψ j => by
  by_cases o : Ok X S a T s <;> simp only [uni_sub, o, if_true, if_false, mem_sch_iff_isSchwartzOnS, Submodule.mem_bot] at i j
  · rw [h.val_add (al_of_ok o) (i.smul r) j, h.val_smul (al_of_ok o) i]
  · simp [i, j, latticeIntegral_zero₂ X]

theorem uni_null {φ} (i : φ ∈ (uni X S χ a T).sub s) (z : φ ∈ (uni X S χ a T).null s) : latticeIntegral S A c s φ = 0 := by
  obtain rfl | ⟨o, i⟩ := mem_ite_bot.1 i
  exacts [latticeIntegral_zero₂ X, h.val_null (al_of_ok o) (mem_sch_iff_isSchwartzOnS.1 i) z]

theorem uni_move {φ} (i : φ ∈ (uni X S χ a T).sub s) {g : grp X S a} (l : ∀ w, g.1.mv X w ∈ latticeOffS S A' ↔ w ∈ latticeOffS S A) :
    latticeIntegral S A' c (s.map (.move g)) ((uni X S χ a T).ρ g φ) = χ (part S (princ g.1.m.2.det)) * latticeIntegral S A c s φ := by
  obtain rfl | ⟨o, i⟩ := mem_ite_bot.1 i
  · rw [(uni_valid.lin g).map_zero, latticeIntegral_zero₂ X, latticeIntegral_zero₂ X, mul_zero]
  · exact h.val_move (al_of_ok o) (mem_sch_iff_isSchwartzOnS.1 i) l

theorem uni_smul {φ} (i : φ ∈ (uni X S χ a T).sub s) (v : W) : (latticeIntegral S A c s fun w => φ w • v) = latticeIntegral S A c s φ • v := by
  obtain rfl | ⟨o, i⟩ := mem_ite_bot.1 i
  · simp only [latticeIntegral_zero₂ X, Pi.zero_apply, zero_smul]; exact latticeIntegral_zero₂ X
  · exact h.val_map (al_of_ok o) (mem_sch_iff_isSchwartzOnS.1 i) (.toSpanSingleton R W v)

theorem isCo {Γ : Type} (ι : Γ → grp X S a) (l : ∀ γ w, (ι γ).1.mv X w ∈ latticeOffS S A ↔ w ∈ latticeOffS S A) (k : ∀ γ, χ (part S (princ (ι γ).1.m.2.det)) = 1) :
    ((uni X S χ a T).res ι).IsCo (latticeIntegral S A c) :=
  ⟨fun _ => gval_eq_zero_of_apply_eq_zero h.nil, fun _ => h.uni_lin (χ := χ), fun _ _ => h.uni_null (χ := χ), fun γ _ _ i _ => (h.uni_move (χ := χ) i (l γ)).trans (by rw [k]; simp)⟩

theorem isCo_uni (hw : wild p K ⊆ S) : (uni (R := R) X S 1 a T).IsCo (latticeIntegral S (ad false a) c) :=
  h.isCo (χ := 1) id (fun g => mv_mem_latt_iff_of_mem_grp hw g.2) fun _ => rfl

end IsCh

theorem IsDistributionCocycle.val_closed (h : IsDistributionCocycle X T c) (o : IsRationalAmalgamSimplex X T s) (i : IsSchwartzOnS S φ) : cob (latticeIntegral S A c · φ) s = 0 :=
  (h.val_cob o i).trans (integ_eq_zero (i.isSchwartz_onLat A) fun U u _ => h.closed s U o u)

theorem IsDistributionCocycle.uni_closed (h : IsDistributionCocycle X T c) {φ} (i : φ ∈ (uni X S χ a T).sub s) : cob (latticeIntegral S A c · φ) s = 0 := by
  obtain rfl | ⟨o, i⟩ := mem_ite_bot.1 i
  · simp [latticeIntegral_zero₂ X]
  · exact h.val_closed (al_of_ok o) (mem_sch_iff_isSchwartzOnS.1 i)

theorem point_mem (sm : IsLocallyConstant (χ ∘ part S)) : point X S χ a ∈ X.ps R S fun _ : Fin 1 => χ := by
  obtain ⟨-, -, -, C, c, z⟩ := Lat.ind_mem (X := X) (S := S) (R := R) a.2
  refine ⟨fun x b t h y => ?_, fun u h x => ?_, ?_, C, c, fun x h => ?_⟩
  · obtain rfl : b = X.nat (Cx.diag t) := Units.ext (Matrix.ext fun i j => h i j (Subsingleton.elim _ _).le)
    simp only [point, ← mul_assoc a.2⁻¹, mul_mem_cancel_right (Lat.part_mem _)]
    rw [smul_eq_mul, mul_comm (Units.val _), ite_mul, zero_mul, map_mul (part S) y, ← mul_assoc x, map_mul X.cls, map_mul (part S), map_mul χ⁻¹, Units.val_mul]
    congr 3
    simp [Side.wt, cls_part, cls_nat, det_diag, part_part]
  · simp only [point, ← mul_assoc a.2⁻¹, mul_mem_cancel_right (Lat.of_cong (part_mem_cong Sᶜ h))]
    simp [cls_part, part_part]
  · filter_upwards [Lat.eventually (p := p) (S := S) a.2, (sm.comp_continuous (continuous_cls X (N := 1))).eventually_eq 1] with x i j y
    simp at j
    simp [point, i, j]
  · rw [point, ← boole_mul, show ite _ _ _ = _ from z x h, zero_mul]

theorem point_act {γ} (h : Fixes X S a.2 γ) (x) : point X S χ a ((X.emb γ)⁻¹ * x) = point X S χ a x * χ (part S (princ γ.det)) := by
  simp [point, fixes_inv_mul h, X.cls_emb, mul_comm]

variable (X S χ a c) in
def capOf (s : List (AmalgamVertex n K)) (F : GA K n × (Fin n → Af K) → W) (m : LeviBlockGroup n (Af K)) : W := point X S χ a m.2 • latticeIntegral S (ad false a) c s fun w => F (m.1, w)

variable {H : Hyp n R X S} {F : GA K n × (Fin n → Af K) → H.W}

theorem valCap_eq (κ : X.KroneckerData R) : H.valCap χ a κ = capOf X S χ a (kc κ) := by funext; rw [Hyp.valCap, val_eq, capOf]

@[simp] theorem capOf_zero : capOf (W := W) X S χ a c s 0 = 0 := funext fun _ => smul_eq_zero_of_right _ (latticeIntegral_zero₂ X)

theorem isSchwartzOnS_slice_of_mem_tens (h : F ∈ tens a H) (x) : IsSchwartzOnS S fun w => F (x, w) := (mem_tens.1 h).1.comp (· x) rfl

theorem IsCh.isCap (k : IsCh X T c) (h : H.Ok χ) : (H.mir χ a T).IsCap (X.leviSys S H.π χ H.𝓘) (·.1.m) AmalgamVertex.levi e (capOf X S χ a c) where
  act g x := Prod.ext rfl (Vx.ext rfl (Set.image_empty _).symm)
  lin t _ := .of_comb fun r F i G j => by
    by_cases o : Ok X S a T t <;> simp only [Hyp.mir_sub, o, if_true, if_false, Submodule.mem_bot] at i j
    · funext m
      refine (congrArg (point X S χ a m.2 • ·) (k.val_add (al_of_ok o) ((isSchwartzOnS_slice_of_mem_tens i m.1).smul r) (isSchwartzOnS_slice_of_mem_tens j m.1))).trans ?_
      simp [k.val_smul (al_of_ok o) (isSchwartzOnS_slice_of_mem_tens i m.1), capOf, smul_comm r]
    · simp [i, j]
  eqv g t _ F i := by
    obtain rfl | ⟨o, i⟩ := mem_sub.1 i
    · rw [(mir_system_valid.lin g).map_zero, capOf_zero, capOf_zero]; rfl
    funext m
    refine (congrArg (point X S χ a m.2 • ·) (k.val_move (χ := χ) (al_of_ok o) (isSchwartzOnS_slice_of_mem_tens i ((X.emb g.1.m.1)⁻¹ * m.1)) (mv_mem_latt_iff_of_mem_grp h.lev.wild g.2))).trans ?_
    simp only [smul_smul, ← point_act (grp_iff.1 g.2).2.2]; rfl
  sub s t l _ F i := by
    obtain rfl | ⟨o, i⟩ := mem_sub.1 i
    · simp
    have o := al_of_ok (admissible_mono l o)
    rw [mem_tens] at i
    exact Submodule.mem_sup_left (Submodule.subset_span ⟨latticeIntegral S (ad false a) c t fun w x => F (x, w),
      integ_mem (k.dist t o).empty (i.1.isSchwartz_onLat _) fun w => ite_mem.2 ⟨fun _ => (i.2 w).1, fun _ => zero_mem _⟩, _, point_mem (a := a) (h.smooth 0),
      funext fun m => congrArg (point X S χ a m.2 • ·) (k.val_map o i.1 (.proj m.1))⟩)
  null s t l _ F i z := by
    obtain rfl | ⟨o, i⟩ := mem_sub.1 i
    · simp
    exact mem_vanish.2 fun m j => smul_eq_zero_of_right _ (k.val_null (al_of_ok (admissible_mono l o)) (isSchwartzOnS_slice_of_mem_tens i _) fun w u =>
      z _ ⟨by rwa [List.map_map] at j, supp_mono l u⟩)

theorem cob_capOf (m) : cob (capOf X S χ a c · F) t m = point X S χ a m.2 • cob (latticeIntegral S (ad false a) c · fun w => F (m.1, w)) t := by
  rw [ArtinSoluble.Z.K.cob_apply, ← ArtinSoluble.Z.K.cob_smul]; rfl

theorem IsDistributionCocycle.isCocycle (k : IsDistributionCocycle X T c) (h : H.Ok χ) : (H.mir χ a T).IsCocycle (X.leviSys S H.π χ H.𝓘) (·.1.m) AmalgamVertex.levi e (capOf X S χ a c) :=
  ⟨k.isCap h, fun s t l _ F i => by
    obtain rfl | ⟨o, i⟩ := mem_sub.1 i
    · simp
    exact mem_vanish.2 fun m _ => by rw [cob_capOf, k.val_closed (al_of_ok (admissible_mono l o)) (isSchwartzOnS_slice_of_mem_tens i _), smul_zero]⟩

end ArtinAllFields.Zeta.ParabolicAmalgam
