import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.CuspFormClass.GreenForm
import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.CuspFormClass.Graphs.Defs

namespace FormsAsCovers.Infinity.True

open Tests Space Sheaves Filter Topology Finset FormsAsCovers.Infinity.Norm Setup Near.Arch
open Near (DeepNorm KilledByDominatedDivisor IsBand NormOn)
open MvPolynomial (X)

variable {P : Type} {Y : Space P} {m l q : ℕ} {F : Setup Y} {Z : Y.Convex} {τ V W D : P → ℝ} {U : Ultrafilter P} {π : Patches P} {K R S : ℝ} {g h : F.coords}
  {Φ : Ultrafilter P → ℝ → List (Term F (m + 1)) → Prop}

theorem sized_mono (s : Sized g R) (l : R ≤ S) : Sized g S :=
  ⟨s.1.trans_le l, fun p => (s.2 p).trans l, s.3.mono l, s.4.mono (pow_le_pow_left₀ s.1.le l 2)⟩

theorem poly_congr {L} (e : F.z * g.1 =ᶠ[L] F.z * h.1) (G : List (Term F m)) : F.cls L (poly g G) = F.cls L (poly h G) := by
  simp only [cls_poly]; congr 2; ext a; congr 1
  exact Near.Arch.cls_congr (by simpa only [Subalgebra.coe_mul, ← mul_assoc] using! e.mul (.refl _ a.f.1)) (g * a.f).2.one (h * a.f).2.one

variable (q F Z τ V W D π K) in
structure Sound : Prop extends Rapid q F π where
  band : IsBand Y F.z W
  div : τ ∈ Y.Div ∧ V ∈ Y.Div
  depth : V ≤ W ∧ W ≤ τ
  nonneg : 0 ≤ D
  le : D ≤ (V - F.z) ⊔ 0
  tame : D ∈ F.Tame
  weight (i : ℕ) (p : P) : |π.w i p| ≤ 1
  edge (i : ℕ) : π.G i ∈ Y.Div ∧ π.G i ≤ π.e i
  size (i : ℕ) : 1 ≤ π.r i ∧ π.r i ≤ (i + 2) ^ q ∧ F.Dom (π.r i) (π.w i * (D ⊓ π.e i))
  cutoff (l : ℕ) : ∃ g : F.coords, F.z * g.1 = trim F.z W D l ∧ OnBase Z g ((l + 2) ^ q) ∧
    ∀ i : ℕ, Bounded F (X (π.w i * (F.z * g.1 ⊓ π.e i))) ((i + 2) ^ q * (l + 2) ^ q)
  patch (i : ℕ) : ∀ᶠ T in F.theories, ∀ s, ∀ t ≥ s, IsLong F τ W D Empty.elim K T s →
    DeepNorm T F.z W (fun M => T.LiesOn F.z M ∧ KilledByDominatedDivisor T 1 (π.G i) M) (π.Θ i) t → DeepNorm T F.z W (fun M => T.LiesOn F.z M ∧ T.LiesOn W M) (π.cycle D i) t →
      DeepNorm T F.z W (T.LiesOn W) (π.cycle D i) ((i + 2) ^ q * t)

variable (F V W D Φ) in
def IsShallow (l : ℕ) (ζ : Tests.Poly P) : Prop := ∀ k ≤ l, ∀ U, Level F W k U → (∀ᶠ p in U, F.z p ≤ 2 * V p) →
  ∃ G, Φ U (1 / (l + 2)) G ∧ ∀ d : F.coords, F.z * d.1 =ᶠ[F.near F.z U] D → F.cls (F.near F.z U) ζ = F.cls (F.near F.z U) (poly d G)

noncomputable def vertical (z : P → ℝ) : Ideal (Tests.Poly P) := .span (X '' {v | ∀ p, z p = 0 → v p = 0})

variable (m D π) in
def IsPlain (z : P → ℝ) (ζ : ℕ → Tests.Poly P) : Prop :=
  ∀ j, ((∀ i, (π.Θ i).IsHomogeneous m) → (ζ j).IsHomogeneous (1 + m)) ∧ ∃ I ≥ j, ζ j - π.upto D I ∈ vertical z

theorem isHomogeneous_upto (h : ∀ i, (π.Θ i).IsHomogeneous m) (D I) : (π.upto D I).IsHomogeneous (1 + m) :=
  .sum _ _ _ fun i _ => (MvPolynomial.homogeneousSubmodule _ ℝ _).smul_mem _ ((MvPolynomial.isHomogeneous_X ℝ _).mul (h i))

theorem plain_correction (g : F.coords) (G : List (Term F m)) (pos : ∀ i, 0 ≤ π.e i) (I) : letI ζ := poly g G - π.upto (F.z * g.1) I
    ((∀ i, (π.Θ i).IsHomogeneous m) → ζ.IsHomogeneous (1 + m)) ∧ ζ ∈ vertical F.z :=
  ⟨fun h => .sub ((MvPolynomial.homogeneousSubmodule _ ℝ (1 + m)).list_sum_mem (List.forall_mem_map.2 fun a _ => (MvPolynomial.isHomogeneous_X ℝ _).mul
    (by simpa using MvPolynomial.IsHomogeneous.prod univ _ _ fun i _ => MvPolynomial.isHomogeneous_X ℝ (a.u i).1))) (isHomogeneous_upto h _ _),
    sub_mem (list_sum_mem (List.forall_mem_map.2 fun _ _ => Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨_, by simp +contextual, rfl⟩)))
      (sum_mem fun i _ => Submodule.smul_of_tower_mem _ _ (Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨_, fun p z => by simp [z, show 0 ≤ π.e i p from pos i p], rfl⟩)))⟩

variable (F Z W D π) in
structure IsStep (B : ℝ) (l : ℕ) (ζ : Tests.Poly P) : Prop where
  far (N : ℕ) (U : Ultrafilter P) : (∀ᶠ p in U, l * F.z p < W p) → ‖(long N F Z).cls (F.near F.z U) ζ‖ ≤ B / (l + 2)
  rest (N : ℕ) (U : Ultrafilter P) {k : ℕ} : k ≤ l → Level F W k U → ∃ Q ∈ F.polys, ‖F.cls (F.near F.z U) Q‖ ≤ B ∧
    ‖(long N F Z).cls (F.near F.z U) (ζ + π.upto D (2 * l + 5) - X D * Q)‖ ≤ B / (k + 2) * (1 / (N + 1) + 1 / (l + 2))

variable (F Z W D π) in
def Steps (ζ : ℕ → Tests.Poly P) : Prop :=
  ∃ B > 0, ∀ j, ∃ l ≥ j, ∃ ξ ∈ F.polys, ζ j = ξ + π.upto D (2 * l + 5) ∧ ξ ∈ shallow Y F.z W (2 * l + 4) ∧ IsStep F Z W D π B l ξ

namespace Sound

variable (s : Sound q F Z τ V W D π K)
include s

theorem tidy : Tidy F τ W D Empty.elim π fun i => (i + 2) ^ q :=
  ⟨s.band.dW, s.depth.2, s.nonneg, s.le.trans (sup_le_sup_right ((sub_le_self _ F.nonneg).trans s.depth.1) _), s.tame, nofun, s.weight, fun i => ⟨s.tube i, (s.edge i).2⟩,
    (s.size · |>.1), (s.size · |>.2.1), (s.size · |>.2.2), s.bounded,
    (s.summable (q + q)).of_nonneg_of_le (fun i => by have := (s.size i).1; positivity) fun i => by grw [(s.size i).2.1, pow_add]⟩

theorem tidy_long (N) : Tidy (long N F Z) τ W D Empty.elim π fun i => (i + 2) ^ q :=
  { s.tidy with tame := tame_long s.tame, base := nofun, dom := fun i => dom_long (s.size i).2.2 (s.tidy.pos i).le, bounded := fun i => bounded_long (s.bounded i) }

theorem inside_or (U : Ultrafilter P) : (∀ᶠ p in U, F.z p ≤ 2 * V p) ∨ D =ᶠ[F.near F.z U] 0 := (U.em _).imp_right fun h => by
  have := s.band.dz; have := s.div.2
  exact (near_of (E := (2 : ℝ) • (F.z - V)) (by divisor) (h.mono fun p h => by dsimp; linarith)).mono fun p h =>
    le_antisymm ((s.le p).trans (max_le (by dsimp at h ⊢; linarith) le_rfl)) (s.nonneg p)

theorem cycle_zero {v i L} (e : v =ᶠ[L] 0) (t : π.w i * (v ⊓ π.e i) ∈ F.Tame) : F.cls L (π.cycle v i) = 0 := by
  rw [Patches.cycle, map_mul, Near.Arch.cls_zero (e.mono fun p e => by simp [e, show 0 ≤ π.e i p from s.tube i p]) t, zero_mul]

theorem sloped {v} (pos : 0 ≤ v) (le : v ≤ W ⊔ 0) (t : ∀ i, π.w i * (v ⊓ π.e i) ∈ F.Tame) {N} (total : ∑ i ∈ range N, |π.c i| * (i + 2) ^ q ≤ S) :
    Sloped F K (W ⊔ 0) (π.upto v N) S :=
  (Sloped.sum (fun i => ((s.bounded i).sloped le_sup_right (tame_div (t i)) one_pos fun p => by
    grw [Pi.mul_apply, abs_mul, s.weight, abs_of_nonneg (le_inf pos (s.tube i) p), ← le p]; simp).smul (π.c i)) _).mono (by simpa)

variable (pt : Pointwise m F Z τ V W π Φ)
include pt

set_option maxHeartbeats 800000 in
theorem exists_correction : ∃ B > 0, ∀ᶠ l : ℕ in atTop, ∃ ζ ∈ F.polys, (((∀ i, (π.Θ i).IsHomogeneous (m + 1)) → ζ.IsHomogeneous (1 + (m + 1))) ∧ ζ ∈ vertical F.z) ∧
    IsStep F Z W D π B l ζ ∧ IsShallow F V W D Φ l (ζ + π.upto D (2 * l + 5)) ∧ ∀ N : ℕ,
    IsCorrection (long N F Z) τ W D Empty.elim π K B (B * (1 / (N + 1) + 1 / (l + 2))) l (2 * l + 5) ζ := by
  obtain ⟨B, pB, green⟩ := pt.green (2 * q + 1)
  obtain ⟨S, pS, total⟩ := s.exists_sum (3 * q + 1)
  have one (l : ℕ) : (1 : ℝ) ≤ l + 2 := by linarith [l.cast_nonneg (α := ℝ)]
  have total' (k) (le : k ≤ 3 * q + 1) (I : Finset ℕ) : ∑ i ∈ I, |π.c i| * (i + 2) ^ k ≤ S := (total I).trans' (by gcongr; exact one _)
  have := local_to_sheaf_const_pos F; have := F.one_le; have dz := s.band.dz; have dW := s.band.dW
  obtain ⟨C, pC, C₁, C₂⟩ := ((eventually_gt_atTop 0).and ((eventually_ge_atTop (B + 2 + S + S)).and (eventually_ge_atTop (2 * B + (F.R * fee F * B + S + S))))).exists
  refine ⟨C, pC, (tendsto_natCast_atTop_atTop.eventually_ge_atTop B).mono fun l late => ?_⟩
  obtain ⟨G, green⟩ := green (2 * l + 5) (1 / (l + 2)) (by positivity)
  obtain ⟨g, eq, base, dom⟩ := s.cutoff l
  have pos : 0 ≤ F.z * g.1 := eq ▸ s.tidy.trim_nonneg l
  have below : F.z * g.1 ≤ D := eq.trans_le inf_le_left
  have le := below.trans s.tidy.le
  have tame (i) : π.w i * (F.z * g.1 ⊓ π.e i) ∈ F.Tame := MvPolynomial.X_mem_supported.1 (dom i).mem
  have mem : π.upto (F.z * g.1) (2 * l + 5) ∈ F.polys := sum_mem fun i _ => F.polys.smul_mem (mul_mem (dom i).mem (s.bounded i).mem) _
  have null {L} (e : F.z * g.1 =ᶠ[L] 0) : F.cls L (poly g G) = 0 := by rw [poly_congr (h := 0) (by simpa), cls_poly]; simp
  have cases (U : Ultrafilter P) {j : ℕ} (on : ∀ᶠ p in U, j * F.z p < W p) :
      F.z * g.1 =ᶠ[F.near F.z U] 0 ∨ ∃ k ≥ j, (k ≤ 2 * l + 5 ∧ Level F W k U) ∧ IsGreen Z W π (2 * q + 1) B (1 / (l + 2)) k U G := by
    obtain off | inV := (s.inside_or U).symm
    · exact .inl (off.mono fun p e => le_antisymm ((below p).trans e.le) (pos p))
    obtain top | deep := U.em fun p => W p ≤ (2 * l + 5 : ℕ) * F.z p
    · exact .inr ((exists_level (on.and top)).imp fun k h => ⟨h.1, ⟨h.2.1.le, h.2.2⟩, (green k h.2.1 U h.2.2 inV).1⟩)
    exact .inl ((near_of (E := W - (2 * l + 4 : ℝ) • F.z) (by divisor) (deep.mono fun p h => by push_cast at h; dsimp; linarith)).mono fun p h =>
      eq ▸ s.tidy.trim_zero fun _ => (sub_pos.1 h).le)
  have same {L} (near : F.z * g.1 =ᶠ[L] D) : F.cls L (poly g G - π.upto (F.z * g.1) (2 * l + 5) + π.upto D (2 * l + 5)) = F.cls L (poly g G) := by
    have this (i) := Near.Arch.cls_congr (EventuallyEq.rfl.mul (near.inf .rfl)) (tame i) (s.tidy.tame_patch i)
    simp only [map_add, map_sub, Patches.upto, Patches.cycle, map_sum, map_smul, map_mul (F.cls _), this, sub_add_cancel]
  have far (N) (U : Ultrafilter P) (deep : ∀ᶠ p in U, l * F.z p < W p) : ‖(long N F Z).cls (F.near F.z U) (poly g G - π.upto (F.z * g.1) (2 * l + 5))‖ ≤ C / (l + 2) := by
    obtain off | ⟨k, lk, ⟨short, -⟩, h⟩ := cases U deep
    · refine (norm_long (sub_mem (poly_mem _ _) mem)).trans ?_
      simp only [map_sub, null off, Patches.upto, map_sum, map_smul, s.cycle_zero off (tame _), smul_zero, sum_const_zero, sub_self, norm_zero]; positivity
    obtain ⟨t, -, tight, close⟩ := h.close (late.trans (mod_cast lk))
    have a := norm_mul_le_of_le ((bounded_X base.one base.pos).cls (F.near F.z U)) close
    have b := norm_sum_le_of_le (n := fun i => |π.c i| * (i + 2) ^ 0 / (k + 2)) (range k) (f := fun i => π.c i • (F.cls (F.near F.z U) (π.cycle (F.z * g.1) i) -
        t i • (F.co (F.near F.z U) g * F.cls (F.near F.z U) (π.Θ i)))) fun i lt => by
      grw [norm_smul, tight i (mem_range.1 lt) (R := (k + 2) ^ q * (k + 2) ^ q) (sized_mono base.1 (by grw [show l ≤ k from lk]; exact le_mul_of_one_le_left (by positivity) (one_le_pow₀ (one k))))
        pos le ((dom i).mono (by gcongr; exact (mem_range.1 lt).le)), Real.norm_eq_abs]
      exact le_of_eq (by field_simp; ring)
    have c := norm_sum_le_of_le (n := fun i => |π.c i| * (i + 2) ^ (3 * q + 1) / (k + 2)) (Ico k (2 * l + 5))
        (f := fun i => π.c i • F.cls (F.near F.z U) (π.cycle (F.z * g.1) i)) fun i lt => by
      grw [norm_smul, Patches.cycle, ((dom i).mul (s.bounded i)).cls, show l ≤ k from lk, (mem_Ico.1 lt).1, Real.norm_eq_abs]
      exact le_of_eq (by field_simp; ring)
    grw [← sum_div, total' 0 (by omega)] at b; grw [← sum_div, total] at c
    have := norm_add_le_of_le (h.rest N base) ((norm_long (sub_mem (mul_mem (X_mem g.2.one) (frozen_mem (U := U) (G := G))) mem)).trans
      ((congrArg _ (by
        simp only [Patches.upto, ← sum_range_add_sum_Ico _ short, map_sub, map_add, map_mul (F.cls _), map_sum, map_smul, co_apply, mul_sub, mul_sum, mul_smul_comm, smul_sub,
          sum_sub_distrib, mul_smul]; abel)).trans_le (norm_sub_le_of_le (norm_sub_le_of_le a b) c)))
    rw [← map_add, sub_add_sub_cancel] at this
    refine this.trans (le_trans (b := C / (k + 2)) ?_ (by gcongr))
    grw [div_le_one_of_le₀ (one l) (by positivity), div_le_one_of_le₀ (a := 1) (b := (N + 1 : ℝ)) (by simp) (by positivity), show l ≤ k from lk, ← C₂,
      pow_le_pow_right₀ (one k) (by omega : q ≤ 2 * q)]
    exact le_of_eq (by field_simp; ring)
  have rest (N U) {k} (lk : k ≤ l) (level : Level F W k U) : ∃ Q ∈ F.polys, ‖F.cls (F.near F.z U) Q‖ ≤ C ∧ ‖(long N F Z).cls (F.near F.z U)
      (poly g G - π.upto (F.z * g.1) (2 * l + 5) + π.upto D (2 * l + 5) - X D * Q)‖ ≤ C / (k + 2) * (1 / (N + 1) + 1 / (l + 2)) := by
    have near : F.z * g.1 =ᶠ[F.near F.z U] D := eq ▸ s.tidy.trim_eq (level.mono fun p h => by have : 0 ≤ F.z p := F.nonneg p; grw [h.2, lk])
    have mem' := add_mem (sub_mem (poly_mem g G) mem) (show π.upto D (2 * l + 5) ∈ _ from sum_mem fun i _ => F.polys.smul_mem (s.tidy.bounded_cycle i).mem _)
    obtain off | inV := (s.inside_or U).symm
    · refine ⟨0, zero_mem _, by simpa using pC.le, ?_⟩
      grw [mul_zero, sub_zero, norm_long mem', same near, null (near.trans off), norm_zero]; positivity
    have h := (green k (by omega) U level inV).1
    obtain ⟨d, ed, base, -⟩ := s.cutoff k
    have near' : F.z * d.1 =ᶠ[F.near F.z U] D := ed ▸ s.tidy.trim_eq (level.mono fun _ => And.right)
    refine ⟨_, frozen_mem, h.bound.trans (by linarith), (congrArg _ (cls_long (sub_mem mem' (mul_mem (X_mem s.tame) frozen_mem))
      (sub_mem (poly_mem d G) (mul_mem (X_mem d.2.one) frozen_mem)) ?_)).trans_le ((h.rest N base).trans ?_)⟩
    · rw [map_sub, same near, map_sub, map_mul, map_mul, poly_congr (near.trans near'.symm), Near.Arch.cls_congr near' d.2.one s.tame]
    gcongr ?_ * _
    grw [← pow_le_pow_right₀ (one k) (by omega : q + 1 ≤ 2 * q + 1), ← show B ≤ C by linarith]; exact le_of_eq (by field_simp; ring)
  refine ⟨poly g G - π.upto (F.z * g.1) (2 * l + 5), sub_mem (poly_mem _ _) mem, plain_correction g G s.tube _, ⟨far, rest⟩, fun k le U level on =>
    have near : F.z * g.1 =ᶠ[F.near F.z U] D := eq ▸ s.tidy.trim_eq (level.mono fun p h => by have : 0 ≤ F.z p := F.nonneg p; grw [h.2, le])
    ⟨G, (green k (by omega) U level on).2, fun d e => (same near).trans (poly_congr (near.trans e.symm) G)⟩, fun N => ⟨polys_long (sub_mem (poly_mem _ _) mem), sub_mem
    (list_sum_mem (List.forall_mem_map.2 fun b _ => Ideal.mul_mem_right _ _ (X_mem_shallow (tame_div (g * b.f).2.one) fun p h => ?_)))
    (sum_mem fun i _ => Submodule.smul_of_tower_mem _ _ (Ideal.mul_mem_right _ _ (X_mem_shallow (tame_div (tame i)) fun p h => ?_))), ?_, fun U fin deep => ?_, fun U fin top => ?_⟩⟩
  · rw [Subalgebra.coe_mul, ← mul_assoc, eq]; simp [s.tidy.trim_zero h]
  · rw [eq]; simp [s.tidy.trim_zero h, show 0 ≤ π.e i p from s.tube i p]
  · have a : Sloped F K (W ⊔ 0) (poly g G) (B + 2) := by
      rw [poly, ← Fin.sum_univ_fun_getElem]
      refine sloped_of_frozen pos le (by divisor) _ (fun _ => prod_mem fun _ _ => X_mem (Subtype.prop _)) pB.le fun U on => ?_
      rw [Fin.sum_univ_fun_getElem G fun a => value U a.f • ∏ i, (X (a.u i).1 : Tests.Poly P)]
      obtain off | ⟨k, -, -, h⟩ := cases U (j := 0) (on.mono fun p q => by simpa using (mul_pos q.1 q.2).trans_le (le p))
      · obtain ⟨p, a, b⟩ := (on.and (le_near (on.mono fun _ => And.left) off)).exists
        exact ((mul_pos a.1 a.2).ne' b).elim
      exact h.bound
    have := (a.add ((s.sloped pos le tame (total' q (by omega) (range (2 * l + 5)))).smul (-1))).add
      (s.sloped s.nonneg s.tidy.le s.tidy.tame_patch (total' q (by omega) (range (2 * l + 5))))
    rw [neg_one_smul, ← sub_eq_add_neg] at this
    exact theories_long (this.mono (b := C) (by simpa))
  · exact (far N U (deep.mono fun _ => sub_pos.1)).trans (by grw [← le_add_of_nonneg_left (b := 1 / (N + 1 : ℝ)) (by positivity), mul_one_div])
  obtain ⟨k, -, lt, level⟩ := exists_level (F := F) (W := W) (l := 0) (L := l + 1) (top.mono fun p q => ⟨by simpa using (lt_min_iff.1 q).2, by simpa using (lt_min_iff.1 q).1.le⟩)
  obtain ⟨Q, mQ, bound, le⟩ := rest N U (Nat.le_of_lt_succ lt) level
  exact ⟨fun _ => Q, fun _ => ⟨polys_long mQ, (norm_long mQ).trans bound⟩, by rw [Fintype.sum_unique]; exact le.trans (by grw [div_le_self pC.le (one k)])⟩

theorem based_decay (i r : ℕ) : ∀ᶠ l : ℕ in atTop, ∀ U, Level F W l U → Based F U (fun _ : Unit => D) (π.cycle D i) ((i + 2) ^ q) (1 / (l + 2) ^ r) := by
  obtain ⟨B, -, green⟩ := pt.green (2 * q + r)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop B, eventually_gt_atTop i] with l late lt U level
  obtain off | inV := (s.inside_or U).symm
  · exact based_of_norm (by positivity) (by rw [s.cycle_zero off (s.tidy.tame_patch i), norm_zero]; positivity)
  obtain ⟨G, green⟩ := green (l + 1) 1 one_pos
  obtain ⟨t, one, tight, -⟩ := (green l l.lt_succ_self U level inV).1.close late
  obtain ⟨g, eq, base, dom⟩ := s.cutoff l
  have near : F.z * g.1 =ᶠ[F.near F.z U] D := eq ▸ s.tidy.trim_eq (level.mono fun _ => And.right)
  refine ⟨fun _ => t i • π.Θ i, fun _ => ⟨F.polys.smul_mem (s.bounded i).mem _, by grw [map_smul, norm_smul, Real.norm_eq_abs, one, (s.bounded i).cls, one_mul]⟩, ?_⟩
  refine (congrArg _ ?_).trans_le ((tight i lt (R := (l + 2) ^ q * (l + 2) ^ q) (sized_mono base.1 (le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by linarith [l.cast_nonneg (α := ℝ)]))))
    (eq ▸ s.tidy.trim_nonneg l) (eq.trans_le (inf_le_left.trans s.tidy.le)) ((dom i).mono (by gcongr))).trans
      (le_of_eq (by field_simp; ring)))
  simp only [Fintype.sum_unique, map_sub, Patches.cycle, map_mul (F.cls _), map_smul, mul_smul_comm, ← co_apply, Near.Arch.cls_congr near g.2.one s.tame,
    Near.Arch.cls_congr (EventuallyEq.rfl.mul (near.inf .rfl)) (MvPolynomial.X_mem_supported.1 (dom i).mem) (s.tidy.tame_patch i)]

theorem based_cycle (i) {ε} (pε : 0 < ε) : ∀ᶠ l : ℕ in atTop, ∀ U, Level F W l U → Based F U (fun _ : Unit => D) (π.cycle D i) ((i + 2) ^ q) ε :=
  ((s.based_decay pt i 1).and (eventually_inv pε)).mono fun _ h U level => (h.1 U level).mono le_rfl h.2

theorem deepNorm (i : ℕ) : ∀ᶠ T in F.theories, ∀ s, IsLong F τ W D Empty.elim K T s →
    DeepNorm T F.z W (T.LiesOn W) (π.cycle D i) ((i + 2) ^ (q + q) * (|K| * (2 * fee F + 2)) * s) := by
  have pos (j : ℕ) : (0 : ℝ) < 1 / (j + 1) := by positivity
  have late {Q : ℕ → Sheaves P → Prop} (h : ∀ᶠ l in atTop, ∀ᶠ T in F.theories, Q l T) : ∀ᶠ T in F.theories, ∀ᶠ l in atTop, Q l T :=
    (eventually_countable_forall.2 fun l => eventually_imp_distrib_left.2 (id (α := ∀ᶠ T in F.theories, Q l T))).mono fun _ => h.mono
  have deep {Q : Ultrafilter P → Prop} (h : ∀ᶠ l in atTop, ∀ U, IsFinite F τ U → Level F W l U → Q U) :
      ∀ᶠ l : ℕ in atTop, ∀ U, IsFinite F τ U → (∀ᶠ p in U, 0 < (W - (l : ℝ) • F.z) p) → Q U := (eventually_forall_ge_atTop.2 h).mono fun l h U fin on =>
    let ⟨_, top⟩ := fin.2; let ⟨k, le, _, level⟩ := exists_level (F := F) (W := W) ((on.and top).mono fun p h => ⟨sub_pos.1 h.1, (s.depth.2 p).trans h.2.le⟩); h k le U fin level
  have h := s.band; have dG := (s.edge i).1
  filter_upwards [eventually_countable_forall.2 fun j => late ((deep (pt.edge i _ (pos j))).mono fun l x =>
      (normOn_of_based (K := K) (u := Empty.elim) (s.bounded i).mem nofun (concave_deep h l) (inf_div dG (h.deep l)) s.div.1 le_rfl (pos j)
        fun U f d => based_of_norm le_rfl (x U f (d.mono fun _ q => (lt_min_iff.1 q).2) (d.mono fun _ q => (lt_min_iff.1 q).1))).and (F.rich (eventually_inf dG (h.deep l)))),
    eventually_countable_forall.2 fun j => late ((deep ((s.based_cycle pt i (pos j)).mono fun _ h U _ => h U)).mono fun l =>
      normOn_of_based (K := K) (s.tidy.bounded_cycle i).mem (fun _ => s.tame) (concave_deep h l) (h.deep l) s.div.1 (s.bounded i).nonneg (pos j)), s.patch i]
    with T edge cycle patch t long
  obtain ⟨j, lt⟩ := exists_nat_one_div_lt long.pos
  have one := long.rules.one_le; have := long.pos; have := local_to_sheaf_const_pos F
  have big : (1 : ℝ) ≤ (i + 2) ^ q := one_le_pow₀ (by linarith [i.cast_nonneg (α := ℝ)])
  have le : K * (2 * t) ≤ K * (t * fee F * ((i + 2) ^ q + 1) + 2 * t) := by gcongr _ * ?_; exact le_add_of_nonneg_left (by positivity)
  refine (patch t _ (le.trans' (by nlinarith)) long ((edge j).mono fun l x c χ test M on => (x.1 long.shallow t long.pos nofun).mono (le.trans' (by grw [lt]; simp)) test
      ⟨on.1.1, on.2, fun N i => x.2 N (on.1.2.inherits i).liesOn⟩)
    ((cycle j).mono fun l x c χ test M on => (x long.shallow t long.pos fun _ => long.point).mono (by grw [lt]; simp) test ⟨on.1.1, on.2, fun _ _ => id⟩)).mono ?_
  rw [pow_add, mul_assoc _ _ t, mul_assoc (_ ^ q), abs_of_pos (one_pos.trans_le one)]; gcongr _ * ?_
  linarith [le_mul_of_one_le_left (show 0 ≤ K * t * (fee F + 2) by positivity) big]

end Sound

variable (F) in
abbrev wider : Setup Y := { F with R := F.R + 1, one_le := F.one_le.trans (lt_add_one _).le }

theorem Sound.exists_steps {ι n} {A : ι → Norm.Atlas n F.toFibre} {ω} (s : Sound q (wider F) Z τ V W D π K) (pt : Pointwise m (wider F) Z τ V W π (Follows A ω)) :
    ∃ c > (0 : ℝ), ∃ B ζ, (Steps (wider F) Z W D π ζ ∧ IsPlain (m + 1) D π F.z ζ) ∧ Computes (F := wider F) m A τ V W D ω ζ ∧ IsNear F τ W D (fun _ : Unit => c • Z.1) π K B ζ := by
  obtain ⟨B, pB, x⟩ := s.exists_correction pt
  choose l late ζ mem plain step top x using fun j => ((eventually_ge_atTop j).and x).exists
  have := local_to_sheaf_const_pos (wider F)
  have upto := s.tidy.deep_upto (b := fun i => (i + 2) ^ (q + q) * (|K| * (2 * fee (wider F) + 2))) (fun _ => by positivity)
    (by simpa only [mul_assoc] using (s.summable (q + q)).mul_right (|K| * (2 * fee (wider F) + 2)))
  generalize e : (∑' i, |π.c i| * _) + 1 = S at upto
  have pS : 0 ≤ S := e ▸ add_nonneg (tsum_nonneg fun _ => by positivity) zero_le_one
  have all (N) := eventually_inf_principal.1 <| (eventually_countable_forall.2 fun j => (x j N).isTest (s.tidy_long N) s.band s.div.1 pB.le (by positivity) pS).and
    (theories_long (upto.and (eventually_countable_forall.2 (s.deepNorm pt))))
  refine ⟨2 * B + 1, by positivity, K * ((2 ^ F.C) ^ 2 * (((2 ^ F.C) ^ 2 + 1) * (K * (Fintype.card (Option Empty) * (fee F * (B + 1)) + 2)) + S) + B * slopeBoundConstant₂ F),
    fun j => ζ j + π.upto D (2 * l j + 5), ⟨⟨B, pB, fun j => ⟨l j, late j, _, mem j, rfl, (x j 0).null, step j⟩⟩,
      fun j => ⟨fun h => ((plain j).1 h).add (isHomogeneous_upto h _ _), 2 * l j + 5, by have := late j; omega, by simpa using (plain j).2⟩⟩,
    fun L ε pε => ?_, fun j => add_mem (mem j) (sum_mem fun i _ => F.polys.smul_mem (s.tidy.bounded_cycle i).mem _),
    fun j => ⟨2 * l j + 5, by have := late j; omega, 2 * l j + 4, by simpa using (x j 0).null⟩, ?_⟩
  · filter_upwards [eventually_ge_atTop L, tendsto_one_div_add_atTop_nhds_zero_nat.eventually_le_const pε] with j le small U fin on
    obtain ⟨k, -, lt, level⟩ := exists_level (F := wider F) (W := W) (l := 0) ((on.and fin.1).mono fun p h => ⟨by simpa using (h.2.trans_le h.1.1).trans_le (s.depth.1 p), h.1.2⟩)
    obtain ⟨G, form, eq⟩ := top j k (by have := late j; omega) U level ((on.and fin.1).mono fun p h => by linarith)
    obtain ⟨d, ed, -⟩ := s.cutoff k
    refine ⟨fun e => (eq d (ed ▸ s.tidy.trim_eq (level.mono fun _ => And.right))).trans (form.1 e d), fun i x mem conv => ?_⟩
    obtain ⟨G, w, present, close, e⟩ := form.2 i x mem conv
    exact ⟨G, w, present, close.congr rfl (by grw [← small, ← late j, ← one_le_two]), fun d h => (eq d h).trans (e d)⟩
  filter_upwards [F.rich (eventually_countable_forall.2 all), F.fits, F.rich (eventually_nef Z.2)] with T all fits nef t h
  have pt := h.pos
  have low := (div_lt_iff₀ pt).1 (Nat.lt_floor_add_one (2 * B / t))
  have up : ⌊2 * B / t⌋₊ + 1 ≤ (2 * B + 1) / t := by grw [Nat.floor_le (by positivity), add_div, ← (one_le_div pt).2 h.le_one]
  generalize ⌊2 * B / t⌋₊ = N at low up
  obtain ⟨test, upto, deep⟩ := all N ⟨fits.dim, by
    convert add_mem (add_mem fits.nef (T.Nef.smul_mem (inv_pos.2 pt).le (h.base ()).2)) (T.Nef.smul_mem (sub_nonneg.2 up) nef) using 1
    ext; simp; field_simp; ring, fits.thick⟩
  filter_upwards [eventually_ge_atTop N, (tendsto_atTop_mono late tendsto_id).eventually (upto t pt (deep · t ⟨h.1, h.2, h.3, h.4, h.5, h.6, h.7, nofun⟩))] with j le upto
  refine test j t ?_ ⟨h.1, h.2, h.3, h.4, h.5, h.6, h.7, nofun⟩ (upto _)
  grw [ge_iff_le, ← late j, ← le, ← one_le_two]; field_simp; linarith

theorem Sound.exists_near {ι n} {A : ι → Norm.Atlas n F.toFibre} {ω} (s : Sound q (wider F) Z τ V W D π K) (pt : Pointwise m (wider F) Z τ V W π (Follows A ω)) :
    ∃ c > (0 : ℝ), ∃ B ζ, Computes (F := wider F) m A τ V W D ω ζ ∧ IsNear F τ W D (fun _ : Unit => c • Z.1) π K B ζ :=
  let ⟨c, p, B, ζ, _, h⟩ := s.exists_steps pt; ⟨c, p, B, ζ, h⟩

end FormsAsCovers.Infinity.True
