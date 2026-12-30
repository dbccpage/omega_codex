import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.CuspForms.RegularSequence.IwahoriCell
noncomputable section
open scoped Classical
open Filter Topology MeasureTheory
open ArithmeticGroupCohomology (transl transl_single)
namespace ArtinAllFields.EF.Sh.PatchedCuspForms.CuspidalRegularSequence
variable {G A : Type} [Group G] [CommGroup A] {J J' : Subgroup G}

theorem exists_supp (x : MonoidAlgebra ℂ G) : ∃ s : Finset G, ∀ f f' : G → ℂ, (∀ g ∈ s, f g = f' g) → transl ℂ x f 1 = transl ℂ x f' 1 := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => exact ⟨∅, by simp⟩
  | single g c => exact ⟨{g}, fun f f' h => by simp [transl_single, h g]⟩
  | add x y hx hy =>
    obtain ⟨s, hs⟩ := hx
    obtain ⟨t, ht⟩ := hy
    exact ⟨s ∪ t, fun f f' h => by simp [hs f f' fun g m => h g (by simp [m]), ht f f' fun g m => h g (by simp [m])]⟩

theorem transl_left [TopologicalSpace G] (x : MonoidAlgebra ℂ G) (F : Fn J) (y : G) : transl ℂ x (left y F).1 1 = transl ℂ x F.1 y := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | single g c => simp [transl_single, left]
  | add x y hx hy => simp [hx, hy]

theorem pow_eig {P : Module.End ℂ (Fn J)} {F : Fn J} {c : ℂ} (h : P F = c • F) (n : ℕ) : (P ^ n) F = c ^ n • F := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, Module.End.mul_apply, h, map_smul, ih, pow_succ', mul_smul]

namespace Cell
variable [TopologicalSpace G] [IsTopologicalGroup G] (C : Cell A J)

theorem exists_avg (cpt : IsCompact (J' : Set G)) (F : Fn J) : ∃ F' : Fn J, (∀ k ∈ J', ∀ g, F'.1 (k * g) = F'.1 g) ∧
    (∀ P t (c : ℂ), C.IsCellTranslationOperator P t → P F = c • F → P F' = c • F') ∧ (∀ g c, (∀ k ∈ J', F.1 (k * g) = c) → F'.1 g = c) ∧
    ∀ g, (∀ k ∈ J', F.1 (k * g) ≠ 0 → F.1 (k * g) = F.1 g) → F.1 g ≠ 0 → F'.1 g ≠ 0 := by
  have : CompactSpace J' := isCompact_iff_compactSpace.1 cpt
  borelize ↥J'
  let μ : Measure J' := Measure.haarMeasure ⊤
  have : IsProbabilityMeasure μ := ⟨Measure.haarMeasure_self (K₀ := ⊤)⟩
  have co (g) : Continuous fun k : J' => F.1 (k.1⁻¹ * g) := (fn_smooth C.op F).continuous.comp (by fun_prop)
  refine ⟨⟨fun g => ∫ k, F.1 (k.1⁻¹ * g) ∂μ, mem_fn.2 fun g j h => by simp only [← mul_assoc, mem_fn.1 F.2 _ j h]⟩,
    fun k hk g => ?_, fun P t c T h => ?_, fun g c h => ?_, fun g h n => ?_⟩
  · refine (integral_mul_left_eq_self _ (⟨k, hk⟩ : J')).symm.trans ?_
    simp [mul_assoc]
  · obtain ⟨ι, _, _, l, e⟩ := T.sum
    ext g
    rw [e]
    refine (integral_finset_sum _ fun i _ => (co _).integrable_of_hasCompactSupport (.of_compactSpace _)).symm.trans ?_
    simp only [← mul_assoc, ← e, h]
    exact integral_const_mul c _
  · simp [fun k : J' => h _ (inv_mem k.2)]
  · have e (k : J') : F.1 (k.1⁻¹ * g) = ‖F.1 (k.1⁻¹ * g) / F.1 g‖ • F.1 g := by
      by_cases z : F.1 (k.1⁻¹ * g) = 0
      · simp [z]
      · rw [h _ (inv_mem k.2) z, div_self n]; simp
    show ∫ k, F.1 (k.1⁻¹ * g) ∂μ ≠ 0
    rw [funext e, integral_smul_const]
    exact smul_ne_zero (((co g).div_const _).norm.integral_pos_of_hasCompactSupport_nonneg_nonzero (x := 1) (.of_compactSpace _)
      (fun _ => norm_nonneg _) (by simpa using n)).ne' n

def grp (Y : Set A) : Subgroup A := J.comap C.d ⊔ .closure Y

def cut (ξ : A →* ℂ) (Y : Set A) (t : A) : ℂ := if t ∈ C.grp Y then ξ t else 0

def VanishesAlongRay (F : Fn J) (y : G) : Prop := ∀ᶠ n : ℕ in atTop, F.1 (y * C.d (C.τ ^ n)) = 0

def Deep (J' : Subgroup G) (z : G) : Prop := ∀ l ∈ C.L, z * l * z⁻¹ ∈ J'

theorem deep (op : IsOpen (J' : Set G)) (y : G) : ∀ᶠ n : ℕ in atTop, C.Deep J' (y * C.d (C.τ ^ n)) :=
  (C.low {w | y * w * y⁻¹ ∈ J'} ((op.preimage (f := fun w => y * w * y⁻¹) (by fun_prop)).mem_nhds (by simp))).mono fun n h l hl => by
    simpa [mul_assoc] using h l hl

variable {C} {ξ : A →* ℂ} {Y : Set A} {t : A} {F : Fn J}

theorem chr_ne (ξ : A →* ℂ) (t : A) : ξ t ≠ 0 := ((Group.isUnit t).map ξ).ne_zero

theorem mem_grp (h : t ∈ Y) : t ∈ C.grp Y := Subgroup.mem_sup_right (Subgroup.subset_closure h)

theorem mem_grp' (h : C.d t ∈ J) : t ∈ C.grp Y := Subgroup.mem_sup_left h

theorem Inv.cut (hξ : C.Inv ξ) (Y) : C.Inv (C.cut ξ Y) := fun t s h => by simp only [Cell.cut, mul_mem_cancel_right (mem_grp' h), hξ t s h]

theorem IsCellTranslationOperator.cut {P} (T : C.IsCellTranslationOperator P t) (hξ : C.Inv ξ) (h : t ∈ Y) (y) : P (CuspidalRegularSequence.left y (C.fn (C.cut ξ Y))) = ξ t • CuspidalRegularSequence.left y (C.fn (C.cut ξ Y)) := by
  rw [T.left, T.fn _ (hξ.cut Y), show (fun s => C.cut ξ Y (s * t)) = ξ t • C.cut ξ Y from funext fun s => by
    simp [Cell.cut, mul_mem_cancel_right (mem_grp (C := C) h), mul_comm (ξ t)], map_smul]
  rfl

theorem IsCellTranslationOperator.zero_iff {P} (T : C.IsCellTranslationOperator P t) {c : ℂ} (e : P F = c • F) (hc : c ≠ 0) (inv : ∀ k ∈ J', ∀ g, F.1 (k * g) = F.1 g) {z} (hz : C.Deep J' z) :
    F.1 (z * C.d t) = 0 ↔ F.1 z = 0 := by
  obtain ⟨ι, _, _, l, E⟩ := T.sum
  have this (i) : F.1 (z * l i * C.d t) = F.1 (z * C.d t) := by simpa [mul_assoc] using inv _ (hz _ (l i).2) (z * C.d t)
  simpa [e, this, hc] using congrArg (· = 0) (E F z).symm

variable {P : A → Module.End ℂ (Fn J)} (T : ∀ t ∈ Y, C.IsCellTranslationOperator (P t) t)

variable (J' ξ Y P) in
structure Eig (F : Fn J) : Prop where
  inv : ∀ k ∈ J', ∀ g, F.1 (k * g) = F.1 g
  eig : ∀ t ∈ Y, P t F = ξ t • F

include T

theorem Eig.vanishesAlongRay_iff (h : Eig J' ξ Y P F) (hτ : C.τ ∈ Y) {y} {n : ℕ} (hn : C.Deep J' (y * C.d (C.τ ^ n))) : C.VanishesAlongRay F y ↔ F.1 (y * C.d (C.τ ^ n)) = 0 := by
  refine (eventually_congr ((eventually_ge_atTop n).mono fun m le => ?_)).trans eventually_const
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le le
  rw [pow_add, map_mul, ← mul_assoc]
  exact ((T _ hτ).pow m).zero_iff (pow_eig (h.eig _ hτ) m) (pow_ne_zero _ (chr_ne _ _)) h.inv hn

theorem Eig.vanishesAlongRay_mul_iff (h : Eig J' ξ Y P F) (op : IsOpen (J' : Set G)) {u} (hu : u ∈ C.U) (ht : t ∈ C.grp Y) (y) : C.VanishesAlongRay F (y * u * C.d t) ↔ C.VanishesAlongRay F y := by
  let H : Subgroup A := {
    carrier := {t | ∀ y, C.VanishesAlongRay F (y * C.d t) ↔ C.VanishesAlongRay F y}
    one_mem' := by simp
    mul_mem' := fun a b y => by rw [map_mul, ← mul_assoc, b, a]
    inv_mem' := fun a y => by rw [← a]; simp }
  have : C.grp Y ≤ H := sup_le (fun t ht y => by simp only [VanishesAlongRay, C.comm y t, mem_fn.1 F.2 _ _ (Subgroup.mem_comap.1 ht)]) <|
    (Subgroup.closure_le _).2 fun t ht y => eventually_congr ((C.deep op y).mono fun n hn => by
      rw [C.comm]; exact (T t ht).zero_iff (h.eig t ht) (chr_ne _ _) h.inv hn)
  refine (this ht _).trans (eventually_congr ((C.up u hu).mono fun n hn => ?_))
  rw [fn_eq F (g := y * C.d (C.τ ^ n)) (h := y * u * C.d (C.τ ^ n)) (by simpa [mul_assoc] using hn)]

theorem dense (hτ : C.τ ∈ Y) (hξ : C.Inv ξ) {x : MonoidAlgebra ℂ G} (hx : transl ℂ x (C.fn (C.cut ξ Y)).1 = 0) (hF : ∀ t ∈ Y, P t F = ξ t • F) :
    transl ℂ x F.1 1 = 0 := by
  obtain ⟨σ, hσ⟩ := exists_supp x
  obtain ⟨J', op, cpt, fix⟩ : ∃ J' : Subgroup G, IsOpen (J' : Set G) ∧ IsCompact (J' : Set G) ∧ ∀ g ∈ σ, ∀ k ∈ J', g⁻¹ * k * g ∈ J := by
    have op : IsOpen ((J ⊓ ⨅ g : σ, J.comap (MulAut.conj g.1⁻¹).toMonoidHom : Subgroup G) : Set G) := by
      rw [Subgroup.coe_inf, Subgroup.coe_iInf]
      exact C.op.inter (isOpen_iInter_of_finite fun g => C.op.preimage (IsTopologicalGroup.continuous_conj _))
    exact ⟨_, op, C.cpt.of_isClosed_subset (Subgroup.isClosed_of_isOpen _ op) fun _ h => h.1, fun g hg k hk => by
      simpa using Subgroup.mem_iInf.1 (Subgroup.mem_inf.1 hk).2 ⟨g, hg⟩⟩
  have same {F F' : Fn J} (h : ∀ g c, (∀ k ∈ J', F.1 (k * g) = c) → F'.1 g = c) : transl ℂ x F'.1 1 = transl ℂ x F.1 1 :=
    hσ _ _ fun g hg => h _ _ fun k hk => (fn_eq F (mul_assoc _ k g ▸ fix g hg k hk)).symm
  have key (s : Finset G) (hs : ∀ y ∈ s, ∀ k ∈ J', y⁻¹ * k * y ∈ J) : ∃ F₁, Eig J' ξ Y P F₁ ∧ transl ℂ x F₁.1 1 = transl ℂ x F.1 1 ∧ ∀ y ∈ s, C.VanishesAlongRay F₁ y := by
    induction s using Finset.induction_on with
    | empty =>
      obtain ⟨F', a, b, c, -⟩ := C.exists_avg cpt F
      exact ⟨F', ⟨a, fun t h => b _ _ _ (T t h) (hF t h)⟩, same c, by simp⟩
    | insert y s _ ih =>
    simp only [Finset.forall_mem_insert] at hs ⊢
    obtain ⟨F₁, E, val, nul⟩ := ih hs.2
    by_cases N : C.VanishesAlongRay F₁ y
    · exact ⟨F₁, E, val, N, nul⟩
    obtain ⟨Ψ, a, b, c, d⟩ := C.exists_avg cpt (left y⁻¹ (C.fn (C.cut ξ Y)))
    obtain ⟨n, hn⟩ := (C.deep op y).exists
    have top : (left y⁻¹ (C.fn (C.cut ξ Y))).1 (y * C.d (C.τ ^ n)) = C.cut ξ Y (C.τ ^ n) := MemCellAt.fn ⟨1, one_mem _, 1, one_mem _, by simp⟩ (hξ.cut Y)
    have ne : Ψ.1 (y * C.d (C.τ ^ n)) ≠ 0 := by
      refine d _ (fun k hk ne => ?_) (by rw [top, cut, if_pos (pow_mem (mem_grp hτ) n)]; exact chr_ne _ _)
      obtain ⟨t, H⟩ := fn_ne ne
      refine (H.fn (hξ.cut Y)).trans (.trans ?_ top.symm)
      simp only [← mul_assoc] at H
      simpa using (H.back ((T _ hτ).pow n).dom).eq (at_one (hs.1 k hk)) ((hξ.cut Y).shift (C.τ ^ n))
    have E' (z : ℂ) : Eig J' ξ Y P (F₁ - z • Ψ) := ⟨fun k hk g => by simp [E.inv k hk, a k hk], fun t h => by
      rw [map_sub, map_smul, E.eig t h, b _ _ _ (T t h) ((T t h).cut hξ h _)]; module⟩
    refine ⟨_, E' (F₁.1 (y * C.d (C.τ ^ n)) / Ψ.1 (y * C.d (C.τ ^ n))), by simp [val, same c, transl_left, hx],
      ((E' _).vanishesAlongRay_iff T hτ hn).2 (sub_eq_zero.2 (div_mul_cancel₀ _ ne).symm), fun y' hy' => ?_⟩
    filter_upwards [nul y' hy', C.deep op y'] with m z hm
    suffices Ψ.1 (y' * C.d (C.τ ^ m)) = 0 by simp [-map_pow, z, this]
    refine c _ _ fun k hk => not_not.1 fun ne => N ?_
    obtain ⟨t, H⟩ := fn_ne ne
    have ht : t ∈ C.grp Y := not_not.1 fun h => ne ((H.fn (hξ.cut Y)).trans (if_neg h))
    obtain ⟨u, hu, t', ht', l, hl, e⟩ := H.low
    rw [← E.vanishesAlongRay_mul_iff T op hu (mul_mem ht (mem_grp' ht')), mul_assoc, ← mul_inv_eq_of_eq_mul e]
    refine Eventually.mono ((E.vanishesAlongRay_mul_iff T op (one_mem _) (pow_mem (mem_grp hτ) m) y').2 (nul y' hy')) fun i h => ?_
    rw [← E.inv _ (mul_mem hk (hm _ (inv_mem hl)))] at h
    simpa [mul_assoc] using h
  obtain ⟨s, sub, cov⟩ := (σ.finite_toSet.isCompact.mul C.cpt).elim_nhds_subcover (fun y => (· * y⁻¹) ⁻¹' J') fun y _ =>
    (op.preimage (continuous_mul_const _)).mem_nhds (by simp)
  obtain ⟨F₁, E, val, nul⟩ := key s fun y hy k hk => by
    obtain ⟨g, hg, j, hj : j ∈ J, rfl⟩ := sub y hy
    simpa [mul_assoc] using mul_mem (mul_mem (inv_mem hj) (fix g hg k hk)) hj
  obtain ⟨n, hn⟩ := (s.eventually_all.2 nul).exists
  obtain ⟨ι, _, _, l, e⟩ := ((T _ hτ).pow n).sum
  refine val.symm.trans ((hσ _ 0 fun g hg => ?_).trans (by simp))
  have := (e F₁ g).trans (Finset.sum_eq_zero fun i _ => by
    obtain ⟨y, hy, m⟩ := Set.mem_iUnion₂.1 (cov (Set.mul_mem_mul hg (C.le (l i).2)))
    simpa [mul_assoc] using (E.inv _ m _).trans (hn y hy))
  simpa [pow_eig (E.eig _ hτ), chr_ne] using this

end Cell
end ArtinAllFields.EF.Sh.PatchedCuspForms.CuspidalRegularSequence
