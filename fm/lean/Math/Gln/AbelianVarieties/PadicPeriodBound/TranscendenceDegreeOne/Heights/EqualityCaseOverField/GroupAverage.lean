import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Heights.EqualityCaseToChain.BlockPreservingMatrices
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.LinearAlgebra.MonomialMoves.MatricesOfFunctions
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Analysis.Jets.TwistedProducts
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Analysis.Carriers.ProjectionsInCone

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace TranscendenceDegreeOne.E
open AbcFoundations HCone HeightLimitLattices HeightLimitLattices.Gr HeightLimitLattices.WF FiniteLengthSystem PeriodBoundConeSystems JetModuleSystems Classical
open PeriodBoundJetGap (Fld)
open MumfordTateTateForms.N (Up Lo mx Tri)
open JetModuleSystems.S MumfordTateTateForms.LG MumfordTateTateForms.LG.Raw Rc Cx X FW
open HadamardCones (IsometryFamily)
namespace EL
set_option backward.isDefEq.respectTransparency false
attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid
open HadamardCones Hadamard in
theorem near {X : Type*} [MetricSpace X] [Hadamard X] [HCone X] {C : Set X} {u F w : X} (c : IsClosed C) (k : IsClosedUnderAddSmul C) (m : u ∈ C) (o : ∀ z ∈ C, ip z F ≤ 0)
    (m' : w ∈ C) (d : dist w (u ⊞₂ F) ≤ dist u (u ⊞₂ F)) (p : ip u F = 0) : w = u := HadamardCones.eq_of_sq (by
  have v : Hadamard.IsClosedConvexNonempty C := ⟨c, k.geodesically_convex, 0, k.zero⟩
  have l : ∀ z ∈ C, dist (u ⊞₂ F) u ≤ dist (u ⊞₂ F) z := fun z a => (pow_le_pow_iff_left₀ dist_nonneg dist_nonneg two_ne_zero).1 (by
    have b := product_sub_product_le z (F ⊞₂ u) F
    rw [dist_comm, dist_box_self, box_comm] at b
    rw [dist_sq_eq, dist_sq_eq, coneInner_comm _ u, coneInner_comm _ z, HadamardCones.inner_box_self₄, p]
    nlinarith [o z a, sq_nonneg (nrm z - nrm u)])
  have e := l _ (Hadamard.proj_mem v (u ⊞₂ F))
  rw [Hadamard.proj_unique v m' (((dist_comm _ _).trans_le (d.trans_eq (dist_comm _ _))).trans e), ← Hadamard.proj_unique v m e, coneInner_self]
  exact le_of_eq (by ring))
theorem gradedTranslateSubmodule_twice_le {R G ι : Type} [CommRing R] [Group G] [Fintype ι] {M : FiniteLengthSystem.{0} R} {α : FiniteLengthSystem.Act G M} (D L : ι → ℕ) {ρ A : ι → G} (f : ∀ a a', L a = L a' → A a = A a')
    (k : ∀ a a', Commute (ρ a) (A a')) (S : M.Sub ι) : gradedTranslateSubmodule α D ρ (gradedTranslateSubmodule α L A (gradedTranslateSubmodule α D 1 S)) ≤ gradedTranslateSubmodule α L A (gradedTranslateSubmodule α D ρ S) := iSup_le fun a => by
  have z : ∀ y x, pjR R (D · = D a) y x ≠ 0 → y = x := fun y x n => by_contra fun u => n (if_neg fun v => u v.1)
  have h : pcR D (D a) (gradedTranslateSubmodule α L A (gradedTranslateSubmodule α D 1 S)) ≤ gradedTranslateSubmodule α L A (pcR D (D a) S) := (PP.Sub.map_mono _ inf_le_left).trans
    ((map_gradedTranslateSubmodule_le_of_triangular (ρ := A) (ρ' := A) f (tri_of fun y x n => by rw [z y x n]) fun y x n => by rw [z y x n]).trans (gradedTranslateSubmodule_mono (map_projection_gradedTranslateSubmodule_le_piece D _ S)))
  have u := rn_grR (α := α) (d := L) (ρ := A) (S := pcR D (D a) S) (ρ a) 1
  have u' := rn_grR (α := α) (d := L) (ρ := A) (S := pcR D (D a) S) 1 (ρ a)
  simp only [mul_one, one_mul, α.one, (k a _).eq] at u u'
  exact (PP.Hom.mono _ h).trans ((u.trans u'.symm).trans_le (gradedTranslateSubmodule_mono (le_grR a)))
section
variable {b : Base} {R G : ℕ → Type} [∀ j, CommRing (R j)] [∀ j, Group (G j)] {S : UltrafilterModuleSystem b R G} {ι κ ν : ExponentialSizeIndexSets b}
  {d L : X.IndexDegree ι} {d' : X.IndexDegree κ} {ρ A : Rg G ι} {ρ' : Rg G κ} {x y : S.X ι}
theorem gr_two (f : IsConstantOnFibres d ρ) (f' : IsConstantOnFibres L A) (k : ∀ᶠ j in (b.U : Filter ℕ), ∀ a a', Commute (ρ j a) (A j a')) (h : S.gr d 1 x = x) :
    S.gr d ρ (S.gr L A x) = S.gr L A (S.gr d ρ x) := by
  conv_lhs => rw [← h]
  exact fil_eq (S.U _) (LengthPreservingMonotoneMap.comp _ (LengthPreservingMonotoneMap.comp _ _)) (LengthPreservingMonotoneMap.comp _ _) (fun x => by
    change LengthPreservingMonotoneMap.f _ (LengthPreservingMonotoneMap.f _ (LengthPreservingMonotoneMap.f _ _)) ≤ LengthPreservingMonotoneMap.f _ (LengthPreservingMonotoneMap.f _ _)
    simp only [ultraproductMap_class]
    refine S.cls_le (k.mono fun j k => ?_)
    simp only [S.e_gr _ ((1 : Rg G ι) j) _ fun _ _ _ => rfl, S.e_gr _ _ _ (f j), S.e_gr _ _ _ (f' j)]
    exact gradedTranslateSubmodule_twice_le _ _ (f' j) k _) x
theorem gr_op' (f : IsConstantOnFibres d ρ) (f' : IsConstantOnFibres d' ρ') {θ : Mat R κ ι} (q : S.AsymptoticMatrixCondition θ) (h : ∀ᶠ j in (b.U : Filter ℕ), ∀ y x, θ j y x ≠ 0 → d' j y = d j x ∧ ρ' j y = ρ j x) (x) :
    S.gr d' ρ' (S.op θ x) = S.op θ (S.gr d ρ x) :=
  (lw S).gr_op d d' ρ ρ' θ θ f f' q (h.mono fun _ h => ⟨tri_of fun y x n => (h y x n).1, fun y x n => (h y x n).2⟩) x
theorem r1 (x : S.X ι) : S.ren 1 x = x := (lw S).rename_one₂ _ (.of_forall fun _ => rfl) x
theorem rename_grading_comm (f : IsConstantOnFibres L A) {g} (k : ∀ᶠ j in (b.U : Filter ℕ), ∀ a, Commute (g j) (A j a)) (x) : S.ren g (S.gr L A x) = S.gr L A (S.ren g x) := by
  have a := (lw S).grading_rename_compat L A g 1 x f
  have a' := (lw S).grading_rename_compat L A 1 g x f
  rw [r1] at a a'
  rw [a, a']
  exact congrFun ((lw S).gr_congr _ _ _ _ (k.mono fun j k => ⟨fun _ _ => .rfl, funext fun a => by simp [(k a).eq]⟩) (fun j a a' e => by simp only [f j a a' e])
    fun j a a' e => by simp only [f j a a' e]) x
variable (S ι) in
def kE (Γ : ∀ j, Subgroup (G j)) : IsometryFamily (S.X ι) := .of (fun g : {g : ∀ j, G j // ∀ᶠ j in (b.U : Filter ℕ), g j ∈ Γ j} => S.ren g.1) fun _ => (lw S).rename_iso _
variable {Γ : ∀ j, Subgroup (G j)}
theorem mem_fix_iff_rename : y ∈ (kE S ι Γ).Fix ↔ ∀ g, (∀ᶠ j in (b.U : Filter ℕ), g j ∈ Γ j) → S.ren g y = y := IsometryFamily.fix_of.trans Subtype.forall
theorem gr_in (m : y ∈ (kE S ι Γ).Fix) (f : IsConstantOnFibres L A) (k : ∀ᶠ j in (b.U : Filter ℕ), ∀ a, A j a ∈ Γ j) : S.gr L A y = S.gr L 1 y := by
  have i := (il S).stab (fun j => (Γ j).prod ⊥) y fun γ => by
    rw [mem_fix_iff_rename.1 m _ (.of_forall fun j => (γ j).2.1), funext fun j => congrArg Units.val (Subgroup.mem_bot.1 (γ j).2.2)]; exact (lw S).op_one y
  have := (il S).eq (fun _ => {(1, 1)}) (S.gr L A y) (S.gr L 1 y) 1 (fun _ => 1) (UltrafilterModuleSystem.into_iff.2 fun c => by
    obtain ⟨s, s', e, e', r⟩ := (UltrafilterModuleSystem.into_iff.1 i c).eq
    refine ⟨_, _, (S.gr_step L A y e).le, (S.gr_step L 1 y e').ge, (r.and k).mono fun j a p m => ?_⟩
    obtain rfl : p = (1, 1) := m
    rw [rnR, (S.a j).one, PP.Sub.map_one, S.e_gr _ _ _ (f j), S.e_gr _ _ _ (fb L j)]
    refine iSup_le fun z => le_trans ?_ (le_grR z)
    have := a.1 (A j z, 1) ⟨(A j z, 1), ⟨a.2 z, rfl⟩, rfl⟩
    rw [PP.Sub.map_one] at this
    rw [rnR, Pi.one_apply, Pi.one_apply, (S.a j).one]
    exact (translate_gradedPiece _).trans_le (gradedPiece_mono₂ this)) (.of_forall fun _ => rfl) .one ((mean_tw y).trans (mean_tw y).symm).le
  rwa [(lw S).op_one, r1] at this
theorem gr_mem (m : y ∈ (kE S ι Γ).Fix) (f : IsConstantOnFibres L A) (k : ∀ᶠ j in (b.U : Filter ℕ), ∀ a, ∀ g ∈ Γ j, (A j a)⁻¹ * g * A j a ∈ Γ j) : S.gr L A y ∈ (kE S ι Γ).Fix :=
  mem_fix_iff_rename.2 fun g h => by
    have a := (lw S).grading_rename_compat L A g 1 y f
    have f' : IsConstantOnFibres L fun j a => (A j a)⁻¹ * g j * A j a := fun j a a' e => by simp only [f j a a' e]
    have a' := (lw S).gr_gr L L _ A f' f (fun _ _ _ => id) y
    rw [gr_in m f' ((k.and h).mono fun j k a => k.1 a _ k.2), (lw S).gr_gr L L 1 A (fb _) f (fun _ _ _ => id), mul_one] at a'
    rw [r1] at a
    rw [a]
    exact (congrArg (S.gr L · y) (funext₂ fun j a => by simp [mul_assoc])).trans a'.symm
theorem op_mem (m : y ∈ (kE S ι Γ).Fix) {θ : Mat R κ ι} (q : S.AsymptoticMatrixCondition θ) : S.op θ y ∈ (kE S κ Γ).Fix := mem_fix_iff_rename.2 fun g h => by rw [(lw S).rename_operator_comm _ _ q, mem_fix_iff_rename.1 m g h]
theorem graded_one_average (h : S.gr d 1 x = x) : S.gr d 1 ((kE S ι Γ).av x) = (kE S ι Γ).av x :=
  P3 (D := {x | S.gr d 1 x = x}) (.of (isClosed_eq ((lw S).gr_lip _ _).1.continuous continuous_id) ((lw S).gr_tw d 1 (fb _)).1) h (by
    rintro _ ⟨g, rfl⟩ y a
    exact (rename_grading_comm (fb _) (.of_forall fun _ _ => .one_right _) y).symm.trans (congrArg _ a))
theorem img_uniq {C : ℝ} (l : ∀ᶠ j in (b.U : Filter ℕ), (card (ι.ι j) : ℝ) ≤ C * card (κ.ι j)) {θ : Mat R κ ι} {θ' : Mat R ι κ} {𝒱 𝒱'} {z z' : S.X κ}
    (e : ∀ᶠ j in (b.U : Filter ℕ), θ j * θ' j = 1 ∧ (1, θ j) ∈ 𝒱 j ∧ (1, θ' j) ∈ 𝒱' j) (h : S.Into 𝒱 x z) (h' : S.Into 𝒱' z x) (k : S.Into 𝒱 x z') (k' : S.Into 𝒱' z' x) :
    z = z' := Fil.ext (funext fun a => by
  obtain ⟨u, p, q⟩ := img_step l e h h' a
  obtain ⟨u', p', q'⟩ := img_step l e k k' a
  rw [← q, ← q']
  refine le_antisymm ?_ ?_ <;> exact le_rel ((rel_cls l θ _ _).trans (by rw [p, p', ValLat.rel_of_le le_rfl, mul_zero])))
end
variable {K₀ : IntermediateField ℚ ℂ} {n g : ℕ} {Φ : Raw K₀ n g} {K : IntermediateField ℚ ℂ} [NumberField K]
  {A : Arith} {l k δ : ℕ} {Ax : Type} [Fintype Ax] [DecidableEq Ax] {c : Cx A Φ K l k δ Ax} {e : BoxSides c.b c.V} {ι ν : ExponentialSizeIndexSets c.b} {d : X.IndexDegree ι} {ρ : RenamingFamily ι} {Ψ : c.cov.CoverModuleFamily ν}
def Sum (e : BoxSides c.b c.V) (Ψ : c.cov.CoverModuleFamily ν) : Prop := ∃ (ν' : ExponentialSizeIndexSets c.b) (Ψ' : c.cov.CoverModuleFamily ν') (C : ℕ), Full e Ψ' ∧ ∀ᶠ j in c.UU, card (ν'.ι j) ≤ C * card (ν.ι j) ∧
  ∃ s s', Ψ'.Hom Ψ j s ∧ Ψ.Hom Ψ' j s' ∧ s * s' = 1
abbrev tv (d : X.IndexDegree ι) (ρ : RenamingFamily ι) : c.S.X (ι.mul ν) → c.S.X (ι.mul ν) := c.S.gr (ι := ι.mul ν) (fun j x => d j x.1) fun j x => ρ j x.1
theorem val_tw (s : Sum e Ψ) (f : IsConstantOnFibres d ρ) {u : c.S.X ((ι.mul c.β).mul e.ix)} {z} (v : c.bk.Val Ψ u z) : c.bk.Val Ψ (tw c.S d ρ u) (tv d ρ z) := by
  obtain ⟨ν', Ψ', C, ⟨μ, w, q⟩, h⟩ := s
  have F := (c.bk.into Ψ u z v).1
  have V := fun y (f : Fam (ι := ι) e y) => (c.bk.fam Ψ' w y _ f.1 (q ι) f.2.1 rfl).2 f
  have V' := V _ (fam f F)
  obtain ⟨z', v'⟩ := (c.bk.part _ Ψ C _ _ V' h).1
  rw [← twist_copy (fun j _ _ => f j _ _), ← tw_op (κ := ι.mul ν') (d' := fun j x => d j x.1) (ρ' := fun j x => ρ j x.1) (fun j _ _ => f j _ _) (fun j _ _ => f j _ _) (q ι)
    fun j y x m => by rw [(by_contra fun u => m (if_neg u) : y.1 = x.1.1.1)]; exact ⟨rfl, rfl⟩] at V'
  have B : ∀ {ν ν' : ExponentialSizeIndexSets c.b} (Ψ : c.cov.CoverModuleFamily ν) (Ψ' : c.cov.CoverModuleFamily ν'), Bd (ι := ι.mul ν) (κ := ι.mul ν') (fun j => {t | ∃ s, Ψ.Hom Ψ' j s ∧ t = (1 : Matrix (ι.ι j) (ι.ι j) K) ⊗ₖ s})
      (fun j x => d j x.1) (fun j x => d j x.1) (fun j x => ρ j x.1) fun j x => ρ j x.1 := fun _ _ => ⟨fun j _ _ => f j _ _, fun j _ _ => f j _ _, by
    rintro j _ ⟨s, -, rfl⟩ y x m
    have : y.1 = x.1 := by_contra fun u => m (by simp [one_apply_ne u])
    exact ⟨congrArg (d j) this, congrArg (ρ j) this⟩⟩
  obtain ⟨t, ht⟩ := (Filter.skolem (α := fun j => Matrix (ν.ι j) (ν'.ι j) K × Matrix (ν'.ι j) (ν.ι j) K) (P := fun j t => Ψ'.Hom Ψ j t.1 ∧ Ψ.Hom Ψ' j t.2 ∧ t.1 * t.2 = 1)).1
    (h.mono fun j a => a.2.elim fun s a => a.elim fun s' a => ⟨(s, s'), a⟩)
  rwa [img_uniq (ι := ι.mul ν') (κ := ι.mul ν) (C := C) (h.mono fun j a => by
      rw [card_prod, card_prod]; exact_mod_cast (Nat.mul_le_mul_left _ a.1).trans_eq (mul_left_comm _ _ _))
    (θ := fun j => (1 : Matrix (ι.ι j) (ι.ι j) K) ⊗ₖ (t j).1) (θ' := fun j => (1 : Matrix (ι.ι j) (ι.ι j) K) ⊗ₖ (t j).2)
    (ht.mono fun j a => ⟨by rw [← mul_kronecker_mul, a.2.2, mul_one, one_kronecker_one], by exact ⟨⟨rfl, _, a.1, rfl⟩, ⟨rfl, _, a.2.1, rfl⟩⟩⟩)
    (c.bk.hom _ _ _ _ _ V' v') (c.bk.hom _ _ _ _ _ v' V') ((B _ _).into (c.bk.hom _ _ _ _ _ (V u F) v)) ((B _ _).into (c.bk.hom _ _ _ _ _ v (V u F)))] at v'
theorem value_average (G : c.cov.Good e) (h : ∀ y y' : c.S.X ((ι.mul c.β).mul e.ix), Fam e y → Fam e y' → ∃ x x', c.bk.Val Ψ y x ∧ c.bk.Val Ψ y' x' ∧ dist x x' = dist y y')
    (Γ) {u : c.S.X ((ι.mul c.β).mul e.ix)} {z} (v : c.bk.Val Ψ u z) : c.bk.Val Ψ ((kE c.S _ Γ).av u) ((kE c.S _ Γ).av z) := by
  let r := fun y : c.S.X ((ι.mul c.β).mul e.ix) => @epsilon _ ⟨0⟩ (c.bk.Val Ψ y)
  have a : ∀ y, Fam e y → c.bk.Val Ψ y (r y) := fun y f => let ⟨x, _, o, _⟩ := h y y f f; epsilon_spec ⟨x, o⟩
  have i : ∀ y, Fam e y → ∀ y', Fam e y' → dist (r y) (r y') = dist y y' := fun y f y' f' => by
    obtain ⟨x, x', p, p', q⟩ := h y y' f f'
    rw [val_uniq (a y f) p, val_uniq (a y' f') p', q]
  have k := c.bk.cn ι e G
  have z0 : r 0 = 0 := by
    have := (c.bk.ren Ψ _ _ 1 0 (a 0 k.1.zero)).2
    rw [HCone.zero_smul, HCone.zero_smul] at this
    exact val_uniq (a 0 k.1.zero) this
  have s : See {y | Fam e y} r := ⟨k.2, k.1, fun y f => by have := i y f 0 k.1.zero; rwa [z0] at this, i⟩
  have t : ∀ g y, Fam e y → Fam e (c.S.ren g y) ∧ r (c.S.ren g y) = c.S.ren g (r y) := fun g y f =>
    have p := (c.bk.ren Ψ _ _ g 0 (a y f)).1
    have f' := (c.bk.into _ _ _ p).1
    ⟨f', val_uniq (a _ f') p⟩
  have F := (c.bk.into Ψ u z v).1
  obtain ⟨m, q, -⟩ := s.av (E := kE c.S _ Γ) (E' := kE c.S _ Γ) F (by rintro _ ⟨g, rfl⟩ y f; exact ⟨(t _ y f).1, _, ⟨g, rfl⟩, (t _ y f).2⟩)
    (by rintro _ ⟨g, rfl⟩ y f; exact ⟨_, ⟨g, rfl⟩, (t _ y f).2⟩)
  rw [← val_uniq (a u F) v, ← q]; exact a _ m
end EL

end TranscendenceDegreeOne.E
