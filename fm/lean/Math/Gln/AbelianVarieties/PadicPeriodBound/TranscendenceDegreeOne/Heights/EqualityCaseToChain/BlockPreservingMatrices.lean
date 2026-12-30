import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Statements.PeriodBound.EqualityCaseToChain
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Families.Branches.MultipleOfOrder

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace TranscendenceDegreeOne.E
open AbcFoundations HCone HeightLimitLattices HeightLimitLattices.Gr HeightLimitLattices.WF FiniteLengthSystem PeriodBoundConeSystems JetModuleSystems Classical
open PeriodBoundJetGap (Fld)
open MumfordTateTateForms.N (Up Lo mx Tri)
open JetModuleSystems.S MumfordTateTateForms.LG MumfordTateTateForms.LG.Raw Rc Cx Cx.Pt X
namespace FW
set_option backward.isDefEq.respectTransparency false
attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid
theorem tri_of {R ι κ : Type} [Zero R] {d : ι → ℕ} {d' : κ → ℕ} {t : Matrix κ ι R} (a : ∀ y x, t y x ≠ 0 → d' y = d x) : Tri d' d t t := fun y x =>
  ⟨fun l => by_contra fun n => l.ne (a y x n), by split_ifs with u; exacts [rfl, by_contra fun n => u (a y x n)]⟩
theorem gradedTranslateSubmodule_comm_le {R G ι : Type} [CommRing R] [Group G] [Fintype ι] {M : FiniteLengthSystem.{0} R} {α : FiniteLengthSystem.Act G M} (D L : ι → ℕ) (ρ : ι → G) (S : M.Sub ι) :
    gradedTranslateSubmodule α D ρ (gradedTranslateSubmodule α L 1 (gradedTranslateSubmodule α D 1 S)) ≤ gradedTranslateSubmodule α L 1 (gradedTranslateSubmodule α D ρ S) := iSup_le fun a => by
  have h : pcR D (D a) (gradedTranslateSubmodule α L 1 (gradedTranslateSubmodule α D 1 S)) ≤ gradedTranslateSubmodule α L 1 (pcR D (D a) S) := (PP.Sub.map_mono _ inf_le_left).trans
    ((map_gradedTranslateSubmodule_le_of_triangular (ρ := 1) (ρ' := 1) (fun _ _ _ => rfl) (tri_of fun y x n => by rw [(by_contra fun u => n (if_neg fun v => u v.1) : y = x)]) fun _ _ _ => rfl).trans
      (gradedTranslateSubmodule_mono (map_projection_gradedTranslateSubmodule_le_piece D _ S)))
  have u := rn_grR (α := α) (d := L) (ρ := 1) (S := pcR D (D a) S) (ρ a) 1
  have u' := rn_grR (α := α) (d := L) (ρ := 1) (S := pcR D (D a) S) 1 (ρ a)
  simp only [Pi.one_apply, mul_one, one_mul, α.one] at u u'
  exact (PP.Hom.mono _ h).trans ((u.trans u'.symm).trans_le (gradedTranslateSubmodule_mono (le_grR a)))
section
variable {b : Base} {R G : ℕ → Type} [∀ j, CommRing (R j)] [∀ j, Group (G j)] {S : UltrafilterModuleSystem b R G} {ι κ ν : ExponentialSizeIndexSets b}
  {d : IndexDegree ι} {d' : IndexDegree κ} {ρ : Rg G ι} {ρ' : Rg G κ}
theorem gr_comm (f : IsConstantOnFibres d ρ) (L : IndexDegree ι) {x : S.X ι} (h : S.gr d 1 x = x) : S.gr d ρ (S.gr L 1 x) = S.gr L 1 (S.gr d ρ x) := by
  conv_lhs => rw [← h]
  exact fil_eq (S.U _) (LengthPreservingMonotoneMap.comp _ (LengthPreservingMonotoneMap.comp _ _)) (LengthPreservingMonotoneMap.comp _ _) (fun x => by
    change LengthPreservingMonotoneMap.f _ (LengthPreservingMonotoneMap.f _ (LengthPreservingMonotoneMap.f _ _)) ≤ LengthPreservingMonotoneMap.f _ (LengthPreservingMonotoneMap.f _ _)
    simp only [ultraproductMap_class]
    refine S.cls_le (.of_forall fun j => ?_)
    simp only [S.e_gr _ ((1 : Rg G ι) j) _ fun _ _ _ => rfl, S.e_gr _ _ _ (f j)]
    exact gradedTranslateSubmodule_comm_le _ _ _ _) x
def Bd (𝒜 : ∀ j, Set (Matrix (κ.ι j) (ι.ι j) (R j))) (d : IndexDegree ι) (d' : IndexDegree κ) (ρ : Rg G ι) (ρ' : Rg G κ) : Prop :=
  IsConstantOnFibres d ρ ∧ IsConstantOnFibres d' ρ' ∧ ∀ j, ∀ t ∈ 𝒜 j, ∀ y x, t y x ≠ 0 → d' j y = d j x ∧ ρ' j y = ρ j x
variable {𝒜 : ∀ j, Set (Matrix (κ.ι j) (ι.ι j) (R j))}
theorem Bd.inv (B : Bd 𝒜 d d' ρ ρ') : Bd 𝒜 d d' ρ⁻¹ ρ'⁻¹ := ⟨fun j a a' e => congrArg (·⁻¹) (B.1 j a a' e), fun j a a' e => congrArg (·⁻¹) (B.2.1 j a a' e),
  fun j t m y x n => (B.2.2 j t m y x n).imp id (congrArg (·⁻¹))⟩
theorem Bd.into (B : Bd 𝒜 d d' ρ ρ') {x y} (h : S.Into (RenamingMatrixPairSets.of 𝒜) x y) : S.Into (RenamingMatrixPairSets.of 𝒜) (S.gr d ρ x) (S.gr d' ρ' y) := UltrafilterModuleSystem.into_iff.2 fun c => by
  obtain ⟨s, s', e, e', r⟩ := (UltrafilterModuleSystem.into_iff.1 h c).eq
  refine ⟨_, _, (S.gr_step d ρ x e).le, (S.gr_step d' ρ' y e').ge, r.mono fun j a p m => ?_⟩
  have := a p m
  rw [m.1, rnR, (S.a j).one] at this ⊢
  rw [S.e_gr _ _ _ (B.1 j), S.e_gr _ _ _ (B.2.1 j)]
  exact (map_gradedTranslateSubmodule_le_of_triangular (B.1 j) (tri_of fun y x n => (B.2.2 j _ m.2 y x n).1) fun y x n => (B.2.2 j _ m.2 y x n).2).trans (gradedTranslateSubmodule_mono this)
theorem law_tw (y : S.X ι) : (S.gr d ρ y).law = y.law := ((lw S).law (κ := ι) (ν := ι) 1 1 1 d ρ y).2.2.2
theorem mean_tw (y : S.X ι) : (S.gr d ρ y).mean = y.mean := by rw [Fil.mean, Fil.mean, law_tw]
theorem half {X : Type*} [MetricSpace X] [Hadamard X] [HCone X] (x : X) : (2⁻¹ : ℝ≥0) • (x ⊞₂ x) = x := HadamardCones.eq_of_sq (by
  rw [nrm_smul, mul_pow, nrm_box_sq, coneInner_smul_left, coneInner_comm (x ⊞₂ x), HadamardCones.inner_box_self₄, coneInner_self]; push_cast; exact le_of_eq (by ring))
theorem Bd.uniq (B : Bd 𝒜 d d' ρ ρ') {x w} {m : ℝ} (s : S.gr d 1 x = x) (h : ∀ z, S.Into (RenamingMatrixPairSets.of 𝒜) x z ∧ z.mean ≤ m ↔ z = w) (z) :
    S.Into (RenamingMatrixPairSets.of 𝒜) (S.gr d ρ x) z ∧ z.mean ≤ m ↔ z = S.gr d' ρ' w := by
  have a := (h w).2 rfl
  have a' : S.Into (RenamingMatrixPairSets.of 𝒜) (S.gr d ρ x) (S.gr d' ρ' w) ∧ (S.gr d' ρ' w).mean ≤ m := ⟨B.into a.1, (mean_tw w).trans_le a.2⟩
  have n : ∀ z, S.Into (RenamingMatrixPairSets.of 𝒜) (S.gr d ρ x) z ∧ z.mean ≤ m → nrm z = nrm w := fun z k => by
    have := B.inv.into k.1
    rw [(lw S).gr_gr d d ρ ρ⁻¹ B.1 B.inv.1 (fun _ _ _ => id), inv_mul_cancel, s] at this
    rw [← (h _).1 ⟨this, (mean_tw z).trans_le k.2⟩, ((lw S).gr_lip _ _).2.1]
  refine ⟨fun k => ?_, fun e => e ▸ a'⟩
  have i := (UltrafilterModuleSystem.Into.box 2⁻¹ (UltrafilterModuleSystem.Into.box 1 k.1 a'.1).1 k.1).2
  rw [half] at i
  have q := congrArg (· ^ 2) (n _ ⟨i, by rw [Fil.mean_smul, Fil.mean_box]; push_cast; linarith [k.2, a'.2]⟩)
  simp only [nrm_smul, mul_pow, nrm_box_sq] at q
  refine HadamardCones.eq_of_sq ?_
  rw [n _ k, n _ a'] at q ⊢
  push_cast at q; linarith
theorem tw_op (f : IsConstantOnFibres d ρ) (f' : IsConstantOnFibres d' ρ') {θ : Mat R κ ι} (q : S.AsymptoticMatrixCondition θ) (h : ∀ j y x, θ j y x ≠ 0 → d' j y = d j x ∧ ρ' j y = ρ j x) (x) :
    S.gr d' ρ' (S.op θ x) = S.op θ (S.gr d ρ x) :=
  (lw S).gr_op d d' ρ ρ' θ θ f f' q (.of_forall fun j => ⟨tri_of fun y x n => (h j y x n).1, fun y x n => (h j y x n).2⟩) x
theorem twist_copy (f : IsConstantOnFibres d ρ) (y) : S.gr (ι := ι.mul ν) (fun j a => d j a.1) (fun j a => ρ j a.1) (S.cp 1 y) = S.cp 1 (S.gr d ρ y) :=
  (lw S).grading_copies_compat d _ ρ _ 1 1 f (fun j _ _ => f j _ _) (fun _ _ _ _ => .rfl) (fun _ _ _ => by simp) y
end
variable {K₀ : IntermediateField ℚ ℂ} {n g : ℕ} {Φ : Raw K₀ n g} {K : IntermediateField ℚ ℂ} [NumberField K]
  {A : Arith} {l k δ : ℕ} {Ax : Type} [Fintype Ax] [DecidableEq Ax] {p : ℕ} [Fact p.Prime] {c : Cx A Φ K l k δ Ax}
  {π : c.Pt p} {e e' : BoxSides c.b c.V} {ι : ExponentialSizeIndexSets c.b} {d : IndexDegree ι} {ρ : RenamingFamily ι}
abbrev tw {R : ℕ → Type} [∀ j, CommRing (R j)] (S : UltrafilterModuleSystem c.b R CoverAuxTypeFamily) (d : IndexDegree ι) (ρ : RenamingFamily ι) {μ ν : ExponentialSizeIndexSets c.b} : S.X ((ι.mul μ).mul ν) → S.X ((ι.mul μ).mul ν) :=
  S.gr (ι := (ι.mul μ).mul ν) (fun j x => d j x.1.1) fun j x => ρ j x.1.1
theorem fam (f : IsConstantOnFibres d ρ) {u} (F : Fam (ι := ι) e u) : Fam e (tw c.S d ρ u) := by
  obtain ⟨V⟩ := valAll _ _ _ c.S (H_top (c := c)) c.V
  refine ⟨F.1, (V.gr (ι := ι.mul c.β) (ν := e.ix) e (fun j => Vl.CyclicPolynomialModule _ _) (fun j x => d j x.1) (fun j x => ρ j x.1) u (fun j _ _ => f j _ _) F.2.1).1,
    Bd.into ⟨fun j _ _ => f j _ _, fun j _ _ => f j _ _, ?_⟩ F.2.2⟩
  rintro j _ ⟨i, rfl⟩ y x m
  rw [(by_contra fun u => m (by simp [truncatedMulMatrix, one_apply_ne u]) : y.1.1 = x.1.1)]; exact ⟨rfl, rfl⟩
theorem up (f : IsConstantOnFibres d ρ) (r : BoxSides c.b c.V) (q : c.S.AsymptoticMatrixCondition (upM (ι.mul c.β) e' e (blk (fun _ => K) e r))) (u) :
    tw c.S d ρ (c.S.op (upM (ι.mul c.β) e' e (blk (fun _ => K) e r)) (c.S.cp 1 u)) = c.S.op (upM (ι.mul c.β) e' e (blk (fun _ => K) e r)) (c.S.cp 1 (tw c.S d ρ u)) := by
  rw [← twist_copy (fun j _ _ => f j _ _)]
  refine tw_op (fun j _ _ => f j _ _) (fun j _ _ => f j _ _) q (fun j y x m => ?_) _
  rw [(by_contra fun u => m (if_neg u) : y.1 = x.1.1)]; exact ⟨rfl, rfl⟩
theorem val (f : IsConstantOnFibres d ρ) {Λ : π.Loc} {u : c.S.X ((ι.mul c.β).mul e.ix)} {z} (s : tw c.S d 1 u = u) (v : Λ.Val u z) : Λ.Val (tw c.S d ρ u) (tw π.w.S d ρ z) := by
  have r : ∀ ρ : RenamingFamily ι, IsConstantOnFibres d ρ → π.w.D.red (tw c.S d ρ u) = tw π.w.S d ρ (π.w.D.red u) := fun ρ f =>
    (gradingProjectionStatement_holds π.w.D).tw ((ι.mul c.β).mul e.ix) (fun j x => d j x.1.1) (fun j x => ρ j x.1.1) u (fun j _ _ => f j _ _) s
  refine ⟨(law_tw _).trans (v.1.trans (law_tw _).symm), fun μ z' => ?_⟩
  rw [r ρ f, mean_tw, ← twist_copy (fun j _ _ => f j _ _)]
  refine Bd.uniq ⟨fun j _ _ => f j _ _, fun j _ _ => f j _ _, ?_⟩ ((r 1 (fb _)).symm.trans (congrArg _ s)) (v.2 μ) z'
  rintro j t ⟨w, -, h⟩ y x m
  rw [(by_contra fun u => m (by
    obtain ⟨a, h⟩ := h y x
    rw [h, ← map_zero (π.o.π j)]; exact congrArg _ (Subtype.ext (if_neg u))) : y.1.1.1 = x.1.1)]
  exact ⟨rfl, rfl⟩
end FW
open FW
theorem twist_proposition : BlockRenamingLemma := fun _ _ _ _ _ _ _ _ _ _ _ _ _ c _ _ π e i Λ W x B ι d ρ u u₂ inj F s eu => by
  have f : IsConstantOnFibres d ρ := fun j _ _ h => congrArg _ (inj j h)
  subst eu
  refine ⟨fam f F, ?_⟩
  obtain ⟨ψ, h, -⟩ := W.loc Λ ((t₁ e i).mul Λ.o)
  let Λ' : π.Loc := { Λ with o := (t₁ e i).mul Λ.o, ψ := ψ, eq := h }
  have x' : Λ'.SidesAgreeExceptOrderOne e fun _ => False := ⟨x.1, x.2.mono fun j a => ⟨a.1, fun v => by
    change (s1 e _ i).e j v * Λ.o.e j v = _
    rw [a.2]; by_cases w : v = i <;> simp [w, s1]⟩⟩
  obtain ⟨e', u', ⟨-, r, q, rfl⟩, y, v⟩ := (W.ex Λ').2 ι u ((W.ex _).1 x') F
  have s' := (FW.up (ρ := 1) (d := d) (fb _) r q u).trans (congrArg (fun u => c.S.op _ (c.S.cp 1 u)) s)
  have v₁ := FW.val (ρ := 1) (fb _) s' v
  rw [s'] at v₁
  have sz : tw π.w.S d 1 (Λ'.bar u) = Λ'.bar u := moduleCopies_injective (ν := ι) ((v.2 ι _).1 ((v₁.2 ι _).2 rfl))
  have G : ∀ {u u' z}, Cx.Up (ι := ι) (e := e) (e' := e') u u' → Λ'.Val u' z → π.w.S.gr (ι := (Λ.I ι).mul (t₁ e i).ix) (fun _ x => lex x.2) 1
      (om _ (eE (Λ' := Λ') (Λ := Λ) (t := t₁ e i) ι (fun _ => .refl _) fun _ => dd _ _) z) = π.w.S.cp 1 (Λ.bar u) := fun {u u' z} a v =>
    (B.val ι u a.1).1 Λ' (t₁ e i) (fun _ => .refl _) (fun _ => dd _ _) e' u' z a y v (.inr (x.2.mono fun j a w l => by
      by_cases z : w = i
      · subst z
        rw [a.2, if_pos rfl] at l
        exact (Function.update_self ..).trans (l.antisymm (e.pos j _))
      · exact Function.update_of_ne z _ _)) (.of_forall fun _ => ⟨fun _ => ⟨rfl, fun _ => rfl⟩, isBoxDivision_boxDivMod, fun _ => rfl⟩)
  have o : ∀ ρ : RenamingFamily ι, IsConstantOnFibres d ρ → ∀ z, π.w.S.gr (ι := (Λ.I ι).mul (t₁ e i).ix) (fun j x => d j x.1.1.1) (fun j x => ρ j x.1.1.1)
      (om _ (eE (Λ' := Λ') (Λ := Λ) (t := t₁ e i) ι (fun _ => .refl _) fun _ => dd _ _) z) = om _ _ (tw π.w.S d ρ z) := fun ρ f z =>
    tw_op (fun j _ _ => f j _ _) (fun j _ _ => f j _ _) (.equiv _) (fun j y x m => by
      rw [(by_contra fun u => m (if_neg u) : y = _)]; exact ⟨rfl, rfl⟩) z
  refine moduleCopies_injective (ν := (t₁ e i).ix) ?_
  rw [← G ⟨fam f F, r, q, FW.up f r q u⟩ (FW.val f s' v), ← o ρ f, ← twist_copy (fun j _ _ => f j _ _), ← G ⟨F, r, q, rfl⟩ v]
  exact (gr_comm (fun j _ _ => f j _ _) _ ((o 1 (fb _) _).trans (congrArg _ sz))).symm

end TranscendenceDegreeOne.E
