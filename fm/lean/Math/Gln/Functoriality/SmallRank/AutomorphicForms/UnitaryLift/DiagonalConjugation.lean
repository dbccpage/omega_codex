import Gln.Functoriality.SmallRank.PadicGroups.QuasiSplitUnitaryGroups.LocalDefs
import Gln.Functoriality.SmallRank.PadicGroups.QuasiSplitUnitaryGroups.OddMatrixIdentities
import Gln.Functoriality.SmallRank.PadicGroups.WhittakerAsymptotics.MatrixForm
import Gln.Functoriality.SmallRank.PadicGroups.WhittakerAsymptotics.Symplectic
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryLift.UnitaryMatrixIdentities
open AdelicSymplecticBasics (Pl Fv toV)
open SymplecticTransfer LocalHarmonicAnalysis.Jac SymplecticTransfer.LB
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {v : V E}

def TorusDiagonalEntries (μ : LocalCocharacter n v) : OddUnitaryIndex n → SemilocalCompletion v := Sum.elim (Sum.elim (fun i => (tA μ).val i i) (fun i => star ((tA μ)⁻¹.val i i))) 1
theorem mat_t (μ : LocalCocharacter n v) : mat (mG (tA μ)) = diagonal (TorusDiagonalEntries μ) := by
  have h1 : (tA μ).val = diagonal fun i => (tA μ).val i i := by
    ext i j; by_cases h : i = j
    · subst h; simp
    · simp [h, tA, dg]
  have h2 : (tA μ)⁻¹.val = diagonal fun i => (tA μ)⁻¹.val i i := by
    ext i j; by_cases h : i = j
    · subst h; simp
    · simp [h, tA, dg]
  rw [mat_leviEmbedding, h2, diagonal_conjTranspose]
  nth_rewrite 1 [h1]
  rw [← diagonal_one, fromBlocks_diagonal, fromBlocks_diagonal]; rfl
def dT (μ : LocalCocharacter n v) (w : Ov v) : OddUnitaryIndex n → Fv E w.1 := fun x => TorusDiagonalEntries μ x w
theorem component_levi_torus_eq_diagonal (μ : LocalCocharacter n v) (w : Ov v) : (cw w (mG (tA μ))).val = diagonal (dT μ w) := by
  ext a b; rw [unitaryComponent_val_apply, mat_t]
  by_cases h : a = b
  · subst h; simp [dT]
  · simp only [diagonal_apply_ne _ h]; rfl
theorem tA_diag_entry_eq_unif_zpow (μ : LocalCocharacter n v) (x : Fin n) (w : Ov v) : (tA μ).val x x w = (unif w.1 ^ μ w x).val := by
  simp [tA, dg]
theorem unit_inv_apply (u : (SemilocalCompletion v)ˣ) (w : Ov v) : (u⁻¹ : (SemilocalCompletion v)ˣ).val w = (u.val w)⁻¹ :=
  eq_inv_of_mul_eq_one_left (congrFun u.inv_mul w)
theorem semilocalTorus_inv_diag (μ : LocalCocharacter n v) (x : Fin n) (w : Ov v) : (tA μ)⁻¹.val x x w = (unif w.1 ^ (-μ w x)).val := by
  simp only [tA, dg, Units.inv_mk, diagonal_apply_eq]
  exact (unit_inv_apply _ w).trans (by simp [_root_.zpow_neg])
theorem norm_torusDiagonal (μ : LocalCocharacter n v) (w : Ov v) (x : OddUnitaryIndex n) : ‖dT μ w x‖ = qv w.1 ^ (-wtM μ w x) := by
  rcases x with (x | x) | x
  · show ‖(tA μ).val x x w‖ = _
    rw [tA_diag_entry_eq_unif_zpow]; exact (norm_unif_zpow _ _).trans rfl
  · show ‖(star ((tA μ)⁻¹.val x x)) w‖ = _
    rw [star_apply]
    refine (norm_cL (AutomorphyLiftingStatement.cPl_cPl w.1) _).trans ?_
    rw [semilocalTorus_inv_diag]; refine (norm_unif_zpow _ _).trans ?_
    simp [wtM, wG, residueCard_conjPlace₅]
  · show ‖(1 : SemilocalCompletion v) w‖ = _
    simp [wtM, wG]; exact norm_one
section dconj
variable {F : Type} [Field F] [NumberField F] {u : Pl F} {ι : Type} [Fintype ι] [DecidableEq ι]
  {D : GL ι (Fv F u)} {d : ι → (Fv F u)ˣ}
theorem d_inv (hD : D.val = diagonal fun x => (d x).val) : (D⁻¹).val = diagonal fun x => ((d x)⁻¹).val := by
  have : D = ⟨diagonal fun x => (d x).val, diagonal fun x => ((d x)⁻¹).val, by simp, by simp⟩ := Units.ext hD
  rw [this]; rfl
theorem d_pow (hD : D.val = diagonal fun x => (d x).val) (l : ℕ) : (D ^ l).val = diagonal fun x => (d x ^ l).val := by
  rw [Units.val_pow_eq_pow_val, hD, diagonal_pow]; rfl
theorem diagonal_conj_apply (hD : D.val = diagonal fun x => (d x).val) (g : GL ι (Fv F u)) (a b) :
    (D * g * D⁻¹).val a b = (d a).val * g.val a b * ((d b)⁻¹).val := by
  rw [Units.val_mul, Units.val_mul, d_inv hD, hD, mul_diagonal, diagonal_mul]
theorem diagonal_conj_sub_one_apply (hD : D.val = diagonal fun x => (d x).val) (g : GL ι (Fv F u)) (a b) :
    ((D * g * D⁻¹).val - 1) a b = (d a).val * (g.val - 1) a b * ((d b)⁻¹).val := by
  rw [Matrix.sub_apply, Matrix.sub_apply, diagonal_conj_apply hD]
  by_cases e : a = b
  · subst e; simp only [one_apply_eq]; linear_combination (Units.mul_inv (d a))
  · simp [one_apply_ne e]
theorem norm_val_inv_unit (x : (Fv F u)ˣ) : ‖(x⁻¹).val‖ = ‖x.val‖⁻¹ := by
  have h : ‖(x⁻¹).val‖ * ‖x.val‖ = 1 := by rw [← norm_mul, Units.inv_mul, norm_one]
  exact eq_inv_of_mul_eq_one_left h
theorem congruent_diagonal_conj_iff {wt : ι → ℤ} (hD : D.val = diagonal fun x => (d x).val) (hn : ∀ x, ‖(d x).val‖ = qv u ^ (-wt x))
    (g : GL ι (Fv F u)) (m : ℕ) : Cong u m (D * g * D⁻¹).val ↔ Cong u m (Cj wt g.val) := by
  refine forall₂_congr fun a b => ?_
  rw [diagonal_conj_sub_one_apply hD, norm_torusConj_sub_one, norm_mul, norm_mul, norm_val_inv_unit, hn, hn, zpow_sub₀ (residueCard_pos₃ u).ne', _root_.zpow_neg,
    _root_.zpow_neg, inv_inv, div_eq_mul_inv]
  ring_nf
end dconj
theorem torusDiagonal_ne_zero (μ : LocalCocharacter n v) (w : Ov v) (x : OddUnitaryIndex n) : dT μ w x ≠ 0 := fun h => by
  have := norm_torusDiagonal μ w x; rw [h, norm_zero] at this; exact (zpow_pos (residueCard_pos₃ _) _).ne' this.symm
def dU (μ : LocalCocharacter n v) (w : Ov v) (x : OddUnitaryIndex n) : (Fv E w.1)ˣ := Units.mk0 _ (torusDiagonal_ne_zero μ w x)
theorem cw_mG_tA_eq_diagonal (μ : LocalCocharacter n v) (w : Ov v) : (cw w (mG (tA μ))).val = diagonal fun x => (dU μ w x).val := component_levi_torus_eq_diagonal μ w
theorem norm_torusDiagonalUnit (μ : LocalCocharacter n v) (w : Ov v) (x : OddUnitaryIndex n) : ‖(dU μ w x).val‖ = qv w.1 ^ (-wtM μ w x) := norm_torusDiagonal μ w x
theorem norm_dUi (μ : LocalCocharacter n v) (w : Ov v) (x : OddUnitaryIndex n) : ‖((dU μ w x)⁻¹).val‖ = qv w.1 ^ (-(-wtM μ w) x) := by
  rw [norm_val_inv_unit, norm_torusDiagonalUnit, Pi.neg_apply, neg_neg, _root_.zpow_neg, inv_inv]
theorem norm_dUp (μ : LocalCocharacter n v) (w : Ov v) (l : ℕ) (x : OddUnitaryIndex n) : ‖(dU μ w x ^ l).val‖ = qv w.1 ^ (-(l • wtM μ w) x) := by
  rw [Units.val_pow_eq_pow_val, norm_pow, norm_torusDiagonalUnit, ← zpow_natCast, ← _root_.zpow_mul, Pi.smul_apply, nsmul_eq_mul]
  congr 1; ring
theorem mem_oddUnitaryBorelRadical_iff_components {g : LocalOddUnitary n v} : g ∈ OddUnitaryBorelRadical n (SemilocalCompletion v) ↔ ∀ w, cw w g ∈ unipotentRadicalGL (wG (wtB n)) (Fv E w.1) := by
  rw [OddUnitaryBorelRadical, unitaryUnipotentRadical, Subgroup.mem_subgroupOf, mem_unipotentRadicalGL]
  simp only [mem_unipotentRadicalGL, Rad]
  constructor
  · intro h w a b hab
    exact (congrFun (h a b hab) w).trans (semilocal_one_apply a b w)
  · intro h a b hab
    funext w; exact (h w a b hab).trans (semilocal_one_apply a b w).symm
theorem mem_contractedUnipotentRadical_iff_components {μ : LocalCocharacter n v} {g : LocalOddUnitary n v} : g ∈ contractedUnipotentRadical μ ↔ ∀ w, cw w g ∈ unipotentRadicalGL (wtM μ w) (Fv E w.1) :=
  Subgroup.mem_iInf
def Dom (μ : LocalCocharacter n v) : Prop := ∀ w, Antitone (μ w) ∧ ∀ x, 0 ≤ μ w x
theorem wt_mono {μ : LocalCocharacter n v} (hμ : Dom μ) (w : Ov v) {a b : OddUnitaryIndex n} (h : wG (wtB n) a ≤ wG (wtB n) b) :
    wtM μ w a ≤ wtM μ w b := by
  rcases a with (a | a) | a <;> rcases b with (b | b) | b <;> simp only [wtM, wG, wtB, Sum.elim_inl, Sum.elim_inr,
    Pi.zero_apply, Pi.neg_apply] at h ⊢
  · exact (hμ w).1 (Fin.le_def.2 (by omega))
  · omega
  · omega
  · have := (hμ w).2 b; have := (hμ (cO w)).2 a; omega
  · have := (hμ (cO w)).1 (Fin.le_def.2 (show (a : ℕ) ≤ b by omega)); omega
  · have := (hμ (cO w)).2 a; omega
  · have := (hμ w).2 b; omega
  · omega
  · omega
theorem dominant_fundamentalCoweight (w0 : Ov v) (i : ℕ) : Dom (omV w0 n i) := fun w => by
  classical
  by_cases h : w = w0
  · subst h; simp only [omV, Pi.single_eq_same]
    exact ⟨fundamentalCoweight_antitone₃ i, fun x => by simp only [om]; split_ifs <;> omega⟩
  · simp only [omV, Pi.single_eq_of_ne h]; exact ⟨fun _ _ _ => le_rfl, fun _ => le_rfl⟩
theorem iwU {m : ℕ} (hm : 0 < m) {μ : LocalCocharacter n v} (hμ : Dom μ) :
    Iw (J m) (OddUnitaryBorelRadical n (SemilocalCompletion v)) (contractedUnipotentRadical μ) (mG (tA μ)) where
  le g hg := mem_oddUnitaryBorelRadical_iff_components.2 fun w => mem_unipotentRadicalGL.2 fun a b h => mem_unipotentRadicalGL.1 (mem_contractedUnipotentRadical_iff_components.1 hg w) a b (wt_mono hμ w h)
  con a h := by
    obtain ⟨hJ, hN⟩ := h
    refine ⟨mem_J.2 fun w => (mem_principalCongruenceSubgroupGL_pos hm).2 ?_, mem_oddUnitaryBorelRadical_iff_components.2 fun w => ?_⟩
    · rw [map_mul, map_mul, map_inv, congruent_diagonal_conj_iff (cw_mG_tA_eq_diagonal μ w) (norm_torusDiagonalUnit μ w)]
      refine cong_torusConj_of_eq_zero ((mem_principalCongruenceSubgroupGL_pos hm).1 (mem_J.1 hJ w)) fun c d e => ?_
      have h1 : wG (wtB n) c < wG (wtB n) d := lt_of_not_ge fun h => (wt_mono hμ w h).not_gt e
      rw [mem_unipotentRadicalGL.1 (mem_oddUnitaryBorelRadical_iff_components.1 hN w) c d h1.le, one_apply_ne (by rintro rfl; exact lt_irrefl _ h1)]
    · rw [map_mul, map_mul, map_inv]
      refine mem_unipotentRadicalGL.2 fun c d h => ?_
      rw [diagonal_conj_apply (cw_mG_tA_eq_diagonal μ w), mem_unipotentRadicalGL.1 (mem_oddUnitaryBorelRadical_iff_components.1 hN w) c d h]
      by_cases e : c = d
      · subst e; simp only [one_apply_eq, mul_one]; exact Units.mul_inv _
      · simp [one_apply_ne e]
  fac j hj := by
    obtain ⟨u, huJ, hur, hup⟩ := fac μ hm hj
    refine ⟨u⁻¹, Subgroup.mem_inf.2 ⟨(J m).inv_mem huJ, mem_contractedUnipotentRadical_iff_components.2 fun w => by rw [map_inv]; exact inv_mem (hur w)⟩, ?_⟩
    rw [inv_inv]
    refine mem_J.2 fun w => (mem_principalCongruenceSubgroupGL_pos hm).2 ?_
    have hD : ((cw w (mG (tA μ)))⁻¹).val = diagonal fun x => ((dU μ w x)⁻¹).val := d_inv (cw_mG_tA_eq_diagonal μ w)
    have := congruent_diagonal_conj_iff hD (norm_dUi μ w) (cw w (u * j)) m
    rw [inv_inv] at this
    rw [map_mul, map_mul, map_inv, this]
    exact cong_torusConj_of_eq_zero ((mem_principalCongruenceSubgroupGL_pos hm).1 (mem_J.1 (mul_mem huJ hj) w)) (hup w)
  ev g hg := by
    have h := eventually_all.2 fun w => cong_ev (mem_unipotentRadicalGL.1 (mem_contractedUnipotentRadical_iff_components.1 hg w)) m
    filter_upwards [h] with l hl
    refine mem_J.2 fun w => (mem_principalCongruenceSubgroupGL_pos hm).2 ?_
    rw [map_mul, map_mul, map_inv, map_pow, congruent_diagonal_conj_iff (d_pow (cw_mG_tA_eq_diagonal μ w) l) (norm_dUp μ w l)]
    exact hl w
theorem continuous_unitaryComponent₄ (w : Ov v) : Continuous (cw (n := n) w) := (continuous_semilocalGLComponent w).comp continuous_subtype_val
theorem J_open (m : ℕ) : IsOpen ((J m : Subgroup (LocalOddUnitary n v)) : Set (LocalOddUnitary n v)) := by
  have : ((J m : Subgroup (LocalOddUnitary n v)) : Set (LocalOddUnitary n v)) = ⋂ w, cw w ⁻¹' (PrincipalCongruenceSubgroupGL w.1 (OddUnitaryIndex n) m : Set _) := by ext; simp [mem_J]
  rw [this]; exact isOpen_iInter_of_finite fun w => (principalCongruenceSubgroupGL_open m).preimage (continuous_unitaryComponent₄ w)
theorem J_compact (m : ℕ) : IsCompact ((J m : Subgroup (LocalOddUnitary n v)) : Set (LocalOddUnitary n v)) := by
  have h1 : IsCompact ((glE (OddUnitaryIndex n) v) ⁻¹' Set.pi Set.univ fun w => (PrincipalCongruenceSubgroupGL w.1 (OddUnitaryIndex n) m : Set _)) :=
    (glE (OddUnitaryIndex n) v).toHomeomorph.isCompact_preimage.2 (isCompact_univ_pi fun w => principalCongruenceSubgroupGL_compact m)
  have : ((J m : Subgroup (LocalOddUnitary n v)) : Set (LocalOddUnitary n v)) = Subtype.val ⁻¹' ((glE (OddUnitaryIndex n) v) ⁻¹' Set.pi Set.univ fun w => (PrincipalCongruenceSubgroupGL w.1 (OddUnitaryIndex n) m : Set _)) := by
    ext; simp [mem_J]; rfl
  rw [this]; exact isClosedEmbedding_unitaryGroup_val.isCompact_preimage h1
theorem exists_J {s : Set (LocalOddUnitary n v)} (hs : s ∈ 𝓝 1) : ∃ m, 0 < m ∧ ∀ j ∈ J m, j ∈ s := by
  rw [isClosedEmbedding_unitaryGroup_val.isInducing.nhds_eq_comap] at hs
  obtain ⟨s1, h1, h1'⟩ := hs
  rw [(glE (OddUnitaryIndex n) v).toHomeomorph.isInducing.nhds_eq_comap] at h1
  obtain ⟨s2, h2, h2'⟩ := h1
  have e1 : (glE (OddUnitaryIndex n) v).toHomeomorph (1 : LocalOddUnitary n v).1 = 1 := map_one (glE (OddUnitaryIndex n) v)
  rw [e1, nhds_pi, Filter.mem_pi] at h2
  obtain ⟨I, -, t, ht, hts⟩ := h2
  choose m hm using fun w => exists_principalCongruenceSubgroupGL (ht w)
  refine ⟨∑ w, m w + 1, by omega, fun j hj => h1' (h2' (hts fun w _ => hm w _ ?_))⟩
  exact principalCongruenceSubgroupGL_anti (by have := Finset.single_le_sum (fun w _ => Nat.zero_le (m w)) (Finset.mem_univ w); omega)
    (mem_J.1 hj w)
end UnitaryLift.UnitaryMatrixIdentities
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryLift.UnitaryMatrixIdentities
open AdelicSymplecticBasics (Pl Fv toV)
open SymplecticTransfer LocalHarmonicAnalysis.Jac SymplecticTransfer.LB
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {v : V E}

section trv
variable {A : Type} [CommRing A]
def transvectionGL (i j : Fin n) (h : i ≠ j) (y : A) : GL (Fin n) A :=
  ⟨transvection i j y, transvection i j (-y),
    by rw [transvection_mul_transvection_same _ _ h]; simp, by rw [transvection_mul_transvection_same _ _ h]; simp⟩
theorem uniT_transvection {i j : Fin n} (h : (j : ℕ) = i + 1) (y : A) : UniT (transvectionGL i j (by intro e; subst e; omega) y) := fun a b hab => by
  have : ¬ (i = a ∧ j = b) := by rintro ⟨rfl, rfl⟩; have : (j : ℕ) ≤ i := hab; omega
  simp [transvectionGL, transvection, single, this]
theorem supA_transvection {i j : Fin n} (hij : (j : ℕ) = i + 1) (y : A) :
    supA (transvectionGL i j (by intro e; subst e; omega) y).val = y := by
  have ne : i ≠ j := by intro e; subst e; omega
  rw [superdiagonalSum_fin, Finset.sum_eq_single i, Finset.sum_eq_single j]
  · simp [transvectionGL, transvection, hij, ne]
  · intro b _ hb
    rw [if_neg]; intro h; exact hb (Fin.ext (by omega))
  · simp
  · intro a _ ha
    refine Finset.sum_eq_zero fun b _ => ?_
    split_ifs with h
    · have : a ≠ b := by rintro rfl; omega
      simp [transvectionGL, transvection, this, single, ha.symm]
    · rfl
  · simp
end trv
theorem tA_conj_transvection (μ : LocalCocharacter n v) (i j : Fin n) (h : i ≠ j) (y : SemilocalCompletion v) :
    (tA μ)⁻¹ * transvectionGL i j h y * tA μ = transvectionGL i j h (((tU μ i)⁻¹).val * y * (tU μ j).val) := Units.ext (by
  show (diagonal fun i => ((tU μ i)⁻¹).val) * transvection i j y * diagonal (fun i => (tU μ i).val) =
    transvection i j (((tU μ i)⁻¹).val * y * (tU μ j).val)
  ext a b
  rw [mul_diagonal, diagonal_mul]
  by_cases e : a = b
  · subst e
    have : ¬ (i = a ∧ j = a) := fun h' => h (h'.1.trans h'.2.symm)
    simp [transvection, single, this]
  · simp only [transvection, Matrix.add_apply, one_apply_ne e, single_apply, zero_add]
    split_ifs with h1
    · obtain ⟨rfl, rfl⟩ := h1; ring
    · simp)
@[simp] theorem zero_w (w : Ov v) : (0 : SemilocalCompletion v) w = 0 := rfl
@[simp] theorem one_w (w : Ov v) : (1 : SemilocalCompletion v) w = 1 := rfl
@[simp] theorem add_w (x y : SemilocalCompletion v) (w : Ov v) : (x + y) w = x w + y w := rfl
@[simp] theorem neg_w (x : SemilocalCompletion v) (w : Ov v) : (-x) w = -x w := rfl
@[simp] theorem ite_w (p : Prop) [Decidable p] (x y : SemilocalCompletion v) (w : Ov v) :
    (if p then x else y) w = if p then x w else y w := by split_ifs <;> rfl
theorem norm_star_le (w : Ov v) (x : SemilocalCompletion v) : ‖(star x) w‖ ≤ ‖x‖ :=
  (norm_semilocalEval_star w x).trans_le (norm_semilocalEval_le _ _)
theorem mG_transvection_mem_J {m : ℕ} (hm : 0 < m) (i j : Fin n) (h : i ≠ j) {y : SemilocalCompletion v} (hy : ‖y‖ ≤ (residueCardAbove v)⁻¹ ^ m) :
    mG (transvectionGL i j h y) ∈ J m := by
  refine mem_J.2 fun w => (mem_principalCongruenceSubgroupGL_pos hm).2 fun a b => ?_
  rw [qv_placeOver_eq_qE, Matrix.sub_apply, unitaryComponent_val_apply, mat_leviEmbedding]
  have hp : (0 : ℝ) ≤ (residueCardAbove v)⁻¹ ^ m := by have := residueCardAbove_pos₂ v; positivity
  have h1 : ‖y w‖ ≤ (residueCardAbove v)⁻¹ ^ m := (norm_semilocalEval_le w y).trans hy
  have h2 : ‖(star (-y)) w‖ ≤ (residueCardAbove v)⁻¹ ^ m := (norm_star_le w _).trans (by rwa [norm_neg])
  have hs : ∀ b a, ‖star (single i j (-y) b a) w‖ ≤ (residueCardAbove v)⁻¹ ^ m := fun b a => by
    rw [Matrix.single_apply]; split_ifs
    · exact h2
    · simpa using hp
  rcases a with (a | a) | a <;> rcases b with (b | b) | b <;>
    simp only [fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂, transvectionGL,
      conjTranspose_apply, Matrix.zero_apply, Matrix.one_apply, transvection, Matrix.add_apply, single_apply]
  all_goals simp only [Matrix.one_apply, Matrix.single_apply, apply_ite star, star_one, star_zero, ite_w, add_w, zero_w,
    one_w, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, if_false, sub_zero, norm_zero, sub_self]
  all_goals (try split_ifs) <;> simp_all
  · rw [one_apply_ne (Ne.symm ‹¬a = b›), star_zero, zero_w, zero_add]; simpa using hs b a
theorem J_conj {m : ℕ} {k j : LocalOddUnitary n v} (hk : k ∈ OddUnitaryIntegralPoints n v) (hj : j ∈ J m) : k * j * k⁻¹ ∈ J m := by
  refine mem_J.2 fun w => ?_
  rw [map_mul, map_mul, map_inv]
  exact principalCongruenceSubgroupGL_conj ((mem_semilocalIntegralGL_iff.1 (Subgroup.mem_subgroupOf.1 hk)) w) (mem_J.1 hj w)
theorem emb_mem_oddUnitaryIntegralPoints {k : LocalEvenUnitary n v} (hk : k ∈ EvenUnitaryIntegralPoints n v) : emb k ∈ OddUnitaryIntegralPoints n v := mem_oddUnitaryIntegralPoints_iff.2 fun a b => by
  rw [mat_emb]
  rcases a with a | a <;> rcases b with b | b
  · exact mem_evenUnitaryIntegralPoints_iff.1 hk a b
  · simp
  · simp
  · simp [one_apply]
def singleTerm₂ (w : Ov v) (x : Fv E w.1) : SemilocalCompletion v := by
  classical exact @Pi.single (Ov v) (fun u => Fv E u.1) _ _ w x
theorem semilocalSingle_eq_same (w : Ov v) (x : Fv E w.1) : singleTerm₂ w x w = x := by
  classical simp only [singleTerm₂]; convert @Pi.single_eq_same (Ov v) (fun u => Fv E u.1) _ _ w x
theorem semilocalSingle_eq_of_ne {w u : Ov v} (h : u ≠ w) (x : Fv E w.1) : singleTerm₂ w x u = 0 := by
  classical simp only [singleTerm₂]; convert @Pi.single_eq_of_ne (Ov v) (fun u => Fv E u.1) _ _ w u h x
theorem semilocalAddChar_single (ψ : Psi v) (w : Ov v) (x : Fv E w.1) : semilocalAddChar₂ ψ (singleTerm₂ w x) = ψ w x := by
  rw [semilocalAddChar₂, Finset.prod_eq_single w]
  · show (ψ w (singleTerm₂ w x w) : ℂ) = _; rw [semilocalSingle_eq_same]
  · intro u _ hu; show (ψ u (singleTerm₂ w x u) : ℂ) = 1; rw [semilocalSingle_eq_of_ne hu, AddChar.map_zero_eq_one]; rfl
  · simp
variable {ψ : Psi v} {𝒲 : Submodule ℂ (LocalOddUnitary n v → ℂ)}
theorem vanish (h : IsUnitaryWhittakerModel ψ 𝒲) {W : LocalOddUnitary n v → ℂ} (hW : W ∈ 𝒲) {m : ℕ}
    (inv : ∀ k ∈ OddUnitaryIntegralPoints n v, ∀ g, ∀ j ∈ J m, W (g * j * k) = W (g * k)) {t u k : LocalOddUnitary n v} (hu : u ∈ OddUnitaryBorelRadical n (SemilocalCompletion v))
    (hψ : semilocalAddChar₂ ψ (whittakerArgument u) ≠ 1) (hj : t⁻¹ * u * t ∈ J m) (hk : k ∈ OddUnitaryIntegralPoints n v) : W (t * k) = 0 := by
  have e := inv k hk t _ hj
  rw [show t * (t⁻¹ * u * t) * k = u * (t * k) by group, h.2.1 W hW u hu] at e
  have h1 : (semilocalAddChar₂ ψ (whittakerArgument u))⁻¹ ≠ 1 := fun h' => hψ (inv_eq_one.1 h')
  have : W (t * k) * (1 - (semilocalAddChar₂ ψ (whittakerArgument u))⁻¹) = 0 := by rw [mul_sub, mul_one, mul_comm, e, sub_self]
  exact (mul_eq_zero.1 this).resolve_right (sub_ne_zero.2 h1.symm)
theorem uX_mem_J_of_norm_le {m : ℕ} (hm : 0 < m) {x : Fin n → SemilocalCompletion v} (h1 : ‖x‖ ≤ (residueCardAbove v)⁻¹ ^ m)
    (h2 : ‖(⅟2 : SemilocalCompletion v)‖ * ‖x‖ ≤ 1) : uX x ∈ J m := by
  obtain ⟨hh, e⟩ := radicalSection_eq_oddUnipotent x
  refine mem_J.2 fun w => (mem_principalCongruenceSubgroupGL_pos hm).2 fun a b => ?_
  have hp : (0 : ℝ) ≤ (residueCardAbove v)⁻¹ ^ m := by have := residueCardAbove_pos₂ v; positivity
  have hx : ∀ a, ‖x a‖ ≤ (residueCardAbove v)⁻¹ ^ m := fun a => (norm_le_pi_norm x a).trans h1
  have hb : ∀ a b, ‖(-((⅟2 : SemilocalCompletion v) • vecMulVec (star x) x)) a b‖ ≤ (residueCardAbove v)⁻¹ ^ m := fun a b => by
    have e1 : (-((⅟2 : SemilocalCompletion v) • vecMulVec (star x) x)) a b = -((⅟2 : SemilocalCompletion v) * (star (x a) * x b)) := by
      simp [vecMulVec_apply, smul_eq_mul]
    have e2 : ‖star (x a)‖ = ‖x a‖ := norm_star _
    rw [e1, norm_neg]
    refine (norm_mul_le _ _).trans ((mul_le_mul_of_nonneg_left (norm_mul_le _ _) (norm_nonneg _)).trans ?_)
    rw [e2, ← mul_assoc]
    calc _ ≤ ‖(⅟2 : SemilocalCompletion v)‖ * ‖x‖ * ‖x‖ := by gcongr <;> exact norm_le_pi_norm x _
      _ ≤ 1 * ‖x‖ := by gcongr
      _ ≤ _ := by rw [one_mul]; exact h1
  rw [qv_placeOver_eq_qE, Matrix.sub_apply, unitaryComponent_val_apply, e, mat_oddUnipotent]
  rcases a with (a | a) | a <;> rcases b with (b | b) | b <;>
    simp only [fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂, fromRows_apply_inl,
      fromRows_apply_inr, fromCols_apply_inl, fromCols_apply_inr, replicateCol_apply, replicateRow_apply,
      Matrix.zero_apply, Matrix.one_apply, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, if_false, zero_w, sub_zero,
      norm_zero, Pi.neg_apply, Pi.star_apply]
  all_goals first | exact hp | skip
  · split_ifs <;> simp [(residueCardAbove_pos₂ v).le]
  · exact (norm_semilocalEval_le w _).trans (hb a b)
  · rw [neg_w, norm_neg]; exact (norm_star_le w _).trans (hx a)
  · split_ifs <;> simp [(residueCardAbove_pos₂ v).le]
  · exact (norm_semilocalEval_le w _).trans (hx b)
  · simp [(residueCardAbove_pos₂ v).le]
end UnitaryLift.UnitaryMatrixIdentities
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryLift.UnitaryMatrixIdentities
open AdelicSymplecticBasics (Pl Fv toV)
open SymplecticTransfer LocalHarmonicAnalysis.Jac SymplecticTransfer.LB
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {v : V E}

theorem exists_lastEntry_eq_of_ne_zero {μ : Fin n → ℤ} (h : lastZ μ ≠ 0) : ∃ l : Fin n, (l : ℕ) + 1 = n ∧ lastZ μ = μ l := by
  by_contra! H
  apply h
  rw [lastZ, dotProduct]
  refine Finset.sum_eq_zero fun i _ => ?_
  by_cases e : (i : ℕ) + 1 = n
  · exfalso; refine H i e ?_
    rw [lastZ, dotProduct, Finset.sum_eq_single i]
    · simp [eA, e]
    · intro b _ hb; simp only [eA]; rw [if_neg]; · simp
      intro e'; exact hb (Fin.ext (by omega))
    · simp
  · simp [eA, e]
theorem mul_zpow_le_inv_pow_of_lt_pow {q B a : ℝ} (hq : 1 < q) {e m : ℕ} (ha : a ≤ B) (hB : B < q ^ e) {k : ℤ} (hk : k ≤ -((m : ℤ) + e)) :
    a * q ^ k ≤ q⁻¹ ^ m := by
  have hq0 : 0 < q := one_pos.trans hq
  calc a * q ^ k ≤ q ^ e * q ^ (-((m : ℤ) + e)) :=
        mul_le_mul (ha.trans hB.le) (zpow_le_zpow_right₀ hq.le hk) (zpow_pos hq0 _).le (by positivity)
    _ = q⁻¹ ^ m := by
        rw [← zpow_natCast q e, ← zpow_add₀ hq0.ne', inv_pow, ← zpow_natCast, ← _root_.zpow_neg]; congr 1; ring
theorem norm_tUi (μ : LocalCocharacter n v) (i : Fin n) (w : Ov v) : ‖evO w ((tU μ i)⁻¹).val‖ = residueCardAbove v ^ μ w i := by
  rw [semilocalEval_cocharacterUnit_inv, norm_val_inv_unit, norm_unif_zpow, qv_placeOver_eq_qE, _root_.zpow_neg, inv_inv]
theorem norm_eval_torusUnit (μ : LocalCocharacter n v) (i : Fin n) (w : Ov v) : ‖evO w (tU μ i).val‖ = residueCardAbove v ^ (-μ w i) := by
  rw [semilocalEval_cocharacterUnit, norm_unif_zpow, qv_placeOver_eq_qE]
variable {ψ : Psi v} {𝒲 : Submodule ℂ (LocalOddUnitary n v → ℂ)}
theorem single_vecMul_torus_inv_conjTranspose (μ : LocalCocharacter n v) (l : Fin n) (y : SemilocalCompletion v) (i : Fin n) :
    ((Pi.single l y : Fin n → SemilocalCompletion v) ᵥ* ((tA μ)⁻¹).valᴴ) i = if i = l then y * star (((tU μ l)⁻¹).val) else 0 := by
  rw [cocharacterTorusElement_eq_diagonal]
  by_cases hi : i = l
  · subst hi; simp [vecMul, dotProduct, Pi.single_apply, conjTranspose_apply, dg, diagonal_apply]
  · simp [vecMul, dotProduct, Pi.single_apply, conjTranspose_apply, dg, diagonal_apply, hi]
theorem supp (hψ : IsUnramifiedAdditiveDatum ψ) (h : IsUnitaryWhittakerModel ψ 𝒲) {W : LocalOddUnitary n v → ℂ} (hW : W ∈ 𝒲) : ∃ c : ℕ, ∀ μ : LocalCocharacter n v, ∀ k ∈ EvenUnitaryIntegralPoints n v,
    W (emb (mH (tA μ) * k)) ≠ 0 → ∀ w, -(c : ℤ) ≤ lastZ (μ w) ∧
      ∀ i j : Fin n, (j : ℕ) = i + 1 → μ w j - c ≤ μ w i := by
  obtain ⟨m, hm, hJ⟩ := exists_J ((h.1.2.2.1 W hW).mem_nhds (rightTranslate_one₃ W))
  have inv : ∀ k ∈ OddUnitaryIntegralPoints n v, ∀ g, ∀ j ∈ J m, W (g * j * k) = W (g * k) := fun k hk g j hj => by
    have := congrFun (hJ _ (J_conj (inv_mem hk) hj)) (g * k)
    simpa [rt, mul_assoc] using this
  choose x₀ hx₀ using fun w : Ov v => psi_ne (hψ.ne w)
  obtain ⟨B, hB⟩ := (Set.finite_range fun w => ‖x₀ w‖).bddAbove
  obtain ⟨e, he⟩ := pow_unbounded_of_one_lt B (one_lt_placeResidueCard v)
  obtain ⟨e2, he2⟩ := pow_unbounded_of_one_lt ‖(⅟2 : SemilocalCompletion v)‖ (one_lt_placeResidueCard v)
  have hq := one_lt_placeResidueCard v
  have hq0 := residueCardAbove_pos₂ v
  have hqi : (residueCardAbove v)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hq.le
  refine ⟨m + e2 + e, fun μ k hk h0 w => ⟨?_, fun i j hij => ?_⟩⟩
  · by_contra hlt
    push Not at hlt
    obtain ⟨l, hl, hl'⟩ := exists_lastEntry_eq_of_ne_zero (μ := μ w) (by omega)
    apply h0
    rw [map_mul]
    set y := singleTerm₂ (cO w) (x₀ (cO w))
    set x : Fin n → SemilocalCompletion v := Pi.single l y
    refine vanish h hW inv (vectorUnipotent_mem_NG x) ?_ ?_ (emb_mem_oddUnitaryIntegralPoints hk)
    · rw [whittakerArg_radicalSection]
      have : eA n (SemilocalCompletion v) ⬝ᵥ star x = star y := by
        rw [dotProduct, Finset.sum_eq_single l]
        · simp [x, eA, hl]
        · intro b _ hb; simp [x, Pi.single_apply, hb]
        · simp
      rw [this, semilocalAddChar_neg, semilocalChar_star hψ, semilocalAddChar_single]
      exact fun h' => hx₀ (cO w) (inv_eq_one.1 h')
    · have e1 : (mG (tA μ))⁻¹ * uX x * mG (tA μ) = uX (x ᵥ* ((tA μ)⁻¹).valᴴ) := by
        rw [← oddLevi_inv, oddLevi_mul_vectorUnipotent, mul_assoc, ← oddLevi_mul, inv_mul_cancel, oddLevi_one, mul_one]
      rw [e1]
      have hx' : ‖x ᵥ* ((tA μ)⁻¹).valᴴ‖ ≤ (residueCardAbove v)⁻¹ ^ (m + e2) := by
        refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
        rw [single_vecMul_torus_inv_conjTranspose]
        split_ifs with hi
        · refine semilocalCompletion_norm_le_iff.2 fun w' => ?_
          rw [map_mul]
          by_cases hw : w' = cO w
          · subst hw
            have hy : evO (cO w) y = x₀ (cO w) := semilocalSingle_eq_same _ _
            rw [norm_mul, norm_semilocalEval_star, conjPlaceOver_conjPlaceOver, norm_tUi, ← hl', hy]
            exact mul_zpow_le_inv_pow_of_lt_pow hq (hB ⟨cO w, rfl⟩) he (by omega)
          · have hy : y w' = 0 := semilocalSingle_eq_of_ne hw _
            show ‖y w' * _‖ ≤ _
            rw [hy, zero_mul, norm_zero]; positivity
        · rw [norm_zero]; positivity
      refine uX_mem_J_of_norm_le hm (hx'.trans (pow_le_pow_of_le_one (by positivity) hqi (by omega))) ?_
      calc ‖(⅟2 : SemilocalCompletion v)‖ * _ ≤ residueCardAbove v ^ e2 * (residueCardAbove v)⁻¹ ^ e2 :=
            mul_le_mul he2.le (hx'.trans (pow_le_pow_of_le_one (by positivity) hqi (by omega))) (norm_nonneg _)
              (by positivity)
        _ = 1 := by rw [inv_pow, mul_inv_cancel₀ (pow_ne_zero _ hq0.ne')]
  · by_contra hlt
    push Not at hlt
    apply h0
    rw [map_mul]
    refine vanish h hW inv (oddLevi_mem_NG_iff.2 (uniT_transvection hij (singleTerm₂ w (x₀ w)))) ?_ ?_ (emb_mem_oddUnitaryIntegralPoints hk)
    · rw [whittakerArg_oddLevi, supA_transvection hij, semilocalAddChar_single]; exact hx₀ w
    · rw [← oddLevi_inv, ← oddLevi_mul, ← oddLevi_mul, tA_conj_transvection]
      refine mG_transvection_mem_J hm _ _ _ (semilocalCompletion_norm_le_iff.2 fun w' => ?_)
      rw [map_mul, map_mul]
      by_cases hw : w' = w
      · subst hw
        rw [norm_mul, norm_mul, norm_tUi, norm_eval_torusUnit]
        show residueCardAbove v ^ μ w' i * ‖singleTerm₂ w' (x₀ w') w'‖ * residueCardAbove v ^ (-μ w' j) ≤ _
        rw [semilocalSingle_eq_same, mul_comm (residueCardAbove v ^ _), mul_assoc, ← zpow_add₀ hq0.ne']
        exact mul_zpow_le_inv_pow_of_lt_pow hq (hB ⟨w', rfl⟩) he (by omega)
      · show ‖evO w' _ * singleTerm₂ w (x₀ w) w' * evO w' _‖ ≤ _
        rw [semilocalSingle_eq_of_ne hw, mul_zero, zero_mul, norm_zero]; positivity
end UnitaryLift.UnitaryMatrixIdentities
end
end
