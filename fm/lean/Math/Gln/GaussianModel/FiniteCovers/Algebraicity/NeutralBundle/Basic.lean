import Gln.GaussianModel.FiniteCovers.Algebraicity.NeutralBundle.EmbeddingsHeights
import Gln.GaussianModel.FiniteCovers.Algebraicity.Averages.Properties
open scoped FiniteCoverTheory.Flags

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace FiniteCoverTheory.DivisibilityMarkings.Av.NeutralBundleDegrees
open GaussianFoundations (Lin World Sheaves Places PrimeDivisors)
open GaussianFoundations.Flag (extendedHeight)
open Host FiniteCoverTheory.Flags MeasureTheory
open scoped ENNReal

variable {W : Lin} [World W] [Sheaves W] [Places W] {𝒟 : PrimeDivisors W Nat.Primes} {φ : GaussianFoundations.Flag.Map (W.Sub Unit) (W.Sub Unit)} {ψ : GaussianFoundations.Flag.Map (W.Sub Unit) (W.Sub Unit)} {X Y N lo hi : W.Sub Unit} {y z m m' : GaussianFoundations.Flag (W.Sub Unit)}
  {a t : ℝ}

variable {G : Type} {K : Cells 𝒟 G} [inst : Terms W K] [Nonempty G] {C : ℕ × G → GaussianFoundations.Flag (W.Sub Unit)} {C' : ℕ × G → GaussianFoundations.Flag (W.Sub Unit)}
include inst

theorem pair_layers (X : W.Sub Unit) (y : GaussianFoundations.Flag (W.Sub Unit)) : Integrable (fun t : ℝ => GaussianFoundations.rk (X ⊓ y t) - if t ≤ 0 then GaussianFoundations.rk X else 0) ∧
    GaussianFoundations.Flag.pair (GaussianFoundations.Flag.ind X) y = ∫ t : ℝ, GaussianFoundations.rk (X ⊓ y t) - if t ≤ 0 then GaussianFoundations.rk X else 0 := by
  simpa only [J_generic (v := (0, Classical.arbitrary G)) (L := (W.Sub Unit)) _ _ Nat.not_prime_zero, GaussianFoundations.Flag.pair_comm _ (GaussianFoundations.Flag.ind X),
    pair_indic_indic, len_indic] using J_layers (0, Classical.arbitrary G) y (GaussianFoundations.Flag.ind X)

theorem pair_modular (X : W.Sub Unit) (y : GaussianFoundations.Flag (W.Sub Unit)) (a : ℝ) :
    GaussianFoundations.Flag.pair (GaussianFoundations.Flag.ind (X ⊓ y a)) y + GaussianFoundations.Flag.pair (GaussianFoundations.Flag.ind (X ⊔ y a)) y = GaussianFoundations.Flag.pair (GaussianFoundations.Flag.ind X) y + GaussianFoundations.Flag.pair (GaussianFoundations.Flag.ind (y a)) y := by
  simp only [(pair_layers _ y).2, ← integral_add (pair_layers _ y).1 (pair_layers _ y).1]
  refine congrArg _ (funext fun t => ?_)
  have e := len_modular X (y a)
  have : GaussianFoundations.rk (X ⊓ y a ⊓ y t) + GaussianFoundations.rk ((X ⊔ y a) ⊓ y t) = GaussianFoundations.rk (X ⊓ y t) + GaussianFoundations.rk (y a ⊓ y t) := by
    obtain h | h := le_total a t <;> have h := GaussianFoundations.Flag.antitone y h
    · rw [inf_assoc, inf_eq_right.2 h, inf_eq_right.2 (h.trans le_sup_right)]
    · rw [sup_comm, sup_inf_assoc_of_le _ h, inf_eq_left.2 h, ← len_modular (X ⊓ _), inf_right_comm, sup_comm]
  split_ifs <;> linarith

theorem pair_sub_le (h : y a ≤ X) (k : X ≤ Y) : GaussianFoundations.Flag.pair (GaussianFoundations.Flag.ind Y) y - GaussianFoundations.Flag.pair (GaussianFoundations.Flag.ind X) y ≤ a * (GaussianFoundations.rk Y - GaussianFoundations.rk X) := by
  suffices GaussianFoundations.Flag.pair (GaussianFoundations.Flag.ind Y) (GaussianFoundations.Flag.shift y (-a)) ≤ GaussianFoundations.Flag.pair (GaussianFoundations.Flag.ind X) (GaussianFoundations.Flag.shift y (-a)) by
    simp only [GaussianFoundations.Flag.pair_shift_right, len_indic] at this; linarith
  rw [(pair_layers _ _).2, (pair_layers _ _).2]
  refine integral_mono (pair_layers _ _).1 (pair_layers _ _).1 fun t => ?_
  simp only [GaussianFoundations.Flag.shift_apply]
  split_ifs with n
  · linarith [FiniteCoverTheory.Flags.excess_mono_left (z := y (t - -a)) k, GaussianFoundations.excess_eq_rank_sub_rank_inf₂ X (y (t - -a)), GaussianFoundations.excess_eq_rank_sub_rank_inf₂ Y (y (t - -a))]
  · have : y (t - -a) ≤ X := (GaussianFoundations.Flag.antitone y (by linarith)).trans h
    rw [inf_eq_right.2 this, inf_eq_right.2 (this.trans k)]

theorem le_pair_sub (k : X ≤ Y) (h : Y ≤ y a) : a * (GaussianFoundations.rk Y - GaussianFoundations.rk X) ≤ GaussianFoundations.Flag.pair (GaussianFoundations.Flag.ind Y) y - GaussianFoundations.Flag.pair (GaussianFoundations.Flag.ind X) y := by
  suffices GaussianFoundations.Flag.pair (GaussianFoundations.Flag.ind X) (GaussianFoundations.Flag.shift y (-a)) ≤ GaussianFoundations.Flag.pair (GaussianFoundations.Flag.ind Y) (GaussianFoundations.Flag.shift y (-a)) by
    simp only [GaussianFoundations.Flag.pair_shift_right, len_indic] at this; linarith
  rw [(pair_layers _ _).2, (pair_layers _ _).2]
  refine integral_mono (pair_layers _ _).1 (pair_layers _ _).1 fun t => ?_
  simp only [GaussianFoundations.Flag.shift_apply]
  split_ifs with n
  · have : Y ≤ y (t - -a) := h.trans (GaussianFoundations.Flag.antitone y (by linarith))
    rw [inf_eq_left.2 this, inf_eq_left.2 (k.trans this), sub_self, sub_self]
  · exact sub_le_sub_right (len_le_len (inf_le_inf_right _ k)) _

theorem above_sub (h : ∀ t, y t ≤ X ⊔ z t) : Integrable (fun t => GaussianFoundations.exc (z t) (X ⊔ y t)) ∧
    above X z - above X y = ∫ t, GaussianFoundations.exc (z t) (X ⊔ y t) := by
  have i (y : GaussianFoundations.Flag (W.Sub Unit)) := (pair_layers ⊤ y).1.sub (pair_layers X y).1
  have e (y : GaussianFoundations.Flag (W.Sub Unit)) : above X y = GaussianFoundations.Flag.pair (GaussianFoundations.Flag.ind ⊤) y - GaussianFoundations.Flag.pair (GaussianFoundations.Flag.ind X) y := by simp [above, GaussianFoundations.Flag.pair_const_left]
  simp only [e, (pair_layers _ _).2, ← integral_sub' (pair_layers _ _).1 (pair_layers _ _).1, ← integral_sub' (i z) (i y)]
  suffices _ - _ = fun t => GaussianFoundations.exc (z t) (X ⊔ y t) from ⟨this ▸ (i z).sub (i y), congrArg _ this⟩
  ext t
  rw [FiniteCoverTheory.Flags.excess_eq_rank_sup_sub, show z t ⊔ (X ⊔ y t) = X ⊔ z t by rw [← sup_assoc, sup_comm _ X, sup_eq_left.2 (h t)]]
  simp only [Pi.sub_apply, top_inf_eq]
  linarith [len_modular X (y t), len_modular X (z t)]

theorem above_mono (h : ∀ t, y t ≤ X ⊔ z t) : above X y ≤ above X z :=
  sub_nonneg.1 ((above_sub h).2 ▸ integral_nonneg fun _ => GaussianFoundations.exc_nonneg ..)

omit inst in
theorem above_shift (X : W.Sub Unit) (y : GaussianFoundations.Flag (W.Sub Unit)) (a : ℝ) : above X (GaussianFoundations.Flag.shift y a) = above X y + a * (1 - GaussianFoundations.rk X) := by
  simp -failIfUnchanged only [above, GaussianFoundations.Flag.mean_shift, GaussianFoundations.Flag.pair_shift_right, len_indic, total_eq]; ring

omit inst in
theorem above_dil (X : W.Sub Unit) (y : GaussianFoundations.Flag (W.Sub Unit)) (h : 0 ≤ a) : above X ((a : ℝ) • y) = a * above X y := by
  rw [above, above, GaussianFoundations.Flag.mean_smul _ h, GaussianFoundations.Flag.pair_smul_right _ _ h, mul_sub]

theorem pair_cylinder_expansion (h : IsProd φ ψ) (le : lo ≤ hi) (Z : W.Sub Unit) (m : GaussianFoundations.Flag (W.Sub Unit)) (m' : GaussianFoundations.Flag (W.Sub Unit)) :
    GaussianFoundations.Flag.pair (GaussianFoundations.Flag.ind (φ lo ⊔ φ hi ⊓ ψ Z)) (GaussianFoundations.Flag.map m φ + GaussianFoundations.Flag.map m' ψ) = (1 - GaussianFoundations.rk Z) * GaussianFoundations.Flag.pair (GaussianFoundations.Flag.ind lo) m +
      GaussianFoundations.rk Z * GaussianFoundations.Flag.pair (GaussianFoundations.Flag.ind hi) m + GaussianFoundations.rk lo * GaussianFoundations.Flag.mean m' + (GaussianFoundations.rk hi - GaussianFoundations.rk lo) * GaussianFoundations.Flag.pair (GaussianFoundations.Flag.ind Z) m' := by
  simpa only [J_generic (v := (0, Classical.arbitrary G)) _ _ Nat.not_prime_zero] using
    J_cylinder (0, Classical.arbitrary G) Z m m' h le

theorem neutral_indic (h : extendedHeight X = 0) : Neutral (GaussianFoundations.Flag.ind X) := neutral_iff.2 fun t => by
  rw [GaussianFoundations.Flag.ind_apply]; split_ifs <;> simp [h]

theorem neutral_map_iff (h : IsEmb φ) : Neutral (GaussianFoundations.Flag.map y φ) ↔ Neutral y := by
  simp only [neutral_iff, GaussianFoundations.Flag.map_apply, ht_emb h]

theorem neutral_map (h : IsEmb φ) (n : Neutral y) : Neutral (GaussianFoundations.Flag.map y φ) := (neutral_map_iff h).2 n

theorem height_map_of_isEmb (h : IsEmb φ) (y : GaussianFoundations.Flag (W.Sub Unit)) : height (GaussianFoundations.Flag.map y φ) = height y := by
  simp only [height_eq, GaussianFoundations.Flag.map_apply, ht_emb h]

private theorem J_sub_le_of (v : ℕ × G) (k : X ≤ Y) (le : Y ≤ N) (n : J v (GaussianFoundations.Flag.ind N) m ≤ GaussianFoundations.Flag.pair (GaussianFoundations.Flag.ind N) m)
    (h : ∀ t, N ⊓ m t ≤ m' t) : J v (GaussianFoundations.Flag.ind Y) m - J v (GaussianFoundations.Flag.ind X) m ≤ J v (GaussianFoundations.Flag.ind Y) m' - J v (GaussianFoundations.Flag.ind X) m' := by
  have e : GaussianFoundations.Flag.pair (GaussianFoundations.Flag.ind N) (m ⊓ m') = GaussianFoundations.Flag.pair (GaussianFoundations.Flag.ind N) m := by
    simp only [(pair_layers N _).2, GaussianFoundations.Flag.inf_apply, ← inf_assoc, inf_eq_left.2 (h _)]
  have a := J_mono v (bot_le (a := X)) (inf_le_left (a := m) (b := m'))
  simp only [indic_bot, J_zero_left] at a
  linarith [J_mono v le (inf_le_left (a := m) (b := m')), J_mono v k (inf_le_right (a := m) (b := m')),
    pair_le_J v (GaussianFoundations.Flag.ind N) (m ⊓ m')]

theorem J_sub_le (v : ℕ × G) (k : X ≤ Y) (le : Y ≤ N) (n : extendedHeight N = 0) (nm : Neutral m) (h : ∀ t, N ⊓ m t ≤ m' t) :
    J v (GaussianFoundations.Flag.ind Y) m - J v (GaussianFoundations.Flag.ind X) m ≤ J v (GaussianFoundations.Flag.ind Y) m' - J v (GaussianFoundations.Flag.ind X) m' :=
  J_sub_le_of v k le (J_neutral v (neutral_indic n) nm).le h

theorem le_J_sub (v : ℕ × G) (k : X ≤ Y) (h : Y ≤ m a) : a * (GaussianFoundations.rk Y - GaussianFoundations.rk X) ≤ J v (GaussianFoundations.Flag.ind Y) m - J v (GaussianFoundations.Flag.ind X) m := by
  simpa [mul_sub] using J_sub_le_of (m := GaussianFoundations.Flag.const a) (m' := m) v k le_rfl (by simp [GaussianFoundations.Flag.pair_const_right]) fun t => by
    rw [GaussianFoundations.Flag.const_apply]; split_ifs with n
    · exact inf_le_left.trans (h.trans (GaussianFoundations.Flag.antitone m n))
    · simp

def dg (C : ℕ × G → GaussianFoundations.Flag (W.Sub Unit)) (X : W.Sub Unit) : ℝ := deg C (GaussianFoundations.Flag.ind X)

theorem dg_eq_loc_sub_eht (C : ℕ × G → GaussianFoundations.Flag (W.Sub Unit)) (X : W.Sub Unit) : dg C X = loc C (GaussianFoundations.Flag.ind X) - (extendedHeight X).toReal := by rw [dg, deg, height_indic]

@[simp] theorem degree_bot₂ (C : ℕ × G → GaussianFoundations.Flag (W.Sub Unit)) : dg C ⊥ = 0 := by simp [dg]

theorem degree_top_eq_mass_mean (C : ℕ × G → GaussianFoundations.Flag (W.Sub Unit)) : dg C ⊤ = mass fun v => GaussianFoundations.Flag.mean (C v) := by simp [dg_eq_loc_sub_eht, loc]

theorem dg_le_pair_av (h : IsMarking K.Split C) (k : extendedHeight X ≠ ∞) : dg C X ≤ GaussianFoundations.Flag.pair (GaussianFoundations.Flag.ind X) (av C) := deg_le h (by rwa [height_indic])

theorem dg_av_apply (h : IsMarking K.Split C) (t : ℝ) : dg C ((av C) t) = GaussianFoundations.Flag.pair (GaussianFoundations.Flag.ind ((av C) t)) (av C) := (deg_step t h).2

theorem degree_supermodular (h : IsMarking K.Split C) (a : extendedHeight X ≠ ∞) (b : extendedHeight Y ≠ ∞) : dg C X + dg C Y ≤ dg C (X ⊓ Y) + dg C (X ⊔ Y) := by
  obtain ⟨S, z⟩ := h.supp
  simpa [dg] using deg_lies h z a b (.zero S Y X)

theorem degree_map_embedding (h : IsEmb φ) (C : ℕ × G → GaussianFoundations.Flag (W.Sub Unit)) (X : W.Sub Unit) : dg (fun v => GaussianFoundations.Flag.map (C v) φ) (φ X) = dg C X := by
  simp only [dg_eq_loc_sub_eht, loc, ← GaussianFoundations.Flag.map_ind φ, J_emb _ _ _ h, ht_emb h]

theorem _root_.FiniteCoverTheory.DivisibilityMarkings.Av.IsMarking.push (k : IsMarking K.Split C) (h : IsEmb φ) : IsMarking K.Split fun v => GaussianFoundations.Flag.map (C v) φ :=
  k.map (GaussianFoundations.Flag.map · φ) (GaussianFoundations.Flag.map_zero φ)

theorem _root_.FiniteCoverTheory.DivisibilityMarkings.Av.IsMarking.prod (k : IsMarking K.Split C) (k' : IsMarking K.Split C') (h : IsProd φ ψ) :
    IsMarking K.Split fun v => (GaussianFoundations.Flag.map (C v) φ + GaussianFoundations.Flag.map (C' v) ψ) := (k.push h.left).map₂ (k'.push h.right) (@HAdd.hAdd (GaussianFoundations.Flag _) _ _ instHAdd)

variable [Finite G]

theorem above_average_le_degree_sub (h : IsMarking K.Split C) (k : extendedHeight X ≠ ∞) : above X (av C) ≤ dg C ⊤ - dg C X := by
  rw [above, mean_av h, degree_top_eq_mass_mean]; linarith [dg_le_pair_av h k]

theorem av_map_of_isEmb (h : IsEmb φ) (k : IsMarking K.Split C) : av (fun v => GaussianFoundations.Flag.map (C v) φ) = GaussianFoundations.Flag.map (av C) φ := by
  obtain ⟨χ, p⟩ : ∃ χ, IsProd (GaussianFoundations.Flag.Map.comp left φ) χ := ⟨_, isProd.comp_left h⟩
  have e {φ χ} (p : IsProd φ χ) {C : ℕ × G → GaussianFoundations.Flag (W.Sub Unit)} (k : IsMarking K.Split C) : av (fun v => GaussianFoundations.Flag.map (C v) φ) = GaussianFoundations.Flag.map (av C) φ := by
    simpa using averageProd p k .zero
  refine left_embed.map_inj.1 ?_
  simpa only [← GaussianFoundations.Flag.map_map, e isProd (k.push h)] using e p k

theorem degree_cylinder_eq (h : IsProd φ ψ) (k : IsMarking K.Split C) (k' : IsMarking K.Split C') (le : lo ≤ hi) {Z : W.Sub Unit} (a : extendedHeight lo ≠ ∞)
    (b : extendedHeight hi ≠ ∞) (c : extendedHeight Z ≠ ∞) : dg (fun v => (GaussianFoundations.Flag.map (C v) φ + GaussianFoundations.Flag.map (C' v) ψ)) (φ lo ⊔ φ hi ⊓ ψ Z) =
      (1 - GaussianFoundations.rk Z) * dg C lo + GaussianFoundations.rk Z * dg C hi + GaussianFoundations.rk lo * dg C' ⊤ + (GaussianFoundations.rk hi - GaussianFoundations.rk lo) * dg C' Z := by
  have s₁ := (k.supp_J (GaussianFoundations.Flag.ind lo)).map fun _ x => (1 - GaussianFoundations.rk Z) * x
  have s₂ := (k.supp_J (GaussianFoundations.Flag.ind hi)).map fun _ x => GaussianFoundations.rk Z * x
  have s₃ := (k'.map fun x => GaussianFoundations.rk lo * GaussianFoundations.Flag.mean x).toSupp
  have s₄ := (k'.supp_J (GaussianFoundations.Flag.ind Z)).map fun _ x => (GaussianFoundations.rk hi - GaussianFoundations.rk lo) * x
  have s := s₁.map₂ s₂ fun _ x y => x + y
  rw [degree_top_eq_mass_mean]
  simp only [dg_eq_loc_sub_eht, loc, J_cylinder _ _ _ _ h le, eht_sup_inf_eq h le a b c]
  rw [mass_add (s.map₂ s₃ fun _ x y => x + y) s₄, mass_add s s₃, mass_add s₁ s₂,
    ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_add (by finiteness) (by finiteness)]
  simp only [mass_const_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (GaussianFoundations.rk_nonneg Z),
    ENNReal.toReal_ofReal (sub_nonneg.2 (len_le_one Z)), ENNReal.toReal_ofReal (sub_nonneg.2 (len_le_len le))]
  ring

theorem turn_prod [Group G] (h : IsProd φ ψ) (C : ℕ × G → GaussianFoundations.Flag (W.Sub Unit)) (C' : ℕ × G → GaussianFoundations.Flag (W.Sub Unit)) (s : ℝ) (σ : G) :
    turn (fun v => (GaussianFoundations.Flag.map (C v) φ + GaussianFoundations.Flag.map (C' v) ψ)) s σ =
      fun v => (GaussianFoundations.Flag.map (turn C s σ v) φ + GaussianFoundations.Flag.map (turn C' s σ v) ψ) :=
  funext fun v => by simp only [turn, flag_smul_add, GaussianFoundations.Flag.map_smul]

theorem le_av_apply (h : IsMarking K.Split C) (n : extendedHeight Y ≠ ∞)
    (k : ∀ X ≤ Y, extendedHeight X ≠ ∞ → a * (GaussianFoundations.rk Y - GaussianFoundations.rk X) ≤ dg C Y - dg C X) : Y ≤ (av C) a := by
  refine le_step_of_forall_lt fun t lt => FiniteCoverTheory.Flags.le_of_exc_nonpos ?_
  have f := (deg_step t h).1
  have b := k _ inf_le_left (ht_inf_ne n f)
  have c := pair_sub_le (le_refl ((av C) t)) (le_sup_right (a := Y))
  rw [← GaussianFoundations.excess_eq_rank_sub_rank_inf₂] at b
  rw [← FiniteCoverTheory.Flags.excess_eq_rank_sup_sub] at c
  nlinarith [degree_supermodular h n f, dg_le_pair_av h (ht_sup_ne n f), dg_av_apply h t]

end FiniteCoverTheory.DivisibilityMarkings.Av.NeutralBundleDegrees
