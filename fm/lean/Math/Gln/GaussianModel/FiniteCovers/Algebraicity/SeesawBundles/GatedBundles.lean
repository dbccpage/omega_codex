import Gln.GaussianModel.FiniteCovers.Algebraicity.SeesawBundles.SubquotientGain
open scoped FiniteCoverTheory.Flags

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace FiniteCoverTheory.DivisibilityMarkings.Av.BestSubbundle
open GaussianFoundations (Lin World Sheaves Places PrimeDivisors)
open GaussianFoundations.Flag (extendedHeight)
open Host FiniteCoverTheory.Flags MeasureTheory Filter Topology NeutralBundleDegrees
open scoped ENNReal
variable {W : Lin} [World W] [Sheaves W] [Places W] {𝒟 : PrimeDivisors W Nat.Primes} {G : Type} {K : Cells 𝒟 G} [inst : Terms W K] [Nonempty G] [Finite G]
  {Φ : GaussianFoundations.Flag.Map (W.Sub Unit) (W.Sub Unit)} {Ψ : GaussianFoundations.Flag.Map (W.Sub Unit) (W.Sub Unit)} {c : GaussianFoundations.Flag (W.Sub Unit)} {L : ℕ × G → GaussianFoundations.Flag (W.Sub Unit)} {E : ℕ × G → GaussianFoundations.Flag (W.Sub Unit)} {lo hi Y : W.Sub Unit}

def Within (E : ℕ × G → GaussianFoundations.Flag (W.Sub Unit)) (m : GaussianFoundations.Flag (W.Sub Unit)) (a b : W.Sub Unit) : Prop :=
  ∀ X x, a ≤ X → X ≤ b → extendedHeight X ≠ ∞ → subbundleObjective E x X ≤ (GaussianFoundations.rk b - GaussianFoundations.rk a) * GaussianFoundations.Flag.excess m 0 x - x * GaussianFoundations.rk a

structure Graded (Φ : GaussianFoundations.Flag.Map (W.Sub Unit) (W.Sub Unit)) (Ψ : GaussianFoundations.Flag.Map (W.Sub Unit) (W.Sub Unit)) (c : GaussianFoundations.Flag (W.Sub Unit)) (L : ℕ × G → GaussianFoundations.Flag (W.Sub Unit)) (E : ℕ × G → GaussianFoundations.Flag (W.Sub Unit)) : Prop where
  isProd : IsProd Φ Ψ
  marking_L : IsMarking K.Split L
  marking : IsMarking K.Split E
  neutral (v) : Neutral (E v)
  neutral_c : Neutral c
  len_L (v) : GaussianFoundations.Flag.mean (L v) = 0
  graded (v) : (GaussianFoundations.Flag.map c Φ + E v) = (GaussianFoundations.Flag.map c Φ + GaussianFoundations.Flag.map (L v) Ψ)

theorem dg_add_mass_le {M M' : ℕ × G → GaussianFoundations.Flag (W.Sub Unit)} {b : ℕ × G → ℝ} {X : W.Sub Unit} (h : IsMarking K.Split M) (h' : IsMarking K.Split M')
    (s : Supp b) (le : ∀ v, J v (GaussianFoundations.Flag.ind X) (M v) + b v ≤ J v (GaussianFoundations.Flag.ind X) (M' v)) : dg M X + mass b ≤ dg M' X := by
  have := mass_le_mass ((h.supp_J (GaussianFoundations.Flag.ind X)).map₂ s fun _ a b => a + b) (h'.supp_J _) le
  rw [mass_add (h.supp_J _) s] at this
  simp only [dg_eq_loc_sub_eht, loc]
  linarith

theorem Graded.mean_av_eq_zero_of_graded (h : Graded Φ Ψ c L E) : GaussianFoundations.Flag.mean (av L) = 0 := by simp [Av.mean_av h.marking_L, h.len_L]

theorem Graded.within (h : Graded Φ Ψ c L E) (lo hi : W.Sub Unit) : Within E (av L) (Φ lo) (Φ hi) := fun X x p q f => by
  have e := h.isProd.left.embed
  have e' := h.isProd.right.embed
  obtain ⟨S, z⟩ := (h.marking.map₂ h.marking_L Prod.mk rfl).supp
  have b := isMarking_over_one (G := G) (Split := K.Split) S
  have m := (b.map (@HSMul.hSMul ℝ (GaussianFoundations.Flag _) _ instHSMul · c)).prod h.marking_L h.isProd
  have a := (dg_add_mass_le (X := X) h.marking m (b.map (· * GaussianFoundations.Flag.pair (GaussianFoundations.Flag.ind X) (GaussianFoundations.Flag.map c Φ))).toSupp fun v => by
    split_ifs with n
    · simpa [← h.graded, add_comm (E v)] using J_add_pair_le v (GaussianFoundations.Flag.ind X) (h.neutral v) (neutral_map h.isProd.left h.neutral_c)
    · simp [Prod.mk_eq_zero.1 (z v n), GaussianFoundations.Flag.map_zero _, GaussianFoundations.Flag.map_zero _]).trans (dg_le_pair_av m f)
  rw [averageProd h.isProd (b.map (@HSMul.hSMul ℝ (GaussianFoundations.Flag _) _ instHSMul · c)) h.marking_L, av_smul_of_neutral b (fun _ => by positivity) h.neutral_c, mass_mul_const,
    ← GaussianFoundations.Flag.pair_smul_right _ _ (mass_nonneg fun _ => by positivity), ← GaussianFoundations.Flag.map_smul c Φ] at a
  generalize ((_ : ℝ) • c) = c at a
  have mono {X Y : W.Sub Unit} {m m' : GaussianFoundations.Flag (W.Sub Unit)} (p : X ≤ Y) (q : m ≤ m') :=
    J_mono (0, Classical.arbitrary G) p (add_le_add (le_refl (GaussianFoundations.Flag.map c Φ)) ((e'.map_le).2 q))
  have val (Y : W.Sub Unit) (m : GaussianFoundations.Flag (W.Sub Unit)) := pair_cylinder_expansion h.isProd (le_refl Y) ⊥ c m
  have u := mono q (le_sup_right (a := av L) (b := GaussianFoundations.Flag.const x))
  have d := mono p (le_sup_left (a := av L) (b := GaussianFoundations.Flag.const x))
  simp only [sup_inf_self] at val
  simp only [J_generic (v := (0, Classical.arbitrary G)) _ _ Nat.not_prime_zero, val, h.mean_av_eq_zero_of_graded, GaussianFoundations.Flag.mean_const, rate_one] at u d
  rw [← shift_origin, GaussianFoundations.Flag.map_shift, GaussianFoundations.Flag.map_zero _, GaussianFoundations.Flag.add_shift, FiniteCoverTheory.Flags.coneAdd_zero₂, GaussianFoundations.Flag.pair_shift_right (GaussianFoundations.Flag.ind X), len_indic] at u
  rw [← shift_origin] at d
  rw [subbundleObjective, FiniteCoverTheory.Flags.excess_eq_shift, gap_eq_sup, e.rk_eq, e.rk_eq, GaussianFoundations.Flag.mean_shift, rate_one, GaussianFoundations.Flag.mean_zero]
  linarith
where isMarking_over_one {G : Type} {Split} (S : Finset ℕ) : IsMarking Split fun v : ℕ × G => if v.1 ∈ S then (1 : ℝ) else 0 :=
  ⟨⟨S, fun _ h => ite_eq_right h⟩, fun _ _ _ _ => rfl⟩

variable (K) in
structure Gates extends Window W where
  c : GaussianFoundations.Flag (W.Sub Unit)
  L : ℕ × G → GaussianFoundations.Flag (W.Sub Unit)
  E : ℕ × G → GaussianFoundations.Flag (W.Sub Unit)
  is : Graded Φ Ψ c L E
  gate : ℕ × G → GaussianFoundations.Flag.Map (W.Sub Unit) (W.Sub Unit)
  isEmb (v) : IsEmb (gate v)
  map_gate_L_eq (v) : GaussianFoundations.Flag.map (GaussianFoundations.Flag.map (L v) Ψ) (gate v) = E v
  mapGateEqSelf (v) : GaussianFoundations.Flag.map (GaussianFoundations.Flag.map c Φ) (gate v) = GaussianFoundations.Flag.map c Φ

namespace Gates
variable (g : Gates K) {N : ℕ × G → GaussianFoundations.Flag (W.Sub Unit)}

def fixed : CompleteSublattice (W.Sub Unit) := ofClosed {Y | ∀ v, g.gate v (g.Φ Y) = g.Φ Y}
  (fun v => by rw [g.Φ.bot, (g.gate v).bot]) (fun v => by rw [g.Φ.top, (g.gate v).top])
  (fun _ _ a b v => by rw [g.emb.sup, (g.isEmb v).embed.sup, a, b]) (fun _ _ a b v => by rw [g.emb.inf, (g.isEmb v).embed.inf, a, b]) <| by
    rw [Set.ofPred_forall]
    exact isClosed_iInter fun v => isClosed_eq ((g.gate v).continuous.comp g.Φ.continuous) g.Φ.continuous

def star (N : ℕ × G → GaussianFoundations.Flag (W.Sub Unit)) (v : ℕ × G) : GaussianFoundations.Flag (W.Sub Unit) := (GaussianFoundations.Flag.map (N v) g.Φ + g.E v)

structure Marks (N : ℕ × G → GaussianFoundations.Flag (W.Sub Unit)) : Prop extends IsMarking K.Split N where
  neutral (v) : Neutral (N v)
  fixed (v) : GaussianFoundations.Flag.map (GaussianFoundations.Flag.map (N v) g.Φ) (g.gate v) = GaussianFoundations.Flag.map (N v) g.Φ

structure Splits (N : ℕ × G → GaussianFoundations.Flag (W.Sub Unit)) (Y : W.Sub Unit) : Prop where
  fin : extendedHeight Y ≠ ∞
  mem : Y ∈ g.fixed
  le (v) : J v (GaussianFoundations.Flag.ind Y) (N v + g.c) ≤ J v (GaussianFoundations.Flag.ind Y) (N v) + GaussianFoundations.Flag.pair (GaussianFoundations.Flag.ind Y) g.c

@[simp] theorem star_zero : g.star (fun _ => 0) = g.E := funext fun v => by simp [star, GaussianFoundations.Flag.map_zero _]

theorem marks_zero : g.Marks fun _ => 0 :=
  ⟨.zero, fun _ => neutral_zero, fun v => by simp [GaussianFoundations.Flag.map_zero _, GaussianFoundations.Flag.map_zero _]⟩

namespace Marks
variable {g} (h : g.Marks N)
include h

theorem marking : IsMarking K.Split (g.star N) := (h.push g.prod.left).map₂ g.is.marking (@HAdd.hAdd (GaussianFoundations.Flag _) _ _ instHAdd)

theorem star_eq (v) : GaussianFoundations.Flag.map (GaussianFoundations.Flag.map (N v) g.Φ + GaussianFoundations.Flag.map (g.L v) g.Ψ) (g.gate v) = g.star N v := by
  rw [(g.isEmb v).embed.map_add, h.fixed, g.map_gate_L_eq, star]

theorem dg_star_eq (m : Y ∈ g.fixed) : dg (g.star N) (g.Φ Y) = dg N Y := by
  simp only [NeutralBundleDegrees.dg_eq_loc_sub_eht, loc, ht_emb g.prod.left]
  congr 2; ext v
  rw [← h.star_eq, ← m v, ← GaussianFoundations.Flag.map_ind (g.gate v), J_emb _ _ _ (g.isEmb v)]
  simpa [g.is.len_L] using J_cylinder v ⊥ (N v) (g.L v) g.prod (le_refl Y)

theorem star_add_map_c (v) : (g.star N v + GaussianFoundations.Flag.map g.c g.Φ) = (GaussianFoundations.Flag.map (N v + g.c) g.Φ + GaussianFoundations.Flag.map (g.L v) g.Ψ) := by
  have a := (indep g.prod).map_add_map_add_map_add_map (N v) g.c (g.L v) 0
  have b := (indep g.prod).map_add_map_add_map_add_map (N v) g.c 0 (g.L v)
  simp only [GaussianFoundations.Flag.map_zero _, FiniteCoverTheory.Flags.coneAdd_zero₂, FiniteCoverTheory.Flags.flag_zero_add] at a b
  have := congrArg (GaussianFoundations.Flag.map · (g.gate v)) (a.trans b.symm)
  simp only [(g.isEmb v).embed.map_add, h.fixed, g.map_gate_L_eq, g.mapGateEqSelf, g.is.graded] at this
  exact this.trans b

theorem degree_cylinder_le (a : g.Splits N lo) (b : g.Splits N hi) (le : lo ≤ hi) {Z : W.Sub Unit} (f : extendedHeight Z ≠ ∞) :
    dg (g.star N) (g.subquotientTensor lo hi Z) ≤ (1 - GaussianFoundations.rk Z) * dg N lo + GaussianFoundations.rk Z * dg N hi + (GaussianFoundations.rk hi - GaussianFoundations.rk lo) * GaussianFoundations.Flag.pair (GaussianFoundations.Flag.ind Z) (av g.L) := by
  have := dg_add_mass_le (X := g.subquotientTensor lo hi Z) h.marking (h.prod g.is.marking_L g.prod) (b := fun _ => 0) ⟨∅, fun _ _ => rfl⟩ fun v => by
    have j := J_add_pair_le v (GaussianFoundations.Flag.ind (g.subquotientTensor lo hi Z)) (m := g.star N v) (neutral_flag_add (neutral_map g.prod.left (h.neutral v)) (g.is.neutral v))
      (neutral_map g.prod.left g.is.neutral_c)
    have p := pair_cylinder_expansion g.prod le Z g.c 0
    simp only [GaussianFoundations.Flag.map_zero _, FiniteCoverTheory.Flags.coneAdd_zero₂, GaussianFoundations.Flag.mean_zero, GaussianFoundations.Flag.pair_zero_right] at p
    simp only [h.star_add_map_c, Window.subquotientTensor, J_cylinder _ _ _ _ g.prod le, p] at j ⊢
    linarith [mul_le_mul_of_nonneg_left (a.le v) (sub_nonneg.2 (len_le_one Z)), mul_le_mul_of_nonneg_left (b.le v) (GaussianFoundations.rk_nonneg Z)]
  rw [Window.subquotientTensor, degree_cylinder_eq g.prod h.toIsMarking g.is.marking_L le a.fin b.fin f, degree_top_eq_mass_mean] at this
  simp only [g.is.len_L, mass_zero] at this
  rw [Window.subquotientTensor]
  linarith [mul_le_mul_of_nonneg_left (dg_le_pair_av g.is.marking_L f) (sub_nonneg.2 (len_le_len le))]

theorem gain_le {θ : ℕ × G → ℝ} (s : Supp θ) (n : Nest lo hi) (z : extendedHeight hi = 0) (obeys : ∀ v, hi ≤ (N v) (θ v)) :
    g.gain (g.star N) (mass θ) lo hi ≤ g.gain g.E 0 lo hi := g.gain_marks h.marking g.is.marking n fun X Y p q => by
  have d {M : ℕ × G → GaussianFoundations.Flag (W.Sub Unit)} (m : IsMarking K.Split M) := (m.supp_J (GaussianFoundations.Flag.ind Y)).map₂ (m.supp_J (GaussianFoundations.Flag.ind X)) fun _ a b => a - b
  have s' := s.map fun _ a => a * (GaussianFoundations.rk Y - GaussianFoundations.rk X)
  have := mass_le_mass ((d g.is.marking).map₂ s' fun _ a b => a + b) (d h.marking) fun v => by
    have := J_sub_le (m' := g.star N v) v p q ((ht_emb g.prod.left _).trans z) (neutral_shift (θ v) (g.is.neutral v)) fun t => by
      simpa [star] using
        (inf_le_inf_right _ ((g.Φ.mono (obeys v)).trans (GaussianFoundations.Flag.map_apply (N v) g.Φ _).ge)).trans (inf_apply_le_add_apply _ (g.E v) _ (t - θ v))
    simp only [J_shift_right, len_indic] at this
    linarith
  rw [mass_add (d g.is.marking) s', mass_mul_const, mass_sub (g.is.marking.supp_J _) (g.is.marking.supp_J _),
    mass_sub (h.marking.supp_J _) (h.marking.supp_J _)] at this
  simp only [NeutralBundleDegrees.dg_eq_loc_sub_eht, loc]
  linarith

theorem sum_rise_le {V : ℕ → W.Sub Unit} (anti : Antitone V) (top : V 0 = ⊤) (sp : ∀ j, g.Splits N (V j)) {Z : W.Sub Unit} (f : extendedHeight Z ≠ ∞) (n : ℕ) :
    ∑ j ∈ .range n, g.rise (g.star N) (V (j + 1)) (V j) Z ≤ (1 - GaussianFoundations.rk Z) * dg N (V n) + GaussianFoundations.rk Z * dg N ⊤ +
      (1 - GaussianFoundations.rk (V n)) * GaussianFoundations.Flag.pair (GaussianFoundations.Flag.ind Z) (av g.L) - dg (g.star N) (g.subquotientTensor (V n) ⊤ Z) := by
  induction n with
  | zero => simp [top, -GaussianFoundations.Flag.Map.top, h.dg_star_eq g.fixed.top_mem]; linarith
  | succ n ih =>
    rw [Finset.sum_range_succ, Window.rise, h.dg_star_eq (sp n).mem]
    linarith [h.degree_cylinder_le (sp (n + 1)) (sp n) (anti n.le_succ) f]

end Marks

end Gates
end FiniteCoverTheory.DivisibilityMarkings.Av.BestSubbundle
