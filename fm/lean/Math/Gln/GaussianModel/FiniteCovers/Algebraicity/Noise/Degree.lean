import Gln.GaussianModel.FiniteCovers.Algebraicity.Noise.Height
open scoped FiniteCoverTheory.Flags

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
open FiniteCoverTheory.Shtuka₂ FiniteCoverTheory.Flags Filter

namespace FiniteCoverTheory.DivisibilityMarkings
open Av Fibre
variable {I : Index} {G : Type} {W : Ground G} {Ω Ω' : Space I} {A B : FinAb I}

structure Weights (W : Ground G) (I : Index) where
  val : I → ℕ × G → ℝ
  nonneg (i v) : 0 ≤ val i v
  isMarking (i) : IsMarking W.Split (val i)
  tame : I.Tame fun i => mass (val i)

def Weights.total (Δ : Weights W I) : I.K := I.st fun i => mass (Δ.val i)

namespace Heights
variable {f g ξ : I → ℝ}

theorem div_root_sq (a : ℝ) (i : I) : (a / √(I.U i)) ^ 2 = a ^ 2 / I.U i := by rw [div_pow, Real.sq_sqrt (I.U_pos i).le]

theorem tiny_root : (I.Tiny fun i => f i ^ 2 / I.U i) ↔ I.Tiny fun i => f i / √(I.U i) := by
  simp only [← div_root_sq]
  exact ⟨.of_sq, fun h => by simpa only [sq] using h.mul_tame h.tame⟩

theorem tame_root : (I.Tame fun i => f i ^ 2 / I.U i) ↔ I.Tame fun i => f i / √(I.U i) := by
  simp only [← div_root_sq]
  exact ⟨fun h => h.sqrt.of_le (.of_forall fun _ => (Real.sqrt_sq_eq_abs _).ge), (·.pow 2)⟩

theorem root_mul (a b : ℝ) (i : I) : a / √(I.U i) * (b / √(I.U i)) = a * b / I.U i := by
  rw [div_mul_div_comm, Real.mul_self_sqrt (I.U_pos i).le]

theorem tiny_mul (h : I.Tiny fun i => f i ^ 2 / I.U i) (k : I.Tame fun i => g i ^ 2 / I.U i) :
    I.Tiny fun i => f i * g i / I.U i := by simpa only [root_mul] using (tiny_root.1 h).mul_tame (tame_root.1 k)

theorem tame_mul (h : I.Tame fun i => f i ^ 2 / I.U i) (k : I.Tame fun i => g i ^ 2 / I.U i) :
    I.Tame fun i => f i * g i / I.U i := by simpa only [root_mul] using (tame_root.1 h).mul (tame_root.1 k)

theorem abs_root_le {a b c : ℝ} (h : |a| ≤ b + c) (i : I) : |a / √(I.U i)| ≤ b / √(I.U i) + c / √(I.U i) := by
  rw [abs_div, abs_of_nonneg (Real.sqrt_nonneg _), ← add_div]; gcongr

theorem abs_div_unit {a b : ℝ} {i} (h : |a| ≤ Real.exp (ξ i) * b) : |a / (Real.exp (ξ i) * I.U i)| ≤ b / I.U i := by
  rw [abs_div, abs_of_pos (unit_pos ξ i), ← mul_div_mul_left b _ (Real.exp_ne_zero (ξ i))]
  exact div_le_div_of_nonneg_right h (unit_pos ξ i).le

structure IsTame (Ω : Space I) (C : ∀ i, ℕ × G → W.Flag (Ω i)) : Prop where
  isMarking (i) : IsMarking W.Split (C i)
  size : I.Tame fun i => (mass fun v => ‖C i v‖) ^ 2 / I.U i

def Maps (f : A.Hom B) (C : ∀ i, ℕ × G → W.Flag (A i)) (C' : ∀ i, ℕ × G → W.Flag (B i)) : Prop :=
  I.Tiny fun i => (mass fun v => W.sheared (f i) (C i v) (C' i v)) ^ 2 / I.U i

variable [Group G] [Finite G] {C D : ∀ i, ℕ × G → W.Flag (Ω i)} {C' : ∀ i, ℕ × G → W.Flag (Ω' i)}

theorem IsTame.map₂ {Γ : Space I} (h : IsTame Ω C) (k : IsTame Ω' C') (F : ∀ i, W.Flag (Ω i) → W.Flag (Ω' i) → W.Flag (Γ i))
    (le : ∀ i y z, ‖F i y z‖ ≤ ‖(y : GaussianFoundations.Flag _)‖ + ‖(z : GaussianFoundations.Flag _)‖) :
    IsTame Γ fun i v => F i (C i v) (C' i v) := by
  refine ⟨fun i => (h.1 i).map₂ (k.1 i) (F i) (GaussianFoundations.Flag.norm_eq_zero.1 (le_antisymm (by simpa using le i 0 0) (GaussianFoundations.Flag.norm_nonneg _))),
    tame_root.2 (((tame_root.1 h.2).add (tame_root.1 k.2)).of_le (.of_forall fun i => abs_root_le ?_ i))⟩
  have a := ((h.1 i).map (@norm (GaussianFoundations.Flag _) _)).toSupp
  have b := ((k.1 i).map (@norm (GaussianFoundations.Flag _) _)).toSupp
  rw [← mass_add a b]
  exact abs_mass_le (a.map₂ b fun _ => (· + ·)) fun v => (abs_of_nonneg (GaussianFoundations.Flag.norm_nonneg _)).trans_le (le ..)

protected theorem IsTame.isTame_add (h : IsTame Ω C) (k : IsTame Ω D) : IsTame Ω fun i v => (C i v + D i v) :=
  h.map₂ k (fun _ => (@HAdd.hAdd (GaussianFoundations.Flag _) _ _ instHAdd)) fun _ _ _ => GaussianFoundations.Flag.norm_add_le ..

theorem IsTame.oplus (h : IsTame Ω C) (k : IsTame Ω' C') : IsTame (Ω.prod Ω') fun i v => W.oplus (C i v) (C' i v) :=
  h.map₂ (Γ := Ω.prod Ω') k (fun _ => W.oplus) fun _ y z => by simpa [dist_origin] using W.dist_oplus_le y 0 z 0

theorem IsTame.move (h : IsTame Ω C) (e : ∀ i, Ω i ≃ Ω' i) : IsTame Ω' fun i v => W.move (e i) (C i v) :=
  ⟨fun i => (h.1 i).map (W.move (e i)), by simpa using h.2⟩

theorem Maps.add {f : A.Hom B} {C D : ∀ i, ℕ × G → W.Flag (A i)} {C' D'} (h : Maps f C C') (k : Maps f D D')
    (c : IsTame A.toSpace C) (d : IsTame A.toSpace D) (c' : IsTame B.toSpace C') (d' : IsTame B.toSpace D') :
    Maps f (fun i v => (C i v + D i v)) fun i v => (C' i v + D' i v : GaussianFoundations.Flag _) := by
  refine tiny_root.2 (((tiny_root.1 h).add (tiny_root.1 k)).of_le (.of_forall fun i => abs_root_le ?_ i))
  have a := ((c.1 i).map₂ (c'.1 i) (W.sheared (f i)) (by simp [System.sheared])).toSupp
  have b := ((d.1 i).map₂ (d'.1 i) (W.sheared (f i)) (by simp [System.sheared])).toSupp
  rw [← mass_add a b]
  exact abs_mass_le (a.map₂ b fun _ => (· + ·)) fun v =>
    (abs_of_nonneg (W.sheared_nonneg ..)).trans_le (W.sheared_add_add_le _ _ _ _ _ W.exact)

theorem Maps.mor {f : A.Hom B} {C : ∀ i, ℕ × G → W.Flag (A i)} {C'} (h : Maps f C C') (c : IsTame A.toSpace C)
    (c' : IsTame B.toSpace C')    {Y : (W.generic I).Flag A} {Z : (W.generic I).Flag B} (s : Y.RepresentsFlag fun i => translateAverage (C i) (Real.exp (ξ i)) 1)
    (s' : Z.RepresentsFlag fun i => translateAverage (C' i) (Real.exp (ξ i)) 1) : Flag.Mor (fun i => f i) Y Z := by
  refine (s.mor_iff s').2 (Index.Tiny.of_le h (.of_forall fun i => ?_))
  have := I.U_pos i
  have m := (c.1 i).map₂ (c'.1 i) W.oplus
  have k := dist_translateAverage_le (m.map (W.move (gate (f i)))) m (Real.exp_pos (ξ i)) 1
  rw [W.translateAverage_move _ m, W.translateAverage_oplus (c.1 i) (c'.1 i)] at k
  rw [abs_of_nonneg (by positivity)]
  exact div_le_div_of_nonneg_right (pow_le_pow_left₀ dist_nonneg k 2) this.le

end Heights

open Heights

namespace Fibre.Flag

protected def loc (Y : (W.generic I).Flag Ω) (ξ : I → ℝ) (C : ∀ i, ℕ × G → W.Flag (Ω i)) : I.K :=
  I.st fun i => loc (fun v => ((Real.exp (ξ i) : ℝ) • C i v)) (Y.out i) / (Real.exp (ξ i) * I.U i)

variable [Group G] [Finite G] {C D : ∀ i, ℕ × G → W.Flag (Ω i)} {C' : ∀ i, ℕ × G → W.Flag (Ω' i)} {ξ : I → ℝ}
  {Y Z : (W.generic I).Flag Ω} {Y' : (W.generic I).Flag Ω'} {y : ∀ i, W.Flag (Ω i)} {a b H H' : I.K}

protected theorem RepresentsFlag.loc (s : Y.RepresentsFlag y) (h : IsTame Ω C) (ξ : I → ℝ) :
    I.IsTameRepresentative (fun i => loc (fun v => ((Real.exp (ξ i) : ℝ) • C i v)) (y i) / (Real.exp (ξ i) * I.U i)) (Y.loc ξ C) := by
  have k (i) (y z : W.Flag (Ω i)) := abs_loc_sub_right ((h.1 i).map (@HSMul.hSMul ℝ (GaussianFoundations.Flag _) _ instHSMul (Real.exp (ξ i)))) y z
  simp only [GaussianFoundations.Flag.norm_smul _ (Real.exp_nonneg _), mass_const_mul, mul_left_comm _ (Real.exp _)] at k
  refine ((tame_mul Y.is_out.tame.size h.2).of_le (.of_forall fun i => abs_div_unit (ξ := ξ) ?_)).is.of_near (tiny_mul s.near h.2)
    (.of_forall fun i => ?_)
  · simpa [dist_origin] using k i (Y.out i) 0
  · rw [abs_sub_comm, ← sub_div]
    exact abs_div_unit (k i _ _)

theorem loc_congr (h : IsTame Ω C) (k : IsTame Ω D) (e : I.Tiny fun i => (mass fun v => dist (C i v) (D i v)) ^ 2 / I.U i) :
    Y.loc ξ C = Y.loc ξ D := by
  refine ((Y.is_out.loc k ξ).of_near (tiny_mul e Y.is_out.tame.size) (.of_forall fun i => ?_)).eq
  rw [← sub_div]
  refine abs_div_unit ((abs_loc_sub_left ((h.1 i).map (@HSMul.hSMul ℝ (GaussianFoundations.Flag _) _ instHSMul _)) ((k.1 i).map (@HSMul.hSMul ℝ (GaussianFoundations.Flag _) _ instHSMul _)) _).trans_eq ?_)
  simp only [dist_dil (Real.exp_nonneg _), mass_const_mul]
  ring

theorem loc_move (h : IsTame Ω C) (e : ∀ i, Ω i ≃ Ω' i) : (Y.move e).loc ξ (fun i v => W.move (e i) (C i v)) = Y.loc ξ C :=
  ((Y.is_out.move e).loc (h.move e) ξ).unique (Y.is_out.loc h ξ) <| .of_forall fun i => by
    simp only [← W.move_dil]
    exact congrArg (· / _) (W.loc_move ..)

theorem loc_oplus (h : IsTame Ω C) (k : IsTame Ω' C') :
    (Y.oplus Y').loc ξ (fun i v => W.oplus (C i v) (C' i v)) = Y.loc ξ C + Y'.loc ξ C' := by
  have z {Ω Ω' : Space I} {C : ∀ i, ℕ × G → W.Flag (Ω i)} (h : IsTame Ω C) (Y : (W.generic I).Flag Ω') :
      I.IsTameRepresentative (fun i => GaussianFoundations.Flag.mean (Y.out i) * GaussianFoundations.Flag.mean (av fun v => ((Real.exp (ξ i) : ℝ) • C i v)) / (Real.exp (ξ i) * I.U i)) 0 := by
    refine Index.is_zero_iff.2 ((tiny_mul (f := fun i => |GaussianFoundations.Flag.mean (Y.out i)|) (by simpa using Y.is_out.tame.len) h.2).of_le
      (.of_forall fun i => abs_div_unit ?_))
    rw [abs_mul, mul_left_comm]
    refine mul_le_mul_of_nonneg_left ((abs_len_le _).trans ?_) (abs_nonneg _)
    simpa [GaussianFoundations.Flag.norm_smul _ (Real.exp_nonneg _), mass_const_mul] using norm_av_le ((h.1 i).map (@HSMul.hSMul ℝ (GaussianFoundations.Flag _) _ instHSMul (Real.exp (ξ i))))
  refine (((Y.is_out.oplus Y'.is_out).loc (h.oplus k) ξ).unique
    ((((Y.is_out.loc h ξ).add (Y'.is_out.loc k ξ)).add (z k Y)).add (z h Y')) (.of_forall fun i => ?_)).trans (by simp)
  simp only [← add_div, W.dil_oplus]
  exact congrArg (· / _) (W.loc_oplus ((h.1 i).map (@HSMul.hSMul ℝ (GaussianFoundations.Flag _) _ instHSMul _)) ((k.1 i).map (@HSMul.hSMul ℝ (GaussianFoundations.Flag _) _ instHSMul _)) _ _)

theorem loc_smul (h : IsTame Ω C) (p : 0 ≤ a) : (a • Y).loc ξ C = a * Y.loc ξ C :=
  ((Y.is_out.smul a.is_out).loc h ξ).unique (a.is_out.mul (Y.is_out.loc h ξ)) <| (Index.K.out_nonneg p).mono fun i p => by
    rw [loc_dil _ _ p, mul_div_assoc]

theorem zero_loc (h : IsTame Ω C) : (0 : (W.generic I).Flag Ω).loc ξ C = 0 := by simpa using loc_smul (Y := 0) (ξ := ξ) h le_rfl

theorem FlagTrueHeightLE.add_loc (h : Y.FlagTrueHeightLE ξ H) (k : Z.FlagTrueHeightLE ξ H') (c : IsTame Ω C) :
    (Y + Z).FlagTrueHeightLE ξ (H + H' + (Y + Z).loc ξ C - Y.loc ξ C - Z.loc ξ C) := by
  obtain ⟨y, h, s, r, a⟩ := h
  obtain ⟨z, h', s', r', b⟩ := k
  refine ⟨_, _, s.add s', (((r.add r').add ((s.add s').loc c ξ)).sub (s.loc c ξ)).sub (s'.loc c ξ),
    (a.and b).mono fun i ⟨a, b⟩ => ⟨height_add_le₂_ne_top a.1 b.1, ?_⟩⟩
  have := deg_flag_add ((c.1 i).map (@HSMul.hSMul ℝ (GaussianFoundations.Flag _) _ instHSMul (Real.exp (ξ i)))) a.1 b.1
  simp only [deg] at this
  simp only [sub_mul, add_mul, div_mul_cancel₀ _ (unit_pos ξ i).ne']
  linarith [a.2, b.2]

theorem FlagTrueHeightLE.deg_le (h : Y.FlagTrueHeightLE ξ H) (c : IsTame Ω C) (t : Z.RepresentsFlag fun i => translateAverage (C i) (Real.exp (ξ i)) 1) :
    Y.loc ξ C - H ≤ Z.pair Y := by
  obtain ⟨y, h, s, r, a⟩ := h
  refine ((s.loc c ξ).sub r).le (t.pair s) (a.mono fun i a => ?_)
  have k := Av.deg_le ((c.1 i).turn (Real.exp (ξ i)) 1) a.1
  rw [← dil_translateAverage _ (Real.exp_pos _), GaussianFoundations.Flag.pair_smul_right _ _ (Real.exp_nonneg _), deg, turn_one, GaussianFoundations.Flag.pair_comm] at k
  rw [← mul_div_mul_left _ (I.U i) (Real.exp_ne_zero (ξ i)), sub_le_comm, ← sub_div, div_le_iff₀ (unit_pos ξ i)]
  linarith [a.2]

theorem RepresentsFlag.ht_of_translateAverage (t : Z.RepresentsFlag fun i => translateAverage (C i) (Real.exp (ξ i)) 1) (c : IsTame Ω C) : Z.FlagTrueHeightLE ξ (Z.loc ξ C - Z.pair Z) := by
  refine ⟨_, _, t, (t.loc c ξ).sub t.size, .of_forall fun i => ?_⟩
  have m := (c.1 i).turn (Real.exp (ξ i)) 1
  have p := inv_nonneg.2 (Real.exp_nonneg (ξ i))
  refine (HeightLE.dil ⟨heightAverageNeTop m, le_rfl⟩ p).mono (le_of_eq ?_)
  have := I.U_pos i
  rw [translateAverage, loc_dil _ _ p, GaussianFoundations.Flag.norm_smul _ p, mul_pow, ← deg_average m, deg, turn_one]
  field_simp
  ring

theorem FlagTrueHeightLE.parts {V : (W.generic I).Flag (Ω.prod Ω')} (h : V.FlagTrueHeightLE ξ H) (c : IsTame Ω C) (c' : IsTame Ω' C')
    (k : 0 ≤ ((W.generic I).one Ω b).loc ξ C + ((W.generic I).one Ω (-b)).loc ξ C)
    (e : V + ((W.generic I).one Ω b).oplus 0 + ((W.generic I).one Ω (-b)).oplus 0 = Y.oplus Y') :
    ∃ H₁ H₂, Y.FlagTrueHeightLE ξ H₁ ∧ Y'.FlagTrueHeightLE ξ H₂ ∧ V.loc ξ (fun i v => W.oplus (C i v) (C' i v)) + H₁ + H₂ ≤ Y.loc ξ C + Y'.loc ξ C' + H := by
  have n (b) := ((neutral_one (W := W) (Ω := Ω) b).oplus (neutral_zero (Ω := Ω'))).ht (ξ := ξ)
  have := (h.add_loc (n b) (c.oplus c')).add_loc (n (-b)) (c.oplus c')
  rw [e, loc_oplus c c', loc_oplus c c', loc_oplus c c', zero_loc c'] at this
  obtain ⟨H₁, H₂, p, q, le⟩ := this.of_oplus
  exact ⟨H₁, H₂, p, q, by linarith⟩

end Fibre.Flag

namespace Weights
variable [Group G] [Finite G] (Δ : Weights W I) {e : I → ℕ × G → ℝ} {ξ : I → ℝ} {C : ∀ i, ℕ × G → W.Flag (Ω i)}
  {Y Z m n : (W.generic I).Flag Ω} {Y' m' : (W.generic I).Flag Ω'} {y z : ∀ i, W.Flag (Ω i)}

theorem is_total : I.IsTameRepresentative (fun i => mass (Δ.val i)) Δ.total := Δ.tame.is

private theorem mass_aux (P : (I → ℝ) → Prop) (mono : ∀ {f g}, P f → (∀ᶠ i in I.𝒰, |g i| ≤ |f i|) → P g)
    (unif : ∀ e : I → ℕ × G → ℝ, (∀ v : I → ℕ × G, P fun i => e i (v i)) →
      ∃ t : I → ℝ, (P fun i => mass (Δ.val i) * t i) ∧ ∀ᶠ i in I.𝒰, ∀ v, |e i v| ≤ t i)
    (h : ∀ v : I → ℕ × G, ∃ t, P t ∧ ∀ᶠ i in I.𝒰, e i (v i) = Δ.val i (v i) * t i) : P fun i => mass (e i) := by
  obtain ⟨t, p, le⟩ := unif (fun i v => e i v / Δ.val i v) fun v =>
    let ⟨t, p, k⟩ := h v
    mono p (k.mono fun i k => by by_cases z : Δ.val i (v i) = 0 <;> simp [k, z])
  have z : ∀ᶠ i in I.𝒰, ∀ v, Δ.val i v = 0 → e i v = 0 := Index.eventually_forall.2 fun v =>
    let ⟨t, _, k⟩ := h v; k.mono fun i k z => by simp [k, z]
  refine mono p ((le.and z).mono fun i ⟨le, z⟩ => le_trans ?_ (le_abs_self _))
  rw [← mass_mul_const]
  refine abs_mass_le ((Δ.isMarking i).map (· * t i)).toSupp fun v => ?_
  rw [← mul_div_cancel_of_imp' (z v), abs_mul, abs_of_nonneg (Δ.nonneg i v)]
  exact mul_le_mul_of_nonneg_left (le v) (Δ.nonneg i v)

theorem tiny_mass (h : ∀ v : I → ℕ × G, ∃ t, I.Tiny t ∧ ∀ᶠ i in I.𝒰, e i (v i) = Δ.val i (v i) * t i) :
    I.Tiny fun i => mass (e i) :=
  Δ.mass_aux I.Tiny .mono (fun _ h => let ⟨t, a, _, b⟩ := Index.tiny_uniform h; ⟨t, Δ.tame.mul_tiny a, b⟩) h

theorem tiny_mass_sq (h : ∀ v : I → ℕ × G, ∃ t : I → ℝ, (I.Tiny fun i => t i ^ 2 / I.U i) ∧
    ∀ᶠ i in I.𝒰, e i (v i) = Δ.val i (v i) * t i) : I.Tiny fun i => mass (e i) ^ 2 / I.U i := by
  refine tiny_root.2 ?_
  simp only [div_eq_mul_inv, ← mass_mul_const]
  exact Δ.tiny_mass fun v => let ⟨t, a, b⟩ := h v; ⟨_, tiny_root.1 a, b.mono fun i b => by rw [b]; ring⟩

theorem tame_mass_sq (h : ∀ v : I → ℕ × G, ∃ t : I → ℝ, (I.Tame fun i => t i ^ 2 / I.U i) ∧
    ∀ᶠ i in I.𝒰, e i (v i) = Δ.val i (v i) * t i) : I.Tame fun i => mass (e i) ^ 2 / I.U i := by
  refine tame_root.2 ?_
  simp only [div_eq_mul_inv, ← mass_mul_const]
  exact Δ.mass_aux I.Tame .mono (fun _ h => let ⟨t, a, _, b⟩ := Index.tame_uniform h; ⟨t, Δ.tame.mul a, b⟩) fun v =>
    let ⟨t, a, b⟩ := h v; ⟨_, tame_root.1 a, b.mono fun i b => by rw [b]; ring⟩

theorem maps {f : A.Hom B} {C : ∀ i, ℕ × G → W.Flag (A i)} {C' : ∀ i, ℕ × G → W.Flag (B i)} (h : ∀ v : I → ℕ × G,
    ∃ (Y : (W.generic I).State A) (Z : (W.generic I).State B) (y : ∀ i, W.Flag (A i)) (z : ∀ i, W.Flag (B i)),
    Y.RepresentsState y ∧ Z.RepresentsState z ∧ Y.map f ≤ Z ∧
    ∀ᶠ i in I.𝒰, C i (v i) = ((Δ.val i (v i) : ℝ) • y i) ∧ C' i (v i) = ((Δ.val i (v i) : ℝ) • z i)) : Maps f C C' :=
  Δ.tiny_mass_sq fun v => let ⟨_, _, _, _, s, t, le, e⟩ := h v
    ⟨_, (s.mor_iff t).1 (State.mor_iff.2 le), e.mono fun i e => by
      rw [e.1, e.2, W.sheared_dil, max_eq_left (Δ.nonneg _ _)]⟩

theorem isTame (h : Y.RepresentsFlag y) : IsTame Ω fun i v => ((Δ.val i v : ℝ) • y i) :=
  ⟨fun i => (Δ.isMarking i).map (@HSMul.hSMul ℝ (GaussianFoundations.Flag _) _ instHSMul · (y i)) (dil_nonpos le_rfl _),
    Δ.tame_mass_sq fun _ => ⟨_, h.tame.size, .of_forall fun _ => GaussianFoundations.Flag.norm_smul _ (Δ.nonneg _ _)⟩⟩

theorem total_smul_is_translateAverage (h : Y.RepresentsFlag y) (k : ∀ᶠ i in I.𝒰, Neutral (y i)) (ξ : I → ℝ) :
    (Δ.total • Y).RepresentsFlag fun i => translateAverage (fun v => ((Δ.val i v : ℝ) • y i)) (Real.exp (ξ i)) 1 :=
  (h.smul Δ.is_total).congr <| k.mono fun i k => by
    have p := Real.exp_pos (ξ i)
    simp only [translateAverage, turn_one, GaussianFoundations.Flag.smul_smul _ p.le (Δ.nonneg _ _)]
    rw [av_smul_of_neutral ((Δ.isMarking i).map (Real.exp (ξ i) * ·)) (fun _ => mul_nonneg p.le (Δ.nonneg _ _)) k, mass_const_mul,
      GaussianFoundations.Flag.smul_smul _ (by positivity) (mul_nonneg p.le (mass_nonneg (Δ.nonneg i))), inv_mul_cancel_left₀ p.ne']

theorem loc_add_mul_pair_le_loc_add_smul (c : IsTame Ω C) (n : ∀ᶠ i in I.𝒰, ∀ v, Neutral (C i v)) (s : Z.RepresentsFlag z) (k : ∀ i, Neutral (z i)) :
    Y.loc ξ C + Δ.total * Y.pair Z ≤ Y.loc ξ fun i v => (C i v + ((Δ.val i v : ℝ) • z i)) := by
  have d := c.isTame_add (Δ.isTame s)
  refine ((Y.is_out.loc c ξ).add (Δ.is_total.mul (Y.is_out.pair s))).le (Y.is_out.loc d ξ) (n.mono fun i n => ?_)
  have p := Real.exp_pos (ξ i)
  rw [← mul_div_mul_left _ (I.U i) p.ne', ← mul_div_assoc, ← add_div, ← mass_mul_const]
  refine div_le_div_of_nonneg_right ?_ (unit_pos ξ i).le
  have a := ((c.1 i).map (@HSMul.hSMul ℝ (GaussianFoundations.Flag _) _ instHSMul (Real.exp (ξ i)))).supp_J (Y.out i)
  have b := ((Δ.isMarking i).map (· * (Real.exp (ξ i) * GaussianFoundations.Flag.pair (Y.out i) (z i)))).toSupp
  refine (mass_add a b).ge.trans (mass_le_mass (a.map₂ b fun _ => (· + ·)) (((d.1 i).map (@HSMul.hSMul ℝ (GaussianFoundations.Flag _) _ instHSMul _)).supp_J _) fun v => ?_)
  simp only [flag_smul_add]
  refine le_of_eq_of_le ?_ (J_add_pair_le v _ (neutral_dil p.le (n v)) (neutral_dil p.le (neutral_dil (Δ.nonneg i v) (k i))))
  rw [GaussianFoundations.Flag.pair_smul_right _ _ p.le, GaussianFoundations.Flag.pair_smul_right _ _ (Δ.nonneg i v), mul_left_comm]

def term (ξ : I → ℝ) (Y m : (W.generic I).Flag Ω) : I.K := Y.loc ξ fun i v => ((Δ.val i v : ℝ) • m.out i)

theorem term_eq (s : m.RepresentsFlag z) : Δ.term ξ Y m = Y.loc ξ fun i v => ((Δ.val i v : ℝ) • z i) :=
  Flag.loc_congr (Δ.isTame m.is_out) (Δ.isTame s) (Δ.tiny_mass_sq fun _ => ⟨_, s.near, .of_forall fun _ => dist_dil (Δ.nonneg _ _) ..⟩)

theorem term_move (e : ∀ i, Ω i ≃ Ω' i) : Δ.term ξ (Y.move e) (m.move e) = Δ.term ξ Y m := by
  rw [Δ.term_eq (m.is_out.move e), term, ← Flag.loc_move (Δ.isTame m.is_out) e]
  simp only [W.move_dil]

theorem term_oplus : Δ.term ξ (Y.oplus Y') (m.oplus m') = Δ.term ξ Y m + Δ.term ξ Y' m' := by
  rw [Δ.term_eq (m.is_out.oplus m'.is_out), term, term, ← Flag.loc_oplus (Δ.isTame m.is_out) (Δ.isTame m'.is_out)]
  simp only [W.dil_oplus]

theorem le_term_add (h : m.Neutral) (k : n.Neutral) : Δ.term ξ Y m + Δ.total * Y.pair n ≤ Δ.term ξ Y (m + n) := by
  obtain ⟨y, s, h⟩ := h
  obtain ⟨z, t, k⟩ := k
  simp only [Δ.term_eq s, Δ.term_eq (s.add t), flag_smul_add]
  exact Δ.loc_add_mul_pair_le_loc_add_smul (Δ.isTame s) (.of_forall fun i v => neutral_dil (Δ.nonneg i v) (h i)) t k

@[simp] theorem zero_term : Δ.term ξ 0 m = 0 := Flag.zero_loc (Δ.isTame m.is_out)
@[simp] theorem term_zero : Δ.term ξ Y 0 = 0 := by simpa [Δ.term_eq Flag.is_zero, Flag.loc] using I.is_zero.eq

end Weights
end FiniteCoverTheory.DivisibilityMarkings
