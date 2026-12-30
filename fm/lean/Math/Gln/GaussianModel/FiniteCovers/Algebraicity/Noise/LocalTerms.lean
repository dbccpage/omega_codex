import Gln.GaussianModel.FiniteCovers.Algebraicity.Noise.Neutral
import Gln.GaussianModel.FiniteCovers.Algebraicity.TameNumbers.Primes
open scoped FiniteCoverTheory.Flags

noncomputable section
open FiniteCoverTheory.Shtuka₂ FiniteCoverTheory.Flags Filter

namespace FiniteCoverTheory.DivisibilityMarkings
open Index
variable {G : Type} {W : Ground G} {I : Index} {Ω Ω' : Space I} {A B : FinAb I} {v : I.P × G} {δ a b : I.K}

private theorem tiny_mul_div {f g : I → ℝ} (h : I.Tiny fun i => f i ^ 2 / I.U i) (k : I.Tame fun i => g i ^ 2 / I.U i) :
    I.Tiny fun i => f i * g i / I.U i :=
  .of_sq <| (k.mul_tiny h).mono <| .of_forall fun i => (congrArg _ (by ring)).le

namespace Fibre.Flag

def term (Y : (W.generic I).Flag Ω) (v : I.P × G) (δ : I.K) (m : (W.generic I).Flag Ω) : I.K := I.st fun i =>
  Av.J (L := W.L (Ω i)) (v.1.out i, v.2) (Y.out i) ((Real.exp (δ.out i) : ℝ) • m.out i) / Real.exp (δ.out i) / I.U i

variable {Y Z m n : (W.generic I).Flag Ω} {Y' m' : (W.generic I).Flag Ω'} {y z : ∀ i, W.Flag (Ω i)}

theorem RepresentsFlag.term_out (h : Y.RepresentsFlag y) (k : m.RepresentsFlag z) (v : I.P × G) (δ : I.K) :
    I.IsTameRepresentative (fun i => Av.J (v.1.out i, v.2) (y i) ((Real.exp (δ.out i) : ℝ) • z i) / Real.exp (δ.out i) / I.U i) (Y.term v δ m) := by
  have e (i) (x c : ℝ) (h : |x| ≤ c * Real.exp (δ.out i)) : |x / Real.exp (δ.out i) / I.U i| ≤ c / I.U i := by
    rw [abs_div, abs_div, Real.abs_exp, abs_of_pos (I.U_pos i)]
    exact div_le_div_of_nonneg_right ((div_le_iff₀ (Real.exp_pos _)).2 h) (I.U_pos i).le
  refine (Index.Tame.is <| (Y.is_out.tame.size.add m.is_out.tame.size).of_le <| .of_forall fun i => ?_).of_near
    ((tiny_mul_div h.near k.tame.size).add (tiny_mul_div k.near Y.is_out.tame.size)) (.of_forall fun i => ?_)
  · rw [← add_div]
    refine e i _ _ ((Av.abs_J_le (L := W.L (Ω i)) _ _ _).trans ?_)
    rw [GaussianFoundations.Flag.norm_smul _ (Real.exp_nonneg _)]
    nlinarith [mul_nonneg (Real.exp_nonneg (δ.out i)) (add_nonneg (sq_nonneg (‖Y.out i‖ - ‖m.out i‖))
      (add_nonneg (sq_nonneg (‖Y.out i‖)) (sq_nonneg (‖m.out i‖))))]
  · rw [← add_div, ← sub_div, ← sub_div]
    refine e i _ _ (((abs_sub_le _ _ _).trans (add_le_add (Av.abs_J_sub_left (L := W.L (Ω i)) _ _ (Y.out i) _)
      (Av.abs_J_sub_right _ _ _ _))).trans_eq ?_)
    rw [GaussianFoundations.Flag.norm_smul _ (Real.exp_nonneg _), dist_dil (Real.exp_nonneg _), dist_comm (y i), dist_comm (z i)]
    ring

theorem RepresentsFlag.term {Δ : I → ℝ} (h : Y.RepresentsFlag y) (k : m.RepresentsFlag z) (v : I.P × G) (pos : ∀ᶠ i in I.𝒰, 0 < Δ i)
    (e : I.IsTameRepresentative (fun i => Real.log (Δ i)) δ) :
    I.IsTameRepresentative (fun i => Av.J (v.1.out i, v.2) (y i) ((Δ i : ℝ) • z i) / Δ i / I.U i) (Y.term v δ m) := by
  have r := (e.sub δ.is_out).exp (by simpa using I.large_logU.pos.le)
  rw [sub_self, ← K.log_one, K.exp_log one_pos] at r
  have := (h.term_out (k.smul r) v δ).div r one_ne_zero
  rw [Flag.one_smul, div_one] at this
  refine this.congr (pos.mono fun i p => ?_)
  rw [GaussianFoundations.Flag.smul_smul _ (Real.exp_nonneg _) (Real.exp_nonneg _), Real.exp_sub, Real.exp_log p, mul_div_cancel₀ _ (Real.exp_ne_zero _)]
  field_simp

theorem term_smul (h : 0 ≤ a) : Y.term v δ (a • m) = a * Y.term v (δ + a.log) m := by
  rcases h.eq_or_lt with rfl | h
  · rw [Flag.zero_smul, zero_mul]
    exact (Y.is_out.term_out is_zero v δ).unique I.is_zero (by simp)
  have p := K.out_pos h
  refine (Y.is_out.term_out (m.is_out.smul a.is_out) v δ).unique (a.is_out.mul (Y.is_out.term m.is_out v
    (Δ := fun i => Real.exp (δ.out i) * a.out i) (p.mono fun i p => by positivity)
    ((δ.is_out.add a.is_log).congr (p.mono fun i p => ?_)))) (p.mono fun i p => ?_)
  · rw [Real.log_mul (Real.exp_ne_zero _) p.ne', Real.log_exp]
  · rw [GaussianFoundations.Flag.smul_smul _ (Real.exp_nonneg _) p.le]
    field_simp

theorem smul_term (h : 0 ≤ a) : (a • Y).term v δ m = a * Y.term v δ m :=
  ((Y.is_out.smul a.is_out).term_out m.is_out v δ).unique (a.is_out.mul (Y.is_out.term_out m.is_out v δ)) <|
    (K.out_nonneg h).mono fun i p => by rw [Av.J_dil (L := W.L (Ω i)) _ _ _ p]; ring

@[simp] theorem term_zero : Y.term v δ 0 = 0 := by simpa using term_smul (Y := Y) (m := 0) (v := v) (δ := δ) le_rfl
@[simp] theorem zero_term : term 0 v δ m = 0 := by simpa using smul_term (Y := 0) (m := m) (v := v) (δ := δ) le_rfl

@[simp] theorem term_move (e : ∀ i, Ω i ≃ Ω' i) : (Y.move e).term v δ (m.move e) = Y.term v δ m :=
  ((Y.is_out.move e).term_out (m.is_out.move e) v δ).unique (Y.is_out.term_out m.is_out v δ) <|
    .of_forall fun i => by rw [← System.move_dil]; exact congrArg (· / _ / _) (W.J_move _ _ _ _)

@[simp] theorem term_oplus : (Y.oplus Y').term v δ (m.oplus m') = Y.term v δ m + Y'.term v δ m' := by
  have t := (tiny_mul_div Y.is_out.tame.len m'.is_out.tame.len.tame).add (tiny_mul_div Y'.is_out.tame.len m.is_out.tame.len.tame)
  refine (((Y.is_out.oplus Y'.is_out).term_out (m.is_out.oplus m'.is_out) v δ).unique
    (((Y.is_out.term_out m.is_out v δ).add (Y'.is_out.term_out m'.is_out v δ)).add (is_zero_iff.2 t)) <|
    .of_forall fun i => ?_).trans (add_zero _)
  rw [System.dil_oplus]
  refine (congrArg (· / _ / _) (W.J_oplus _ _ _ _ _)).trans ?_
  simp only [GaussianFoundations.Flag.mean_smul _ (Real.exp_nonneg _)]
  field_simp
  ring

theorem pair_le_term : Y.pair m ≤ Y.term v δ m :=
  (Y.is_out.pair m.is_out).le (Y.is_out.term_out m.is_out v δ) <| .of_forall fun i =>
    div_le_div_of_nonneg_right ((le_div_iff₀' (Real.exp_pos _)).2 <|
      (GaussianFoundations.Flag.pair_smul_right _ _ (Real.exp_nonneg _)).ge.trans (Av.pair_le_J (L := W.L (Ω i)) _ _ _)) (I.U_pos i).le

theorem Neutral.term_eq (h : Y.Neutral) (k : m.Neutral) : Y.term v δ m = Y.pair m := by
  obtain ⟨y, a, b⟩ := h
  obtain ⟨z, c, d⟩ := k
  refine (a.term_out c v δ).unique (a.pair c) (.of_forall fun i => ?_)
  rw [Av.J_neutral _ (b i) (Av.neutral_dil (Real.exp_nonneg _) (d i)), GaussianFoundations.Flag.pair_smul_right _ _ (Real.exp_nonneg _),
    mul_div_cancel_left₀ _ (Real.exp_ne_zero _)]

theorem le_term_add (h : m.Neutral) (k : n.Neutral) : Y.term v δ m + Y.pair n ≤ Y.term v δ (m + n) := by
  obtain ⟨y, a, b⟩ := h
  obtain ⟨z, c, d⟩ := k
  refine ((Y.is_out.term_out a v δ).add (Y.is_out.pair c)).le (Y.is_out.term_out (a.add c) v δ) (.of_forall fun i => ?_)
  have p := Real.exp_pos (δ.out i)
  have := Av.J_add_pair_le (L := W.L (Ω i)) (v.1.out i, v.2) (Y.out i) (Av.neutral_dil p.le (b i)) (Av.neutral_dil p.le (d i))
  rw [GaussianFoundations.Flag.pair_smul_right _ _ p.le, ← flag_smul_add] at this
  rw [← add_div]
  refine div_le_div_of_nonneg_right (le_of_eq_of_le ?_ (div_le_div_of_nonneg_right this p.le)) (I.U_pos i).le
  rw [add_div, mul_div_cancel_left₀ _ p.ne']

theorem term_anti : Antitone fun δ => Y.term v δ m := fun δ δ' le =>
  (Y.is_out.term_out m.is_out v δ').le (Y.is_out.term_out m.is_out v δ) <| (K.le_iff_out.1 le).mono fun i le => by
    refine div_le_div_of_nonneg_right ?_ (I.U_pos i).le
    exact Av.J_anti _ _ _ (Real.exp_pos _) (Real.exp_le_exp.2 le)

@[fun_prop] theorem internal_term {T : Type*} [Plots I T] {Y m : T → (W.generic I).Flag Ω} {p : T → I.P} {δ : T → I.K} (γ : G)
    (hY : Internal Y) (hp : Internal p) (hδ : Internal δ) (hm : Internal m) :
    Internal fun x => (Y x).term (p x, γ) (δ x) (m x) := by
  refine ⟨fun h => ?_⟩
  obtain ⟨y, hy⟩ := hY.plot h
  obtain ⟨z, hz⟩ := hm.plot h
  obtain ⟨d, hd⟩ := hδ.plot h
  obtain ⟨q, hq⟩ := hp.indexedP.plot h
  refine ⟨fun i j => Av.J (L := W.L (Ω i)) (q i j, γ) (y i j) ((Real.exp (d i j) : ℝ) • z i j) / Real.exp (d i j) / I.U i, fun j => ?_⟩
  exact ((hy j).term (hz j) (_, γ) (Δ := fun i => Real.exp (d i (j i))) (.of_forall fun _ => Real.exp_pos _)
    (by simpa using hd j)).congr ((hq j).mono fun i e => by simp only [e])

end Fibre.Flag

namespace Fibre.State

def term (Y : (W.generic I).State A) (v : I.P × G) (δ : I.K) (m : (W.generic I).State A) : I.K := Y.flag.term v δ m.flag

variable {Y Z m n : (W.generic I).State A} {Y' m' : (W.generic I).State B} {f : A.Hom B}

theorem term_smul (h : 0 ≤ a) : Y.term v δ (a • m) = a * Y.term v (δ + a.log) m := Flag.term_smul h
theorem smul_term (h : 0 ≤ a) : (a • Y).term v δ m = a * Y.term v δ m := Flag.smul_term h
@[simp] theorem term_bot : Y.term v δ ⊥ = 0 := Flag.term_zero
@[simp] theorem bot_term : term ⊥ v δ m = 0 := Flag.zero_term
@[simp] theorem term_prod : (Y.prod Y').term v δ (m.prod m') = Y.term v δ m + Y'.term v δ m' := Flag.term_oplus
theorem pair_le_term : Y.pair m ≤ Y.term v δ m := Flag.pair_le_term
theorem Neutral.term_eq (h : Y.Neutral) (k : m.Neutral) : Y.term v δ m = Y.pair m := h.1.term_eq k.1
theorem term_anti : Antitone fun δ => Y.term v δ m := Flag.term_anti

@[fun_prop] theorem internal_term {T : Type*} [Plots I T] {Y m : T → (W.generic I).State A} {p : T → I.P} {δ : T → I.K} (γ : G)
    (hY : Internal Y) (hp : Internal p) (hδ : Internal δ) (hm : Internal m) :
    Internal fun x => (Y x).term (p x, γ) (δ x) (m x) := Flag.internal_term γ (internal_flag hY) hp hδ (internal_flag hm)

theorem flag_pair_one (Y : (W.generic I).State A) (b : I.K) : Y.flag.pair ((W.generic I).one A b) = b * Y.dim := by
  have := (Flag.isState_one (φ := W.generic I) (A := A) 0).pair_add_one Y.isState b
  rw [Flag.pair_comm]
  simpa [dim, State.pair] using this

theorem term_shift (h : m.Neutral) (k : 0 ≤ b) : Y.term v δ (m + b • 1) = Y.term v δ m + b * Y.dim := by
  have up := Y.flag.le_term_add (v := v) (δ := δ) h.1 (Flag.neutral_one b)
  have down := Y.flag.le_term_add (v := v) (δ := δ) (h.1.add (Flag.neutral_one b)) (Flag.neutral_one (-b))
  rw [m.isState.add_one_add_one, add_neg_cancel, Flag.one_zero, add_zero] at down
  simp only [flag_pair_one] at up down
  simp only [term, flag_add, flag_smul_one k]
  linarith

@[simp] theorem term_one : Y.term v δ 1 = Y.dim := by simpa using term_shift (Y := Y) (v := v) (δ := δ) neutral_bot zero_le_one

theorem term_le_parts {V : (W.generic I).State (A.prod B)} (h : V.Neutral) (k : ∀ x, x ∈ m ↔ (FinAb.Hom.inl A B).app x ∈ V) :
    (Y.prod Y').term v δ V ≤ Y.term v δ m + Y'.term v δ (V.map (.snd A B)) := by
  obtain ⟨b, b0, le⟩ := V.exists_le_smul_one
  have e (b) := (Flag.neutral_one (W := W) (Ω := A.toSpace) b).oplus (Flag.neutral_zero (Ω := B.toSpace))
  have up := (Y.flag.oplus Y'.flag).le_term_add (v := v) (δ := δ) h.1 (e b)
  have down := (Y.flag.oplus Y'.flag).le_term_add (v := v) (δ := δ) (h.1.add (e b)) (e (-b))
  rw [parts_eq le b0 k] at down
  simp only [Flag.pair_oplus, flag_pair_one, Flag.pair_zero, Flag.term_oplus] at up down
  simp only [term, flag_prod]
  linarith

theorem term_split (le : Y.map f ≤ Y') (h : m.Neutral) (k : m'.Neutral) :
    Y.term v δ m + Y'.term v δ m' ≤ Y.term v δ (m.pull f m') + Y'.term v δ (m.map f ⊔ m') := by
  have := term_le_parts (Y := Y) (Y' := Y') (m := m.pull f m') (v := v) (δ := δ)
    ((h.prod k).map ((FinAb.Hom.fst A B).prod (f.coprod (.id B)))) fun x => ?_
  · rw [map_map, show (FinAb.Hom.snd A B).comp ((FinAb.Hom.fst A B).prod (f.coprod (.id B))) = f.coprod (.id B) from rfl,
      map_coprod, map_id] at this
    refine le_of_eq_of_le ?_ this
    rw [← term_prod, term, term, flag_shear]
    exact (Flag.term_move _).symm.trans (congrArg (Flag.term · v δ _) (mor_iff.2 le))
  · rw [mem_pull, mem_map]
    refine ⟨fun h => ⟨FinElements.pair x (-f.app x), by simpa [mem_prod] using h, by simp⟩, fun ⟨z, h, e⟩ => ?_⟩
    obtain ⟨y, y', rfl⟩ := FinElements.exists_pair z
    obtain ⟨rfl, e'⟩ : y = x ∧ f.app y = -y' := by simpa [add_eq_zero_iff_eq_neg] using e
    simpa [mem_prod, e'] using h

theorem term_mono (h : m.Neutral) (k : n.Neutral) (le : m ≤ n) : Y.term v δ m ≤ Y.term v δ n := by
  simpa [le] using term_split (Y := ⊥) (Y' := Y) (f := .id A) (v := v) (δ := δ) (by simp) k h

theorem term_nonneg (h : m.Neutral) : 0 ≤ Y.term v δ m := term_bot.ge.trans (term_mono neutral_bot h bot_le)

theorem term_supermodular (h : m.Neutral) (k : n.Neutral) (le : m ≤ n) (le' : Y ≤ Z) :
    Y.term v δ n + Z.term v δ m ≤ Y.term v δ m + Z.term v δ n := by
  simpa [le] using term_split (Y := Y) (Y' := Z) (f := .id A) (v := v) (δ := δ) (by simpa) k h

theorem mono_term (h : m.Neutral) (le : Y ≤ Z) : Y.term v δ m ≤ Z.term v δ m := by
  simpa using term_supermodular (v := v) (δ := δ) neutral_bot h bot_le le

end Fibre.State
end FiniteCoverTheory.DivisibilityMarkings
