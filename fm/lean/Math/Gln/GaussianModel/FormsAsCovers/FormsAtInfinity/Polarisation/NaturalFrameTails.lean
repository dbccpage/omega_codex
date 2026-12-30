import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.Polarisation.Main
import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.Polarisation.CartanDecomposition
import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.Polarisation.Contractions
import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.Smoothing.Main

noncomputable section

namespace FormsAsCovers.Infinity.Polar

open Filter Topology
open Newton (Forms right rightAt rightF size d₁ d₂ tw idx onLeaf IsDegree)
open Norm (Fibre Atlas Size by₁)
open Tail (per Tails Closes)
open scoped Matrix MatrixGroups

variable {n d : ℕ} {x : Point n} {P : Type} {Y : Tests.Space P} {F : Fibre Y} {A : Atlas n F} {l K c : ℝ} {e : Bool} {w : ExteriorFockSpace (Idx n)}

def stretch (l : ℂ) (k : Period n → ℂ) : Period n → ℂ := Sum.elim (l • k ∘ .inl) (l⁻¹ • k ∘ .inr)

theorem size_rescale (l0 : l ≠ 0) {k} (h : Size (A.short (rescale l (l : ℂ)⁻¹ x)) 1 (by₁ (covec e k) exteriorUnit) K) :
    Size (A.short x) 1 (by₁ (covec e (stretch l k)) exteriorUnit) K := by
  have one : (l : ℂ) * (l : ℂ)⁻¹ = 1 := by simp [l0]
  have sm : ContDiff ℝ (⊤ : ℕ∞) (rescale (n := n) l (l : ℂ)⁻¹) := by unfold rescale; fun_prop
  have short {a} : a ∈ A.short (rescale l (l : ℂ)⁻¹ x) → (fun k => ∑ b, Norm.translateRescaleMatrix 1 l (l : ℂ)⁻¹ b k * a b) ∈ A.short x := by
    rintro ⟨s, f, ⟨N, o, cover, a, b⟩, rfl⟩
    have same {p y} (h : A.At p y) : A.At p (rescale l (l : ℂ)⁻¹ y) := A.same h ⟨1, one_mem _, l, (l : ℂ)⁻¹, by simp [one]⟩
    refine ⟨s, ⟨f.1 ∘ rescale l (l : ℂ)⁻¹, f.2.1.comp sm, fun c d e y => by
      simp only [Function.comp]; rw [rescale_rescale', mul_comm _ c, mul_comm _ d, ← rescale_rescale', f.2.2 c d e]⟩,
      ⟨_, sm.continuous.tendsto x o, cover, fun p y m h => a p _ m (same h), fun E m => (b E m).imp_right <| .imp fun _ => .imp_right fun e p y m h => e p _ m (same h)⟩,
      funext fun k => ?_⟩
    simpa only [one_mul, map_one, Norm.translateRescaleCLM_apply, Norm.translate_one] using! congrFun (Norm.der_move (γ := 1) one norm_one (Norm.smooth f) s k) x
  have key {d w K} (h : Size (A.short (rescale l (l : ℂ)⁻¹ x)) d w K) : Size (A.short x) d (Norm.subst (Norm.translateRescaleMatrix 1 l (l : ℂ)⁻¹) w) K := by
    induction h with
    | zero => simpa using Size.zero
    | add _ _ le a b => simpa using a.add b le
    | prod c v len m =>
      convert Size.prod (S := A.short x) c (v.map _) ((List.length_map _).trans len) (List.forall_mem_map.2 fun a k => short (m a k))
      rw [map_smul]; congr 1; clear len m
      induction v <;> simp [Norm.subst_by₁, -Fintype.sum_sum_type, *]
  have := key h
  rw [Norm.subst_by₁, Norm.subst_exteriorUnit] at this
  convert this using 3; funext a
  cases e <;> obtain (_ | _) | _ | _ := a <;> simp [covec, stretch, tw, Norm.translateRescaleMatrix, Norm.block, Matrix.one_apply, apply_ite (starRingEnd ℂ)]

theorem size_covector {S i Λ k} (nat : Natural K i x) (K1 : 1 ≤ K) (ne : x.2.1 i ≠ 0) (det : detAt x ≠ 0) (π : ‖(Matrix.of x.1)⁻¹ *ᵥ x.2.1‖ ≤ K)
    (low : ∀ a, Size S 1 (by₁ (Norm.lower x i a) exteriorUnit) Λ) (base : Size S 1 (by₁ (dy x e) exteriorUnit) Λ) (hor : k ⬝ᵥ euler x = 0)
    (le : ∀ u, ‖k ⬝ᵥ u‖ ≤ 2 * ‖Sum.elim ((Matrix.of x.1)⁻¹ *ᵥ (u ∘ .inl)) (u ∘ .inr)‖) :
    Size S 1 (by₁ (covec e k) exteriorUnit) (Fintype.card (Option (Period n)) * (2 * K * (1 + n * K) * Λ)) := by
  let M : Matrix (Option (Period n)) (Period n) ℂ := .of (·.elim (slopeY x) fun a => Pi.single a 1 - Pi.single (.inl i) (euler x a / x.2.1 i))
  have row (a) : M (some a) = Pi.single a 1 - Pi.single (.inl i) (euler x a / x.2.1 i) := rfl
  obtain ⟨c, small, eq⟩ := exists_coefficients M.mulVecLin (dotProductBilin ℂ ℂ k) (B := 2 * K * (1 + n * K)) (by positivity) fun u => by
    obtain ⟨v, hv⟩ : ∃ v, v = u - (u (.inl i) / x.2.1 i) • euler x := ⟨_, rfl⟩
    have b₁ (a) : ‖v a‖ ≤ ‖M *ᵥ u‖ := le_of_eq_of_le (congrArg norm (show _ = M (some a) ⬝ᵥ u by rw [row]; simp [hv]; ring)) (norm_le_pi_norm (M *ᵥ u) (some a))
    have b₂ : ‖slopeY x ⬝ᵥ v‖ ≤ ‖M *ᵥ u‖ := le_of_eq_of_le (congrArg norm (by
      simp [hv, M, Matrix.mulVec, dotProduct_comm _ (euler x), show euler x ⬝ᵥ slopeY x = 0 from Norm.mem_horizontal.1 (isCovector_slopeY_dy i false).1 false])) (norm_le_pi_norm (M *ᵥ u) none)
    show ‖k ⬝ᵥ u‖ ≤ _ * ‖M *ᵥ u‖
    have B0 := norm_nonneg (M *ᵥ u)
    generalize ‖M *ᵥ u‖ = B at *
    have big : B ≤ (1 + n * K) * B := le_mul_of_one_le_left B0 (le_add_of_nonneg_right (by positivity))
    have row (j) : x.1 j ⬝ᵥ (Matrix.of x.1)⁻¹ *ᵥ (v ∘ .inl) = v (.inl j) := show (.of x.1 *ᵥ _ *ᵥ _) j = _ by simp [Matrix.mul_nonsing_inv (.of x.1) det.isUnit]
    have zero : v (.inl i) = 0 := by simp [hv, euler, ne]
    have := nat.apart ((Matrix.of x.1)⁻¹ *ᵥ (v ∘ .inl)) ((1 + n * K) * B) (by
      rw [← Sum.elim_comp_inl_inr v, slopeY, sumElim_dotProduct_sumElim] at b₂
      grw [Matrix.dotProduct_mulVec, norm_le_add_norm_add _ ((Matrix.of x.1)⁻¹ *ᵥ x.2.1 ⬝ᵥ v ∘ .inr), b₂, norm_dot_le, π,
        (pi_norm_le_iff_of_nonneg (x := v ∘ .inr) B0).2 fun _ => b₁ _]; linarith)
      (by rw [row, zero, norm_zero]; positivity) fun j => by simpa [row, zero] using (b₁ _).trans big
    refine le_of_eq_of_le (by simp [hv, hor]) ((le v).trans ?_)
    simp only [mul_assoc (2 : ℝ)]; gcongr; rw [mul_assoc]
    exact (pi_norm_le_iff_of_nonneg (by positivity)).2 (Sum.rec (fun j => (norm_le_pi_norm ((Matrix.of x.1)⁻¹ *ᵥ (v ∘ .inl)) j).trans this)
      fun _ => ((b₁ _).trans big).trans (le_mul_of_one_le_left (by positivity) K1))
  have each (a) : Size S 1 (by₁ (covec e (M a)) exteriorUnit) Λ := by
    obtain _ | a := a
    · cases e <;> exact base
    rw [show covec e (M (some a)) = Norm.lower x i (idx e a) from funext fun b => ?_]; exact low _
    cases e <;> cases b <;> simp [covec, row, Norm.lower, idx, tw, Pi.single_apply, apply_ite (starRingEnd ℂ)]
  convert Size.sum fun a => ((each a).smul (tw e (c a))).of_le (mul_le_mul_of_nonneg_right (le_of_eq_of_le (by cases e <;> simp [tw]) (small a)) base.nonneg)
  have eq (b) : k b = ∑ a, c a * M a b := by simpa [-Fintype.sum_option] using eq (Pi.single b 1)
  simp only [by₁_covec, eq, map_sum, map_mul, Finset.sum_smul, Finset.smul_sum, mul_smul]; exact Finset.sum_comm

def inFrame (l : ℝ) (x : Point n) : (Period n → ℂ) →ₗ[ℂ] Period n → ℂ where
  toFun u := Sum.elim ((l : ℂ) • (Matrix.of x.1)⁻¹ *ᵥ (u ∘ .inl)) ((l : ℂ)⁻¹ • u ∘ .inr)
  map_add' _ _ := by ext (_ | _) <;> simp only [Pi.add_comp, Matrix.mulVec_add, smul_add] <;> rfl
  map_smul' c _ := by ext (_ | _) <;> simp only [Pi.smul_comp, Matrix.mulVec_smul, smul_comm _ c] <;> rfl

theorem inFrame_apply (u) : inFrame l x u = Sum.elim ((l : ℂ) • (Matrix.of x.1)⁻¹ *ᵥ (u ∘ .inl)) ((l : ℂ)⁻¹ • u ∘ .inr) := rfl

theorem per_false (u) : per false l x u = Sum.elim ((l : ℂ)⁻¹ • Matrix.of x.1 *ᵥ (u ∘ .inl)) ((l : ℂ) • u ∘ .inr) := rfl

theorem per_inverse (l0 : l ≠ 0) (det : detAt x ≠ 0) (u) : per false l x (inFrame l x u) = u ∧ inFrame l x (per false l x u) = u := by
  simp [inFrame_apply, per_false, Matrix.mulVec_smul, Matrix.mul_nonsing_inv (.of x.1) det.isUnit, Matrix.nonsing_inv_mul (.of x.1) det.isUnit, l0, -Complex.coe_smul]

theorem slope_per (det : detAt x ≠ 0) (u) : slopeY x ⬝ᵥ per false l x u =
    (rescale l (l : ℂ)⁻¹ x).2.2 ⬝ᵥ u ∘ .inl + (Matrix.of (rescale l (l : ℂ)⁻¹ x).1)⁻¹ *ᵥ (rescale l (l : ℂ)⁻¹ x).2.1 ⬝ᵥ u ∘ .inr := by
  simp [per_false, slopeY, rescale, Matrix.mulVec_smul, Matrix.dotProduct_mulVec, Matrix.nonsing_inv_mul (.of x.1) det.isUnit]

theorem exists_slope {i} (l0 : l ≠ 0) (det : detAt x ≠ 0) (nat : Natural K i (rescale l (l : ℂ)⁻¹ x)) : ∃ v, slopeY x ⬝ᵥ v = 1 ∧ ‖inFrame l x v‖ ≤ K := by
  have : Nonempty (Fin n) := ⟨i⟩
  obtain ⟨j, top⟩ := exists_norm_eq (rescale l (l : ℂ)⁻¹ x).2.2
  have ge := top ▸ nat.ge
  have ne : (rescale l (l : ℂ)⁻¹ x).2.2 j ≠ 0 := fun z => absurd ge (by simp [z])
  refine ⟨per false l x (Pi.single (.inl j) ((rescale l (l : ℂ)⁻¹ x).2.2 j)⁻¹), by simp [slope_per det, ← Sum.elim_single_zero, ne], ?_⟩
  rwa [(per_inverse l0 det _).2, Pi.norm_single, norm_inv, inv_le_iff_one_le_mul₀ (norm_pos_iff.2 ne)]

def Weighs (l : ℝ) (x : Point n) (d : ℕ) (w : ExteriorFockSpace (Idx n)) (c : ℝ) : Prop :=
  Words (vectors (inFrame l x) 1) d w (l * c) ∧ Words {q ∈ vectors (inFrame l x) 1 | slopeY x ⬝ᵥ q.2 = 0} d w c

theorem Words.right {B B'} {γ : SL(n, ℂ)} (h : Words B d (rightF γ w) c) (s : ∀ q ∈ B', (q.1, Sum.elim (q.2 ∘ .inl) ((q.2 ∘ .inr) ᵥ* γ.1⁻¹)) ∈ B) : Words B' d w c := by
  induction d generalizing w with
  | zero => simpa [Words, rightF] using h
  | succ d ih =>
    refine fun q m => ih ?_
    convert h _ (s q m) using 1
    simp only [hook_apply, Newton.contract_rightF, map_sum, map_smul, Finset.smul_sum, smul_smul, ← map_mul]
    rw [Finset.sum_comm]; simp only [← Finset.sum_smul, ← map_sum]; congr! 3 with a
    have e := congrFun (show ((q.2 ∘ .inr) ᵥ* γ.1⁻¹) ᵥ* γ.1 = q.2 ∘ .inr by simp)
    cases a <;> simp [Newton.onPeriods, Matrix.one_apply]; exact (e _).symm

theorem Weighs.right {γ : SL(n, ℂ)} {R : ℝ} (h : Weighs l x d (rightF γ w) c) (p : 0 < n * R) (a : ∀ i k, ‖γ.1 i k‖ ≤ R) (b : ∀ i k, ‖γ.1⁻¹ i k‖ ≤ R) :
    Weighs l (rightAt γ x) d w ((n * R) ^ d * c) := by
  have R0 := (pos_of_mul_pos_right p n.cast_nonneg).le
  have inv : (Matrix.of (rightAt γ x).1)⁻¹ = γ.1⁻¹ * (Matrix.of x.1)⁻¹ := Matrix.mul_inv_rev (.of x.1) γ.1
  have key {u} (le : ‖inFrame l (rightAt γ x) u‖ ≤ 1) : ‖inFrame l x (Sum.elim (u ∘ .inl) ((u ∘ .inr) ᵥ* γ.1⁻¹))‖ ≤ n * R := by
    rw [show inFrame l x _ = Sum.elim (γ.1 *ᵥ (inFrame l (rightAt γ x) u ∘ .inl)) ((inFrame l (rightAt γ x) u ∘ .inr) ᵥ* γ.1⁻¹) by
      simp [inFrame_apply, inv, Matrix.mulVec_smul, Matrix.smul_vecMul]]
    have (f : Fin n → Period n) : ‖inFrame l (rightAt γ x) u ∘ f‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).2 fun k => (norm_le_pi_norm _ (f k)).trans le
    refine (pi_norm_le_iff_of_nonneg p.le).2 ?_
    rintro (k | k) <;> refine (norm_dot_le ..).trans ?_
    · grw [this, (pi_norm_le_iff_of_nonneg R0).2 (a k), mul_one]
    · grw [this, (pi_norm_le_iff_of_nonneg R0).2 (b · k), one_mul]
  refine ⟨((h.1.scale p fun _ => vectors_scale p).right fun _ => key).mono le_rfl (mul_left_comm ..).le,
    (h.2.scale (B' := {q ∈ vectors (inFrame l x) (n * R) | slopeY x ⬝ᵥ q.2 = 0}) p fun q m => ⟨vectors_scale p m.1, by simp [m.2]⟩).right
      fun q m => ⟨key m.1, .trans ?_ m.2⟩⟩
  conv_rhs => rw [← Sum.elim_comp_inl_inr q.2]
  simp only [slopeY, sumElim_dotProduct_sumElim, inv, show (rightAt γ x).2.2 = x.2.2 ᵥ* γ.1 from rfl, dotProduct_comm (_ *ᵥ _)]; simp [Matrix.dotProduct_mulVec]

variable [Grand.Limit.Divisors P] {L : Labels n P} {N : ℕ} {κ : L.Cell} {y₀ : ℝ}

theorem Labels.IsAtlas.exists_size [NeZero n] (h : L.IsAtlas A N κ y₀) (d : ℕ) {ε : ℝ} (ε0 : 0 < ε) (H M : ℝ) : ∀ᶠ C : ℕ in atTop, ∀ R ≥ 2, ∀ l ≥ 1,
    ∀ (x : Point n) (γ : SL(n, ℂ)), Tail.Natural H l x → 1 ≤ M * ‖x.2.2 ᵥ* (Matrix.of x.1)⁻¹‖ → (∀ i k, ‖γ.1 i k‖ ≤ R) → (∀ i k, ‖γ.1⁻¹ i k‖ ≤ R) → rightAt γ x ∈ A.Ω →
    ∀ w, ∀ c ≥ 0, HasDegree d w → (∀ e, hook e (euler (rightAt γ x)) w = 0) → Weighs l x d (rightF γ w) c →
      Size (A.short (rightAt γ x)) d w (R ^ C * (l ^ ((1 + ε) * d) * c)) := by
  obtain ⟨a, distant⟩ := exists_distant n H M
  obtain ⟨b, natural⟩ := exists_natural_of_distant n
  obtain ⟨s, sharp⟩ := h.sharp 1 ε ε0
  obtain ⟨t, base⟩ := h.base
  obtain ⟨k, h₁, h₂, h₃⟩ := ((convex_divisor_aux_of_bounded fun R => R ^ a).and ((convex_divisor_aux_of_bounded fun R => (R ^ a) ^ b).and (convex_divisor_aux_of_bounded fun R => 2 * n * R ^ a))).exists
  obtain ⟨m, h₄, h₅⟩ := ((convex_divisor_aux_of_bounded fun R => ((R ^ a) ^ b) ^ s * (1 + R ^ a) ^ ⌈1 + ε⌉₊).and (convex_divisor_aux_of_bounded fun R => (R ^ a) ^ t)).exists
  obtain ⟨o, h₆, h₇⟩ := ((convex_divisor_aux_of_bounded fun R => Fintype.card (Option (Period n)) * (2 * R ^ k * (1 + n * R ^ k) * R ^ m)).and (convex_divisor_aux_of_bounded fun R => (R ^ a) ^ t)).exists
  filter_upwards [convex_divisor_aux_of_bounded fun R => (4 * (2 * n + 1) * (R ^ k) ^ 2 * R ^ o) ^ d * (n * R) ^ d] with C hC R R2 l l1 x γ nat far g₁ g₂ mem w c c0 deg hor weighs
  obtain ⟨Ra, Ha, dist⟩ := distant R R2 l l1 x γ nat far g₁ g₂
  replace weighs := weighs.right (by have := NeZero.pos n; positivity) g₁ g₂
  obtain ⟨-, -, det₁, det₂, -⟩ := size_parts (x := rightAt γ x) (by simpa using nat.size.trans Ha)
  generalize rightAt γ x = y at *
  have l0 : 0 < l := by linarith
  have l' : (l : ℂ) ≠ 0 := by simpa using l0.ne'
  have R1 : 1 ≤ R := by linarith
  obtain ⟨hp, hα, det, small⟩ := h.domain ▸ mem
  have mem : rescale l (l : ℂ)⁻¹ y ∈ A.Ω := h.domain ▸ ⟨smul_ne_zero l' hp, smul_ne_zero (inv_ne_zero l') hα, det, by
    simpa [← yAt_eq_inv, rescale, Matrix.mulVec_smul, l'] using small⟩
  obtain ⟨two, within, natural⟩ := natural _ (R2.trans Ra) l _ dist
  obtain ⟨i, top⟩ := exists_norm_eq (rescale l (l : ℂ)⁻¹ y).2.1
  have nat := (natural i top).mono (h₂ R R2)
  have base := base _ (R2.trans Ra) _ mem det₂ det₁
  have lε : l ≤ l ^ (1 + ε) := Real.self_le_rpow_of_one_le l1 (by linarith)
  obtain ⟨v, one, le⟩ := exists_slope l0.ne' det nat
  refine (size_of_words (S := A.short y) (η := slopeY y) (t := l⁻¹) (K := R ^ o * l ^ (1 + ε)) weighs.1 ((inv_mul_cancel_left₀ l0.ne' _).symm ▸ weighs.2) (by positivity)
    (inv_le_one_of_one_le₀ l1) (by positivity) (by positivity) (one_le_pow₀ R1) deg hor (fun z => hp (funext fun k => congrFun z (.inl k)))
    ((dotProduct_comm ..).trans (Norm.mem_horizontal.1 (isCovector_slopeY_dy i false).1 false)) (per_inverse l0.ne' det · |>.1) (per_inverse l0.ne' det · |>.2) one le
    (fun u => ?_) (fun e => ?_) fun e q hor le => ?_).of_le (by grw [← hC R R2, inv_mul_cancel_left₀ l0.ne', Real.rpow_mul_natCast l0.le, ← mul_assoc _ (R ^ o), mul_pow]; linarith)
  · have (f : Fin n → Period n) : ‖u ∘ f‖ ≤ ‖u‖ := (pi_norm_le_iff_of_nonempty _).2 fun k => norm_le_pi_norm u (f k)
    grw [slope_per det, norm_add_le, norm_dot_le, norm_dot_le, dist.α, dist.π, this, this, ← h₃ R R2]; linarith
  · have := size_rescale (A := A) (x := y) (e := e) (k := slopeY (rescale l (l : ℂ)⁻¹ y)) (K := (R ^ a) ^ t) l0.ne' (by cases e; exacts [base false, base true])
    rw [show stretch l _ = slopeY y by simp [stretch, slopeY, rescale, Matrix.mulVec_smul, Matrix.smul_vecMul, l', -Complex.coe_smul]] at this
    exact this.of_le (by grw [h₇ R R2, ← lε]; exact le_of_eq (by field_simp))
  have adj (u) : stretch (l : ℂ)⁻¹ q ⬝ᵥ u = q ⬝ᵥ stretch (l : ℂ)⁻¹ u := Finset.sum_congr rfl fun a _ => by cases a <;> simp [stretch] <;> ring
  have := size_rescale (A := A) l0.ne' (size_covector (Λ := R ^ m * l ^ (1 + ε)) (k := stretch (l : ℂ)⁻¹ q) nat (one_le_pow₀ R1)
    (norm_ne_zero_iff.1 (top ▸ norm_ne_zero_iff.2 within.ne)) det (dist.π.trans (h₁ R R2))
    (fun z => (sharp _ two _ mem i (natural i top) (by rwa [pow_one]) z).of_le ?_) ((base e).of_le (by grw [h₅ R R2, ← lε, ← l1.le, mul_one]))
    (by rw [adj]; simpa [stretch, euler, rescale, l', -Complex.coe_smul] using hor) fun u => by
      rw [adj]; simpa [inFrame_apply, stretch, Matrix.mulVec_smul, l', -Complex.coe_smul] using! le (stretch (l : ℂ)⁻¹ u))
  · rw [show stretch l _ = q by simp [stretch, l', -Complex.coe_smul]] at this
    exact this.of_le (by grw [← h₆ R R2]; linarith)
  grw [← h₄ R R2, dist.p_le, show 1 + R ^ a * l ≤ (1 + R ^ a) * l by linarith, Real.mul_rpow (by positivity) l0.le, mul_assoc, ← Real.rpow_natCast (1 + _)]
  gcongr; exacts [le_add_of_nonneg_right (by positivity), Nat.le_ceil _]

end FormsAsCovers.Infinity.Polar
