import Gln.GaussianModel.AllRanks.GeneratingSeries.Twist.LocalProducts
import Gln.GaussianModel.AllRanks.GeneratingSeries.Twist.TotalTwistedFlux
import Gln.GaussianModel.AllRanks.GeneratingSeries.FiniteMatrixExtension

noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace Grand.Series
open Limit Tube Label Ample Finset Filter Column 𝔸
open RamanujanBound.Cusp (GA compArch)
open RamanujanBound.Cusp.Volume (corner)
open Test (turn)

variable {n k M M' : ℕ} [HasField n] {P : Type} [Setting n P] {ℓ : Fin 2 → ℕ} {j : ℤ} {R : ℝ}

namespace Twist

theorem lin_act {ι : Type} [Fintype ι] [DecidableEq ι] {f : Test ι ℂ → Class P} (h : ∀ L [NeZero L], Lin L f) (g : GL ι 𝔸) (L) [NeZero L] : Lin L fun φ => f (g • φ) := by
  obtain ⟨D, A, d⟩ := Test.LevelSeminormBound.of_unit g⁻¹
  have : NeZero D := ⟨d.ne_zero⟩
  exact (h (D * L)).comp ⟨fun _ _ => rfl, fun _ _ => rfl⟩ (fun l => (d.dvd fun _ => rfl).trans (mul_dvd_mul_left D l))
    fun k => ⟨_, pow_nonneg (zero_le_one.trans d.one_le) k, fun _ => d.le (fun _ => rfl) k⟩

variable [NeZero n] [NeZero M] [NeZero M'] {γ : GA (k + 1) (Fld n)} {a : Fin (k + 1) → FinIdele n} {Ψ : Test (Fin n × Fin (k + 1)) ℂ} {U : Chart n (.sym M)}

omit [NeZero n] [NeZero M] [NeZero M'] in
theorem lin_turn (lev : ∀ {Ψ : Test (Fin n × Fin (k + 1)) ℂ}, Ψ.level ∣ M → (turn γ Ψ).level ∣ M') {f} (h : Lin (P := P) M' f) : Lin M fun Ψ => f (turn γ Ψ) :=
  h.comp ⟨map_add _, fun _ _ => rfl⟩ lev (Test.seminorm_turn γ)

section
variable {σ : Partner (chain : P → Chain n) (.sym M) (.sym M')} {a : FinIdele n} (e : σ.time = fun p => (twister a).time M M' (chain p))
include e

theorem beyond_isCut : Beyond fun H R => ∀ U : Chart n (.sym M), U.height = H → ∀ j, U.Adapted j → IsCut P a U j (σ.cut R j) :=
  σ.beyond_cut.mono fun _ h H R l U u j A => ⟨σ.basic_fixed R j, A, fun p m =>
    ⟨by rw [σ.cut_origin, exactCut_origin (NeZero.ne n)], fun t k => by rw [h H R l U u j A p m t k, e]⟩⟩

theorem twists_step {h : 3 ≤ (Window.sym M).size} {h' : 3 ≤ (Window.sym M').size} {i : Index n (.sym M)} (w : ∀ j, (Chart.of h i).Adapted j → IsCut P a (.of h i) j (σ.cut R j)) (p : P) :
    (twister a).Twists (σ.step h' R j (.of h i)) ((Chart.of h i).step j (j + 1)) (chain p) := by
  refine ⟨by simp only [σ.step_origin, Chart.step, Twister.omega_origin, zero_mul], fun t m => ?_⟩
  have mem : σ.time p t ∈ (chain p).times M := by rw [e]; exact Twister.time_mem (isFixed p) m
  rw [σ.step_ball h' m, ← show σ.time p t = (twister a).time M M' (chain p) t from congr($e p t)]
  refine mul_eq_mul_left_iff.2 (or_iff_not_imp_right.2 fun z => ?_)
  obtain ⟨x, k⟩ := Chart.exists_meets (U := .of h i) mem z
  by_cases r : rise (.of h i) j x = 0
  · rw [σ.cut_sub, σ.exact_ball m, σ.exact_ball m, k.ball, ← rise, r, mul_zero]
  · obtain ⟨A, B⟩ := adapted_of_rise k.mem r
    rw [((w _ A).twists p k.patch).eq t m, ((w _ B).twists p k.patch).eq t m, e]

end

variable (d : fieldLevel n ∣ M) (diag : IsDiag γ a) (high : ∀ c, (twister (a c)).High M M')
  (lev : ∀ {Ψ : Test (Fin n × Fin (k + 1)) ℂ}, Ψ.level ∣ M → (turn γ Ψ).level ∣ M')
include d diag high lev

theorem eq_extend (K : Kind P k) {f : Test (Fin n × Fin (k + 1)) ℂ → Class P} (lin : Lin M f) (l : Ψ.level ∣ M)
    (e : ∀ φ : Fin (k + 1) → Test (Fin n) ℝ, (∀ c, (φ c).level ∣ M) →
      ∑ V ∈ U.sheets (.sym M'), (K.poly V 0 (fun c => (twister (a c)).A⁻¹ • φ c) - cls ((∏ c, label (a c) U (φ c)) * K.D V) * K.X V) =
        f (prodTest φ) - cls ((∏ c, label (a c) U (φ c)) * K.D U) * (K.X U - logDet γ • cls (z : P → ℝ) * K.Y U)) : f Ψ = K.extend U Ψ γ := by
  have lab : Lin M fun Ψ => cls (labAt U Ψ γ * K.D U) := by
    simp only [labAt, theta_chartTest diag.arch, spin_eq]
    exact (lin_act (fun L _ => lin_Θ (K.supports U) L) _ M).pull U.datum M
  rw [Kind.extend, K.arch_eq U (high 0).dvd (lev l), Kind.logPart]
  refine lin.ext (((lab.mul_right _).add (.sum fun V _ => lin_turn lev (K.lin_V V))).sub
    (((lab.mul_right _).mul_left _).smul _)) (fun φ l => ?_) l
  rw [diag.labAt_prodTest, diag.turn_prodTest, sum_congr rfl fun V m => by
    rw [K.V_prod V fun c => (high c).level (l c), labels_sheet d l high (Chart.mem_sheets.1 m) (K.supports V)], e φ l]
  simp only [Algebra.smul_def]; ring

theorem extend_eq_zero_of_not_adapted (l : Ψ.level ∣ M) (A : ¬(U.Adapted j ∧ U.Adapted (j + 1))) : 0 = (weightedDivisorKind k P j).extend U Ψ γ := by
  have z {N} {V : Chart n N} (e : V.density = U.density) (W) : weightedExceptionalDivisor (P := P) V j W = 0 := funext fun p => by
    rw [weightedExceptionalDivisor, V.E_congr (F' := fun _ => 0) fun t x m _ => mul_eq_zero_of_left (by_contra fun r =>
      A ((adapted_of_rise m.mem r).imp (fun A => ⟨e ▸ A.1, e ▸ A.2⟩) fun A => ⟨e ▸ A.1, e ▸ A.2⟩)) _]
    simp
  refine eq_extend d diag high lev _ .zero l fun φ _ => (sum_eq_zero fun V m => ?_).trans ?_
  · simp [weightedDivisorKind, singleStepPoly_zero, z (Chart.mem_sheets.1 m).density, show cls (0 : P → ℂ) = 0 from cls_zero]
  · simp [weightedDivisorKind, z rfl, show cls (0 : P → ℂ) = 0 from cls_zero]

variable (l : Ψ.level ∣ M) (first : ∀ c : Fin k, cls (fun p : P => (twister (a c.castSucc)).fibre (chain p)) = 0)
  (last : cls (fun p : P => (twister (a (.last k))).fibre (chain p)) = logDet γ • cls (z : P → ℝ))
  (σ : Fin (k + 1) → Partner (chain : P → Chain n) (.sym M) (.sym M'))
include l first last

theorem piece_eq (h') (w : ∀ c j, U.Adapted j → IsCut P (a c) U j ((σ c).cut R j))
    (s : ∀ c (p : P), (twister (a c)).Twists ((σ c).step h' R j U) (U.step j (j + 1)) (chain p)) : piece σ h' R j U (turn γ Ψ) = (weightedDivisorKind k P j).extend U Ψ γ := by
  have lin := lin_turn lev (lin_piece σ h' R j U)
  by_cases A : U.Adapted j ∧ U.Adapted (j + 1)
  · refine eq_extend (f := fun Ψ => piece σ h' R j U (turn γ Ψ)) d diag high lev _ lin l fun φ l => ?_
    dsimp only [weightedDivisorKind]
    rw [level_of_twists_of_tame (W := fun j c => (σ c).cut R j) d l high s (fun c => (σ c).tame_step h' ((high c).level (l c)) R j U)
      fun _ c => w c _ (by unfold cutAt; split_ifs; exacts [A.2, A.1]), diag.turn_prodTest, piece_prodTest σ h' fun c => (high c).level (l c), telescope_succ j 1]
    simp only [xTwist, first, last, sub_zero, powers_succ]
    simp only [telescope, Pi.one_apply, one_mul, Fin.prod_const, powers]; ring
  refine (lin.ext .zero (fun φ l => ?_) l).trans (extend_eq_zero_of_not_adapted d diag high lev l A)
  rw [diag.turn_prodTest, piece_prodTest σ h' fun c => (high c).level (l c)]
  refine sum_eq_zero fun c _ => mul_eq_zero_of_left (.trans (cls_congr fun p => congrArg Complex.ofReal (total_congr (by simp [Partner.step_origin]) fun t m => ?_))
    (cls_halfAt_zero (N := .sym M') (χ := 0) (fun _ => rfl) 0)) _
  simp [(s c p).eq t m, show ∀ B, U.step j (j + 1) B = 0 by simpa [stepOf] using stepOf_eq_zero A 0]

theorem whole_eq (w : ∀ c, IsCut P (a c) U j ((σ c).cut R j)) (C) {D : P → ℝ} (t : Tame D) :
    cls (truncateDivisorAt U C D) * whole σ R j (turn γ Ψ) = (restricted k C t j).extend U Ψ γ := by
  refine eq_extend d diag high lev _ ((lin_turn lev (lin_whole σ R j)).mul_left _) l fun φ l => ?_
  dsimp only [restricted, Pi.zero_apply]
  rw [restricted_level d l high (high 0).dvd w C t, diag.turn_prodTest, whole_prodTest σ fun c => (high c).level (l c)]
  simp only [Fin.prod_univ_castSucc, xTwist, first, last, sub_zero, Fin.prod_const]; ring

theorem obeys (h : 3 ≤ (Window.sym M).size) (adm : Admissible ℓ Ψ) : Obeys (P := P) h fun K U => K.extend U Ψ γ := by
  choose σ e using fun c => (high c).exists_partner h (isFixed (P := P))
  have h' := three_of_dvd h (high 0).dvd
  have cuts := eventually_all.2 fun c => beyond_isCut (e c)
  have eq : Beyond fun H R => ∀ x : ℤ × Index n (.sym M), (Chart.of h x.2).height = H →
      piece σ h' R x.1 (.of h x.2) (turn γ Ψ) = (weightedDivisorKind k P x.1).extend (.of h x.2) Ψ γ := cuts.mono fun _ w H R le x u =>
    piece_eq d diag high lev l first last σ h' (fun c => w c H R le _ u) fun c => twists_step (e c) (w c H R le _ u)
  have live (x : ℤ × Index n (.sym M)) (z : (weightedDivisorKind k P x.1).extend (.of h x.2) Ψ γ ≠ 0) := (not_not.1 (mt (extend_eq_zero_of_not_adapted d diag high lev l) z.symm)).1
  refine ⟨hasSum_twisted_zero σ h' h (adm.turn γ) (lev l) eq live, fun {U j} A C D t => hasSum_restricted σ h' h (adm.turn γ) (lev l) eq live ?_⟩
  obtain ⟨E, w⟩ := cuts.exists
  filter_upwards [eventually_ge_atTop (big U.height ^ E)] with R le
  exact whole_eq d diag high lev l first last σ (fun c => w c _ R le U rfl j A) C t

end Twist

variable (P) in
open Twist in
theorem obeys_twist [NeZero n] [NeZero M] (h : 3 ≤ (Window.sym M).size) (d : fieldLevel n ∣ M) {Ψ : Test (Fin n × Fin (k + 1)) ℂ} (adm : Admissible ℓ Ψ)
    (_ : ∀ i, ℓ i ∣ M) (l : Ψ.level ∣ M) {a : GaussianFoundations.Ideles.Idele (Fld n)} (r : GaussianFoundations.Ideles.arch a.1 = 1) :
    Obeys (P := P) h fun K U => K.extend U Ψ (corner (.last k) a) := by
  let b (c : Fin (k + 1)) : FinIdele n := if c = .last k then ⟨a, r⟩ else ⟨1, map_one _⟩
  have diag : IsDiag (corner (.last k) a) b := congrArg Matrix.diagonal (funext fun c => by by_cases e : c = .last k <;> simp [b, e])
  obtain ⟨D, den⟩ := (eventually_hasDen (n := n) (corner (.last k) a)).exists
  obtain ⟨M', ne, dv, high⟩ := (divisible_ne_zero.and ((divisible_dvd (mul_ne_zero den.ne_zero (NeZero.ne M))).and
    (eventually_all.2 fun c => (twister (b c)).eventually_high (M := M)))).exists
  have : NeZero M' := ⟨ne⟩
  exact obeys d diag high (fun l => (den.level l).trans dv) l (fun c => by simp [cls_fibre, b])
    (by simp [cls_fibre, b, logDet, Grand.Cusp.detNorm, RamanujanBound.Cusp.Volume.det_corner]) h adm

end Grand.Series
