import Gln.GaussianModel.AllRanks.GeneratingSeries.Twist.FiniteIdeles
import Gln.GaussianModel.AllRanks.GeneratingSeries.Twist.TwistedHalves
import Gln.GaussianModel.AllRanks.GeneratingSeries.AtomAction

noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace Grand.Series.Twist
open 𝔸 Limit Tube Label Finset Column
open Matrix hiding vec
open RamanujanBound.Cusp (GA compArch)
open _root_.Grand.Zero (pullTest value chartTest HasSharp)
open Test (turn)
open scoped Classical

variable {n k M M' : ℕ} {N : Window} {P : Type}

theorem hasSum_one {α : Type} {f : α → ℂ} {s} (h : HasSum (fun t : Fin 1 → α => ∏ c, f (t c)) s) : HasSum f s :=
  (Equiv.funUnique (Fin 1) α).hasSum_iff.1 (h.congr_fun fun _ => by simp)

def pulled (d : Datum n N) (φ : Test (Fin n) ℝ) (v : Fin n → ℝ) (y : Fin n → 𝔸f) : ℝ := ∑ a, if Above d y a then φ (N.point (WithLp.toLp 2 v, a)) else 0

theorem pulled_eq (d : Datum n N) (φ v) {y r} (h : N.InCell y r) : pulled d φ v y = ∑ a : d.tors, φ (N.point (WithLp.toLp 2 v, d.cell *ᵥ r + a.1)) :=
  (Fintype.sum_of_injective (fun a : d.tors => d.cell *ᵥ r + a.1) ((add_right_injective _).comp Subtype.val_injective) _
    (fun a => if Above d y a then φ (N.point (WithLp.toLp 2 v, a)) else 0)
    (fun a no => ite_eq_right fun ⟨_, k, m⟩ => no ⟨⟨_, m⟩, by simp [h.unique k]⟩) fun a => (ite_eq_left ⟨r, h, by simp⟩).symm).symm

variable [HasField n] [NeZero M] [NeZero M']

omit [HasField n] in
theorem pull_prodTest (d : Datum n (.sym M)) (φ : Fin k → Test (Fin n) ℝ) (u y) :
    pullTest d (prodTest φ) (vec u y) = ∏ c, (pulled d (φ c) (fun i => u (i, c)) fun i => y (i, c) : ℂ) := by
  by_cases m : y ∈ lattice _ (M : ℚ)⁻¹
  · obtain ⟨z, rfl⟩ := Zero.exists_over.1 m
    refine (pullTest_mat_pnt_eq_sum d _ (of fun i c => u (i, c)) (of fun i c => z (i, c))).trans (.trans ?_ (prod_congr rfl fun c _ =>
      congrArg _ (pulled_eq d _ _ ((Window.sym M).inCell_residue fun i => z (i, c))).symm))
    simp only [Complex.ofReal_sum, Fintype.prod_sum, atCell, Test.slice_apply, prodTest_apply]; rfl
  obtain ⟨⟨i, c⟩, no⟩ := not_forall.1 (mt mem_lattice.2 m)
  have l := Zero.level_pullTest d (prodTest φ)
  exact (by_contra fun z => m (lattice_inv_le l (NeZero.ne M) ((Test.hasLevel _).support z)) : pullTest d (prodTest φ) (vec u y) = 0).trans
    (prod_eq_zero (mem_univ c) (Complex.ofReal_eq_zero.2 (sum_eq_zero fun _ _ => ite_eq_right fun ⟨_, k, _⟩ => no (mem_lattice.1 k.mem i)))).symm

def IsDiag (γ : GA k (Fld n)) (a : Fin k → FinIdele n) : Prop := γ.1 = diagonal fun c => (a c).1.1

theorem isDiag_scalar (a : FinIdele n) : IsDiag (.scalar (Fin 1) a.1) fun _ => a := rfl

def Twister.term (T : Twister n) (U : Chart n (.sym M)) (φ : Test (Fin n) ℝ) (c : Chain n) (τ : Fin n → ℚ) : ℝ :=
  pulled U.datum φ (U.g c *ᵥ (U.frameIn ℝ).1 *ᵥ fun i => τ i) ((U.frameIn 𝔸f).1 *ᵥ (finiteGL T.A).1 *ᵥ ratToFinite τ)

variable {U : Chart n (.sym M)} {V : Chart n (.sym M')}

theorem Twister.hasSum_term (T : Twister n) {c : Chain n} {φ : Test (Fin n) ℝ} (d : fieldLevel n ∣ M) (l : φ.level ∣ M) (f : c.IsFixed) (s : U.IsSharp c) :
    HasSum (T.term U φ c) (T.slope U φ c) := by
  have m : U.enter c - T.lag c + T.lag c ∈ Set.Ico (U.enter c) (U.leave c) := by simpa using s.enter_lt
  have i : Function.Injective fun τ : Fin n → ℚ => U.g c *ᵥ (U.frameIn ℝ).1 *ᵥ fun i => τ i :=
    (mulVec_injective_iff_isUnit.2 ((isUnit_iff_isUnit_det _).2 s.det_ne_zero.isUnit)).comp
      ((mulVec_injective_iff_isUnit.2 (U.frameIn ℝ).isUnit).comp Rat.cast_injective.comp_left)
  have sum := (hasSum_subtype_iff_indicator (f := fun x => φ ((Window.sym M).point x))).1
    ((T.A • c).hasSum_mass (.sym M) ((c.smul_z _).trans s.z_eq) (T.time_of_mem f s m) (Window.fits_of_level l l))
  refine (((((WithLp.toLp_injective 2).comp i).prodMap Function.injective_id).hasSum_iff fun x no => Set.indicator_of_notMem (fun k => no ?_) _).2 sum).prod_fiberwise
    fun τ => (hasSum_fintype _).congr_fun fun a => ?_
  · obtain ⟨τ, e, -⟩ := (T.mem_atoms f d s m x.1.ofLp x.2).1 k
    exact ⟨(τ, x.2), Prod.ext (congrArg (WithLp.toLp 2) e.symm) rfl⟩
  · simp only [Function.comp, Prod.map, id, Set.indicator_apply, SetLike.mem_coe, T.mem_atoms f d s m, i.eq_iff, exists_eq_left']

namespace IsDiag
variable {γ : GA k (Fld n)} {a : Fin k → FinIdele n} (h : IsDiag γ a)
include h

theorem arch : compArch γ = 1 := Units.ext <| (congrArg (Matrix.map · GaussianFoundations.Ideles.arch) h).trans <| by
  rw [diagonal_map (map_zero _)]; simp only [fun c => (a c).2]; rfl

theorem rmul (X : Matrix (Fin n) (Fin k) 𝔸) (c) : (fun i => (X *ᶠ γ.1) i c) = (twister (a c)).A.1 *ᵥ fun i => X i c :=
  funext fun i => by rw [h, rmul_diagonal, twister_A, val_ideleGL]; rfl

theorem turn_prodTest (φ : Fin k → Test (Fin n) ℝ) : turn γ (prodTest φ) = prodTest fun c => (twister (a c)).A⁻¹ • φ c := Test.ext fun x => by
  simp only [Test.turn_apply, Test.mat, prodTest_apply, h.rmul, Test.act_apply, inv_inv]; rfl

variable [Setting n P] [NeZero n]

theorem chartTest_rat (s : HasSharp U.box) (φ : Fin k → Test (Fin n) ℝ) (ch : Chain n) (t : Fin n × Fin k → ℚ) :
    turn γ (chartTest U (prodTest φ)) (rat t) (of.symm (U.g ch)) = ∏ c, ((twister (a c)).term U (φ c) ch fun i => t (i, c) : ℂ) := by
  obtain ⟨x, m, e⟩ := U.exists_g ch
  rw [Test.turn_apply, chartTest, Zero.mat_straight]
  generalize hX : (ratGL U.frame).1 * ((of fun i c => rat t (i, c)) *ᶠ γ.1) = X
  have eq (c) : (fun i => X i c) = vec (WithLp.toLp 2 ((U.frameIn ℝ).1 *ᵥ fun i => t (i, c)))
      ((U.frameIn 𝔸f).1 *ᵥ (finiteGL (twister (a c)).A).1 *ᵥ ratToFinite fun i => t (i, c)) := by
    rw [← hX]
    refine (congrArg ((ratGL U.frame).1 *ᵥ ·) (h.rmul (of fun i c => rat t (i, c)) c)).trans ?_
    change _ *ᵥ _ *ᵥ vec (real (rat fun i => t (i, c))) (ratToFinite fun i => t (i, c)) = _
    rw [gl_vec, gl_vec, Twister.real, Units.val_one, one_mulVec]; rfl
  have := spreadTest_vec (pullTest U.datum (prodTest φ)) s m (real fun q => X q.1 q.2) (finite fun q => X q.1 q.2)
  rw [← e, pull_prodTest, vec_real_finite] at this
  refine this.trans (prod_congr rfl fun c _ => congrArg Complex.ofReal (congrArg₂ (pulled U.datum (φ c)) (funext fun i => ?_) (congrArg finite (eq c))))
  rw [Zero.act_apply]; exact congrArg (fun w => (U.g ch *ᵥ (real w).ofLp) i) (eq c)

theorem hasSum_labAt (s : HasSharp U.box) (φ : Fin k → Test (Fin n) ℝ) (p : P) :
    HasSum (fun t : Fin k → Fin n → ℚ => ∏ c, ((twister (a c)).term U (φ c) (chain p) (t c) : ℂ)) (labAt U (prodTest φ) γ p) := by
  have sum := hasSum_theta (turn γ (chartTest U (prodTest φ)))
  rw [show Zeta.theta (turn γ (chartTest U (prodTest φ))).mat 1 = Zeta.theta (chartTest U (prodTest φ)).mat γ by simp [Zeta.theta]] at sum
  exact ((Equiv.curry _ _ _).trans (Equiv.piComm _)).hasSum_iff.1 (((Jet.eval (of.symm (U.g (chain p)))).hasSum sum).congr_fun fun t =>
    (h.chartTest_rat s φ (chain p) t).symm)

end IsDiag

variable [Setting n P] [NeZero n] {φ : Test (Fin n) ℝ} {p : P}

def label (a : FinIdele n) (U : Chart n (.sym M)) (φ : Test (Fin n) ℝ) : P → ℂ := labAt U (prodTest fun _ : Fin 1 => φ) (.scalar _ a.1)

theorem isLabel_label (a) (U : Chart n (.sym M)) (φ) : U.IsLabel (label (P := P) a U φ) := Zero.isLabel_value ..

theorem hasSum_label (s : HasSharp U.box) (a φ) (p : P) : HasSum (fun τ => ((twister a).term U φ (chain p) τ : ℂ)) (label a U φ p) :=
  hasSum_one ((isDiag_scalar a).hasSum_labAt s (fun _ => φ) p)

theorem label_sharp (d : fieldLevel n ∣ M) (l : φ.level ∣ M) (s : U.IsSharp (chain p)) (a) : label a U φ p = (twister a).slope U φ (chain p) :=
  (hasSum_label (hasSharp_of s) a φ p).unique (Complex.hasSum_ofReal.2 ((twister a).hasSum_term d l (isFixed p) s))

theorem label_sheet {a} (d : fieldLevel n ∣ M) (l : φ.level ∣ M) (h : (twister a).High M M') (s : V.IsSheet U) (m : chain p ∈ V.patch) :
    slopeOf V ((twister a).A⁻¹ • φ) p = label a U φ p := by
  have := label_turn_eq_labAt (Ψ := prodTest fun _ => φ) d s m (level_prodTest fun _ => l) (isDiag_scalar a).arch
  rw [(isDiag_scalar a).turn_prodTest, label_single] at this
  exact this (level_prodTest fun _ => h.level l)

theorem IsDiag.labAt_prodTest [NeZero k] {γ : GA k (Fld n)} {a} (h : IsDiag γ a) (U : Chart n (.sym M)) (φ : Fin k → Test (Fin n) ℝ) :
    labAt (P := P) U (prodTest φ) γ = ∏ c, label (a c) U (φ c) := funext fun p => by
  rw [Finset.prod_apply]
  by_cases s : HasSharp U.box
  · have := hasSum_tuples fun c => hasSum_label s (a c) (φ c) p
    exact (h.hasSum_labAt s φ p).unique this
  have zero {k} {γ : GA k (Fld n)} (r : compArch γ = 1) (Ψ) : labAt U Ψ γ p = 0 := by rw [labAt, theta_chartTest r, Θ_blurred s]; rfl
  rw [zero h.arch, prod_eq_zero (mem_univ 0)]
  rw [label, zero (isDiag_scalar (a 0)).arch]

end Grand.Series.Twist
