import Gln.GaussianModel.Cohomology.Classes.LineBundles.UnipotentLogarithm
import Gln.GaussianModel.Cohomology.Classes.Pushforward
import Gln.GaussianModel.Cohomology.Classes.Pullback
import Gln.GaussianModel.Ramanujan.Variety.Dimension.GeneralPosition

noncomputable section
namespace GaussianCohomology.ClassSpace
open RamanujanBound Variety Rep Function Finset

variable {k : Type} [Field k] {X Y : Variety k} [X.Projective] [Y.Projective] {R : Type} [Ring R] [Algebra k R] [Norm R] [Neumann R] (g h : X.G) (x : ClassSpace X R) {n : ℕ}

theorem one_sub_twist_system {σ : Type} [Fintype σ] (S : X.System σ) : (1 - twist S.deg : ClassSpace X R →L[ℝ] _) ^ Fintype.card σ = 0 := by
  have : (1 - .X : Polynomial ℤ) ^ Fintype.card σ = ∑ T : Finset σ, (-1 : ℤ) ^ #T • .X ^ #T := by
    rw [sub_eq_neg_add, ← Fintype.sum_pow_mul_eq_add_pow]; simp [← neg_pow]
  have := congr(Polynomial.aeval (twist S.deg : ClassSpace X R →L[ℝ] _) $this)
  simp only [map_pow, map_sub, map_one, map_sum, map_zsmul, Polynomial.aeval_X] at this
  have pw (n : ℕ) (x : ClassSpace X R) : (twist S.deg ^ n : ClassSpace X R →L[ℝ] _) x = twist (n • S.deg) x := by
    induction n with
    | zero => simp
    | succ n ih => simp [pow_succ', succ_nsmul', ih]
  refine this.trans (ext_sheaf fun E s => .trans ?_ (additive_cl.koszul s (f := S.form) S.irr_le))
  simp only [_root_.sum_apply, smul_apply, pw, twist_cl, System.form_deg, sum_const]

namespace Line

variable (X R) in
def action : AddMonoidAlgebra ℝ X.G →ₐ[ℝ] ClassSpace X R →L[ℝ] ClassSpace X R :=
  AddMonoidAlgebra.lift _ _ _ ⟨⟨fun g => twist g.toAdd, by ext; simp⟩, fun _ _ => by ext; simp⟩

variable (X R) in
def Twists : Type := AddMonoidAlgebra ℝ X.G ⧸ RingHom.ker (action X R) deriving CommRing, Algebra ℝ

def val : Twists X R →ₐ[ℝ] ClassSpace X R →L[ℝ] ClassSpace X R := Ideal.kerLiftAlg (action X R)

theorem val_injective : Injective (val : Twists X R → _) := Ideal.kerLiftAlg_injective (action X R)

variable (R) in
def tw : Twists X R := Ideal.Quotient.mk _ (.single g 1)

@[simp] theorem val_tw : val (tw R g) = twist g := show action X R _ = _ by simp [action]

theorem tw_add : tw R (g + h) = tw R g * tw R h := val_injective (by ext; simp)
theorem tw_neg : tw R g * tw R (-g) = 1 := val_injective (by ext; simp)

theorem tw_system (S : X.System (Fin n)) : (1 - tw R S.deg) ^ n = 0 := val_injective (by simpa using one_sub_twist_system (R := R) S)

variable (R) in
theorem unipotent : IsNilpotent (1 - tw R g) := by
  have key {g} (h : X.Generated g) : 1 - tw R g ∈ nilradical _ := let ⟨n, S, e⟩ := h.exists_fin; ⟨n, e ▸ tw_system S⟩
  obtain ⟨a, b, -, ha, -, hb, e⟩ := X.ample_pol.exists_sub g
  rw [show 1 - tw R g = 1 - tw R a - tw R g * (1 - tw R b) by rw [← eq_sub_iff_add_eq.1 e, tw_add]; ring]
  exact sub_mem (key ha) (Ideal.mul_mem_left _ _ (key hb))

variable (R) in
def lg : X.G →+ Twists X R := .mk' (fun g => unipotentLog (tw R g)) fun g h => by rw [tw_add, Log.unipotentLog_mul (unipotent R g) (unipotent R h)]

@[simp] theorem val_log_eq_chern : val (lg R g) = chern g := by unfold chern; exact (Log.map_unipotentLog val (unipotent R g)).trans (by rw [val_tw])

theorem log_pow_eq_zero_of_dim_lt (l : X.dim < n) : lg R g ^ n = 0 := by
  refine pow_eq_zero_of_le l (Log.pow_of_ray (b := lg R X.pol) ((X.ample_pol.eventually g).mono fun m a => ?_))
  obtain ⟨r, z, S, e, -⟩ := a.exists_system
  have : lg R S.deg ^ _ = 0 := (Log.pow_eq_zero_iff (unipotent R S.deg)).2 (tw_system S)
  rw [e, map_nsmul, ← Nat.cast_smul_eq_nsmul ℝ, smul_pow, smul_eq_zero_iff_right (by positivity)] at this
  simpa using this

variable (R) in
theorem associated : Associated (1 - tw R (-g)) (lg R g) := by
  simpa using (show Associated _ (lg R (-g)) from Log.associated (unipotent R (-g))).neg_right

end Line
open Line

theorem chern_def : (chern g : ClassSpace X R →L[ℝ] _) = -∑ᶠ j : ℕ, (j + 1 : ℝ)⁻¹ • (1 - twist g) ^ (j + 1) := by unfold chern unipotentLog; rfl

theorem one_sub_twist_pow (l : X.dim < n) : (1 - twist g : ClassSpace X R →L[ℝ] _) ^ n = 0 := by
  simpa using congr(Line.val $((Log.pow_eq_zero_iff (unipotent R g)).1 (log_pow_eq_zero_of_dim_lt g l)))

theorem chern_pow (l : X.dim < n) : (chern g : ClassSpace X R →L[ℝ] _) ^ n = 0 := by simpa using congr(Line.val $(log_pow_eq_zero_of_dim_lt (R := R) g l))
theorem isNilpotent_chern : IsNilpotent (chern g : ClassSpace X R →L[ℝ] _) := ⟨_, chern_pow g (Nat.lt_succ_self _)⟩

theorem chern_eq_sum (l : X.dim ≤ n) : (chern g : ClassSpace X R →L[ℝ] _) = -∑ j ∈ range n, (j + 1 : ℝ)⁻¹ • (1 - twist g) ^ (j + 1) := by
  unfold chern; exact Log.unipotentLog_eq_sum (one_sub_twist_pow g (Nat.lt_succ_of_le l))

theorem twist_eq_sum (l : X.dim < n) : (twist g : ClassSpace X R →L[ℝ] _) = ∑ j ∈ range n, (j.factorial : ℝ)⁻¹ • chern g ^ j := by
  have : ∑ j ∈ range n, _ • lg R g ^ j = _ := Log.exp_unipotentLog ((Log.pow_eq_zero_iff (unipotent R g)).1 (log_pow_eq_zero_of_dim_lt g l))
  simpa using congr(Line.val $this).symm

@[simp] theorem chern_add : (chern (g + h) : ClassSpace X R →L[ℝ] _) = chern g + chern h := by simp only [← val_log_eq_chern, map_add]
@[simp] theorem chern_zero : (chern 0 : ClassSpace X R →L[ℝ] _) = 0 := by simp only [← val_log_eq_chern, map_zero]
@[simp] theorem chern_neg : (chern (-g) : ClassSpace X R →L[ℝ] _) = -chern g := by simp only [← val_log_eq_chern, map_neg]
@[simp] theorem chern_sub : (chern (g - h) : ClassSpace X R →L[ℝ] _) = chern g - chern h := by simp only [← val_log_eq_chern, map_sub]

theorem chern_nsmul (n : ℕ) : (chern (n • g) : ClassSpace X R →L[ℝ] _) = (n : ℝ) • chern g := by simp only [← val_log_eq_chern, map_nsmul, Nat.cast_smul_eq_nsmul]
theorem chern_zsmul (n : ℤ) : (chern (n • g) : ClassSpace X R →L[ℝ] _) = (n : ℝ) • chern g := by simp only [← val_log_eq_chern, map_zsmul, Int.cast_smul_eq_zsmul]

theorem comm_chern {K S : Type} [Field K] {Y : Variety K} [Y.Projective] [Ring S] [Algebra K S] [Norm S] [Neumann S] {g : X.G} {g' : Y.G}
    (T : ClassSpace X R →L[ℝ] ClassSpace Y S) (e : ∀ x, T (twist g x) = twist g' (T x)) (x : ClassSpace X R) : T (chern g x) = chern g' (T x) := by
  have pw (n : ℕ) : T (((1 - twist g) ^ n : ClassSpace X R →L[ℝ] _) x) = ((1 - twist g') ^ n : ClassSpace Y S →L[ℝ] _) (T x) := by
    induction n with
    | zero => rfl
    | succ n ih => 
      rw [pow_succ', pow_succ']
      exact (T.map_sub ..).trans (congrArg₂ _ ih ((e _).trans (congrArg _ ih)))
  simp only [chern_eq_sum g (le_max_left _ Y.dim), chern_eq_sum g' (le_max_right X.dim _), neg_apply, _root_.sum_apply, smul_apply, map_neg, map_sum, map_smul, pw]

theorem twist_chern : twist h (chern g x) = chern g (twist h x) := comm_chern _ (by simp [add_comm]) x
theorem commute_chern : Commute (chern g : ClassSpace X R →L[ℝ] _) (chern h) := by simpa using (Commute.all (lg R g) (lg R h)).map Line.val

@[simp] theorem pull_chern (f : Map Y X) [f.Linear] [f.FiniteTor] : pull f (chern g x) = chern (f.deg g) (pull f x) :=
  comm_chern _ (pull_twist f g) x

theorem push_chern (f : Map Y X) [f.Linear] (y : ClassSpace Y R) : push f (chern (f.deg g) y) = chern g (push f y) := comm_chern _ (push_twist f g) y

theorem exists_todd (n : ℕ) : ∃ p q : Polynomial ℝ, p.coeff 0 = 1 ∧ q.coeff 0 = 1 ∧ ∀ (k : Type) [Field k] (X : Variety k) [X.Projective]
    (R : Type) [Ring R] [Algebra k R] [Norm R] [Neumann R] (g : X.G), X.dim ≤ n →
      (1 - twist (-g) : ClassSpace X R →L[ℝ] _) = chern g * p.aeval (chern g) ∧ (chern g : ClassSpace X R →L[ℝ] _) = (1 - twist (-g)) * q.aeval (chern g) := by
  obtain ⟨p, q, a, b, h⟩ := Log.exists_todd.{1} n
  refine ⟨p, q, a, b, fun k _ X _ R _ _ _ _ g l => (h (A := ClassSpace X R →L[ℝ] ClassSpace X R) (chern_pow g (Nat.lt_succ_of_le l)) ?_).1⟩
  rw [← chern_neg]; exact twist_eq_sum _ (by omega)

theorem exists_unit_chern : ∃ u : (ClassSpace X R →L[ℝ] ClassSpace X R)ˣ, chern g = (1 - twist (-g)) * u.1 ∧ chern g = u.1 * (1 - twist (-g)) :=
  let ⟨u, e⟩ := associated R g
  ⟨u.map (Line.val : Twists X R →ₐ[ℝ] _), by simpa using congr(Line.val $e).symm, by simpa using congr(Line.val $((mul_comm ..).trans e)).symm⟩

theorem chern_eq_zero_iff : chern g x = 0 ↔ twist (-g) x = x := by
  obtain ⟨u, -, e⟩ := exists_unit_chern (R := R) g
  rw [e, eq_comm (b := x), ← sub_eq_zero (a := x)]
  exact (ContinuousLinearEquiv.ofUnit u).map_eq_zero_iff

theorem chern_pow_eq (l : X.dim ≤ n) : (chern g : ClassSpace X R →L[ℝ] _) ^ n = (1 - twist (-g)) ^ n := by
  obtain ⟨p, q, -, -, h⟩ := Log.exists_todd.{1} n
  refine (h (A := ClassSpace X R →L[ℝ] ClassSpace X R) (chern_pow g (Nat.lt_succ_of_le l)) ?_).2
  rw [← chern_neg]; exact twist_eq_sum _ (by omega)

end GaussianCohomology.ClassSpace
