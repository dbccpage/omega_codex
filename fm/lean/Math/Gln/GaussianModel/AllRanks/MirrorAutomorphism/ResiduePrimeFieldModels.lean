import Gln.GaussianModel.AllRanks.MirrorAutomorphism.PolynomialMatrixAction
import Gln.GaussianModel.AllRanks.AmbientModel.ResidueFields.Main
import Gln.GaussianModel.AllRanks.AmbientModel.FrameIndependence

namespace Grand
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms.Planes Filter Topology Polynomial Finset Mirror
open GaussianFoundations.Motives (Qbar)
noncomputable section

variable {τ : Scale} {L : Lin} [World L] {W : AllFields τ L} {p : Nat.Primes} {Q : Width (deepScale τ p)} {𝕜 : Residue W p} {o o' : ZMod p → ℝ} {v w : ℝ}

instance {num} : AllIntegers (Residue.Moderate τ (p := p) num) := ⟨Residue.moderate_int⟩

namespace Mirror

theorem ratio_of_N {Q : Width τ} [Q.Linear] {n t} (pos : 0 < Q.scale) (h : (Width.N τ).Ratio n t) : Q.Ratio n (t / Q.scale) :=
  (h.div Q.ratio_scale pos.ne').congr fun i => div_div_div_cancel_right₀ ((Width.N τ).cast_pos i).ne' ..

def depth (i : deepScale τ p) : ℕ := i.1 * τ.N i.2

theorem killed (𝕜 : Residue W p) : Killed 𝕜.ordinary fun i => (p : ℕ) ^ depth i := fun _ F => by
  have n := Residue.null_of_dvd (num := 𝕜.num) (τ := τ) (x := fun i => (p : ℕ) ^ depth i) (.of_forall fun _ => dvd_rfl)
  exact ⟨n.1, (F.act_eq (.scalar n.1)).trans (𝕜.act_null _ (.scalar n))⟩

theorem ratio_depth : (Width.N (deepScale τ p)).Ratio depth 0 := by
  have t : Tendsto (fun i : deepScale τ p => i.1) (deepScale τ p).𝒰 atTop := fun _ h =>
    Scale.eventually_outer.2 (Eventually.mono (Nat.hyperfilter_le_atTop h) fun _ m => .of_forall fun _ => m)
  refine ((tendsto_pow_const_div_const_pow_of_one_lt 1 (r := p) (mod_cast p.2.one_lt)).comp t).congr fun i => ?_
  change _ = ((i.1 * τ.N i.2 : ℕ) / ((p : ℕ) ^ i.1 * τ.N i.2 : ℕ) : ℝ)
  simp [mul_div_mul_right, (τ.N_pos i.2).ne']

variable (Q) in
def equation (o : ZMod p → ℝ) (i : deepScale τ p) : ℤ[X] := ∏ j, (X - C (j.val : ℤ)) ^ Q.len (o j) i

theorem map_equation : (fun i => (equation Q o i).map (Int.castRingHom Qbar)) = Q.equation univ (fun j : ZMod p => j.val) o := by
  simp only [equation, Polynomial.map_prod, Polynomial.map_pow, Polynomial.map_sub, map_X, Polynomial.map_natCast, map_natCast]; rfl

theorem monic_equation (i) : (equation Q o i).Monic := monic_prod_of_monic _ _ fun _ _ => (monic_X_sub_C _).pow _

theorem sum_len_le {α : Type} {S : Finset α} {o : α → ℝ} (z : 0 ≤ o) {m : ℕ} (l : ∑ j ∈ S, o j ≤ m) (i) : ∑ j ∈ S, Q.len (o j) i ≤ m * Q i := by
  rw [← Nat.cast_le (α := ℝ)]; push_cast
  grw [← l, sum_mul]
  exact sum_le_sum fun j _ => Nat.floor_le (mul_nonneg (z j) (by simp))

theorem fits (z : 0 ≤ o) (l : ∑ j, o j ≤ 1) : Fits Q (equation Q o) := ⟨monic_equation, .of_forall fun i => by
  rw [equation, natDegree_prod_of_monic _ _ fun _ _ => (monic_X_sub_C _).pow _]
  simpa only [natDegree_pow, natDegree_X_sub_C, mul_one, one_mul] using sum_len_le (Q := Q) (S := univ) (m := 1) z (by simpa) i⟩

theorem isMonic_equation [Q.Linear] (z : 0 ≤ o) :
    IsMonic (Residue.Moderate τ 𝕜.num) Q (fun i => (equation Q o i).map (Int.castRingHom Qbar)) (∑ j, o j) :=
  map_equation ▸ .equation (fun _ _ => .nat _) fun j _ => z j

end Mirror

def Residue.Has (𝕜 : Residue W p) (s : Qbar) (j : ZMod p) : Prop := ‖𝕜.num (j.val - s)‖ < 1

theorem Residue.norm_intCast (𝕜 : Residue W p) (a : ℤ) : ‖𝕜.num a‖ = ‖(a : ℚ_[p])‖ := by
  rw [map_intCast, ← map_intCast (algebraMap ℚ_[p] (PadicAlgCl p)), norm_algebraMap']

theorem Residue.norm_natCast_le (𝕜 : Residue W p) (a : ℕ) : ‖𝕜.num a‖ ≤ 1 := by
  simpa using (𝕜.norm_intCast a).trans_le (Padic.norm_int_le_one _)

theorem Residue.has_int (𝕜 : Residue W p) (a : ℤ) : 𝕜.Has a a := by
  have := 𝕜.norm_intCast ((a : ZMod p).val - a)
  rw [Int.cast_sub, Int.cast_natCast] at this
  rw [Has, this, Padic.norm_intCast_lt_one_iff, ← ZMod.intCast_zmod_eq_zero_iff_dvd]; simp

namespace Ordinary.Frame
variable (F : 𝕜.ordinary.Frame Q)

def residueOrderPolys (w : ℝ) (o : ZMod p → ℝ) : 𝕜.k.Sub Unit := F.model w univ (fun j : ZMod p => j.val) o

variable [Q.Linear]

theorem on_residueOrderPolys : On F.sites (F.residueOrderPolys w o) := F.on_model fun _ _ => .nat _

theorem on_polys_unit : On F.sites (F.polys Unit w) := by simpa [residueOrderPolys] using F.on_residueOrderPolys (w := w) (o := 0)

theorem residueOrderPolys_mono (l : v ≤ w) (h : o' ≤ o) : F.residueOrderPolys v o ≤ F.residueOrderPolys w o' := F.model_mono (fun _ _ => .nat _) l fun j _ => h j

theorem rk_residueOrderPolys (z : 0 ≤ o) : rk (F.residueOrderPolys w o) = max (min w 1 - ∑ j, o j) 0 := by
  simp only [residueOrderPolys, F.rk_model_eq fun (j : ZMod p) (_ : j ∈ univ) => .nat j.val, fun j => max_eq_left (b := (0 : ℝ)) (z j)]

theorem mem_residueOrderPolys_one {x} : x ∈ F.residueOrderPolys 1 o ↔ F.rem Unit (fun i => (equation Q o i).map (Int.castRingHom Qbar)) x = 0 := by
  rw [residueOrderPolys, Acts.model, Acts.mem_multiples_iff, F.polys_eq_top (by simp), map_equation]; simp

theorem model_eq_residueOrderPolys (pos : 0 < Q.scale) {α : Type} {S : Finset α} {s ψ} {a : α → ZMod p} (h : ∀ t ∈ S, 𝕜.Has (s t) (a t)) :
    F.model w S s ψ = F.residueOrderPolys w fun j => ∑ t ∈ S with a t = j, max (ψ t) 0 := by
  rw [residueOrderPolys, F.model_merge (fun _ _ => .nat _) (by simp) (by simp), F.model_max]
  exact 𝕜.motion F pos fun t m => ⟨𝕜.norm_natCast_le _, h t m⟩

theorem exists_affine (pos : 0 < Q.scale) {a : ZMod p} (n : a ≠ 0) (b : ZMod p) : ∃ u : 𝕜.k.Map Unit Unit, Function.Bijective u ∧ On F.sites u.graph ∧
    ∀ w o, u.image (F.residueOrderPolys w o) = F.residueOrderPolys w fun j => o (a * j + b) := by
  have d := Residue.distinct_of_norm (τ := τ) (num := 𝕜.num) (c := (a.val : ℤ)) (c' := 0) (by
    rw [sub_zero, 𝕜.norm_intCast]
    refine (Padic.norm_int_le_one _).antisymm (not_lt.1 ?_)
    rw [Padic.norm_intCast_lt_one_iff, ← ZMod.intCast_zmod_eq_zero_iff_dvd]; simpa)
  rw [Distinct, sub_zero, Int.cast_natCast] at d
  refine ⟨F.affine Unit a.val b.val, F.bijective_affine d.1 (.nat _) d.2 (.nat _),
    F.hasMap_op _ _ fun _ _ => F.on_act ((IsOper.affine (.nat _) (.nat _)).block.part ..), fun w o => ?_⟩
  rw [residueOrderPolys, residueOrderPolys, ← F.image_affine_model (c := b.val) (ψ := fun j => o (a * j + b)) (fun _ _ => .nat _) d.1 (.nat _) d.2 (.nat _)]
  conv_lhs => rw [← map_univ_equiv ((Equiv.mulLeft₀ a n).trans (.addRight b)), F.model_finsetMap]
  refine congrArg _ (𝕜.motion F pos fun j _ => ⟨𝕜.norm_natCast_le _, ?_⟩).symm
  simpa [Residue.Has] using 𝕜.has_int (a.val * j.val + b.val)

end Ordinary.Frame
end
end Grand
