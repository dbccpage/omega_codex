import Gln.GaussianModel.FormsAsCovers.Boundary.GoodPrimes.Main
import Gln.GaussianModel.FormsAsCovers.Boundary.GoodPrimes.BoundedHorocycles
import Gln.GaussianModel.FormsAsCovers.Boundary.GoodPrimes.CellDecomposition
import Gln.GaussianModel.FormsAsCovers.Boundary.GoodPrimes.FrameChange
import Gln.GaussianModel.FormsAsCovers.Boundary.UnitHalves.SmallCell

noncomputable section
namespace FormsAsCovers.Boundary.Good
open Grand Grand.Limit FormsAsCovers.Tests Set Filter
universe u
variable {n : ℕ} {P₀ P : Type} [Divisors P₀] {c : P₀ → Chain n} {f : P → P₀} {𝒱 : PointedCone ℝ (P → ℝ)} {h D : P₀ → ℝ} {R : ℝ} {Y : Space P}

def Norms.Ignores {F : Type u} [AddCommGroup F] [Module ℝ F] (ν : Norms P F) (c : P → Chain n) (t : F) : Prop := ∀ w > 0, ∀ x ≠ 0, ν.SmallOnCell (halves c w) t x

variable [HasField n] {S : Support P₀ n} (hY : ∀ u, S.Convex u → u ∘ f ∈ Y.Convex) {g : GL (Fin n) 𝔸}
include hY

theorem Short.eventually_null {d : P₀ → Chain n} (s : Short d R D) (U : HasUnits d) (e : d = fun p => g • c p) (leg : ∀ {w}, 0 < w → Leg S c w) :
    ∀ᶠ T in Y.rich, ∀ {F : Type u} [AddCommGroup F] [Module ℝ F] (ν : Norms P F) e t, ν.Cuts T e → (∀ Z, Small S.chain Z → ν.Null (Z ∘ f) t) →
      ν.Ignores (c ∘ f) t → ν.Null (D ∘ f) t := by
  subst e
  obtain ⟨w₀, hw, K₀, compact, out, φ, mem, supp, C, hC, C', -, le⟩ := s.le_half U
  obtain ⟨φ, rfl⟩ := MulAction.surjective g φ
  have : NeZero n := ⟨Half.dim_ne_zero c⟩
  set K := insert 1 (g⁻¹.1.mulVec '' K₀)
  replace compact : IsCompact K := (compact.image (by fun_prop)).insert 1
  replace out : 0 ∉ K := fun m => m.elim zero_ne_one fun ⟨x, m, e⟩ => out (by rwa [← Tube.mulVec_inv g x, e, Matrix.mulVec_zero] at m)
  have value (x) : (g • φ) (g.1.mulVec x) = φ x := by rw [Test.act_apply, Chain.inv_mulVec_mulVec]
  replace mem (x) : φ x ∈ Icc 0 1 := value x ▸ mem _
  replace supp : Function.support φ ⊆ K := fun x ne => .inr ⟨_, supp ((value x).trans_ne ne), Chain.inv_mulVec_mulVec ..⟩
  have zero : φ 0 = 0 := Function.notMem_support.1 (mt (supp ·) out)
  obtain ⟨w, hw, Z, tiny, change⟩ := exists_half_le (leg hw).units U hw compact mem zero supp
  obtain ⟨H, dom⟩ := (leg hw).exists_dom_compact compact out
  have pos (φ : Test (Fin n) ℝ) (a : ∀ x, 0 ≤ φ x) (b : φ 0 = 0) : 0 ≤ halves (c ∘ f) w φ := fun _ => half_nonneg _ a b
  have dom (φ : Test (Fin n) ℝ) (a : ∀ x, φ x ∈ Icc 0 1) (b : Function.support φ ⊆ K) : Y.Dominates (H ∘ f) (halves (c ∘ f) w φ) :=
    (dom φ b fun x => (abs_of_nonneg (a x).1).trans_le (a x).2).imp (hY _) (hY _)
  have small := (leg hw).small ((tiny.mul C).add ((Tiny.fibre one_ne_zero).mul C')).abs
  filter_upwards [Good.eventually_null.{u} pos compact out (insert_nonempty ..) dom mem supp hC,
    eventually_null_add.{u} (Y.Div.smul_mem C (dom φ mem supp).div) (Y.mem_div (hY _ ⟨0, .zero, (congrArg _ (sub_zero _)).mpr small⟩))
      (smul_nonneg hC (pos φ (mem · |>.1) zero)) fun p => abs_nonneg _] with T cells add F _ _ ν e t cuts fibres ign ε hε
  refine ν.mono (add ν e t cuts (cells ν e t cuts fun x m => ign w hw x (ne_of_mem_of_not_mem m out)) (fibres _ small) ε hε) (fun p => ?_) le_rfl
  refine (le (f p)).trans (le_trans ?_ (add_le_add le_rfl (le_abs_self _)))
  grw [change]
  simp [fibre, mul_add, add_assoc]

theorem rapid_of_ignores (units : HasUnits S.chain) (fixed : ∀ p, (S.chain p).IsFixed) (det : 𝔸.absDet g = 1) (frame : c = fun p => g • S.chain p)
    (U : HasUnits c) (v : IsBase 𝒱 fun p => c (f p)) (d : ∃ H, Dominates H h) (on : OnBoundary 𝒱 (fun p => c (f p)) (h ∘ f)) :
    ∃ 𝒮 : Set (P → ℝ), 𝒮.Countable ∧ 𝒮 ⊆ Y.Div ∧ ∀ᶠ T in Y.rich, ∀ {F : Type u} [AddCommGroup F] [Module ℝ F] (ν : Norms P F) e t, ν.Cuts T e →
      (∀ k : ℕ, ∃ C > 0, ∀ J : ℕ, ν.Sees 𝒱 (fun p => c (f p)) 𝒮 t (2 ^ J)⁻¹ (2 ^ J)⁻¹ (C / (2 ^ J) ^ k)) → (∀ Z, Small S.chain Z → ν.Null (Z ∘ f) t) →
      ν.Ignores (S.chain ∘ f) t → ν.Ignores (fun p => (S.chain (f p)).fieldMirror) t → ν.Rapid 2 (h ∘ f) (majorant ∘ f) t := by
  obtain ⟨E, split, rich⟩ := exists_cuts.{u} (fun u k => hY u (.of_convex k)) U v d on 1 one_lt_two
  refine ⟨(range fun x : ℕ × ℕ × Fin 3 => E x.1 x.2.1 x.2.2 ∘ f) ∩ Y.Div, (countable_range _).mono inter_subset_left, inter_subset_right, ?_⟩
  have all {c d : P₀ → Chain n} {g : GL (Fin n) 𝔸} (U : HasUnits d) (e : d = fun p => g • c p) (leg : ∀ {w}, 0 < w → Leg S c w) :=
    eventually_countable_forall.2 fun x : ℕ × ℕ × Fin 3 =>
      eventually_imp_distrib_left.2 fun s : Short d (2 ^ x.2.1) (E x.1 x.2.1 x.2.2) => Short.eventually_null.{u} hY s U e leg
  have mirror : (fun p => (c p).mirror) = fun p => (𝔸.dualGL g * twist n) • (S.chain p).fieldMirror := by
    simp only [frame, Tube.smul_mirror det, mul_smul, Chain.twist_fmirror]
  filter_upwards [rich, all U frame (Leg.first units fixed), all (units_mirror U) mirror (Leg.second units fixed)]
    with T rich first second F _ _ ν e t cuts decays fibres a b
  refine rich ν e t 1 one_pos cuts fun k l => ?_
  obtain ⟨C, hC, sees⟩ := decays l
  refine ⟨C, hC.le, (split k).mono fun J ⟨split, div⟩ i => ?_⟩
  rw [one_pow, mul_one]
  fin_cases i
  · exact first (k, J, 0) split.first ν e t cuts fibres a _ (by positivity)
  · exact second (k, J, 1) split.second ν e t cuts fibres b _ (by positivity)
  have one : (1 : ℝ) ≤ 2 ^ J := one_le_pow₀ one_le_two
  have mem : (2 ^ J : ℝ)⁻¹ ∈ Icc ((2 ^ J) ^ 1)⁻¹ ((2 ^ J) ^ 1) := by simpa using (inv_le_one_of_one_le₀ one).trans one
  exact sees J _ ⟨⟨(k, J, 2), rfl⟩, div 2⟩ (split.rest _ mem _ mem)

end FormsAsCovers.Boundary.Good
