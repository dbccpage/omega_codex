import Gln.GaussianModel.ArthurParameters.Tower.Lift.ExternalProductClass
import Gln.GaussianModel.ArthurParameters.Tower.Lift.FibreRegularity
import Gln.GaussianModel.ArthurParameters.Tower.CommonAlgebras

namespace ArthurParameters.Tower

open RamanujanBound Variety Spectator Function Module Filter
open Finsupp (linearCombination)

noncomputable section

variable {k : Type} [Field k] {q : ℕ} {𝔏 ℜ : (base k q).Alg}

theorem deg_neg {j : ℤ} (h : j < 0) : (base k q).deg j = ⊥ := eq_bot_iff.2 fun (p : MvPolynomial _ k) m => MvPolynomial.ext p 0 fun d => by_contra fun n =>
  h.not_ge ((Finsupp.sum_nonneg fun _ _ => by simp : 0 ≤ Finsupp.weight (fun _ => (1 : ℤ)) d).trans_eq (m n))

theorem exists_factors {𝔅 : ℕ → (base k q).Alg} {c} (h : ∀ n, Spectator.Bounded (𝔅 n) c) :
    ∃ 𝔏 : (base k q).Alg, Nonneg 𝔏 ∧ Acyclic 𝔏 (1 : ℤ) ∧ ∀ n, Nonempty (Factor 𝔏 (𝔅 n)) := by
  obtain ⟨𝔏, f, bij, F⟩ := exists_sum 𝔅
  refine ⟨𝔏, ⟨fun j l => Mod.eq_bot_of_surjective f bij.2 (eq_bot_iff.2 fun x m => Prod.ext ((deg_neg l).le m.1) (DFinsupp.ext fun n => ?_))⟩, ?_, F⟩
  · have := m.2
    rw [SetLike.mem_coe, Submodule.mem_iInf] at this
    exact ((h n).nonneg j l).le (this n)
  filter_upwards [polarises_base.eventually_good (base k q).O 0, eventually_ge_atTop c] with n good le
  rw [zero_add] at good
  exact ((Mod.good_congr f bij).1 (Mod.good_prod.2 ⟨good, Mod.good_sum.2 fun i => (h i).good _ (show (c : ℤ) ≤ n • (1 : ℤ) by simpa)⟩)).higher

variable [Nonneg 𝔏] [Nonneg ℜ]

abbrev right (N : BimoduleSheaf 𝔏 ℜ) : N.Second ℜ := ⟨N.toRight Nonneg.out, N.right_algebraMap⟩

variable {N : BimoduleSheaf 𝔏 ℜ}

theorem IsSections.finrank_sections {W n N'} (S : IsSections (right N) W n N') (V) (j : ℤ) :
    finrank k ((N'.twist 0).second.sections V j) = finrank k (N.sections V W (j + n)) := by
  let f : (V.ι → N'.mod) →ₗ[k] W.ι → V.ι → N.mod := .pi fun a => (LinearMap.proj a ∘ₗ S.val.restrictScalars k).compLeft _
  have key (x : V.ι → N'.mod) : ((∀ b, x b ∈ N'.mod.deg (j + V.twist + (0 : ℕ) : ℤ)) ∧ ∀ i a, ∑ b, V.e i a b • x b = var k i ^ V.c • x a) ↔
      (∀ a b, f x a b ∈ N.mod.deg (j + n + V.twist + W.twist : ℤ)) ∧ ∀ a, f x a ∈ V.sections N.mod := by
    refine and_congr ((forall_congr' fun b => S.mem.trans ?_).trans forall_comm) ((forall_congr' fun i => .trans ?_ (forall_congr' fun _ => funext_iff.symm)).trans forall_comm)
    · rw [show (j + V.twist + (0 : ℕ) + n : ℤ) = j + n + V.twist by omega]; rfl
    refine (forall_congr' fun b => S.injective.eq_iff.symm.trans (funext_iff.trans (forall_congr' fun a => ?_))).trans forall_comm
    rw [← algebraMap_smul 𝔏.B (var k i ^ V.c), map_pow]
    simp only [map_sum, map_smul, Finset.sum_apply]; rfl
  refine (Submodule.equivMapOfInjective f (fun _ _ e => funext fun b => S.injective (funext fun a => congrFun₂ e a b)) _).finrank_eq.trans
    (congrArg (fun S : Submodule k _ => finrank k S) ((Submodule.map_span ..).trans (congrArg _ (Set.ext fun y => ⟨?_, fun h => ?_⟩))))
  · rintro ⟨x, h, rfl⟩
    exact ⟨((key x).1 h).1, ((key x).1 h).2, fun i a b => (S.range.1 ⟨x b, rfl⟩ i a).trans (by rw [← algebraMap_smul 𝔏.B, map_pow]; rfl)⟩
  · choose x e using fun b => (S.range (x := (y · b))).2 fun i a => (h.2.2 i a b).trans (by rw [← algebraMap_smul 𝔏.B (var k i ^ _), map_pow]; rfl)
    obtain rfl : f x = y := funext₂ fun a b => congrFun (e b) a
    exact ⟨x, (key x).2 ⟨h.1, h.2.1⟩, rfl⟩

theorem linearCombination_extra {α : Type*} (f : α → ℕ → ℝ) (θ : α →₀ ℝ) :
    linearCombination ℝ (fun W => extra q (f W)) θ = extra q fun s => linearCombination ℝ (f · s) θ := by
  refine (Finsupp.apply_linearCombination ℝ (extra q) f θ).symm.trans (congrArg _ (funext fun s => Finsupp.apply_linearCombination ℝ (.proj s) f θ))

theorem exists_dual (cost : ℕ) {w : Bundle 𝔏 →₀ ℝ} {θ : Bundle ℜ →₀ ℝ} {v : ℝ}
    (h : ∀ᶠ j : ℤ in atTop, (w.sum fun V a => θ.sum fun W a' => a * a' * finrank k (N.sections V W j)) = v) :
    ∀ᶠ n in atTop, ∀ N' : _ → ℕ → _, (∀ W ∈ θ.support, ∀ s, Nonempty (IsSections (right N) W ((s + 1) * n) (N' W s))) →
      linearCombination ℝ (fun W => extra q fun s => linearCombination ℝ (euler ((N' W s).twist 0) cost) w) θ = v := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_forall_ge_atTop.2 h)] with n h N' S
  unfold euler
  simp only [linearCombination_extra]
  refine (congrArg _ (funext fun s => (congrArg _ (funext fun t => ?_)).trans (extra_const q v))).trans (extra_const q v)
  rw [← h (((t + 1) * start k q cost : ℕ) + ((s + 1) * n : ℕ)) (mod_cast le_add_left (Nat.le_mul_of_pos_left _ s.succ_pos)), Finsupp.sum_comm]
  refine Finset.sum_congr rfl fun W m => (Finset.mul_sum ..).trans (Finset.sum_congr rfl fun V _ => ?_)
  dsimp only
  rw [← (S W m s).some.finrank_sections]; exact (mul_left_comm (θ W) (w V) _).trans (mul_assoc ..).symm

theorem eventually_sections (N : BimoduleSheaf 𝔏 ℜ) (θ : Bundle ℜ →₀ ℝ) :
    ∀ᶠ n in atTop, ∃ N' : _ → ℕ → _, ∀ W ∈ θ.support, ∀ s, Nonempty (IsSections (right N) W ((s + 1) * n) (N' W s)) := by
  filter_upwards [θ.support.eventually_all.2 fun W _ => eventually_ge_atTop (start k q W.c)] with n le
  have : Nonempty _ := ⟨N.toSheaf⟩
  choose! N' S using fun W m (s : ℕ) => (exists_sections k q W.c).choose_spec (right N) W le_rfl ((s + 1) * n) ((le W m).trans (Nat.le_mul_of_pos_left _ s.succ_pos))
  exact ⟨N', S⟩

end

end ArthurParameters.Tower
