import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.ModulusChange.EulerFactorCancellation
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Theta.Measure
noncomputable section
set_option linter.unusedSectionVars false
open scoped Classical
namespace ArtinAllFields.EF.Rat.CompressionFaces.FiniteModuleMeasureLift
open ArtinSoluble ArtinSoluble.CA ArtinSoluble.Iwasawa Filter IsLocalRing
open MC (𝔸 co)
open ArtinAllFields.EF.RankInduction₂.Purity₃
variable {p : ℕ} [Fact p.Prime] {B R G Q Q' ι : Type} [CommRing B] [IsCNL B] [CommRing R] [CommGroup G] [TopologicalSpace G] [hG : IsFiniteZpModule p G] [AddCommGroup Q] [AddCommGroup Q'] [Fintype ι]

theorem co_shift (b : B) (h : G) (θ : 𝔸 B G) (U g k) : co (algebraMap B _ b * of _ h * θ) U g k = b * co θ U (g / h) k := by
  rw [co, co, ← smul_eq_mul b, ← (MC.𝕆.isLinear_coeff k).map_smul, IsScalarTower.algebraMap_apply B (MC.𝕆 B), map_mul, map_mul, proj_algebraMap, proj_of]
  simp [Algebra.smul_def, div_eq_inv_mul]

def MemPowerSpan (j : B →+* R) (x : ι → R) (e : ℕ) (r : R) : Prop := ∃ c : ι → B, (∀ i, c i ∈ maximalIdeal B ^ e) ∧ r = ∑ i, j (c i) * x i

structure Tame (j : B →+* R) (x : ι → R) (a : OpenSubgroup G → G → ℤ → R) : Prop where
  add : ModulusChange.Dist a
  mem : ∀ U g k, MemPowerSpan j x 0 (a U g k)
  tail : ∀ U g e, ∀ᶠ k in atBot, MemPowerSpan j x e (a U g k)

theorem rees {j : B →+* R} (inj : Function.Injective j) (x : ι → R) : ∃ k, ∀ e b, MemPowerSpan j x (e + k) (j b) → b ∈ maximalIdeal B ^ e := by
  let _ := j.toAlgebra
  let f := Fintype.linearCombination B x
  obtain ⟨k, h⟩ := (maximalIdeal B).exists_pow_inf_eq_pow_smul ((B ∙ (1 : R)).comap f)
  refine ⟨k, fun e b ⟨c, m, (s : _ = f c)⟩ => ?_⟩
  have := (h (e + k) (by omega)).le (show c ∈ _ from ⟨by rw [pi_eq_sum_univ c]; exact sum_mem fun i _ => Submodule.smul_mem_smul (m i) trivial,
    Submodule.mem_span_singleton.2 ⟨b, (mul_one _).trans s⟩⟩)
  obtain ⟨a, m, t⟩ := Submodule.mem_smul_span_singleton.1 (Submodule.smul_comap_le_comap_smul _ _ _ (Submodule.smul_mono le_rfl inf_le_right this))
  rwa [Nat.add_sub_cancel, inj ((mul_one (j a)).symm.trans (t.trans s.symm))] at m

include hG

theorem dist_lift (φ : Q' →+ Q) {a : OpenSubgroup G → G → Q} (add : ModulusChange.Dist a) (h : ∀ U g, ∃ q, φ q = a U g) : ∃ b : OpenSubgroup G → G → Q', ModulusChange.Dist b ∧ ∀ U g, φ (b U g) = a U g := by
  have (U : OpenSubgroup G) := Fintype.ofFinite (G ⧸ U.toSubgroup)
  choose s hs using h
  obtain ⟨V, anti, bas⟩ : ∃ V : ℕ → OpenSubgroup G, Antitone V ∧ ∀ U, ∃ n, V n ≤ U := ⟨fun n => ⟨_, IsFiniteZpModule.isOpen_range_pow (p := p) G n⟩,
    antitone_nat_of_succ_le fun n _ ⟨y, e⟩ => ⟨y ^ p, by simpa [pow_succ', pow_mul] using e⟩, fun U => (IsFiniteZpModule.exists_pow_mem U).imp fun n h _ ⟨y, e⟩ => e ▸ h y⟩
  choose N hN using bas
  have out {V U : OpenSubgroup G} (le : V ≤ U) (x : G) : ((x : G ⧸ V.toSubgroup).out : G ⧸ U.toSubgroup) = x := QuotientGroup.eq.2 (le (QuotientGroup.eq.1 (QuotientGroup.out_eq' _)))
  let ind (U : OpenSubgroup G) (g x : G) : ℤ := if (x : G ⧸ U.toSubgroup) = g then 1 else 0
  have cut {V U : OpenSubgroup G} (le : V ≤ U) (g) : a U g = ∑ c : G ⧸ V.toSubgroup, ind U g c.out • a V c.out := by
    rw [add V U (Finset.univ.filter fun c => (c.out : G ⧸ U.toSubgroup) = g) g (by simp [out le]), Finset.sum_filter]; simp [ind]
  let J (n) (r : G → G) : (G → ℤ) →+ Q' := .mk' (fun f => ∑ c : G ⧸ (V n).toSubgroup, f (r c.out) • s (V n) c.out) (by simp [add_smul, Finset.sum_add_distrib])
  obtain ⟨I, zero, succ⟩ : ∃ I : ℕ → (G → ℤ) →+ Q', I 0 = J 0 id ∧ ∀ n f, I (n + 1) f = I n f + (J (n + 1) id f - J (n + 1) (fun x => (x : G ⧸ (V n).toSubgroup).out) f) :=
    ⟨Nat.rec (J 0 id) fun n I => I + (J (n + 1) id - J (n + 1) fun x => (x : G ⧸ (V n).toSubgroup).out), rfl, fun _ _ => rfl⟩
  have val (n f) : φ (I n f) = φ (J n id f) := by
    induction n with
    | zero => rw [zero]
    | succ n ih =>
      rw [succ, φ.map_add, φ.map_sub, ih, add_comm, sub_add, sub_eq_self, sub_eq_zero]
      simp only [J, AddMonoidHom.mk'_apply, map_sum, map_zsmul, hs, cut (anti n.le_succ), Finset.smul_sum]
      rw [Finset.sum_comm]; simp [ind]
  have ev (U) (n) (l : N U ≤ n) (g) : I (N U) (ind U g) = I n (ind U g) := by
    induction n, l using Nat.le_induction with
    | base => rfl
    | succ n l ih => rw [succ, ih]; simp only [J, AddMonoidHom.mk'_apply, ind, out ((anti l).trans (hN U)), id, sub_self, add_zero]
  refine ⟨fun U g => I (N U) (ind U g), fun U U' t g h => ?_, fun U g => by rw [val, cut (hN U)]; simp only [J, AddMonoidHom.mk'_apply, map_sum, map_zsmul, hs, id]⟩
  simp only [ev U _ (le_max_left _ (N U')), ev U' _ (le_max_right (N U) _), ← map_sum]
  exact congrArg _ (funext fun x => by simp [ind, h])

variable {j : B →+* R} {x : ι → R} {a : OpenSubgroup G → G → ℤ → R} (h : Tame j x a)
include h

theorem Tame.exists_rep : ∃ μ : ι → 𝔸 B G, ∀ U g k, a U g k = ∑ i, j (co (μ i) U g k) * x i := by
  obtain ⟨b, add, e⟩ := dist_lift (.mk' (fun (q : ι → MC.𝕆 B) k => ∑ i, j ((q i).coeff k) * x i) fun _ _ => funext fun k => by
    simp [(MC.𝕆.isLinear_coeff k).map_add, add_mul, Finset.sum_add_distrib]) h.add fun U g => by
      choose c m e using fun k : ℤ => Nat.findGreatest_spec (P := (MemPowerSpan j x · (a U g k))) (Nat.zero_le k.natAbs) (h.mem U g k)
      choose q hq using fun i => (MC.𝕆.exists_iff (c := (c · i))).2 fun n => ((h.tail U g n).and (eventually_le_atBot (-n : ℤ))).mono fun k h =>
        Ideal.pow_le_pow_right (Nat.le_findGreatest (by omega) h.1) (m k i)
      exact ⟨q, funext fun k => by simp only [AddMonoidHom.mk'_apply, hq, e]⟩
  choose μ hμ using fun i => (add.map (LinearMap.proj (R := MC.𝕆 B) i)).exists_meas
  exact ⟨μ, fun U g k => by simp only [co, hμ, ← e]; rfl⟩

theorem Tame.exists_meas (inj : Function.Injective j) {K : R} {b : OpenSubgroup G → G → ℤ → B} (e : ∀ U g k, j (b U g k) = K * a U g k) : ∃ μ : 𝔸 B G, ∀ U g k, co μ U g k = b U g k := by
  obtain ⟨n, r⟩ := rees inj (K * x ·)
  obtain ⟨μ, k⟩ := Tame.exists_rep (j := .id B) (x := fun _ : Unit => 1) (a := b) ⟨fun U V s g m => funext fun k => inj (by simp [e, h.add U V s g m, Finset.mul_sum]),
    fun U g k => ⟨fun _ => b U g k, by simp⟩, fun U g l => (h.tail U g (l + n)).mono fun k ⟨c, m, s⟩ =>
      ⟨fun _ => b U g k, fun _ => r _ _ ⟨c, m, by simp only [e, s, Finset.mul_sum, mul_left_comm K]⟩, by simp⟩⟩
  exact ⟨μ (), by simp [k]⟩

end ArtinAllFields.EF.Rat.CompressionFaces.FiniteModuleMeasureLift
