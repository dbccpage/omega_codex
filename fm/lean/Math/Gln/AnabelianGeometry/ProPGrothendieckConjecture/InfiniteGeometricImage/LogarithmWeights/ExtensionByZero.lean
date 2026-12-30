import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.PlaneStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.LogarithmWeights.WeightParts
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.Logarithms.IndexOperator
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.Logarithms.LogarithmAction

noncomputable section
namespace ProPGrothendieck.SO.P
open PowerSeries ProPGrothendieck.VirtuallySolubleAction ProPGrothendieck.IR Filter Topology
open ProPGrothendieck.HyperbolicCurves (lg lw)
variable {p : ℕ} [Fact p.Prime]
scoped instance tR : TopologicalSpace (PolynomialPowerSeries ℂ_[p]⟦X⟧) := .induced (fun f (a : ℕ × ℕ × ℕ) => cf a.1 a.2.1 a.2.2 f) inferInstance
theorem continuous_iff_continuous_cf {T : Type} [TopologicalSpace T] {c : T → PolynomialPowerSeries ℂ_[p]⟦X⟧} : Continuous c ↔ ∀ i n j, Continuous (cf i n j ∘ c) := continuous_induced_rng.trans (continuous_pi_iff.trans ⟨fun h i n j => h (i, n, j), fun h _ => h _ _ _⟩)
theorem tendsto_iff_tendsto_cf {T : Type} {l : Filter T} {c : T → PolynomialPowerSeries ℂ_[p]⟦X⟧} {a} : Tendsto c l (𝓝 a) ↔ ∀ i n j, Tendsto (fun t => cf i n j (c t)) l (𝓝 (cf i n j a)) := by
  rw [nhds_induced, tendsto_comap_iff, tendsto_pi_nhds]; exact ⟨fun h i n j => h (i, n, j), fun h _ => h _ _ _⟩
@[fun_prop] theorem continuous_cf₂ (i n j) : Continuous (cf (k := ℂ_[p]) i n j) := continuous_iff_continuous_cf.1 continuous_id i n j
scoped instance polynomialPowerSeries_t2Space : T2Space (PolynomialPowerSeries ℂ_[p]⟦X⟧) := IsEmbedding.t2Space ⟨⟨rfl⟩, fun _ _ h => polynomialPowerSeries_coeff_ext fun i n j => congrFun h (i, n, j)⟩
scoped instance polynomialPowerSeries_isTopologicalRing : IsTopologicalRing (PolynomialPowerSeries ℂ_[p]⟦X⟧) where
  continuous_add := continuous_iff_continuous_cf.2 fun i n j => by simp only [Function.comp_def, polynomialPowerSeries_coeff_add]; fun_prop
  continuous_mul := continuous_iff_continuous_cf.2 fun i n j => by simp only [Function.comp_def, polynomialPowerSeries_coeff_mul]; fun_prop
  continuous_neg := continuous_iff_continuous_cf.2 fun i n j => by simp only [Function.comp_def, polynomialPowerSeries_coeff_neg]; fun_prop
variable {Q : Type} [Group Q] [TopologicalSpace Q] {U : Subgroup Q} {E c c' : U → PolynomialPowerSeries ℂ_[p]⟦X⟧} {K G : Subgroup (MulAut Q)} {φ : Q → ℂ_[p]}
theorem mem_planeCocycles_iff : c ∈ PlaneCocycles E ↔ Continuous c ∧ ∀ y z, c (y * z) = c y + E y * c z := ⟨fun m => by
  induction m using Submodule.span_induction with
  | mem c h => exact ⟨continuous_iff_continuous_cf.2 h.1, h.2⟩
  | zero => exact ⟨continuous_const, by simp⟩
  | add a b _ _ u v => exact ⟨u.1.add v.1, fun y z => by simp only [Pi.add_apply, u.2, v.2]; ring⟩
  | smul f a _ u => exact ⟨u.1.const_smul f, fun y z => by simp only [Pi.smul_apply, smul_eq_mul, u.2]; ring⟩, fun h => Submodule.subset_span ⟨continuous_iff_continuous_cf.1 h.1, h.2⟩⟩
omit [TopologicalSpace Q] in
def xt (i n j : ℕ) : (U → PolynomialPowerSeries ℂ_[p]⟦X⟧) →ₗ[ℂ_[p]] Q → ℂ_[p] := Function.ExtendByZero.linearMap _ Subtype.val ∘ₗ (kc i n j).compLeft U
omit [TopologicalSpace Q]
theorem extendByZero_eq_extend (i n j) : xt i n j c = Function.extend Subtype.val (cf i n j ∘ c) 0 := rfl
theorem extendByZero_apply_coe₂ (i n j) (y : U) : xt i n j c y = cf i n j (c y) := Subtype.val_injective.extend_apply _ _ _
theorem extendByZero_apply_of_not_mem₂ (i n j) {y} (h : y ∉ U) : xt i n j c y = 0 := Function.extend_apply' _ _ _ fun ⟨z, e⟩ => h (e ▸ z.2)
theorem xt_mul_eq_sum_antidiagonal (f : PolynomialPowerSeries ℂ_[p]⟦X⟧) (i n j) : xt i n j (f • c) = ∑ e ∈ Finset.HasAntidiagonal.antidiagonal j, ∑ b ∈ Finset.HasAntidiagonal.antidiagonal n, ∑ a ∈ Finset.HasAntidiagonal.antidiagonal i, cf a.1 b.1 e.1 f • xt a.2 b.2 e.2 c := funext fun y => by
  by_cases h : y ∈ U
  · lift y to U using h
    simp [extendByZero_apply_coe₂, polynomialPowerSeries_coeff_mul]
  · simp [extendByZero_apply_of_not_mem₂ _ _ _ h]
variable (p K) in
def Fn : ℕ → Submodule ℂ_[p] (Q → ℂ_[p])
  | 0 => ⊥
  | n + 1 => ⨅ k ∈ K, (Fn n).comap (LinearMap.funLeft _ _ k - 1)
theorem mem_differenceFiltration_succ {n} : φ ∈ Fn p K (n + 1) ↔ ∀ k ∈ K, φ ∘ k - φ ∈ Fn p K n := by simp only [Fn, Submodule.mem_iInf]; rfl
theorem isClosed_differenceFiltration (n) : IsClosed (Fn p K n : Set (Q → ℂ_[p])) := by
  induction n with
  | zero => exact isClosed_singleton
  | succ n i =>
    rw [show (Fn p K (n + 1) : Set (Q → ℂ_[p])) = ⋂ k ∈ K, (fun φ => φ ∘ k - φ) ⁻¹' Fn p K n from Set.ext fun _ => mem_differenceFiltration_succ.trans (by simp)]
    exact isClosed_biInter fun k _ => i.preimage (by fun_prop)
theorem normality_property {g : MulAut Q} (h : g ∈ Subgroup.normalizer (K : Set _)) {n} (m : φ ∈ Fn p K n) : φ ∘ g ∈ Fn p K n := by
  induction n generalizing φ with
  | zero => obtain rfl : φ = 0 := m; rfl
  | succ n i => exact mem_differenceFiltration_succ.2 fun k o => by convert i (mem_differenceFiltration_succ.1 m _ ((Subgroup.mem_normalizer_iff.1 h k).1 o)) using 1; ext; simp
theorem monotone_differenceFiltration : Monotone (Fn p K) := monotone_nat_of_le_succ fun _ _ m => mem_differenceFiltration_succ.2 fun _ o => sub_mem (normality_property (K.le_normalizer o) m) m
theorem words_kill_iff_extendByZero_mem (h : ∀ k ∈ K, ∀ y, k y ∈ U ↔ y ∈ U) (n) : (∀ l : List (U → U), l.length = n → (∀ k' ∈ l, ∃ k ∈ K, ∀ y, (k' y : Q) = k y) → l.foldr (fun k b => b ∘ k - b) c = 0) ↔ ∀ i m j, xt i m j c ∈ Fn p K n := by
  induction n generalizing c with
  | zero => exact ⟨fun o i m j => by rw [show c = 0 from o [] rfl nofun, map_zero]; rfl, fun o l e _ => by
      rw [List.length_eq_zero_iff.1 e]; exact funext fun y => polynomialPowerSeries_coeff_ext fun i m j => (extendByZero_apply_coe₂ ..).symm.trans ((congrFun (o i m j) y).trans polynomialPowerSeries_coeff_zero.symm)⟩
  | succ n I =>
    have e (k) (o : k ∈ K) (k' : U → U) (q : ∀ y, (k' y : Q) = k y) (i m j) : xt i m j (c ∘ k' - c) = xt i m j c ∘ k - xt i m j c := by
      rw [map_sub]; congr 1; ext y
      by_cases w : y ∈ U
      · lift y to U using w
        rw [Function.comp, ← q, extendByZero_apply_coe₂, extendByZero_apply_coe₂]; rfl
      · rw [Function.comp, extendByZero_apply_of_not_mem₂ _ _ _ w, extendByZero_apply_of_not_mem₂ _ _ _ (mt (h k o y).1 w)]
    refine ⟨fun o i m j => mem_differenceFiltration_succ.2 fun k w => e k w (fun y => ⟨_, (h k w y).2 y.2⟩) (fun _ => rfl) i m j ▸ I.1 (fun l a b => ?_) i m j, fun o l a b => ?_⟩
    · simpa using o (l ++ [fun y => ⟨_, (h k w y).2 y.2⟩]) (by simp [a]) fun x y => (List.mem_append.1 y).elim (b x) fun y => ⟨k, w, by rw [List.mem_singleton.1 y]; exact fun _ => rfl⟩
    · obtain rfl | ⟨l, k', rfl⟩ := l.eq_nil_or_concat'
      · cases a
      obtain ⟨k, w, q⟩ := b k' (by simp)
      simpa using I.2 (fun i m j => e k w k' q i m j ▸ mem_differenceFiltration_succ.1 (o i m j) k w) l (by simpa using a) fun x y => b x (by simp [y])
variable [TopologicalSpace Q]
theorem mem_Fk_iff (h : ∀ k ∈ K, ∀ y, k y ∈ U ↔ y ∈ U) {n} : c ∈ WordKilledCocycles K E n ↔ c ∈ PlaneCocycles E ∧ ∀ i m j, xt i m j c ∈ Fn p K n := ⟨fun m => by
  induction m using Submodule.span_induction with
  | mem c o => exact ⟨o.1, (words_kill_iff_extendByZero_mem h n).1 o.2⟩
  | zero => exact ⟨zero_mem _, fun _ _ _ => by rw [map_zero]; exact zero_mem _⟩
  | add a b _ _ u v => exact ⟨add_mem u.1 v.1, fun i m j => by rw [map_add]; exact add_mem (u.2 ..) (v.2 ..)⟩
  | smul f a _ u => exact ⟨Submodule.smul_mem _ _ u.1, fun i m j => by rw [xt_mul_eq_sum_antidiagonal]; exact sum_mem fun _ _ => sum_mem fun _ _ => sum_mem fun _ _ => Submodule.smul_mem _ _ (u.2 ..)⟩, fun o => Submodule.subset_span ⟨o.1, (words_kill_iff_extendByZero_mem h n).2 o.2⟩⟩
theorem preserves_and_fixes_forms_of_trivial_on_homology {k} (m : k ∈ HomologyTrivialStabilizer p G U) : (∀ y, k y ∈ U ↔ y ∈ U) ∧ ∀ l : Q → ℂ_[p], SurfaceGroupOuterActions.C.IsZeroExtendedHom U l → l ∘ k = l := by
  have := m.2
  clear m
  induction this using Subgroup.closure_induction with
  | mem k h => exact h
  | one => exact ⟨fun _ => .rfl, fun _ _ => rfl⟩
  | mul a b _ _ u v => exact ⟨fun y => (u.1 _).trans (v.1 y), fun l h => (congrArg (· ∘ b) (u.2 l h)).trans (v.2 l h)⟩
  | inv a _ u => exact ⟨fun y => by simpa using (u.1 (a⁻¹ y)).symm, fun l h => funext fun y => by simpa using (congrFun (u.2 l h) (a⁻¹ y)).symm⟩
theorem log_pow_eq_smul (hl : LogarithmsOnPolynomialFunctions) : VirtuallySolubleAction.ForAllFrattiniTrivialCompactGroups fun p _ Q _ _ _ G => ∀ k ∈ G, ∀ (φ : Q → ℂ_[p]) (m : ℕ), IsPolynomialAlongLayer φ → lg (k ^ m) φ = (m : ℂ_[p]) • lg k φ := by
  intro p _ Q _ _ _ _ _ _ g a b G₀ h1 h2 h3 h4 h5 E _ _ _ _ κ h6 h7 k o φ m q
  obtain ⟨W, ρ, L, w1, w2, w3, w4, -⟩ := hl p Q g a b G₀ h1 h2 h3 h4 h5 E κ h6 h7 {φ} (by simpa using q)
  generalize κ.range = G at *
  let r : Gᵐᵒᵖ →* Module.End ℂ_[p] W := ⟨⟨fun k => ρ k.unop, LinearMap.ext fun φ => Subtype.ext (w4 _ _).1⟩, fun k l => LinearMap.ext fun φ => Subtype.ext (by
    change (ρ _ φ).1 = (ρ _ (ρ _ φ)).1
    rw [(w4 _ _).1, (w4 _ _).1, (w4 _ _).1]; rfl)⟩
  have := congrArg (fun A => (A ⟨φ, w1 φ (by simp)⟩).1) ((iiL_of_tendsto_pointwise r (fun k => L k.unop) (fun k φ => tendsto_subtype_rng.2 (tendsto_pi_nhds.2 fun y => by
    rw [(w4 _ _).2.1]
    refine ((w4 _ φ).2.2 y).congr fun n => ?_
    change _ = _ * ((ρ _ φ).1 y - _)
    rw [(w4 _ _).1]; rfl)) (.op ⟨k, o⟩)).1 m)
  simpa [(w4 _ _).2.1] using this
variable [IsTopologicalGroup Q] (H : AdK p G)
include H
theorem log_mem_of_isClosed {k} (m : k ∈ G) (q : IsPolynomialAlongLayer φ) {S : Submodule ℂ_[p] (Q → ℂ_[p])} (c : IsClosed (S : Set (Q → ℂ_[p]))) (h : ∀ n : ℕ, φ ∘ ⇑(k ^ n) - φ ∈ S) : lg k φ ∈ S :=
  c.mem_of_tendsto (tendsto_pi_nhds.2 (ad_tend H m q)) (.of_forall fun n => S.smul_mem _ (h (p ^ n)))
theorem log_apply_eq_zero_of_not_mem {k} (m : k ∈ G) (o : IsOpen (U : Set Q)) (h : ∀ y ∉ U, φ y = 0) {y} (w : y ∉ U) : lg k φ y = 0 := ad_lc H m o fun n u => by rw [h y w, h _ (mt (mul_mem_cancel_left u).1 w)]
end ProPGrothendieck.SO.P
