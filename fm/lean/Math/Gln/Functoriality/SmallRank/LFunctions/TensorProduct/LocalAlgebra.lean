import Gln.Functoriality.SmallRank.AutomorphicForms.TensorProduct.LocalFactorsOnClasses
import Gln.Functoriality.SmallRank.LFunctions.TensorProduct.ArchimedeanFactor
import Gln.Functoriality.SmallRank.LFunctions.TensorProduct.EulerProduct
import Gln.Functoriality.SmallRank.LFunctions.EulerProductComparison.FactorsFromGamma
open NumberField Filter Polynomial
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace AutomorphicTensorProduct.TensorLocalData
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction AutomorphicTensorProduct
open AutomorphicComparison (Rp GLv)
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
open LocalHarmonicAnalysis.ClassTwistDual (mirrorClass mirrorClass_mirrorClass)
open LocalHarmonicAnalysis.MirabolicRankinSelberg (La)
variable {x : Pt} {ι : Type*}
theorem mono_mprod (s : Multiset ι) (e : ι → ℂ → ℂ) (h : ∀ i ∈ s, LocalHarmonicAnalysis.Ja.Mono x.v (e i)) :
    LocalHarmonicAnalysis.Ja.Mono x.v fun t => (s.map fun i => e i t).prod := by
  induction s using Multiset.induction_on with
  | empty => exact ⟨1, 0, one_ne_zero, by simp⟩
  | cons i s ih =>
    obtain ⟨a, f, a0, p⟩ := h i (Multiset.mem_cons_self _ _)
    obtain ⟨b, f', b0, p'⟩ := ih fun i m => h i (Multiset.mem_cons_of_mem m)
    refine ⟨a * b, f + f', mul_ne_zero a0 b0, fun t => ?_⟩
    beta_reduce at p' ⊢
    rw [Multiset.map_cons, Multiset.prod_cons, p', p, Int.cast_add, add_mul, neg_add,
      Complex.cpow_add _ _ (BaseChangeAndInduction.SupportCharacterSeparation.qne x.v)]
    ring
theorem mono_const {e : ℂ → ℂ} (h : LocalHarmonicAnalysis.Ja.Mono x.v e) {c : ℂ} (hc : c ≠ 0) : LocalHarmonicAnalysis.Ja.Mono x.v fun t => c * e t := by
  obtain ⟨a, f, a0, p⟩ := h
  exact ⟨c * a, f, mul_ne_zero hc a0, fun t => by beta_reduce; rw [p, mul_assoc]⟩
theorem one_mprod (s : Multiset ι) (R : ι → ℂ[X]) (h : ∀ i ∈ s, (R i).eval 0 = 1) : (s.map R).prod.eval 0 = 1 := by
  rw [eval_multiset_prod, Multiset.map_map]
  exact Multiset.prod_eq_one (Multiset.forall_mem_map_iff.2 h)
theorem evq_multiset_prod₃ (s : Multiset ι) (R : ι → ℂ[X]) (t : ℂ) :
    evq x.v (s.map R).prod t = (s.map fun i => evq x.v (R i) t).prod := by
  simp only [evq, eval_multiset_prod, Multiset.map_map, Function.comp]
theorem laurent {P Q : ℂ[X]} {ε ε' : ℂ → ℂ} (m : LocalHarmonicAnalysis.Ja.Mono x.v ε) (m' : LocalHarmonicAnalysis.Ja.Mono x.v ε') (p : P.eval 0 = 1)
    (q : Q.eval 0 = 1) (e : ∀ s, ε s * evq x.v Q (1 - s) = ε' s * evq x.v P (1 - s)) : P = Q ∧ ε = ε' := by
  have a := (BaseChangeAndInduction.SupportCharacterSeparation.laurent_mono m).refl
  have a' := (BaseChangeAndInduction.SupportCharacterSeparation.laurent_mono m').refl
  have e3 : ∀ s, ε (1 - s) * evq x.v Q s = ε' (1 - s) * evq x.v P s := fun s => by simpa using e (1 - s)
  obtain rfl : Q = P := BaseChangeAndInduction.SupportCharacterSeparation.eq_of_dvd (BaseChangeAndInduction.SupportCharacterSeparation.dvd_of a a' e3 (fun s _ => m'.ne _) q)
    (BaseChangeAndInduction.SupportCharacterSeparation.dvd_of a' a (fun s => (e3 s).symm) (fun s _ => m.ne _) p) q p
  exact ⟨rfl, (MeromorphicEq.cancel_right ((BaseChangeAndInduction.SupportCharacterSeparation.ent_evq_of_eval_zero_eq_one (v := x.v) q).refl 1).mer (MeromorphicEq.of_eq e)).eq_of_cont
    (BaseChangeAndInduction.G.mono_diff m).continuous (BaseChangeAndInduction.G.mono_diff m').continuous⟩
theorem gam_prod_key {x : Pt} {ψ : AddChar x.K Circle} (G : GoodPsi x ψ) {ι : Type*} (s : Multiset ι) (a b : ι → Cl x)
    (P Pd : ι → ℂ[X]) (e : ι → ℂ → ℂ) (h : ∀ i ∈ s, BaseChangeAndInduction.G.IsClassRankinSelbergData ψ (a i) (b i) (P i) (Pd i) (e i)) (t : ℂ) :
    (s.map fun i => gam (a i) (b i) ψ t).prod =
      (s.map fun i => e i t).prod * evq x.v (s.map P).prod t / evq x.v (s.map Pd).prod (1 - t) := by
  rw [evq_multiset_prod₃, evq_multiset_prod₃, ← Multiset.prod_map_mul, ← Multiset.prod_map_div]
  exact congrArg _ (Multiset.map_congr rfl fun i m => congrFun ((h i m).gam G) t)
theorem dual_polynomial_epsilon_prod_eq {x : Pt} {ψ : AddChar x.K Circle} (G : GoodPsi x ψ) {ι κ : Type*} (s₁ : Multiset ι) (s₂ : Multiset κ)
    (a₁ b₁ : ι → Cl x) (a₂ b₂ : κ → Cl x) (P₁ Pd₁ : ι → ℂ[X]) (e₁ : ι → ℂ → ℂ) (P₂ Pd₂ : κ → ℂ[X]) (e₂ : κ → ℂ → ℂ)
    (h₁ : ∀ i ∈ s₁, BaseChangeAndInduction.G.IsClassRankinSelbergData ψ (a₁ i) (b₁ i) (P₁ i) (Pd₁ i) (e₁ i))
    (h₂ : ∀ j ∈ s₂, BaseChangeAndInduction.G.IsClassRankinSelbergData ψ (a₂ j) (b₂ j) (P₂ j) (Pd₂ j) (e₂ j)) (hP : (s₁.map P₁).prod = (s₂.map P₂).prod)
    {c : ℂ} (hc : c ≠ 0) (hg : MeromorphicEq (fun s => (s₁.map fun i => gam (a₁ i) (b₁ i) ψ s).prod)
      fun s => c * (s₂.map fun j => gam (a₂ j) (b₂ j) ψ s).prod) :
    (s₁.map Pd₁).prod = (s₂.map Pd₂).prod ∧
      ∀ s, (s₁.map fun i => e₁ i s).prod = c * (s₂.map fun j => e₂ j s).prod := by
  have m₁ := mono_mprod (x := x) s₁ e₁ fun i m => (h₁ i m).mono G
  have m₂ := mono_const (mono_mprod (x := x) s₂ e₂ fun i m => (h₂ i m).mono G) hc
  have d₁ := one_mprod s₁ Pd₁ fun i m => (h₁ i m).one.2
  have d₂ := one_mprod s₂ Pd₂ fun i m => (h₂ i m).one.2
  have p₁ := one_mprod s₁ P₁ fun i m => (h₁ i m).one.1
  have r₁ := (BaseChangeAndInduction.SupportCharacterSeparation.ent_evq_of_eval_zero_eq_one (v := x.v) d₁).refl 1
  have r₂ := (BaseChangeAndInduction.SupportCharacterSeparation.ent_evq_of_eval_zero_eq_one (v := x.v) d₂).refl 1
  have rp := BaseChangeAndInduction.SupportCharacterSeparation.ent_evq_of_eval_zero_eq_one (v := x.v) p₁
  have e1 := (MeromorphicEq.cancel_right rp.mer (f := fun t => (s₁.map fun i => e₁ i t).prod * evq x.v (s₂.map Pd₂).prod (1 - t))
    (g := fun t => c * (s₂.map fun j => e₂ j t).prod * evq x.v (s₁.map Pd₁).prod (1 - t)) (by
      filter_upwards [hg, r₁.mer.ne, r₂.mer.ne] with t h u₁ u₂
      rw [gam_prod_key G s₁ a₁ b₁ P₁ Pd₁ e₁ h₁, gam_prod_key G s₂ a₂ b₂ P₂ Pd₂ e₂ h₂, ← hP, ← mul_div_assoc, div_eq_div_iff u₁ u₂] at h
      linear_combination h)).eq_of_cont
    ((BaseChangeAndInduction.G.mono_diff m₁).continuous.mul r₂.1.continuous) ((BaseChangeAndInduction.G.mono_diff m₂).continuous.mul r₁.1.continuous)
  obtain ⟨l, l'⟩ := laurent m₁ m₂ d₁ d₂ (congrFun e1)
  exact ⟨l, congrFun l'⟩
theorem eq_one_of {P : ℂ[X]} (h0 : P.eval 0 = 1) (h : ∀ s, evq x.v P s ≠ 0) : P = 1 := by
  have d : P.degree = 0 := by
    by_contra d
    obtain ⟨r, hr⟩ := IsAlgClosed.exists_root P d
    have r0 : r ≠ 0 := by
      rintro rfl
      exact one_ne_zero (h0.symm.trans hr)
    obtain ⟨s, rfl⟩ := BaseChangeAndInduction.SupportCharacterSeparation.ex_s x.v r0
    exact h s hr
  rw [eq_C_of_degree_eq_zero d, coeff_zero_eq_eval_zero, h0, C_1]
theorem lPolynomial_eq_one_of_no_pole {x : Pt} {ψ : AddChar x.K Circle} (G : GoodPsi x ψ) {a b : Cl x} {P Pd : ℂ[X]} {ε : ℂ → ℂ}
    (h : BaseChangeAndInduction.G.IsClassRankinSelbergData ψ a b P Pd ε) (hF : ∀ s, FF (supp a) (supp b) s = 0) : P = 1 ∧ Pd = 1 := by
  have o := h.one
  have l := h.ld G
  refine ⟨eq_one_of (x := x) o.1 fun s z => l.1.root G z (hF s), eq_one_of (x := x) o.2 fun s z => l.2.root G z ?_⟩
  rw [support_classDual h.pos.1.1, support_classDual h.pos.2.1, twistDualCount_map_classDual]
  exact hF _
theorem exists_pole_of_twist_eq_dual {a b : Cl x} (ha : 0 < dm a) (hb : 0 < dm b) {z : ℂ} (e : tw (nu x z) b = mirrorClass a) :
    ∃ s, FF (supp a) (supp b) s ≠ 0 := by
  have E := congrArg supp e
  rw [supp_tw (nu_cont z) hb, support_classDual ha] at E
  obtain ⟨c, hc⟩ : ∃ c, c ∈ supp b := by
    by_contra k
    have : supp b = 0 := Multiset.eq_zero_of_forall_notMem (not_exists.1 k)
    have r := rk_supp hb
    simp [this, rk] at r
    omega
  obtain ⟨d, hd, f⟩ := Multiset.mem_map.1 (E ▸ Multiset.mem_map_of_mem (tw (nu x z)) hc)
  have f' : tw (nu x z) d = mirrorClass c := by
    have := congrArg mirrorClass f
    rw [mirrorClass_mirrorClass, classDual_twist, ← nu_neg] at this
    rw [this, AutomorphicTensorProduct.tw_nu_nu, add_neg_cancel, AutomorphicTensorProduct.tw_nu_zero]
  refine ⟨z, fun k => ?_⟩
  exact (scalarProduct_eq_zero_iff_disjoint.1 k) _ (Multiset.mem_map_of_mem _ hd) (f' ▸ Multiset.mem_map_of_mem _ hc)
variable {k : Fld} [NumberField k]
theorem no_du' (I : In) {π ρ : CF k} {w : Pl k} (hF : ∀ s, FF (supp (localComponentClass π.f w)) (supp (localComponentClass ρ.f w)) s = 0) (t : ℝ) :
    ¬ RankinSelbergTheory.Du π.f ρ.f t ∧ ¬ RankinSelbergTheory.Du π.f.dual ρ.f.dual t := by
  obtain ⟨⟨n, π⟩, hn⟩ := π
  obtain ⟨⟨m, ρ⟩, hm⟩ := ρ
  dsimp only [CF.f, CF.rk] at hF ⊢
  obtain ⟨-, -, -, d, -, u, v, -⟩ := I.glob k n π w hn
  obtain ⟨-, -, -, d', -, u', v', -⟩ := I.glob k m ρ w hm
  obtain ⟨-, -, -, -, -, u2, -⟩ := I.glob k n π.dual w hn
  obtain ⟨-, -, -, -, -, -, v2, -⟩ := I.glob k m ρ.dual w hm
  have ha : 0 < dm (localComponentClass π w) := hn.trans_eq d.symm
  have hb : 0 < dm (localComponentClass ρ w) := hm.trans_eq d'.symm
  constructor
  · rintro ⟨rfl, E⟩
    obtain ⟨s, hs⟩ := exists_pole_of_twist_eq_dual ha hb (z := t * Complex.I) (by rw [← v', E, u])
    exact hs (hF s)
  · rintro ⟨rfl, E⟩
    obtain ⟨s, hs⟩ := exists_pole_of_twist_eq_dual (a := mirrorClass (localComponentClass π w)) (b := mirrorClass (localComponentClass ρ w)) (by rwa [rank_classDual]) (by rwa [rank_classDual]) (z := t * Complex.I)
      (by rw [← u, ← u', ← v2, E, u2, u])
    rw [support_classDual ha, support_classDual hb, twistDualCount_map_classDual] at hs
    exact hs (hF _)
end AutomorphicTensorProduct.TensorLocalData
