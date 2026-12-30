import Gln.ArtinConjecture.SolubleLayers.LinearMethod.LocalModel.MeromorphicFractions
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.MultiplicativeGroup.Logarithm
noncomputable section
open Filter Topology
set_option linter.unusedSectionVars false
namespace ArtinSoluble.C.Rec.Disc.ReciprocityFractions
variable {p : ℕ} [hp : Fact p.Prime] {ι κ X Y V : Type} [Fintype ι] [Fintype κ] [DecidableEq ι]
  [TopologicalSpace V] {D : Disc p ι X} {f f' t : ι → X → ℂ_[p]} {v : V → X} {Ψ Ψ' : V → ℂ_[p]} {e k g u w : X → ℂ_[p]}

theorem fractionHypotheses_one (hv : D.IsZeros f v) (h : IsLocallyConstant Ψ) (c : HasCompactSupport Ψ) : D.FractionHypotheses f v Ψ 1 1 :=
  ⟨hv, h, c, one_mem _, one_mem _, fun _ _ => one_ne_zero⟩

theorem fractionHypotheses_mul_left (h : D.FractionHypotheses f v Ψ 1 1) (k : IsLocallyConstant Ψ') : D.FractionHypotheses f v (Ψ' * Ψ) 1 1 := fractionHypotheses_one h.1 (k.mul h.2) h.3.mul_left

theorem res_one (h : D.FractionHypotheses f v Ψ 1 1) (he : D.IsStep f e) (ev : e ∘ v = Ψ) : D.IsRes f e (D.frac f v Ψ 1 1) :=
  resEq (res h (one_mem _) he ev (by simp)) (mul_one e).symm

theorem frac_ne (h : D.FractionHypotheses f v Ψ 1 1) {a : V} (ha : Ψ a ≠ 0) : D.frac f v Ψ 1 1 ≠ 0 := by
  rw [← h.rationalFractionSymbol_eq (g := 1) (by simp)]
  exact RF.ne_zero ⟨h.1, h.2, h.3, one_mem _⟩ ha one_ne_zero

theorem zeros_iso (hv : D.IsZeros f v) {φ ψ : X → X} (hφ : D.IsMor D ⊤ φ) (hψ : D.IsMor D ⊤ ψ) (e : ∀ x, ψ (φ x) = x)
    {s : V → V} (hs : s.Surjective) (c : ∀ a, φ (v a) = v (s a)) : D.IsZeros (f · ∘ φ) v := by
  refine ⟨fun i => hφ.comp_mem (hv.mem i), fun i a => by simp [c, hv.zero], hv.inj, hv.cont, hv.proper, fun ρ hρ U hU t => ?_⟩
  obtain ⟨ρ', h1, h⟩ := hφ.rad_le hρ
  obtain ⟨a, ha⟩ := hs.exists.1 (hv.near ρ' h1 (U.map φ) (hU.mono h) t)
  exact ⟨a, fun i b => by simpa only [← c, e] using tendsto_of_T (l := (U : Filter X)) (x := φ) (y := v (s a)) (hψ i b) ha⟩

theorem pull_iso (h : D.FractionHypotheses f v Ψ 1 1) (h' : D.FractionHypotheses f' v Ψ' 1 1) {R} {φ ψ : X → X} (hφ : D.IsMor D R φ) (hψ : D.IsMor D R ψ)
    (s : V → V) (A : Matrix ι ι (X → ℂ_[p])) (e : ∀ x, ψ (φ x) = x) (hs : s.Surjective) (c : ∀ a, φ (v a) = v (s a))
    (hA : ∀ i j, A i j ∈ D.hol) (ef : A.mulVec (f · ∘ φ) = f') (eΨ : Ψ ∘ s = Ψ') :
    D.pull D φ (D.frac f v Ψ 1 1) = D.mul A.det (D.frac f' v Ψ' 1 1) := by
  subst ef eΨ
  have k := fractionHypotheses_one (zeros_iso h.1 (hφ.mono le_top) (hψ.mono le_top) e hs c) h'.2 h'.3
  rw [h'.mul_frac (det_hol hA), k.frac_congr hA ⟨h'.1, h'.2, h'.3, mul_mem (det_hol hA) h'.4, h'.5, h'.6⟩ (by simp)]
  exact h.pull_frac (s := s) (hφ.isAdic hψ e) (funext c) k

theorem log_sq (hg : g ∈ D.hol) (h : ∀ x, ‖g x - 1‖ < 1) : ∃ y ∈ D.hol, P.padicLogarithm ∘ g = (1 + y * (g - 1)) * (g - 1) :=
  ⟨fun x => MultiplicativeGroup.tail 1 (g x - 1), MultiplicativeGroup.series_mem (MultiplicativeGroup.norm_lc 1) (fun _ => Subring.mem_top _) (sub_mem hg (one_mem _)) h,
    funext fun x => by simp [MultiplicativeGroup.padicLog_eq_tail_mul (h x), MultiplicativeGroup.tail_succ (h x) 0, MultiplicativeGroup.lc]⟩

theorem step_log (hv : D.IsZeros f v) (he : D.IsStep f e) (hg : g ∈ D.hol) (h : ∀ x, ‖g x - 1‖ < 1) (l : P.padicLogarithm ∘ g ∈ D.ideal f)
    (h1 : ∀ a, e (v a) ≠ 0 → g (v a) = 1) : e * (g - 1) ∈ D.ideal f := by
  obtain ⟨y, hy, q⟩ := log_sq hg h
  have m := sub_mem hg (one_mem _)
  obtain ⟨t, ht, k⟩ := hv.exists_inverse he (add_mem (one_mem _) (mul_mem hy m)) fun a ha => by simp [h1 a ha]
  exact ofEq (sub_mem (lmul (mul_mem he.1 ht) l) (lmul m k)) (by rw [q]; ring)

theorem mul_log (ok : D.FractionHypotheses f v Ψ 1 1) (hg : g ∈ D.hol) (h : ∀ x, ‖g x - 1‖ < 1) (l : P.padicLogarithm ∘ g ∈ D.ideal f)
    (lc : IsLocallyConstant (g ∘ v)) : D.mul g (D.frac f v Ψ 1 1) = D.frac f v (g ∘ v * Ψ) 1 1 := by
  classical
  have one {Ψ} (ok : D.FractionHypotheses f v Ψ 1 1) {c : ℂ_[p]} (c1 : ‖c - 1‖ < 1) (c0 : P.padicLogarithm c = 0) (hc : ∀ a, Ψ a ≠ 0 → g (v a) = c) :
      D.mul g (D.frac f v Ψ 1 1) = D.frac f v (g ∘ v * Ψ) 1 1 := by
    have n : ‖c‖ = 1 := by simpa using MultiplicativeGroup.norm_one_add c1
    have ne := norm_ne_zero_iff.1 (ne_zero_of_eq_one n)
    have near x : ‖c⁻¹ * g x - 1‖ < 1 := by
      rw [inv_mul_eq_div, div_sub_one ne, norm_div, n, div_one]
      exact (LF.norm_sub_le_max _ 1 _).trans_lt (max_lt (h x) (by rwa [norm_sub_rev]))
    rw [show g ∘ v * Ψ = c • Ψ from funext fun a => mul_eq_mul_right_iff.2 (or_iff_not_imp_right.2 (hc a)), ok.frac_smul, ← mul_const (D := D)]
    obtain ⟨e, he, rfl⟩ := ok.1.exists_step ok.2 ok.3
    have := step_log ok.1 he (smul_mem_hol c⁻¹ hg) near (ofEq l (funext fun x => by simpa [c0, ne] using (MultiplicativeGroup.padicLog_mul_of_norm_sub_one_lt c1 (near x)).symm))
      fun a ha => by simp [hc a ha, ne]
    have r := res_one ok he rfl
    exact (r.mul hg).unique ((r.mul (cmem c)).congr (ofEq (lmul (cmem c) this) (by ext; dsimp; field_simp)))
  obtain ⟨s, hs⟩ := ok.3.elim_finite_subcover _ (fun a => lc.isOpen_fiber (g (v a))) fun a _ => Set.mem_iUnion.2 ⟨a, rfl⟩
  replace hs : ∀ a, Ψ a ≠ 0 → ∃ b ∈ s, g (v a) = g (v b) := fun a ha => by simpa using hs (subset_tsupport _ ha)
  induction s using Finset.induction generalizing Ψ with
  | empty => exact one ok (c := 1) (by simp) (by rw [MultiplicativeGroup.padicLog_eq_tail_mul] <;> simp) fun a ha => by simpa using hs a ha
  | insert b s _ ih =>
    obtain ⟨Φ, Γ, o, o', rfl, h1, h2⟩ : ∃ Φ Γ, D.FractionHypotheses f v Φ 1 1 ∧ D.FractionHypotheses f v Γ 1 1 ∧ Φ + Γ = Ψ ∧
        (∀ a, Φ a ≠ 0 → g (v a) = g (v b)) ∧ ∀ a, Γ a ≠ 0 → ∃ b ∈ s, g (v a) = g (v b) := by
      refine ⟨_, _, fractionHypotheses_mul_left ok (lc.comp fun c => if c = g (v b) then 1 else 0), fractionHypotheses_mul_left ok (lc.comp fun c => if c = g (v b) then 0 else 1),
        funext fun a => ?_, fun a => ?_, fun a => ?_⟩ <;> by_cases k : g (v a) = g (v b) <;> simp [k]
      simpa [k] using hs a
    rw [o.frac_add o', o.isFin.mul_add o'.isFin hg, one o (h _) (vanish l (o.1.zero · b)) h1, ih o' h2, mul_add,
      (fractionHypotheses_mul_left o lc).frac_add (fractionHypotheses_mul_left o' lc)]

theorem prod_one [DecidableEq κ] {V' : Type} [TopologicalSpace V'] {E : Disc p κ Y} {f' : κ → Y → ℂ_[p]} {v' : V' → Y} {Ψ' : V' → ℂ_[p]}
    (h : D.FractionHypotheses f v Ψ 1 1) (h' : E.FractionHypotheses f' v' Ψ' 1 1) :
    (D.prod E).FractionHypotheses (Sum.elim (f · ∘ Prod.fst) (f' · ∘ Prod.snd)) (Prod.map v v') (fun a => Ψ a.1 * Ψ' a.2) 1 1 ∧
    (D.frac f v Ψ 1 1).tmul (E.frac f' v' Ψ' 1 1) =
      (D.prod E).frac (Sum.elim (f · ∘ Prod.fst) (f' · ∘ Prod.snd)) (Prod.map v v') (fun a => Ψ a.1 * Ψ' a.2) 1 1 := by
  have := And.intro (fractionHypotheses_prod h h') (h.frac_prod h').symm
  simp only [Pi.one_apply, mul_one] at this
  exact this

end ArtinSoluble.C.Rec.Disc.ReciprocityFractions
