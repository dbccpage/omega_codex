import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NonsplitLocalTheorem.Towers.BranchPoint.ZeroNotConstant
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.NonsplitLocalTheorem.Towers.GaussFields.GaussPointClasses


section

namespace AbsoluteGrothendieck.CrossedProductExtension.W82.Ff
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.CrossedProductExtension.L0 AbsoluteGrothendieck.CrossedProductExtension.CrossedProductTowers AbsoluteGrothendieck.CrossedProductExtension.TowerFormsPoints Filter Topology AbsoluteGrothendieck.CrossedProductExtension.TowerFormsPoints.KY

noncomputable section
set_option autoImplicit false
variable {p : ℕ} [Fact p.Prime]
variable {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X}

theorem frm_hy_mul_theta_eq_form_mul_derivation_atEveryPrime (h : InAtEveryPrime p) (T : PreAtEveryPrime A) {M : ModAtEveryPrime X} {c : Fin M.h → ℂ_[p]} {g : T.KK}
    (hw : (fun v => form c (M.ab v)) ∈ WeightOneHoms₄AtEveryPrime A M.V) (hg : T.IsDifferentialFormOf₂ M.V (fun v => form c (M.ab v)) g)
    {n : ℕ} (G : GaussField₂ p n) {io : T.KK →+* G.CC} {q : G.De → X.F} (hq : IsPtAtEveryPrime T.toPre0AtEveryPrime M.V G io q)
    {L : Subfield G.CC} {x0 : G.CC} {F : Polynomial G.CC} (hL : GaussFieldAbelConverse.GenOver G.FF L x0 F)
    {D : Fin n → G.CC → G.CC} (hD : isLogDerivations (G.ext hL) D) (hx : io T.x ∈ L) (k : Fin n) :
    G.frm c (fun i => G.hy (fun δ => M.ab (q δ)) i k) * G.θ k = io g * D k (io T.x) := by
  have := (h.h.gal X A T.toPre0AtEveryPrime M.V M.ex.1).1
  obtain ⟨-, -, act, c', up, U, hP, -⟩ := M.ex
  have h1 := ((((h.h.om X A T M.V M.ex.1).1 _ hw).2 _ hg).1 _ c M.ab hP.2.2.1
    (fun _ _ => rfl) n G io q L x0 F hL D hq.1 hq.2.1 hx hD hq.2.2.2).2 k
  simpa using h1

theorem exists_frm_hy_eq_form_mul_atEveryPrime (h : InAtEveryPrime p) (T : PreAtEveryPrime A) (M : ModAtEveryPrime X) {n : ℕ} (G : GaussField₂ p n) {io : T.KK →+* G.CC}
    {q : G.De → X.F} (hq : IsPtAtEveryPrime T.toPre0AtEveryPrime M.V G io q) :
    ∃ d : Fin n → G.CC, d ≠ 0 ∧ ∀ (c : Fin M.h → ℂ_[p]) (g : T.KK),
      (fun v => form c (M.ab v)) ∈ WeightOneHoms₄AtEveryPrime A M.V → T.IsDifferentialFormOf₂ M.V (fun v => form c (M.ab v)) g → ∀ k,
        G.frm c (fun i => G.hy (fun δ => M.ab (q δ)) i k) = io g * d k := by
  classical
  obtain ⟨L, x0, F, hL, D, h1, hD, -, h2⟩ := h.finL n G {io T.x} fun s hs => by
    rw [Finset.mem_singleton.mp hs]; exact hq.2.2.1
  have hx := h1 (io T.x) (by simp)
  obtain ⟨k0, hk0⟩ := h2 _ hx hq.2.1
  refine ⟨fun k => D k (io T.x) / G.θ k, fun h0 => hk0 ?_, fun c g hw hg k => ?_⟩
  · have h3 := congrFun h0 k0
    simp only [Pi.zero_apply, div_eq_zero_iff] at h3
    exact h3.resolve_right (gaussField_theta_ne_zero G k0)
  · rw [mul_div_assoc', eq_div_iff (gaussField_theta_ne_zero G k)]
    exact frm_hy_mul_theta_eq_form_mul_derivation_atEveryPrime h T hw hg G hq hL hD hx k

end

end AbsoluteGrothendieck.CrossedProductExtension.W82.Ff

end

section

namespace AbsoluteGrothendieck.CrossedProductExtension.W82.Ff
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.CrossedProductExtension.L0 AbsoluteGrothendieck.CrossedProductExtension.CrossedProductTowers AbsoluteGrothendieck.CrossedProductExtension.TowerFormsPoints Filter Topology AbsoluteGrothendieck.CrossedProductExtension.TowerFormsPoints.KY

noncomputable section
set_option autoImplicit false
variable {p : ℕ} [Fact p.Prime]
variable {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X}
variable {M : ModAtEveryPrime X}

theorem two_of_zero_of_forms_ne_zero_atEveryPrime (h : InAtEveryPrime p) (T : PreAtEveryPrime A) (z : PtAtEveryPrime M) (hz : (L0.PtAtEveryPrime.AlgAtEveryPrime z) A) {g : Fin (M.d + 1) → T.KK}
    (hg : OmZAtEveryPrime T.toPre0AtEveryPrime z g) {io : T.KK →+* z.G.CC} (hov : IsEmbeddingOverAlgClosure₄AtEveryPrime T.toPre0AtEveryPrime z.G io)
    (h0 : ∑ j, z.G.θ j * io (g j) = 0) (hg0 : g ≠ 0) : TwoAtEveryPrime T.toPre0AtEveryPrime M.V := by
  classical
  obtain ⟨j0, hj0⟩ := Function.ne_iff.mp hg0
  replace hj0 : g j0 ≠ 0 := hj0
  have hF : ∀ j, g j ∈ T.Frm M.V := fun j => ⟨_, (h.span X A M z hz).1 j, hg j⟩
  by_contra hn
  have hc : ∀ j, ∃ a : Qb p, g j = algebraMap (Qb p) T.KK a * g j0 := fun j => by
    have hd : ¬ LinearIndependent (Qb p) ![g j0, g j] := fun hl => hn ⟨_, hF j0, _, hF j, hl⟩
    rw [LinearIndependent.pair_iff] at hd
    push Not at hd
    obtain ⟨s, t, hst, hne⟩ := hd
    by_cases ht : t = 0
    · subst ht
      rw [zero_smul, add_zero, smul_eq_zero] at hst
      exact absurd (hst.resolve_left fun hs => hne hs rfl) hj0
    · refine ⟨-s / t, ?_⟩
      rw [Algebra.smul_def, Algebra.smul_def] at hst
      have ht' : algebraMap (Qb p) T.KK t ≠ 0 := (map_ne_zero _).mpr ht
      rw [map_div₀, map_neg, div_mul_eq_mul_div, eq_div_iff ht']
      linear_combination hst
  choose a ha using hc
  have h1 : (∑ j, z.G.θ j * z.G.io (algebraMap (Qb p) ℂ_[p] (a j))) * io (g j0) = 0 := by
    rw [← h0, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [ha j, map_mul, hov (a j)]
    ring
  have h2 := (mul_eq_zero.mp h1).resolve_right ((map_ne_zero io).mpr hj0)
  have hli := (algebraicIndependent_theta_over_constants z.G (k := z.G.C') fun c => c.2).linearIndependent
  rw [Fintype.linearIndependent_iff] at hli
  have h3 := hli (fun j => ⟨z.G.io (algebraMap (Qb p) ℂ_[p] (a j)), (z.G.memIffMemRangeEmbedding _).mpr ⟨_, rfl⟩⟩) (by
    refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_) h2
    rw [Algebra.smul_def, mul_comm]
    rfl) j0
  have h4 : a j0 = 0 := by simpa using congrArg Subtype.val h3
  exact hj0 (by rw [ha j0, h4, map_zero, zero_mul])

theorem exists_derivative_relation_at_zero₂_atEveryPrime (h : InAtEveryPrime p) (T : PreAtEveryPrime A) (z : PtAtEveryPrime M) (hz : (L0.PtAtEveryPrime.AlgAtEveryPrime z) A) {g : Fin (M.d + 1) → T.KK}
    (hg : OmZAtEveryPrime T.toPre0AtEveryPrime z g) {io : T.KK →+* z.G.CC} {q : z.G.De → X.F} (hq : IsPtAtEveryPrime T.toPre0AtEveryPrime M.V z.G io q)
    (h0 : ∑ j, z.G.θ j * io (g j) = 0) (Dx : Derivation (Qb p) T.KK T.KK) (hDx : Dx T.x = 1) :
    ∃ δ : Fin (M.d + 1) → z.G.CC, ∀ k, (∑ l, z.G.θ l * io (Dx (g l))) * δ k + io (g k) * z.G.θ k = 0 ∧
      ∀ j, EptAtEveryPrime z q j k * z.G.θ k = io (g j) * δ k := by
  classical
  obtain ⟨L, x0, F, hL, D, h1, hD, -, -⟩ := h.finL _ z.G {io T.x} fun s hs => by
    rw [Finset.mem_singleton.mp hs]; exact hq.2.2.1
  have hx := h1 (io T.x) (by simp)
  have hP := (h.h.pnt X A T.toPre0AtEveryPrime).2 _ z.G io hq.1 hq.2.1
  obtain ⟨L', x1, F', hL', D', hLL', hB, hD', -⟩ := (hP.2 L x0 F hL D hx hD).2.1 (Finset.univ.image g)
  have hx' : io T.x ∈ L' := hLL' hx
  have hch := (hP.2 L' x1 F' hL' D' hx' hD').2.2.2 Dx hDx
  have hgL : ∀ j, io (g j) ∈ L' := fun j => hB _ (Finset.mem_image_of_mem g (Finset.mem_univ j))
  have hθL : ∀ j, z.G.θ j ∈ L' := fun j => by
    rw [hL'.2.2.2.2]
    exact Subfield.subset_closure (Or.inl (gaussField_theta_mem_FF z.G j))
  refine ⟨fun k => D' k (io T.x), fun k =>
    ⟨?_, fun j => frm_hy_mul_theta_eq_form_mul_derivation_atEveryPrime h T ((h.span X A M z hz).1 j) (hg j) z.G hq hL' hD' hx' k⟩⟩
  have hθD : ∀ j, D' k (z.G.θ j) = if k = j then z.G.θ j else 0 := fun j => (hD' k).2.2.2.2.1 j
  have e := logDerivation_sum_mul z.G hL' hD' k Finset.univ (fun j => z.G.θ j) (fun j => io (g j)) hθL hgL
  rw [h0, logDerivation_map_zero z.G hL' hD' k, Finset.sum_add_distrib] at e
  have e3 : ∑ j, io (g j) * D' k (z.G.θ j) = io (g k) * z.G.θ k := by
    rw [Finset.sum_eq_single k (fun j _ hj => by rw [hθD, if_neg (Ne.symm hj), mul_zero])
      (fun hk => absurd (Finset.mem_univ k) hk), hθD, if_pos rfl]
  have e4 : ∑ j, z.G.θ j * D' k (io (g j)) = (∑ l, z.G.θ l * io (Dx (g l))) * D' k (io T.x) := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by rw [hch _ (hgL j) k]; ring
  rw [e3, e4] at e
  linear_combination -e

theorem pointFormValueAtZero_of_in₂_atEveryPrime (h : InAtEveryPrime p) : PointFormValueAtZeroAtEveryPrime p := by
  intro X A T M
  refine ⟨fun n G io q hq => exists_frm_hy_eq_form_mul_atEveryPrime h T M G hq, fun z g io q hz hg hq => ?_⟩
  obtain ⟨d, hd0, hd⟩ := exists_frm_hy_eq_form_mul_atEveryPrime h T M z.G hq
  have hE : ∀ j k, EptAtEveryPrime z q j k = io (g j) * d k := fun j k => hd _ _ ((h.span X A M z hz).1 j) (hg j) k
  have hS : ∀ k, ∑ j, z.G.θ j * EptAtEveryPrime z q j k = (∑ j, z.G.θ j * io (g j)) * d k := fun k => by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by rw [hE]; ring
  refine ⟨⟨fun h0 k => by rw [hS, h0, zero_mul], fun h0 => ?_⟩,
    fun h0 hg0 => ⟨two_of_zero_of_forms_ne_zero_atEveryPrime h T z hz hg hq.1 h0 hg0, fun Dx hDx => ?_⟩⟩
  · obtain ⟨k, hk⟩ := Function.ne_iff.mp hd0
    exact (mul_eq_zero.mp ((hS k).symm.trans (h0 k))).resolve_right hk
  · obtain ⟨δ, hδ⟩ := exists_derivative_relation_at_zero₂_atEveryPrime h T z hz hg hq h0 Dx hDx
    have hS0 : ∑ l, z.G.θ l * io (Dx (g l)) ≠ 0 := by
      intro hs
      apply hg0
      funext k
      have e := (hδ k).1
      rw [hs, zero_mul, zero_add] at e
      exact (map_eq_zero io).mp ((mul_eq_zero.mp e).resolve_right (gaussField_theta_ne_zero z.G k))
    refine ⟨hS0, fun j k => ?_⟩
    rw [eq_div_iff hS0]
    apply mul_right_cancel₀ (gaussField_theta_ne_zero z.G k)
    linear_combination (∑ l, z.G.θ l * io (Dx (g l))) * (hδ k).2 j + io (g j) * (hδ k).1

end

end AbsoluteGrothendieck.CrossedProductExtension.W82.Ff

end

section

namespace AbsoluteGrothendieck.CrossedProductExtension.W82.Ff
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.CrossedProductExtension.L0 AbsoluteGrothendieck.CrossedProductExtension.CrossedProductTowers AbsoluteGrothendieck.CrossedProductExtension.TowerFormsPoints Filter Topology AbsoluteGrothendieck.CrossedProductExtension.TowerFormsPoints.KY

noncomputable section
set_option autoImplicit false
variable {p : ℕ} [Fact p.Prime]
variable {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X}

theorem zero_coordinate_not_mem_constants_atEveryPrime (h : InAtEveryPrime p) (T : Pre0AtEveryPrime A) {n : ℕ} (G : GaussField₂ p n) (io0 : T.KK →+* G.CC) (hov : IsEmbeddingOverAlgClosure₄AtEveryPrime T G io0)
    (f : Fin n → T.KK) (hf0 : f ≠ 0) (hz : ∑ j, G.θ j * io0 (f j) = 0) : io0 T.x ∉ G.C' := by
  intro hx
  have := G.C'_alg
  have hrat : ∀ r : RatFunc (Qb p), (io0.comp (algebraMap (RatFunc (Qb p)) T.KK)) r ∈ G.C' :=
    ratFunc_map_mem_subfield _ G.C' hx fun c => by
      change io0 (algebraMap (RatFunc (Qb p)) T.KK (algebraMap (Qb p) (RatFunc (Qb p)) c)) ∈ G.C'
      rw [← IsScalarTower.algebraMap_apply, hov c]
      exact (G.memIffMemRangeEmbedding _).mpr ⟨_, rfl⟩
  have hall : ∀ a, io0 a ∈ G.C' := fun a => by
    have hT : IsOpen ((⊤ : Subgroup X.F) : Set X.F) := by rw [Subgroup.coe_top]; exact isOpen_univ
    obtain ⟨W, hW, haW⟩ := (h.h.gal X A T ⊤ hT).2.2.2.2.1 a
    have := (h.h.gal X A T W hW).1
    obtain ⟨P, hPm, hP⟩ := Algebra.IsIntegral.isIntegral (R := RatFunc (Qb p)) (⟨a, haW⟩ : T.M W)
    have e1 := congrArg (algebraMap (T.M W) T.KK) hP
    rw [Polynomial.hom_eval₂, map_zero, ← IsScalarTower.algebraMap_eq] at e1
    have e2 := congrArg io0 e1
    rw [Polynomial.hom_eval₂, map_zero] at e2
    refine mem_subfield_of_algebraic_of_isAlgClosed G.C' ⟨P.map (io0.comp (algebraMap (RatFunc (Qb p)) T.KK)), (hPm.map _).ne_zero,
      fun k => ?_, ?_⟩
    · rw [Polynomial.coeff_map]
      exact hrat _
    · rw [Polynomial.eval_map]
      exact e2
  have h3 := eq_zero_of_sum_theta_mul_eq_zero G (fun j => io0 (f j)) (fun j => hall _) hz
  exact hf0 (funext fun j => (map_eq_zero io0).mp (h3 j))

end

end AbsoluteGrothendieck.CrossedProductExtension.W82.Ff

end
