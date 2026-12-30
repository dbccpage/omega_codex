import Gln.GaussianModel.AllRanks.Theta.DivisorRules
namespace Grand
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology Theta
variable {Ω : Lin} [Tensor Ω] [Complete Ω] {G : HaarGroup} {P : Type} [MulAction G P] [Points G P] {C : Curve Ω G P} {v : C.Var} {x₀ : P}
  {ι κ : Type} [Finite ι] [Finite κ] {ψ ψ' : Profile G} {B X : Ω.Sub (Unit ⊕ Unit)} {T : Frame Ω G P} {ε w : ℝ} {F : Auto Ω}

structure IsEquation (v : C.Var) (x₀ : P) (ψ ψ' : Profile G) (F : Auto Ω) (B : Ω.Sub (Unit ⊕ Unit)) (ε : ℝ) : Prop where
  rational : v.Rational x₀
  mass_eq : ψ.mass = ψ'.mass
  bdl : v.Subbundle₃ B
  on {S} : On S F.1.graph → On S B
  dist_le : dist B F.1.graph ≤ ε
  divHt_le : divHt v x₀ ψ ψ' B ≤ ε
  ht_near : |v.ht B - ψ.mass * rk B| ≤ ε
  least {X : Ω.Sub (Unit ⊕ Unit)} : v.Subbundle₃ X → v.ht B ≤ v.ht X + (ψ.mass + ε) * dist X B

theorem Theta.rk_Γ_ker {X : Ω.Sub ι} (m : T ∈ v.frames) (p : 0 ≤ T.width) (x : v.dom T X) (f : Mat ι κ) :
    rk (v.Γ T X ⊓ ker f) ≤ T.unit * (T.width * rk (X ⊓ ker f)) := by
  have k : v.dom T (Lin.Sub.ker f) := by in_class
  have y := (v.dom T).inf x k
  have e := v.rk_Γ m y
  rw [v.Γ_inf m x k, v.Γ_const m (X := ker f) (by in_class) k.2, inf_comm (Lin.Sub.ker f), ← inf_assoc, inf_eq_left.2 (v.Γ_le T X)] at e
  rw [e]; exact mul_le_mul_of_nonneg_left (by simpa [v.h0_of_nonpos _ le_rfl] using v.h0_le_add y.1 p) T.unit_pos.le

namespace IsEquation
variable (h : IsEquation v x₀ ψ ψ' F B ε)
include h

theorem nonneg : 0 ≤ ε := dist_nonneg.trans h.dist_le
theorem rk_near : |rk B - 1| ≤ ε := by simpa using (abs_rk_sub_le ..).trans h.dist_le
theorem hasDiv : HasDiv v x₀ (⇑ψ - ⇑ψ') B ε 0 := ⟨h.rational, ψ, ψ', rfl, h.mass_eq, B, h.bdl, h.divHt_le, by simp⟩

theorem target (x : v.Subbundle₃ X) (l : B ≤ X) : v.ht B - v.ht X ≤ (ψ.mass + ε) * (rk X - rk B) := by
  rw [← dist_of_le l, dist_comm]; linarith [h.least x]

theorem kernel (x : v.Subbundle₃ X) (l : X ≤ B) : v.ht B - v.ht X ≤ (ψ.mass + ε) * (rk B - rk X) := by
  rw [← dist_of_le l]; linarith [h.least x]

theorem h0_eq (l : ψ.mass + ε ≤ w) : v.h0 B w = w * rk B - v.ht B := by
  have le := v.step_le h.bdl.1 w
  refine le_antisymm ?_ (by linarith [v.le_ht h.bdl w])
  rw [v.h0_eq_step h.bdl.1]; nlinarith [h.kernel (v.subbundle_step h.bdl.1 w) le, rk_mono le]

theorem rk_ker_fst : rk (B ⊓ ker .fst) ≤ ε := by
  have e : F.1.graph ⊓ ker .fst = ⊥ := rk_eq_zero.1 (by simpa using rk_exact .fst F.1.graph)
  simpa [e] using ((excess_inf_right_le B F.1.graph (ker .fst)).trans (excess_le_dist₂ ..)).trans h.dist_le

theorem rk_ker_snd : rk (B ⊓ ker .snd) ≤ ε := by
  have e : F.1.graph ⊓ ker .snd = ⊥ := rk_eq_zero.1 (by simpa [(Auto.graphIso F).target] using rk_exact .snd F.1.graph)
  simpa [e] using ((excess_inf_right_le B F.1.graph (ker .snd)).trans (excess_le_dist₂ ..)).trans h.dist_le

variable (m : T ∈ v.frames) (o : On T.sitesᶜ F.1.graph)
include m o

theorem excess_sections_le : exc (v.Γ T B) ((T.K (ψ'.about x₀)).prod (T.K (ψ.about x₀))) ≤ T.unit * (2 * ε) := by
  have d : v.dom T B := ⟨h.bdl.1, h.on o⟩
  have c := (v.cost_markedHeight_union_sub_h0m_mem_Icc (M := ∅) (N := marking x₀ ψ ψ') (E := ψ.about x₀ + ψ'.about x₀) Slopes.marking_empty (isMarking h.rational)
    ((h.rational.div _).add (h.rational.div _)) (by simp) (by rintro _ ⟨i | i, rfl⟩ <;> simp) h.bdl T.width).1
  have r := rk_marking (ψ := ψ) (ψ' := ψ') h.rational m d
  simp only [Set.empty_union, v.markedHeight_empty, v.h0m_empty, pow_unit] at c r
  rw [excess_eq_rank_sub_rank_inf₂, r, v.rk_Γ m d, ← mul_sub]
  refine mul_le_mul_of_nonneg_left ?_ T.unit_pos.le
  linarith [neg_le_of_abs_le h.ht_near, show v.htm _ B - _ ≤ ε from h.divHt_le]

theorem dist_Γ_le (l : ψ.mass ≤ T.width) : dist ((v.Γ T B).map .fst) (T.K (ψ'.about x₀)) ≤ T.unit * ((3 + 2 * T.width) * ε) ∧
    dist ((v.Γ T B).map .snd) (T.K (ψ.about x₀)) ≤ T.unit * ((3 + 2 * T.width) * ε) := by
  have r := le_rk_of_divHt (ψ := ψ) (ψ' := ψ') h.rational m h.bdl (h.on o)
  have x := h.excess_sections_le m o
  rw [pow_unit, pow_unit] at r
  set N := (T.K (ψ'.about x₀)).prod (T.K (ψ.about x₀))
  have p := ψ.mass_nonneg.trans l
  have u := T.unit_pos.le
  have key (f : Mat _ Unit) (φ : Profile G) (e : ψ.mass = φ.mass) (k : rk (B ⊓ ker f) ≤ ε) (le : N.map f ≤ T.K (φ.about x₀)) :
      dist ((v.Γ T B).map f) (T.K (φ.about x₀)) ≤ T.unit * ((3 + 2 * T.width) * ε) := by
    have h₁ := (excess_mono₃ le_rfl le).trans (excess_map_le₃ f (v.Γ T B) N)
    have h₂ : exc (T.K (φ.about x₀)) ((v.Γ T B).map f) ≤ exc (T.K (φ.about x₀)) ((v.Γ T B ⊓ N).map f) := by gcongr; simp
    rw [excess_of_ge₂ ((Lin.Sub.map_mono f inf_le_right).trans le), T.rk_K_of_le (by simpa [← e]), Divisor.mass_about, ← e] at h₂
    have h₃ : rk (v.Γ T B ⊓ N ⊓ ker f) ≤ T.unit * (T.width * ε) :=
      (rk_mono (by gcongr; simp)).trans ((rk_Γ_ker m p ⟨h.bdl.1, h.on o⟩ f).trans (by gcongr))
    have h₄ : T.unit * ((T.width - ψ.mass) * (1 - ε) - ε) ≤ rk (v.Γ T B ⊓ N) := le_trans (by
      gcongr; exacts [by linarith [neg_le_of_abs_le h.rk_near], h.divHt_le]) r
    rw [dist_eq_excess_add_excess]; linarith [rk_exact f (v.Γ T B ⊓ N), mul_nonneg u (mul_nonneg ψ.mass_nonneg h.nonneg)]
  exact ⟨key _ _ h.mass_eq h.rk_ker_fst (Lin.Sub.map_le_iff.2 inf_le_left), key _ _ rfl h.rk_ker_snd (Lin.Sub.map_le_iff.2 inf_le_right)⟩

end IsEquation

variable [IsRich Ω]

noncomputable def Theta.accuracy (m ε : ℝ) : ℝ := ε / (1 + 2 * m + ε) * (ε / (1 + 4 * m + ε))

theorem Theta.accuracy_pos {m : ℝ} (l : 0 ≤ m) (p : 0 < ε) : 0 < accuracy m ε := by unfold accuracy; positivity

theorem HasDiv.exists_isEquation (p : 0 < ε) (j : Disjoint (ψ.about x₀) (ψ'.about x₀)) (f : v.field F.1.graph)
    (h : HasDiv v x₀ (⇑ψ - ⇑ψ') F.1.graph (accuracy ψ.mass ε) (accuracy ψ.mass ε)) : ∃ B, IsEquation v x₀ ψ ψ' F B ε := by
  obtain ⟨W⟩ := nonempty_bridge h.1
  have e := h.mass_eq
  have m := ψ.mass_nonneg
  have z : ddeg (W.div ψ) = ddeg (W.div ψ') := by rw [W.divisorDegree_div, W.divisorDegree_div, e]
  obtain ⟨R, r⟩ := W.field_iff.1 f
  obtain ⟨A, a, k, d⟩ := (W.hasDiv_iff e).1 h
  rw [← r, Emb.dist_eq] at d
  have q : 0 ≤ ψ.mass + ε := by positivity
  obtain ⟨B, b, o, t⟩ := exists_tiltHt' q R
  have n := twistHt_nonneg (W.divisorDegree_sub e) b
  have n' : 0 ≤ dist B R := dist_nonneg
  have key : (1 + 4 * ψ.mass + ε) * (twistHt (W.div ψ - W.div ψ') B + ε * dist B R) ≤ ε * ε := by
    have h₁ := twistHt_sub_le (W.div_nonneg ψ) (W.div_nonneg ψ') z B A
    have h₂ := tiltHt_le q a R
    grw [W.divisorDegree_div, dist_triangle_right B A R, d] at h₁
    grw [d] at h₂
    rw [← le_div_iff₀' (by positivity), show ε * ε / _ = (1 + 2 * ψ.mass + ε) * accuracy ψ.mass ε by unfold accuracy; field_simp]
    linarith
  replace key : twistHt (W.div ψ - W.div ψ') B + (1 + 4 * ψ.mass) * dist B R ≤ ε :=
    le_of_mul_le_mul_left (by linarith [mul_nonneg m n, mul_nonneg (mul_self_nonneg ε) n']) p
  have mn := mul_nonneg m n'
  refine ⟨W.j B, h.1, e, W.bdl_iff.2 b, fun s => W.j.on (o _ (W.j.on_iff.1 (r ▸ s))), by rw [← r, Emb.dist_eq]; linarith,
    by rw [W.divHt_eq e b]; linarith, ?_, fun {X} x => ?_⟩
  · have h₁ := ht_le_twistHt (W.div_nonneg ψ) (W.div_nonneg ψ') B
    have h₂ := le_ht_of_disjoint (W.div_nonneg ψ) (W.div_nonneg ψ') z (W.div_inf j) b
    have h₃ (f : Mat _ Unit) (s : F.1.graph.map f = ⊤) : rk B - 2 * dist B R ≤ rk (B.map f) := by
      have : rk (R.map f) = rk R := by rw [← W.j.rk_eq R, ← W.j.rk_eq (R.map f), Hom.map_map, r, s]; simp
      linarith [le_of_abs_le (abs_rk_sub_le B R), neg_le_of_abs_le ((abs_rk_sub_le ..).trans (dist_map_le f B R))]
    rw [W.divisorDegree_div] at h₁ h₂
    grw [← h₃ _ (Auto.graphIso F).source, ← h₃ _ (Auto.graphIso F).target] at h₂
    rw [W.ht_eq, Emb.rk_eq, abs_le]; rw [← e] at h₁; constructor <;> linarith
  · obtain ⟨X, rfl⟩ := W.field_iff.1 x.1
    have := tiltHt_le q (W.bdl_iff.1 x) R
    grw [dist_triangle X B R] at this
    rw [W.ht_eq, W.ht_eq, Emb.dist_eq]; linarith

theorem HasDivisor.isEquation {I : Type*} {l : Filter I} {F : I → Auto Ω} (h : HasDivisor v x₀ (⇑ψ - ⇑ψ') l F)
    (j : Disjoint (ψ.about x₀) (ψ'.about x₀)) (p : 0 < ε) : ∀ᶠ i in l, ∃ B, IsEquation v x₀ ψ ψ' (F i) B ε :=
  (h _ (accuracy_pos ψ.mass_nonneg p)).mono fun _ h => h.2.exists_isEquation p j h.1

end Grand
