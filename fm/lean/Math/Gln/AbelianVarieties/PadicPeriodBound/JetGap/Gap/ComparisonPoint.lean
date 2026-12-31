import Gln.AbelianVarieties.PadicPeriodBound.JetGap.Gap.ShiftsTriangularCounts
import Gln.AbelianVarieties.PadicPeriodBound.JetGap.IntegralCoordinates
import Gln.AbcConjecture.Foundations.Preliminaries.Filtrations.Finite

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace PeriodBoundJetGap.Gap.Crv
open AbcFoundations HCone HeightLimitLattices PeriodBoundGradedLattices
open HeightLimitLattices.Gr FiniteLengthSystem Tower Tower.Sight Classical

set_option backward.isDefEq.respectTransparency false
open PP
variable {A : Arith} {V ω : Type} [Fintype V] [Fintype ω] [DecidableEq ω] {T : ℕ}
def Tay (h : ℕ → A.M.F) (k e : ℕ) : Prop := ∀ (b : ℝ) (t : ℕ), ∀ u ∈ el ((h t).step b), ∃ δ : ℕ → A.M.W, δ 0 = u ∧
  ∀ s j : ℕ, ∑ r ∈ Finset.range e, ((r.choose j : ℚ) * ((s : ℚ) - t) ^ (r - j)) • δ r ∈ el ((h s).step (b - k * j))
abbrev sh (T : ℕ) (v₀ : V) (s : ℚ) := shift T (Pi.single v₀ s)
def GG (T : ℕ) (v₀ : V) (E : Matrix ω ω ℚ) (h : ω → ℕ → A.M.F) (k : ℕ) (b : ℝ) : A.M.Sub (Mon V T × ω) :=
  ⨅ s : Fin (T + 1), (HarderNarasimhan.directSumSub fun x : Mon V T × ω => (h x.2 s).step (b - k * x.1.1 v₀)).comap (sh T v₀ (s : ℕ) ⊗ₖ E)
variable {v₀ : V} {E E' : Matrix ω ω ℚ} {h : ω → ℕ → A.M.F} {k e n : ℕ} {b : ℝ}
omit [DecidableEq ω] in
theorem mem_GG {f} : f ∈ (GG T v₀ E h k b).1 ↔ ∀ (s : Fin (T + 1)) x,
    act A.M.W (sh T v₀ (s : ℕ) ⊗ₖ E) f x ∈ el ((h x.2 s).step (b - k * x.1.1 v₀)) :=
  mem_iInf_of_finite.trans (forall_congr' fun _ => HarderNarasimhan.mem_directSumSub _ _)
theorem row_mem {ι : Type} [Fintype ι] {t : Matrix ι ι ℚ} {g : ι × ω → A.M.W} {U : Submodule ℚ A.M.W} {x : ι × ω}
    (h : ∀ d, t x.1 d ≠ 0 → g (d, x.2) ∈ U) : act A.M.W (t ⊗ₖ (1 : Matrix ω ω ℚ)) g x ∈ U :=
  Submodule.sum_mem _ fun y _ => by
    by_cases a : (t ⊗ₖ (1 : Matrix ω ω ℚ)) x y = 0
    · rw [a, zero_smul]; exact zero_mem _
    · have c : x.2 = y.2 := by_contra fun c => right_ne_zero_of_mul a (Matrix.one_apply_ne c)
      exact U.smul_mem _ (c ▸ h y.1 (left_ne_zero_of_mul a) :)
theorem sh_add (s t : ℚ) : sh T v₀ s * sh T v₀ t = sh T v₀ (s + t) := by
  rw [sh, sh, sh, Pi.single_add, ((tauStatement_holds.2 V T).add _ _).1]
theorem sh_zero : sh T v₀ 0 = 1 := by rw [sh, Pi.single_zero, ((tauStatement_holds.2 V T).add 0 0).2]
theorem comparison_le_comap_directSum : GG T v₀ E h k b ≤
    (HarderNarasimhan.directSumSub fun x : Mon V T × ω => (h x.2 (x.1.1 v₀)).step b).comap (evM T (ptM ℚ) ⊗ₖ E) := fun f a => by
  refine (HarderNarasimhan.mem_directSumSub _ _).2 fun x => ?_
  have e := (tauStatement_holds.2 V T).ev (Pi.single v₀ (x.1.1 v₀ : ℚ)) fun p => ptM ℚ p - Pi.single v₀ (x.1.1 v₀ : ℚ)
  simp only [sub_add_cancel] at e
  change act _ _ f x ∈ el _
  rw [← e, ← Matrix.one_mul E, mul_kronecker_mul, act_mul]
  refine row_mem fun d c => ?_
  have z : d.1 v₀ = 0 := by_contra fun z => c (Finset.prod_eq_zero (Finsupp.mem_support_iff.2 z) (by simp [ptM, z]))
  have := mem_GG.1 a ⟨x.1.1 v₀, Nat.lt_succ_of_le ((Finsupp.le_degree _ _).trans x.1.2)⟩ (d, x.2)
  rwa [z, Nat.cast_zero, mul_zero, sub_zero] at this
theorem map_derivation_filtration_le (α : V →₀ ℕ) : (GG T v₀ E h k b).map (der α ⊗ₖ (1 : Matrix ω ω ℚ)) ≤ GG T v₀ E h k (b - k * α v₀) := by
  rintro _ ⟨f, a, rfl⟩
  refine mem_GG.2 fun s x => ?_
  rw [act_act, ← mul_kronecker_mul, der_comm, Matrix.mul_one, ← Matrix.one_mul E, mul_kronecker_mul, act_mul]
  refine row_mem fun d c => ?_
  have z : d.1 = x.1.1 + α := by_contra fun z => c (if_neg z)
  have := mem_GG.1 a s (d, x.2)
  rwa [z, Finsupp.add_apply, Nat.cast_add, mul_add, add_comm ((k : ℝ) * _), ← sub_sub] at this

theorem act_kronecker_eq_ite {ι : Type} [Fintype ι] (t : Matrix ι ι ℚ) (i : E * E' = 1) (m : ω) (F : ι → A.M.W) (x) :
    act A.M.W (t ⊗ₖ E) (fun y => E' y.2 m • F y.1) x = if x.2 = m then act A.M.W t F x.1 else 0 := by
  rw [← one_smul ℚ (act _ t F x.1), ← zero_smul ℚ (act _ t F x.1), ← ite_smul, ← Matrix.one_apply, ← i, act_apply, act_apply,
    Fintype.sum_prod_type, Finset.smul_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  simp only [kroneckerMap_apply, Matrix.mul_apply, smul_smul, Finset.sum_mul, Finset.sum_smul]
  exact Finset.sum_congr rfl fun _ _ => by congr 1; ring
def HasLeadingTerm₄ (E : Matrix ω ω ℚ) (c : Mon V T × ω) (u : A.M.W) (f : Mon V T × ω → A.M.W) : Prop :=
  act A.M.W ((1 : Matrix (Mon V T) _ ℚ) ⊗ₖ E) f c = u ∧
    ∀ x ≠ c, x.1.1.degree ≤ c.1.1.degree → act A.M.W ((1 : Matrix (Mon V T) _ ℚ) ⊗ₖ E) f x = 0
theorem elt (i : E * E' = 1) (e0 : 0 < e) (ht : ∀ m, Tay (h m) k e) {c : Mon V T × ω} (g : Gd n e c.1) (t : ℕ) {u}
    (hu : u ∈ el ((h c.2 t).step b)) : ∃ f ∈ ((GG T v₀ E h k b).map (sh T v₀ t ⊗ₖ (1 : Matrix ω ω ℚ))).1, HasLeadingTerm₄ E c u f ∧
      ∀ x, T - x.1.1.degree / n ≠ T - c.1.1.degree / n → f x = 0 := by
  obtain ⟨δ, rfl, hδ⟩ := ht _ _ _ _ hu
  let p : Fin e → Mon V T := fun r => mk (c.1.1 + Finsupp.single v₀ r.1) (by
    have := g.1; have := g.2; have := r.2
    rw [map_add, Finsupp.degree_single]; omega)
  have pd : ∀ r, (p r).1.degree = c.1.1.degree + r := fun r => (map_add _ _ _).trans (by rw [Finsupp.degree_single])
  let F : Mon V T → A.M.W := fun x => ∑ r : Fin e, if x = p r then δ r else 0
  have p0 : p ⟨0, e0⟩ = c.1 := Subtype.ext (by simp [p, mk])
  refine ⟨fun y => E' y.2 c.2 • F y.1, ⟨act _ (sh T v₀ (-t) ⊗ₖ (1 : Matrix ω ω ℚ)) fun y => E' y.2 c.2 • F y.1, mem_GG.2 fun s x => ?_, ?_⟩,
    ⟨?_, fun x a l => ?_⟩, fun x a => ?_⟩
  · rw [act_act, ← mul_kronecker_mul, sh_add, Matrix.mul_one, act_kronecker_eq_ite _ i]
    split_ifs with a
    swap; · exact zero_mem _
    obtain ⟨z, hz⟩ := shift_up v₀ (((s : ℕ) : ℚ) + -t) c.1.1 x.1
    simp only [act_apply, F, Finset.smul_sum, smul_ite, _root_.smul_zero]
    rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true, fun r : Fin e => hz r (p r) rfl, Finset.sum_smul, mul_smul (z _)]
    rw [Finset.sum_comm, a]
    refine Submodule.sum_mem _ fun j l => ?_
    rw [← Finset.smul_sum]
    have := hδ s j.2
    rw [Finset.sum_range, sub_eq_add_neg _ (t : ℚ)] at this
    refine Submodule.smul_mem _ _ ((h c.2 s).anti ?_ this)
    rw [← Finset.HasAntidiagonal.mem_antidiagonal.1 l]
    gcongr; exact le_add_self
  · rw [act_act, ← mul_kronecker_mul, sh_add, add_neg_cancel, sh_zero, Matrix.mul_one, one_kronecker_one, act_one]
  · rw [act_kronecker_eq_ite _ i, if_pos rfl, act_one]
    refine (Finset.sum_eq_single ⟨0, e0⟩ (fun r _ a => if_neg fun o => a (Fin.ext ?_)) (by simp)).trans (if_pos p0.symm)
    have := pd r
    rw [← o] at this
    change _ = 0; omega
  · rw [act_kronecker_eq_ite _ i, act_one]
    split_ifs with o
    swap; · rfl
    refine Finset.sum_eq_zero fun r _ => if_neg fun q => a (Prod.ext ?_ o)
    rw [q, pd] at l
    rw [q, ← p0]
    exact congrArg p (Fin.ext (by change _ = 0; omega))
  · refine smul_eq_zero_of_right _ (Finset.sum_eq_zero fun r _ => if_neg fun q => a ?_)
    have := g.2; have := r.2
    rw [q, pd, Nat.add_div_eq_of_add_mod_lt (by have := Nat.mod_le r n; omega), Nat.div_eq_of_lt (show r.1 < n by omega), add_zero]
theorem tri2 (U : A.M.Sub (Mon V T × ω)) (Z : ω → A.M.Sub Unit) (h : ∀ c, Gd n e c.1 → ∀ u ∈ el (Z c.2), ∃ f ∈ U.1, HasLeadingTerm₄ E c u f) :
    (Finset.univ.filter (Gd (V := V) (T := T) n e)).card * ∑ m, lg (Z m) ≤ lg U := by
  refine le_trans ?_ ((tri (U.map ((1 : Matrix (Mon V T) _ ℚ) ⊗ₖ E)) (fun x => x.1.1.degree) (fun x => Z x.2)
    (Finset.univ.filter (Gd n e) ×ˢ Finset.univ) fun c a u b => ?_).trans (length_map_le₆ _ _))
  · rw [Finset.sum_product]; simp
  · obtain ⟨f, x, y⟩ := h c (Finset.mem_filter.1 (Finset.mem_product.1 a).1).2 u b
    exact ⟨_, ⟨f, x, rfl⟩, y⟩
theorem low₁ (i : E * E' = 1) (e0 : 0 < e) (ht : ∀ m, Tay (h m) k e) :
    (Finset.univ.filter (Gd (V := V) (T := T) n e)).card * ∑ m, lg ((h m 0).step b) ≤ lg (GG T v₀ E h k b) :=
  (tri2 _ _ fun _ g _ a => (elt i e0 ht g 0 a).imp fun _ a => ⟨a.1, a.2.1⟩).trans (length_map_le₆ _ _)
abbrev ct (n : ℕ) (S : A.M.Sub (Mon V T × ω)) := PeriodBoundGradedLattices.Gr.cuts (bit fun s : Mon V T × ω => T - s.1.1.degree / n) (Nat.log 2 T + 1) S
def mt (ω : Type) [DecidableEq ω] (n : ℕ) (t : Matrix (Mon V T) (Mon V T) ℚ) : Matrix (Mon V T × ω) (Mon V T × ω) ℚ :=
  (Matrix.of fun d e => if d.1.degree / n = e.1.degree / n then t d e else 0) ⊗ₖ (1 : Matrix ω ω ℚ)
theorem cut_map_shift (hC : CutProperty) (S : A.M.Sub (Mon V T × ω)) : IsUnit (mt ω n (sh T v₀ 1)) ∧
    (ct n S).map (mt ω n (sh T v₀ 1)) = ct n (S.map (sh T v₀ 1 ⊗ₖ (1 : Matrix ω ω ℚ))) := by
  have tr : ∀ s (a b : Mon V T × ω), T - a.1.1.degree / n < T - b.1.1.degree / n → (sh T v₀ s ⊗ₖ (1 : Matrix ω ω ℚ)) a b = 0 :=
    fun s a b l => by_contra fun o => by
      have := Nat.div_le_div_right (c := n) (deg_le (shift_le (left_ne_zero_of_mul o)))
      omega
  have e : mt ω n (sh T v₀ 1) = Matrix.of fun a b => if T - a.1.1.degree / n = T - b.1.1.degree / n then
      (sh T v₀ 1 ⊗ₖ (1 : Matrix ω ω ℚ)) a b else 0 := by
    ext a b
    have := (Nat.div_le_self _ n).trans a.1.2
    have := (Nat.div_le_self _ n).trans b.1.2
    simp only [mt, kroneckerMap_apply, of_apply, ite_mul, zero_mul]
    exact if_congr (by omega) rfl rfl
  have u : IsUnit (mt ω n (sh T v₀ 1)) := e ▸ isUnit_blockDiagonal_of_triangular_inverse (tr 1) (tr (-1)) (by
    rw [← mul_kronecker_mul, sh_add, add_neg_cancel, sh_zero, Matrix.mul_one, one_kronecker_one])
  refine ⟨u, ValLat.eq_of_le_of_val_le (e ▸ hC A _ _ _ _ _ _ (fun a => (Nat.sub_le _ _).trans_lt
    (Nat.lt_pow_succ_log_self one_lt_two T)) (tr 1) le_rfl) ?_⟩
  obtain ⟨s, hs⟩ := u.exists_left_inv
  have := length_map_le₆ (M := A.M) s ((ct n S).map (mt ω n (sh T v₀ 1)))
  rw [Sub.map_map, hs, Sub.map_one, PeriodBoundGradedLattices.Gr.length_cuts] at this
  exact ((PeriodBoundGradedLattices.Gr.length_cuts _).trans_le (length_map_le₆ _ _)).trans this
theorem low₂ (hC : CutProperty) (i : E * E' = 1) (e0 : 0 < e) (ht : ∀ m, Tay (h m) k e) (a : ℝ) :
    (Finset.univ.filter (Gd (V := V) (T := T) n e)).card * ∑ m, lg ((h m 1).step a ⊔ (h m 0).step b) ≤
      lg ((ct n (GG T v₀ E h k a)).map (mt ω n (sh T v₀ 1)) ⊔ ct n (GG T v₀ E h k b) : A.M.Sub _) := by
  rw [(cut_map_shift hC _).2]
  refine tri2 (E := E) _ _ fun c g u x => ?_
  obtain ⟨y, y₁, z, z₁, x⟩ := Sub.mem_sup.1 x
  obtain ⟨f, f₁, f₂, f₃⟩ := elt (v₀ := v₀) i e0 ht g 1 (u := y ()) y₁
  obtain ⟨f', g₁, g₂, g₃⟩ := elt (v₀ := v₀) i e0 ht g 0 (u := z ()) z₁
  rw [Nat.cast_zero, sh_zero, one_kronecker_one, Sub.map_one] at g₁
  rw [Nat.cast_one] at f₁
  refine ⟨f + f', Submodule.add_mem_sup (mem_cuts f₃ _ _ f₁) (mem_cuts g₃ _ _ g₁), ?_, fun w p q => ?_⟩ <;> rw [map_add, Pi.add_apply]
  · rw [f₂.1, g₂.1]; exact congrFun x ()
  · rw [f₂.2 w p q, g₂.2 w p q, add_zero]

end PeriodBoundJetGap.Gap.Crv
