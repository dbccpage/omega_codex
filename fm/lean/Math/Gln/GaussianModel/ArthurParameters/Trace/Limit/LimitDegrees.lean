import Gln.GaussianModel.ArthurParameters.Trace.Limit.DegreeAsTrace

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace ArthurParameters.Limit
open Matrix Cartan Satake Trace Chow
variable {ι n k : Type} [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n] [Field k] [IsAlgClosed k] {C : Cartan ι} {G : Chevalley C n}
  {u w w' E : List C.Node} {d e : ℕ}

def after (i : ℕ) : (Fin d → ℤ) →+ Fin e → ℤ := comb fun j => unit (i + j)

def before (i : ℕ) : (Fin d → ℤ) →+ Fin e → ℤ := comb fun j => -unit (i - 1 - j)

def rotated (q i ℓ : ℕ) : (Fin d → ℤ) →+ Fin e → ℤ := comb fun j => if j < ℓ then q • unit (i + ℓ + j) else unit (i + j - ℓ)

theorem bundle_after {ε : Satake.Sub w} {a : Satake.Sub u} {b : Satake.Sub E} (hw : w = u ++ E) (h : ε.1 = a.1 ++ b.1) {i} (e : u.length = i) :
    (bundle ε).comp (after i) = walk u a.1 • bundle b := unit_ext fun j l => by
  subst hw e
  simp [bundle, after, comb_unit _ l, comb_unit (d := (u ++ E).length) _ (j := u.length + j) (by simpa), h, line_append]

theorem bundle_before {ε : Satake.Sub w} {a : Satake.Sub u} {b : Satake.Sub E} {r} (hw : w = u ++ E.reverse ++ w') (h : ε.1 = a.1 ++ b.1.reverse ++ r) :
    (bundle ε).comp (before (u.length + E.length)) = (walk u a.1 * (walk E b.1)⁻¹) • bundle b := unit_ext fun j l => by
  have lt : u.length + E.length - 1 - j < w.length := by simp [hw]; omega
  simp only [AddMonoidHom.comp_apply, AddMonoidHom.smul_apply, bundle, before, comb_unit _ l, map_neg, comb_unit _ lt]
  rw [h, hw, List.append_assoc, List.append_assoc, line_append, ite_eq_right (by omega), ← Sub.moves_reverse, line_append, ite_eq_left (by simp; omega),
    line_reverse b (j := u.length + E.length - 1 - j - u.length) (by omega)]
  simp [mul_smul]

theorem lift_act {A : Type} [AddCommGroup A] (y : C.AffWeyl) (e : A →+ Frac ι) (P) : Chow.Sym.lift (y • e) P = y • Chow.Sym.lift e P := by
  induction P using Chow.Sym.induction <;> simp [*]

theorem bend_limit_degree {z : Chow.Cycle (G.B w k)} {x : Mat E E} (hw : w = E ++ E.reverse) (keeps : Keeps (H E) (H E) x) (h : HasClass z (correspondenceCycle x w)) (P Q) :
    Forgets (∑ i : Satake.Sub E × Satake.Sub E, x i.1 i.2 / euler E i.1.1 * Chow.Sym.lift (bundle i.2) P * Chow.Sym.lift (bundle i.1) Q)
      (degree z (Chow.Sym.map (before (E.length + E.length)) P * Chow.Sym.map (after 0) Q)) := by
  subst hw
  convert h _ using 2
  refine Fintype.sum_equiv (((Equiv.refl _).prodCongr Sub.reverse).trans Sub.append) _ _ fun ⟨a, b⟩ => ?_
  change _ = correspondenceCycle x _ (.append (a, b.reverse)) / tangent (.append (a, b.reverse)) * Chow.Sym.lift (bundle (.append (a, b.reverse))) _
  by_cases z : x a b = 0
  · simp [z]
  have e : walk E a.1 = walk E b.1 := by simpa only [wordOf_endpoint] using keeps a b z
  have : (bundle (.append (a, b.reverse))).comp (after 0) = bundle a := unit_ext fun j l => by
    simp [bundle, after, comb_unit _ l, comb_unit (d := (E ++ E.reverse).length) _ (j := j) (by simp; omega), line_append, l]
  rw [map_mul, Chow.Sym.lift_map, Chow.Sym.lift_map, this, bundle_before (a := a) (b := b) (w' := []) (r := []) (by simp) (by simp), tangent, Even.neg_one_pow (by simp)]
  simp [e, euler_append, euler_reverse, mul_div_mul_right, mul_assoc]

theorem degree_limit {α β : Chow.Cycle (G.B (u ++ w) k)} {z : Chow.Cycle (G.B w' k)} (hw : w = E.reverse ++ E) (hw' : w' = E ++ E.reverse) {μ ν y}
    (a : Localises α bundle μ) (b : Localises β bundle ν)
    (hμ : ∀ ε, μ ε ≠ 0 → walk ((u ++ w).take (u.length + E.length)) ε.1 = y ∧ walk u ε.1 = 1)
    (hν : ∀ ε, ν ε ≠ 0 → walk ((u ++ w).take (u.length + E.length)) ε.1 = y ∧ walk (u ++ w) ε.1 ≠ 1)
    {x A : Mat E E} (keeps : Keeps (H E) (H E) x) (hz : HasClass z (correspondenceCycle x w')) {q : ℕ} (ne : q ≠ 0)
    (deg : ∀ P, degree (α + β) (Chow.Sym.map (rotated q u.length E.length) P) = degree z P) {i j} (hA : IsHom (H E) (H E) i A) {Ψ P}
    (r : Reduces (w := w) j Ψ P) (hΨ : ∀ ε (b c : Satake.Sub E), ε.1 = b.1.reverse ++ c.1 → Ψ ε = (walk E b.1)⁻¹ • (A b c * euler E c.1)) :
    degree α (Chow.Sym.map (after u.length) P) = graded q y⁻¹ (x * A) / q ^ E.length := by
  have (ε : Satake.Sub (u ++ w)) : ∃ (a : Satake.Sub u) (t : Satake.Sub w) (b c : Satake.Sub E), ε.1 = a.1 ++ t.1 ∧ t.1 = b.1.reverse ++ c.1 := by
    subst hw
    obtain ⟨⟨a, t⟩, rfl⟩ := Sub.append.surjective ε
    obtain ⟨⟨b, c⟩, rfl⟩ := Sub.append.surjective t
    obtain ⟨b, rfl⟩ := Sub.reverse.surjective b
    exact ⟨a, .append (b.reverse, c), b, c, rfl, rfl⟩
  choose s t f g e e' using this
  have mid (ε : Satake.Sub (u ++ w)) : walk ((u ++ w).take (u.length + E.length)) ε.1 = walk u (s ε).1 * (walk E (f ε).1)⁻¹ := by
    rw [show (u ++ w).take (u.length + E.length) = u ++ E.reverse by simp [hw, List.take_length_add_append], e, walk_append, e', ← Sub.moves_reverse, walk_left]; simp
  let Λ : _ →ₗ[ℂ] _ →ₗ[ℂ] ℂ := ((LinearMap.mul ℂ _).compl₁₂ (Chow.Sym.map (before (d := E.length) (u.length + E.length))).toLinearMap
    (Chow.Sym.map (after (d := E.length) (u.length + E.length))).toLinearMap).compr₂ (degree (α + β))
  have total (P Q) : Forgets (∑ ε, (y⁻¹ • μ ε + y⁻¹ • ν ε) * Chow.Sym.lift (bundle (f ε)) P * Chow.Sym.lift (bundle (g ε)) Q) (Λ P Q) := by
    change Forgets _ (degree (α + β) (Chow.Sym.map _ P * Chow.Sym.map _ Q))
    rw [map_add, LinearMap.add_apply]
    convert Forgets.act y⁻¹ ((a _).add (b _)) using 1
    rw [← Finset.sum_add_distrib, Finset.smul_sum]; congr! 1 with ε
    rw [← smul_add, ← add_mul]
    by_cases! z : μ ε = 0 ∧ ν ε = 0
    · simp [z]
    have h := (mid ε).symm.trans ((not_and_or.1 (not_and.2 z)).elim (hμ ε · |>.1) (hν ε · |>.1))
    rw [map_mul, Chow.Sym.lift_map, Chow.Sym.lift_map, bundle_before (a := s ε) (b := f ε) (w' := E) (r := (g ε).1) (by simp [hw]) (by rw [e, e']; simp),
      bundle_after (a := .append (s ε, (f ε).reverse)) (b := g ε) (by simp [hw]) (by rw [e, e']; simp) (by simp)]
    simp [walk_append, h, lift_act, mul_assoc]
  have start {ε} (n : μ ε ≠ 0) : walk u (s ε).1 = 1 ∧ (walk E (f ε).1)⁻¹ = y := by
    obtain ⟨p, q⟩ := hμ ε n
    rw [e, walk_left] at q; exact ⟨q, by rwa [mid, q, one_mul] at p⟩
  have main := forgets_graded (μ := (y⁻¹ • μ ·)) (ν := (y⁻¹ • ν ·)) (a := f) (b := g) (y := y⁻¹) (x := x)
    (fun ε n => inv_eq_iff_eq_inv.1 (start (right_ne_zero_of_smul n)).2) (fun ε n h => ?_) ne hA fun i j v p z m => ?_
  · refine (r.2 (μ := μ) (e := t) (degree α ∘ₗ (Chow.Sym.map (after u.length)).toLinearMap) fun Q => ?_).unique ?_
    · convert a (Chow.Sym.map (after (d := w.length) (e := (u ++ w).length) u.length) Q :) using 2 with ε
      by_cases n : μ ε = 0
      exacts [by simp [n], congrArg _ (.trans (by rw [bundle_after rfl (e ε) rfl, (start n).1, one_smul]) (Chow.Sym.lift_map (bundle ε) (after u.length) Q).symm), rfl]
    convert main.act y using 1
    rw [Finset.smul_sum]; congr! 1 with ε
    by_cases n : μ ε = 0
    exacts [by simp [n], by simp [hΨ _ _ _ (e' ε), (start n).2]]
  · obtain ⟨p, q⟩ := hν ε (right_ne_zero_of_smul n)
    rw [e, walk_append, e', congrArg (walk · _) hw, ← Sub.moves_reverse, walk_append, h, ← p, mid] at q
    simp at q
  obtain ⟨⟨P, p⟩, Q, m⟩ := And.intro (exists_reduces p) (exists_reduces m)
  have := p.pair m (Λ.compl₂ (Chow.Sym.lift ((q : ℂ) • c₁)).toLinearMap) fun P Q => by
    convert bend_limit_degree hw' keeps hz P Q using 1
    have len : w'.length = E.length + E.length := by simp [hw']
    rw [← deg, map_mul, Chow.Sym.map_map, Chow.Sym.map_map]
    refine congrArg (degree (α + β)) (congrArg₂ (· * ·) (congrArg (Chow.Sym.map · P) (unit_ext fun j l => ?_))
      (Chow.Sym.ext (φ := (Chow.Sym.map _).comp (Chow.Sym.lift _)) (fun g => ?_) Q))
    · simp only [AddMonoidHom.comp_apply, before, rotated, comb_unit _ l, map_neg]
      rw [comb_unit _ (by omega), ite_eq_right (by omega)]; congr 2; omega
    rw [show (rotated q u.length E.length).comp (after (d := E.length) (e := w'.length) 0) = q • after (e := (u ++ w).length) (u.length + E.length) from
      unit_ext fun j l => by simp [after, rotated, comb_unit _ l, comb_unit _ (show j < w'.length by omega), l, -nsmul_eq_mul]]
    simp [Nat.cast_smul_eq_nsmul, -nsmul_eq_mul]
  convert p.pair m Λ total using 1
  rw [show integral E (z * x *ᵥ v) = _ from ?_, this.eq]
  · have : Chow.Sym.lift c₁ Q = Q := Chow.Sym.map_id Q
    simp [m.1, this, zpow_ne_zero j (Nat.cast_ne_zero (R := ℂ) |>.2 ne)]
  · simp only [integral_apply, Fintype.sum_prod_type, Pi.mul_apply, mulVec, dotProduct, Finset.mul_sum, Finset.sum_div]; congr! 2; ring

end ArthurParameters.Limit
