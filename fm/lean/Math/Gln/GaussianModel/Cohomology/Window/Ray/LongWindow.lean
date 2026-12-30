import Gln.GaussianModel.Cohomology.Window.Ray.Diagonal

noncomputable section
namespace GaussianCohomology.Window
open RamanujanBound RamanujanBound.Variety Function TensorProduct Filter
open Algebra.TensorProduct (includeLeft includeRight)
variable {k : Type} [Field k] {X Z : Variety k} {B R Λ σ σ' : Type} [Ring B] [Algebra k B] [Ring Λ] [Algebra k Λ] [Ring R] [Algebra k R] [Norm R] [Neumann R]
  [Fintype σ] [LinearOrder σ] {S : X.System σ} {S' : X.System σ'} {n n' : ℕ}

open Ray in
theorem Ray.koszul_of_rows {V : WindowAlgebraModule k Λ B} (φ : Alg S n →ₐ[k] B) (ψ : Alg S' n' →ₐ[k] B) (comm : ∀ a b, φ a * ψ b = ψ b * φ a) (T : Z.System σ) {M : Z.Rep Λ}
    (D : ℤ → ℤ → Z.G) (hD : ∀ i l j, D i j = D l j + (i - l) • T.deg) (f : ∀ (i : Set.Ioc 0 (n : ℤ)) (j : Set.Ioc 0 (n' : ℤ)), M.Part (D i j) →ₗ[Λ] V)
    (inj : ∀ i j, Injective (f i j)) (range : ∀ i j, (f i j).range = (V.act (φ ((univ S n).e i) * ψ ((univ S' n').e j))).range)
    (act : ∀ s i l j m m', i.1 + 1 = l.1 → m'.val = T.val s • m.val → V.act (φ ((univ S n).x (.X s))) (f i j m) = f l j m')
    (G : ∀ i j, 0 < i → 0 < j → M.Good (D i j)) (g : ℤ) (l : 0 < g) (l' : g + Fintype.card σ ≤ n) : Koszul (V.comap φ) g := fun c hc z => by
  let x (s) := (V.act (φ ((univ S n).x (.X s)))).toAddMonoidHom
  have row (j : Set.Ioc 0 (n' : ℤ)) := koszul_of_parts (V := V.comap φ) (T := T) (D · j) l l' (hD · g j) (f · j) (inj · j) (fun s i l => act s i l j)
    (fun p => Mod.koszulExact_of_good T.irr_le fun U _ => by simpa [hD (g + U.card) g] using G (g + U.card) j (by omega) j.2.1)
    (fun i => (V.act (φ ((univ S n).e i) * ψ ((univ S' n').e j))).range) (range · j) (fun U => V.act (ψ ((univ S' n').e j)) (c U))
    (fun U => let ⟨v, e⟩ := hc U; ⟨v, (V.act_mul ..).trans (congrArg _ e)⟩) fun U =>
      (map_kos (x := x) (y := x) (V.act (ψ _)).toAddMonoidHom (fun s v => by simp [x, ← V.act_mul, comm]) c U).symm.trans ((congrArg _ (z U)).trans (map_zero _))
  choose b m e using row
  refine ⟨fun U => ∑ j, b j U, fun U => sum_mem fun j _ => ?_, fun U => ?_⟩
  · obtain ⟨v, q⟩ := m j U
    rw [comm, V.act_mul] at q; exact ⟨_, q⟩
  · have : kos x (fun U => ∑ j, b j U) U = ∑ j, kos x (b j) U := by simpa only [kos, map_sum, Finset.smul_sum] using Finset.sum_comm
    refine this.trans ((Finset.sum_congr rfl fun j _ => e j U).trans ?_)
    rw [← LinearMap.sum_apply, ← map_sum, ← map_sum, ← Finset.sum_subtype (.Ioc 0 (n' : ℤ)) (by simp) (univ S' n').e, sum_e, map_one, V.act_one]

variable [X.Projective] [Fintype σ'] [LinearOrder σ']

structure Long (S : X.System σ) (n : ℕ) : Prop where
  spans : Spans S
  pos : 0 < n
  out : ∃ W : Window X (Ray.Alg S n), Ray.Tests W.test ∧ W.Geometric (Ray.chart S n) S.deg

theorem eventually_long [X.IsSmooth] (h : X.VeryAmple S.deg) (e : Submodule.span k (.range S.val) = X.deg S.deg) : ∀ᶠ n in atTop, Long S n :=
  ((eventually_gt_atTop 0).and (Ray.eventually_geometric ⟨h, e⟩)).mono fun _ q => ⟨⟨h, e⟩, q.1, q.2⟩

namespace Long
variable (L : Long S n) (L' : Long S' n')

def window : Window X (Ray.Alg S n) := L.out.choose

theorem regular_iff {V : WindowAlgebraModule k Λ (Ray.Alg S n)} : L.window.test.Regular V ↔ ∀ g : ℤ, 0 < g → g + Fintype.card σ ≤ n → Ray.Koszul V g := L.out.choose_spec.1 V

variable [X.IsSmooth]

theorem restricts {M : X.Rep R} (s : M.IsSheaf) (g : ∀ i : ℤ, 0 < i → M.Good (i • S.deg)) {V f} (r : (Ray.chart S n).Restricts M V f) :
    L.window.test.Regular V ∧ L.window.clMod V = M.cl :=
  ⟨L.regular_iff.2 fun i l l' => Ray.koszul_of_restricts r l l' fun _ => Mod.koszulExact_of_good S.irr_le fun T _ => by simpa [add_smul] using g (i + T.card) (by omega),
    L.out.choose_spec.2.clMod s g r⟩

omit [X.IsSmooth] in
theorem regular₂ {M : (X.prod X).Rep Λ} (g : ∀ i j : ℤ, 0 < i → 0 < j → M.Good (i • S.deg, j • S'.deg)) {V f}
    (r : ((Ray.chart S n).prod (Ray.chart S' n')).Restricts M V f) : (L.window.prod L'.window).test.Regular V := by
  have act {i l j t} (p : (Ray.chart S n).Arrow i l) (q : (Ray.chart S' n').Arrow j t) (m : M.Part (i.1 • S.deg, j.1 • S'.deg)) (m' : M.Part (l.1 • S.deg, t.1 • S'.deg))
      (e : m'.val = outer (p.1.aeval S.val) (q.1.aeval S'.val) • m.val) :
      V.act ((Ray.univ S n).x p.1 ⊗ₜ (Ray.univ S' n').x q.1) (f (i, j) m) = f (l, t) m' := r.act (i := (i, j)) (j := (l, t)) (p, q) m m' e
  refine Test.regular_prod.2 ⟨L.regular_iff.2 ?_, L'.regular_iff.2 ?_⟩
  · refine Ray.koszul_of_rows includeLeft includeRight (by simp) (pullSystem (X.fst X) S) (fun i j => (i • S.deg, j • S'.deg)) (fun _ _ _ => by product_degrees)
      (fun i j => f (i, j)) (fun _ _ => r.inj _) (fun i j => by simpa using r.range (i, j)) (fun s i l j m m' e q => ?_) g
    have := act ⟨.X s, 1, MvPolynomial.isHomogeneous_X k s, e⟩ (j := j) (t := j) ⟨1, 0, MvPolynomial.isHomogeneous_one σ' k, add_zero _⟩ m m'
    simp only [MvPolynomial.aeval_X, map_one] at this
    exact this q
  · refine Ray.koszul_of_rows (S := S') (S' := S) (n := n') (n' := n) (V := V) includeRight includeLeft (by simp) (pullSystem (X.snd X) S') (fun i j => (j • S.deg, i • S'.deg)) (fun _ _ _ => by product_degrees)
      (fun i j => f (j, i)) (fun _ _ => r.inj _) (fun i j => by simpa using r.range (j, i)) (fun s i l j m m' e q => ?_) fun i j a b => g j i b a
    have := act (i := j) (l := j) ⟨1, 0, MvPolynomial.isHomogeneous_one σ k, add_zero _⟩ ⟨.X s, 1, MvPolynomial.isHomogeneous_X k s, e⟩ m m'
    simp only [MvPolynomial.aeval_X, map_one] at this
    exact this q

theorem restricts₂ {M : (X.prod X).Rep R} (s : M.IsSheaf) (g : ∀ i j : ℤ, 0 < i → 0 < j → M.Good (i • S.deg, j • S'.deg)) {V f}
    (r : ((Ray.chart S n).prod (Ray.chart S' n')).Restricts M V f) : (L.window.prod L'.window).test.Regular V ∧ (L.window.prod L'.window).clMod V = M.cl :=
  ⟨L.regular₂ L' g r, L.out.choose_spec.2.clMod₂ L'.out.choose_spec.2 s g r⟩

end Long
end GaussianCohomology.Window
