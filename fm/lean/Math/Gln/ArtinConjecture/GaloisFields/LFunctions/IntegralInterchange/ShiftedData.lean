import Gln.ArtinConjecture.GaloisFields.LFunctions.IntegralInterchange.PolynomialFamily
set_option autoImplicit false
open MeasureTheory Complex Filter
open scoped Classical ComplexConjugate Topology
noncomputable section
namespace ArtinGaloisProofs.A6Swap
open ArtinGalois ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies ArtinGalois.A6 ArtinGalois.LabelledConfigurationBounds ArtinGaloisProofs.GroupExpansionBounds

variable {B : Base} {W : TowerWithFamilies B} {c : Consts} {i : W.Fam}

theorem sh_add (f g : B.P → ℂ) (u : ℂ) : sh (f + g) u = sh f u + sh g u := by
  funext p; simp [sh, add_mul]

theorem sh_lsum {α : Type} (l : List α) (f : α → B.P → ℂ) (u : ℂ) :
    sh (l.map f).sum u = (l.map fun x => sh (f x) u).sum := by
  induction l with
  | nil => funext p; simp [sh]
  | cons x l ih => rw [List.map_cons, List.sum_cons, sh_add, ih, List.map_cons, List.sum_cons]

theorem sh_sh (hnm : ∀ p : B.P, (nm p : ℂ) ≠ 0) (f : B.P → ℂ) (α u : ℂ) : sh (sh f α) u = sh f (α + u) := by
  funext p; simp only [sh, neg_add, cpow_add _ _ (hnm p), mul_assoc]

theorem pr_sh_left_eq_pr_sh_right (hb : ∀ p : B.P, nm (bar p) = nm p) (a b : B.P → ℂ) (u : ℂ) : pr (sh a u) b = pr a (sh b u) := by
  unfold pr; refine tsum_congr fun p => ?_; simp only [sh, hb]; ring

theorem norm_tsum_sh_mul_x_le {a : B.P → ℂ} (ha : (Function.support a).Finite) (hn1 : ∀ p : B.P, 1 ≤ (nm p : ℝ)) {u : ℂ}
    (hu : 0 ≤ u.re) {Nx : ℝ} (hx : ∀ p g, ‖W.x i p g‖ ≤ Nx) (g : W.K) :
    ‖∑' p, sh a u p * W.x i p g‖ ≤ ∑ p ∈ ha.toFinset, ‖a p‖ * Nx := by
  rw [tsum_eq_sum (s := ha.toFinset) fun p hp => by
    rw [Set.Finite.mem_toFinset, Function.mem_support, not_not] at hp; simp [sh, hp]]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun p _ => ?_)
  have hpos : (0 : ℝ) < nm p := lt_of_lt_of_le one_pos (hn1 p)
  rw [norm_mul, sh, norm_mul, Complex.norm_natCast_cpow_of_pos (by exact_mod_cast hpos)]
  have h1 : (nm p : ℝ) ^ (-u).re ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (hn1 p) (by simp only [neg_re]; linarith)
  calc ‖a p‖ * (nm p : ℝ) ^ (-u).re * ‖W.x i p g‖ ≤ ‖a p‖ * 1 * Nx := by
        gcongr
        · exact hx p g
    _ = ‖a p‖ * Nx := by ring

theorem rep_lo (hmul : ∀ ℓ Λ : ℝ, ∀ f ∈ W.LenK i ℓ, ∀ f' ∈ W.LenK i Λ, f * f' ∈ W.LenK i (ℓ * Λ))
    (hmono : Monotone (W.LenK i)) (hnm : ∀ p : B.P, (nm p : ℂ) ≠ 0) {Y : Type} [TopologicalSpace Y] {V : Set Y}
    {u : Y → ℂ} (hu : ContinuousOn u V) {Λ : ℝ} (lo : List (B.P → ℂ))
    (hlo : ∀ a ∈ lo, (Function.support a).Finite ∧ ∀ p, a p ≠ 0 → pl p ∉ W.S ∧ (nm p : ℝ) ≤ Λ) :
    Rep W i V (fun y g => (lo.map fun a => ∑' p, sh a (u y) p * W.x i p g).prod) (Λ ^ lo.length) := by
  induction lo with
  | nil => simpa using rep_one (W := W) (i := i) V
  | cons a lo ih =>
    have h := rep_mul (hmul _ _) hmono hnm (ih fun b hb => hlo b (by simp [hb])) a (hlo a (by simp)).1
      (hlo a (by simp)).2 hu
    have e : (fun y g => ((a :: lo).map fun a => ∑' p, sh a (u y) p * W.x i p g).prod) =
        fun y g => (lo.map fun a => ∑' p, sh a (u y) p * W.x i p g).prod * ∑' p, sh a (u y) p * W.x i p g := by
      funext y g; simp [List.prod_cons, mul_comm]
    rw [e, List.length_cons, pow_succ]
    exact h

theorem entries_le {Y : Type} {L' : List (ParametricGroupFunctions B Y)}
    (hr : ∀ g ∈ L', g.2.length ≤ c.R) : (entries L').length ≤ L'.length * c.R := by
  induction L' with
  | nil => simp [entries]
  | cons g L' ih =>
    have h1 := hr g (by simp)
    have h2 := ih fun g' hg' => hr g' (by simp [hg'])
    simp only [entries, List.flatMap_cons, List.length_append, List.length_map] at h2 ⊢
    simp only [List.length_cons]
    nlinarith

structure Dat (W : TowerWithFamilies B) (c : Consts) (i : W.Fam) (legs : List (B.P → ℂ)) (A₀ : B.P → ℂ)
    (L M₀ Λ Mb Cl : ℝ) (nmax : ℕ) : Prop where
  X : Ctx W c i legs A₀ L M₀
  mean : MeanValueSeriesProperties.Mean
  pb : B.toPlaces.HasBoundedNormMultiplicity
  a3 : W.A3 c
  mul : ∀ ℓ Λ' : ℝ, ∀ f ∈ W.LenK i ℓ, ∀ f' ∈ W.LenK i Λ', f * f' ∈ W.LenK i (ℓ * Λ')
  mono : Monotone (W.LenK i)
  Λ1 : 1 ≤ Λ
  legS : ∀ a ∈ legs, ∀ p, a p ≠ 0 → pl p ∉ W.S ∧ (nm p : ℝ) ≤ Λ
  Cl0 : 0 ≤ Cl
  lf : ∀ a ∈ legs, ∀ v : ℂ, 0 ≤ v.re → ∀ g, ‖∑' p, sh a v p * W.x i p g‖ ≤ Cl
  ball : ∀ (m : ℕ) (ξ : Fin m → KindPoint B) (α : Fin m → ℂ), m ≤ nmax →
    (∀ k, FactorConvergenceClaims.MembersInStrip W c i (2 * W.ι i) (ξ k) ∧ 0 ≤ (α k).re) → ∀ v : ℂ, 0 ≤ v.re →
      ∀ p, ‖(sh A₀ v + ∑ k, sh (chG W (ξ k)) (α k)) p‖ ≤ Mb * (nm p : ℝ) ^ (-c.ϑ / 2)

end ArtinGaloisProofs.A6Swap
