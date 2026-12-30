import Gln.GaussianModel.AbcAndZeta.ModuloPrime.CenteredPoint.HarderNarasimhanFibres
import Gln.GaussianModel.AbcAndZeta.ModuloPrime.Family.Lattice
import Gln.GaussianModel.AbcAndZeta.ModuloPrime.ParabolicBundle.HarderNarasimhan.MaximalNorm
import Gln.GaussianModel.AbcAndZeta.ModuloPrime.Plane.Superadditivity
later_mathlib

open Function Discrete CatZeroCone EuclideanCone ParabolicBundle OnePoint
open scoped NNReal RealInnerProductSpace

noncomputable section

namespace ModP.CenteredFamily

open IsSelfAbsorbing

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] {G : GaussianModel K} [G.IsModP p]
  {ι Γ Γ' Δ Δ' : Type} [Fintype ι] [Fintype Γ] [Fintype Γ'] [Fintype Δ] [Fintype Δ']
  [AddCommGroup Γ] [AddCommGroup Γ'] [AddCommGroup Δ] [AddCommGroup Δ']
  {ν : OnePoint ι ↪ OnePoint K} {s : OnePoint K} {φ : ι → Δ →+ Γ} {ψ : ι → Δ' →+ Γ'} {κ : Δ →+ Γ}
  {f : CenteredFamily G.M.Filtration Γ} {f' : CenteredFamily G.M.Filtration Γ'}
  {u w : CenteredFamily G.M.Filtration Δ} {u' w' : CenteredFamily G.M.Filtration Δ'}

local notation "N" => (Fintype.card ι : ℝ≥0)

local notation:70 x " ⊗[" κ "] " y:71 => comap (prod x y) _ (isBalanced_shearHom κ)

variable (κ) in
abbrev graphHom : Δ →+ Γ × Δ := (-κ).prod (.id Δ)

theorem shear_zero_coneAdd : f ⊗[κ] 0 ∔ prod 0 w = f ⊗[κ] w := by
  rw [← leAlong_iff_comap_shear_prod_eq.1 (LeAlong.zero_left (f := κ))]
  exact (comap_add ..).symm.trans (by simp [prod_add_prod])

theorem leAlong_shear [f.IsSelfAbsorbing] : LeAlong ((AddMonoidHom.id Γ).coprod κ) f (f ⊗[κ] w) :=
  le_self.prod_fst.comap_right (isBalanced_shearHom κ)

variable (φ f u w) in
def translates (v : OnePoint ι) : CenteredFamily G.M.Filtration (Γ × Δ) :=
  v.elim (.prod 0 w) (f ⊗[φ ·] u)

local notation "y[" φ ", " f ", " u ", " w "]" => harderNarasimhanFibre ν (translates φ f u w)
local notation "Ker" z:max => meetAlong z 0 (AddMonoidHom.inl ..)
local notation "Im" z:max => restrict z (AddMonoidHom.inl ..)

theorem harderNarasimhanFibre_translates_leAlong {π : Γ' →+ Γ} {χ : Δ' →+ Γ} {g : Δ' →+ Δ}
    (left : LeAlong π f f') (middle : LeAlong g u u') (right : LeAlong g w w')
    (comm : ∀ a d, φ a (g d) + χ d = π (ψ a d)) :
    LeAlong ((π.coprod χ).prod (g.comp (.snd ..))) (y[φ, f, u, w] s) (y[ψ, f', u', w'] s) :=
  .harderNarasimhanFibre ν s <| OnePoint.rec (LeAlong.zero_left.prod_left right.prod_snd) fun a =>
    (left.prod middle).comap _ _ _ (funext (by simp [← comm, add_comm, add_assoc]))

theorem inner_one_harderNarasimhanFibre_translates :
    ⟪1, y[φ, f, u, w] s⟫ = ⟪1, N • f⟫ + ⟪1, w ∔ N • u⟫ := by
  simp [inner_one_harderNarasimhanFibre, sum_eq_apply_infty_add_sum, translates, inner_one_add,
    EuclideanCone.inner_smul_right]
  ring

section Kernel

variable [f.IsSelfAbsorbing] [u.IsSelfAbsorbing] [w.IsSelfAbsorbing]

instance : ∀ v, (translates φ f u w v).IsSelfAbsorbing :=
  OnePoint.rec .prod fun _ => .comap ..

theorem meetAlong_eq_of_le_restrict (le : N • f ≤ Im (y[φ, f, u, w] s)) :
    Ker (y[φ, f, u, w] s) = prod 0 (w ∔ N • u) := by
  have weights : ∀ v, LeAlong Prod.snd (v.elim w fun _ => u) (translates φ f u w v) :=
    OnePoint.rec (le_self (x := w)).prod_snd fun a =>
      (le_self (x := u)).prod_snd.comap_right (isBalanced_shearHom (φ a))
  have fibre : LeAlong Prod.snd (w ∔ N • u) (y[φ, f, u, w] s) := by
    simpa [harderNarasimhanFibre_elim_const] using LeAlong.harderNarasimhanFibre ν s weights
  have unseen : LeAlong (AddMonoidHom.inl Γ Δ) (prod 0 (w ∔ N • u)) 0 :=
    LeAlong.zero_left.prod_left .zero
  have mass : ⟪1, Ker (y[φ, f, u, w] s)⟫ + ⟪1, Im (y[φ, f, u, w] s)⟫ =
      ⟪1, N • f⟫ + ⟪1, prod (0 : CenteredFamily _ Γ) (w ∔ N • u)⟫ := by
    simp [inner_one_meetAlong_add, inner_one_harderNarasimhanFibre_translates]
  exact (eq_of_le_of_inner_one_le (le_meetAlong (LeAlong.zero_left.prod_left fibre) unseen)
    (by linarith [inner_le_inner (x := 1) le])).symm

end Kernel

theorem norm_harderNarasimhanFibre_translates {E D} (hED : Uniform (pair E D)) : ‖y[φ, f, 0, w] s‖ =
    ‖harderNarasimhanFiltration₂ ν (·.elim (w D) fun a => f (E + φ a ∘ D))‖ := by
  rw [← norm_apply _ (pair E D), harderNarasimhanFibre_apply _ _ _ hED, norm_harderNarasimhanFibre]
  congr! with v
  cases v <;> simp [translates, prod, hED, hED.comp (isBalanced_shearHom _)] <;> rfl

variable (ν φ f w) in
def Saturates : Prop := ‖w‖ ^ 2 + ‖N • f‖ ^ 2 ≤ ‖y[φ, f, 0, w] ∞‖ ^ 2

variable (s) in
theorem saturates_iff : Saturates ν φ f w ↔ ‖w‖ ^ 2 + ‖N • f‖ ^ 2 ≤ ‖y[φ, f, 0, w] s‖ ^ 2 := by
  obtain ⟨E, D, hED⟩ := exists_uniform_pair Γ Δ
  simp only [Saturates, norm_harderNarasimhanFibre_translates hED]

namespace Saturates

theorem of_leAlong (le : ∀ a, LeAlong (φ a) f w) : Saturates ν φ f (N • w) := by
  have balanced : harderNarasimhanFiltration₂ ν (translates φ f 0 (N • w)) = .const (N • f.prod w) :=
    harderNarasimhanFiltration₂_eq_const_smul ν (i := ∞) (y := prod 0 w) card_eq (by simp [translates, smul_prod])
      (OnePoint.rec (by simp) fun a _ =>
        shear_zero_coneAdd.trans (leAlong_iff_comap_shear_prod_eq.1 (le a)))
  rw [Saturates, harderNarasimhanFibre, balanced, LimitBundleFiltration.fibre_const,
    smul_prod, norm_prod_sq,
    add_comm]

section Tests

variable [f.IsSelfAbsorbing] [w.IsSelfAbsorbing]

theorem of_le_restrict (le : N • f ≤ Im (y[φ, f, 0, w] s)) : Saturates ν φ f w := by
  have parts : ‖w‖ ^ 2 + ‖Im (y[φ, f, 0, w] s)‖ ^ 2 = ‖y[φ, f, 0, w] s‖ ^ 2 := by
    simpa [meetAlong_eq_of_le_restrict le, norm_prod_sq] using
      norm_meetAlong_sq_add (y[φ, f, 0, w] s) 0 (.inl Γ Δ)
  grw [saturates_iff s, norm_sq_le le, parts]

theorem of_leAlong_graphHom (le : LeAlong (graphHom κ) (y[φ, f, 0, w] s) w) :
    Saturates ν φ f w := by
  have weights : ∀ v, LeAlong (·, 0) (translates φ f 0 w v) (v.elim 0 fun _ => f) :=
    OnePoint.rec (LeAlong.zero_left.prod_left .zero) fun _ =>
      (le_self.prod_left .zero).comap_left _ _ (funext (by simp))
  have first : LeAlong (·, 0) (y[φ, f, 0, w] s) (N • f) := by
    simpa [harderNarasimhanFibre_elim_const] using LeAlong.harderNarasimhanFibre ν s weights
  have below : y[φ, f, 0, w] s ≤ N • f ⊗[κ] w :=
    ((first.prod_right le).comap_right _).congr (by simp)
  have eq : y[φ, f, 0, w] s = N • f ⊗[κ] w :=
    eq_of_le_of_inner_one_le below (by simp [inner_one_harderNarasimhanFibre_translates])
  rw [saturates_iff s, eq, norm_comap, norm_prod_sq, add_comm]

end Tests

variable (h : Saturates ν φ f w)
include h

theorem harderNarasimhanFibre_eq (a : ι) : y[φ, f, 0, w] (ν a) = N • f ⊗[φ a] w := by
  have sum (a) : prod 0 w ∔ N • (f ⊗[φ a] 0) = N • f ⊗[φ a] w := by
    simp [← shear_zero_coneAdd (w := w), coneAdd_comm, ← comap_smul, smul_prod]
  refine (harderNarasimhanFibre_eq_coneAdd_smul_of_sum_norm_sq_le ?_ a).trans (sum a)
  have long : ‖w‖ ^ 2 + ‖N • f‖ ^ 2 ≤ ‖harderNarasimhanFiltration₂ ν (translates φ f 0 w)‖ ^ 2 :=
    (pow_le_pow_left₀ (EuclideanCone.norm_nonneg _)
      (LimitBundleFiltration.norm_fibre_le _ ∞) 2).trans' h
  simpa [sum, norm_prod_sq, add_comm, mul_add] using! mul_le_mul_of_nonneg_left long (N).coe_nonneg

theorem dilate (c : ℝ≥0) : Saturates ν φ (f.dilate c) (w.dilate c) := by
  obtain ⟨E, D, hED⟩ := exists_uniform_pair Γ Δ
  let z (v : OnePoint ι) (c) := v.elim (w.dilate c D) fun a => f.dilate c (E + φ a ∘ D)
  have data : ∀ v, IsCenteredPath (z v) :=
    OnePoint.rec (w.isCenteredPath_dilate D) fun _ => f.isCenteredPath_dilate _
  have scaled : ‖harderNarasimhanFiltration₂ ν (z · c)‖ = c * ‖harderNarasimhanFiltration₂ ν (z · 1)‖ := by
    simpa only [norm_harderNarasimhanFibre] using (IsCenteredPath.fibre data ν ∞).norm_eq c
  rw [Saturates, norm_harderNarasimhanFibre_translates hED] at h ⊢
  calc _ = c ^ 2 * (‖w‖ ^ 2 + ‖N • f‖ ^ 2) := by
        simp only [← dilate_smul, ← inner_self, inner_dilate, mul_add]
    _ ≤ c ^ 2 * ‖harderNarasimhanFiltration₂ ν (z · 1)‖ ^ 2 := by
        simpa [z] using mul_le_mul_of_nonneg_left h (sq_nonneg _)
    _ = _ := by rw [← mul_pow, ← scaled]

theorem mono_right [Nonempty ι] {ψ : ι → Δ' →+ Γ} {g : Δ' →+ Δ} [f.IsSelfAbsorbing]
    [w'.IsSelfAbsorbing] (le : LeAlong g w w') (χ : Δ' →+ Γ := 0)
    (comm : ∀ a d, φ a (g d) + χ d = ψ a d := by simp) : Saturates ν ψ f w' := by
  obtain ⟨a⟩ := ‹Nonempty ι›
  have first : LeAlong ((AddMonoidHom.id Γ).coprod (φ a)) (N • f) (y[φ, f, 0, w] (ν a)) :=
    h.harderNarasimhanFibre_eq a ▸ leAlong_shear
  have larger : LeAlong _ (y[φ, f, 0, w] (ν a)) (y[ψ, f, 0, w'] (ν a)) :=
    harderNarasimhanFibre_translates_leAlong (π := .id Γ) le_self .zero_left le comm
  exact of_le_restrict ((first.trans (larger.trans leAlong_joinAlong_left)).congr (by simp))

variable [w.IsSelfAbsorbing]

theorem leAlong_graphHom (a : ι) : LeAlong (graphHom (φ a)) (y[φ, f, 0, w] (ν a)) w :=
  h.harderNarasimhanFibre_eq a ▸ (LeAlong.zero.prod_left le_self).comap_left _ _ (funext (by simp))

theorem leAlong_graphHom_comp {π : Γ →+ Γ'} {g : Δ →+ Δ'} (left : LeAlong π f' f)
    (right : LeAlong g w' w) (a : ι) (comm : ∀ a d, ψ a (g d) = π (φ a d) := by simp) :
    LeAlong (graphHom (ψ a) ∘ g) (y[ψ, f', 0, w'] (ν a)) w :=
  ((harderNarasimhanFibre_translates_leAlong (χ := 0) left .zero_left right (by simpa)).trans
    (h.leAlong_graphHom a)).congr (by simp [comm])

variable [Nonempty ι]

theorem mono_left {π : Γ →+ Γ'} {ψ : ι → Δ →+ Γ'} [f'.IsSelfAbsorbing] (le : LeAlong π f' f)
    (comm : ∀ a d, ψ a d = π (φ a d) := by simp) : Saturates ν ψ f' w :=
  of_leAlong_graphHom (h.leAlong_graphHom_comp (g := .id Δ) le le_self (Classical.arbitrary ι) comm)

theorem prod {ψ : ι → Δ' →+ Γ} [f.IsSelfAbsorbing] [w'.IsSelfAbsorbing] (h' : Saturates ν ψ f w') :
    Saturates ν (fun a => (φ a).coprod (ψ a)) f (w.prod w') := by
  obtain ⟨a⟩ := ‹Nonempty ι›
  let σ := graphHom ((φ a).coprod (ψ a))
  let z := y[fun a => (φ a).coprod (ψ a), f, 0, w.prod w'] (ν a)
  have left : LeAlong (σ ∘ AddMonoidHom.inl Δ Δ') z w :=
    h.leAlong_graphHom_comp le_self (le_self.prod_left .zero) a
  have right : LeAlong (σ ∘ AddMonoidHom.inr Δ Δ') z w' :=
    h'.leAlong_graphHom_comp le_self (LeAlong.zero.prod_left le_self) a
  have sum (d : Δ × Δ') : σ (d.1, 0) + σ (0, d.2) = σ d := by simp [← map_add]
  exact of_leAlong_graphHom ((left.prod_right right).congr sum)

end Saturates

theorem saturates_iff_of_hasFibres {κ : Type} [Fintype κ] {ν' : OnePoint κ ↪ OnePoint K} {j : κ → ι}
    {ρ : RationalMap K} {d m : ℕ}
    (cover : ρ.HasFibres ν' ν (OnePoint.map j) (·.elim d fun _ => m)) :
    Saturates ν' (φ ∘ j) ((m : ℝ≥0) • f) ((d : ℝ≥0) • w) ↔ Saturates ν φ f w := by
  have degree : d = ρ.degree := by
    simpa [sum_eq_apply_infty_add_sum] using cover.sum_eq (·.elim 1 0)
  have card : (Fintype.card κ * m : ℝ≥0) = d * N :=
    NNReal.eq (by simpa [sum_eq_apply_infty_add_sum, degree] using cover.sum_eq (·.elim 0 1))
  let y := y[φ, f, 0, w] (ρ ∞)
  have fibre : harderNarasimhanFibre ν' (translates (φ ∘ j) ((m : ℝ≥0) • f) 0 ((d : ℝ≥0) • w)) ∞ =
      (d : ℝ≥0) • y := by
    rw [degree, ← harderNarasimhanFibre_pullback _ _ cover]
    congr! with v
    cases v <;> simp [translates, prod, degree]
  calc Saturates ν' (φ ∘ j) ((m : ℝ≥0) • f) ((d : ℝ≥0) • w)
    _ ↔ ‖(d : ℝ≥0) • w‖ ^ 2 + ‖(d : ℝ≥0) • N • f‖ ^ 2 ≤ ‖(d : ℝ≥0) • y‖ ^ 2 := by
      rw [Saturates, fibre, smul_smul, card, mul_smul]
    _ ↔ ‖w‖ ^ 2 + ‖N • f‖ ^ 2 ≤ ‖y‖ ^ 2 := by
      simp only [EuclideanCone.norm_smul (d : ℝ≥0), mul_pow, ← mul_add]
      exact mul_le_mul_iff_right₀ (by positivity [ρ.degree_pos.trans_eq degree.symm])
    _ ↔ Saturates ν φ f w := (saturates_iff (ρ ∞)).symm

theorem Saturates.harderNarasimhanFibre {t : K} (ht : t ^ p = t + 1) {φ : ZMod p × ZMod p → Δ →+ Γ}
    {n : OnePoint (ZMod p) → CenteredFamily G.M.Filtration Δ}
    (h : ∀ s b, Saturates (primeFieldPoint p K) (φ ∘ linearFormThrough s b) f (n s)) :
    Saturates (artinSchreierPoint ht) φ f (harderNarasimhanFibre (primeFieldPoint p K) n t) := by
  obtain ⟨E, D, hED⟩ := exists_uniform_pair Γ Δ
  let z : Plane.Line (ZMod p) → _ := Sum.elim (n · D) fun v => f (E + φ v ∘ D)
  let T (Q : Plane.Point (ZMod p)) := ‖harderNarasimhanFiltration₂ (primeFieldPoint p K) (z ∘ Q.through)‖ ^ 2
  have origin : ‖ParabolicBundle.harderNarasimhanFibre (primeFieldPoint p K) n t‖ ^ 2 = T ∞ := by
    rw [← norm_apply _ D, harderNarasimhanFibre_apply _ _ _ hED.snd, norm_harderNarasimhanFibre]
    rfl
  have long (s b) : ‖n s‖ ^ 2 + p ^ 2 * ‖f‖ ^ 2 ≤ T (.some (s, b)) := by
    simpa [Saturates, norm_harderNarasimhanFibre_translates hED, T, comp_def, Plane.Point.through,
      apply_elim z, EuclideanCone.norm_smul, mul_pow] using! h s b
  rw [Saturates, norm_harderNarasimhanFibre_translates hED, harderNarasimhanFibre_apply _ _ _ hED.snd,
    origin, ← add_le_add_iff_right (p * ∑ l, ‖z l‖ ^ 2)]
  calc _ = T ∞ + ∑ s, ∑ _ : ZMod p, (‖n s‖ ^ 2 + p ^ 2 * ‖f‖ ^ 2) := by
        simp [z, card_eq, Finset.sum_add_distrib, ← Finset.mul_sum, EuclideanCone.norm_smul]
        ring
    _ ≤ ∑ Q, T Q := by
        rw [sum_eq_apply_infty_add_sum T, Fintype.sum_prod_type]
        gcongr with s _ b
        exact long s b
    _ ≤ _ := sum_norm_harderNarasimhanFiltration₂_sq_le ht z

end ModP.CenteredFamily
