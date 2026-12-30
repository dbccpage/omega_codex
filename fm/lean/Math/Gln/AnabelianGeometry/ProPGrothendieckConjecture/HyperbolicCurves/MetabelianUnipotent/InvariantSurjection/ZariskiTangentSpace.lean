import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.Propositions.IsolatedRows
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.BigImage.ScalarNormalSubgroup
import Mathlib.RingTheory.MvPolynomial.EulerIdentity

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open Module Filter MvPolynomial
open scoped Topology

section
variable (K : Type) {V : Type} [NontriviallyNormedField K] [NormedAddCommGroup V] [NormedSpace K V]
def zariskiTangentSpaceAt (Z : Set V) (a : V) : Submodule K V where
  carrier := {X | ∀ (φ : V → K) (l : V →L[K] K), HasFDerivAt φ l a → (∀ z ∈ Z, φ z = 0) → l X = 0}
  add_mem' x y φ l h e := by rw [map_add, x φ l h e, y φ l h e, add_zero]
  zero_mem' _ l _ _ := map_zero l
  smul_mem' c _ x φ l h e := by rw [map_smul, x φ l h e, smul_zero]
variable {K}
theorem zd_map {Z : Set V} {a X : V} (u : V →L[K] V) (h : ∀ z ∈ Z, u z ∈ Z) (m : X ∈ zariskiTangentSpaceAt K Z a) : u X ∈ zariskiTangentSpaceAt K Z (u a) :=
  fun φ l d e => m (φ ∘ u) (l.comp u) (d.comp a u.hasFDerivAt) fun z o => e _ (h z o)
theorem zd_line {Z : Set V} {a : V} (h : ∀ c : K, c • a ∈ Z) : a ∈ zariskiTangentSpaceAt K Z a := fun φ l d e => by
  let u := ContinuousLinearMap.toSpanSingleton K a
  have d1 : HasFDerivAt (φ ∘ u) (l.comp u) 1 := HasFDerivAt.comp 1 (by simpa [u] using d) u.hasFDerivAt
  rw [show φ ∘ u = fun _ => 0 from funext fun c => e _ (h c)] at d1
  simpa [u] using DFunLike.congr_fun (d1.unique (hasFDerivAt_const 0 1)) 1
theorem zd_loc [CompleteSpace K] [FiniteDimensional K V] {Z : Set V} {a : V} (h : zariskiTangentSpaceAt K Z a = ⊥) : ∀ᶠ z in 𝓝 a, z ∈ Z → z = a := by
  let Φ : Submodule K (Dual K V) :=
    { carrier := {m | ∃ (φ : V → K) (l : V →L[K] K), HasFDerivAt φ l a ∧ (∀ z ∈ Z, φ z = 0) ∧ (l : V →ₗ[K] K) = m}
      add_mem' := by
        rintro _ _ ⟨φ, l, d, e, rfl⟩ ⟨φ', l', d', e', rfl⟩
        exact ⟨φ + φ', l + l', d.add d', fun z o => by simp [e z o, e' z o], rfl⟩
      zero_mem' := ⟨fun _ => 0, 0, hasFDerivAt_const 0 a, fun _ _ => rfl, rfl⟩
      smul_mem' := by
        rintro c _ ⟨φ, l, d, e, rfl⟩
        exact ⟨c • φ, c • l, d.const_smul c, fun z o => by simp [e z o], rfl⟩ }
  have t : Φ = ⊤ := by
    rw [← Subspace.dualCoannihilator_dualAnnihilator_eq (W := Φ), Submodule.dualAnnihilator_eq_top_iff, ← le_bot_iff, ← h]
    exact fun X m φ l d e => (Submodule.mem_dualCoannihilator _).1 m _ ⟨φ, l, d, e, rfl⟩
  let b := finBasis K V
  choose φ l d e c using fun i => (t.ge (Submodule.mem_top (x := b.coord i)) : b.coord i ∈ Φ)
  have D : HasFDerivAt (fun z => ∑ i, φ i z • b i) (∑ i, (l i).smulRight (b i)) a := HasFDerivAt.fun_sum fun i _ => (d i).smul_const _
  have I : (∑ i, (l i).smulRight (b i) : V →L[K] V) = .id K V := by
    ext1 z
    have : ∀ i, l i z = b.repr z i := fun i => LinearMap.congr_fun (c i) z
    simp [this]
  rw [I] at D
  have := D.eventually_ne (c := 0) ⟨1, AntilipschitzWith.id⟩
  rw [eventually_nhdsWithin_iff] at this
  filter_upwards [this] with z hz o
  by_contra n
  exact hz n (by simp [e _ z o])
theorem zd_der {ι : Type} [Fintype ι] (l : ι → V →L[K] K) (a : V) (f : MvPolynomial ι K) :
    ∃ m : V →L[K] K, HasFDerivAt (fun v => eval (l · v) f) m a ∧ ∀ X, m X = ∑ k, eval (l · a) (pderiv k f) * l k X := by
  classical
  induction f using MvPolynomial.induction_on with
  | C c => exact ⟨0, by simpa using hasFDerivAt_const c a, by simp⟩
  | add f g x y =>
    obtain ⟨m, x, x'⟩ := x
    obtain ⟨n, y, y'⟩ := y
    exact ⟨m + n, by simpa using x.fun_add y, fun X => by simp [x', y', add_mul, Finset.sum_add_distrib]⟩
  | mul_X f i x =>
    obtain ⟨m, x, x'⟩ := x
    refine ⟨_, by simpa only [map_mul, eval_X] using x.fun_mul (l i).hasFDerivAt, fun X => ?_⟩
    simp [x', add_mul, Finset.sum_add_distrib, Finset.mul_sum, Pi.single_apply, pderiv_X, apply_ite, mul_assoc]
end
theorem zd_hom {K ι : Type} [Field K] [Fintype ι] {f : MvPolynomial ι K} {n : ℕ} (h : f.IsHomogeneous n) (c : K) (x : ι → K) : eval (fun k => c * x k) f = c ^ n * eval x f := by
  rw [eval_eq', eval_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d m => ?_
  have : ∑ i, d i = n := by
    rw [← h (mem_support_iff.1 m), ← Finsupp.degree_eq_sum, Finsupp.degree_eq_weight_one]
    rfl
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, this]
  ring

attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace in
theorem zd_holds : BigGroupZariskiDense := by
  intro p _ r E _ _ _ _ _ ρ hr hc hp hb
  classical
  let Z : Set (Matrix (Fin r) (Fin r) ℂ_[p]) := {z | ∃ (c : ℂ_[p]) (g : E), z = c • ρ g}
  let u : E → E → Matrix (Fin r) (Fin r) ℂ_[p] →L[ℂ_[p]] Matrix (Fin r) (Fin r) ℂ_[p] := fun g h => (LinearMap.mulLeftRight ℂ_[p] (ρ g, ρ h)).toContinuousLinearMap
  have ua : ∀ g h z, u g h z = ρ g * z * ρ h := fun _ _ _ => rfl
  have hu : ∀ g h, ∀ z ∈ Z, u g h z ∈ Z := by
    rintro g h _ ⟨c, k, rfl⟩
    exact ⟨c, g * k * h, by simp [ua]⟩
  have um : ∀ g h, ∀ X ∈ zariskiTangentSpaceAt ℂ_[p] Z 1, ρ g * X * ρ h ∈ zariskiTangentSpaceAt ℂ_[p] Z (ρ g * 1 * ρ h) := fun g h X m => zd_map (u g h) (hu _ _) m
  let l : Fin r × Fin r → Matrix (Fin r) (Fin r) ℂ_[p] →L[ℂ_[p]] ℂ_[p] := fun k => (Matrix.entryLinearMap ℂ_[p] ℂ_[p] k.1 k.2).toContinuousLinearMap
  have ns : ∀ S : Set E, HasMaximalConjugationSpan (ρ '' S) → ¬ ∀ g ∈ S, ∃ c : ℂ_[p], ρ g = c • 1 := fun S b s => by
    have h1 := ((bg_iff_le_finrank_span_adjoint ρ S).1 b).trans (Submodule.finrank_mono (Submodule.span_mono (t := {1}) (by
      rintro _ ⟨g, m, rfl⟩
      exact (matrixGroupAdjoint_eq_one ρ g).2 (s g m))))
    have h2 := h1.trans (finrank_span_le_card _)
    have h3 : 3 ≤ r ^ 2 - 1 := Nat.le_sub_of_add_le (by nlinarith)
    simp only [Set.toFinset_singleton, Finset.card_singleton] at h2
    nlinarith
  have ht : zariskiTangentSpaceAt ℂ_[p] Z 1 = ⊤ := by
    by_contra n
    have sc : ∀ X ∈ zariskiTangentSpaceAt ℂ_[p] Z 1, ∃ c : ℂ_[p], X = c • 1 := fun X m => by_contra fun s => n (eq_top_of_conj_stable_of_not_scalar ρ (by omega) Set.univ (Set.image_univ ▸ hb) _
      (zd_line fun c => ⟨c, 1, by simp⟩) (fun g _ Y o => by simpa [← map_mul] using um g g⁻¹ Y o) X m s)
    let o : Fin r := ⟨0, by omega⟩
    have h1 := zd_loc (K := ℂ_[p]) (Z := {z ∈ Z | z o o = 1}) (a := 1) (eq_bot_iff.2 fun X m => by
      obtain ⟨c, rfl⟩ := sc X fun φ k d e => m φ k d fun z q => e z q.1
      have : (c • (1 : Matrix (Fin r) (Fin r) ℂ_[p])) o o = 0 := m (fun z => l (o, o) z - 1) (l (o, o)) ((l (o, o)).hasFDerivAt.sub_const 1) fun z q => sub_eq_zero.2 q.2
      simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at this
      simp [this])
    have c1 : Continuous fun g => ρ g o o := hc.matrix_elem o o
    have c2 : Tendsto (fun g => (ρ g o o)⁻¹ • ρ g) (𝓝 1) (𝓝 1) := by
      have := ((c1.tendsto 1).inv₀ (by simp)).smul (hc.tendsto 1)
      simpa using this
    have h2 : ∀ᶠ g in 𝓝 1, ∃ c : ℂ_[p], ρ g = c • 1 := by
      filter_upwards [c2.eventually h1, c1.continuousAt.eventually_ne (x := 1) (y := 0) (by simp)] with g a b
      exact ⟨ρ g o o, by rw [← a ⟨⟨_, g, rfl⟩, by simp [b]⟩, smul_inv_smul₀ b]⟩
    obtain ⟨U, u1, u2, u3⟩ := mem_nhds_iff.1 h2
    obtain ⟨W, hW⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one u2 u3
    rcases normalSubgroupsOfBigGroup_holds p r E ρ hr hc hp hb ⊤ inferInstance isClosed_univ with h | h
    · exact ns _ (h W.toOpenSubgroup) fun g m => u1 (hW m.2)
    · exact ns _ (Set.image_univ ▸ hb) fun g _ => h g trivial
  intro f n
  induction n generalizing f with
  | zero =>
    intro h e
    rw [← totalDegree_zero_iff_isHomogeneous, totalDegree_eq_zero_iff_eq_C] at h
    have := e 1
    rw [h, eval_C] at this
    rw [h, this, C_0]
  | succ n ih =>
    intro h e
    have : ∀ k, pderiv k f = 0 := fun k => ih _ h.pderiv fun g => by
      obtain ⟨m, d, x⟩ := zd_der l (ρ g) f
      replace x : ∀ X, m X = ∑ j, eval (fun i => ρ g i.1 i.2) (pderiv j f) * X j.1 j.2 := x
      have q := um g 1 _ (ht.ge (Submodule.mem_top (x := ρ g⁻¹ * Matrix.single k.1 k.2 1)))
      simp only [map_one, mul_one, ← mul_assoc, ← map_mul, mul_inv_cancel, one_mul] at q
      have := q _ m d (by
        rintro _ ⟨c, s, rfl⟩
        exact (zd_hom h c _).trans (by rw [e s, mul_zero]))
      rw [x, Finset.sum_eq_single k (fun j _ w => by
        rw [Matrix.single_apply_of_ne _ _ _ _ _ fun y => w (Prod.ext y.1 y.2).symm, mul_zero]) (by simp)] at this
      simpa using this
    have s := h.sum_X_mul_pderiv
    simp only [this, mul_zero, Finset.sum_const_zero] at s
    exact (smul_eq_zero.1 s.symm).resolve_left n.succ_ne_zero
end ProPGrothendieck.HyperbolicCurves
