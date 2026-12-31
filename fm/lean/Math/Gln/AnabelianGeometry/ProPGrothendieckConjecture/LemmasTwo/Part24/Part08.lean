import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.SectionOne.Part22
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.SectionOne.Part32
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part23.Part17

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.X
open ProPGrothendieck.CuspidalExtension Module Multiplicative Filter Topology Function
open ProPGrothendieck.MeasureValuedCocycles (Pf)
variable {p : ℕ} [Fact p.Prime] {g n : ℕ} {B P E : Type} [Group B] [TopologicalSpace B] [Group P] [TopologicalSpace P] [Pf P] [Group E] [TopologicalSpace E] [Pf E] {χ : B →* ℤ_[p]ˣ}
theorem eventually_cusp_class_fixed (X : Mx χ g n P E) (hy : 2 < 2 * g + n) : ∀ᶠ e in 𝓝 (1 : E), ∀ i, ∃ q, e * X.j (X.S.c i (ofAdd 1)) * e⁻¹ = X.j (q * X.S.c i (ofAdd (χ (X.π e) : ℤ_[p])) * q⁻¹) := by
  refine eventually_all.2 fun i => ?_
  have cu := (unitriangular_CU_holds p g n P X.S hy).2.2 i
  have cl : ∀ i', IsClosed ((fun w : P × ℤ_[p] => w.1 * X.S.c i' (ofAdd w.2) * w.1⁻¹) '' (Set.univ ×ˢ {s | ‖s‖ = 1})) := fun i' =>
    ((isCompact_univ.prod (isClosed_eq continuous_norm continuous_const).isCompact).image (by fun_prop)).isClosed
  have nb : ∀ᶠ e in 𝓝 (1 : E), ∀ i', i' ≠ i → KernelConj X e (X.S.c i (ofAdd 1)) ∉ (fun w : P × ℤ_[p] => w.1 * X.S.c i' (ofAdd w.2) * w.1⁻¹) '' (Set.univ ×ˢ {s | ‖s‖ = 1}) :=
    eventually_all.2 fun i' => (em (i' = i)).elim (fun a => .of_forall fun _ b => absurd a b) fun a => ((continuous_kernelConj_apply X continuous_id continuous_const).continuousAt.eventually
      ((cl i').isOpen_compl.mem_nhds (by
        rintro ⟨⟨q, s⟩, ⟨-, hs⟩, k⟩
        obtain ⟨u, rfl⟩ := PadicInt.isUnit_iff.2 hs
        exact a (cu.2.2 i' u (isConj_iff.2 ⟨q, by simpa using k⟩)).1))).mono fun _ b _ => b
  filter_upwards [nb] with e he
  obtain ⟨i', c⟩ := (X.mark e (KernelConj X e) (j_kernelConj X e)).1 i
  obtain ⟨q, k⟩ := isConj_iff.1 c
  obtain rfl : i' = i := by_contra fun a => he i' a ⟨(q, _), ⟨trivial, PadicInt.isUnit_iff.1 (χ (X.π e)).isUnit⟩, k⟩
  exact ⟨q, by rw [k, j_kernelConj]⟩
theorem eventually_exists_conjugator_mem_layer (X : Mx χ g n P E) (cχ : Continuous χ) (z : Multiplicative ℤ_[p] →ₜ* P) (O : OpenSubgroup P)
    (h : ∀ᶠ e in 𝓝 1, ∃ q, e * X.j (z (ofAdd 1)) * e⁻¹ = X.j (q * z (ofAdd (χ (X.π e) : ℤ_[p])) * q⁻¹)) :
    ∀ᶠ e in 𝓝 1, ∃ q ∈ O, e * X.j (z (ofAdd 1)) * e⁻¹ = X.j (q * z (ofAdd (χ (X.π e) : ℤ_[p])) * q⁻¹) := by
  have sc : ∀ (x : E) (u : ℤ_[p]), x * X.j (z (ofAdd 1)) * x⁻¹ = X.j (z (ofAdd u)) → ∀ t, x * X.j (z (ofAdd t)) * x⁻¹ = X.j (z (ofAdd (u * t))) :=
    fun x u => conj_ofAdd_eq_ofAdd_mul_of_one (X.j.comp z) (X.j.comp z) x u
  have kq : ∀ q, X.π (X.j q) = 1 := fun q => (X.ex _).2 ⟨q, rfl⟩
  obtain ⟨N, hN⟩ : ∃ N : Subgroup E, ∀ e, e ∈ N ↔ e * X.j (z (ofAdd 1)) * e⁻¹ = X.j (z (ofAdd (χ (X.π e) : ℤ_[p]))) :=
    ⟨{ carrier := {e | e * X.j (z (ofAdd 1)) * e⁻¹ = X.j (z (ofAdd (χ (X.π e) : ℤ_[p])))}
       mul_mem' := fun {x y} hx hy => by
        show x * y * X.j (z (ofAdd 1)) * (x * y)⁻¹ = _
        calc _ = x * (y * X.j (z (ofAdd 1)) * y⁻¹) * x⁻¹ := by group
          _ = _ := by rw [show y * X.j (z (ofAdd 1)) * y⁻¹ = _ from hy, sc x _ hx, map_mul X.π, map_mul χ, Units.val_mul]
       one_mem' := by simp
       inv_mem' := fun {x} hx => by
        have := sc x _ hx ((χ (X.π x))⁻¹ : ℤ_[p]ˣ)
        rw [Units.mul_inv] at this
        show x⁻¹ * X.j (z (ofAdd 1)) * x⁻¹⁻¹ = _
        rw [map_inv, map_inv, ← this]
        group }, fun _ => Iff.rfl⟩
  have cN : IsClosed (N : Set E) := by
    rw [show (N : Set E) = {e | e * X.j (z (ofAdd 1)) * e⁻¹ = X.j (z (ofAdd (χ (X.π e) : ℤ_[p])))} from Set.ext hN]
    exact isClosed_eq ((continuous_id.mul continuous_const).mul continuous_inv)
      (X.j.continuous.comp (z.continuous.comp (continuous_ofAdd.comp (Units.continuous_val.comp (cχ.comp X.π.continuous)))))
  have cA : IsClosed (X.π.toMonoidHom.ker : Set E) := by
    rw [show (X.π.toMonoidHom.ker : Set E) = Set.range X.j from Set.ext fun e => X.ex e]
    exact (isCompact_range X.j.continuous).isClosed
  obtain ⟨W, oW, eW⟩ := (X.j.continuous.isClosedEmbedding X.inj).isInducing.isOpen_iff.1 O.isOpen
  have mW : ∀ x, X.j x ∈ W ↔ x ∈ O := fun x => Set.ext_iff.1 eW x
  have := sh_holds E N X.π.toMonoidHom.ker W cN cA inferInstance (oW.mem_nhds (by rw [← map_one X.j]; exact (mW 1).2 (one_mem O))) (mem_of_superset h fun e ⟨q, k⟩ =>
    Set.mem_mul.2 ⟨X.j q, kq q, (X.j q)⁻¹ * e, (hN _).2 (by
      rw [map_mul, map_inv, kq, inv_one, one_mul]
      calc _ = (X.j q)⁻¹ * (e * X.j (z (ofAdd 1)) * e⁻¹) * X.j q := by group
        _ = _ := by rw [k]; simp only [map_mul, map_inv]; group), by group⟩)
  refine mem_of_superset this ?_
  rintro _ ⟨x, ⟨ax, wx⟩, y, ⟨ny, -⟩, rfl⟩
  obtain ⟨q, rfl⟩ := (X.ex x).1 ax
  refine ⟨q, (mW q).1 wx, ?_⟩
  show X.j q * y * X.j (z (ofAdd 1)) * (X.j q * y)⁻¹ = _
  rw [map_mul X.π, kq, one_mul]
  calc _ = X.j q * (y * X.j (z (ofAdd 1)) * y⁻¹) * (X.j q)⁻¹ := by group
    _ = _ := by rw [(hN y).1 ny]; simp only [map_mul, map_inv]
theorem eventually_cusp_subgroup_scaled_in_layer (X : Mx χ g n P E) (cχ : Continuous χ) (hy : 2 < 2 * g + n) (z : Multiplicative ℤ_[p] →ₜ* P) (O : OpenSubgroup P) (hz : z (ofAdd 1) ∈ ⋃₀ CuspGroups₄ X.S) :
    ∀ᶠ e in 𝓝 1, ∃ q ∈ O, e * X.j (z (ofAdd 1)) * e⁻¹ = X.j (q * z (ofAdd (χ (X.π e) : ℤ_[p])) * q⁻¹) := by
  refine eventually_exists_conjugator_mem_layer X cχ z O ?_
  rcases W.le_J.1 hz with h1 | ⟨i, q, t, k⟩
  · have : z.toMonoidHom = 1 := MeasureValuedCocycles.continuous_hom_padicInt_ext_one _ _ z.continuous continuous_const h1
    exact .of_forall fun e => ⟨1, by simp [h1, show z (ofAdd (χ (X.π e) : ℤ_[p])) = 1 from DFunLike.congr_fun this _]⟩
  have zs := conj_ofAdd_eq_ofAdd_mul_of_one z (X.S.c i) q⁻¹ (toAdd t) (by rw [← k]; simp [mul_assoc])
  filter_upwards [eventually_cusp_class_fixed X hy] with e he
  obtain ⟨r, hr⟩ := he i
  have w := conj_ofAdd_eq_ofAdd_mul_of_one (X.j.comp (X.S.c i)) (X.j.comp (X.S.c i)) ((X.j r)⁻¹ * e) (χ (X.π e)) (by
    show (X.j r)⁻¹ * e * X.j (X.S.c i (ofAdd 1)) * ((X.j r)⁻¹ * e)⁻¹ = X.j (X.S.c i (ofAdd _))
    calc _ = (X.j r)⁻¹ * (e * X.j (X.S.c i (ofAdd 1)) * e⁻¹) * X.j r := by group
      _ = _ := by rw [hr]; simp only [map_mul, map_inv]; group) (toAdd t)
  replace w : (X.j r)⁻¹ * e * X.j (X.S.c i t) * ((X.j r)⁻¹ * e)⁻¹ = X.j (X.S.c i (ofAdd (χ (X.π e) * toAdd t))) := w
  rw [mul_comm, ← zs] at w
  refine ⟨KernelConj X e q * r * q⁻¹, ?_⟩
  rw [← k]
  simp only [map_mul, map_inv, j_kernelConj] at w ⊢
  calc _ = e * X.j q * e⁻¹ * X.j r * ((X.j r)⁻¹ * e * X.j (X.S.c i t) * ((X.j r)⁻¹ * e)⁻¹) * (X.j r)⁻¹ * (e * X.j q * e⁻¹)⁻¹ := by group
    _ = _ := by rw [w]; group
end ProPGrothendieck.MotivicMarkedExtensions.X
