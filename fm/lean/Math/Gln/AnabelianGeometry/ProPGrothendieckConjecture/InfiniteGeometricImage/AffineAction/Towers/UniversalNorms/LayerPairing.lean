import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.Towers.UniversalNorms.Part01

noncomputable section
namespace ProPGrothendieck.SO.A.B
open ProPGrothendieck.SO.C
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
variable {p : ℕ} [hp : Fact p.Prime] {Y : SurfaceActionWeightCriterion.ClosedProPSurfaceGroup p} {U : Subgroup Y.Q} (o : IsOpen (U : Set Y.Q)) {J : Y.Q → Y.Q → ℤ_[p]} (j0 : ∀ l, IsZeroExtendedHom U l → ∃ y ∈ U, J y = l)
include o j0
theorem exists_pairing_eq_one : ∃ y ∈ U, ∃ z ∈ U, J y z = 1 := by
  obtain ⟨h, x, l, sf, B⟩ := exists_surface_generators_dual_basis Y o
  obtain ⟨y, hy, e⟩ := j0 _ (B.1 (.inl ⟨0, by have := sf.1; omega⟩)).1
  exact ⟨y, hy, _, (x (.inl ⟨0, by have := sf.1; omega⟩)).2, by rw [e]; simpa using (B.1 (.inl ⟨0, by have := sf.1; omega⟩)).2.2 (.inl ⟨0, by have := sf.1; omega⟩)⟩
variable (j2 : ∀ y z, J y z = -J z y) (j5 : ∀ h (a b : Fin h → U), IsProPSurfaceGroup p a b → ∃ e : ℤ_[p]ˣ, ∀ y z, J y z = e * ∑ i, (J y (a i) * J z (b i) - J y (b i) * J z (a i)))
include j2 j5
theorem exists_layer_forms_pairing : ∃ (V : Submodule ℂ_[p] (Y.Q → ℂ_[p])) (ω : LinearMap.BilinForm ℂ_[p] V) (c : ℂ_[p]), (∀ l, l ∈ V ↔ IsZeroExtendedHom U l) ∧ FiniteDimensional ℂ_[p] V ∧ ω.Nondegenerate ∧ (∀ u v, ω u v = -ω v u) ∧
    (∀ y ∈ U, ∀ φ v : V, φ.1 = zC p ∘ J y → ω φ v = c * v.1 y) ∧
    ∀ (A : Module.End ℂ_[p] V) (M : ℂ_[p]), (∀ y ∈ U, ∀ z ∈ U, ∀ φ ψ : V, φ.1 = zC p ∘ J y → ψ.1 = zC p ∘ J z → (A φ).1 z - (A ψ).1 y = M * zC p (J y z)) → ∀ u v, ω (A u) v + ω u (A v) = M * ω u v := by
  classical
  obtain ⟨h, x, l, sf, B⟩ := exists_surface_generators_dual_basis Y o
  obtain ⟨ε, i5⟩ := j5 h _ _ sf
  obtain ⟨V, hV⟩ : ∃ V, V = Submodule.span ℂ_[p] {l : Y.Q → ℂ_[p] | IsZeroExtendedHom U l} := ⟨_, rfl⟩
  have mV : ∀ l, l ∈ V ↔ IsZeroExtendedHom U l := fun m => hV ▸ ⟨Ho_of_mem_span, fun o => Submodule.subset_span o⟩
  let W : LinearMap.BilinForm ℂ_[p] (Y.Q → ℂ_[p]) := ∑ i, ((LinearMap.mul _ _).compl₁₂ (.proj (x (.inl i)).1) (.proj (x (.inr i)).1) - (LinearMap.mul _ _).compl₁₂ (.proj (x (.inr i)).1) (.proj (x (.inl i)).1))
  have w : ∀ a b : V, W.restrict V a b = ∑ i, (a.1 (x (.inl i)) * b.1 (x (.inr i)) - a.1 (x (.inr i)) * b.1 (x (.inl i))) := fun a b => by simp [W, LinearMap.sum_apply]
  obtain ⟨ω, hω⟩ : ∃ ω, ω = W.restrict V := ⟨_, rfl⟩
  rw [← hω] at w
  clear_value W
  let v : Fin h ⊕ Fin h → V := fun i => ⟨zC p ∘ l i, (mV _).2 (isForm_padicComplex_comp (B.1 i).1)⟩
  have dg : ∀ i j, (v i).1 (x j) = if i = j then 1 else 0 := fun i j => (congrArg (zC p) ((B.1 i).2.2 j)).trans (by split_ifs <;> simp)
  have x0 : ∀ u : V, (∀ j, u.1 (x j) = 0) → u = 0 := fun u z => Subtype.ext (funext fun y => by rw [B.2 u.1 ((mV _).1 u.2) y]; simp [z])
  have sk : ∀ u v, ω u v = -ω v u := fun a b => by rw [w, w, ← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring
  have nl : ∀ u, (∀ v, ω u v = 0) → u = 0 := fun u z => x0 u (Sum.rec (fun i => by simpa [w, dg] using z (v (.inr i))) fun i => by simpa [w, dg] using z (v (.inl i)))
  have ex : ∀ u : V, u = ∑ j, u.1 (x j) • v j := fun u => Subtype.ext (funext fun y => by
    rw [B.2 u.1 ((mV _).1 u.2) y, Submodule.coe_sum, Finset.sum_apply]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _)
  choose z zU ez using fun j => j0 _ (B.1 j).1
  have vz : ∀ j, (v j).1 = zC p ∘ J (z j) := fun j => by rw [ez]
  have P0 : ∀ y ∈ U, ∀ φ : V, φ.1 = zC p ∘ J y → ∀ j, ω φ (v j) = -(zC p ε)⁻¹ * (v j).1 y := fun y _ φ e j => by
    have := congrArg (zC p) (i5 y (z j))
    simp only [map_mul, map_sum, map_sub] at this
    rw [w, e, vz]
    simp only [Function.comp] at this ⊢
    rw [j2 (z j) y, map_neg, this, neg_mul_neg, inv_mul_cancel_left₀ (ε.isUnit.map (zC p)).ne_zero]
  have P : ∀ y ∈ U, ∀ φ u : V, φ.1 = zC p ∘ J y → ω φ u = -(zC p ε)⁻¹ * u.1 y := fun y hy φ u e => by
    conv_lhs => rw [ex u]
    rw [map_sum, B.2 u.1 ((mV _).1 u.2) y, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [map_smul, P0 y hy φ e j, smul_eq_mul]; simp only [v, Function.comp]; ring
  have sp : Submodule.span ℂ_[p] (Set.range v) = ⊤ := eq_top_iff.2 fun u _ => by
    rw [ex u]; exact sum_mem fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  refine ⟨V, ω, _, mV, Module.Finite.of_injective ((LinearMap.funLeft ℂ_[p] ℂ_[p] (Subtype.val ∘ x)).domRestrict V) ((injective_iff_map_eq_zero _).2 fun u e => x0 u fun j => congrFun e j),
    ⟨nl, fun u z => nl u fun v => by rw [sk, z, neg_zero]⟩, sk, P, fun A M hA u u' => ?_⟩
  have : ω.compl₁₂ A LinearMap.id + ω.compl₁₂ LinearMap.id A = M • ω := LinearMap.ext_on_range sp fun i => LinearMap.ext_on_range sp fun j => by
    have h1 := hA _ (zU i) _ (zU j) (v i) (v j) (vz i) (vz j)
    have h2 : (v j).1 (z i) = -zC p (J (z i) (z j)) := by rw [vz, Function.comp, j2, map_neg]
    simp only [LinearMap.add_apply, LinearMap.compl₁₂_apply, LinearMap.id_apply, LinearMap.smul_apply, smul_eq_mul]
    rw [sk (A (v i)) (v j), P _ (zU j) (v j) _ (vz j), P _ (zU i) (v i) _ (vz i), P _ (zU i) (v i) _ (vz i)]
    linear_combination (zC p ε)⁻¹ * h1 + (M * (zC p ε)⁻¹) * h2
  simpa using LinearMap.congr_fun₂ this u u'
end ProPGrothendieck.SO.A.B
