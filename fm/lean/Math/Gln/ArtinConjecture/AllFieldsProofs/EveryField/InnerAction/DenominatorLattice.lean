import Gln.ArtinConjecture.AllFieldsProofs.EveryField.InnerAction.Lattice
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.InnerAction.HomologyBasis
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.ComplexesToMatrices

theorem split_den {K0 : Type} [Field K0] (D : Subring K0) [IsNoetherianRing D]
    (frac : ∀ z : K0, ∃ a ∈ D, ∃ b ∈ D, b ≠ 0 ∧ z * b = a)
    {U V W : Type} [AddCommGroup U] [Module K0 U] [AddCommGroup V] [Module K0 V] [AddCommGroup W] [Module K0 W]
    (d0 : U →ₗ[K0] V) (d1 : V →ₗ[K0] W) (h01 : d1 ∘ₗ d0 = 0)
    {O : Type*} (Φ : O → V →ₗ[K0] V) (Φ0 : O → U →ₗ[K0] U) (Φ1 : O → W →ₗ[K0] W)
    (comm0 : ∀ T, Φ T ∘ₗ d0 = d0 ∘ₗ Φ0 T) (comm1 : ∀ T, d1 ∘ₗ Φ T = Φ1 T ∘ₗ d1)
    (𝒱 : Set V) (hmul : ∀ v, ∃ c ∈ D, c ≠ 0 ∧ c • v ∈ 𝒱) (hstab : ∀ T, ∀ v ∈ 𝒱, Φ T v ∈ 𝒱)
    {q : ℕ} (ζ : Fin q → V) (hζ : ∀ b, d1 (ζ b) = 0) (c : K0) (hc : c ∈ D) (hc0 : c ≠ 0)
    (hfin : ∀ y ∈ 𝒱, d1 y = 0 → ∃ e : Fin q → K0, (∀ b, e b ∈ D) ∧ c • y - ∑ b, e b • ζ b ∈ LinearMap.range d0) :
    ∃ (m : ℕ) (z : Fin m → V) (π : Fin m → V →ₗ[K0] K0) (σ : V →ₗ[K0] U) (τ : W →ₗ[K0] V) (c0 : K0),
      (∀ j, d1 (z j) = 0) ∧ (∀ j, π j ∘ₗ d0 = 0) ∧ (∀ j l, π j (z l) = if j = l then 1 else 0) ∧
      LinearMap.id = ∑ j, (π j).smulRight (z j) + d0 ∘ₗ σ + τ ∘ₗ d1 ∧
      c0 ∈ D ∧ c0 ≠ 0 ∧ ∀ T j l, c0 * π j (Φ T (z l)) ∈ D := by
  classical
  have hB : ∀ u, d1 (d0 u) = 0 := fun u => LinearMap.congr_fun h01 u
  let Z := LinearMap.ker d1
  let B : Submodule K0 Z := (LinearMap.range d0).comap Z.subtype
  let H := Z ⧸ B
  let cl : Z →ₗ[K0] H := B.mkQ
  have hcl : ∀ x : Z, cl x = 0 ↔ (x : V) ∈ LinearMap.range d0 := fun x => Submodule.Quotient.mk_eq_zero B
  have hΦZ : ∀ T (x : V), d1 x = 0 → d1 (Φ T x) = 0 := fun T x hx => by
    have := LinearMap.congr_fun (comm1 T) x
    simp only [LinearMap.comp_apply] at this
    rw [this, hx, map_zero]
  let ΦZ : O → Z →ₗ[K0] Z := fun T => (Φ T).restrict (p := Z) (q := Z) (fun x hx => hΦZ T x hx)
  have hΦB : ∀ T, B ≤ B.comap (ΦZ T) := by
    intro T x hx
    obtain ⟨u, hu⟩ := hx
    refine ⟨Φ0 T u, ?_⟩
    have := LinearMap.congr_fun (comm0 T) u
    simp only [LinearMap.comp_apply] at this
    change d0 (Φ0 T u) = Φ T x
    rw [← this, hu]
    rfl
  let f : O → H →ₗ[K0] H := fun T => B.mapQ B (ΦZ T) (hΦB T)
  have hf : ∀ T (x : Z), f T (cl x) = cl (ΦZ T x) := fun T x => rfl
  let _ : Module D H := Module.compHom H D.subtype
  have hsmul : ∀ (d : D) (h : H), d • h = (d : K0) • h := fun _ _ => rfl
  let gen : Set H := {h | ∃ y : Z, (y : V) ∈ 𝒱 ∧ h = cl y}
  let Λ : Submodule D H := Submodule.span D gen
  let ζc : Fin q → H := fun b => c⁻¹ • cl ⟨ζ b, hζ b⟩
  let M : Submodule D H := Submodule.span D (Set.range ζc)
  have hΛM : Λ ≤ M := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨e, heD, he⟩ := hfin y hy y.2
    have h1 : cl (c • y) = ∑ b, e b • cl ⟨ζ b, hζ b⟩ := by
      have h2 : cl (c • y - ∑ b, e b • ⟨ζ b, hζ b⟩) = 0 := (hcl _).2 (by simpa using he)
      rw [map_sub, sub_eq_zero] at h2
      simpa using h2
    have h3 : cl y = ∑ b, (⟨e b, heD b⟩ : D) • ζc b := by
      simp only [hsmul, ζc, smul_smul]
      rw [map_smul] at h1
      have := congrArg (fun t => c⁻¹ • t) h1
      simp only [smul_smul, inv_mul_cancel₀ hc0, one_smul, Finset.smul_sum] at this
      rw [this]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [mul_comm]
    rw [h3]
    exact Submodule.sum_mem _ fun b _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨b, rfl⟩)
  have hMfg : M.FG := Submodule.fg_span (Set.finite_range _)
  have hΛfg : Λ.FG := by
    have : IsNoetherian D M := isNoetherian_of_fg_of_noetherian M hMfg
    have h1 := IsNoetherian.noetherian (Λ.comap M.subtype)
    have h2 := h1.map M.subtype
    rwa [Submodule.map_comap_subtype, inf_eq_right.2 hΛM] at h2
  obtain ⟨r, g, hg⟩ := Submodule.fg_iff_exists_fin_generating_family.1 hΛfg
  have hfΛ : ∀ T, ∀ h ∈ Λ, f T h ∈ Λ := by
    intro T h hh
    induction hh using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨y, hy, rfl⟩ := hx
      exact Submodule.subset_span ⟨ΦZ T y, hstab T y hy, rfl⟩
    | zero => simp
    | add x y _ _ hx hy => rw [map_add]; exact Λ.add_mem hx hy
    | smul d x _ hx => exact (show f T ((d : K0) • x) ∈ Λ by rw [map_smul]; exact Λ.smul_mem d hx)
  have stable : ∀ T a, ∃ cs : Fin r → K0, (∀ b, cs b ∈ D) ∧ f T (g a) = ∑ b, cs b • g b := by
    intro T a
    have h1 : f T (g a) ∈ Submodule.span D (Set.range g) := by
      rw [hg]; exact hfΛ T _ (hg ▸ Submodule.subset_span ⟨a, rfl⟩)
    obtain ⟨cs, hcs⟩ := (Submodule.mem_span_range_iff_exists_fun D).1 h1
    exact ⟨fun b => cs b, fun b => (cs b).2, hcs.symm⟩
  have hDK : ∀ h ∈ Submodule.span D (Set.range g), h ∈ Submodule.span K0 (Set.range g) := by
    intro h hh
    induction hh using Submodule.span_induction with
    | mem x hx => exact Submodule.subset_span hx
    | zero => exact Submodule.zero_mem _
    | add x y _ _ hx hy => exact Submodule.add_mem _ hx hy
    | smul d x _ hx => exact (Submodule.smul_mem _ (d : K0) hx : _)
  have hspanK : Submodule.span K0 (Set.range g) = ⊤ := by
    refine eq_top_iff.2 fun h _ => ?_
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective B h
    obtain ⟨c', hc'D, hc'0, hc'⟩ := hmul x
    have h1 : cl (c' • x) ∈ Submodule.span K0 (Set.range g) :=
      hDK _ (hg ▸ Submodule.subset_span ⟨c' • x, hc', rfl⟩)
    have h2 : Submodule.Quotient.mk (p := B) x = c'⁻¹ • cl (c' • x) := by
      rw [map_smul, smul_smul, inv_mul_cancel₀ hc'0, one_smul]; rfl
    rw [h2]
    exact Submodule.smul_mem _ _ h1
  have : FiniteDimensional K0 H := by
    refine ⟨⟨Finset.univ.image g, ?_⟩⟩
    rw [Finset.coe_image, Finset.coe_univ, Set.image_univ, hspanK]
  obtain ⟨m, e, c0, hc0D, hc00, hden⟩ := exists_basis_den D frac g hspanK (fun F : Set.range f => (F : H →ₗ[K0] H))
    (by rintro ⟨_, T, rfl⟩ a; exact stable T a)
  have hden' : ∀ T i j, c0 * LinearMap.toMatrix e e (f T) i j ∈ D := fun T => hden ⟨f T, T, rfl⟩
  have hlift : ∀ j, ∃ y : Z, cl y = e j := fun j => Submodule.Quotient.mk_surjective B (e j)
  choose zz hzz using hlift
  let z : Fin m → V := fun j => (zz j : V)
  have hz : ∀ j, d1 (z j) = 0 := fun j => (zz j).2
  have hclsum : ∀ a : Fin m → K0, cl (∑ j, a j • zz j) = ∑ j, a j • e j := by
    intro a; simp [map_sum, map_smul, hzz]
  have hind : ∀ a : Fin m → K0, ∑ j, a j • z j ∈ LinearMap.range d0 → a = 0 := by
    intro a ha
    have h1 : cl (∑ j, a j • zz j) = 0 := (hcl _).2 (by simpa [z] using ha)
    rw [hclsum] at h1
    exact funext ((Fintype.linearIndependent_iff.1 e.linearIndependent) a h1)
  have hspan : ∀ v, d1 v = 0 → ∃ a : Fin m → K0, v - ∑ j, a j • z j ∈ LinearMap.range d0 := by
    intro v hv
    refine ⟨e.repr (cl ⟨v, hv⟩), ?_⟩
    have h1 : cl (⟨v, hv⟩ - ∑ j, e.repr (cl ⟨v, hv⟩) j • zz j) = 0 := by
      rw [map_sub, hclsum, sub_eq_zero]; exact (e.sum_repr _).symm
    simpa [z] using (hcl _).1 h1
  obtain ⟨π, σ, τ, hπ0, hπz, hid⟩ := split_of_basis d0 d1 h01 z hz hind hspan
  refine ⟨m, z, π, σ, τ, c0, hz, hπ0, hπz, hid, hc0D, hc00, fun T j l => ?_⟩
  obtain ⟨u, hu⟩ : Φ T (z l) - ∑ i, e.repr (f T (e l)) i • z i ∈ LinearMap.range d0 := by
    have h1 : cl (ΦZ T (zz l) - ∑ i, e.repr (f T (e l)) i • zz i) = 0 := by
      rw [map_sub, hclsum, sub_eq_zero, ← hf, hzz]; exact (e.sum_repr _).symm
    obtain ⟨y, hy⟩ := (hcl _).1 h1
    refine ⟨y, hy.trans ?_⟩
    push_cast
    rfl
  have h2 : π j (Φ T (z l)) = e.repr (f T (e l)) j := by
    have h3 : Φ T (z l) = d0 u + ∑ i, e.repr (f T (e l)) i • z i := by rw [hu]; abel
    have h4 : π j (d0 u) = 0 := LinearMap.congr_fun (hπ0 j) u
    rw [h3, map_add, map_sum, h4]
    simp [hπz]
  rw [h2, ← LinearMap.toMatrix_apply]
  exact hden' T j l

end ArtinAllFieldsProofs.ComplexesToMatrices
