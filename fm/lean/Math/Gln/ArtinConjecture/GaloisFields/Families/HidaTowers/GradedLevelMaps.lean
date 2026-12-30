import Gln.ArtinConjecture.GaloisFields.Statements.HidaSlices.TowerImageFinite02
import Gln.ArtinConjecture.GaloisFields.Families.HidaTowers.IntegralPushforward
set_option autoImplicit false
noncomputable section
open ArtinSoluble ArtinSoluble.Iwasawa ArtinGalois.Z
open scoped TensorProduct
namespace ArtinGaloisProofs.TowerImagePushforward

def V (p : ℕ) (W' : Type) [CommGroup W'] [TopologicalSpace W'] [IsFiniteZpModule p W'] (j : ℕ) : OpenSubgroup W' :=
  ⟨(powMonoidHom (p ^ j) : W' →* W').range, IsFiniteZpModule.isOpen_range_pow W' j⟩

theorem V_le (p : ℕ) (W' : Type) [CommGroup W'] [TopologicalSpace W'] [IsFiniteZpModule p W'] (j : ℕ) :
    V p W' (j + 1) ≤ V p W' j := by
  rintro _ ⟨h, rfl⟩
  refine ⟨h ^ p, ?_⟩
  simp only [powMonoidHom_apply, ← pow_mul, ← pow_succ']

section tow
variable {p : ℕ} [Fact p.Prime] {B : ArtinSoluble.Z.Base p} {star : Bool} {Mx : Set QPlace} {G : ArtinGalois.Z.Geo B star Mx}
  (𝒯 : ArtinGalois.ZZ.Tower G) {O₀ W' Δ : Type} [CommRing O₀] [CommGroup W'] [TopologicalSpace W'] [IsFiniteZpModule p W']
  [CommGroup Δ] (e : ∀ j, MonoidAlgebra (Iwasawa O₀ W') Δ →+* (𝒯.D j).R)

def gr (j : ℕ) : W' →* (𝒯.D j).R :=
  (e j).toMonoidHom.comp ((algebraMap (Iwasawa O₀ W') (MonoidAlgebra (Iwasawa O₀ W') Δ)).toMonoidHom.comp (of O₀))

def χ (j : ℕ) : W' →* (WittExtendedSubring G.O ⊗[G.O] (𝒯.D j).R)ˣ :=
  (((Algebra.TensorProduct.includeRight : (𝒯.D j).R →ₐ[G.O] WittExtendedSubring G.O ⊗[G.O] (𝒯.D j).R).toRingHom.toMonoidHom).comp
    (gr 𝒯 e j)).toHomUnits

omit [IsFiniteZpModule p W'] in
theorem gr_pow (hk : ∀ j (h : W'), algebraMap (Iwasawa O₀ W') (MonoidAlgebra (Iwasawa O₀ W') Δ) (of O₀ (h ^ p ^ j)) - 1 ∈
    RingHom.ker (e j)) (j : ℕ) (h : W') : gr 𝒯 e j (h ^ p ^ j) = 1 := by
  have := hk j h
  rw [RingHom.mem_ker, map_sub, map_one, sub_eq_zero] at this
  exact this

def ψ (hk : ∀ j (h : W'), algebraMap (Iwasawa O₀ W') (MonoidAlgebra (Iwasawa O₀ W') Δ) (of O₀ (h ^ p ^ j)) - 1 ∈
    RingHom.ker (e j)) (j : ℕ) : Level (WittExtendedSubring G.O) (V p W' j) →+* WittExtendedSubring G.O ⊗[G.O] (𝒯.D j).R :=
  evalLevel Algebra.TensorProduct.includeLeftRingHom (χ 𝒯 e j) (V p W' j) (fun g hg => by
    obtain ⟨h, rfl⟩ := hg
    ext
    rw [powMonoidHom_apply]
    simp only [χ, MonoidHom.coe_toHomUnits, MonoidHom.comp_apply, gr_pow 𝒯 e hk j h]
    simp [Algebra.TensorProduct.one_def])

theorem ψ_single (hk : ∀ j (h : W'), algebraMap (Iwasawa O₀ W') (MonoidAlgebra (Iwasawa O₀ W') Δ) (of O₀ (h ^ p ^ j)) - 1 ∈
    RingHom.ker (e j)) (j : ℕ) (g : W') (a : WittExtendedSubring G.O) :
    ψ 𝒯 e hk j (MonoidAlgebra.single (g : W' ⧸ (V p W' j).toSubgroup) a) = a ⊗ₜ gr 𝒯 e j g := by
  simp [ψ, χ, Algebra.TensorProduct.tmul_mul_tmul]

theorem ψ_tr (hk : ∀ j (h : W'), algebraMap (Iwasawa O₀ W') (MonoidAlgebra (Iwasawa O₀ W') Δ) (of O₀ (h ^ p ^ j)) - 1 ∈
    RingHom.ker (e j)) (htr : ∀ j a, 𝒯.tr j (e (j + 1) a) = e j a) (j : ℕ) (x : Level (WittExtendedSubring G.O) (V p W' (j + 1))) :
    Algebra.TensorProduct.map (AlgHom.id G.O (WittExtendedSubring G.O)) (𝒯.tr j) (ψ 𝒯 e hk (j + 1) x) =
      ψ 𝒯 e hk j (transition _ (V_le p W' j) x) := by
  induction x using Level.induction with
  | single g a =>
    rw [transition_single, ψ_single, ψ_single, Algebra.TensorProduct.map_tmul]
    simp [gr, htr]
  | add x y hx hy => simp only [map_add, hx, hy]

def L (hk : ∀ j (h : W'), algebraMap (Iwasawa O₀ W') (MonoidAlgebra (Iwasawa O₀ W') Δ) (of O₀ (h ^ p ^ j)) - 1 ∈
    RingHom.ker (e j)) (htr : ∀ j a, 𝒯.tr j (e (j + 1) a) = e j a) : Iwasawa (WittExtendedSubring G.O) W' →+* 𝒯.Lim :=
  (RingHom.pi fun j => (ψ 𝒯 e hk j).comp (proj (V p W' j)).toRingHom).codRestrict 𝒯.Lim fun μ => by
    refine Subring.mem_iInf.2 fun j => ?_
    rw [RingHom.mem_eqLocus]
    change Algebra.TensorProduct.map (AlgHom.id G.O (WittExtendedSubring G.O)) (𝒯.tr j) (ψ 𝒯 e hk (j + 1) (proj (V p W' (j + 1)) μ)) =
      ψ 𝒯 e hk j (proj (V p W' j) μ)
    rw [ψ_tr 𝒯 e hk htr, transition_proj]

theorem L_apply (hk : ∀ j (h : W'), algebraMap (Iwasawa O₀ W') (MonoidAlgebra (Iwasawa O₀ W') Δ) (of O₀ (h ^ p ^ j)) - 1 ∈
    RingHom.ker (e j)) (htr : ∀ j a, 𝒯.tr j (e (j + 1) a) = e j a) (μ : Iwasawa (WittExtendedSubring G.O) W') (j : ℕ) : (L 𝒯 e hk htr μ).1 j = ψ 𝒯 e hk j (proj (V p W' j) μ) := rfl

end tow
theorem phi_L {p : ℕ} [Fact p.Prime] {B : ArtinSoluble.Z.Base p} {star : Bool} {Mx : Set QPlace} {G : ArtinGalois.Z.Geo B star Mx}
    (𝒯 : ArtinGalois.ZZ.Tower G) {O₀ W' W Δ : Type} [CommRing O₀] [CommGroup W'] [TopologicalSpace W'] [IsFiniteZpModule p W']
    [CommGroup W] [TopologicalSpace W] [IsFiniteZpModule p W] [CommGroup Δ]
    (ν : W' →ₜ* W) (Bc : Subring ℂ_[p]) (hB : WittExtendedSubring G.O ≤ Bc) (δ : Δ →* Bcˣ)
    (e : ∀ j, MonoidAlgebra (Iwasawa O₀ W') Δ →+* (𝒯.D j).R) (hk : ∀ j (h : W'), algebraMap (Iwasawa O₀ W') (MonoidAlgebra (Iwasawa O₀ W') Δ) (of O₀ (h ^ p ^ j)) - 1 ∈
    RingHom.ker (e j))
    (htr : ∀ j a, 𝒯.tr j (e (j + 1) a) = e j a) (n : ℕ) (hn : ∀ d : Δ, d ^ p ^ n = 1)
    (Φ : 𝒯.Lim →+* Iwasawa Bc W)
    (hΦ : ∀ (U : OpenSubgroup W) (j : ℕ), (∀ g : W', ν (g ^ p ^ j) ∈ U) → (∀ d : Δ, δ (d ^ p ^ j) = 1) →
      ∃ T : WittExtendedSubring G.O ⊗[G.O] (𝒯.D j).R →+* Level Bc U,
        (∀ (o : WittExtendedSubring G.O) (g : W') (d : Δ), T (o ⊗ₜ e j (MonoidAlgebra.single d (of O₀ g))) =
          algebraMap Bc (Level Bc U) ⟨o, hB o.2⟩ * MonoidAlgebra.single ((ν g : W) : W ⧸ U.toSubgroup) (δ d : Bc)) ∧
        ∀ a : 𝒯.Lim, proj U (Φ a) = T (a.1 j))
    (μ : Iwasawa (WittExtendedSubring G.O) W') :
    Φ (L 𝒯 e hk htr μ) = mapCoeff W (Subring.inclusion hB) (push (WittExtendedSubring G.O) ν μ) := by
  refine ext fun U => ?_
  obtain ⟨m, hm⟩ := IsFiniteZpModule.exists_pow_mem (U.comap ν.toMonoidHom ν.continuous)
  have h1 : ∀ g : W', ν (g ^ p ^ (n + m)) ∈ U := fun g => by
    have := hm (g ^ p ^ n)
    rw [← pow_mul, ← pow_add] at this
    exact this
  have h2 : ∀ d : Δ, δ (d ^ p ^ (n + m)) = 1 := fun d => by
    rw [pow_add, pow_mul, hn, one_pow, map_one]
  obtain ⟨T, hT1, hT2⟩ := hΦ U (n + m) h1 h2
  have hV : ∀ g ∈ V p W' (n + m), ν g ∈ U := by
    rintro _ ⟨h, rfl⟩
    exact h1 h
  rw [hT2, L_apply, proj_mapCoeff, proj_push ν (V p W' (n + m)) U hV]
  induction proj (V p W' (n + m)) μ using Level.induction with
  | single g a =>
    rw [ψ_single, levelMap_single]
    have := hT1 a g 1
    rw [map_one, Units.val_one] at this
    have hg : gr 𝒯 e (n + m) g = e (n + m) (MonoidAlgebra.single 1 (of O₀ g)) := rfl
    rw [hg, this]
    simp [MonoidAlgebra.single_mul_single]
    rfl
  | add x y hx hy => simp only [map_add, hx, hy]

end ArtinGaloisProofs.TowerImagePushforward
