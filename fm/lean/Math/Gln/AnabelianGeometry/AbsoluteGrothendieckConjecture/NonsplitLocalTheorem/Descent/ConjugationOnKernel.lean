import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NonsplitLocalTheorem.CuspSections
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPIsomorphisms.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPIsomorphisms.PlaceStabilisers.DecompositionImage
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.RamificationAtCusps.DoubleCosets

namespace AbsoluteGrothendieck.CrossedProductExtension.KernelDescent₂
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ProPCurveIsomorphisms
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem mem_range_iff_map_mem_range_of_unit {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [T2Space K]
    {u : Multiplicative ℤ_[p] →* K} (hu : Continuous u) {θ : K ≃* K} (hθ : Continuous θ) (χ : ℤ_[p]ˣ)
    (h : θ (u (Multiplicative.ofAdd 1)) = u (Multiplicative.ofAdd (χ : ℤ_[p]))) (y : K) :
    y ∈ u.range ↔ θ y ∈ u.range := by
  have h1 : ∀ a : ℤ_[p], θ (u (Multiplicative.ofAdd a)) = u (Multiplicative.ofAdd ((χ : ℤ_[p]) * a)) := fun a =>
    CrossedProductTowers.LA.continuous_padicHom_ext (e := θ.toMonoidHom.comp u) (e' := CrossedProductTowers.LA.laS u (χ : ℤ_[p])) (hθ.comp hu)
      (CrossedProductTowers.LA.continuous_scaledPadicHom hu _) (by rw [CrossedProductTowers.LA.scaledPadicHom_apply, mul_one]; exact h) a
  rw [MonoidHom.mem_range, MonoidHom.mem_range]
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨Multiplicative.ofAdd ((χ : ℤ_[p]) * Multiplicative.toAdd a), (h1 (Multiplicative.toAdd a)).symm⟩
  · rintro ⟨b, hb⟩
    refine ⟨Multiplicative.ofAdd (((χ⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) * Multiplicative.toAdd b), θ.injective ?_⟩
    rw [h1, Units.mul_inv_cancel_left, ← hb]
    rfl

section
variable {Γ : Subgroup (padicAbsGaloisGroup p)} {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  (π : E →* Γ)

def dsK : E →* MulAut π.ker := MulAut.conjNormal

theorem coe_kernelConj (e : E) (y : π.ker) : ((dsK π e y : π.ker) : E) = e * y * e⁻¹ :=
  MulAut.conjNormal_apply e y

theorem continuous_kernelConj (e : E) : Continuous (dsK π e) := by
  refine continuous_induced_rng.2 ?_
  have : (Subtype.val ∘ (dsK π e : π.ker → π.ker)) = fun y : π.ker => e * (y : E) * e⁻¹ :=
    funext (coe_kernelConj π e)
  rw [this]
  exact (continuous_const.mul continuous_subtype_val).mul continuous_const

theorem exists_mem_cyc_iff_kernelConj_mem_cyc [T2Space E] {n : ℕ} {x : Fin n → π.ker} (hM : IsMarkedExtension p π x) (e : E) (c : Fin n) :
    ∃ t : π.ker, ∀ y : π.ker, y ∈ Cyc (x c) ↔ dsK π e y ∈ Cyc (t * x c * t⁻¹) := by
  obtain ⟨u, hu, hu1, hE⟩ := hM c
  obtain ⟨t, ht⟩ := hE e
  let θ : π.ker ≃* π.ker := (dsK π e).trans (MulAut.conj t⁻¹)
  have hθ : ∀ y, θ y = t⁻¹ * dsK π e y * t := fun y => by simp [θ]
  have hθc : Continuous θ := by
    have : (θ : π.ker → π.ker) = fun y => t⁻¹ * dsK π e y * t := funext hθ
    rw [this]
    exact (continuous_const.mul (continuous_kernelConj π e)).mul continuous_const
  have h : θ (u (Multiplicative.ofAdd 1)) =
      u (Multiplicative.ofAdd (((padicCyclotomicChar (π e : padicAbsGaloisGroup p) : ℤ_[p]ˣ) : ℤ_[p]))) := by
    rw [hu1, hθ]
    apply Subtype.ext
    simp only [Subgroup.coe_mul, Subgroup.coe_inv, coe_kernelConj, ht]
    group
  refine ⟨t, fun y => ?_⟩
  rw [PlaceStabilisers.mem_cyc_conj_iff₄, ← hθ, ← hu1, ← CrossedProductTowers.LA.range_padicHom_eq_procyclic hu]
  exact mem_range_iff_map_mem_range_of_unit hu hθc _ h y

theorem kernelConj_preserves_cusps [T2Space E] {n : ℕ} {x : Fin n → π.ker} (hM : IsMarkedExtension p π x) (e : E) : PreservesCuspClasses x x (dsK π e) :=
  ⟨fun c => let ⟨t, ht⟩ := exists_mem_cyc_iff_kernelConj_mem_cyc π hM e c; ⟨c, t, ht⟩,
    fun c => let ⟨t, ht⟩ := exists_mem_cyc_iff_kernelConj_mem_cyc π hM e c; ⟨c, t, ht⟩⟩

variable {G3 : Subgroup (padicAbsGaloisGroup p)} {s : G3 →* E} {ρ3 : G3 →* MulAut π.ker}

theorem gMor_kernelConj (hs : ∀ σ : G3, ((π (s σ) : Γ) : padicAbsGaloisGroup p) = σ)
    (hρ : ∀ (σ : G3) (v : π.ker), ((ρ3 σ v : π.ker) : E) = s σ * v * (s σ)⁻¹) (e : E) :
    IsOpenOuterEquivariant p ((π e : Γ) : padicAbsGaloisGroup p) ρ3 ρ3 (dsK π e) := by
  refine ⟨⊤, by rw [Subgroup.coe_top]; exact isOpen_univ, fun τ τ' _ hτ => ?_⟩
  have hw : e * s τ * e⁻¹ * (s τ')⁻¹ ∈ π.ker := by
    rw [MonoidHom.mem_ker]
    apply Subtype.ext
    simp only [map_mul, map_inv, Subgroup.coe_mul, Subgroup.coe_inv, hs, hτ, OneMemClass.coe_one]
    group
  refine ⟨⟨_, hw⟩, fun y => Subtype.ext ?_⟩
  simp only [coe_kernelConj, hρ, Subgroup.coe_mul, Subgroup.coe_inv]
  group

theorem continuous_section_conj_action (hsc : Continuous s)
    (hρ : ∀ (σ : G3) (v : π.ker), ((ρ3 σ v : π.ker) : E) = s σ * v * (s σ)⁻¹) :
    Continuous (fun q : G3 × π.ker => ρ3 q.1 q.2) := by
  refine continuous_induced_rng.2 ?_
  have : (Subtype.val ∘ fun q : G3 × π.ker => ρ3 q.1 q.2) = fun q => s q.1 * (q.2 : E) * (s q.1)⁻¹ :=
    funext fun q => hρ q.1 q.2
  rw [this]
  exact ((hsc.comp continuous_fst).mul (continuous_subtype_val.comp continuous_snd)).mul
    (hsc.comp continuous_fst).inv

end

end
end AbsoluteGrothendieck.CrossedProductExtension.KernelDescent₂
