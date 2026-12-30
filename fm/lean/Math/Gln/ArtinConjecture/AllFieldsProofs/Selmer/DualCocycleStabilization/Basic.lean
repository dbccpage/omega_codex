import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.VersalDeformation.Defs
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.TorsionSubmoduleDescendingChain
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.EveryFieldAutomorphy ArtinSoluble ArtinSoluble.L ArtinAllFields.Gal ArtinAllFieldsProofs.EventuallyVersal
open ArtinAllFields.EF.RankInduction₂ (WildPrime TamePrime far)

variable {p : ℕ} [Fact p.Prime] {n : ℕ}

theorem cong_bot {R : Type} [CommRing R] {a b : Mat n R} (h : Cong ((⊥ : Ideal R) • (⊤ : Submodule R (Mat n R))) a b) :
    a = b := by
  obtain ⟨e, he, h'⟩ := h
  rw [Submodule.bot_smul, Submodule.mem_bot] at he
  simpa [he] using h'

variable {D : Setting p}

theorem K_le_k : (D.K.G : Subgroup (𝔾 p)) ≤ (D.k : Subgroup (𝔾 p)) := by
  intro g hg
  exact ⟨D.K_le_F hg, D.K.le hg⟩

theorem Γ_le_K : D.Γ ≤ (D.K.G : Subgroup (𝔾 p)) := by
  intro g hg
  obtain ⟨h1, h2⟩ := hg
  refine D.mem_K g h1 ?_
  have : (eps p) g = 1 := h2
  simp [this]

theorem Γ_conj {g x : 𝔾 p} (hg : g ∈ (D.K.G : Subgroup (𝔾 p))) (hx : x ∈ D.Γ) : g * x * g⁻¹ ∈ D.Γ := by
  obtain ⟨h1, h2⟩ := hx
  refine ⟨D.galois.conj_mem g (D.K_le_F hg) x h1, ?_⟩
  have : (eps p) x = 1 := h2
  show (eps p) (g * x * g⁻¹) = 1
  simp [map_mul, map_inv, this]

variable {Z : Set (Place p)} {j : ℕ} {y : Arc p n}

theorem y_mul (hy : IsFirstOrderSurjectiveSolution D Z j ⊥ y) {g h : 𝔾 p} (hg : g ∈ D.k) (hh : h ∈ D.k) : y (g * h) = y g * y h :=
  cong_bot (hy.mul g hg h hh)

theorem y_one (hy : IsFirstOrderSurjectiveSolution D Z j ⊥ y) : y 1 = 1 := by
  have h1 : (1 : 𝔾 p) ∈ D.k := one_mem _
  have e := y_mul hy h1 h1
  rw [one_mul] at e
  have hd : Matrix.det (y 1) = 1 := by
    have := hy.det 1 h1
    rw [Ideal.mem_bot, sub_eq_zero] at this
    exact this
  have hu : IsUnit (y 1) := (Matrix.isUnit_iff_isUnit_det _).2 (by rw [hd]; exact isUnit_one)
  obtain ⟨u, hu⟩ := hu
  have : (u : Mat n (PowerSeries (ZMod p))) * 1 = u * u := by rw [mul_one, hu]; exact e
  rw [← hu]
  exact (mul_left_cancel₀_of_isUnit u.isUnit this).symm
  where mul_left_cancel₀_of_isUnit {M : Type} [Monoid M] {a b c : M} (ha : IsUnit a) (h : a * b = a * c) : b = c :=
    ha.mul_left_cancel h

theorem y_unr (hy : IsFirstOrderSurjectiveSolution D Z j ⊥ y) {w : Place p} (hw : w ∉ Z) {g : 𝔾 p} (hg : g ∈ w.I) (hk : g ∈ D.k) : y g = 1 :=
  cong_bot (hy.unr w hw g hg hk)

def rho (hy : IsFirstOrderSurjectiveSolution D Z j ⊥ y) : D.K.G →* Mat n (Kb p) where
  toFun g := yb y ↑g
  map_one' := by simp [yb, y_one hy]
  map_mul' g h := by
    simp only [yb, Subgroup.coe_mul]
    rw [y_mul hy (K_le_k g.2) (K_le_k h.2), Matrix.map_mul]

theorem rho_apply (hy : IsFirstOrderSurjectiveSolution D Z j ⊥ y) (g : D.K.G) : rho hy g = yb y ↑g := rfl

theorem rho_inv (hy : IsFirstOrderSurjectiveSolution D Z j ⊥ y) (g : D.K.G) : rho hy g⁻¹ = (rho hy g)⁻¹ := by
  refine (Matrix.inv_eq_left_inv ?_).symm
  rw [← map_mul, inv_mul_cancel, map_one]

theorem solution_apply_inv_eq_rho_inv (hy : IsFirstOrderSurjectiveSolution D Z j ⊥ y) (g : D.K.G) : yb y (↑g)⁻¹ = (rho hy g)⁻¹ := by
  rw [← rho_inv]; rfl

end ArtinAllFieldsProofs.TorsionSubmoduleDescendingChain
