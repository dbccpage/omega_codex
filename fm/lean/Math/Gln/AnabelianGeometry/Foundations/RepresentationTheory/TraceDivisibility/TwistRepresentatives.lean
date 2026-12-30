import Gln.AnabelianGeometry.Foundations.RepresentationTheory.TraceDivisibility.Twists
import Gln.AnabelianGeometry.Foundations.RepresentationTheory.TraceDivisibility.DegreeGenerator
import Gln.AnabelianGeometry.Foundations.RepresentationTheory.TraceDivisibility.PowerSumQuotient
noncomputable section
open Classical
namespace PadicSections.G.FunctionFieldLanglands.TraceDivisibilityCharacters.KOfE
open KOfA KOfC
variable {p : ℕ} [Fact p.Prime] {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {dg : (n : ℕ+) → G →* Multiplicative (ZMod n)} {χ : (PadicAlgCl p)ˣ → G →* (PadicAlgCl p)ˣ}

omit [IsTopologicalGroup G] in
theorem inv (hχ : IsChi dg χ) (u : (PadicAlgCl p)ˣ) (hu : ‖u.1‖ = 1) (g : G) : χ u⁻¹ g = (χ u g)⁻¹ := by
  rw [eq_inv_iff_mul_eq_one, ← hχ.mul _ _ (by simp [hu]) hu, inv_mul_cancel, hχ.one]

omit [IsTopologicalGroup G] in
theorem memH (hχ : IsChi dg χ) {H : Set G} (hH : ∀ g ∈ H, HasProfiniteDegree dg g 0) (u : (PadicAlgCl p)ˣ) (hu : ‖u.1‖ = 1) :
    (fun g => (χ u g : PadicAlgCl p)) ∈ ContinuousCoefficientAlgebra p H :=
  ⟨(hχ.mem u hu).1, (hχ.mem u hu).2.1, fun g hg => (hχ.mem u hu).2.2 g (hH g hg)⟩

omit [IsTopologicalGroup G] in
theorem scal [CompactSpace G] {H : Set G} (τ : MatrixRepresentation₂ (PadicAlgCl p) G) (h : τ.HasCoefficientsInSubalgebra (ContinuousCoefficientAlgebra p H)) (h1 : 1 ≤ τ.1) (z : G)
    (s : (PadicAlgCl p)ˣ) (hs : Matrix.GeneralLinearGroup.scalar _ s = τ.2 z) : ‖s.1‖ ≤ 1 := by
  obtain ⟨C, hC⟩ := (isCompact_range (h ⟨0, h1⟩ ⟨0, h1⟩).1).isBounded.exists_norm_le
  by_contra! hlt
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt C hlt
  have := hC _ ⟨z ^ k, rfl⟩
  simp only [map_pow τ.2, ← hs, ← map_pow (Matrix.GeneralLinearGroup.scalar _)] at this
  simp [-map_pow] at this
  linarith

theorem pres [CompactSpace G] [TotallyDisconnectedSpace G] (descentField1 : LocalSystemEquidistribution.Cen) (hO : ∀ n, IsOpen ((dg n).ker : Set G))
    (hD : Dense {g | ∃ n, HasProfiniteDegree dg g n}) (hS : ∀ n, Function.Surjective (dg n)) (hχ : IsChi dg χ) {H : Set G} (hH : ∀ g ∈ H, HasProfiniteDegree dg g 0)
    {ι : Type} [Fintype ι] (σ : ι → MatrixRepresentation₂ (PadicAlgCl p) G) (hσ : ∀ i, (σ i).HasCoefficientsInSubalgebra (ContinuousCoefficientAlgebra p H) ∧ (σ i).Irr) :
    ∃ (N : ℕ) (τ : Fin N → MatrixRepresentation₂ (PadicAlgCl p) G) (c : ι → Fin N) (u : ι → (PadicAlgCl p)ˣ) (z : G) (n : ℕ), 1 ≤ n ∧ HasProfiniteDegree dg z n ∧
      (∀ q, (τ q).HasCoefficientsInSubalgebra (ContinuousCoefficientAlgebra p H) ∧ (τ q).Irr ∧ (τ q).2 z = 1) ∧
      (∀ a b (v : (PadicAlgCl p)ˣ), ‖v.1‖ = 1 → (∀ g, (τ a).tr g = χ v g * (τ b).tr g) → a = b) ∧
      ∀ i, ‖(u i).1‖ = 1 ∧ ∀ g, (σ i).tr g = χ (u i) g * (τ (c i)).tr g := by
  let s0 : Setoid (MatrixRepresentation₂ (PadicAlgCl p) G) :=
    ⟨fun a b => ∃ v : (PadicAlgCl p)ˣ, ‖v.1‖ = 1 ∧ ∀ g, a.tr g = χ v g * b.tr g,
      fun a => ⟨1, by simp, by simp [hχ.one]⟩,
      fun ⟨v, h1, h2⟩ => ⟨v⁻¹, by simp [h1], fun g => by simp [h2, inv hχ v h1]⟩,
      fun ⟨v, h1, h2⟩ ⟨w, h3, h4⟩ => ⟨v * w, by simp [h1, h3], fun g => by simp [h2, h4, hχ.mul v w h1 h3, mul_assoc]⟩⟩
  obtain ⟨N, r, c, h1, h2⟩ := reps (s0.comap σ)
  obtain ⟨F, hF, hT⟩ := gen dg hO hD hS
  have : (⨅ n, (dg n).ker).Normal := Subgroup.normal_iInf_normal fun _ => inferInstance
  obtain ⟨E, hE, hE'⟩ := common (ι := Σ q : Fin N, Fin (σ (r q)).1 × Fin (σ (r q)).1)
    (fun i g => ((σ (r i.1)).2 g).val i.2.1 i.2.2) fun i => (hσ _).1 _ _
  obtain ⟨n, hn, g0, hg0, hz⟩ := descentField1 p G (⨅ n, (dg n).ker) F N (fun q => (σ (r q)).1) (fun q => (σ (r q)).2)
    (by rw [Subgroup.coe_iInf]; exact isClosed_iInter fun n => Subgroup.isClosed_of_isOpen _ (hO n)) hT
    (fun q a b => ((hσ _).1 a b).1) ⟨E, hE, fun q g a b => hE' ⟨q, a, b⟩ g⟩ fun q => (hσ _).2.2
  have hg0' : HasProfiniteDegree dg g0 0 := fun m => by simpa using Subgroup.mem_iInf.mp hg0 m
  have hzd : HasProfiniteDegree dg (F ^ n * g0) n := by simpa using (hF.pow dg n).mul dg hg0'
  generalize F ^ n * g0 = z at hz hzd
  simp only [Matrix.GeneralLinearGroup.center_eq_range_scalar] at hz
  choose s hs using hz
  have ns : ∀ q, ‖(s q)⁻¹.1‖ = 1 := fun q => by
    have a := scal _ (hσ (r q)).1 (hσ _).2.1 z _ (hs q)
    have b := scal _ (hσ (r q)).1 (hσ _).2.1 z⁻¹ (s q)⁻¹ (by rw [map_inv, map_inv, hs])
    refine le_antisymm b ?_
    rw [Units.val_inv_eq_inv_val, norm_inv]
    exact (one_le_inv₀ (norm_pos_iff.mpr (s q).ne_zero)).mpr a
  choose v v1 v2 using fun q => KOfF.root _ (ns q) n hn
  have hr : ∀ q, s0 ((σ (r q)).tw (χ (v q))) (σ (r q)) := fun q => ⟨v q, v1 q, MatrixRepresentation₂.tw_tr _ _⟩
  choose u u1 using fun i => s0.trans (h1 i) (s0.symm (hr (c i)))
  refine ⟨N, fun q => (σ (r q)).tw (χ (v q)), c, u, z, n, hn, hzd, fun q => ⟨MatrixRepresentation₂.tw_in (hσ _).1 (memH hχ hH _ (v1 q)),
    MatrixRepresentation₂.tw_irr _ (hσ _).2, Units.ext ?_⟩, fun a b w w1 w2 => h2 a b (s0.trans (s0.symm (hr a)) (s0.trans ⟨w, w1, w2⟩ (hr b))), u1⟩
  rw [MatrixRepresentation₂.tw_val, ← hs, hχ.deg _ (v1 q) z n hzd, v2]
  change _ = (1 : Matrix (Fin (σ (r q)).1) (Fin (σ (r q)).1) (PadicAlgCl p))
  ext i j
  simp [Matrix.one_apply, Matrix.diagonal_apply]
end PadicSections.G.FunctionFieldLanglands.TraceDivisibilityCharacters.KOfE
