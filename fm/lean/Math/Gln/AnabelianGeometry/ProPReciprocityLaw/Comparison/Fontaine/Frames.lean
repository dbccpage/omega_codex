import Gln.AnabelianGeometry.ProPReciprocityLaw.Comparison.Steps
import Gln.AnabelianGeometry.ProPReciprocityLaw.Comparison.Analytic
import Gln.AnabelianGeometry.ProPReciprocityLaw.Comparison.Model.Basic
import Gln.AnabelianGeometry.ProPReciprocityLaw.Comparison.Transport.Symplectic

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Comparison.Fontaine
open Matrix MumfordTateTateForms.LG Family

section similitude
variable {k k' : Type} [Field k] [Field k'] {g : ℕ} {A B : Mx g k}

def IsSimilitude (A : Mx g k) : Prop := ∃ c : k, c ≠ 0 ∧ Aᵀ * riemannForm k g * A = c • riemannForm k g

theorem IsSimilitude.isUnit_det (h : IsSimilitude A) : IsUnit A.det := by
  obtain ⟨c, hc, h⟩ := h
  refine isUnit_det_of_left_inverse (B := -c⁻¹ • riemannForm k g * (Aᵀ * riemannForm k g)) ?_
  rw [mul_assoc, h]
  simp [Transport.riemannForm_mul_self, hc]

theorem IsSimilitude.mul (hA : IsSimilitude A) (hB : IsSimilitude B) : IsSimilitude (A * B) := by
  obtain ⟨a, ha, hA⟩ := hA
  obtain ⟨b, hb, hB⟩ := hB
  refine ⟨a * b, mul_ne_zero ha hb, ?_⟩
  rw [mul_smul, ← hB]
  simpa [mul_assoc] using congr(Bᵀ * $hA * B)

theorem IsSimilitude.inv (h : IsSimilitude A) : IsSimilitude A⁻¹ := by
  have e := mul_nonsing_inv _ h.isUnit_det
  obtain ⟨c, hc, h⟩ := h
  refine ⟨c⁻¹, inv_ne_zero hc, (eq_inv_smul_iff₀ hc).2 ?_⟩
  have : (A * A⁻¹)ᵀ * riemannForm k g * (A * A⁻¹) = c • (A⁻¹ᵀ * riemannForm k g * A⁻¹) := by
    simpa [mul_assoc] using congr(A⁻¹ᵀ * $h * A⁻¹)
  simpa [e] using this.symm

theorem IsSimilitude.map (h : IsSimilitude A) (φ : k →+* k') : IsSimilitude (A.map φ) := by
  obtain ⟨c, hc, h⟩ := h
  refine ⟨φ c, (map_ne_zero φ).2 hc, ?_⟩
  rw [← Transport.map_riemannForm φ, ← transpose_map, ← Matrix.map_mul, ← Matrix.map_mul, h]
  ext
  simp

end similitude

variable {K₀ : IntermediateField ℚ ℂ} {n g p : ℕ} [Fact p.Prime] {Φ : Raw K₀ n g} {ι : ℂ ≃+* ℂ_[p]}
  {r : Option (Fin g) → Φ.ι → IntegersAwayFrom₂ K₀ Φ.b} {z y w : Fin n → ℂ} {Z : LevelRing.Lin n g}

theorem isSimilitude_per (G : IsGoodFibre Φ (ι : ℂ →+* ℂ_[p]) r y Z) : IsSimilitude (Φ.per y) := by
  obtain ⟨l, -, hΦ⟩ := G.fam
  obtain ⟨Θ, -, hE, hP, hη, -⟩ := hΦ.klein y G.integral.mem
  refine ⟨_, inv_ne_zero Complex.two_pi_I_ne_zero, Matrix.ext fun i j => ?_⟩
  have leg : ∑ a, (Φ.η y a j * Φ.P y a i - Φ.η y a i * Φ.P y a j) =
      2 * Real.pi * Complex.I * riemannForm ℂ g i j := by
    have E : Θ.E = riemannForm ℤ g := hE.trans G.std.E_eq
    simpa [MumfordTateTateForms.IntMatrixBilinearForm, E, hP, hη, Pi.single_apply, dotProduct, Transport.intCast_riemannForm] using
      Θ.leg (Pi.single i 1) (Pi.single j 1)
  rw [Matrix.smul_apply, (eq_inv_mul_iff_mul_eq₀ Complex.two_pi_I_ne_zero).2 leg.symm, mul_assoc _ᵀ,
    mul_apply, Fin.sum_univ_add, ← Finset.sum_add_distrib, Finset.mul_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Transport.riemannForm_mul_castAdd, Transport.riemannForm_mul_natAdd]
  have first (j) : Φ.per y (a.castAdd g) j = (2 * Real.pi * Complex.I)⁻¹ * Φ.P y a j :=
    congr(_ * $(Fin.append_left (Φ.P y) (Φ.η y) a) j)
  have second (j) : Φ.per y (a.natAdd g) j = (2 * Real.pi * Complex.I)⁻¹ * Φ.η y a j :=
    congr(_ * $(Fin.append_right (Φ.P y) (Φ.η y) a) j)
  simp only [transpose_apply, first, second, smul_eq_mul]
  ring

theorem exists_transport (model : ModelExists p) (horizontal : Horizontal p)
    (G : IsGoodFibre Φ (ι : ℂ →+* ℂ_[p]) r z Z) (slow : ∃ C, Φ.Slow (ι : ℂ →+* ℂ_[p]) C z)
    (hy : InDisc Φ (ι : ℂ →+* ℂ_[p]) z y) (hw : InDisc Φ (ι : ℂ →+* ℂ_[p]) z w) {F U F' U'}
    (M : IsModel Φ (ι : ℂ →+* ℂ_[p]) r y F U) (M' : IsModel Φ (ι : ℂ →+* ℂ_[p]) r w F' U') :
    ∃ T, IsSimilitude T ∧ (frame Φ ι z y w).map ι = T * (Φ.per y).map ι ∧
      ∀ i, IsBounded (F'.quasiLog i - ∑ j, T i j • F.quasiLog j) := by
  obtain ⟨F₀, U₀, M₀⟩ := model _ _ _ Φ ι r z Z G
  obtain ⟨s, b⟩ := (horizontal _ _ _ Φ ι r z Z G y _ _ _ _ hy M₀ M).2 slow
  obtain ⟨s', b'⟩ := (horizontal _ _ _ Φ ι r z Z G w _ _ _ _ hw M₀ M').2 slow
  rw [frame]
  simp only [RingHom.coe_coe] at s b s' b'
  generalize LevelRing.Jm Φ (ι : ℂ →+* ℂ_[p]) z (ι ∘ Φ.y y) = J at s b ⊢
  generalize LevelRing.Jm Φ (ι : ℂ →+* ℂ_[p]) z (ι ∘ Φ.y w) = J' at s' b' ⊢
  have hJ : IsSimilitude J := ⟨1, one_ne_zero, by rwa [one_smul]⟩
  refine ⟨J' * J⁻¹, .mul ⟨1, one_ne_zero, by rwa [one_smul]⟩ hJ.inv, by ext; simp [mul_apply], fun i => ?_⟩
  have e := nonsing_inv_mul_cancel_right J J' hJ.isUnit_det
  generalize J' * J⁻¹ = T at e ⊢
  convert ((b' i).sub (.sum (s := .univ) fun j _ => (b j).smul (T i j))).isBounded
    fun i => ⟨1, M₀.boundedBy i⟩ using 1
  simp only [← e, mul_apply, smul_sub, Finset.sum_sub_distrib, Finset.smul_sum, Finset.sum_smul, mul_smul]
  rw [Finset.sum_comm, sub_sub_sub_cancel_right]

end MainClauses.AnabelianReciprocity.ProP.Comparison.Fontaine
