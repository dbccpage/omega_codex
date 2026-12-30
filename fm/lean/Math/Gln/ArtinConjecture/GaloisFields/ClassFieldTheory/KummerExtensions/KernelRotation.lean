import Gln.ArtinConjecture.GaloisFields.Statements.GaloisFamilies.GaloisSide
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.BasicData.Representation
set_option autoImplicit false
open ArtinSoluble ArtinSoluble.R IsLocalRing Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.PolarizedRestriction
variable {p : ℕ} [Fact p.Prime]

omit [Fact p.Prime] in
theorem exists_pow_mem (L : LimitField p) : ∃ k : ℕ, 0 < k ∧ ∀ g, g ^ k ∈ L := by
  have : L.toSubgroup.FiniteIndex := L.finiteIndex_of_finite_quotient
  refine ⟨L.toSubgroup.index.factorial, Nat.factorial_pos _, fun g => ?_⟩
  obtain ⟨n, hn, hn', hg⟩ := L.toSubgroup.exists_pow_mem_of_index_ne_zero Subgroup.FiniteIndex.index_ne_zero g
  obtain ⟨c, hc⟩ := Nat.dvd_factorial hn hn'
  rw [hc, pow_mul]
  exact pow_mem hg c

theorem ξ_pow (D : Setting p) {g : 𝔾 p} (hg : g ∈ D.K1) (j : ZMod p) (k : ℕ) : D.ξ j (g ^ k) = D.ξ j g ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, pow_succ, D.ξ_mul_K1 (D.K1_le_K (pow_mem hg k)) hg, ih]

theorem W_pow_ne_one (D : Setting p) :
    ∃ x : D.W, ∀ n : ℕ, 0 < n → x ^ n ≠ 1 := by
  have hd : 0 < D.d := by have := D.le_d; have := D.seven_le; omega
  refine ⟨.ofAdd (Pi.single ⟨0, hd⟩ 1), fun n hn e => ?_⟩
  have := congrFun (congrArg Multiplicative.toAdd e) ⟨0, hd⟩
  simp [Pi.single_eq_same] at this
  omega

theorem exists_rot (D : Setting p) (a : ZMod p) : ∃ h ∈ D.Kω, eps p h = 1 ∧ D.rot h = a := by
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro h
    have : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).1 (by exact_mod_cast h)
    exact D.p_ne_two ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).1 this)
  obtain ⟨g, hg, hr⟩ := D.rot_surj (a / 2)
  have hc := D.c_mem_F
  have hgi : g⁻¹ ∈ D.Kω := inv_mem hg
  have hgF : g⁻¹ ∈ D.F := D.K_le_F (D.Kω_le_K hgi)
  have hm : D.c * g⁻¹ * D.c⁻¹ ∈ D.Kω := D.conj_mem_Kω hc hgi
  refine ⟨g * (D.c * g⁻¹ * D.c⁻¹), mul_mem hg hm, ?_, ?_⟩
  · rw [map_mul, map_mul, map_mul, map_inv, map_inv, mul_comm (eps p D.c), mul_inv_cancel_right, mul_inv_cancel]
  · have e1 : D.rot g⁻¹ = -D.rot g := by
      have := D.rot_mul_Kω hg hgF
      rw [mul_inv_cancel, D.rot_one] at this
      linear_combination -this
    have e2 : D.rot D.c⁻¹ = 0 := by
      have := D.rot_mul D.c hc D.c⁻¹ (inv_mem hc)
      simpa using this
    rw [D.rot_mul_Kω hg (D.K_le_F (D.Kω_le_K hm)), D.rot_mul (D.c * g⁻¹) (mul_mem hc hgF) D.c⁻¹ (inv_mem hc), e2,
      D.rot_mul D.c hc g⁻¹ hgF, e1, D.rot_c, D.ω_c, hr]
    field_simp
    simp
    ring

theorem span_top (D D' : Setting p) (he : ArtinGalois.ReciprocityTheoremAssembly.Ext D D') (hK : D'.K.toSubgroup ≤ D.K) (κ : Type) [Field κ]
    (j : MvPowerSeries (Fin D.d) (ZMod p) →+* κ) (hj : Function.Injective j) :
    Submodule.span κ {x | ∃ g : D'.GK, eps p g = 1 ∧ x = (D.V₀ ⟨g, hK g.2⟩).map j} = ⊤ := by
  set X : Set (Matrix (ZMod p) (ZMod p) κ) := {x | ∃ g : D'.GK, eps p g = 1 ∧ x = (D.V₀ ⟨g, hK g.2⟩).map j} with hX
  obtain ⟨m, hm⟩ := D.ξ_open
  obtain ⟨k, hk, hkF⟩ := exists_pow_mem D'.F
  obtain ⟨x₀, hx₀⟩ := W_pow_ne_one D
  rw [eq_top_iff]
  intro M _
  rw [Matrix.matrix_eq_sum_single M]
  refine Submodule.sum_mem _ fun a _ => Submodule.sum_mem _ fun b _ => ?_
  obtain ⟨h, hh, he1, hr⟩ := exists_rot D' (a - b)
  have hhK : h ∈ D'.K := D'.Kω_le_K hh
  have hhω : h ∈ D.Kω := D.mem_Kω.2 ⟨hK hhK, by rw [← he.ω]; exact (D'.mem_Kω.1 hh).2⟩
  have hhr : D.rot h = a - b := by rw [← he.rot h (D'.K_le_F hhK)]; exact hr
  obtain ⟨g, hg, hge, hgξ⟩ := hm (Pi.mulSingle b x₀)
  have hgkK1 : g ^ k ∈ D.K1 := pow_mem hg k
  have hgkK : g ^ k ∈ D'.K := by rw [he.K]; exact ⟨D.K1_le_K hgkK1, hkF g⟩
  let H : D'.GK := ⟨h, hhK⟩
  let G : D'.GK := ⟨g ^ k, hgkK⟩
  let ψ : MatRep D'.GK (ZMod p) κ := (MatRep.res D.V₀ hK).map j
  have hψ : ∀ u : D'.GK, eps p u = 1 → ψ u ∈ Submodule.span κ X := fun u hu =>
    Submodule.subset_span ⟨u, hu, rfl⟩
  set t : κ := j (D.θ₀ (x₀ ^ (p ^ m * k))) with ht
  have ht1 : t - 1 ≠ 0 := by
    rw [sub_ne_zero, ht, ← map_one j, hj.ne_iff, ne_eq, Units.val_eq_one, ← map_one D.θ₀, D.θ₀_injective.eq_iff]
    exact hx₀ _ (Nat.mul_pos (pow_pos (Fact.out : p.Prime).pos m) hk)
  set u : κ := j (D.θ₀ (D.ξ b h)) with hu
  have hu0 : u ≠ 0 := ((D.θ₀ (D.ξ b h)).isUnit.map j).ne_zero
  have hG : ψ G - 1 = Matrix.single b b (t - 1) := by
    change (D.V D.θ₀ ⟨g ^ k, _⟩).map j - 1 = _
    rw [D.V_K1 D.θ₀ hgkK1, Matrix.diagonal_map (map_zero j), ← Matrix.diagonal_one, Matrix.diagonal_sub,
      ← Matrix.diagonal_single]
    congr 1
    funext i
    simp only [ξ_pow D hg, hgξ, ← pow_mul]
    by_cases hib : i = b
    · subst hib; simp [ht]
    · simp [hib]
  have hH : ψ (H * G) - ψ H = Matrix.single a b (u * (t - 1)) := by
    rw [map_mul, ← mul_sub_one, hG]
    have hcol : ∀ i, ψ H i b = if i = a then u else 0 := fun i => by
      change j (D.V D.θ₀ ⟨h, _⟩ i b) = _
      rw [Setting.V_apply]
      simp only [D.act_Kω hhω, hhr, sub_add_cancel]
      split_ifs <;> simp [hu]
    ext i l
    by_cases hl : l = b
    · subst hl
      rw [Matrix.mul_single_apply_same, hcol]
      by_cases hi : i = a
      · simp [hi]
      · simp [hi, Ne.symm hi]
    · rw [Matrix.mul_single_apply_of_ne _ _ _ _ _ hl]
      simp [Ne.symm hl]
  have hmem : Matrix.single a b (u * (t - 1)) ∈ Submodule.span κ X := by
    rw [← hH]
    refine sub_mem (hψ _ ?_) (hψ _ he1)
    change eps p (h * g ^ k) = 1
    simp [he1, hge]
  have := Submodule.smul_mem _ (M a b / (u * (t - 1))) hmem
  rwa [Matrix.smul_single, smul_eq_mul, div_mul_cancel₀ _ (mul_ne_zero hu0 ht1)] at this

theorem θ₀_sub_one_mem (D : Setting p) (x : D.W) :
    (D.θ₀ x : MvPowerSeries (Fin D.d) (ZMod p)) - 1 ∈ maximalIdeal _ := by
  rw [mem_maximalIdeal, mem_nonunits_iff, MvPowerSeries.isUnit_iff_constantCoeff]
  simp [D.constantCoeff_θ₀]

theorem charpoly_conj_eq_charpoly_inv (D : Setting p) (g : D.GK) : (D.V₀ (D.cK g)).charpoly = (D.V₀ g⁻¹).charpoly := by
  rw [show D.V₀ (D.cK g) = Matrix.reindex (.neg _) (.neg _) (D.V₀ g⁻¹)ᵀ from Matrix.ext (D.V_cK_eq_V_inv_neg D.θ₀ g),
    Matrix.charpoly_reindex, Matrix.charpoly_transpose]

theorem charpoly_conj {G ι R : Type} [Group G] [Fintype ι] [DecidableEq ι] [CommRing R] (ρ : MatRep G ι R) (k g : G) :
    (ρ (k * g * k⁻¹)).charpoly = (ρ g).charpoly := by
  rw [map_mul, Matrix.charpoly_mul_comm, ← map_mul, inv_mul_cancel_left]

theorem polar (D D' : Setting p) (he : ArtinGalois.ReciprocityTheoremAssembly.Ext D D') (g g' : D.GK)
    (e : (g' : 𝔾 p) = D'.c * g * D'.c⁻¹) : (D.V₀ g').charpoly = (D.V₀ g⁻¹).charpoly := by
  let k : D.GK := ⟨D.c⁻¹ * D'.c, he.c⟩
  have : g' = D.cK (k * g * k⁻¹) := by
    ext; simp [e, k, mul_assoc]
  rw [this, charpoly_conj_eq_charpoly_inv, show (k * g * k⁻¹)⁻¹ = k * g⁻¹ * k⁻¹ by group, charpoly_conj]

theorem isRep_res (D D' : Setting p) (hK : D'.K.toSubgroup ≤ D.K) :
    (MatRep.res D.V₀ hK).IsRep (MvPowerSeries (Fin D.d) (ZMod p)) (pPlaces p) := by
  have hp : ((p : ℕ) : MvPowerSeries (Fin D.d) (ZMod p)) ∈ maximalIdeal _ := by
    rw [mem_maximalIdeal, mem_nonunits_iff, MvPowerSeries.isUnit_iff_constantCoeff]
    simp
  have h := D.V_isRep D.θ₀ hp (θ₀_sub_one_mem D) (subset_refl (pPlaces p))
  exact ⟨h.p_mem, h.cont.pull (continuous_subtype_val.subtype_mk _),
    fun g ⟨w, hw, hg⟩ => h.unr _ ⟨w, hw, hg⟩⟩

end ArtinGaloisProofs.PolarizedRestriction

namespace ArtinGalois.ReciprocityTheoremAssembly
theorem vFacts_holds : VFacts := fun _ _ _ D D' he hK =>
  ⟨fun κ _ j hj => ArtinGaloisProofs.PolarizedRestriction.span_top D D' he hK κ j hj, ArtinGaloisProofs.PolarizedRestriction.isRep_res D D' hK,
    fun g hg => D.V_N D.θ₀ hg, fun g g' _ e => ArtinGaloisProofs.PolarizedRestriction.polar D D' he g g' e⟩
end ArtinGalois.ReciprocityTheoremAssembly
