import Gln.ArtinConjecture.GaloisFields.ClassFieldTheory.HeckeCharacters.ParameterDeterminant
import Gln.ArtinConjecture.GaloisFields.Adeles.HeckeCharacterApproximation.FinitePlaces
import Gln.Functoriality.SmallRank.AutomorphicForms.Temperedness.GlobalConverse
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Matrix Topology
noncomputable section
namespace ArtinGaloisProofs.F8B_hk2
open ArtinGalois.Fam.F8B_hk2 ArtinGalois.Aut
open LocalCorrespondence (lf)
variable {K : Type} [Field K] [NumberField K]

theorem char_val {G : Type} [CommGroup G] {v : RamanujanSelberg.Pl K} (ψ : (v.adicCompletion K)ˣ →* G)
    (h1 : ∀ k : (v.adicCompletionIntegers K)ˣ, ψ (Units.map ((v.adicCompletionIntegers K).subtype : _ →* _) k) = 1)
    {ϖ : (v.adicCompletion K)ˣ} (hϖ : RamanujanSelberg.Unif v ϖ) (y : (v.adicCompletion K)ˣ) (m : ℤ)
    (hy : Valued.v (y : v.adicCompletion K) = WithZero.exp m) : ψ y = ψ ϖ ^ (-m) := by
  have hu : Valued.v ((y * ϖ ^ m : (v.adicCompletion K)ˣ) : v.adicCompletion K) = 1 := by
    rw [Units.val_mul, Units.val_zpow_eq_zpow_val, map_mul, map_zpow₀, hy, hϖ, ← WithZero.exp_zsmul,
      ← WithZero.exp_add]
    simp
  have hu' : Valued.v (((y * ϖ ^ m)⁻¹ : (v.adicCompletion K)ˣ) : v.adicCompletion K) = 1 := by
    rw [Units.val_inv_eq_inv_val, map_inv₀, hu, inv_one]
  obtain ⟨k, hk⟩ := ArtinGaloisProofs.HeckeCharacterOfForm.sub_unit (v.adicCompletionIntegers K).toSubring (y * ϖ ^ m)
    ((HeightOneSpectrum.mem_adicCompletionIntegers _ _ _).2 hu.le)
    ((HeightOneSpectrum.mem_adicCompletionIntegers _ _ _).2 hu'.le)
  have := h1 k
  erw [hk] at this
  rw [map_mul, map_zpow] at this
  rw [_root_.zpow_neg, eq_inv_iff_mul_eq_one]
  exact this

theorem exists_val {v : RamanujanSelberg.Pl K} (y : (v.adicCompletion K)ˣ) : ∃ m : ℤ, Valued.v (y : v.adicCompletion K) = WithZero.exp m :=
  ⟨_, (WithZero.exp_log (by simp)).symm⟩

theorem continuous_localIdele₂ (v : RamanujanSelberg.Pl K) : Continuous (uF v) :=
  (Units.continuous_iff.2 ⟨Continuous.matrix_det Units.continuous_val, Continuous.matrix_det Units.continuous_coe_inv⟩).comp
    (RamanujanSelberg.GlobalConverseIntegrability.jc.comp ArtinGaloisProofs.HeckeCharacterOfForm.continuous_diagonalUnit)

theorem exists_integral_unit_of_valuation_eq_one {v : RamanujanSelberg.Pl K} (x : (v.adicCompletion K)ˣ) (h : Valued.v (x : v.adicCompletion K) = 1) :
    ∃ k : (v.adicCompletionIntegers K)ˣ, Units.map ((v.adicCompletionIntegers K).subtype : _ →* _) k = x := by
  have h' : Valued.v ((x⁻¹ : (v.adicCompletion K)ˣ) : v.adicCompletion K) = 1 := by
    rw [Units.val_inv_eq_inv_val, map_inv₀, h, inv_one]
  exact ArtinGaloisProofs.HeckeCharacterOfForm.sub_unit (v.adicCompletionIntegers K).toSubring x
    ((HeightOneSpectrum.mem_adicCompletionIntegers _ _ _).2 h.le)
    ((HeightOneSpectrum.mem_adicCompletionIntegers _ _ _).2 h'.le)

theorem ker_open {v : RamanujanSelberg.Pl K} (ψ : (v.adicCompletion K)ˣ →* Circle) (hψ : Continuous ψ) : IsOpen {z | ψ z = 1} := by
  have hH : ((ψ.ker : Subgroup _) : Set _) ∈ 𝓝 (1 : (v.adicCompletion K)ˣ) := by
    have hU : {z : (v.adicCompletion K)ˣ | ‖(ψ z : ℂ) - 1‖ < 1 / 2} ∈ 𝓝 1 := by
      refine IsOpen.mem_nhds ?_ (by simp)
      exact isOpen_lt ((continuous_subtype_val.comp hψ).sub continuous_const).norm continuous_const
    rw [Units.isEmbedding_val₀.isInducing.nhds_eq_comap] at hU
    obtain ⟨t, ht, hts⟩ := Filter.mem_comap.1 hU
    rw [Valued.mem_nhds] at ht
    obtain ⟨γ, hγ⟩ := ht
    set R := (Valued.v (R := v.adicCompletion K)).restrict with hR
    have hm0 : (0 : _) < min γ.1 1 := lt_min (zero_lt_iff.2 γ.ne_zero) zero_lt_one
    let S : Set (v.adicCompletion K) := {y | R (y - 1) < min γ.1 1}
    have hS1 : ∀ y ∈ S, R y = 1 := fun y hy => by
      have h : R (y - 1) < R 1 := by rw [map_one]; exact hy.trans_le (min_le_right _ _)
      have := Valuation.map_add_eq_of_lt_right R h
      rwa [sub_add_cancel, map_one] at this
    have hSp : ∀ y ∈ S, ∀ j : ℕ, y ^ j ∈ S := fun y hy j => by
      induction j with
      | zero => show R (y ^ 0 - 1) < _; rw [pow_zero, sub_self, map_zero]; exact hm0
      | succ j ih =>
        show R (y ^ (j + 1) - 1) < _
        have e : y ^ (j + 1) - 1 = y * (y ^ j - 1) + (y - 1) := by ring
        rw [e]
        refine (Valuation.map_add R _ _).trans_lt (max_lt ?_ hy)
        rw [map_mul, hS1 y hy, one_mul]; exact ih
    have hSo : IsOpen S := (Valued.isOpen_ball (v.adicCompletion K) (min γ.1 1)).preimage
      (continuous_id.sub continuous_const)
    have hSt : S ⊆ t := fun y hy => hγ (by
      show R (y - ((1 : (v.adicCompletion K)ˣ) : v.adicCompletion K)) < γ.1
      rw [Units.val_one]; exact lt_of_lt_of_le hy (min_le_left _ _))
    refine Filter.mem_of_superset ((hSo.preimage Units.continuous_val).mem_nhds (by
      show R ((1 : v.adicCompletion K) - 1) < _; rw [sub_self, map_zero]; exact hm0)) fun z hz => ?_
    rw [SetLike.mem_coe, MonoidHom.mem_ker]
    refine Circle.ext (ArtinGaloisProofs.HeckeCharacterOfForm.nss fun j => ?_)
    have hzj : z ^ j ∈ Units.val ⁻¹' t := by
      show ((z ^ j : (v.adicCompletion K)ˣ) : v.adicCompletion K) ∈ t
      rw [Units.val_pow_eq_pow_val]; exact hSt (hSp _ hz j)
    have := hts hzj
    simpa [map_pow] using this
  have := Subgroup.isOpen_of_mem_nhds _ hH
  exact this

theorem isOpen_ker_localCharacter {c : (RamanujanSelberg.Ad K)ˣ →* Circle} (hk : IsUnitaryHeckeCharacter₆ c) (w : RamanujanSelberg.Pl K) : IsOpen {z | om c w z = 1} := by
  have e : {z | om c w z = 1} = {z | (c.comp (localIdeleHom w)) z = 1} := by
    ext z
    simp only [Set.mem_ofPred_eq]
    constructor
    · intro h
      have h2 : (c (uF w z) : ℂ) = 1 := by simpa [localCharacter_val₃] using congrArg Units.val h
      show c (uF w z) = 1
      exact Circle.ext (by simpa using h2)
    · intro h; refine Units.ext ?_; rw [localCharacter_val₃]; exact congrArg Subtype.val h
  rw [e]
  exact ker_open _ (hk.1.comp (continuous_localIdele₂ w))

theorem complexCharacter_conj₂ (k : ℤ) (u : ℂ) (z : ℂˣ) :
    AutomorphicRepresentationsGL.chC k u (Units.map (starRingEnd ℂ).toMonoidHom z : ℂˣ) = AutomorphicRepresentationsGL.chC (-k) u z := by
  have hz : (z : ℂ) ≠ 0 := z.ne_zero
  have hn : (‖(z : ℂ)‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 hz
  have hc : ((Units.map (starRingEnd ℂ).toMonoidHom z : ℂˣ) : ℂ) = (starRingEnd ℂ) (z : ℂ) := rfl
  unfold AutomorphicRepresentationsGL.chC
  rw [hc, Complex.norm_conj]
  congr 1
  rw [_root_.zpow_neg, ← _root_.inv_zpow]
  congr 1
  rw [inv_div, div_eq_div_iff hn hz]
  rw [Complex.conj_mul', sq]
end ArtinGaloisProofs.F8B_hk2
