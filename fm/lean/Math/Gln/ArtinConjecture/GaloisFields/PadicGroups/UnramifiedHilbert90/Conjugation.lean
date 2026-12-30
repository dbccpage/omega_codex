import Gln.ArtinConjecture.GaloisFields.Statements.UnramifiedComputations.InertUnfolding
import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.LocalField
set_option autoImplicit false
open NumberField Filter Topology
noncomputable section
namespace ArtinGaloisProofs.IntegralLangHilbertNinety

theorem norm_map_lt_one {K₁ K₂ : Type*} [NormedField K₁] [NormedField K₂] (f : K₁ →+* K₂) (hf : Continuous f)
    {x : K₁} (hx : ‖x‖ < 1) : ‖f x‖ < 1 := by
  have h1 : Tendsto (fun n : ℕ => f x ^ n) atTop (𝓝 0) := by
    have := (hf.tendsto 0).comp (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hx)
    simpa [Function.comp_def, map_pow] using this
  by_contra h
  push Not at h
  have h2 := h1.norm
  rw [norm_zero] at h2
  obtain ⟨n, hn⟩ := (h2.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1))).exists
  rw [norm_pow] at hn
  have := one_le_pow₀ (n := n) h
  linarith

variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k] {G : ArtinGalois.EllipticWhittakerLocal.Glob F k}
  (Q : ArtinGalois.EllipticWhittakerLocal.QL G)

theorem conjugation_embedding_apply (b : Q.y.K) : Q.σ (Q.e.f b) = Q.e.f b := (Q.fix _).2 ⟨b, rfl⟩

theorem sig_sig (z : Q.x.K) : Q.σ (Q.σ z) = z := by
  let _ := Q.e.f.toAlgebra
  have hd : Module.finrank Q.y.K Q.x.K = 2 := Q.deg2
  have : Module.Finite Q.y.K Q.x.K := Module.finite_of_finrank_eq_succ hd
  have hnot : ¬ LinearIndependent Q.y.K ![(1 : Q.x.K), z, z ^ 2] := by
    intro hli
    have := hli.fintype_card_le_finrank
    simp [hd] at this
  rw [Fintype.not_linearIndependent_iff] at hnot
  obtain ⟨g, hg, i, hi⟩ := hnot
  simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.tail_cons, Matrix.head_cons, Algebra.smul_def, RingHom.algebraMap_toAlgebra, mul_one] at hg
  set a0 := Q.e.f (g 0)
  set a1 := Q.e.f (g 1)
  set a2 := Q.e.f (g 2)
  have s0 : Q.σ a0 = a0 := conjugation_embedding_apply Q _
  have s1 : Q.σ a1 = a1 := conjugation_embedding_apply Q _
  have s2 : Q.σ a2 = a2 := conjugation_embedding_apply Q _
  have hg' : a0 + a1 * Q.σ z + a2 * Q.σ z ^ 2 = 0 := by
    have := congrArg Q.σ hg
    simpa [map_add, map_mul, map_pow, s0, s1, s2] using this
  have hg'' : a0 + a1 * Q.σ (Q.σ z) + a2 * Q.σ (Q.σ z) ^ 2 = 0 := by
    have := congrArg Q.σ hg'
    simpa [map_add, map_mul, map_pow, s0, s1, s2] using this
  have key : (Q.σ z - z) * (a2 * (Q.σ z + z) + a1) = 0 := by linear_combination hg' - hg
  rcases mul_eq_zero.1 key with h | h
  · have : Q.σ z = z := sub_eq_zero.1 h
    rw [this, this]
  · have key2 : (Q.σ (Q.σ z) - Q.σ z) * (a2 * (Q.σ (Q.σ z) + Q.σ z) + a1) = 0 := by
      linear_combination hg'' - hg'
    have h' : a2 * (Q.σ (Q.σ z) + Q.σ z) + a1 = 0 := by
      have := congrArg Q.σ h
      simpa [map_add, map_mul, s1, s2] using this
    have h3 : a2 * (Q.σ (Q.σ z) - z) = 0 := by linear_combination h' - h
    rcases mul_eq_zero.1 h3 with h4 | h4
    · exfalso
      have ha1 : a1 = 0 := by rw [h4] at h; simpa using h
      have ha0 : a0 = 0 := by rw [h4, ha1] at hg; simpa using hg
      have inj := Q.e.f.injective
      have g0 : g 0 = 0 := inj (by rw [map_zero]; exact ha0)
      have g1 : g 1 = 0 := inj (by rw [map_zero]; exact ha1)
      have g2 : g 2 = 0 := inj (by rw [map_zero]; exact h4)
      fin_cases i <;> simp_all
    · exact sub_eq_zero.1 h4

theorem sig_lt {z : Q.x.K} (h : ‖z‖ < 1) : ‖Q.σ z‖ < 1 := norm_map_lt_one Q.σ.toRingHom Q.cont h

theorem sig_le {z : Q.x.K} (h : ‖z‖ ≤ 1) : ‖Q.σ z‖ ≤ 1 := by
  by_contra h1
  push Not at h1
  have hne : Q.σ z ≠ 0 := fun h0 => by rw [h0, norm_zero] at h1; linarith
  have h2 : ‖(Q.σ z)⁻¹‖ < 1 := by rw [norm_inv]; exact inv_lt_one_of_one_lt₀ h1
  have h3 := sig_lt Q h2
  rw [map_inv₀, sig_sig] at h3
  have hz : z ≠ 0 := fun h0 => hne (by rw [h0, map_zero])
  rw [norm_inv] at h3
  have : 1 < ‖z‖ := by
    have hp : 0 < ‖z‖ := norm_pos_iff.2 hz
    rwa [inv_lt_one₀ hp] at h3
  linarith

theorem norm_embedding_lt_one {b : Q.y.K} (h : ‖b‖ < 1) : ‖Q.e.f b‖ < 1 := norm_map_lt_one Q.e.f Q.e.cont h

theorem norm_le_one_of_norm_embedding_le_one {b : Q.y.K} (h : ‖Q.e.f b‖ ≤ 1) : ‖b‖ ≤ 1 := by
  by_contra h1
  push Not at h1
  have hb : b ≠ 0 := fun h0 => by rw [h0, norm_zero] at h1; linarith
  have h2 : ‖b⁻¹‖ < 1 := by rw [norm_inv]; exact inv_lt_one_of_one_lt₀ h1
  have h3 := norm_embedding_lt_one Q h2
  rw [map_inv₀, norm_inv] at h3
  have hne : Q.e.f b ≠ 0 := (map_ne_zero _).2 hb
  have : 1 < ‖Q.e.f b‖ := by rwa [inv_lt_one₀ (norm_pos_iff.2 hne)] at h3
  linarith

theorem exists_embedding_eq_of_conjugation_fixed {z : Q.x.K} (h : Q.σ z = z) : ∃ b : Q.y.K, Q.e.f b = z := (Q.fix z).1 h

end ArtinGaloisProofs.IntegralLangHilbertNinety
