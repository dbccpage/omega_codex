import Gln.AutomorphicForms.GeneralLinear.CharacterExtension.Statement

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.IdeleClassCharacterExtension₂
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.Rx

theorem existsT (u : ℝ) : ∃ T : ℝ, 0 < T ∧ Complex.exp (-(u * T) * Complex.I) = 1 := by
  rcases lt_trichotomy u 0 with h | h | h
  · have hu : (u : ℂ) ≠ 0 := by exact_mod_cast h.ne
    refine ⟨-(2 * Real.pi) / u, div_pos_iff.2 (Or.inr ⟨by linarith [Real.pi_pos], h⟩), ?_⟩
    have e : (u : ℂ) * ((-(2 * Real.pi) / u : ℝ) : ℂ) = -(2 * Real.pi) := by
      push_cast; field_simp
    rw [e]; simp [Complex.exp_two_pi_mul_I]
  · exact ⟨1, one_pos, by simp [h]⟩
  · have hu : (u : ℂ) ≠ 0 := by exact_mod_cast h.ne'
    refine ⟨2 * Real.pi / u, div_pos (by linarith [Real.pi_pos]) h, ?_⟩
    have e : (u : ℂ) * ((2 * Real.pi / u : ℝ) : ℂ) = 2 * Real.pi := by
      push_cast; field_simp
    rw [e, neg_mul, Complex.exp_neg, Complex.exp_two_pi_mul_I, inv_one]

theorem main : AdelicAnalysis.AdelesLocallyCompact → AdelicAnalysis.AllIdeleLogNormProperties → AdelicAnalysis.St_char → RankinSelbergIntegrals.ExtensionEmbeddingPropertiesHold → CompactGroupCharacterExtension → LatticeClosedCocompact → St_inj → IdeleCharacterExtension₂ := by
  intro _ _ hch _ hcx hcq hinj k k' _ _ _ _ _ X χ hχ
  obtain ⟨u, hu⟩ := (hch k).2 χ hχ
  obtain ⟨T, hT, hTe⟩ := existsT u
  have hχT : χ (zr k T) = 1 := by rw [hu]; exact hTe
  have hd : 0 < Module.finrank k k' := Module.finrank_pos
  obtain ⟨T', hT'⟩ : ∃ T' : ℝ, T' = (Module.finrank k k' : ℝ) * T := ⟨_, rfl⟩
  have hT'0 : 0 < T' := by rw [hT']; exact mul_pos (Nat.cast_pos.2 hd) hT
  obtain ⟨hcl, hcpt⟩ := hcq k T hT
  obtain ⟨hcl', hcpt'⟩ := hcq k' T' hT'0
  obtain ⟨hi1, hi2⟩ := hinj k k' X
  have hi2' : X.ιu (zr k T) = zr k' T' := by rw [hi2 T, hT']
  have hιu : Continuous X.ιu := Continuous.units_map _ X.cont
  have : IsClosed (lat k' T' : Set (Ad k')ˣ) := hcl'
  have hle : lat k T ≤ (lat k' T').comap X.ιu := by
    refine sup_le ?_ ?_
    · rintro _ ⟨x, rfl⟩
      show X.ιu _ ∈ lat k' T'
      have e : X.ιu (Units.map (algebraMap k (Ad k)).toMonoidHom x) =
          Units.map (algebraMap k' (Ad k')).toMonoidHom (Units.map (algebraMap k k').toMonoidHom x) := by
        ext; simp [Ext.ιu, X.alg]
      rw [e]; exact Subgroup.mem_sup_left ⟨_, rfl⟩
    · rw [Subgroup.zpowers_le]
      show X.ιu (zr k T) ∈ lat k' T'
      rw [hi2']; exact Subgroup.mem_sup_right (Subgroup.mem_zpowers _)
  let F := QuotientGroup.map (lat k T) (lat k' T') X.ιu hle
  have hFc : Continuous F :=
    (QuotientGroup.isQuotientMap_mk _).continuous_iff.2 (continuous_quotient_mk'.comp hιu)
  have hFi : Function.Injective F := by
    rw [injective_iff_map_eq_one]
    intro y hy
    obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective y
    simp only [F, QuotientGroup.map_mk] at hy
    rw [QuotientGroup.eq_one_iff]
    have ha : X.ιu a ∈ lat k' T' := (QuotientGroup.eq_one_iff _).1 hy
    obtain ⟨r, hr, z, hz, hrz⟩ := Subgroup.mem_sup.1 ha
    obtain ⟨ξ', rfl⟩ := hr
    obtain ⟨m, rfl⟩ := Subgroup.mem_zpowers_iff.1 hz
    obtain ⟨b, hb⟩ : ∃ b, b = a * (zr k T ^ m)⁻¹ := ⟨_, rfl⟩
    have hbι : X.ιu b = Units.map (algebraMap k' (Ad k')).toMonoidHom ξ' := by
      rw [hb, map_mul, map_inv, map_zpow, hi2', ← hrz, mul_inv_cancel_right]
    obtain ⟨ξ, hξ⟩ := hi1 b.val ξ'.val (by
      have := congrArg Units.val hbι
      simpa [Ext.ιu] using this)
    have hξ0 : ξ ≠ 0 := by
      have : Nontrivial (Ad k) := (NumberField.AdeleRing.algebraMap_injective (𝓞 k) k).nontrivial
      rintro rfl; rw [map_zero] at hξ; exact b.ne_zero hξ.symm
    have hbm : b ∈ lat k T := Subgroup.mem_sup_left ⟨Units.mk0 ξ hξ0, Units.ext (by simpa using hξ)⟩
    have hab : a = b * zr k T ^ m := by rw [hb, inv_mul_cancel_right]
    rw [hab]
    exact (lat k T).mul_mem hbm (Subgroup.mem_sup_right (Subgroup.zpow_mem _ (Subgroup.mem_zpowers _) m))
  have hχl : lat k T ≤ χ.ker := by
    refine sup_le ?_ ?_
    · rintro _ ⟨x, rfl⟩; exact MonoidHom.mem_ker.2 (hχ.triv x)
    · rw [Subgroup.zpowers_le]; exact MonoidHom.mem_ker.2 hχT
  let χ' : (Ad k)ˣ ⧸ lat k T →* ℂ := QuotientGroup.lift (lat k T) χ hχl
  have hχ'c : Continuous χ' := (QuotientGroup.isQuotientMap_mk _).continuous_iff.2 hχ.cont
  have hχ'a : ∀ x, ‖χ' x‖ = 1 := by
    intro x; obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective x; exact hχ.abs a
  obtain ⟨μ', hμc, hμa, hμ⟩ := hcx _ _ F χ' hFc hFi hχ'c hχ'a
  refine ⟨μ'.comp (QuotientGroup.mk' (lat k' T')), ⟨hμc.comp continuous_quotient_mk', fun z => hμa _, fun x => ?_⟩, ?_⟩
  · show μ' (QuotientGroup.mk _) = 1
    have hm : Units.map (algebraMap k' (Ad k')).toMonoidHom x ∈ lat k' T' := Subgroup.mem_sup_left ⟨x, rfl⟩
    rw [(QuotientGroup.eq_one_iff _).2 hm, map_one]
  · ext a
    have := DFunLike.congr_fun hμ (QuotientGroup.mk a)
    simpa [F, χ'] using this

end GeneralLinearForms.Proofs₂.IdeleClassCharacterExtension₂
