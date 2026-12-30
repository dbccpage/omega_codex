import Gln.AutomorphicForms.GeneralLinear.NumberFields.ClassFieldTheory.WeilForms.Steps
open NumberField Filter RamanujanSelberg Matrix
open GaussianFoundations.Motives (Qbar GalQ)
open GaussianFoundations.Ideles (primeClass atFin)
open scoped Classical
noncomputable section
namespace GeneralLinearForms.WeilForms
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Local GeneralLinearForms.Twisted
open GeneralLinearForms.Cuspidal (IsCuspidalSystem Extra)
namespace Hecke

theorem sep_comm {Z : Type} [CommGroup Z] [TopologicalSpace Z] [IsTopologicalGroup Z] [T2Space Z] (π : Z →* Multiplicative ℝ) (hp : IsProperMap π) (hs : Function.Surjective π)
    {g : Z} (hg : g ≠ 1) : ∃ χ : Z →* Circle, Continuous χ ∧ χ g ≠ 1 := by
  by_cases h : π g = 1
  · exact GaussianFoundations.Galois.exists_char_of_ker π hp hs h hg
  · have h0 : (π g).toAdd ≠ 0 := fun e => h (by simpa using e)
    refine ⟨⟨⟨fun z => Circle.exp (Real.pi / (π g).toAdd * (π z).toAdd), by simp⟩, fun a b => by simp [mul_add, Circle.exp_add]⟩, ?_, ?_⟩
    · exact Circle.exp.continuous.comp (continuous_const.mul (continuous_toAdd.comp hp.continuous))
    · intro e
      have : Circle.exp Real.pi = 1 := by simpa [div_mul_cancel₀ _ h0] using e
      have := congrArg (fun z : Circle => (z : ℂ)) this
      simp [Complex.exp_pi_mul_I] at this
      norm_num at this

theorem sep (Γ : Type) [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] [T2Space Γ] (π : Γ →* Multiplicative ℝ) (B : Subgroup Γ) (hp : IsProperMap π) (hs : Function.Surjective π)
    (hc : IsClosed (B : Set Γ)) (hB : commutator Γ ≤ B) (g : Γ) (hg : g ∉ B) : ∃ χ : Γ →ₜ* Circle, χ g ≠ 1 ∧ ∀ b ∈ B, χ b = 1 := by
  have cm : ∀ a b : Γ, a * b * a⁻¹ * b⁻¹ ∈ B := fun a b => hB (Subgroup.commutator_mem_commutator (Subgroup.mem_top a) (Subgroup.mem_top b))
  have : B.Normal := ⟨fun n hn a => by simpa using B.mul_mem (cm a n) hn⟩
  let _ : CommGroup (Γ ⧸ B) := { (inferInstance : Group (Γ ⧸ B)) with
    mul_comm := fun a b => by
      obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective a
      obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective b
      rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, QuotientGroup.eq]
      simpa [mul_assoc] using cm b⁻¹ a⁻¹ }
  have : IsClosed (B : Set Γ) := hc
  have g1 : (g : Γ ⧸ B) ≠ 1 := fun e => hg ((QuotientGroup.eq_one_iff g).1 e)
  suffices ∃ χ : Γ ⧸ B →* Circle, Continuous χ ∧ χ g ≠ 1 by
    obtain ⟨χ, c, h⟩ := this
    exact ⟨⟨χ.comp (QuotientGroup.mk' B), c.comp QuotientGroup.continuous_mk⟩, h, fun b hb => by
      show χ (b : Γ ⧸ B) = 1
      rw [(QuotientGroup.eq_one_iff b).2 hb, map_one]⟩
  by_cases h : B ≤ π.ker
  · refine sep_comm (QuotientGroup.lift B π h) ?_ (fun t => ?_) g1
    · exact isProperMap_of_comp_of_surj (f := ((↑) : Γ → Γ ⧸ B)) QuotientGroup.continuous_mk
        ((QuotientGroup.isQuotientMap_mk B).continuous_iff.2 hp.continuous) hp QuotientGroup.mk_surjective
    · obtain ⟨a, rfl⟩ := hs t
      exact ⟨a, rfl⟩
  · obtain ⟨b, hb, h0⟩ : ∃ b ∈ B, 0 < (π b).toAdd := by
      obtain ⟨b, hb, h1⟩ := SetLike.not_le_iff_exists.1 h
      have h0 : (π b).toAdd ≠ 0 := fun e => h1 (by simpa [MonoidHom.mem_ker] using e)
      rcases h0.lt_or_gt with h0 | h0
      · exact ⟨b⁻¹, B.inv_mem hb, by simpa using h0⟩
      · exact ⟨b, hb, h0⟩
    have hK : IsCompact (π ⁻¹' (Multiplicative.ofAdd '' Set.Icc 0 (π b).toAdd)) := hp.isCompact_preimage (isCompact_Icc.image continuous_ofAdd)
    have : CompactSpace (Γ ⧸ B) := ⟨by
      convert hK.image (QuotientGroup.continuous_mk (N := B))
      refine (Set.eq_univ_of_forall fun a => ?_).symm
      obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective a
      refine ⟨a * b ^ (-toIcoDiv h0 0 (π a).toAdd), ⟨toIcoMod h0 0 (π a).toAdd, ?_, ?_⟩, ?_⟩
      · have := toIcoMod_mem_Ico h0 0 (π a).toAdd
        rw [zero_add] at this
        exact Set.Ico_subset_Icc_self this
      · apply Multiplicative.toAdd.injective
        simp [toIcoMod, sub_eq_add_neg]
      · rw [QuotientGroup.eq]
        simpa using B.zpow_mem hb _⟩
    obtain ⟨χ, c, h⟩ := GaussianFoundations.Galois.exists_char_of_ker (MonoidHom.snd (Γ ⧸ B) (Multiplicative ℝ)) isProperMap_snd_of_compactSpace Prod.snd_surjective
      (a := ((g : Γ ⧸ B), 1)) rfl (fun e => g1 (congrArg Prod.fst e))
    exact ⟨χ.comp (MonoidHom.inl _ _), c.comp (continuous_id.prodMk continuous_const), h⟩

end Hecke
end GeneralLinearForms.WeilForms
