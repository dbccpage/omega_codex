import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.SUnits.Defs
import Gln.AnabelianGeometry.Foundations.WildCovers.ZeroDivisorDegree.ExistenceOfZero
import Gln.AnabelianGeometry.Foundations.Curves.PicardGroup.Main
import Gln.AnabelianGeometry.Foundations.Curves.SClassGroup.Finite

noncomputable section

namespace PadicSections
namespace G
namespace KummerReductionSourceData

open HE B

theorem picardSClassGroupExponent_proof : PicardSClassGroupExponent := by
  classical
  intro ka K' _ _ _ _ hF S hSf hSPl
  obtain ⟨x, hx, -⟩ := hF.2.1
  obtain ⟨Q0, -⟩ := PadicSections.Y.exists_zero_of_transcendental₂ (K := ka) hx
  refine ⟨S ∪ {Q0.1}, Set.subset_union_left, hSf.union (Set.finite_singleton _), ?_, ?_⟩
  · intro v hv
    rcases hv with hv | hv
    · exact hSPl hv
    · rw [Set.mem_singleton_iff] at hv; subst hv; exact ⟨Q0.2.2, Q0.2.1⟩
  have := finite_sClassGroup hF (S ∪ {Q0.1}) Q0 (Or.inr rfl)
  have hm : 1 ≤ Nat.card (HDiv ka K' ⧸ (Prin ka K' ⊔ DivisorsSupportedOn (ka := ka) (S ∪ {Q0.1}))) :=
    Nat.card_pos
  refine ⟨_, hm, ?_⟩
  intro k hk b hb0 hb
  set m := Nat.card (HDiv ka K' ⧸ (Prin ka K' ⊔ DivisorsSupportedOn (ka := ka) (S ∪ {Q0.1})))
  obtain ⟨Db, hDb⟩ := PadicSections.H.exists_divisor_of_ne_zero ka K' hF b hb0
  have hdvd : ∀ V : HPlace ka K', V.1 ∉ S ∪ {Q0.1} → ((m * k : ℕ) : ℤ) ∣ Db V := by
    intro V hV
    obtain ⟨t, ht0, htv⟩ := hb V.1 ⟨V.2.2, V.2.1⟩ hV
    obtain ⟨Dt, hDt⟩ := PadicSections.H.exists_divisor_of_ne_zero ka K' hF t ht0
    obtain ⟨π, hπ⟩ := exists_isUnif_of_isFunField₃ hF V
    have e : V.1.valuation π ^ Db V = V.1.valuation π ^ (Dt V * ((m * k : ℕ) : ℤ)) := by
      rw [← hDb V π hπ, htv, hDt V π hπ, zpow_mul, zpow_natCast]
    have := ValueGroupZpowInjective.zpow_inj_of_ne_zero_of_lt_one (Voc_unif_ne_zero V hπ) hπ.1 e
    exact ⟨Dt V, by rw [this]; ring⟩
  let D : HDiv ka K' := Finsupp.mapRange (fun n => n / ((m * k : ℕ) : ℤ)) (by simp)
    (Db.filter (fun V => V.1 ∉ S ∪ {Q0.1}))
  have hD : ∀ V : HPlace ka K', V.1 ∉ S ∪ {Q0.1} → Db V = ((m * k : ℕ) : ℤ) * D V := by
    intro V hV
    simp only [D, Finsupp.mapRange_apply, Finsupp.filter_apply, if_pos hV]
    exact (Int.mul_ediv_cancel' (hdvd V hV)).symm
  have hmD : m • D ∈ Prin ka K' ⊔ DivisorsSupportedOn (ka := ka) (S ∪ {Q0.1}) := by
    have h := card_nsmul_eq_zero'
      (G := HDiv ka K' ⧸ (Prin ka K' ⊔ DivisorsSupportedOn (ka := ka) (S ∪ {Q0.1})))
      (x := QuotientAddGroup.mk D)
    rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff] at h
    exact h
  obtain ⟨y, hy, z, hz, hyz⟩ := AddSubgroup.mem_sup.1 hmD
  obtain ⟨g0, hg0, hyd⟩ := hy
  refine ⟨b / g0 ^ k, g0, ⟨div_ne_zero hb0 (pow_ne_zero _ hg0), ?_⟩, hg0,
    (div_mul_cancel₀ b (pow_ne_zero _ hg0)).symm⟩
  intro v hv hvS
  let V : HPlace ka K' := ⟨v, hv.2, hv.1⟩
  obtain ⟨π, hπ⟩ := exists_isUnif_of_isFunField₃ hF V
  have hπ0 := Voc_unif_ne_zero V hπ
  have hzV : z V = 0 := hz V hvS
  have hyV : y V = m * D V := by
    have := congrArg (fun E : HDiv ka K' => E V) hyz
    simp only [Finsupp.add_apply, Finsupp.smul_apply, hzV, add_zero, nsmul_eq_mul] at this
    exact this
  have hbV := hDb V π hπ
  have hgV := hyd V π hπ
  show V.1.valuation (b / g0 ^ k) = 1
  rw [map_div₀, map_pow, hbV, hgV, hyV, hD V hvS,
    div_eq_one_iff_eq (pow_ne_zero _ (zpow_ne_zero _ hπ0)), ← zpow_natCast, ← zpow_mul]
  congr 1; push_cast; ring

end KummerReductionSourceData
end G
end PadicSections
