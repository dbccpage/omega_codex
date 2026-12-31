import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.TwistedTowers.PlacesAndDivisors

noncomputable section

namespace PadicSections.G.DivisorClassMap

open PadicSections.B PadicSections.G.DivisorTransportEquiv

variable {k F F' : Type} [Field k] [Field F] [Field F'] [Algebra k F] [Algebra k F']
variable (e : F ≃+* F') (σ : k ≃+* k) (he : ∀ c, e (algebraMap k F c) = algebraMap k F' (σ c))

def dmH : HDiv k F →+ HDiv k F' where
  toFun := dm e σ he
  map_zero' := by ext W; simp [divisorMap_apply]
  map_add' D D' := by ext W; simp [divisorMap_apply]

theorem divisorMapHom_apply (D : HDiv k F) : dmH e σ he D = dm e σ he D := rfl

theorem divisorMap_nsmul (n : ℕ) (D : HDiv k F) : dm e σ he (n • D) = n • dm e σ he D := by
  rw [← divisorMapHom_apply, map_nsmul]; rfl

theorem map_principal_eq_principal : (Prin k F).map (dmH e σ he) = Prin k F' := by
  ext D'
  simp only [AddSubgroup.mem_map]
  constructor
  · rintro ⟨D, ⟨f, hf, hD⟩, rfl⟩
    exact ⟨e f, by simpa using hf, (divOf_iff e σ he f D).1 hD⟩
  · rintro ⟨f', hf', hD'⟩
    refine ⟨Finsupp.equivMapDomain (hq e σ he).symm D', ⟨e.symm f', by simpa using hf', ?_⟩, ?_⟩
    · rw [divOf_iff e σ he]
      have : dm e σ he (Finsupp.equivMapDomain (hq e σ he).symm D') = D' := by
        ext W; simp [divisorMap_apply, Finsupp.equivMapDomain_apply]
      rw [this]; simpa using hD'
    · ext W; simp [divisorMapHom_apply, divisorMap_apply, Finsupp.equivMapDomain_apply]

def pm : Pic k F →+ Pic k F' :=
  QuotientAddGroup.map _ _ (dmH e σ he) (by
    rw [← AddSubgroup.map_le_iff_le_comap, map_principal_eq_principal])

theorem picardMap_mk (D : HDiv k F) :
    pm e σ he (QuotientAddGroup.mk D) = QuotientAddGroup.mk (dm e σ he D) := rfl

theorem divOf_nsmul (f : F) (D : HDiv k F) (m : ℕ) (h : IsDivOf k F f D) :
    IsDivOf k F (f ^ m) (m • D) := by
  intro V t ht
  rw [map_pow, h V t ht, Finsupp.smul_apply, nsmul_eq_mul, ← zpow_natCast, ← zpow_mul, mul_comm]

end PadicSections.G.DivisorClassMap
