import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MarkedLineExtensions.LineGroupQuotient.UnramifiedOutsideCusps

namespace AbsoluteGrothendieck.LocalLinesDensityOne.LineGroupQuotient
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.L0 AbsoluteGrothendieck.LocalLinesDensityOne
open scoped IntermediateField
noncomputable section
variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] {E : Type} [Group E] [TopologicalSpace E]
  [IsTopologicalGroup E] {pr : E →* AbsGaloisGroup₂ k} {ι : Kb k →+* Qb p} {N : Subgroup E} {KK : Type} [Field KK]
  [Algebra (Qb p) KK] {ac : Gam pr p ι →* RingAut KK} {t : KK} {m : ℕ} {x : Fin (m + 3) → E}
  {y : Fin (m + 2) → ℚ_[p]}
variable {Ω : Type} [Field Ω] [Algebra KK Ω] [IsAlgClosure KK Ω] [Algebra ℚ_[p] Ω] [Algebra (Qb p) Ω]
  [IsScalarTower ℚ_[p] (Qb p) Ω] [IsScalarTower (Qb p) KK Ω] [Algebra (RatFunc ℚ_[p]) Ω]
  [IsScalarTower ℚ_[p] (RatFunc ℚ_[p]) Ω]
variable [CompactSpace E] [N.Normal] (hT : IsGaloisFieldOverLine pr x p ι N ac t y) (hc : Continuous pr)
  (hs : Function.Surjective (prG pr p ι)) (hX : algebraMap (RatFunc ℚ_[p]) Ω RatFunc.X = algebraMap KK Ω t)

theorem eigenforms_on_closure_of_eigenforms (hN : N ≤ pr.ker) (ε : ℕ+ → Kb k) (M : ℕ+) (hK : KilledByCharacters pr N M) (hF : HasRegularEigenforms pr ε x p ι ac t M) :
    Frm pr ε x ℚ_[p] ((algebraMap (Qb p) Ω).comp ι) N (lineGroupToQuotient hT hc hs hX) M := by
  intro l hl
  obtain ⟨g0, hg0, hA, hI, hE⟩ := hF l hl
  refine ⟨algebraMap KK Ω g0, (map_ne_zero _).2 hg0, ⟨fun O a ha ↦ ?_, fun O hO ↦ ?_⟩, fun γ hγ e he ↦ ?_⟩
  · obtain ⟨a0, rfl⟩ := exists_algebraMap_eq_of_isAlgebraic_padic ha.1
    have h := hA (O.comap (algebraMap KK Ω)) a0 (cn_comap_of_padic_mem ha.2.1) (by
      rw [mem_nonunits_comap_iff₂, map_sub, ← IsScalarTower.algebraMap_apply, ← hX]; exact ha.2.2)
    rw [mem_nonunits_comap_iff₂, map_mul, map_sub, ← IsScalarTower.algebraMap_apply, ← hX] at h
    exact h
  · have h := hI (O.comap (algebraMap KK Ω)) (cn_comap_of_padic_mem hO.1) (by
      rw [ValuationSubring.mem_comap, ← hX]; exact hO.2)
    rw [mem_nonunits_comap_iff₂, map_mul, ← hX] at h
    exact h
  · have h2 := lineAutGroupElement_snd_eq_one hT hc hs hX hγ
    have h3 := hE (lineAutGroupElement hT hc hs hX γ) h2
    have he' : (((lineAutGroupElement hT hc hs hX γ : Gam pr p ι) : E × padicAbsGaloisGroup p).1 : E ⧸ N) = e := he
    have hn := QuotientGroup.eq.1 he'
    have hle : l e = l ((lineAutGroupElement hT hc hs hX γ : Gam pr p ι) : E × padicAbsGaloisGroup p).1 := by
      have h4 := hl.1.2 _ ((MonoidHom.mem_ker).2 (pr_fst_eq_one_of_snd_eq_one h2)) _ (hN hn)
      rw [mul_inv_cancel_left, hK l hl.1 _ hn, add_zero] at h4
      exact h4
    rw [lineAutGroupElement_spec hT hc hs hX γ, hle, RingHom.comp_apply, IsScalarTower.algebraMap_apply (Qb p) KK Ω,
      ← map_pow, ← map_mul, h3]

end
end AbsoluteGrothendieck.LocalLinesDensityOne.LineGroupQuotient
