import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SurfaceQuotient.TorsionFree.FamilyExtension
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SurfaceQuotient.TorsionFree.CompatibleHoms
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SurfaceQuotient.Assembly.SecondCohomology

namespace AbsoluteGrothendieck.SurfaceGroupFreeCover
open AbsoluteGrothendieck.SecondMomentDistributions
noncomputable section
variable (p : ℕ) [Fact p.Prime]

section
variable {G : Type} [Group G] [TopologicalSpace G] {M : Type} [AddCommGroup M] [TopologicalSpace M]

theorem hom_conj_eq_of_mem {V : Subgroup G} {χ : G → M} (h : IsContinuousHomOn V χ) {u g : G} (hu : u ∈ V) (hg : g ∈ V) :
    χ (u * g * u⁻¹) = χ g := by
  rw [h.2 _ (V.mul_mem hu hg) _ (V.inv_mem hu), h.2 _ hu _ hg, isContinuousHomOn_map_inv h hu]
  abel
end

theorem torsion_free_classes : FixedClassFamilyModPNonzero p := by
  intro Φ _ _ _ _ _ _ R U x lam hP hF hT hx hxk hlam hfix h0
  have hRn : R.Normal := hT.1
  have hUn : ∀ i, (U i).Normal := fun i => (hT.2.2.2.1 i).1
  have hUo : ∀ i, IsOpen (U i : Set Φ) := fun i => (hT.2.2.2.1 i).2.1
  have hRU : ∀ i, R ≤ U i := fun i => (hT.2.2.2.1 i).2.2.2
  have hFr : ∀ i, ∃ (n : ℕ) (a : Fin n → U i), FreeSys p (U i) n a :=
    fun i => AbsoluteGrothendieck.OpenSubgroupsFreeSurfaceProP.Final.schreierFreeProP_holds p Φ hP hF (U i) (hUo i)
  have hfin : ∀ i, Finite (U i ⧸ (U (i + 1)).subgroupOf (U i)) := fun i => finite_quotient_subgroupOf_of_isOpen (U i) (U (i + 1)) (hUo (i + 1))
  obtain ⟨e, ch, hch, hmax⟩ := exists_maximal_power_compatible_homs p R U x lam hT hx hFr hxk hlam h0
  set bZ : ℕ → Φ → ℤ_[p] := fun i r => padicIntDivPrimePow p e (lam i r - ch i r) with hbZdef
  have hbZ : ∀ i, ∀ r ∈ R, (p : ℤ_[p]) ^ e * bZ i r = lam i r - ch i r :=
    fun i r hr => prime_pow_mul_divPrimePow p ((hch i).2.1 r hr)
  have hne := padicInt_prime_pow_ne_zero p e
  have hbZc : ∀ i, ContinuousOn (bZ i) R := fun i =>
    continuousOn_divPrimePow p (((hlam.1 i).1.1).sub ((hch i).1.1.mono (hRU i))) fun r hr => (hch i).2.1 r hr
  have hbZa : ∀ i, ∀ r ∈ R, ∀ r' ∈ R, bZ i (r * r') = bZ i r + bZ i r' := by
    intro i r hr r' hr'
    apply mul_left_cancel₀ hne
    rw [mul_add, hbZ i _ (R.mul_mem hr hr'), hbZ i r hr, hbZ i r' hr', (hlam.1 i).1.2 r hr r' hr',
      (hch i).1.2 r (hRU i hr) r' (hRU i hr')]
    abel
  have hbZi : ∀ i, ∀ u ∈ U i, ∀ r ∈ R, bZ i (u * r * u⁻¹) = bZ i r := by
    intro i u hu r hr
    apply mul_left_cancel₀ hne
    rw [hbZ i _ (hRn.conj_mem r hr u), hbZ i r hr, (hlam.1 i).2 u hu r hr,
      hom_conj_eq_of_mem (hch i).1 hu (hRU i hr)]
  have hbZf : ∀ i, ∀ r ∈ R, bZ i r = cor (U i) (U (i + 1)) (bZ (i + 1)) r := by
    intro i r hr
    apply mul_left_cancel₀ hne
    rw [hbZ i r hr, hlam.2 i r hr, (hch i).2.2 r hr, ← corestriction_sub]
    have hcm := corestriction_map (U i) (U (i + 1)) (AddMonoidHom.mulLeft ((p : ℤ_[p]) ^ e)) (bZ (i + 1)) r
    simp only [AddMonoidHom.coe_mulLeft] at hcm
    rw [← hcm]
    apply corestriction_congr
    intro v hv
    have hm : v⁻¹ * r * v ∈ R := by simpa using hRn.conj_mem r hr v⁻¹
    exact (hbZ (i + 1) _ hm).symm
  have hbZF : Fam R U bZ := ⟨fun i => ⟨⟨hbZc i, hbZa i⟩, hbZi i⟩, hbZf⟩
  set b : ℕ → Φ → ZMod p := fun i r => PadicInt.toZMod (bZ i r) with hbdef
  have hzc := continuous_padicInt_toZMod p
  refine ⟨b, ⟨fun i => ⟨⟨hzc.comp_continuousOn (hbZc i), fun r hr r' hr' => by
      simp only [hbdef, hbZa i r hr r' hr', map_add]⟩, fun u hu r hr => by
      simp only [hbdef, hbZi i u hu r hr]⟩, fun i r hr => by
      simp only [hbdef]
      rw [hbZf i r hr]
      exact (corestriction_map (U i) (U (i + 1)) (PadicInt.toZMod (p := p)).toAddMonoidHom (bZ (i + 1)) r).symm⟩,
    ?_, ?_⟩
  · intro i y
    set d : ℕ → Φ → ℤ_[p] := fun j r => bZ j (y * r * y⁻¹) - bZ j r with hddef
    have hcy : ∀ r ∈ R, y * r * y⁻¹ ∈ R := fun r hr => hRn.conj_mem r hr y
    have hdF : Fam R U d := by
      refine ⟨fun j => ⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
      · exact ((hbZc j).comp (by fun_prop : Continuous fun r : Φ => y * r * y⁻¹).continuousOn
          hcy).sub (hbZc j)
      · intro r hr r' hr'
        have e1 : y * (r * r') * y⁻¹ = (y * r * y⁻¹) * (y * r' * y⁻¹) := by group
        simp only [hddef]
        rw [e1, hbZa j _ (hcy r hr) _ (hcy r' hr'), hbZa j r hr r' hr']
        abel
      · intro u hu r hr
        have e1 : y * (u * r * u⁻¹) * y⁻¹ = (y * u * y⁻¹) * (y * r * y⁻¹) * (y * u * y⁻¹)⁻¹ := by
          group
        simp only [hddef]
        rw [e1, hbZi j _ ((hUn j).conj_mem u hu y) _ (hcy r hr), hbZi j u hu r hr]
      · intro j r hr
        haveI := hfin j
        simp only [hddef]
        rw [corestriction_sub, corestriction_conj R (U j) (U (j + 1)) (hbZi (j + 1)) y hr,
          ← hbZf j _ (hcy r hr), ← hbZf j r hr]
    have hdE : ∀ j, Ext R (U j) fun r => (p : ℤ_[p]) ^ e * d j r := by
      intro j
      obtain ⟨ψ, hψ, hψe⟩ := hfix j y
      have hcj : ContinuousOn (fun u => ch j (y * u * y⁻¹)) (U j) :=
        (hch j).1.1.comp (by fun_prop : Continuous fun r : Φ => y * r * y⁻¹).continuousOn
          fun u hu => (hUn j).conj_mem u hu y
      refine ⟨fun u => ψ u - (ch j (y * u * y⁻¹) - ch j u), ⟨hψ.1.sub (hcj.sub (hch j).1.1), ?_⟩, ?_⟩
      · intro u hu u' hu'
        have e1 : y * (u * u') * y⁻¹ = (y * u * y⁻¹) * (y * u' * y⁻¹) := by group
        beta_reduce
        rw [hψ.2 u hu u' hu', e1, (hch j).1.2 _ ((hUn j).conj_mem u hu y) _ ((hUn j).conj_mem u' hu' y),
          (hch j).1.2 u hu u' hu']
        abel
      · intro r hr
        simp only [hddef]
        rw [hψe r hr, mul_sub, hbZ j _ (hcy r hr), hbZ j r hr]
        ring
    obtain ⟨η, hη, hηe⟩ := family_extends_of_prime_pow_mul_extends p R U hP hF hT e d hdF hdE i
    refine ⟨fun u => PadicInt.toZMod (η u), ⟨hzc.comp_continuousOn hη.1, fun u hu u' hu' => by
      simp only [hη.2 u hu u' hu', map_add]⟩, fun r hr => ?_⟩
    simp only [hηe r hr, hddef, hbdef, map_sub]
  · by_contra hne'
    push_neg at hne'
    apply hmax
    intro j
    obtain ⟨η, hη, hηe⟩ := hne' j
    obtain ⟨n, g, hg⟩ := hFr j
    obtain ⟨l, hl, hle⟩ := exists_padicInt_lift_hom_of_freeSys p (U j) (hUo j) hg η hη
    refine ⟨fun u => ch j u + (p : ℤ_[p]) ^ e * l u, ⟨(hch j).1.1.add (continuousOn_const.mul hl.1),
      fun u hu u' hu' => by
      beta_reduce
      rw [(hch j).1.2 u hu u' hu', hl.2 u hu u' hu']; ring⟩, fun r hr => ?_⟩
    have h1 : PadicInt.toZMod (bZ j r - l r) = 0 := by
      rw [map_sub, hle r (hRU j hr), hηe r hr]
      simp [hbdef]
    obtain ⟨w, hw⟩ := exists_eq_prime_mul_of_toZMod_eq_zero p h1
    refine ⟨w, ?_⟩
    have h2 := hbZ j r hr
    calc lam j r - (ch j r + (p : ℤ_[p]) ^ e * l r) = (p : ℤ_[p]) ^ e * (bZ j r - l r) := by
          rw [mul_sub, h2]; ring
      _ = _ := by rw [hw]; ring

end
end AbsoluteGrothendieck.SurfaceGroupFreeCover
