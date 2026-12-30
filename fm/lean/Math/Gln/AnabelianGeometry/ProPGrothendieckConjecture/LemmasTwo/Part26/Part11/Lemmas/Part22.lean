import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part11.Reduction.Part01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part11.Basic
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part05.Lemmas.Part08
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.ProSigmaSurfaceGroups.LevelProPQuotients

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.K
open ProPGrothendieck.MeasureValuedCocycles (Pf)
attribute [local instance] normal_sInf_pcS
variable {p : ℕ} [Fact p.Prime] {P : Type} [Group P] [TopologicalSpace P] [Pf P]
theorem mem_proP_kernel_openSubgroup (O : OpenSubgroup P) (h : sInf (pcS p P) ≤ O.toSubgroup) (x : O) (hx : x.1 ∈ sInf (pcS p P)) : x ∈ sInf (pcS p O) := by
  refine Subgroup.mem_sInf.2 fun W hW => ?_
  obtain ⟨U, hU, UO⟩ := exists_pPower_index_subgroup_subset_of_isOpen (p := p) O.isOpen (SetLike.coe_subset_coe.2 h)
  have := hU.1
  let ι : U →* O := Subgroup.inclusion (SetLike.coe_subset_coe.1 UO)
  have ιc : Continuous ι := (continuous_subtype_val.subtype_mk _ : Continuous fun u : U => (⟨u.1, UO u.2⟩ : O))
  have : CompactSpace U := isCompact_iff_compactSpace.1 (Subgroup.isClosed_of_isOpen U hU.2.1).isCompact
  have := hW.1
  have hW₁ : W.comap ι ∈ pcS p U := pPower_index_of_forall_pow_prime_pow_mem inferInstance (hW.2.1.preimage ιc) fun y => (exists_pow_prime_pow_mem_of_pPower_index hW (ι y)).imp fun k hk => by
    rw [Subgroup.mem_comap, map_pow]
    exact hk
  obtain ⟨e, he⟩ := hW₁.2.2
  have := hW₁.1
  obtain ⟨C, cn, co, cW, cq⟩ := ProSigmaSurfaceGroups.exists_open_normal_core_prime_dvd_index (Fact.out : p.Prime) U hU.2.1 (W.comap ι) hW₁.2.1 he
  have : Finite (P ⧸ C) := Subgroup.quotient_finite_of_isOpen C co
  have hC : C ∈ pcS p P := ⟨cn, co, _, Nat.eq_prime_pow_of_unique_prime_dvd Subgroup.finiteIndex_of_finite_quotient.index_ne_zero fun {q} hq hd => by
    rcases cq q hq hd with r | r
    · exact r
    · obtain ⟨a, ha⟩ := hU.2.2
      rw [ha] at r
      exact (Nat.prime_dvd_prime_iff_eq hq Fact.out).1 (hq.dvd_of_dvd_pow r)⟩
  obtain ⟨y, hy, e⟩ := cW (Subgroup.mem_sInf.1 hx C hC)
  have : ι y = x := Subtype.ext e
  exact this ▸ hy
theorem apply_eq_zero_of_mem_proP_kernel (O : OpenSubgroup P) (h : sInf (pcS p P) ≤ O.toSubgroup) {S : Set O} {l : O → ℂ_[p]} (hl : l ∈ AbsoluteGenusZero.PadicComplexHoms p S) (x : O) (hx : x.1 ∈ sInf (pcS p P)) : l x = 0 := by
  have : CompactSpace O := isCompact_iff_compactSpace.1 O.isClosed.isCompact
  have : IsTopologicalGroup O := inferInstanceAs (IsTopologicalGroup O.toSubgroup)
  exact cocycle_eq_zero_on_sInf_pcS (θ := 1) (IsLocallyConstant.const 1) (fun _ _ => rfl) hl.1 (fun u v => by rw [hl.2.1, MonoidHom.one_apply, one_mul]) x (mem_proP_kernel_openSubgroup O h x hx)
omit [Fact p.Prime] [Pf P] in
theorem mulAut_apply_mem_sInf_pcS (s : MulAut P) (c : Continuous s) {x : P} (hx : x ∈ sInf (pcS p P)) : s x ∈ sInf (pcS p P) :=
  Subgroup.mem_sInf.2 fun U hU => by
    have := hU.1
    obtain ⟨e, he⟩ := hU.2.2
    exact Subgroup.mem_sInf.1 hx (U.comap s.toMonoidHom) ⟨inferInstance, hU.2.1.preimage c, e, by rw [Subgroup.index_comap_of_surjective _ s.surjective, he]⟩
omit [Fact p.Prime] [Pf P] in
theorem proP_quotient_universal : AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.Up p ⊤ ((QuotientGroup.mk' (sInf (pcS p P))).comp (Subgroup.subtype ⊤)) := by
  refine ⟨continuous_quot_mk.comp continuous_subtype_val, fun y => ?_, fun u => ?_⟩
  · obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective y
    exact ⟨⟨x, trivial⟩, rfl⟩
  · refine ((QuotientGroup.eq_one_iff u.1).trans Subgroup.mem_sInf).trans ⟨fun h V n o ⟨a, i⟩ => ?_, fun h U hU => ?_⟩
    · have c : Continuous fun x : P => (⟨x, trivial⟩ : (⊤ : Subgroup P)) := continuous_id.subtype_mk _
      exact h (V.comap (Subgroup.topEquiv (G := P)).symm.toMonoidHom) ⟨inferInstance, o.preimage c, a, by
        rw [Subgroup.index_comap_of_surjective _ (Subgroup.topEquiv (G := P)).symm.surjective, i]⟩
    · have := hU.1
      obtain ⟨a, i⟩ := hU.2.2
      exact h (U.comap (Subgroup.subtype ⊤)) inferInstance (hU.2.1.preimage continuous_subtype_val) ⟨a, by
        rw [Subgroup.index_comap_of_surjective _ fun x => ⟨⟨x, trivial⟩, rfl⟩, i]⟩
end ProPGrothendieck.MotivicMarkedExtensions.T1.K
