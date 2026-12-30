import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenModuleBundle.TaylorExpansion.RingHom
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafBundles.ClassDecomposition.Injectivity.TateDivision

namespace AbsoluteGrothendieck.SenModuleBundle.GroupRingTaylorExpansion

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.SenModuleBundle.Stmt AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.PartA AbsoluteGrothendieck.PadicPeriodAnalysis.LeafBundleTheorem AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants MvPowerSeries Filter

noncomputable section

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp]

variable (S : W4Base p Cp G)

def addCharOfUnitsHom (ψ : Multiplicative (padicRationalSpace p S.h) →* Cpˣ) : AddChar (padicRationalSpace p S.h) Cp where
  toFun v := ((ψ (Multiplicative.ofAdd v) : Cpˣ) : Cp)
  map_zero_eq_one' := by simp
  map_add_eq_mul' a b := by simp [ofAdd_add]

theorem charactersSeparateLattice_holds (L : LeafData S) : CharactersSeparateLatticeModT S L := by
  intro n hn a ha b hb hab
  have := latticeModSmallSubgroup_finite S n
  have := hasEnoughRootsOfUnity_latticeModSmallSubgroup S n
  have hT : S.T ⊆ (S.lat n : Set (padicRationalSpace p S.h)) := fun t ht => S.lat_mono hn (L.n0_T ht)
  let ab : S.lat n := ⟨a - b, sub_mem ha hb⟩
  have hq0 : (QuotientAddGroup.mk ab : latticeModSmallSubgroup S n) ≠ 0 := by
    rw [Ne, mk_latticeModSmallSubgroup_eq_zero_iff]
    exact hab
  obtain ⟨χ0, hχ0⟩ := CommGroup.exists_apply_ne_one_of_hasEnoughRootsOfUnity
    (Multiplicative (latticeModSmallSubgroup S n)) Cp (a := Multiplicative.ofAdd (QuotientAddGroup.mk ab : latticeModSmallSubgroup S n))
    (fun h => hq0 (Multiplicative.ofAdd.injective (h.trans ofAdd_zero.symm)))
  obtain ⟨ψ, hψ⟩ := exists_character_extension_latticeModSmall S n χ0
  refine ⟨addCharOfUnitsHom S ψ, fun t ht => ?_, fun h => ?_⟩
  · show ((ψ (Multiplicative.ofAdd t) : Cpˣ) : Cp) = 1
    rw [character_extension_eq_one_of_mem_small S hT χ0 ψ hψ t ht, Units.val_one]
  · have h0 : ((ψ (Multiplicative.ofAdd a) : Cpˣ) : Cp) = ψ (Multiplicative.ofAdd b) := h
    have h1 : ψ (Multiplicative.ofAdd a) = ψ (Multiplicative.ofAdd b) := Units.ext h0
    have h2 : ψ (Multiplicative.ofAdd (a - b)) = 1 := by
      rw [ofAdd_sub, map_div, h1, div_self']
    rw [hψ (a - b) (sub_mem ha hb)] at h2
    exact hχ0 h2

def charactersTrivialOnT : Submonoid (AddChar (padicRationalSpace p S.h) Cp) where
  carrier := {χ | ∀ t ∈ S.T, χ t = 1}
  one_mem' := fun t _ => AddChar.one_apply t
  mul_mem' := by
    intro _χ _ψ hχ hψ t ht
    rw [AddChar.mul_apply, hχ t ht, hψ t ht, one_mul]

def characterEvalHom (a : padicRationalSpace p S.h) : charactersTrivialOnT S →* Cp where
  toFun χ := (χ : AddChar (padicRationalSpace p S.h) Cp) a
  map_one' := AddChar.one_apply a
  map_mul' χ ψ := AddChar.mul_apply _ _ a

theorem charactersLinearIndependence_holds (L : LeafData S) : charactersLinearIndependence S L := by
  classical
  intro n hn s hs hd c hc
  let ev : s → (charactersTrivialOnT S →* Cp) := fun a => characterEvalHom S a
  have hinj : Function.Injective ev := by
    intro a b hab
    by_contra hne
    have hab' : (a : padicRationalSpace p S.h) ≠ b := fun h => hne (Subtype.ext h)
    have hnT : (a : padicRationalSpace p S.h) - b ∉ S.T := fun h => hab' (hd a a.2 b b.2 h)
    obtain ⟨χ, hχ, hne2⟩ := charactersSeparateLattice_holds S L n hn a (hs a a.2) b (hs b b.2) hnT
    exact hne2 (DFunLike.congr_fun hab ⟨χ, hχ⟩)
  have hli := (linearIndependent_monoidHom (charactersTrivialOnT S) Cp).comp ev hinj
  have hz := Fintype.linearIndependent_iff.1 hli (fun a => c a) (by
    funext χ
    rw [Finset.sum_apply]
    simp only [Function.comp_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    show ∑ x : s, c x * (χ : AddChar (padicRationalSpace p S.h) Cp) x = 0
    exact (Finset.sum_coe_sort s (fun a => c a * (χ : AddChar (padicRationalSpace p S.h) Cp) a)).trans (hc χ χ.2))
  intro a ha
  exact hz ⟨a, ha⟩

theorem divisionByFirstVariable_holds : divisionByFirstVariable S := by
  classical
  rintro f hf ⟨q, rfl⟩
  refine ⟨q, Subring.mem_inf.2 ⟨?_, fun _ => Subfield.mem_top _⟩, rfl⟩
  show MvPowerSeries.IsRestricted S.rad q
  have hr : MvPowerSeries.IsRestricted S.rad (X 0 * q) := (Subring.mem_inf.1 hf).1
  have hc0 := aedeca_rad_pos S 0
  unfold MvPowerSeries.IsRestricted at hr ⊢
  have ht := (hr.comp ((add_left_injective (Finsupp.single (0 : Fin S.g) 1)).tendsto_cofinite)).div_const
    (S.rad 0)
  rw [zero_div] at ht
  refine ht.congr fun J => ?_
  simp only [Function.comp_apply]
  rw [AbsoluteGrothendieck.LeafBundles.ClassDecomposition.prod_pow_add_single]
  have hco : coeff (J + Finsupp.single 0 1) (X 0 * q) = coeff J q := by
    rw [mul_comm]
    simpa [MvPowerSeries.X] using MvPowerSeries.coeff_add_mul_monomial J (Finsupp.single 0 1) q (1 : Cp)
  rw [hco, ← mul_assoc, mul_div_assoc, div_self hc0.ne', mul_one]

theorem taylorDetectsDivisibility_holds (L : LeafData S) : taylorDetectsDivisibility S L := by
  classical
  intro _hW n hn F hF hdiv
  obtain ⟨s, f, hs, hd, rfl⟩ := exists_eq_sum_mono_distinct_mod_T n hF
  have hcoef : ∀ a ∈ s, ∀ I : Fin S.g →₀ ℕ, I 0 = 0 →
      coeff I (S.expLin (S.lin a) * f a) = 0 := by
    intro a ha I hI
    refine charactersLinearIndependence_holds S L n hn s (fun b hb => (hs b hb).1)
      (fun b hb c hc h => hd b hb c hc (AddSubgroup.subset_closure h))
      (fun b => coeff I (S.expLin (S.lin b) * f b)) ?_ a ha
    intro χ hχ
    have h1 := (X_dvd_iff.1 (hdiv χ hχ)) I hI
    rw [taylorExpansionAtChar_eq_ainfTaylorHom S χ hχ, map_sum] at h1
    simp only [ainfTaylorHom_mono] at h1
    rw [map_sum] at h1
    rw [← h1]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [mul_assoc, coeff_C_mul, mul_comm]
  have hq : ∀ a ∈ s, ∃ q ∈ S.PolydiscTateAlgebra ⊤, f a = X 0 * q := by
    intro a ha
    apply divisionByFirstVariable_holds S (f a) (hs a ha).2
    have h1 : (X 0 : S.PS) ∣ S.expLin (S.lin a) * f a := X_dvd_iff.2 (hcoef a ha)
    have h2 : f a = S.expLin (S.lin (-a)) * (S.expLin (S.lin a) * f a) := by
      rw [← mul_assoc, ← aedeca_expLin_add, aedeca_lin_neg, neg_add_cancel, aedeca_expLin_zero,
        one_mul]
    rw [h2]
    exact Dvd.dvd.mul_left h1 _
  choose! q hqmem hqeq using hq
  refine ⟨∑ a ∈ s, S.mono a (q a),
    Subring.sum_mem _ fun a ha => mono_mem_A_of_mem_lat_of_mem_OP (hs a ha).1 (hqmem a ha), ?_⟩
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [mono_mul_mono_eq_mono_add_mul, zero_add, ← hqeq a ha]

end

end AbsoluteGrothendieck.SenModuleBundle.GroupRingTaylorExpansion
