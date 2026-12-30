import Gln.Functoriality.Icosahedral.InfinitePlaces.PairParameters
import Gln.Functoriality.SmallRank.LFunctions.RankinSelberg.SeparatingWeights
open NumberField Complex Filter
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace IcosahedralArtin.ArtinArchimedeanExactness.BrauerFamily
open AutomorphicRepresentationsGL hiding WBC
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory AutomorphicTensorProduct BaseChangeAndInduction
open TotallyRealFunctoriality (realParameterOfSum coI)
open IcosahedralArtin.ArtinArchimedeanExactness.PairParameters
theorem exists_eq_artinRealParameter_of_add (X : RealParameter₂) (p q r s : ℕ) (e : X + artinRealParameter p q = artinRealParameter r s) :
    ∃ c d : ℕ, X = artinRealParameter c d ∧ c + p = r ∧ d + q = s := by
  have hxy : ((.inl (false, 0), 0) : SymmetricPowerDeduction.RI × ℝ) ≠ (.inl (true, 0), 0) := by simp
  have hx := congrArg (Multiset.count ((.inl (false, 0), 0) : SymmetricPowerDeduction.RI × ℝ)) e
  have hy := congrArg (Multiset.count ((.inl (true, 0), 0) : SymmetricPowerDeduction.RI × ℝ)) e
  simp only [artinRealParameter, Multiset.count_add, Multiset.count_replicate_self, Multiset.count_replicate, if_neg hxy, if_neg hxy.symm,
    add_zero, zero_add] at hx hy
  refine ⟨_, _, ?_, hx, hy⟩
  refine Multiset.ext.2 fun z => ?_
  by_cases z1 : z = (.inl (false, 0), 0)
  · subst z1; simp [artinRealParameter, Multiset.count_replicate, hxy.symm]
  by_cases z2 : z = (.inl (true, 0), 0)
  · subst z2; simp [artinRealParameter, Multiset.count_replicate, hxy]
  have hz := congrArg (Multiset.count z) e
  have n1 : ((.inl (false, 0), 0) : SymmetricPowerDeduction.RI × ℝ) ≠ z := fun h => z1 h.symm
  have n2 : ((.inl (true, 0), 0) : SymmetricPowerDeduction.RI × ℝ) ≠ z := fun h => z2 h.symm
  simp only [artinRealParameter, Multiset.count_add, Multiset.count_replicate, if_neg n1, if_neg n2] at hz ⊢
  omega
theorem cast_toNat (x : ℤ) : ((x.toNat : ℤ)) - (((-x).toNat : ℕ) : ℤ) = x := by omega
theorem cnt_sum {J : Type} [Fintype J] (m : J → ℤ) (a : J → ℕ) (c : ℕ)
    (e : c + ∑ i, (-m i).toNat * a i = ∑ i, (m i).toNat * a i) : (c : ℤ) = ∑ i, m i * a i := by
  have e' : (c : ℤ) + ∑ i, ((-m i).toNat : ℤ) * a i = ∑ i, ((m i).toNat : ℤ) * a i := by exact_mod_cast e
  rw [eq_sub_of_add_eq e', ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by rw [← sub_mul, cast_toNat]
theorem cnt_re {J : Type} [Fintype J] (m : J → ℤ) (a b : J → ℕ) (X : RealParameter₂)
    (e : X + ∑ i, (-m i).toNat • artinRealParameter (a i) (b i) = ∑ i, (m i).toNat • artinRealParameter (a i) (b i)) :
    ∃ c d : ℕ, X = artinRealParameter c d ∧ (c : ℤ) = ∑ i, m i * a i ∧ (d : ℤ) = ∑ i, m i * b i := by
  simp only [artinRealParameter_smul] at e
  rw [artinRealParameter_sum, artinRealParameter_sum] at e
  obtain ⟨c, d, h, h1, h2⟩ := exists_eq_artinRealParameter_of_add _ _ _ _ _ e
  exact ⟨c, d, h, cnt_sum m a c h1, cnt_sum m b d h2⟩
theorem rep_sum {ι : Type} (s : Finset ι) (f : ι → ℕ) :
    ∑ i ∈ s, Multiset.replicate (f i) (0 : ℤ × ℂ) = Multiset.replicate (∑ i ∈ s, f i) 0 := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, ih, Multiset.replicate_add]
theorem cnt_co {J : Type} [Fintype J] (m : J → ℤ) (d : J → ℕ) (Y : ComplexParameter₃)
    (e : Y + ∑ i, (-m i).toNat • Multiset.replicate (d i) (0 : ℤ × ℂ) = ∑ i, (m i).toNat • Multiset.replicate (d i) 0) :
    ∃ c : ℕ, Y = Multiset.replicate c 0 ∧ (c : ℤ) = ∑ i, m i * d i := by
  simp only [Multiset.nsmul_replicate] at e
  rw [rep_sum, rep_sum] at e
  have hc := congrArg Multiset.card e
  simp only [Multiset.card_add, Multiset.card_replicate] at hc
  refine ⟨_, Multiset.eq_replicate.2 ⟨rfl, fun b hb => ?_⟩, cnt_sum m d _ hc⟩
  have : b ∈ Multiset.replicate (∑ i, (m i).toNat * d i) (0 : ℤ × ℂ) := e ▸ Multiset.mem_add.2 (.inl hb)
  exact Multiset.eq_of_mem_replicate this
theorem sum_sig {J M : Type} [Fintype J] [AddCommMonoid M] (n : J → ℕ) (g : J → M) :
    ∑ x : (Σ i, Fin (n i)), g x.1 = ∑ i, n i • g i := by
  rw [Fintype.sum_sigma]; simp
theorem prod_sig {J M : Type} [Fintype J] [CommMonoid M] (n : J → ℕ) (g : J → M) :
    ∏ x : (Σ i, Fin (n i)), g x.1 = ∏ i, g i ^ n i := by
  rw [Fintype.prod_sigma]; simp
theorem snd_eq_zero_of_mem_artinRealParameter {a b : ℕ} {x : SymmetricPowerDeduction.RI × ℝ} (h : x ∈ artinRealParameter a b) : x.2 = 0 := by
  rcases Multiset.mem_add.1 h with h | h <;> rw [Multiset.eq_of_mem_replicate h]
variable {k : Fld} [NumberField k]
theorem parameters_of_brauer_family (h : GammaFactorExactness) (h5 : W5) (A : Isob k) (uA : AutomorphicTensorProduct.Unit A) {J : Type} [Fintype J] (m : J → ℤ) (K : J → Fld)
    [∀ i, NumberField (K i)] (le : ∀ i, k ≤ K i) (η : ∀ i, Hecke (K i)) (u : ∀ i, (η i).cusp.Unitary)
    (he : ∀ᶠ v in cofinite, eulerPolynomial₂ (satI A v) * ∏ i, CMBaseChange.inducedEulerFactor (le i) (CMBaseChange.heckeCharIsobaric (η i)) v ^ (-m i).toNat =
      ∏ i, CMBaseChange.inducedEulerFactor (le i) (CMBaseChange.heckeCharIsobaric (η i)) v ^ (m i).toNat) :
    (∀ (v : RP k) (a b : J → ℕ), (∀ i, PhR (pr (le i) (η i) (u i)) v = artinRealParameter (a i) (b i)) →
      ∃ c d : ℕ, realParameterOfSum A v = artinRealParameter c d ∧ (c : ℤ) = ∑ i, m i * a i ∧ (d : ℤ) = ∑ i, m i * b i) ∧
    ∀ (v : CP k) (d : J → ℕ), (∀ i, ComplexParameterAt (pr (le i) (η i) (u i)) v = Multiset.replicate (d i) 0) →
      ∃ c : ℕ, coI A v = Multiset.replicate c 0 ∧ (c : ℤ) = ∑ i, m i * d i := by
  let pp : J → UnitaryCuspFormPair k := fun i => pr (le i) (η i) (u i)
  let p : Fin A.toList.length ⊕ (Σ i, Fin (-m i).toNat) → UnitaryCuspFormPair k :=
    Sum.elim (BaseChangeAndInduction.Ar.fam (le_refl k) A uA) fun x => pp x.1
  let q : (Σ i, Fin (m i).toNat) → UnitaryCuspFormPair k := fun x => pp x.1
  have eul : ∀ᶠ v in cofinite, ∏ i, (p i).eul v = ∏ j, (q j).eul v := by
    filter_upwards [he] with v hv
    rw [Fintype.prod_sum_type]
    simp only [p, q, Sum.elim_inl, Sum.elim_inr]
    rw [BaseChangeAndInduction.Ar.fam_eul_refl BaseChangeAndInduction.Main.glob, prod_sig (fun i => (-m i).toNat) fun i => (pp i).eul v,
      prod_sig (fun i => (m i).toNat) fun i => (pp i).eul v]
    simpa only [pp, eulerFactor_heckePair] using hv
  obtain ⟨g1, g2⟩ := h k _ _ p q eul
  refine ⟨fun v a b hab => ?_, fun v d hd => ?_⟩
  · have s1 : ∑ i, PhR (p i) v = realParameterOfSum A v + ∑ i, (-m i).toNat • artinRealParameter (a i) (b i) := by
      rw [Fintype.sum_sum_type]
      simp only [p, Sum.elim_inl, Sum.elim_inr]
      rw [sum_realParameterAt_family h5, sum_sig (fun i => (-m i).toNat) fun i => PhR (pp i) v]
      simp only [pp, hab]
    have s2 : ∑ j, PhR (q j) v = ∑ i, (m i).toNat • artinRealParameter (a i) (b i) := by
      simp only [q]
      rw [sum_sig (fun i => (m i).toNat) fun i => PhR (pp i) v]
      simp only [pp, hab]
    refine cnt_re m a b _ ?_
    rw [← s1, ← s2]
    refine g1 v fun x hx => ?_
    rw [s1, s2] at hx
    simp only [artinRealParameter_smul] at hx
    rw [artinRealParameter_sum, artinRealParameter_sum] at hx
    rcases Multiset.mem_add.1 hx with hx | hx
    · rcases Multiset.mem_add.1 hx with hx | hx
      · exact TotallyRealFunctoriality.RealPlaceInduction.small_re RankinSelbergTheory.Main.ms uA v x hx
      · rw [snd_eq_zero_of_mem_artinRealParameter hx]; norm_num
    · rw [snd_eq_zero_of_mem_artinRealParameter hx]; norm_num
  · have s1 : ∑ i, ComplexParameterAt (p i) v = coI A v + ∑ i, (-m i).toNat • Multiset.replicate (d i) 0 := by
      rw [Fintype.sum_sum_type]
      simp only [p, Sum.elim_inl, Sum.elim_inr]
      rw [sum_complexParameterAt_family, sum_sig (fun i => (-m i).toNat) fun i => ComplexParameterAt (pp i) v]
      simp only [pp, hd]
    have s2 : ∑ j, ComplexParameterAt (q j) v = ∑ i, (m i).toNat • Multiset.replicate (d i) 0 := by
      simp only [q]
      rw [sum_sig (fun i => (m i).toNat) fun i => ComplexParameterAt (pp i) v]
      simp only [pp, hd]
    refine cnt_co m d _ ?_
    rw [← s1, ← s2]
    refine g2 v fun x hx => ?_
    rw [s1, s2] at hx
    simp only [Multiset.nsmul_replicate] at hx
    rw [rep_sum, rep_sum] at hx
    rcases Multiset.mem_add.1 hx with hx | hx
    · rcases Multiset.mem_add.1 hx with hx | hx
      · exact TotallyRealFunctoriality.RealPlaceInduction.small_co RankinSelbergTheory.Main.ms uA v x hx
      · rw [Multiset.eq_of_mem_replicate hx]; norm_num
    · rw [Multiset.eq_of_mem_replicate hx]; norm_num
end IcosahedralArtin.ArtinArchimedeanExactness.BrauerFamily
end
