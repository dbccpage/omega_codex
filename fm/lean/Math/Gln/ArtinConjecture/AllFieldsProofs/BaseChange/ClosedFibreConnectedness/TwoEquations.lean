import Gln.ArtinConjecture.AllFields.BaseChange.ConicCount.RegularSequences
import Gln.ArtinConjecture.AllFields.RigidSpaces.RegularLocalRings
import Gln.ArtinConjecture.AllFieldsProofs.BaseChange.ClosedFibreConnectedness.Components

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ArtinAllFieldsProofs.HartshorneTwoEquationConnectedness
open IsLocalRing ArtinAllFields ArtinAllFields.BaseChange₃

variable {R : Type} [CommRing R] {Q : Ideal R} [Q.IsPrime]

theorem linearIndependent_residue {ι σ : Type} [Fintype ι] (M : ι → σ → R)
    (h : ∀ a : ι → R, (∀ s, ∑ i, a i * M i s ∈ Q) → ∀ i, a i ∈ Q) :
    LinearIndependent Q.ResidueField fun i s => algebraMap R Q.ResidueField (M i s) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  obtain ⟨d, hd⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors (R ⧸ Q)) c
  choose e he using hd
  choose a ha using fun j => Ideal.Quotient.mk_surjective (e j)
  have hd0 : algebraMap (R ⧸ Q) Q.ResidueField d ≠ 0 := (IsLocalization.map_units Q.ResidueField d).ne_zero
  have key : ∀ j, algebraMap R Q.ResidueField (a j) = algebraMap (R ⧸ Q) Q.ResidueField d * c j := fun j => by
    rw [IsScalarTower.algebraMap_apply R (R ⧸ Q) Q.ResidueField, Ideal.Quotient.algebraMap_eq, ha, he, Algebra.smul_def]
  have := h a (fun s => by
    rw [← Ideal.algebraMap_residueField_eq_zero, map_sum]
    simp only [map_mul, key, mul_assoc, ← Finset.mul_sum]
    have := congrFun hc s
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul] at this
    rw [this, mul_zero]) i
  exact (mul_eq_zero.1 ((key i).symm.trans (Ideal.algebraMap_residueField_eq_zero.2 this))).resolve_left hd0

theorem indep_local [IsRegularRing R] {ι σ : Type} [Fintype ι] (D : σ → Derivation ℤ R R) {f : ι → R} (hf : ∀ i, f i ∈ Q)
    (h : LinearIndependent Q.ResidueField fun i s => algebraMap R Q.ResidueField (D s (f i))) :
    RegularLocalRings.Indep fun i => algebraMap R (Localization.AtPrime Q) (f i) := by
  have sq (s) {x} (hx : x ∈ Q ^ 2) : D s x ∈ Q := by
    rw [pow_two] at hx
    refine Submodule.mul_induction_on hx (fun a ha b hb => ?_) fun a b ha hb => by rw [map_add]; exact add_mem ha hb
    rw [Derivation.leibniz]
    exact add_mem (Q.mul_mem_right _ ha) (Q.mul_mem_right _ hb)
  refine ⟨fun i => (IsLocalization.AtPrime.to_map_mem_maximal_iff _ Q _).2 (hf i), fun c hc i => ?_⟩
  obtain ⟨t, ht⟩ := IsLocalization.exist_integer_multiples_of_finite Q.primeCompl c
  choose d hd using ht
  obtain ⟨w, hw, m⟩ : MemAt Q (Q ^ 2) (∑ i, d i * f i) := by
    rw [Near.memAt_iff, Ideal.map_pow, Localization.AtPrime.map_eq_maximalIdeal]
    simp only [map_sum, map_mul, hd, smul_mul_assoc, ← Finset.smul_sum]
    exact Submodule.smul_of_tower_mem _ _ hc
  have := Fintype.linearIndependent_iff.1 h (fun i => algebraMap R _ (w * d i)) (funext fun s => by
    have := Ideal.algebraMap_residueField_eq_zero.2 (sq s m)
    simp only [Finset.mul_sum, ← mul_assoc] at this
    simpa only [map_sum, Derivation.leibniz, smul_eq_mul, map_add, map_mul, Ideal.algebraMap_residueField_eq_zero.2 (hf _),
      zero_mul, add_zero, Finset.sum_apply, Pi.smul_apply, Pi.zero_apply] using this) i
  have := (IsLocalization.AtPrime.to_map_mem_maximal_iff (Localization.AtPrime Q) Q _).2
    ((‹Q.IsPrime›.mem_or_mem (Ideal.algebraMap_residueField_eq_zero.1 this)).resolve_left hw)
  rwa [hd, Algebra.smul_def, Ideal.unit_mul_mem_iff_mem _ (IsLocalization.map_units _ t)] at this

structure Smooth (x : Fin 2 → R) (Q : Ideal R) : Prop where
  two_le : 2 ≤ Q.height
  unique : ∀ c ∈ (Ideal.span (Set.range x)).minimalPrimes, ∀ e ∈ (Ideal.span (Set.range x)).minimalPrimes, c ≤ Q → e ≤ Q → c = e
  memAt : ∀ c ∈ (Ideal.span (Set.range x)).minimalPrimes, c ≤ Q → ∀ a ∈ c, ∃ s ∉ Q, s * a ∈ Ideal.span (Set.range x)

theorem smooth_of_indep [IsRegularRing R] {σ : Type} (D : σ → Derivation ℤ R R) {x : Fin 2 → R} (hx : ∀ i, x i ∈ Q)
    (h : LinearIndependent Q.ResidueField fun i s => algebraMap R Q.ResidueField (D s (x i))) : Smooth x Q := by
  have ind := indep_local D hx h
  set L := Localization.AtPrime Q with hL
  set q := Ideal.span (Set.range fun i => algebraMap R L (x i)) with hq
  have := ind.quotient
  have := RegularLocalRings.isDomain (L ⧸ q)
  have hqp : q.IsPrime := (Ideal.Quotient.isDomain_iff_prime q).1 inferInstance
  have hmap : (Ideal.span (Set.range x)).map (algebraMap R L) = q := by
    rw [Ideal.map_span, ← Set.range_comp]; rfl
  have key : ∀ c ∈ (Ideal.span (Set.range x)).minimalPrimes, c ≤ Q → c = q.under R := fun c hc le => by
    have := hc.1.1
    have disj : Disjoint (Q.primeCompl : Set R) (c : Set R) := Set.disjoint_left.2 fun a ha hac => ha (le hac)
    have hu : (c.map (algebraMap R L)).under R = c := IsLocalization.under_map_of_isPrime_disjoint Q.primeCompl L inferInstance disj
    have hm : c.map (algebraMap R L) ∈ ((Ideal.span (Set.range x)).map (algebraMap R L)).minimalPrimes := by
      rw [IsLocalization.minimalPrimes_map Q.primeCompl L]
      show (c.map (algebraMap R L)).under R ∈ (Ideal.span (Set.range x)).minimalPrimes
      rwa [hu]
    rw [hmap, Ideal.minimalPrimes_eq_subsingleton_self, Set.mem_singleton_iff] at hm
    rw [← hu, hm]
  refine ⟨?_, fun c hc e he h1 h2 => (key c hc h1).trans (key e he h2).symm, fun c hc le a ha => ?_⟩
  · have h2 : q.height = Fintype.card (Fin 2) := ind.height
    rw [← IsLocalization.height_under Q.primeCompl (A := L)] at h2
    have h3 : q.under R ≤ Q := fun a ha => by
      have : algebraMap R L a ∈ maximalIdeal L := (Ideal.span_le.2 (Set.range_subset_iff.2 ind.mem) : q ≤ maximalIdeal L) ha
      exact (IsLocalization.AtPrime.to_map_mem_maximal_iff L Q _).1 this
    have := Ideal.height_mono h3
    rw [h2, Fintype.card_fin] at this
    exact this
  · rw [key c hc le] at ha
    have ha' : algebraMap R L a ∈ (Ideal.span (Set.range x)).map (algebraMap R L) := by rw [hmap]; exact ha
    obtain ⟨s, hs, hsa⟩ := (IsLocalization.algebraMap_mem_map_algebraMap_iff Q.primeCompl L _ _).1 ha'
    exact ⟨s, hs, hsa⟩

theorem minimalPrimes_eq_of_smooth [IsRegularLocalRing R] (x : Fin 2 → R) {P : Ideal R} [P.IsPrime]
    (hs : ∀ Q : Ideal R, Q.IsPrime → Q ≤ P → (∀ i, x i ∈ Q) → Q.height ≤ 3 → Smooth x Q)
    {a b : Ideal R} (ha : a ∈ (Ideal.span (Set.range x)).minimalPrimes) (hb : b ∈ (Ideal.span (Set.range x)).minimalPrimes)
    (haP : a ≤ P) (hbP : b ≤ P) : a = b := by
  have := RegularLocalRings.isCohenMacaulay_of_isRegularLocalRing₂ (A := R)
  set L := Localization.AtPrime P with hL
  set I0 := Ideal.span (Set.range x) with hI0
  set y := fun i => algebraMap R L (x i) with hy
  have hmap : Ideal.span (Set.range y) = I0.map (algebraMap R L) := by
    rw [hI0, Ideal.map_span, ← Set.range_comp]; rfl
  have toP : ∀ J : Ideal L, J ≠ ⊤ → J.under R ≤ P := fun J hJ t ht =>
    (IsLocalization.AtPrime.to_map_mem_maximal_iff L P _).1 (le_maximalIdeal hJ ht)
  have hu : ∀ c : Ideal R, c.IsPrime → c ≤ P → (c.map (algebraMap R L)).under R = c := fun c hc le =>
    IsLocalization.under_map_of_isPrime_disjoint P.primeCompl L hc (Set.disjoint_left.2 fun t ht htc => ht (le htc))
  have h2 : 2 ≤ (Ideal.span (Set.range y)).height := by
    rw [hmap, Ideal.height_eq_inf_minimalPrimes]
    refine le_iInf₂ fun J hJ => ?_
    have := hJ.1.1
    rw [IsLocalization.minimalPrimes_map P.primeCompl L] at hJ
    have hJ : J.under R ∈ I0.minimalPrimes := hJ
    rw [← IsLocalization.height_under P.primeCompl J]
    have hk : (J.under R).height ≤ 2 := by
      have h1 := Ideal.height_le_spanRank_toENat_of_mem_minimalPrimes I0 _ hJ
      refine h1.trans ((Cardinal.toENat.monotone' (Submodule.spanRank_span_le_card (Set.range x) (R := R))).trans ?_)
      exact (Cardinal.toENat.monotone' Cardinal.mk_range_le).trans (by simp)
    exact (hs _ hJ.1.1 (toP J ‹J.IsPrime›.ne_top) (fun i => hJ.1.2 (Ideal.subset_span ⟨i, rfl⟩)) (hk.trans (by norm_num))).two_le
  have lift : ∀ c ∈ I0.minimalPrimes, c ≤ P → c.map (algebraMap R L) ∈ (Ideal.span (Set.range y)).minimalPrimes := fun c hc le => by
    rw [hmap, IsLocalization.minimalPrimes_map P.primeCompl L]
    show (c.map (algebraMap R L)).under R ∈ I0.minimalPrimes
    rwa [hu c hc.1.1 le]
  have chain := meets_connected_of_two_le y h2 (lift a ha haP) (lift b hb hbP)
  have main : ∀ J, Relation.ReflTransGen (fun u v => Meets u v ∧ v ∈ (Ideal.span (Set.range y)).minimalPrimes)
      (a.map (algebraMap R L)) J → J.under R = a := by
    intro J hJ
    induction hJ with
    | refl => exact hu a ha.1.1 haP
    | @tail u v huv h ih =>
      obtain ⟨⟨Q, hQ, hQ3, uQ, vQ⟩, hv⟩ := h
      rw [hmap, IsLocalization.minimalPrimes_map P.primeCompl L] at hv
      have hv : v.under R ∈ I0.minimalPrimes := hv
      have aQ : a ≤ Q.under R := ih ▸ Ideal.comap_mono uQ
      refine ((hs (Q.under R) inferInstance (toP Q hQ.ne_top) (fun i => aQ (ha.1.2 (Ideal.subset_span ⟨i, rfl⟩))) ?_).unique _ hv _ ha
        (Ideal.comap_mono vQ) aQ)
      rwa [IsLocalization.height_under P.primeCompl]
  exact (main _ chain).symm.trans (hu b hb.1.1 hbP)

end ArtinAllFieldsProofs.HartshorneTwoEquationConnectedness
