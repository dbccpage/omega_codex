import Gln.ArtinConjecture.GaloisFields.LocalFields.UnramifiedExtensions.TeichmullerLift
set_option autoImplicit false
open NumberField IsDedekindDomain Filter
open scoped Classical Topology
noncomputable section
namespace ArtinGaloisProofs.NormCharacterOnUnits
open LocalCorrespondence

variable {x y : LocalCorrespondence.LF} {j : LocalCorrespondence.Ext x y}

theorem f_lt {a : x.K} (h : ‖a‖ < 1) : ‖j.f a‖ < 1 := by
  have t2 : Tendsto (fun k : ℕ => j.f a ^ k) atTop (𝓝 0) := by
    have := (j.cont.tendsto 0).comp (tendsto_pow_atTop_nhds_zero_of_norm_lt_one h)
    simpa [Function.comp_def, map_pow] using this
  by_contra hc
  have t3 := (continuous_norm.tendsto 0).comp t2
  simp only [Function.comp_def, norm_pow, norm_zero] at t3
  have := ge_of_tendsto t3 (Eventually.of_forall fun k => one_le_pow₀ (not_lt.1 hc) (n := k))
  linarith

theorem f_le {a : x.K} (h : ‖a‖ ≤ 1) : ‖j.f a‖ ≤ 1 := by
  rcases h.lt_or_eq with h | h
  · exact (f_lt h).le
  have h1 := f_lt (j := j) (res_pow_q h.le)
  rw [map_sub, map_pow] at h1
  by_contra hc
  have h2 : ‖j.f a‖ < ‖j.f a‖ ^ x.q := by
    conv_lhs => rw [← pow_one ‖j.f a‖]
    exact pow_lt_pow_right₀ (not_le.1 hc) (by exact_mod_cast q1 x)
  have h3 := IsUltrametricDist.norm_add_le_max (j.f a ^ x.q - j.f a) (j.f a)
  rw [sub_add_cancel, norm_pow] at h3
  exact absurd h3 (not_le.2 (max_lt (h1.trans ((not_le.1 hc).trans h2)) h2))

theorem f_lt_rev {a : x.K} (h : ‖j.f a‖ < 1) : ‖a‖ < 1 := by
  by_contra hc
  have ha : a ≠ 0 := fun e => by simp [e] at hc
  have h1 := f_le (j := j) (a := a⁻¹) (by rw [norm_inv]; exact inv_le_one_of_one_le₀ (not_lt.1 hc))
  rw [map_inv₀, norm_inv, inv_le_one₀ (norm_pos_iff.2 ((map_ne_zero j.f).2 ha))] at h1
  linarith

theorem f_one {a : x.K} (h : ‖a‖ = 1) : ‖j.f a‖ = 1 :=
  le_antisymm (f_le h.le) (not_lt.1 fun h' => (f_lt_rev h').ne h)

def intMap (j : LocalCorrespondence.Ext x y) : x.v.adicCompletionIntegers x.F →+* y.v.adicCompletionIntegers y.F where
  toFun r := ⟨j.f r, (SymplecticTransfer.mem_int_iff _).2 (f_le ((SymplecticTransfer.mem_int_iff _).1 r.2))⟩
  map_one' := Subtype.ext (map_one j.f)
  map_mul' a b := Subtype.ext (map_mul j.f _ _)
  map_zero' := Subtype.ext (map_zero j.f)
  map_add' a b := Subtype.ext (map_add j.f _ _)

theorem intMap_local (j : LocalCorrespondence.Ext x y) : IsLocalHom (intMap j) := by
  constructor
  intro r hr
  rw [HeightOneSpectrum.adicCompletionIntegers.isUnit_iff_valued_eq_one] at hr ⊢
  refine le_antisymm r.2 (not_lt.1 fun h => ?_)
  have h1 := Valued.toNormedField.norm_lt_one_iff.1 (f_lt (j := j) (Valued.toNormedField.norm_lt_one_iff.2 h))
  exact h1.ne hr

theorem basis_ex {n : ℕ} (hu : ArtinGalois.EllipticWhittakerLocal.UnrExt j n) : letI := j.f.toAlgebra
    ∃ B : Module.Basis (Fin n) x.K y.K, (∀ i, B i ^ y.q = B i) ∧
      (∀ z : y.K, ‖z‖ ≤ 1 → ∀ i, ‖B.repr z i‖ ≤ 1) ∧ ∀ z : y.K, ‖z‖ < 1 → ∀ i, ‖B.repr z i‖ < 1 := by
  obtain ⟨hd, hn, hq⟩ := hu
  letI := j.f.toAlgebra
  haveI := intMap_local j
  haveI := res_finite x
  haveI := res_finite y
  let ρ := IsLocalRing.ResidueField.map (intMap j)
  letI := ρ.toAlgebra
  have hρ : ∀ a : x.K, ‖a‖ ≤ 1 → ρ (res a) = res (j.f a) := fun a ha => by
    rw [res, res, dif_pos ha, dif_pos (f_le ha)]
    rfl
  have hk : Module.finrank (IsLocalRing.ResidueField (x.v.adicCompletionIntegers x.F))
      (IsLocalRing.ResidueField (y.v.adicCompletionIntegers y.F)) = n := by
    have := Module.natCard_eq_pow_finrank (K := IsLocalRing.ResidueField (x.v.adicCompletionIntegers x.F))
      (V := IsLocalRing.ResidueField (y.v.adicCompletionIntegers y.F))
    rw [AutomorphyLiftingStatement.card_res, AutomorphyLiftingStatement.card_res] at this
    exact (Nat.pow_right_injective (by exact_mod_cast q1 x : 2 ≤ x.q) (hq.symm.trans this)).symm
  let b := Module.finBasisOfFinrankEq _ _ hk
  have hβ : ∀ i, ∃ z : y.K, z ^ y.q = z ∧ res z = b i := fun i => by
    obtain ⟨a, ha, hab⟩ := res_surj (b i)
    obtain ⟨z, hz, hz'⟩ := tch ha
    exact ⟨z, hz, by rw [← hab]; exact ((res_eq_iff ha (fix_le hz)).2 hz').symm⟩
  choose β hβ1 hβ2 using hβ
  have key : ∀ c : Fin n → x.K, (∀ i, ‖c i‖ ≤ 1) → ‖∑ i, j.f (c i) * β i‖ < 1 → ∀ i, ‖c i‖ < 1 := by
    intro c hc hlt i
    have hi : ∀ i ∈ Finset.univ, ‖j.f (c i) * β i‖ ≤ 1 := fun i _ => by
      rw [norm_mul]; exact mul_le_one₀ (f_le (hc i)) (norm_nonneg _) (fix_le (hβ1 i))
    have h0 := (res_eq_zero (SymplecticTransfer.norm_sum_le_of_le_local _ _ zero_le_one hi)).2 hlt
    rw [res_sum _ _ hi] at h0
    have h1 : ∑ i, res (c i) • b i = 0 := by
      rw [← h0]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [res_mul (f_le (hc i)) (fix_le (hβ1 i)), hβ2, Algebra.smul_def, ← hρ _ (hc i)]
      rfl
    exact (res_eq_zero (hc i)).1 (Fintype.linearIndependent_iff.1 b.linearIndependent _ h1 i)
  have key2 : ∀ c : Fin n → x.K, ‖∑ i, j.f (c i) * β i‖ ≤ 1 → ∀ i, ‖c i‖ ≤ 1 := by
    intro c hc i
    by_contra hlt
    haveI : Nonempty (Fin n) := ⟨i⟩
    obtain ⟨k, -, hk⟩ := Finset.exists_max_image Finset.univ (fun i => ‖c i‖) Finset.univ_nonempty
    have h1 : 1 < ‖c k‖ := (not_le.1 hlt).trans_le (hk i (Finset.mem_univ _))
    have hk0 : c k ≠ 0 := norm_pos_iff.1 (by linarith)
    have := key (fun i => c i / c k) (fun i => by
      rw [norm_div, div_le_one (by linarith)]; exact hk i (Finset.mem_univ _)) ?_ k
    · rw [div_self hk0, norm_one] at this
      exact lt_irrefl _ this
    have : (∑ i, j.f (c i / c k) * β i) = j.f (c k)⁻¹ * ∑ i, j.f (c i) * β i := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [← mul_assoc, ← map_mul, inv_mul_eq_div]
    rw [this, norm_mul]
    refine mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg _) (f_lt ?_) hc
    rw [norm_inv]
    exact inv_lt_one_of_one_lt₀ h1
  have hli : LinearIndependent x.K β := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    by_contra hgi
    obtain ⟨t, ht⟩ := NormedField.exists_lt_norm x.K ‖g i‖⁻¹
    have hp : 0 < ‖g i‖ := norm_pos_iff.2 hgi
    have := key2 (fun k => t * g k) ?_ i
    · rw [norm_mul] at this
      rw [inv_lt_iff_one_lt_mul₀ hp] at ht
      linarith
    have h0 : (∑ k, j.f (t * g k) * β k) = j.f t * ∑ k, g k • β k := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by rw [map_mul, mul_assoc, Algebra.smul_def]; rfl
    rw [h0, hg, mul_zero, norm_zero]
    exact zero_le_one
  have hfr : Module.finrank x.K y.K = n := hd
  haveI : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  let B := basisOfLinearIndependentOfCardEqFinrank hli (by rw [Fintype.card_fin, hfr])
  have hB : ∀ i, B i = β i := fun i => by simp [B]
  have hsum : ∀ z : y.K, ∑ i, j.f (B.repr z i) * β i = z := fun z => by
    refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) (B.sum_repr z)
    rw [hB, Algebra.smul_def]; rfl
  refine ⟨B, fun i => by rw [hB]; exact hβ1 i, fun z hz => key2 _ (by rw [hsum]; exact hz), fun z hz => ?_⟩
  exact key _ (key2 _ (by rw [hsum]; exact hz.le)) (by rw [hsum]; exact hz)

variable {n : ℕ} (hu : ArtinGalois.EllipticWhittakerLocal.UnrExt j n)
include hu

theorem galois : letI := j.f.toAlgebra; IsGalois x.K y.K := by
  letI := j.f.toAlgebra
  haveI : Module.Finite x.K y.K := Module.finite_of_finrank_pos (by
    have h : Module.finrank x.K y.K = n := hu.1
    have := hu.2.1
    omega)
  obtain ⟨B, hB, -, -⟩ := basis_ex hu
  haveI := res_finite y
  have hq1 : 1 < y.q := by exact_mod_cast q1 y
  let p : Polynomial x.K := Polynomial.X ^ y.q - Polynomial.X
  have hp : p ≠ 0 := FiniteField.X_pow_card_sub_X_ne_zero x.K hq1
  have hmem : ∀ z : y.K, z ^ y.q = z → z ∈ p.rootSet y.K := fun z hz =>
    Polynomial.mem_rootSet.2 ⟨hp, by simp [p, hz]⟩
  have hdeg : p.natDegree = y.q := FiniteField.X_pow_card_sub_X_natDegree_eq x.K hq1
  have hcard : y.q ≤ (p.rootSet y.K).ncard := by
    have hex : ∀ r : IsLocalRing.ResidueField (y.v.adicCompletionIntegers y.F),
        ∃ z : y.K, z ^ y.q = z ∧ res z = r := fun r => by
      obtain ⟨a, ha, hab⟩ := res_surj r
      obtain ⟨z, hz, hz'⟩ := tch ha
      exact ⟨z, hz, by rw [← hab]; exact ((res_eq_iff ha (fix_le hz)).2 hz').symm⟩
    choose s hs hs' using hex
    have hi : Function.Injective s := fun r r' h => by rw [← hs' r, ← hs' r', h]
    calc y.q = Nat.card (IsLocalRing.ResidueField (y.v.adicCompletionIntegers y.F)) := (AutomorphyLiftingStatement.card_res _).symm
      _ = (Set.range s).ncard := by rw [← Nat.card_coe_set_eq, Nat.card_range_of_injective hi]
      _ ≤ _ := Set.ncard_le_ncard (by rintro z ⟨r, rfl⟩; exact hmem _ (hs r)) (p.rootSet_finite y.K)
  have hspl : (p.map (algebraMap x.K y.K)).Splits := by
    rw [Polynomial.splits_iff_card_roots, Polynomial.natDegree_map]
    refine le_antisymm ((Polynomial.card_roots' _).trans_eq (Polynomial.natDegree_map _)) ?_
    rw [hdeg]
    refine hcard.trans ?_
    rw [Polynomial.rootSet_def, Set.ncard_coe_finset]
    exact Multiset.toFinset_card_le _
  haveI : p.IsSplittingField x.K y.K := by
    refine ⟨hspl, eq_top_iff.2 fun z _ => ?_⟩
    rw [← B.sum_repr z]
    exact Subalgebra.sum_mem _ fun i _ => Subalgebra.smul_mem _ (Algebra.subset_adjoin (hmem _ (hB i))) _
  haveI := Normal.of_isSplittingField p (E := y.K)
  exact {}

end ArtinGaloisProofs.NormCharacterOnUnits
