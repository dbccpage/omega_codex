import Gln.Functoriality.SmallRank.NumberFields.CharactersWithLocalConditions.RamificationAndResidueDegree
import Gln.Functoriality.SmallRank.NumberFields.CharactersWithLocalConditions.InertiaLifting
import Gln.Functoriality.SmallRank.NumberFields.CharactersWithLocalConditions.InductiveStep
section

open scoped NumberField Matrix

namespace CharactersWithLocalConditions

theorem classical_to_adelic_eigenforms₂ : AutomorphicFormDictionary := fun P _ k N _ _ =>
  have := nf k
  ⟨unramAt_iff k P, splitAt_iff P⟩

theorem after91 : SplittingAndUnramifiedInCompositum := by
  intro F F' L E M S l hfd hl hS hF hE hM hμ hram hlS hlM ha hb
  have := nf F'
  have h1 : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → UnramAt P F' := fun P hP h g hg =>
    ha P hP h ⟨Ine_le_Dec P hg, Gal_anti hF (hlM P hP h hg)⟩
  have h2 : ∀ P : Ideal Zb, P.IsMaximal → ¬ (∃ p ∈ S, (p : Zb) ∈ P) → UnramAt P E :=
    fun P hP h g hg => by
      obtain ⟨p, hp, hpP⟩ := exists_prime_under P
      by_cases e : p = l
      · exact Gal_anti hE (hlM P hP (e ▸ hpP) hg)
      · have : UnramIn p L := by_contra fun h' => h ⟨p, hram p hp e h', hpP⟩
        exact Gal_anti (hE.trans hM) (this P hP hpP hg)
  refine ⟨fun P hP h g hg => ?_, fun P hP => ⟨fun g hg => ?_, fun h => ?_, fun h g hg => ?_⟩⟩
  · rw [Gal_sup]; exact ⟨hlM P hP h hg, h1 P hP h hg⟩
  · by_cases h : ∃ p ∈ S, (p : Zb) ∈ P
    · exact Gal_anti (hE.trans hM) (hb P hP (Or.inl h) ⟨Ine_le_Dec P hg.1, hg.2⟩)
    · exact h2 P hP h hg.1
  · have hlP : (l : Zb) ∉ P := fun h' => h.elim
      (fun ⟨p, hp, hpP⟩ => hlS (prime_unique hP.ne_top (hS p hp) hl hpP h' ▸ hp))
      (fun h => h (h1 P hP h'))
    refine ⟨fun g hg => Gal_anti (hE.trans hM) (hb P hP h hg), hlP, ?_⟩
    obtain ⟨φ, hφ⟩ := exists_frob F' P
    have : NeZero l := ⟨hl.ne_zero⟩
    obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Qb l
    have hζ' := hζ.toInteger_isPrimitiveRoot
    have h3 : φ • hζ.toInteger = hζ.toInteger := NumberField.RingOfIntegers.ext
      (mem_Gal.1 (hb P hP h ⟨frob_Dec hφ, hφ.1⟩) ζ (hμ ζ hζ.pow_eq_one))
    have h4 := hφ.2 hζ.toInteger
    rw [h3, ← neg_mem_iff, neg_sub] at h4
    have h5 := kummer_eq hlP (fun h => hP.ne_top (by
      rw [Ideal.eq_top_iff_one, ← hζ'.pow_eq_one]; exact P.pow_mem_of_mem h _ hl.pos))
      (by rw [← pow_mul, mul_comm, pow_mul, hζ'.pow_eq_one, one_pow]) h4
    rw [hζ'.eq_orderOf, ← (hζ'.isOfFinOrder hl.ne_zero).pow_eq_pow_iff_modEq, h5, pow_one]
  · push Not at h
    rw [Gal_sup]
    exact ⟨h.2 hg, h2 P hP (fun ⟨p, hp, h'⟩ => h.1 p hp h') hg⟩

theorem stepMem : StepMem := by
  intro A _ N _ x t ht hx h
  have h1 : x ∈ N := by
    rw [← QuotientGroup.eq_one_iff, ← orderOf_eq_one_iff]
    have h2 := orderOf_map_dvd (QuotientGroup.mk' N) x
    rw [hx] at h2
    refine (ht.eq_one_or_self_of_dvd _ h2).resolve_right fun e => h ?_
    rw [← e]; exact orderOf_dvd_natCard _
  exact ⟨h1, hx ▸ N.orderOf_dvd_natCard h1⟩

lemma fin_order {l : ℕ} [hl : Fact l.Prime] (c : (AlgebraicClosure (ZMod l))ˣ) :
    ∃ n : ℕ, n.Coprime l ∧ c ^ n = 1 := by
  let E := IntermediateField.adjoin (ZMod l) {(c : AlgebraicClosure (ZMod l))}
  have : FiniteDimensional (ZMod l) E :=
    IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral _)
  have : Finite E := Module.finite_of_finite (ZMod l)
  have := Fintype.ofFinite E
  have h1 := FiniteField.pow_card_sub_one_eq_one (IntermediateField.AdjoinSimple.gen (ZMod l) c.1)
    (fun h => c.ne_zero (congrArg Subtype.val h))
  refine ⟨Fintype.card E - 1, ?_, Units.ext (congrArg Subtype.val h1)⟩
  rw [Nat.coprime_comm, hl.out.coprime_iff_not_dvd]
  intro hd
  have h2 : l ∣ Fintype.card E := by
    rw [Module.card_eq_pow_finrank (K := ZMod l), ZMod.card]
    exact dvd_pow_self _ Module.finrank_pos.ne'
  have h3 := (Nat.dvd_sub_iff_right Fintype.card_pos h2).1 hd
  exact hl.out.one_lt.ne' (Nat.dvd_one.1 h3)

open Matrix.GeneralLinearGroup in
theorem step8GL : FrobeniusFixedGroupSandwichGL := by
  intro l h m hl F N Γ Γ₀ hh hm hF hN h1 h2 hirr hfin
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  have hq : 1 < l ^ h := Nat.one_lt_pow hh.ne' hl.out.one_lt
  refine step8 _ F N Γ Γ₀ l hl.out hfin h1 h2 (fun d hd => ?_) (fun d hd => ?_) (fun d hd => ?_)
    (fun g hg => ?_)
  · obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue (Matrix.toLin' d.val)
    have := (hirr (Module.End.eigenspace (Matrix.toLin' d.val) c) fun g hg w hw => by
      rw [Module.End.mem_eigenspace_iff, Matrix.toLin'_apply] at hw ⊢
      rw [Matrix.mulVec_mulVec, ← Units.val_mul, ← Subgroup.mem_centralizer_iff.1 hd g hg,
        Units.val_mul, ← Matrix.mulVec_mulVec, hw, Matrix.mulVec_smul]).resolve_left hc
    refine mem_center_iff_val_mem_range_scalar.2 ⟨c, Matrix.toLin'.injective ?_⟩
    refine LinearMap.ext fun w => ?_
    rw [Module.End.mem_eigenspace_iff.1 (this.ge Submodule.mem_top : w ∈ _)]
    ext i; simp [Matrix.mulVec_diagonal]
  · rw [center_eq_range_scalar] at hd ⊢
    obtain ⟨c, rfl⟩ := hd
    have hmap : ∀ z : (AlgebraicClosure (ZMod l))ˣ, (scalar (Fin m) z).val.map (· ^ l ^ h) =
        (scalar (Fin m) (z ^ l ^ h)).val := fun z => by
      ext i j; by_cases e : i = j <;> simp [scalar, e, Matrix.diagonal_pow, hl.out.ne_zero]
    have root : ∀ n : ℕ, 0 < n → ∀ c : (AlgebraicClosure (ZMod l))ˣ, ∃ z, z ^ n = c :=
      fun n hn c => by
        obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq c.1 hn
        exact ⟨Units.mk0 z (by rintro rfl; exact c.ne_zero (by rw [← hz, zero_pow hn.ne'])),
          Units.ext hz⟩
    rcases hF with hF | hF
    · obtain ⟨z, hz⟩ := root (l ^ h - 1) (by omega) c
      refine ⟨_, ⟨z, rfl⟩, ?_⟩
      rw [show F (scalar _ z) = scalar _ (z ^ l ^ h) from Units.ext (by rw [hF, hmap]),
        ← map_inv, ← map_mul, ← hz, inv_mul_eq_div, pow_sub _ hq.le, pow_one, div_eq_mul_inv]
    · obtain ⟨z, hz⟩ := root (l ^ h + 1) (by omega) c⁻¹
      refine ⟨_, ⟨z, rfl⟩, ?_⟩
      rw [show F (scalar _ z) = scalar _ (z⁻¹ ^ l ^ h) from Units.ext (by
          rw [hF, ← map_inv, hmap]; exact Matrix.diagonal_transpose _),
        ← map_inv, ← map_mul, ← pow_succ', inv_pow, hz, inv_inv]
  · rw [center_eq_range_scalar] at hd
    obtain ⟨c, rfl⟩ := hd
    obtain ⟨n, a, b⟩ := fin_order c
    exact ⟨n, a, by rw [← map_pow, b, map_one]⟩
  · obtain ⟨n, a, b⟩ := fin_order (det g)
    exact ⟨n, a, hN ▸ ⟨pow_mem (show g ∈ F.eqLocus (MonoidHom.id _) from hg) n,
      (by rw [map_pow, b] : det (g ^ n) = 1)⟩⟩

end CharactersWithLocalConditions
end
section

namespace CharactersWithLocalConditions

theorem main :
    SelmerGroupModPowersFinite ∧ (PoitouTate → Criterion) ∧ (Chebotarev → ExtensionWithPrescribedCompletions → PoitouTate → ExistsSolubleTotallyRealTower) ∧
    AutomorphicFormDictionary ∧ SplittingAndUnramifiedInCompositum ∧ DistinctEigenvaluesPermutedCyclically ∧ Clifford ∧ StepMem ∧ EqualNormWeightsInOrbit ∧ OrbitEvenOfNormalTwoSubgroup ∧ EvenSignChangeMovesVector ∧ ESixOrbitIndicesNotPrime ∧
    SymmetricOrbitPrimeLength ∧ TypeAIsogenyDiagramAutomorphism ∧ ProjectiveGroupOrderFieldBound ∧ FixedPointGroupSandwich ∧ FrobeniusFixedGroupSandwichGL ∧ CyclotomicSubgroupIndexBound :=
  ⟨vFinite, criterion_of_PT, lemma91, classical_to_adelic_eigenforms₂, after91, step1, clifford, stepMem, step5,
    step6even, step6D, step6E, step6A, step7q, step7n, step8, step8GL, step9⟩

end CharactersWithLocalConditions

end
