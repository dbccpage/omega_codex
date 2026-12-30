import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Pole.Chart
open scoped Matrix
noncomputable section
namespace ArtinAllFields.EF.MC.CohomologyPosition
open ArtinSoluble ArtinSoluble.L ArtinSoluble.L.Blk ArtinSoluble.CA IsLocalRing Filter Topology
variable {p : ℕ} [Fact p.Prime] {K : PField p} [FiniteDimensional ℚ_[p] K] {ι Λ A : Type} [Fintype ι] [DecidableEq ι] [CommRing Λ] [IsCNL Λ]
  [CommRing A] [IsCNL A] {t : Bool} {j : Unr p →+* Λ} {f : Λ →+* A} {r : MatRep K.fixingSubgroup ι Λ} {T : Λ}

theorem Ch.le_radical {A : Type} [CommRing A] [IsDomain A] [IsNoetherianRing A] [IsLocalRing A] {a : A} (a0 : a ≠ 0)
    (h : ∀ Q : Ideal A, Q.IsPrime → Q ≠ ⊥ → a ∈ Q) {I : Ideal A} (ne : I ≠ ⊥) : maximalIdeal A ≤ I.radical := by
  have min {Q I : Ideal A} [Q.IsPrime] (h : Q.height ≤ 1) (ne : I ≠ ⊥) (le : I ≤ Q) : Q ∈ I.minimalPrimes :=
    Ideal.mem_minimalPrimes_of_height_eq le (h.trans (by simpa [Order.one_le_iff_ne_zero, Ideal.height_eq_zero_iff_eq_bot]))
  have fin : {Q : Ideal A | Q.IsPrime ∧ Q.height ≤ 1}.Finite := ((Ideal.finite_minimalPrimes_of_isNoetherianRing A (.span {a})).insert ⊥).subset
    fun Q ⟨q, t⟩ => or_iff_not_imp_left.2 fun n => min t (by simpa) (by simpa using h Q q n)
  obtain ⟨Q, ⟨q, t⟩, le⟩ := (Ideal.subset_union_prime_finite (f := id) (I := maximalIdeal A) fin ⊥ ⊥ fun _ h _ _ => h.1).1 fun x m => by
    obtain ⟨Q, h, -⟩ := Ideal.exists_minimalPrimes_le ((Ideal.span_singleton_le_iff_mem (maximalIdeal A)).2 m)
    exact Set.mem_biUnion (x := Q) ⟨h.1.1, Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes _ _ h⟩ (h.1.2 (Ideal.mem_span_singleton_self x))
  rw [Ideal.radical_eq_sInf]
  refine le_sInf fun P h => ?_
  have l := (le_maximalIdeal h.2.ne_top).trans le
  exact le.trans ((min t ne (h.1.trans l)).2 h.symm l)

theorem Ch.exists_ideal {B : Type} [CommRing B] [IsNoetherianRing B] (F : Λ →+* B) (u : IsUnit (F T)) (frac : ∀ b, ∃ (k : ℕ) (c : Λ), b * F T ^ k = F c)
    {a : B} (ne : a ≠ 0) : ∃ I : Ideal B, a ∉ I ∧ maximalIdeal Λ ≤ (Ideal.span {T} ⊔ I.comap F).radical := by
  obtain ⟨M, max, le⟩ := (Ideal.torsionOf B B a).exists_le_maximal (by simpa)
  obtain ⟨m, hm⟩ : ∃ m : ℕ, a ∉ M ^ m := by
    by_contra! h
    obtain ⟨r, e⟩ := (M.mem_iInf_smul_pow_eq_bot_iff a).1 (by simpa)
    exact max.isPrime.one_notMem ((M.sub_mem_iff_left r.2).1 (le (by rw [Ideal.mem_torsionOf_iff, sub_smul, e, one_smul, sub_self])))
  have s := Ideal.Quotient.mk_surjective (I := M.comap F)
  have := IsLocalRing.of_surjective' _ s
  have := IsLocalHom.of_surjective _ s
  have T0 : Ideal.Quotient.mk (M.comap F) T ≠ 0 := fun h => max.ne_top (M.eq_top_of_isUnit_mem (Ideal.mem_comap.1 (Ideal.Quotient.eq_zero_iff_mem.1 h)) u)
  have k := Ch.le_radical T0 (fun Q prime ne => ?_) (mt Ideal.span_singleton_eq_bot.1 T0)
  · refine ⟨_, hm, fun b hb => ?_⟩
    obtain ⟨n, hn⟩ := k (map_nonunit (Ideal.Quotient.mk _) b hb)
    obtain ⟨c, hc⟩ := s.exists.1 (Ideal.mem_span_singleton.1 hn)
    rw [← map_pow, ← map_mul, Ideal.Quotient.eq] at hc
    rw [← Ideal.mk_ker (I := M ^ m), RingHom.comap_ker]
    exact Ch.mem_radical (n := n) (b := c) ⟨m, Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.pow_mem_pow (I := M) hc m)⟩
  obtain ⟨b, hb, ne⟩ := s.exists.1 (Q.ne_bot_iff.1 ne)
  obtain ⟨v, i, hi, e⟩ := max.exists_inv (x := F b) fun h => ne (Ideal.Quotient.eq_zero_iff_mem.2 h)
  obtain ⟨k, c, q⟩ := frac v
  refine prime.mem_of_pow_mem k ?_
  rw [← map_pow, (Ideal.Quotient.eq (x := T ^ k) (y := c * b)).2, map_mul]
  · exact Q.mul_mem_left _ hb
  rw [Ideal.mem_comap, show F (T ^ k - c * b) = F T ^ k * i by rw [map_sub, map_pow, map_mul, ← q]; linear_combination -F T ^ k * e]
  exact M.mul_mem_left _ hi

variable (f) in
def BanachPoint.LiesOnNeighbourhood (x : BanachPoint j T) (n : ℕ) : Prop := ∀ a, f a ∈ Ring.jacobson A ^ (n + 1) → x.e a = 0

theorem separate (char : (p : A) ∈ nonunits A) (m : T ∈ nonunits Λ) (u : IsUnit (f T)) {n : ℕ} (k : ℕ) {a : Λ}
    (h : ∀ x : BanachPoint j T, x.Close f k → x.LiesOnNeighbourhood f n → x.e a = 0) : f a ∈ maximalIdeal A ^ (n + 1) := by
  obtain ⟨B, _, _, F, u, frac, ker⟩ : ∃ (B : Type) (_ : CommRing B) (_ : IsNoetherianRing B) (F : Λ →+* B), IsUnit (F T) ∧
      (∀ b, ∃ (k : ℕ) (c : Λ), b * F T ^ k = F c) ∧ ∀ a, F a = 0 ↔ f a ∈ maximalIdeal A ^ (n + 1) := by
    obtain ⟨φ, e⟩ : ∃ φ : Localization.Away T →+* _, ∀ a, φ (algebraMap Λ _ a) = (Ideal.Quotient.mk (maximalIdeal A ^ (n + 1))).comp f a :=
      ⟨_, IsLocalization.Away.lift_eq T (by exact u.map (Ideal.Quotient.mk _))⟩
    refine ⟨_, inferInstance, inferInstance, (Ideal.Quotient.mk (RingHom.ker φ)).comp (algebraMap _ _), (IsLocalization.Away.algebraMap_isUnit T).map (Ideal.Quotient.mk _),
      Ideal.Quotient.mk_surjective.forall.2 fun b => (IsLocalization.Away.surj T b).imp fun _ => .imp fun _ => congrArg (Ideal.Quotient.mk _), fun a => ?_⟩
    simp only [RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem, RingHom.mem_ker, e]
  rw [← ker]; by_contra ne
  obtain ⟨I, ha, dim⟩ := Ch.exists_ideal F u frac ne
  have := (Ideal.Quotient.nontrivial_iff (I := I)).2 (by rintro rfl; exact ha trivial)
  obtain ⟨x, π, i, e, -, cl⟩ := Ch.exists_of j (f := f) (F := (Ideal.Quotient.mk I).comp F) char m (u.map (Ideal.Quotient.mk I))
    (fun b hb => IsNilpotent.map (r := F b) ⟨n + 1, by rw [← map_pow, ker, map_pow]; exact Ideal.pow_mem_pow hb _⟩ (Ideal.Quotient.mk I)) (by rwa [← RingHom.comap_ker, Ideal.mk_ker]) k
  have := e a
  rw [h x cl fun b hb => i (by simp [e, (ker b).2 (ringJacobson_eq_maximalIdeal A ▸ hb)]), map_zero] at this
  exact ha (Ideal.Quotient.eq_zero_iff_mem.1 this.symm)

end ArtinAllFields.EF.MC.CohomologyPosition
