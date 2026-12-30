import Gln.ArtinConjecture.AllFields.Monodromy.PointsAndMoments
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Ring
noncomputable section
namespace ArtinAllFields.EF.LocalAtP.TrivialZeros₂.GreenLemma.ThickeningCoordinates
open ArtinSoluble ArtinSoluble.CA Filter IsLocalRing Iwasawa
variable {p : ℕ} [Fact p.Prime] {G O A : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] [CommRing O] [IsCNL O] [PComplete p O]
  [CommRing A] [IsCNL A] [PComplete p A] {χ : G →* Oˣ}

def IsSmallCharacter (χ : G →* Oˣ) : Prop := ∀ g, (χ g).1 - 1 ∈ maximalIdeal O

theorem IsSmallCharacter.map (h : IsSmallCharacter χ) (f : O →+* A) [IsLocalHom f] : IsSmallCharacter ((Units.map f.toMonoidHom).comp χ) := fun g => by simpa using map_nonunit f _ (h g)

variable (p) in
theorem IsSmallCharacter.small (h : IsSmallCharacter χ) : ArtinAllFields.Pt.Small p χ := ⟨maximalIdeal O, inferInstance, PComplete.mem_maximalIdeal p O, h⟩

theorem riemann {χ : G →* Aˣ} (h : ArtinAllFields.Pt.Small p χ) {J : Ideal A} (hp : (p : A) ∈ J) (m : ∀ g, (χ g).1 - 1 ∈ J) (e : ℕ) (θ : Iwasawa A G) :
    ∀ᶠ U : OpenSubgroup G in atBot, ∑ᶠ g : G ⧸ U.toSubgroup, (χ g.out).1 * (proj U θ).coeff g - ArtinAllFields.Pt.ofChr (.id A) χ θ ∈ J ^ e := by
  obtain ⟨I, _, le, a, b⟩ : ∃ I : Ideal A, IsAdicComplete I A ∧ I ≤ J ∧ (p : A) ∈ I ∧ ∀ g, (χ g).1 - 1 ∈ I :=
    ⟨_, h.complete, Ideal.span_le.2 (Set.insert_subset hp (Set.range_subset_iff.2 m)), Ideal.subset_span (.inl rfl), fun g => Ideal.subset_span (.inr ⟨g, rfl⟩)⟩
  have c := AdicCont.of_sub_one_mem a b
  obtain ⟨V, k⟩ := c e
  refine (eventually_le_atBot V).mono fun U l => Ideal.pow_right_mono le e (Ideal.Quotient.eq.1 ?_)
  have := Fintype.ofFinite (G ⧸ U.toSubgroup)
  rw [ArtinAllFields.Pt.ofChr_eq_eval _ I a c, mk_eval _ _ _ _ e U fun g n => k g (l n), finsum_eq_sum_of_fintype]
  generalize proj U θ = x
  have s : x = ∑ g : G ⧸ U.toSubgroup, MonoidAlgebra.single (g.out : G ⧸ U.toSubgroup) (x.coeff g) := by ext; simp
  conv_rhs => rw [s]
  simp only [map_sum, evalMod_single, RingHom.id_apply, mul_comm]

variable [Algebra O A] [IsLocalHom (algebraMap O A)]

theorem IsSmallCharacter.riemann (h : IsSmallCharacter χ) {M : Type} [AddCommGroup M] [Module O M] (l : A →ₗ[O] M) (e : ℕ) (θ : Iwasawa A G) : ∀ᶠ U : OpenSubgroup G in atBot,
    ∑ᶠ g : G ⧸ U.toSubgroup, (χ g.out).1 • l ((proj U θ).coeff g) - l (ArtinAllFields.Pt.ofChr (.id A) ((Units.map (algebraMap O A).toMonoidHom).comp χ) θ) ∈
      maximalIdeal O ^ e • LinearMap.range l := by
  refine (ThickeningCoordinates.riemann ((h.map (algebraMap O A)).small p) (J := (maximalIdeal O).map (algebraMap O A))
    (by simpa using Ideal.mem_map_of_mem (algebraMap O A) (PComplete.mem_maximalIdeal p O)) (fun g => by simpa using Ideal.mem_map_of_mem (algebraMap O A) (h g)) e θ).mono fun U k => ?_
  have := Fintype.ofFinite (G ⧸ U.toSubgroup)
  rw [← Submodule.map_top, ← Submodule.map_smul'', Ideal.smul_top_eq_map, Ideal.map_pow]
  refine ⟨_, k, ?_⟩
  simp only [finsum_eq_sum_of_fintype, map_sub, map_sum, ← l.map_smul, Algebra.smul_def]; rfl

theorem exists_below (sep : ∀ a : A, a ≠ 0 → ∃ l : A →ₗ[O] O, l a ≠ 0) {θ : Iwasawa A G} (ne : θ ≠ 0) : ∃ e : Iwasawa O G, e ≠ 0 ∧ ∀ χ : G →* Oˣ, IsSmallCharacter χ →
    ArtinAllFields.Pt.ofChr (.id O) χ e ≠ 0 → ArtinAllFields.Pt.ofChr (.id A) ((Units.map (algebraMap O A).toMonoidHom).comp χ) θ ≠ 0 := by
  obtain ⟨l, n⟩ := not_forall.1 (mt (eq_zero_of_forall_mapAdd (fun l : A →ₗ[O] O => l.toAddMonoidHom) (fun a z => not_not.1 fun n => (sep a n).elim fun l k => k (z l)) (x := θ)) ne)
  refine ⟨_, n, fun χ h => mt fun z => IsHausdorff.haus' (I := maximalIdeal O) _ fun e => SModEq.zero.2 ?_⟩
  obtain ⟨U, a, b⟩ := ((h.riemann l e θ).and (riemann (h.small p) (PComplete.mem_maximalIdeal p O) h e (mapAdd G l.toAddMonoidHom θ))).exists
  rw [z] at a
  simpa using Ideal.sub_mem _ (Ideal.mul_le_inf a).1 b

theorem exists_small_character_ne_zero [IsDomain O] [CharZero O] [IsMulTorsionFree G] {θ : Iwasawa O G} (ne : θ ≠ 0) : ∃ χ : G →* Oˣ, IsSmallCharacter χ ∧ ArtinAllFields.Pt.ofChr (.id O) χ θ ≠ 0 := by
  obtain ⟨d, ⟨E⟩⟩ := IsFiniteZpModule.exists_basis (p := p) G
  obtain ⟨F, rfl⟩ := (coords O E).symm.surjective θ
  obtain ⟨s, hs, mn⟩ := (measure (Finsupp.degree : (Fin d →₀ ℕ) → ℕ)).wf.has_min {s | MvPowerSeries.coeff s F ≠ 0}
    ((MvPowerSeries.ne_zero_iff_exists_coeff_ne_zero F).1 (by simpa using ne))
  obtain ⟨P, hP⟩ : ∃ P : MvPolynomial (Fin d) O, ∀ t, P.coeff t = if t.degree < s.degree + 1 then MvPowerSeries.coeff t F else 0 :=
    ⟨∑ t ∈ (Finsupp.finite_of_degree_le (σ := Fin d) s.degree).toFinset, MvPolynomial.monomial t (MvPowerSeries.coeff t F), by simp [CompatibilityTheory.MvPolynomial.coeff_sum, Nat.lt_succ_iff]⟩
  obtain ⟨x, hx⟩ : ∃ x, MvPolynomial.eval x P ≠ 0 := not_forall.1 fun z => hs (by simpa [MvPolynomial.funext (p := P) (q := 0) z] using (hP s).symm)
  have hom (c : O) : MvPolynomial.eval (fun i => c * x i) P = c ^ s.degree * MvPolynomial.eval x P := by
    simp only [CompatibilityTheory.MvPolynomial.eval_eq, Finset.mul_sum, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
    refine Finset.sum_congr rfl fun t m => ?_
    rw [CompatibilityTheory.MvPolynomial.mem_support_iff, hP, ite_ne_right_iff] at m
    rw [← show t.degree = s.degree from le_antisymm (Nat.le_of_lt_succ m.1) (not_lt.1 (mn t m.2))]; exact mul_left_comm ..
  by_contra! z
  have pm := PComplete.mem_maximalIdeal p O
  have (c : O) (m : c ∈ maximalIdeal O) (c0 : c ≠ 0) : c ∣ MvPolynomial.eval x P := by
    choose ξ a b using fun i => exists_char_padicInt (maximalIdeal O) pm (b := 1 + c * x i) (by rw [add_sub_cancel_left]; exact Ideal.mul_mem_right _ _ m)
    obtain ⟨χ, hχ⟩ : ∃ χ : G →* Oˣ, ∀ g, χ g = ∏ i, ξ i (.ofAdd ((E g).toAdd i)) :=
      ⟨.mk' (fun g => ∏ i, ξ i (.ofAdd ((E g).toAdd i))) (by simp [Finset.prod_mul_distrib]), fun _ => rfl⟩
    have sm : IsSmallCharacter χ := fun g => by
      simp only [← Ideal.Quotient.mk_eq_one_iff_sub_mem] at a ⊢
      simp only [hχ, Units.coe_prod, map_prod, a, Finset.prod_const_one]
    obtain ⟨φ, e⟩ : ∃ φ : MvPowerSeries (Fin d) O →+* O, ∀ θ, φ (coords O E θ) = ArtinAllFields.Pt.ofChr (.id O) χ θ := ⟨RingHom.comp (ArtinAllFields.Pt.ofChr (.id O) χ) (coords O E).symm.toRingHom, by simp⟩
    have φC (a) : φ (MvPowerSeries.C a) = a := by simpa [MvPowerSeries.algebraMap_apply] using e (algebraMap O _ a)
    have φX (i) : φ (.X i) = c * x i := by
      have := e (of O (E.symm (.ofAdd (Pi.single i 1))))
      rw [coords_of_basis, ArtinAllFields.Pt.ofChr_of _ (sm.small p), hχ, Fintype.prod_eq_single i (by simp +contextual)] at this
      simpa [b] using this
    have φP (P : MvPolynomial (Fin d) O) : φ P = MvPolynomial.eval (fun i => c * x i) P := by
      induction P using MvPolynomial.induction_on with
      | C a => simp [φC]
      | add _ _ a b => simp [a, b]
      | mul_X _ _ a => simp [a, φX]
    have le : ((⊥ : Ideal O).comap (MvPowerSeries.constantCoeff (σ := Fin d))).map φ ≤ .span {c} := Ideal.map_le_iff_le_comap.2 fun f k => by
      have := Iwasawa.Adic.sub_C_mem f
      rw [show MvPowerSeries.constantCoeff f = 0 from k, map_zero, sub_zero] at this
      refine Ideal.span_le.2 (Set.range_subset_iff.2 fun i => ?_) this
      exact Ideal.mem_comap.2 (Ideal.mem_span_singleton.2 ⟨_, φX i⟩)
    have := pow_le_comap le (s.degree + 1) ((Iwasawa.Adic.mem_pow_iff ⊥ _ ((P : MvPowerSeries (Fin d) O) - F)).2 fun t => by
      rw [map_sub, CompatibilityTheory.MvPolynomial.coeff_coe, hP]
      split_ifs with l
      exacts [by simp, by simp [Nat.sub_eq_zero_of_le (not_lt.1 l)]])
    rwa [Ideal.mem_comap, map_sub, φP, ← (coords O E).apply_symm_apply F, e, z χ sm, sub_zero, hom, Ideal.span_singleton_pow, Ideal.mem_span_singleton, pow_succ,
      mul_dvd_mul_iff_left (pow_ne_zero _ c0)] at this
  refine hx (IsHausdorff.haus' (I := maximalIdeal O) _ fun e => SModEq.zero.2 ?_)
  rw [smul_eq_mul, Ideal.mul_top]
  exact Ideal.mem_of_dvd _ (dvd_of_mul_right_dvd (this (p ^ e * p) (Ideal.mul_mem_left _ _ pm) (by simp [NeZero.ne]))) (Ideal.pow_mem_pow pm e)

end ArtinAllFields.EF.LocalAtP.TrivialZeros₂.GreenLemma.ThickeningCoordinates
