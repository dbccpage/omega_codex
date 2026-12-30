import Gln.ArtinConjecture.AllFieldsProofs.EveryField.Automorphy.SatakeParameters.IsobaricSumStatement
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.EfAuto
open NumberField Polynomial

theorem finite_places_containing_p (p : ℕ) [hp : Fact p.Prime] (K : DworkFamily.St.Fld) [NumberField K] :
    {w : AdelicSymplecticBasics.Pl K | (p : 𝓞 K) ∈ w.asIdeal}.Finite := by
  have h0 : (p : 𝓞 K) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  have hI : Ideal.span {(p : 𝓞 K)} ≠ 0 := by
    rw [Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]; exact h0
  refine (Ideal.finite_factors hI).subset ?_
  intro w hw
  show w.asIdeal ∣ Ideal.span {(p : 𝓞 K)}
  rw [Ideal.dvd_iff_le, Ideal.span_singleton_le_iff_mem]
  exact hw

theorem natCast_mem_under_iff (p : ℕ) (K : DworkFamily.St.Fld) [NumberField K] (P : Ideal DworkFamily.St.Zb) :
    (p : 𝓞 K) ∈ P.under (𝓞 K) ↔ (p : DworkFamily.St.Zb) ∈ P := by
  simp only [Ideal.under, Ideal.mem_comap, map_natCast]

theorem placeNorm_ne_zero (K : DworkFamily.St.Fld) [NumberField K] (v : AdelicSymplecticBasics.Pl K) : (SymplecticTransfer.qv v : ℂ) ≠ 0 := by
  have h : Ideal.absNorm v.asIdeal ≠ 0 := by
    rw [Ne, Ideal.absNorm_eq_zero_iff]; exact v.ne_bot
  unfold SymplecticTransfer.qv
  exact_mod_cast h

theorem mul_cpow_neg_mul_cpow (q w : ℂ) (hq : q ≠ 0) (a : ℂ) : a * q ^ (-w) * q ^ w = a := by
  have h : q ^ w ≠ 0 := by
    rw [Ne, Complex.cpow_eq_zero_iff]; exact fun h => hq h.1
  rw [Complex.cpow_neg, mul_assoc, inv_mul_cancel₀ h, mul_one]

theorem galoisRep_map_inv {p m : ℕ} [Fact p.Prime] (K : DworkFamily.St.Fld) (r : DworkFamily.St.Rep p m) (hr : DworkFamily.St.IsRep K r)
    (g : DworkFamily.St.AbsGaloisRat) (hg : g ∈ DworkFamily.St.Gal K) : r g⁻¹ = (r g)⁻¹ := by
  have h1 : r 1 = 1 := by
    have h := hr.1 1 (one_mem _) 1 (one_mem _)
    rw [mul_one] at h
    exact mul_left_cancel (h.symm.trans (mul_one (r 1)).symm)
  have h2 := hr.1 g hg g⁻¹ (inv_mem hg)
  rw [mul_inv_cancel, h1] at h2
  exact (inv_eq_of_mul_eq_one_right h2.symm).symm

theorem inv_mem_charpoly_roots_of_inv {F : Type} [Field F] {m : ℕ} (A : GL (Fin m) F) (b : F)
    (hb : b ∈ (A⁻¹ : GL (Fin m) F).val.charpoly.roots) : b⁻¹ ∈ A.val.charpoly.roots := by
  rw [Polynomial.mem_roots (Matrix.charpoly_monic _).ne_zero] at hb ⊢
  rw [← Matrix.mem_spectrum_iff_isRoot_charpoly] at hb ⊢
  have h : b ∈ (spectrum F (A : Matrix (Fin m) (Fin m) F))⁻¹ := by rw [spectrum.map_inv]; exact hb
  exact Set.mem_inv.mp h

theorem Step5JPsum {α β : Type} [AddCommMonoid β] (l : List α) (h : α → β) :
    ∑ i : Fin l.length, h (l.get i) = (l.map h).sum := by
  rw [← List.sum_ofFn]
  congr 1
  show List.ofFn (h ∘ l.get) = _
  rw [← List.map_ofFn, List.ofFn_get]


theorem step5J_holds : Step5J := by
  intro hUnit hTwist hForm hCard hFrob hEsymm p _ D n ι K _ _ r hι hKeq hRep hUnr hPure hIso
  classical
  have hA : AboveP p K (finite_places_containing_p p K).toFinset := by
    intro w hw hpw
    exact hw ((Set.Finite.mem_toFinset _).mpr hpw)
  have hoff : ∀ (v : AdelicSymplecticBasics.Pl K) (P : Ideal DworkFamily.St.Zb), (p : DworkFamily.St.Zb) ∉ P → v.asIdeal = P.under (𝓞 K) →
      v ∉ (finite_places_containing_p p K).toFinset := by
    intro v P hpP hv hvS
    have h1 : (p : 𝓞 K) ∈ v.asIdeal := by
      have h2 := (Set.Finite.mem_toFinset _).mp hvS
      exact h2
    rw [hv, natCast_mem_under_iff] at h1
    exact hpP h1
  have hI := hIso _ hA
  unfold ArtinGalois.RCt.IsIsobaricSystem at hI
  obtain ⟨B, -, hrank, -, hB⟩ := hI
  have hfrob : ∀ (v : AdelicSymplecticBasics.Pl K) (P : Ideal DworkFamily.St.Zb) (g : DworkFamily.St.AbsGaloisRat), P.IsMaximal → (p : DworkFamily.St.Zb) ∉ P →
      v.asIdeal = P.under (𝓞 K) → DworkFamily.St.IsFrob K P g →
      ∃ P' : Ideal DworkFamily.St.Zb, P'.IsMaximal ∧ (p : DworkFamily.St.Zb) ∉ P' ∧ v.asIdeal = P'.under (𝓞 K) ∧
        DworkFamily.St.IsFrob K P' (chosenArithmeticFrobenius K v) := by
    intro v P g hP hpP hv hg
    obtain ⟨P', hP', hv', hg'⟩ : ∃ P' : Ideal DworkFamily.St.Zb, P'.IsMaximal ∧ v.asIdeal = P'.under (𝓞 K) ∧
        DworkFamily.St.IsFrob K P' (chosenArithmeticFrobenius K v) :=
      Classical.epsilon_spec (p := fun g => ∃ P : Ideal DworkFamily.St.Zb, P.IsMaximal ∧ v.asIdeal = P.under (𝓞 K) ∧
        DworkFamily.St.IsFrob K P g) ⟨g, P, hP, hv, hg⟩
    refine ⟨P', hP', ?_, hv', hg'⟩
    intro hpP'
    rw [← natCast_mem_under_iff p K, ← hv', hv, natCast_mem_under_iff p K] at hpP'
    exact hpP hpP'
  have hsat : ∀ v : AdelicSymplecticBasics.Pl K, v ∉ (finite_places_containing_p p K).toFinset → AutomorphicTensorProduct.satI B v =
      ((((r (chosenArithmeticFrobenius K v)⁻¹).val.charpoly.roots).map ι).map fun a =>
        a * ((SymplecticTransfer.qv v : ℂ) ^ (-((((n + 1 : ℕ) : ℂ) - 1) / 2)))) := by
    intro v hv
    obtain ⟨hsph, hc⟩ := hB v hv
    apply hEsymm (n + 1)
    · unfold AutomorphicTensorProduct.satI
      rw [Multiset.card_bind, ← hrank]
      unfold AutomorphicTensorProduct.rank
      congr 1
      apply Multiset.map_congr rfl
      intro π hπ
      exact hCard K π.rk π.f v π.2 (hsph π hπ)
    · rw [Multiset.card_map, Multiset.card_map,
        (Polynomial.splits_iff_card_roots).mp (IsAlgClosed.splits _), Matrix.charpoly_natDegree_eq_dim,
        Fintype.card_fin]
    · intro k hk
      have h := hc k hk
      unfold cGal UnitaryTraceFormula.ev at h
      refine (mul_left_cancel₀ ?_ h).symm
      rw [Ne, Complex.cpow_eq_zero_iff]
      exact fun h' => placeNorm_ne_zero K v h'.1

  let τ : AutomorphicTensorProduct.CF K → AutomorphicTensorProduct.CF K := fun π => ⟨⟨π.rk, π.f.twAbs (-((((n + 1 : ℕ) : ℂ) - 1) / 2))⟩, π.2⟩
  have htw : ∀ π ∈ B, ∀ v : AdelicSymplecticBasics.Pl K, v ∉ (finite_places_containing_p p K).toFinset → ((τ π).f.loc v).Sph ∧
      AutomorphicTensorProduct.sat ((τ π).f.loc v) = (AutomorphicTensorProduct.sat (π.f.loc v)).map
        (· * (SymplecticTransfer.qv v : ℂ) ^ (-(-((((n + 1 : ℕ) : ℂ) - 1) / 2)))) :=
    fun π hπ v hv => hTwist K π.rk π.f _ v π.2 ((hB v hv).1 π hπ)
  have e4 : ∀ (v : AdelicSymplecticBasics.Pl K) (x : ℂ), x * (SymplecticTransfer.qv v : ℂ) ^ (-((((n + 1 : ℕ) : ℂ) - 1) / 2)) *
      (SymplecticTransfer.qv v : ℂ) ^ (-(-((((n + 1 : ℕ) : ℂ) - 1) / 2))) = x := by
    intro v x; rw [neg_neg]; exact mul_cpow_neg_mul_cpow _ _ (placeNorm_ne_zero K v) x
  unfold ArtinAllFields.EF.EveryFieldAutomorphy.Matched
  by_cases h0 : ∃ (v0 : AdelicSymplecticBasics.Pl K) (P0 : Ideal DworkFamily.St.Zb) (g0 : DworkFamily.St.AbsGaloisRat), P0.IsMaximal ∧ (p : DworkFamily.St.Zb) ∉ P0 ∧
      v0.asIdeal = P0.under (𝓞 K) ∧ DworkFamily.St.IsFrob K P0 g0
  swap
  ·
    refine ⟨⟨0, Fin.elim0, Fin.elim0⟩, fun P v hP hpP hv => ?_⟩
    unfold ArtinGalois.Aut.Matches ArtinGalois.Aut.IsobaricHasSatakeParameter RamanujanSelberg.RealIsobaricSum.Unitary
    refine ⟨fun i => Fin.elim0 i, hP, hv, hUnr P hP hpP, 0, ⟨Fin.elim0, fun i => Fin.elim0 i, ?_⟩,
      fun g hg => (h0 ⟨v, P, g, hP, hpP, hv, hg⟩).elim⟩
    simp
  obtain ⟨v0, P0, g0, hP0, hpP0, hv0, hg0⟩ := h0
  have hv0S := hoff v0 P0 hpP0 hv0
  obtain ⟨Q0, hQ0, hpQ0, -, hfQ0⟩ := hfrob v0 P0 g0 hP0 hpP0 hv0 hg0
  have hU : ∀ π ∈ B, (τ π).f.Unitary := by
    intro π hπ
    obtain ⟨hs, he⟩ := htw π hπ v0 hv0S
    apply hUnit K (τ π) v0 hs
    intro a ha
    rw [he, Multiset.mem_map] at ha
    obtain ⟨c, hc, rfl⟩ := ha
    have hc' : c ∈ AutomorphicTensorProduct.satI B v0 := Multiset.mem_bind.mpr ⟨π, hπ, hc⟩
    rw [hsat v0 hv0S, Multiset.mem_map] at hc'
    obtain ⟨d, hd, rfl⟩ := hc'
    rw [Multiset.mem_map] at hd
    obtain ⟨b, hb, rfl⟩ := hd
    rw [e4 v0]
    rw [galoisRep_map_inv K r hRep _ hfQ0.1] at hb
    have hb' := inv_mem_charpoly_roots_of_inv (r (chosenArithmeticFrobenius K v0)) b hb
    have h := hPure Q0 hQ0 hpQ0 (chosenArithmeticFrobenius K v0) hfQ0 b⁻¹ hb'
    rw [map_inv₀, norm_inv] at h
    exact inv_eq_one.mp h
  have hF : ∀ π ∈ B, ∃ f : RamanujanSelberg.Form K, f.n = (τ π).rk ∧ ∀ v : RamanujanSelberg.Pl K, ((τ π).f.loc v).Sph →
      ∃ ψ ∈ ArtinGalois.Aut.SatakeSpan f.φ, ψ ≠ 0 ∧ RamanujanSelberg.Sat v ψ (AutomorphicTensorProduct.sat ((τ π).f.loc v)) :=
    fun π hπ => hForm K (τ π) (hU π hπ)
  have hmem : ∀ i : Fin B.toList.length, B.toList.get i ∈ B :=
    fun i => Multiset.mem_toList.mp (List.get_mem _ i)
  refine ⟨⟨B.toList.length, fun i => Classical.choose (hF (B.toList.get i) (hmem i)), fun _ => 0⟩,
    fun P v hP hpP hv => ?_⟩
  have hvS := hoff v P hpP hv
  unfold ArtinGalois.Aut.Matches ArtinGalois.Aut.IsobaricHasSatakeParameter RamanujanSelberg.RealIsobaricSum.Unitary
  refine ⟨fun _ => rfl, hP, hv, hUnr P hP hpP, ((r (chosenArithmeticFrobenius K v)⁻¹).val.charpoly.roots).map ι, ?_, ?_⟩
  · refine ⟨fun i => AutomorphicTensorProduct.sat ((τ (B.toList.get i)).f.loc v), fun i => ?_, ?_⟩
    · exact (Classical.choose_spec (hF (B.toList.get i) (hmem i))).2 v (htw _ (hmem i) v hvS).1
    · have e2 : ∀ i : Fin B.toList.length,
          Multiset.map (fun z => z * ((RamanujanSelberg.q v ^ (-(0 : ℝ)) : ℝ) : ℂ)) (AutomorphicTensorProduct.sat ((τ (B.toList.get i)).f.loc v)) =
          (AutomorphicTensorProduct.sat ((B.toList.get i).f.loc v)).map
            (· * (SymplecticTransfer.qv v : ℂ) ^ (-(-((((n + 1 : ℕ) : ℂ) - 1) / 2)))) := by
        intro i
        rw [(htw _ (hmem i) v hvS).2, neg_zero, Real.rpow_zero, Complex.ofReal_one]
        simp only [mul_one, Multiset.map_id']
      rw [Finset.sum_congr rfl (fun i _ => e2 i), Step5JPsum B.toList
        (fun π => (AutomorphicTensorProduct.sat (π.f.loc v)).map (· * (SymplecticTransfer.qv v : ℂ) ^ (-(-((((n + 1 : ℕ) : ℂ) - 1) / 2)))))]
      rw [← Multiset.sum_coe, ← Multiset.map_coe, Multiset.coe_toList]
      have e5 : (B.map fun π => (AutomorphicTensorProduct.sat (π.f.loc v)).map
          (· * (SymplecticTransfer.qv v : ℂ) ^ (-(-((((n + 1 : ℕ) : ℂ) - 1) / 2))))).sum =
          (AutomorphicTensorProduct.satI B v).map (· * (SymplecticTransfer.qv v : ℂ) ^ (-(-((((n + 1 : ℕ) : ℂ) - 1) / 2)))) := by
        unfold AutomorphicTensorProduct.satI
        rw [Multiset.map_bind]
        rfl
      rw [e5, hsat v hvS, Multiset.map_map]
      simp only [Function.comp_def, e4 v, Multiset.map_id']
  · intro g hg
    obtain ⟨Q, hQ, hpQ, hvQ, hfQ⟩ := hfrob v P g hP hpP hv hg
    rw [hFrob p K (n + 1) r P Q g (chosenArithmeticFrobenius K v) hP hQ hRep (by rw [← hv, hvQ]) (hUnr P hP hpP) (hUnr Q hQ hpQ) hg hfQ]
    have e1 : ∀ b : PadicAlgCl p, Polynomial.map ι.symm.toRingHom (X - C (ι b)) = X - C b := by
      intro b; simp
    rw [Polynomial.map_multiset_prod, Multiset.map_map, Multiset.map_map]
    simp only [Function.comp_def, e1]
    exact (Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq (Matrix.charpoly_monic _)
      ((Polynomial.splits_iff_card_roots).mp (IsAlgClosed.splits _))).symm

end ArtinAllFieldsProofs.EfAuto
