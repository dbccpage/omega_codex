import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.IsobaricEigensystems.RegularAlgebraicForm
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
open scoped NumberField Topology Classical
open NumberField IsDedekindDomain Filter AutomorphicRepresentationsGL
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicCohomology (cohomologyBottomDegree)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace ArtinGaloisProofs.l1c

section
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] [IsTotallyComplex E]

theorem member_sum (F₀ : CharactersWithLocalConditions.Fld) [NumberField F₀] [IsCMField F₀] (hA : ArtinGalois.RCt.A2i) (hP : ArtinGalois.RCt.ParDAll)
    (σ : ℂ ≃+* ℂ) {N : ℕ} (hN : Odd N) (π : AutomorphicTensorProduct.CF E) (hm : π.rk ≤ N)
    (hR : (π.f.twAbs (((N : ℂ) - π.rk) / 2)).IsRegularAlgebraic) :
    ∃ L : Multiset (AutomorphicTensorProduct.CF E × ℝ), 1 ≤ L.card ∧ (∀ p ∈ L, p.1.f.Unitary) ∧
      ∀ᶠ v in cofinite, (∀ p ∈ L, (p.1.f.loc v).Sph) ∧ (AutomorphicTensorProduct.sat (π.f.loc v)).map σ =
        L.bind fun p => (AutomorphicTensorProduct.sat (p.1.f.loc v)).map fun a : ℂ => a * (((SymplecticTransfer.qv v) ^ (-p.2) : ℝ) : ℂ) := by
  set t : ℂ := ((N : ℂ) - π.rk) / 2 with ht
  let P : AutomorphicTensorProduct.CF E := AutomorphicTensorProduct.cf (π.f.twAbs t) π.2
  have hae : ∀ᶠ v in cofinite, ∀ x ∈ ({π, P} : AutomorphicTensorProduct.Isob E), (x.f.loc v).Sph := BaseChangeAndInduction.ae_sph BaseChangeAndInduction.Main.glob _
  have hfin := Filter.eventually_cofinite.1 hae
  obtain ⟨A, hr, hrk, -, hA'⟩ := cusp_conj F₀ hA hP π.2 (π.f.twAbs t) hR σ hfin.toFinset
    (fun w hw => (by simpa using hw : ∀ x ∈ ({π, P} : AutomorphicTensorProduct.Isob E), (x.f.loc w).Sph) P (by simp))
  choose u x hu hs using fun ρ : AutomorphicTensorProduct.CF E => unit_sat ρ
  refine ⟨A.map fun ρ => (u ρ, x ρ - ((N : ℝ) - π.rk) / 2), by simpa using hr, ?_, ?_⟩
  · intro p hp
    obtain ⟨ρ, -, rfl⟩ := Multiset.mem_map.1 hp
    exact hu ρ
  filter_upwards [hfin.eventually_cofinite_notMem, (Filter.eventually_all_finset A.toFinset).2 fun ρ _ => hs ρ] with v hv hva
  have hv' : v ∉ hfin.toFinset := by simpa using hv
  have hsp : ∀ x ∈ ({π, P} : AutomorphicTensorProduct.Isob E), (x.f.loc v).Sph := by simpa using hv
  obtain ⟨sA, hc⟩ := hA' v hv'
  refine ⟨fun p hp => by
    obtain ⟨ρ, hρ, rfl⟩ := Multiset.mem_map.1 hp
    exact (hva ρ (Multiset.mem_toFinset.2 hρ)).1, ?_⟩
  have sP := hsp P (by simp)
  have sπ := hsp π (by simp)
  have hq : (SymplecticTransfer.qv v : ℂ) ^ t = (Real.sqrt (SymplecticTransfer.qv v) : ℂ) ^ (N - π.rk) := by
    rw [← sqrt_pow, ht, Nat.cast_sub hm]
  have q0 : (SymplecticTransfer.qv v : ℂ) ≠ 0 := by exact_mod_cast (SymplecticTransfer.residueCard_pos₃ v).ne'
  have eπ : AutomorphicTensorProduct.sat (π.f.loc v) =
      (AutomorphicTensorProduct.sat ((π.f.twAbs t).loc v)).map (· * (Real.sqrt (SymplecticTransfer.qv v) : ℂ) ^ (N - π.rk)) := by
    rw [AutomorphicTensorProduct.sat_twAbs CyclicBaseChange.Top.inn π.2 t sπ sP, Multiset.map_map, ← hq]
    conv_lhs => rw [← Multiset.map_id' (AutomorphicTensorProduct.sat (π.f.loc v))]
    refine Multiset.map_congr rfl fun a _ => ?_
    simp only [Function.comp]
    rw [mul_comm _ a, mul_assoc, ← Complex.cpow_add _ _ q0, neg_add_cancel, Complex.cpow_zero, mul_one]
  rw [eπ, conj_member σ N π.rk hN hm v _ (AutomorphicTensorProduct.satI A v) (sat_n _ π.2 sP)
    (by rw [AutomorphicTensorProduct.card_isobaricSatake_of_spherical CyclicBaseChange.Top.inn sA, hrk]) (fun k hk => by
      have h := hc k hk
      simp only [if_pos (And.intro hv' (Finset.mem_Icc.1 hk))] at h
      exact h)]
  rw [AutomorphicTensorProduct.satI, Multiset.map_bind, Multiset.bind_map]
  refine Multiset.bind_congr fun ρ hρ => ?_
  rw [(hva ρ (Multiset.mem_toFinset.2 hρ)).2, Multiset.map_map]
  refine Multiset.map_congr rfl fun a _ => ?_
  simp only [Function.comp]
  rw [mul_assoc]
  congr 1
  rw [← Complex.ofReal_pow, ← Complex.ofReal_mul, Real.sqrt_eq_rpow, ← Real.rpow_natCast,
    ← Real.rpow_mul (SymplecticTransfer.residueCard_pos₃ v).le, ← Real.rpow_add (SymplecticTransfer.residueCard_pos₃ v), Nat.cast_sub hm]
  congr 2
  ring

end

theorem isTotallyComplex_of_le₁₀ {k K : CharactersWithLocalConditions.Fld} [NumberField k] [NumberField K] [IsTotallyComplex k] (h : k ≤ K) :
    IsTotallyComplex K := by
  refine ⟨fun w => InfinitePlace.not_isReal_iff_isComplex.1 fun hw => ?_⟩
  exact InfinitePlace.not_isReal_iff_isComplex.2 (IsTotallyComplex.isComplex (w.comap (IntermediateField.inclusion h).toRingHom))
    (hw.comap _)

open ArtinGalois.Fam ArtinGalois.CohomologicalHeckeSystems in
theorem main {B : Base} (D : Datum B) : ArtinGalois.CuspidalCohomologyInputs.L1c D := by
  intro hA hP hL f hn hf hra τ
  have hTC : IsTotallyComplex D.K := isTotallyComplex_of_le₁₀ D.hEK
  have hq : Algebra.IsQuadraticExtension ℚ B.E := { finrank_eq_two' := B.dE }
  have hCM : IsCMField B.E := IsCMField.ofCMExtension ℚ B.E
  have hodd : Odd D.N := ⟨B.b, B.hp⟩
  have hN : 0 < D.N := hodd.pos
  obtain ⟨P, hu, hR, hsat⟩ := form_cusp f hra
  rw [← hn] at hodd hN
  have hfin := Filter.eventually_cofinite.1 hf
  have hS : ∀ w ∉ hfin.toFinset, ∃ a, RamanujanSelberg.Sat w f.φ a := fun w hw => by simpa using hw
  have hSs : ∀ w ∉ hfin.toFinset, (P.loc w).Sph := fun w hw => by
    obtain ⟨a, ha⟩ := hS w hw; exact (hsat w a ha).1
  obtain ⟨A, hr, hrk, hAR, hA'⟩ := cusp_conj B.E hA hP hN P hR τ hfin.toFinset hSs
  have hc : ∀ w ∉ hfin.toFinset, AutomorphicTensorProduct.SphI A w ∧ ∀ k, 1 ≤ k → k ≤ f.n →
      τ (UnitaryTraceFormula.ev w f.n k (AutomorphicTensorProduct.sat (P.loc w))) = UnitaryTraceFormula.ev w f.n k (AutomorphicTensorProduct.satI A w) := fun w hw => by
    refine ⟨(hA' w hw).1, fun k k1 k2 => ?_⟩
    have h := (hA' w hw).2 k (Finset.mem_Icc.2 ⟨k1, k2⟩)
    simp only [if_pos (And.intro hw (And.intro k1 k2))] at h
    exact h
  rcases hr.eq_or_lt with h1 | h2
  · obtain ⟨π, rfl⟩ := Multiset.card_eq_one.1 h1.symm
    have hπ : π.rk = f.n := by simpa [AutomorphicTensorProduct.rank] using hrk
    obtain ⟨⟨m, Q⟩, hm⟩ := π
    dsimp [AutomorphicTensorProduct.CF.rk] at hπ
    subst hπ
    have hQ : Q.IsRegularAlgebraic := by
      have h := hAR _ (Multiset.mem_singleton_self _)
      simpa [AutomorphicTensorProduct.CF.rk, BaseChangeAndInduction.CuspFormLocalComponents₂.twAbs_zero] using h
    have hev : ∀ w ∉ hfin.toFinset, (Q.loc w).Sph ∧ ∀ k, 1 ≤ k → k ≤ f.n →
        τ (UnitaryTraceFormula.ev w f.n k (AutomorphicTensorProduct.sat (P.loc w))) = UnitaryTraceFormula.ev w f.n k (AutomorphicTensorProduct.sat (Q.loc w)) := fun w hw => by
      refine ⟨(hc w hw).1 _ (Multiset.mem_singleton_self _), fun k k1 k2 => ?_⟩
      have h := (hc w hw).2 k k1 k2
      simpa [AutomorphicTensorProduct.satI] using h
    have hQu : Q.Unitary := by
      refine unit_conj BaseChangeAndInduction.Main.glob hN P Q hR hQ hu τ hfin.toFinset fun w hw => ?_
      refine ⟨hSs w hw, (hev w hw).1, ?_⟩
      have h := (hev w hw).2 f.n hN le_rfl
      rw [ev_eq, ev_eq, Nat.sub_self, mul_zero, pow_zero, one_mul, one_mul] at h
      rw [← esymm_top (AutomorphicTensorProduct.sat (P.loc w)), ← esymm_top (AutomorphicTensorProduct.sat (Q.loc w)), sat_n P hN (hSs w hw),
        sat_n Q hN (hev w hw).1]
      exact h
    obtain ⟨f', hn', hra', hs'⟩ := cusp_form hN Q hQu hQ
    refine ⟨f', hn'.trans hn, ?_, hra', ?_⟩
    · filter_upwards [hfin.eventually_cofinite_notMem] with w hw
      have hw' : w ∉ hfin.toFinset := by simpa using hw
      exact ⟨_, hs' w (hev w hw').1⟩
    filter_upwards [hfin.eventually_cofinite_notMem] with w hw a a' ha ha' j
    have hw' : w ∉ hfin.toFinset := by simpa using hw
    rw [← (hsat w a ha).2, CyclicBaseChange.PartialLFunctionPoleOrder.sat_uniq f' ha' (hs' w (hev w hw').1)]
    have key : τ (UnitaryTraceFormula.ev w f.n j (AutomorphicTensorProduct.sat (P.loc w))) = UnitaryTraceFormula.ev w f.n j (AutomorphicTensorProduct.sat (Q.loc w)) := by
      rcases Nat.eq_zero_or_pos j with rfl | j1
      · simp [ev_eq, Multiset.esymm]
      by_cases jn : j ≤ f.n
      · exact (hev w hw').2 j j1 jn
      · have e1 := sat_n P hN (hSs w hw')
        have e2 := sat_n Q hN (hev w hw').1
        simp [ev_eq, Multiset.esymm, Multiset.powersetCard_eq_empty j (by omega : (AutomorphicTensorProduct.sat (P.loc w)).card < j),
          Multiset.powersetCard_eq_empty j (by omega : (AutomorphicTensorProduct.sat (Q.loc w)).card < j)]
    rw [ev_eq, ev_eq] at key
    simp only [ArtinGalois.CohomologicalHeckeSystems.ev, ← hn]
    exact key
  · exfalso
    have hm : ∀ π ∈ A, π.rk ≤ f.n := fun π hπ =>
      hrk ▸ Multiset.le_sum_of_mem (Multiset.mem_map_of_mem AutomorphicTensorProduct.CF.rk hπ)
    choose! M hM1 hM2 hM3 using fun π (hπ : π ∈ A) =>
      member_sum B.E hA hP τ.symm hodd π (hm π hπ) (hAR π hπ)
    let L : Multiset (AutomorphicTensorProduct.CF D.K × ℝ) := A.bind M
    have hL2 : ∀ p ∈ L, p.1.f.Unitary := fun p hp => by
      obtain ⟨π, hπ, hp⟩ := Multiset.mem_bind.1 hp
      exact hM2 π hπ p hp
    have hcard : 2 ≤ L.card := by
      have h3 : (A.map fun _ => 1).sum ≤ (A.map fun π => (M π).card).sum :=
        Multiset.sum_map_le_sum_map _ _ fun π hπ => hM1 π hπ
      have h4 : (2 : ℕ) ≤ A.card := h2
      simp only [Multiset.map_const', Multiset.sum_replicate, smul_eq_mul, mul_one] at h3
      rw [show L.card = (A.map fun π => (M π).card).sum from Multiset.card_bind _ _]
      omega
    let l := L.toList
    have hl : ∀ i : Fin l.length, (l.get i).1.f.Unitary := fun i => hL2 _ (Multiset.mem_toList.1 (List.get_mem _ _))
    choose g hg1 hg2 using fun i : Fin l.length =>
      RamanujanSelberg.up D.K ⟨⟨(l.get i).1.rk, (l.get i).1.f⟩, (l.get i).1.2, hl i⟩
    refine hL D.K f ⟨l.length, g, fun i => (l.get i).2⟩ hf (fun i => ?_) (by simpa [l] using hcard) ?_
    · exact (BaseChangeAndInduction.ae_sph BaseChangeAndInduction.Main.glob ({(l.get i).1} : AutomorphicTensorProduct.Isob D.K)).mono fun w hw =>
        ⟨_, (hg2 i).1 w (hw _ (Multiset.mem_singleton_self _))⟩
    filter_upwards [hfin.eventually_cofinite_notMem, (Filter.eventually_all_finset A.toFinset).2 fun π hπ => hM3 π (Multiset.mem_toFinset.1 hπ)]
      with w hw hwM a ha
    have hw' : w ∉ hfin.toFinset := by simpa using hw
    have hsL : ∀ p ∈ L, (p.1.f.loc w).Sph := fun p hp => by
      obtain ⟨π, hπ, hp⟩ := Multiset.mem_bind.1 hp
      exact (hwM π (Multiset.mem_toFinset.2 hπ)).1 p hp
    refine ⟨fun i => AutomorphicTensorProduct.sat ((l.get i).1.f.loc w),
      fun i => (hg2 i).1 w (hsL _ (Multiset.mem_toList.1 (List.get_mem _ _))), ?_⟩
    have e1 : a = (AutomorphicTensorProduct.satI A w).map τ.symm := by
      rw [← (hsat w a ha).2]
      refine PolarisedDeformation.kc.eq_of_esymm ?_ fun j => ?_
      · rw [Multiset.card_map, sat_n P hN (hSs w hw'), AutomorphicTensorProduct.card_isobaricSatake_of_spherical CyclicBaseChange.Top.inn (hc w hw').1, hrk]
      rw [esymm_map]
      rcases Nat.eq_zero_or_pos j with rfl | j1
      · simp [Multiset.esymm]
      by_cases jn : j ≤ f.n
      · have h := (hc w hw').2 j j1 jn
        have ev2 : Even (j * (f.n - j)) := by
          rcases Nat.even_or_odd j with he | ho
          · exact he.mul_right _
          · exact (Nat.Odd.sub_odd hodd ho).mul_left _
        obtain ⟨d, hd⟩ := ev2
        have hτ : τ ((Real.sqrt (SymplecticTransfer.qv w) : ℂ) ^ (j * (f.n - j))) = (Real.sqrt (SymplecticTransfer.qv w) : ℂ) ^ (j * (f.n - j)) := by
          rw [hd, pow_add, ← mul_pow, ← Complex.ofReal_mul, Real.mul_self_sqrt (SymplecticTransfer.residueCard_pos₃ w).le, map_pow]
          show τ ((Ideal.absNorm w.asIdeal : ℝ) : ℂ) ^ d = ((Ideal.absNorm w.asIdeal : ℝ) : ℂ) ^ d
          rw [Complex.ofReal_natCast, map_natCast]
        rw [ev_eq, ev_eq, map_mul, hτ] at h
        have hr0 : (Real.sqrt (SymplecticTransfer.qv w) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 (SymplecticTransfer.residueCard_pos₃ w)).ne'
        rw [← mul_left_cancel₀ (pow_ne_zero _ hr0) h, RingEquiv.symm_apply_apply]
      · have e1 := sat_n P hN (hSs w hw')
        have e2 : (AutomorphicTensorProduct.satI A w).card = f.n := by rw [AutomorphicTensorProduct.card_isobaricSatake_of_spherical CyclicBaseChange.Top.inn (hc w hw').1, hrk]
        simp [Multiset.esymm, Multiset.powersetCard_eq_empty j (by omega : (AutomorphicTensorProduct.sat (P.loc w)).card < j),
          Multiset.powersetCard_eq_empty j (by omega : (AutomorphicTensorProduct.satI A w).card < j)]
    rw [e1, AutomorphicTensorProduct.satI, Multiset.map_bind, Multiset.bind_congr fun π hπ => (hwM π (Multiset.mem_toFinset.2 hπ)).2,
      ← Multiset.bind_assoc]
    conv_lhs => rw [show A.bind M = (l : Multiset _) from (Multiset.coe_toList L).symm]
    rw [Multiset.bind, Multiset.join, Multiset.map_coe, Multiset.sum_coe, ← Fin.sum_univ_fun_getElem]
    exact Finset.sum_congr rfl fun i _ => rfl

end ArtinGaloisProofs.l1c

theorem ArtinGalois.CuspidalCohomologyInputs.autPermutesSatakeSystemsForAll_holds : ArtinGalois.CuspidalCohomologyInputs.AutPermutesSatakeSystemsForAll := fun D => ArtinGaloisProofs.l1c.main D
