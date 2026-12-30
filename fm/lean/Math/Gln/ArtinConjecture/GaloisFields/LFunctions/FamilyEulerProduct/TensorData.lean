import Gln.ArtinConjecture.GaloisFields.LFunctions.FamilyEulerProduct.ConjugateForm
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField IsDedekindDomain Filter Topology ComplexConjugate
noncomputable section
open scoped Classical
namespace ArtinGaloisProofs.TensorFunctionalEquation

section newton

def psm (s : Multiset ℂ) (k : ℕ) : ℂ := (s.map fun x => x ^ k).sum

theorem newton_identity_multiset (s : Multiset ℂ) (k : ℕ) :
    (k : ℂ) * s.esymm k = (-1) ^ (k + 1) * ∑ a ∈ Finset.HasAntidiagonal.antidiagonal k with a.1 < k,
      (-1) ^ a.1 * s.esymm a.1 * psm s a.2 := by
  obtain ⟨l, rfl⟩ := Quot.exists_rep s
  have h := congrArg (MvPolynomial.aeval (R := ℂ) l.get) (MvPolynomial.mul_esymm_eq_sum (Fin l.length) ℂ k)
  have hval : (Finset.univ : Finset (Fin l.length)).val.map l.get = (l : Multiset ℂ) := by
    rw [Fin.univ_val_map, List.ofFn_get]
  have he : ∀ j, MvPolynomial.aeval l.get (MvPolynomial.esymm (Fin l.length) ℂ j) = (l : Multiset ℂ).esymm j := by
    intro j
    rw [MvPolynomial.aeval_esymm_eq_multiset_esymm, hval]
  have hp : ∀ j, MvPolynomial.aeval l.get (MvPolynomial.psum (Fin l.length) ℂ j) = psm (l : Multiset ℂ) j := by
    intro j
    simp only [MvPolynomial.psum, map_sum, map_pow, MvPolynomial.aeval_X, psm]
    rw [← hval, Multiset.map_map]
    rfl
  simp only [map_mul, map_natCast, map_sum, map_pow, map_neg, map_one, he, hp] at h
  exact h

theorem esymm_eq_of_powerSum_eq {a b : Multiset ℂ} {N : ℕ} (h : ∀ m, 1 ≤ m → m ≤ N → psm a m = psm b m) :
    ∀ k ≤ N, a.esymm k = b.esymm k := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro hk
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · simp [Multiset.esymm]
    have ha := newton_identity_multiset a k
    have hb := newton_identity_multiset b k
    have hsum : ∑ x ∈ Finset.HasAntidiagonal.antidiagonal k with x.1 < k, (-1) ^ x.1 * a.esymm x.1 * psm a x.2 =
        ∑ x ∈ Finset.HasAntidiagonal.antidiagonal k with x.1 < k, (-1) ^ x.1 * b.esymm x.1 * psm b x.2 := by
      refine Finset.sum_congr rfl fun x hx => ?_
      rw [Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal] at hx
      rw [ih x.1 hx.2 (by omega), h x.2 (by omega) (by omega)]
    have hk' : (k : ℂ) ≠ 0 := by exact_mod_cast hk0.ne'
    have := ha.trans (hsum ▸ hb.symm)
    exact mul_left_cancel₀ hk' this
end newton

section notw
variable {k : DworkFamily.St.Fld} [NumberField k] [NumberField.IsCMField k]

theorem esymm_card_eq (s : Multiset ℂ) : s.esymm (Multiset.card s) = s.prod := by
  simp [Multiset.esymm, Multiset.powersetCard_self]

theorem esymm_gt (s : Multiset ℂ) {m : ℕ} (h : Multiset.card s < m) : s.esymm m = 0 := by
  simp [Multiset.esymm, Multiset.powersetCard_eq_empty _ h]

theorem noTw (hP : ArtinGaloisProofs.TensorFunctionalEquation.FamilyFunctionalEquationHypotheses) (hk : ArtinGalois.FieldTowers.BaseField k) (Tw : ArtinGalois.FieldTowers.Tower2 k) (n : ℕ) (hN : Tw.N = 2 * n + 1)
    (e : ℕ) (t : Tw.Dat) (ht : t ∈ Tw.Floor e) (f : RamanujanSelberg.Form k) (hm : Tw.Member e t f) (p : RamanujanSelberg.Form k)
    (hp : ArtinGalois.Aut.Sph p.φ) (hR : p.n < Tw.N) : ∀ s : ℝ, ¬ ArtinGalois.AutomorphicAnalyticInputs.Tw f (conjForm p) s := by
  intro s hT
  have : Infinite (RamanujanSelberg.Pl k) := WeilDeligneTheory.A.infinite_heightOneSpectrum₂
  have hS : ∀ᶠ v in cofinite, v ∉ Tw.S := (Tw.S.finite_toSet).eventually_cofinite_notMem
  obtain ⟨v, hvS, ⟨a, ha⟩, hv⟩ := (hS.and (hp.and hT)).exists
  have hsatf : RamanujanSelberg.Sat v f.φ (t ⟨v, hvS⟩) := hm.2.2.1 ⟨v, hvS⟩
  have e1 : ArtinGalois.Pair.sat f.φ v = t ⟨v, hvS⟩ := sat_eq f.cusp.ne hsatf
  have e2 : ArtinGalois.Pair.sat (conjForm p).φ v = a.map conj := sat_eq (conjForm p).cusp.ne (sat_conj ha)
  have hMS := (hP.2.2.2.2.2.2.2.2.2.1 k Tw n e hk hN t ht v hvS).1
  have hsat : ArtinGalois.PW.satAt Tw t v = t ⟨v, hvS⟩ := by unfold ArtinGalois.PW.satAt; rw [dif_pos hvS]
  rw [hsat] at hMS
  set c : ℂ := (((RamanujanSelberg.q v : ℝ) : ℂ)) ^ (-((s : ℂ) * Complex.I)) with hc
  have hq : (((RamanujanSelberg.q v : ℝ) : ℂ)) ≠ 0 := by
    have : Ideal.absNorm v.asIdeal ≠ 0 := fun h => v.ne_bot (Ideal.absNorm_eq_zero_iff.1 h)
    unfold RamanujanSelberg.q; exact_mod_cast this
  have hc0 : c ≠ 0 := (Complex.cpow_ne_zero_iff.2 (Or.inl hq))
  have hps : ∀ m, 1 ≤ m → m ≤ Tw.N → psm ((t ⟨v, hvS⟩).map (c * ·)) m = psm (a.map conj) m := by
    intro m hm1 _
    have := hv m (by omega)
    simp only [ArtinGalois.Pair.cuspFormDatum, e1, e2, ArtinGalois.Pair.ps] at this
    rw [show -((s : ℂ) * Complex.I * (m : ℂ)) = (m : ℂ) * (-((s : ℂ) * Complex.I)) by ring,
      Complex.cpow_nat_mul, ← hc] at this
    simp only [psm, Multiset.map_map, Function.comp_def, mul_pow]
    rw [Multiset.sum_map_mul_left, mul_comm, ← this]
    simp [Multiset.map_map, Function.comp_def]
  have hE := esymm_eq_of_powerSum_eq hps Tw.N le_rfl
  have hcard1 : Multiset.card ((t ⟨v, hvS⟩).map (c * ·)) = Tw.N := by rw [Multiset.card_map, hsatf.1, hm.1.1]
  have hcard2 : Multiset.card (a.map conj) < Tw.N := by rw [Multiset.card_map, ha.1]; exact hR
  rw [← hcard1, esymm_card_eq, hcard1, esymm_gt _ hcard2] at hE
  refine Multiset.prod_ne_zero ?_ hE
  intro h0
  obtain ⟨z, hz, hz0⟩ := Multiset.mem_map.1 h0
  have := hMS z hz
  rcases mul_eq_zero.1 hz0 with h | h
  · exact hc0 h
  · rw [h, norm_zero] at this; exact zero_ne_one this
end notw

section DataExistence
variable {k : DworkFamily.St.Fld} [NumberField k] [NumberField.IsCMField k] {k' L K : DworkFamily.St.Fld} [NumberField K]
  [NumberField L] {hS : ArtinGalois.FieldTowers.Setting k k' L K}

theorem mem_floor (Tw : ArtinGalois.FieldTowers.Tower2 k) (i : ArtinGalois.PW.Fam Tw) (τ : ArtinGalois.PW.Mem Tw i) : τ.1 ∈ Tw.Floor i.1 := by
  obtain ⟨t0, ht0, hF⟩ := i.2.2
  exact ((Set.ext_iff.1 hF τ.1).1 τ.2.1).1

theorem data_ex (hP : ArtinGaloisProofs.TensorFunctionalEquation.FamilyFunctionalEquationHypotheses) (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS) (hk : ArtinGalois.FieldTowers.BaseField k) (Tw : ArtinGalois.FieldTowers.Tower2 k)
    (n : ℕ) (π : (ArtinGalois.PW.base T).Form) (hN : Tw.N = 2 * n + 1) (hr : (ArtinGalois.PW.base T).rank π < Tw.N) (i : ArtinGalois.PW.Fam Tw)
    (τ : ArtinGalois.PW.Mem Tw i) :
    ∃ (a : LocalCorrespondence.ArtinMapFamily) (ε : LocalCorrespondence.EpsilonFactorFunction) (r : LocalCorrespondence.Rec) (f : RamanujanSelberg.Form k) (φf φπ ψg η : ArtinGalois.Par.Fam k),
      LocalCorrespondence.IsLocalLanglandsData a ε r ∧ Tw.Member i.1 τ.1 f ∧ ArtinGalois.Par.OfForm r f φf ∧ ArtinGalois.Par.OfForm r π.out.1 φπ ∧
      ArtinGalois.Par.OfForm r (conjForm π.out.1) ψg ∧ ArtinGalois.Par.Dual φπ ψg ∧ ArtinGalois.Par.IsTensorFamily₃ φf φπ η ∧
      ArtinGalois.AutomorphicHeckeAnalysis.Tf.Dat T Tw π i τ a ε r f (conjForm π.out.1) η ∧ (∀ s, ¬ ArtinGalois.AutomorphicAnalyticInputs.Tw f (conjForm π.out.1) s) := by
  have hllc : LocalCorrespondence.LLC := hP.1.llc
  obtain ⟨a, ε, r, hL⟩ := hllc.2.2.1
  have hops := ArtinGalois.EN.nOpsEx_holds hllc a ε r hL k k
  obtain ⟨f, hm⟩ := mem_floor Tw i τ
  have hf : ArtinGalois.Aut.Sph f.φ := hm.1.2.2.1
  have hπ : ArtinGalois.Aut.Sph π.out.1.φ := π.out.2.1
  obtain ⟨φf, hφf0⟩ := (hP.1.comp a ε r hL k (ArtinGalois.Par.single f) (fun _ => hf)).1
  have hφf : ArtinGalois.Par.OfForm r f φf := (hops.2.2.2.2.2 f φf).1 hφf0
  obtain ⟨φπ, hφπ0⟩ := (hP.1.comp a ε r hL k (ArtinGalois.Par.single π.out.1) (fun _ => hπ)).1
  have hφπ : ArtinGalois.Par.OfForm r π.out.1 φπ := (hops.2.2.2.2.2 _ φπ).1 hφπ0
  obtain ⟨ψg, hd⟩ := (hops.1 φπ φπ).2.1
  have hψg : ArtinGalois.Par.OfForm r (conjForm π.out.1) ψg :=
    (hP.2.1 a ε r hL k π.out.1 (conjForm π.out.1) φπ ψg hφπ (sph_conj _ hπ)).1 hd (satakeData_conjForm_ae_eq_star _ hπ)
  have hd' : ArtinGalois.Par.Dual ψg φπ := ((hops.2.2.1 φπ φπ ψg ψg).2.1 hd).2
  obtain ⟨η, hT⟩ := (hops.1 φf φπ).1
  refine ⟨a, ε, r, f, φf, φπ, ψg, η, hL, hm, hφf, hφπ, hψg, hd, hT,
    ⟨hL, hm, sph_conj _ hπ, satakeData_conjForm_ae_eq_star _ hπ, ⟨φf, ψg, φπ, hφf, hψg, hd', hT⟩⟩, ?_⟩
  exact noTw hP hk Tw n hN i.1 τ.1 (mem_floor Tw i τ) f hm π.out.1 hπ hr
end DataExistence

end ArtinGaloisProofs.TensorFunctionalEquation
