import Gln.Functoriality.SmallRank.GaloisRepresentations.SolubleArtin.UnramifiedConstituents
open NumberField Filter
open scoped Classical Pointwise
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SolubleTowers
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction AutomorphicTensorProduct SymmetricPowerDeduction.Loc LocalLanglandsCorrespondence LocalLanglandsCorrespondence.pg LocalLanglandsCorrespondence.virtualInductionSum_of_inputs
open LocalLanglandsCorrespondence.ga (chi)
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm)
namespace UnramifiedConstituents
section loc
variable {x : Pt} {n : ℕ} {θ θ' : G → ℂ}
theorem multiset_map_sum_apply {α : Type 1} (M : Multiset α) (f : α → G → ℂ) (g : G) : (M.map f).sum g = (M.map fun a => f a g).sum := by
  induction M using Multiset.induction_on with
  | empty => rfl
  | cons a M ih => simp [ih]
theorem parC_chP (φ : Par x) : parameterOfCharacter x (chP x φ) = sup φ := Z_inj weil x (funext fun t => funext fun g => by
  rw [invariant_parameterOfCharacter weil x (isWeilCharacter_iff.1 (recs.isWeilChar_paramChar φ)), Z_sup weil x, parameterCharacter_eq_invariant weil x])
theorem parameterLFactorInv_sup (φ : Par x) (h : ∀ a ∈ φ, IsUnramifiedIrreducible a.1.1 → a.1.2 = 0) (s : ℂ) : ParameterLFactorInv (sup φ) s = ParameterLFactorInv φ s := by
  rw [ParameterLFactorInv, ParameterLFactorInv, SymmetricPowerDeduction.Loc.sup, Multiset.map_bind, Multiset.prod_bind]
  refine congrArg _ (Multiset.map_congr rfl fun a m => ?_)
  obtain ⟨⟨b, j⟩, r⟩ := a
  by_cases u : IsUnramifiedIrreducible b
  · obtain rfl : j = 0 := h _ m u
    simp [locOf]
  · simp [locOf, u]
theorem len_one (φ : Par x) (h : ∀ p ∈ dec x.k x.P (chP x φ), IsUnramifiedIrreducible p.1 → p.2 = 0) : ∀ a ∈ φ, IsUnramifiedIrreducible a.1.1 → a.1.2 = 0 := by
  intro a m u
  by_contra q
  have z : ∀ i : ℕ, i < a.1.2 + 1 → a.2 + ((((a.1.2 + 1 : ℕ) : ℝ) - 1) / 2 - i) = 0 := fun i hi => by
    have : (((a.1.1, 0), a.2 + ((((a.1.2 + 1 : ℕ) : ℝ) - 1) / 2 - i)) : IrrF x × ℝ) ∈ sup φ :=
      Multiset.mem_bind.2 ⟨a, m, Multiset.mem_map.2 ⟨i, Multiset.mem_range.2 hi, rfl⟩⟩
    rw [← parC_chP] at this
    obtain ⟨p, hp, e⟩ := Multiset.mem_map.1 this
    have e1 : p.1 = a.1.1 := congrArg (·.1.1) e
    exact (congrArg (·.2) e).symm.trans (h p hp (e1 ▸ u))
  have z0 := z 0 (by omega)
  have z1 := z 1 (by omega)
  push_cast at z0 z1
  linarith
theorem parameterLFactorInv_parC_eq_of_count_eq (h : ∀ p, IsUnramifiedIrreducible p.1 → (dec x.k x.P θ).count p = (dec x.k x.P θ').count p) (s : ℂ) :
    ParameterLFactorInv (parameterOfCharacter x θ) s = ParameterLFactorInv (parameterOfCharacter x θ') s := by
  have f : ∀ M : Multiset (BoundedIrreducibleWeilCharacter x.k x.P × ℝ), ParameterLFactorInv (l := locOf x) (M.map fun c => ((c.1, 0), c.2)) s =
      ParameterLFactorInv (l := locOf x) ((M.filter fun p => IsUnramifiedIrreducible p.1).map fun c => ((c.1, 0), c.2)) s := fun M => by
    induction M using Multiset.induction_on with
    | empty => simp
    | cons a M ih =>
      simp only [ParameterLFactorInv] at ih ⊢
      by_cases u : IsUnramifiedIrreducible a.1
      · rw [Multiset.filter_cons_of_pos (p := fun p : BoundedIrreducibleWeilCharacter x.k x.P × ℝ => IsUnramifiedIrreducible p.1) _ u]
        simp only [Multiset.map_cons, Multiset.prod_cons, ih]
      · rw [Multiset.filter_cons_of_neg (p := fun p : BoundedIrreducibleWeilCharacter x.k x.P × ℝ => IsUnramifiedIrreducible p.1) _ u]
        simp only [Multiset.map_cons, Multiset.prod_cons, ih]
        simp [locOf, u]
  rw [parameterOfCharacter, parameterOfCharacter, f, f (dec x.k x.P θ')]
  congr 2
  refine Multiset.ext.2 fun p => ?_
  rw [Multiset.count_filter, Multiset.count_filter]
  split_ifs with u
  exacts [h p u, rfl]
theorem eq_of_le (h : IC x n θ) (h' : IC x n θ') (u : ∀ p ∈ dec x.k x.P θ', IsUnramifiedIrreducible p.1)
    (e : ∀ p, IsUnramifiedIrreducible p.1 → (dec x.k x.P θ).count p = (dec x.k x.P θ').count p) : dec x.k x.P θ = dec x.k x.P θ' := by
  have le : dec x.k x.P θ' ≤ dec x.k x.P θ := Multiset.le_iff_count.2 fun p => by
    by_cases m : p ∈ dec x.k x.P θ'
    · exact (e p (u p m)).ge
    · rw [Multiset.count_eq_zero.2 m]; exact Nat.zero_le _
  obtain ⟨E, hE⟩ := Multiset.le_iff_exists_add.1 le
  have a := congrFun (ga.dec_sum h) 1
  have b := congrFun (ga.dec_sum h') 1
  rw [hE, Multiset.map_add, Multiset.sum_add, Pi.add_apply, b, ga.isWeilChar_apply_one h, ga.isWeilChar_apply_one h', add_eq_left, multiset_map_sum_apply₃] at a
  have z := nat_zero E _ (fun p _ => let ⟨d, _, _, q⟩ := chi_one p; ⟨d, q⟩) a
  rw [hE, Multiset.eq_zero_of_forall_notMem (s := E) fun p m => by
    obtain ⟨d, d0, -, q⟩ := chi_one p
    exact d0.ne' (by exact_mod_cast q.symm.trans (z p m)), add_zero]
theorem character_normPow_eq_pow_neg_deg (z : ℂ) {g : G} (hg : g ∈ x.W) : chQ x (nu x z) g = ((x.q : ℂ) ^ (-z)) ^ (-deg x.k x.P g) := by
  have e := congrFun (gb.mul_chQ_nu_eq_mul_nrm (ga.isCharacter_chQ (x := x) (μ := 1) continuous_const) z) g
  simp only [Pi.mul_apply, ga.reciprocityChar_one_eq_triv, WeilDeligneTheory.triv, subgroupExtendByZero_of_mem₂ _ hg, one_mul] at e
  rw [e, nrm, ← Complex.cpow_int_mul]
  congr 1
  push_cast; ring
theorem chi_nu {p : BoundedIrreducibleWeilCharacter x.k x.P × ℝ} (u : IsUnramifiedIrreducible p.1) (z0 : p.2 = 0) : ∃ z : ℂ, z.re = 0 ∧ chi x p = chQ x (nu x z) := by
  have n1 := u.norm weil x
  have a0 : p.1.1 (Phi x.k x.P) ≠ 0 := fun e => by simp [e] at n1
  have q1 := AutomorphicRepresentationsGL.Gl.one_lt_q x
  have l : (Real.log x.q : ℂ) ≠ 0 := by exact_mod_cast (Real.log_pos q1).ne'
  refine ⟨-(Complex.log (p.1.1 (Phi x.k x.P)) / (Real.log x.q : ℂ)), by
    rw [Complex.neg_re, Complex.div_ofReal_re, Complex.log_re, n1]; simp, funext fun g => ?_⟩
  by_cases hg : g ∈ x.W
  · rw [character_normPow_eq_pow_neg_deg _ hg, neg_neg, Complex.cpow_def_of_ne_zero (q_ne weil x), ← Complex.natCast_log, mul_div_cancel₀ _ l,
      Complex.exp_log a0, ← u.val weil x hg]
    simp [chi, z0]
  · simp [chi, BoundedIrreducibleWeilCharacter.not_mem _ hg, chQ, subgroupExtendByZero_of_not_mem _ hg]
theorem localCharacter_injective {χ χ' : Chr x} (e : chQ x χ = chQ x χ') : χ = χ' := MonoidHom.ext fun a => by
  obtain ⟨w, rfl⟩ := ga.rc.surj x a
  have := congrFun e w
  simp only [chQ, subgroupExtendByZero_coe] at this
  exact Units.ext this
theorem supp_unr (Z : SupercuspidalCorrespondenceExists) {S : Multiset (Cl x)} (c : AllCuspidal S) (u : ∀ p ∈ dec x.k x.P (continuous_galois_character_reciprocity.SupportCharacterSum x S), IsUnramifiedIrreducible p.1 ∧ p.2 = 0) :
    ∀ a ∈ S, ∃ z : ℂ, z.re = 0 ∧ a = BaseChangeAndInduction.ch (nu x z) ∧ wc x a = chQ x (nu x z) := by
  obtain ⟨s, hs⟩ := Z x
  have : Nonempty (BoundedIrreducibleWeilCharacter x.k x.P × ℝ) := ⟨(trivialIrreducibleWeilCharacter _ _, 0)⟩
  choose! f hf using fun a (m : a ∈ S) => ga.exists_eq_chi_of_isIrredWeilChar (continuous_galois_character_reciprocity.irC_wc Z hs (c a m))
  rw [ga.dec_eq (continuous_galois_character_reciprocity.ic_rk_Wc galA Z hs c) (M := S.map f) (by
    rw [Multiset.map_map]; exact congrArg _ (Multiset.map_congr rfl fun a m => (hf a m).symm))] at u
  intro a m
  obtain ⟨u1, u2⟩ := u _ (Multiset.mem_map_of_mem f m)
  obtain ⟨z, z0, e⟩ := chi_nu u1 u2
  have e' := (hf a m).trans e
  have d : dm a = 1 := by
    have a1 := ga.isWeilChar_apply_one (ga.ic_of_irC (continuous_galois_character_reciprocity.irC_wc Z hs (c a m)))
    rw [e', ga.isWeilChar_apply_one (ga.isCharacter_chQ (nu_cont z))] at a1
    exact_mod_cast a1.symm
  obtain ⟨χ, kχ, rfl⟩ := exists_charClass_of_dim_eq_one d
  exact ⟨z, z0, congrArg _ (localCharacter_injective ((continuous_galois_character_reciprocity.wc_ch_eq_chQ Z hs kχ).symm.trans e')), e'⟩
theorem q_eq : (SymplecticTransfer.qv x.v : ℂ) = x.q := by
  have : SymplecticTransfer.qv x.v = x.q := congrArg Nat.cast (weil.phi x).2.2.2.symm
  rw [this]; simp
end loc
variable {k : Fld} [NumberField k] {n : ℕ}
theorem class_normPow_pointPlace_eq (P : Ideal Zb) (hP : P.IsMaximal) (z : ℂ) :
    BaseChangeAndInduction.ch (nu (PolarisedDeformation.pt k P hP) z) = (BaseChangeAndInduction.ch (nu (ptV k (PolarisedDeformation.pt k P hP).v) z) : Cl (ptV k (PolarisedDeformation.pt k P hP).v)) := by
  have q : (PolarisedDeformation.pt k P hP).q = (ptV k (PolarisedDeformation.pt k P hP).v).q := (weil.phi _).2.2.2.trans (weil.phi (ptV k (PolarisedDeformation.pt k P hP).v)).2.2.2.symm
  have e : nu (PolarisedDeformation.pt k P hP) z = nu (ptV k (PolarisedDeformation.pt k P hP).v) z := MonoidHom.ext fun a => Units.ext (by
    rw [E.coe_normQuasicharacter, q]; rfl)
  rw [e]; rfl
theorem sph (I : In) (A : Isob k) (v : AutomorphicTensorProduct.Pl k) (z : Cl (ptV k v) → ℂ) (h : ∀ a ∈ isobaricSupport A v, (z a).re = 0 ∧ a = BaseChangeAndInduction.ch (nu _ (z a))) :
    SphI A v ∧ satI A v = (isobaricSupport A v).map fun a => (SymplecticTransfer.qv v : ℂ) ^ (-z a) := by
  have t : ∀ π ∈ A, (π.f.loc v).Sph ∧ AutomorphicTensorProduct.sat (π.f.loc v) = (supp (localComponentClass π.f v)).map fun a => (SymplecticTransfer.qv v : ℂ) ^ (-z a) := fun π m => by
    have h' : ∀ a ∈ supp (localComponentClass π.f v), _ := fun a ha => h a (Multiset.mem_bind.2 ⟨π, m, ha⟩)
    obtain ⟨-, -, -, -, -, -, -, -, -, -, g, -⟩ := I.glob k _ π.f v π.2
    have := g ((supp (localComponentClass π.f v)).map z) (by
      rw [Multiset.map_map]
      exact (Multiset.map_id _).symm.trans (Multiset.map_congr rfl fun a ha => (h' a ha).2)) fun a ha b hb => by
        obtain ⟨a, ka, rfl⟩ := Multiset.mem_map.1 ha
        obtain ⟨b, kb, rfl⟩ := Multiset.mem_map.1 hb
        simp [(h' a ka).1, (h' b kb).1]
    rwa [Multiset.map_map] at this
  refine ⟨fun π m => (t π m).1, ?_⟩
  rw [satI, isobaricSupport, Multiset.map_bind]
  exact Multiset.bind_congr fun π m => (t π m).2
theorem sph' (I : In) (A : Isob k) (P : Ideal Zb) (hP : P.IsMaximal) (z : Cl (PolarisedDeformation.pt k P hP) → ℂ)
    (h : ∀ a ∈ sP A P hP, (z a).re = 0 ∧ a = BaseChangeAndInduction.ch (nu _ (z a))) : SphI A (PolarisedDeformation.pt k P hP).v ∧
    satI A (PolarisedDeformation.pt k P hP).v = (sP A P hP).map fun a => ((PolarisedDeformation.pt k P hP).q : ℂ) ^ (-z a) := by
  have qq : (SymplecticTransfer.qv (PolarisedDeformation.pt k P hP).v : ℂ) = (PolarisedDeformation.pt k P hP).q := q_eq
  rw [← qq]
  have := sph I A (PolarisedDeformation.pt k P hP).v z
  rw [← localSupport_eq_coe_isobaricSupport A P hP] at this
  exact this fun a m => ⟨(h a m).1, (h a m).2.trans (class_normPow_pointPlace_eq P hP _)⟩
theorem fin (I : In) (Z : SupercuspidalCorrespondenceExists) (A : Isob k) (P : Ideal Zb) (hP : P.IsMaximal)
    (u : ∀ p ∈ dec k P (continuous_galois_character_reciprocity.SupportCharacterSum (PolarisedDeformation.pt k P hP) (sP A P hP)), IsUnramifiedIrreducible p.1 ∧ p.2 = 0) :
    CMBaseChange.Tp A (PolarisedDeformation.pt k P hP).v ∧ MatchesSatakeAt A (continuous_galois_character_reciprocity.SupportCharacterSum (PolarisedDeformation.pt k P hP) (sP A P hP)) P hP := by
  choose! z z0 z1 z2 using supp_unr Z (cus_sP_holds A P hP) u
  obtain ⟨s1, s2⟩ := sph' I A P hP z fun a m => ⟨z0 a m, z1 a m⟩
  refine ⟨⟨s1, fun α m => ?_⟩, fun g hg => ?_⟩
  · rw [s2] at m
    obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.1 m
    rw [Complex.norm_natCast_cpow_of_pos (by have := (weil.phi (PolarisedDeformation.pt k P hP)).2.2.1; omega)]
    simp [z0 a ha]
  · rw [s2, Multiset.map_map, continuous_galois_character_reciprocity.SupportCharacterSum, multiset_map_sum_apply]
    refine congrArg _ (Multiset.map_congr rfl fun a m => ?_)
    rw [z2 a m]
    exact character_normPow_eq_pow_neg_deg (x := PolarisedDeformation.pt k P hP) (z a) hg
theorem dec_W (I : In) (Z : SupercuspidalCorrespondenceExists) {ρ : Gal k →* Mat n ℂ} (f : HasFiniteLevel₅ ρ) {A : Isob k} (M : MatchesAlmostEverywhere₂ A (WeilDeligneTheory.ch ρ)) (P : Ideal Zb) (hP : P.IsMaximal)
    (rn : rank A = n) (un : ∀ p ∈ dec k P (restrictConjCharacter (WW k P) 1 (WeilDeligneTheory.ch ρ)), IsUnramifiedIrreducible p.1) :
    continuous_galois_character_reciprocity.SupportCharacterSum (PolarisedDeformation.pt k P hP) (sP A P hP) = restrictConjCharacter (WW k P) 1 (WeilDeligneTheory.ch ρ) := by
  have iθ : IC (PolarisedDeformation.pt k P hP) n _ := (res_isB f hP).isWeilCharacter₂
  obtain ⟨s, hs⟩ := Z (PolarisedDeformation.pt k P hP)
  have wS : wI (PolarisedDeformation.pt k P hP) A = continuous_galois_character_reciprocity.SupportCharacterSum (PolarisedDeformation.pt k P hP) (sP A P hP) := rect.isobaricChar_eq_sum_isobaricSupport Z I.glob (recS galA) (PolarisedDeformation.pt k P hP) A
  have iw := continuous_galois_character_reciprocity.ic_rk_Wc galA Z hs (cus_sP_holds A P hP)
  rw [rank_localSupport, rn] at iw
  have K := key I Z f M P hP
  rw [wS] at K
  have d := eq_of_le iw iθ un K
  rw [← ga.dec_sum iw, d, ga.dec_sum iθ]
end UnramifiedConstituents
open UnramifiedConstituents
theorem exU (I : AutomorphicTensorProduct.In) (hA : MtA) (Z : AutomorphicRepresentationsGL.SupercuspidalCorrespondenceExists) : ExU := by
  rintro k _ A θ P hP ⟨n, ρ, f, e⟩ M u
  have eθ : ∀ g ∈ Gal k, WeilDeligneTheory.ch ρ g = θ g := fun g hg => (subgroupExtendByZero_of_mem₂ _ hg).trans (e ⟨g, hg⟩).symm
  have M' := (hA k A A θ (WeilDeligneTheory.ch ρ) M).1 eθ
  have r : ∀ g ∈ WW k P, restrictConjCharacter (WW k P) 1 (WeilDeligneTheory.ch ρ) g = θ g := fun g hg => (res_val ρ hg).trans (eθ g (weilGroup_le_gal₄ hP hg))
  have iθ : IC (PolarisedDeformation.pt k P hP) n _ := (res_isB f hP).isWeilCharacter₂
  have rn : rank A = n := by
    have a := (hA k A A θ θ M).2.1
    rw [← r 1 (one_mem _), ga.isWeilChar_apply_one iθ] at a
    exact_mod_cast a
  have un := unr_all iθ fun g hg => (r g ((weil.le (PolarisedDeformation.pt k P hP)).1 hg)).trans ((u g hg).trans (r 1 (one_mem _)).symm)
  have w := dec_W I Z f M' P hP rn un
  obtain ⟨a, b⟩ := fin I Z A P hP (by rw [w]; exact fun p m => ⟨un p m, res_zero f hP p m⟩)
  rw [w] at b
  exact ⟨a, fun g hg => (r g hg).symm.trans (b g hg)⟩
theorem lFac (I : AutomorphicTensorProduct.In) (Z : AutomorphicRepresentationsGL.SupercuspidalCorrespondenceExists) : LFactorsAtAllFinitePlaces := by
  intro k _ N ρ π f M v V V0 e s
  have hP := (ptV k v).max
  have a : wI (PolarisedDeformation.pt k (ptV k v).P hP) {π} = chP (ptV k v) (π.f.par (ptV k v)) :=
    (isobaricChar_congr_place {π} (ptV k v).P hP _ v (PolarisedDeformation.pt k (ptV k v).P hP).ov (ptV k v).ov (place_point_of_placePoint v)).trans
      (congrArg (chP (ptV k v)) (Multiset.singleton_bind _ _))
  have K := key I Z f M _ hP
  rw [a] at K
  have eV : WeilDeligneTheory.ch V.ρ = restrictConjCharacter (WW k (ptV k v).P) 1 (WeilDeligneTheory.ch ρ) := funext fun g => by
    by_cases hg : g ∈ WW k (ptV k v).P
    · rw [res_val ρ hg, WeilDeligneTheory.ch, WeilDeligneTheory.ch, subgroupExtendByZero_of_mem₂ _ hg, subgroupExtendByZero_of_mem₂ _ (weilGroup_le_gal₄ hP hg), e ⟨g, hg⟩ ⟨g, weilGroup_le_gal₄ hP hg⟩ rfl]
    · rw [WeilDeligneTheory.restrictConjCharacter_of_not_mem hg, WeilDeligneTheory.ch, subgroupExtendByZero_of_not_mem _ hg]
  have l := len_one (x := ptV k v) (π.f.par (ptV k v)) fun p m u =>
    res_zero f hP p (Multiset.count_ne_zero.1 (K p u ▸ Multiset.count_ne_zero.2 m))
  rw [← parameterLFactorInv_sup _ l, ← parC_chP, ← WeilDeligneTheory.P.par_L (x := ptV k v) V s, WeilDeligneTheory.P.par_N0 (x := ptV k v) V V0, eV]
  exact parameterLFactorInv_parC_eq_of_count_eq (x := ptV k v) K s
end SolubleTowers
