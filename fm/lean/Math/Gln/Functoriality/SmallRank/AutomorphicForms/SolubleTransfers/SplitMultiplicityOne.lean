import Gln.Functoriality.SmallRank.AutomorphicForms.SolubleTransfers.GroupRingCancellation
import Gln.Functoriality.SmallRank.GaloisRepresentations.HarrisTrick.WildCharacters
import Gln.Functoriality.SmallRank.ClassFieldTheory.CyclicExtensions.GrunwaldPrimeDegree
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.SplitInduction
import Gln.Functoriality.SmallRank.LFunctions.SatoTate.IntermediateStatements
import Gln.Functoriality.SmallRank.AutomorphicForms.CMBaseChange.UnramifiedHeckeCharacters
import Gln.Functoriality.SmallRank.AutomorphicForms.CMBaseChange.UnramifiedEpsilonFactor
import Gln.Functoriality.SmallRank.AutomorphicForms.QuadraticInduction.CharacterLPolynomials
import Gln.Functoriality.SmallRank.NumberFields.PlacesInExtensions.HeckeCharacterComponents
import Gln.Functoriality.SmallRank.AutomorphicForms.QuadraticBaseChange.RationalFieldTower
import Gln.Functoriality.SmallRank.LFunctions.TensorProduct.StrongMultiplicityOne
import Gln.Functoriality.SmallRank.AutomorphicForms.QuadraticInduction.Halving
import Gln.Functoriality.SmallRank.AutomorphicForms.TotallyRealFunctoriality.WeilCharacterTransfer
import Gln.Functoriality.SmallRank.AutomorphicForms.TotallyRealBaseChange.Induction
import Gln.Functoriality.SmallRank.ClassFieldTheory.CyclicExtensions.PrimeDegreePlaces
import Gln.Functoriality.SmallRank.ClassFieldTheory.CyclicExtensions.LocalComponents
section
open NumberField Filter Topology
open scoped Classical Pointwise
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SolubleTowers.SplitMultiplicityOne
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction
open UnitaryConverseTheorem.SolubleBaseChangeInduction (Q0 rationals_le)
theorem exists_place_modEq_one {l : ℕ} (l0 : l ≠ 0) {Q : AutomorphicTensorProduct.Pl Q0 → Prop} (hQ : ∀ᶠ v in cofinite, Q v) :
    ∃ v : AutomorphicTensorProduct.Pl Q0, Q v ∧ (ptV Q0 v).q ≡ 1 [MOD l] := by
  obtain ⟨e, he⟩ := ArtinSatoTate.Wt.plQ
  have fin := Filter.eventually_cofinite.1 hQ
  let M : ℕ := fin.toFinset.sup fun v => (e v : ℕ)
  obtain ⟨q, hq, h1, h2⟩ := Nat.exists_prime_gt_modEq_one M l0
  refine ⟨e.symm ⟨q, hq⟩, ?_, ?_⟩
  · by_contra h
    have : ((e (e.symm ⟨q, hq⟩) : Nat.Primes) : ℕ) ≤ M :=
      Finset.le_sup (f := fun v => (e v : ℕ)) (fin.mem_toFinset.2 h)
    simp at this
    omega
  · have e1 := (he (e.symm ⟨q, hq⟩)).1
    rw [ClassFieldsTheory.H.q_eq]
    simp only [ArtinSatoTate.PlaceNorm₂, Equiv.apply_symm_apply] at e1
    change Ideal.absNorm (e.symm ⟨q, hq⟩).asIdeal ≡ 1 [MOD l]
    rw [e1]; exact h2
theorem ex_gal {l : ℕ} (hl : l.Prime) {Q : AutomorphicTensorProduct.Pl Q0 → Prop} (hQ : ∀ᶠ v in cofinite, Q v) :
    ∃ (v : AutomorphicTensorProduct.Pl Q0) (ξ : Gal Q0 →* Multiplicative (ZMod l)) (N : Fld) (g : Gal Q0), Q v ∧ FiniteDimensional ℚ N ∧
      (∀ g : Gal Q0, (g : G) ∈ Gal N → ξ g = 1) ∧ (g : G) ∈ LocalInertiaGroup Q0 (ptV Q0 v).P ∧ ξ g = Multiplicative.ofAdd 1 := by
  obtain ⟨v, hv, hq⟩ := exists_place_modEq_one hl.ne_zero hQ
  obtain ⟨φ, -, -, H⟩ := PolarisedDeformation.hg.locCh ClassFieldsTheory.classFieldTheory_of_reciprocity (ptV Q0 v)
  obtain ⟨ψ, ⟨N, fN, hN⟩, ⟨g, gI, hg⟩, -⟩ := H l hl hq
  let P := (ptV Q0 v).P
  let ψ' : ∀ Q : Ideal Zb, AutomorphyLiftingStatement.loc Q0 Q →* Multiplicative (ZMod l) := fun Q =>
    if h : Q = P then ψ.comp (Subgroup.inclusion (by rw [h]; exact le_rfl)) else 1
  have e' : ∀ g : AutomorphyLiftingStatement.loc Q0 P, ψ' P g = ψ g := fun g => by
    simp only [ψ', dif_pos]
    rfl
  have hT : PolarisedDeformation.GreenbergWilesCohomology.Reps Q0 {P} := ⟨fun P' m => by rw [Finset.mem_singleton.1 m]; exact (ptV Q0 v).max, fun P₁ m P₂ m' _ => by
    rw [Finset.mem_singleton.1 m, Finset.mem_singleton.1 m']⟩
  obtain ⟨ξ, N', fN', a, -, c⟩ := PolarisedDeformation.hg.grunwald_character_trivial_at_real_places Q0 hl {P} hT ψ' (fun _ => N) (fun _ => fN) fun Q m g' hg' => by
    obtain rfl := Finset.mem_singleton.1 m
    rw [e']; exact hN _ hg'
  refine ⟨v, ξ, N', ⟨g, g.2.2⟩, hv, fN', a, gI, ?_⟩
  have := c P (Finset.mem_singleton_self _) g
  rw [e'] at this
  exact this.trans hg
theorem ex_kap {l : ℕ} (hl : l.Prime) {Q : AutomorphicTensorProduct.Pl Q0 → Prop} (hQ : ∀ᶠ v in cofinite, Q v) :
    ∃ (κ : Hecke Q0) (v : AutomorphicTensorProduct.Pl Q0), Q v ∧ (∀ x, κ.χ x ^ l = 1) ∧ ¬ ∀ u ∈ WeilDeligneTheory.F.CompletionUnits v, κ.loc v u = 1 := by
  have : NeZero l := ⟨hl.ne_zero⟩
  obtain ⟨v, ξ, N, g, hv, fN, a, gI, hg⟩ := ex_gal hl hQ
  let α : Gal Q0 →* ℂˣ := (AutomorphicTensorProduct.GrunwaldSplitAuxiliaryPlaces.zc l).comp ξ
  have hα : Continuous α := WeilDeligneTheory.F.cont_of_ker α (s := {g : Gal Q0 | (g : G) ∈ Gal N})
    (((isOpen_Gal N).preimage continuous_subtype_val).mem_nhds (show ((1 : Gal Q0) : G) ∈ Gal N from one_mem _)) fun b m => by
      show AutomorphicTensorProduct.GrunwaldSplitAuxiliaryPlaces.zc l (ξ b) = 1
      rw [a b m, map_one]
  let κ : Hecke Q0 := AutomorphicTensorProduct.GrunwaldSplitAuxiliaryPlaces.heckeCharOfGaloisChar₃ hα
  have art : AutomorphicRepresentationsGL.IsArt α κ := fun _ => rfl
  have hpow : ∀ b, α b ^ l = 1 := fun b => by
    show AutomorphicTensorProduct.GrunwaldSplitAuxiliaryPlaces.zc l (ξ b) ^ l = 1
    rw [← map_pow, AutomorphicTensorProduct.GrunwaldSplitAuxiliaryPlaces.multiplicative_zmod_pow_eq_one₃, map_one]
  refine ⟨κ, v, hv, fun x => art.pow hα l hpow x, fun hU => ?_⟩
  have e0 : (PolarisedDeformation.pt Q0 (ptV Q0 v).P (ptV Q0 v).max).v = v := IsDedekindDomain.HeightOneSpectrum.ext (ptV Q0 v).ov
  rw [← e0] at hU
  let x := PolarisedDeformation.pt Q0 (ptV Q0 v).P (ptV Q0 v).max
  have gW : (g : G) ∈ x.W := ((WeilDeligneTheory.weil.le x).1 gI)
  have d0 : deg x.k x.P (g : G) = 0 := ((WeilDeligneTheory.weil.ker x _ gW).1).2 gI
  have hn : weilReciprocityMap x ⟨_, gW⟩ ∈ WeilDeligneTheory.F.CompletionUnits x.v := WeilDeligneTheory.F.mem_completionUnits_iff_ord.2 ((WeilDeligneTheory.F.ord_weilReciprocityMap ClassFieldsTheory.classFieldTheory_of_reciprocity x ⟨_, gW⟩).trans (by
    rw [show deg x.k x.P _ = 0 from d0, neg_zero]))
  have e1 := LocalLanglandsCorrespondence.bct.eta_val hα art (ptV Q0 v).max ⟨_, gW⟩
  rw [hU _ hn] at e1
  have e2 : α g = 1 := e1.symm
  have e3 : AutomorphicTensorProduct.GrunwaldSplitAuxiliaryPlaces.zc l (ξ g) = 1 := e2
  rw [hg] at e3
  have e4 := AutomorphicTensorProduct.GrunwaldSplitAuxiliaryPlaces.zc_injective l (e3.trans (map_one _).symm)
  have e5 : (1 : ZMod l) = 0 := Multiplicative.ofAdd.injective (e4.trans ofAdd_zero.symm)
  have := Fact.mk hl
  exact one_ne_zero e5
end SolubleTowers.SplitMultiplicityOne
end
end
section
open NumberField Filter Topology
open scoped Classical Pointwise
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SolubleTowers.SplitMultiplicityOne
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
variable {k K : Fld} [NumberField k] [NumberField K]
theorem sph_unr (gl : Glob) {n : ℕ} (π : Cusp k (Fin n)) (hn : 0 < n) (η : Hecke k) {v : AutomorphicTensorProduct.Pl k} (s : (π.loc v).Sph)
    (s' : ((π.tw η).loc v).Sph) : ∃ t, lch η v = nu _ t := by
  obtain ⟨Z, -, a⟩ := BaseChangeAndInduction.SupportCharacterSeparation.sat_ex gl π hn s
  obtain ⟨Z', -, a'⟩ := BaseChangeAndInduction.SupportCharacterSeparation.sat_ex gl (π.tw η) hn s'
  obtain ⟨-, -, -, d, -, -, -, t, -⟩ := gl k n π v hn
  have c : Continuous (lch η v) := continuous_heckeChar_localChar η v
  have hd : 0 < dm (localComponentClass π v) := hn.trans_eq d.symm
  rw [(t η).1, supp_tw c hd, a] at a'
  have ne : Z ≠ 0 := fun e => (BaseChangeAndInduction.CyclicBaseChange₃.supp_ne_zero hd) (by rw [a, e]; rfl)
  obtain ⟨z, hz⟩ := Multiset.exists_mem_of_ne_zero ne
  have m : tw (lch η v) (ch (nu _ z)) ∈ Z'.map fun z => ch (nu _ z) := by
    rw [← a']; exact Multiset.mem_map_of_mem _ (Multiset.mem_map_of_mem _ hz)
  obtain ⟨z', -, e⟩ := Multiset.mem_map.1 m
  rw [twist_charClass] at e
  have e2 := congrArg cc e
  rw [centralChar_charClass (nu_cont _), centralChar_charClass (χ := lch η v * nu _ z) (c.mul (nu_cont _))] at e2
  refine ⟨z' - z, ?_⟩
  have e3 : (nu (ptV k v) (z' - z)) * nu (ptV k v) z = nu (ptV k v) z' := by
    rw [← nu_add]; congr 1; ring
  exact (mul_right_cancel (e2.symm.trans e3.symm))
theorem compNorm_ramified_of_ramified (h : k ≤ K) (κ : Hecke k) {w : AutomorphicTensorProduct.Pl K}
    (hI : ∀ P : Ideal Zb, P.under (𝓞 k) = (und h w).asIdeal → Ine P ≤ Gal K)
    (hr : ¬ ∀ u ∈ WeilDeligneTheory.F.CompletionUnits (und h w), κ.loc (und h w) u = 1) : ¬ ∃ t, lch (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm h κ) w = nu _ t := by
  rintro ⟨t, e⟩
  rw [localCharacter_nmH_eq_characterCompNorm rfl κ] at e
  have u : BaseChangeAndInduction.SupportCharacterSeparation.IsUnramifiedOfDegree (ptU h w) (ptV K w) (fd h w) :=
    ⟨pointUnder_le h w, fun g m => hI _ (ptU h w).ov m.1, by rw [ClassFieldsTheory.H.q_eq, ClassFieldsTheory.H.q_eq]; exact absNorm_eq_absNorm_placeUnder_pow₂ h w⟩
  have c : Continuous (lch κ (und h w)) := continuous_heckeChar_localChar κ _
  have c1 := CMBaseChange.conductor_comp_norm_of_unramified (x := ptU h w) (y := ptV K w) u (ω := lch κ (und h w)) c
  have c0 : cond (ptU h w) (lch κ (und h w)) = 0 := by
    rw [← c1]
    exact (congrArg (cond (ptV K w)) e).trans (BaseChangeAndInduction.QuadraticRadicalTower.cond_nu _ t)
  exact hr ((ClassFieldsTheory.H.cond_zero (x := ptU h w) c).1 c0)
theorem ofReal_pow_cpow (r : ℝ) (r0 : 0 < r) (f : ℕ) (z : ℂ) : (((r ^ f : ℝ) : ℝ) : ℂ) ^ z = ((r : ℂ) ^ z) ^ f := by
  rw [← Complex.cpow_nat_mul, Complex.cpow_def_of_ne_zero (by exact_mod_cast (pow_pos r0 f).ne'),
    Complex.cpow_def_of_ne_zero (by exact_mod_cast r0.ne'), ← Complex.ofReal_log (pow_pos r0 f).le, ← Complex.ofReal_log r0.le,
    Real.log_pow]
  push_cast; ring_nf
theorem localChar_compNorm_eq_one (h : k ≤ K) (κ : Hecke k) {l : ℕ} (hκ : ∀ x, κ.χ x ^ l = 1) {w : AutomorphicTensorProduct.Pl K} {z : ℂ}
    (e : lch κ (und h w) = nu _ z) (hd : l ∣ fd h w) : lch (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm h κ) w = 1 := by
  obtain ⟨m, hm⟩ := hd
  have t : ((((SymplecticTransfer.qv (und h w) : ℝ) : ℂ)) ^ (-z)) ^ l = 1 := by
    have e1 : (lch κ (und h w) (SymplecticTransfer.unif (und h w))) ^ l = 1 := by rw [localCharacter_apply]; exact hκ _
    rw [e] at e1
    have e2 := congrArg Units.val e1
    rw [Units.val_pow_eq_pow_val] at e2
    have e3 := BaseChangeAndInduction.QuadraticCharacterInduction.nu_unif (x := ptV k (und h w)) z
    exact (congrArg (· ^ l) e3.symm).trans e2
  have b : (((SymplecticTransfer.qv w : ℝ) : ℂ)) ^ (-z) = 1 := by
    rw [BaseChangeAndInduction.UnitarityOfLifts.residueCard_eq_pow_inertiaDeg₂ h w, hm]
    have := ofReal_pow_cpow (SymplecticTransfer.qv (und h w) : ℝ) (SymplecticTransfer.residueCard_pos₃ _) (l * m) (-z)
    rw [this, pow_mul, t, one_pow]
  rw [localCharacter_nmH_eq_characterCompNorm rfl κ, e, BaseChangeAndInduction.SupportCharacterSeparation.compNorm_absValuePow rfl]
  refine MonoidHom.ext fun a => Units.ext ?_
  have := BaseChangeAndInduction.QuadraticCharacterInduction.nu_apply (x := ptV K w) z a
  rw [this]
  show (((SymplecticTransfer.qv w : ℝ) : ℂ) ^ (-z)) ^ _ = 1
  rw [b, one_zpow]
end SolubleTowers.SplitMultiplicityOne
end
end
section
open NumberField Filter Topology
open scoped Classical Pointwise
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SolubleTowers
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction
open UnitaryConverseTheorem.SolubleBaseChangeInduction (Q0 rationals_le)
namespace SplitMultiplicityOne
theorem eq_zero_of_disjoint_of_satake_eq (I : In) (K : Fld) [NumberField K] {l : ℕ} (hl : l.Prime) (A B : Isob K)
    (h : ∀ᶠ w in cofinite, ¬ l ∣ fQ w → satI A w = satI B w) (dis : ∀ ρ, ρ ∈ A → ρ ∈ B → False) : A = 0 := by
  by_contra hA
  have hG := I.glob
  have s1 : ∀ᶠ w : AutomorphicTensorProduct.Pl K in cofinite, SphI A w := by
    have := (Filter.eventually_all_finset A.toFinset).2 fun π _ => BaseChangeAndInduction.UnitarityOfLifts.glob_sph hG π
    exact this.mono fun w hw π hπ => hw π (Multiset.mem_toFinset.2 hπ)
  have Qc : ∀ᶠ v : AutomorphicTensorProduct.Pl Q0 in cofinite, (∀ w ∈ ov (rationals_le K) v, SphI A w) ∧
      ∀ P : Ideal Zb, P.under (𝓞 Q0) = v.asIdeal → Ine P ≤ Gal K :=
    ((BaseChangeAndInduction.eventually_iff_forall_placesOver (h := rationals_le K)).1 s1).and (ClassFieldsTheory.A.ram_ae Q0 K)
  obtain ⟨κ, v, ⟨hs, hI⟩, hκ, hr⟩ := ex_kap hl Qc
  let χ := LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm (rationals_le K) κ
  have u0 : ∀ᶠ p : AutomorphicTensorProduct.Pl Q0 in cofinite, ∃ z, lch κ p = nu _ z := by
    filter_upwards [BaseChangeAndInduction.UnitarityOfLifts.glob_sph hG (cf (Hecke.one Q0).cusp one_pos),
      BaseChangeAndInduction.UnitarityOfLifts.glob_sph hG (cf ((Hecke.one Q0).cusp.tw κ) one_pos)] with p a b
    exact sph_unr hG _ one_pos κ a b
  have u1 := TotallyRealFunctoriality.x2.eventually_cofinite_under₂ (rationals_le K) u0
  have key : A + twI χ B = B + twI χ A := AutomorphicTensorProduct.strongMultiplicityOneNonunitary_holds I K _ _ (by
    filter_upwards [h, u1, TotallyRealFunctoriality.eventually_satake_twist hG χ A, TotallyRealFunctoriality.eventually_satake_twist hG χ B] with w h1 hz tA tB
    obtain ⟨z, hz⟩ := hz
    rw [TotallyRealFunctoriality.satakeOfIsobaric_add, TotallyRealFunctoriality.satakeOfIsobaric_add, tA, tB]
    by_cases d : l ∣ fQ w
    · have e := localChar_compNorm_eq_one (rationals_le K) κ hκ hz d
      have e1 : ((lch χ w (SymplecticTransfer.unif w) : ℂˣ) : ℂ) = 1 := by
        show ((lch (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm (rationals_le K) κ) w (SymplecticTransfer.unif w) : ℂˣ) : ℂ) = 1
        rw [e]; rfl
      simp only [e1, mul_one, Multiset.map_id']
      exact add_comm _ _
    · rw [h1 d])
  obtain ⟨ρ, hρ⟩ := Multiset.exists_mem_of_ne_zero hA
  have m : ρ ∈ B + twI χ A := key ▸ Multiset.mem_add.2 (.inl hρ)
  rcases Multiset.mem_add.1 m with m | m
  · exact dis ρ hρ m
  obtain ⟨ρ', hρ', rfl⟩ := Multiset.mem_map.1 m
  obtain ⟨w, rfl⟩ := BaseChangeAndInduction.exists_placeUnder_eq₂ (rationals_le K) v
  have mw : w ∈ ov (rationals_le K) (und (rationals_le K) w) := BaseChangeAndInduction.mem_placesOver₆.2 rfl
  exact compNorm_ramified_of_ramified (rationals_le K) κ hI hr (sph_unr hG ρ'.f ρ'.2 χ (hs w mw ρ' hρ') (hs w mw _ hρ))
end SplitMultiplicityOne
theorem splitSMO (I : In) : SplitSMO := by
  intro K _ l hl A B h
  have add : ∀ (X Y : Isob K) v, satI (X + Y) v = satI X v + satI Y v := TotallyRealFunctoriality.satakeOfIsobaric_add
  have e : (A - B) + B = (B - A) + A := by
    have := Multiset.union_comm A B
    rwa [Multiset.union_def, Multiset.union_def] at this
  have h' : ∀ᶠ w in cofinite, ¬ l ∣ fQ w → satI (A - B) w = satI (B - A) w := h.mono fun w hw d => by
    have := congrArg (fun X => satI X w) e
    simp only [add] at this
    rw [hw d] at this
    exact add_right_cancel this
  have dis : ∀ ρ, ρ ∈ A - B → ρ ∈ B - A → False := fun ρ h1 h2 => by
    have c1 := Multiset.count_pos.2 h1
    have c2 := Multiset.count_pos.2 h2
    rw [Multiset.count_sub] at c1 c2
    omega
  have z1 : A - B = 0 := SplitMultiplicityOne.eq_zero_of_disjoint_of_satake_eq I K hl _ _ h' dis
  have z2 : B - A = 0 := SplitMultiplicityOne.eq_zero_of_disjoint_of_satake_eq I K hl _ _ (h'.mono fun _ a d => (a d).symm) fun ρ a b => dis ρ b a
  exact le_antisymm (tsub_eq_zero_iff_le.1 z1) (tsub_eq_zero_iff_le.1 z2)
theorem splitC (I : In) : SplitC := by
  intro k k' _ _ d s σ η C hd A B h
  refine splitSMO I k' d hd A B ?_
  filter_upwards [h, TotallyRealFunctoriality.x2.eventually_cofinite_under₂ C.le (TotallyRealFunctoriality.QuadraticStepLifting.unr_ae C.le)] with w a u nd
  refine a ?_
  by_contra ns
  have P := AutomorphicTensorProduct.places k k' d s σ η C hd (und C.le w)
  obtain ⟨w', hw'⟩ := P.2.2.1.1 ns
  have one : {x | und C.le x = und C.le w} = {w'} := Set.ext fun x => by
    have := P.1 x
    rw [hw'] at this
    simpa using this.symm
  have ww : w = w' := by
    have : w ∈ ({w'} : Set (AutomorphicTensorProduct.Pl k')) := one ▸ rfl
    exact this
  have f1 : fd C.le w = d := by
    have := u
    rw [UnrIn, one, finsum_mem_singleton, AutomorphicTensorProduct.relfinrank_cyc C hd, ← ww] at this
    exact this
  refine nd ?_
  have t := BaseChangeAndInduction.fd_trans (rationals_le k) C.le w
  show d ∣ fd (rationals_le k') w
  have e : rationals_le k' = (rationals_le k).trans C.le := rfl
  rw [e, t, f1]
  exact Dvd.intro_left _ rfl
end SolubleTowers
end
end
