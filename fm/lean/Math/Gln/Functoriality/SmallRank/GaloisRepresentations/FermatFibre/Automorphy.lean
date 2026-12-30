import Gln.Functoriality.SmallRank.GaloisRepresentations.FermatFibre.Induction
import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurCompatibleSystems.CharacterExistence
import Gln.Functoriality.SmallRank.GaloisRepresentations.LiftingRings.MultisetTilings
import Gln.Functoriality.SmallRank.EllipticCurves.GaloisImage.Defs
import Gln.Functoriality.SmallRank.GaloisRepresentations.HarrisTrick.ChebotarevElement
import Gln.Functoriality.SmallRank.Curves.DiagonalCurves.PlacesAndInertia
section
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField
open AutomorphicRepresentationsGL (Cusp)
open PolarisedDeformation (Sph UnramifiedWithFrobeniusCharpoly)
noncomputable section
namespace TotallyRealModularity.D.w
open DworkFamily PolarisedDeformation CyclotomicEmbeddingExponent
open _root_.TotallyRealModularity.D.w.FermatQuadraticExtension (CMExtensionUnramifiedAway DihedralDatumUnramifiedAway)
variable {N l : ℕ} [Fact l.Prime] {j : Qb →+* Ql l} {J : Jac l j}

theorem eu_inv_mul_mul_pow (s g s' : G) (m : ℕ) : eu l (s⁻¹ * g * s') ^ m = (eu l s ^ m)⁻¹ * eu l g ^ m * eu l s' ^ m := by
  simp only [eu_eq_cyclotomic_epsO, map_mul, map_inv, mul_pow, inv_pow]

theorem l_not_N (h : RankTwoDworkParameters N) (hl : 4 * N + 7 < l) : ¬ l ∣ N := fun d => by
  have := Nat.le_of_dvd (by have := h.2; omega) d
  omega

theorem exists_dihedralDatum_iso_fermatFibre (stk : Z.StickelbergerHodgeTateWeights) (h : RankTwoDworkParameters N) (h1 : l ≡ 1 [MOD N]) (hl : 4 * N + 7 < l) (F : RankTwoDworkFamily N l j J) {K : Fld}
    (tK : TR K) (hK : K0 N 2 (N - 1) ≤ K) (det : ∀ g ∈ Gal K, eps l g * (gen (WeightZeroOneTwistedFibre F 0) g).val.det = 1) :
    ∃ (M : Fld) (θ : G → (Ol l)ˣ) (σ : Fin 2 → G) (T : Rep 2 (Ol l)), DihedralDatumUnramifiedAway N K M θ σ T ∧ Iso (Gal K) T (WeightZeroOneTwistedFibre F 0) := by
  have N0 : 0 < N := by have := h.2; omega
  have hlN := l_not_N h hl
  have fK : FiniteDimensional ℚ K := tK.1
  have cm := cmExtensionUnramifiedAway_sup_cyclotomic h tK fK hK
  obtain ⟨c, φ, hc⟩ := exists_complexConj
  have hc0 : GreenbergWilesCohomology.Conj c := ⟨φ, hc⟩
  have cK : c ∈ Gal K := FermatQuadraticExtension.complexConj_mem_gal₃ cm hc
  have om := om_neg_one_of_inv h fun z hz => complexConj_apply_rootOfUnity hc0 N0.ne' hz
  have sp := sg_mem_gal_and_om h cK om
  obtain ⟨b, θ, W, hb, -, hθ, iW, iso⟩ := fermat_fibre_iso_induced_jacobi_character h F fK hK sp
  obtain ⟨x, ux, H⟩ := stickelberger_weight_fermat_exponents (l := l) stk h h1
  have a0 := aa_ne_zero_of_eq_one_or_neg_one h hb
  have as := sum_aa_eq_zero h b
  set a := aa N b with ha
  set m := (N - 3) / 2 with hm
  set θ' : G → (Ol l)ˣ := fun g => eu l g ^ m * J.th N N a g with hθ'
  set d : Fin 2 → (Ol l)ˣ := fun i => (eu l (sg c i) ^ m)⁻¹ with hd
  set D : GL (Fin 2) (Ol l) := TensorProductLifting.dg (fun i (_ : G) => d i) 1 with hD
  set T : Rep 2 (Ol l) := LocalLiftingRing.cj D (TensorProductLifting.tw W fun g => eu l g ^ m) with hT
  have iT : Iso (Gal K) T (WeightZeroOneTwistedFibre F 0) :=
    Iso.trans (Iso.symm (⟨D, fun _ _ => rfl⟩ : Iso (Gal K) (TensorProductLifting.tw W fun g => eu l g ^ m) T)) (iso_tw _ iso)
  have leM : Gal (K ⊔ cyc N) ≤ Gal (cyc N) := Gal_anti le_sup_right
  have ind : TensorProductLifting.IsInd K (K ⊔ cyc N) (sg c) θ' T := fun g hg i i' => by
    show (D * TensorProductLifting.tw W (fun g => eu l g ^ m) g * D⁻¹).val i i' = _
    rw [hD, diagonal_conj_apply₂, tw_val, iW g hg i i']
    split_ifs with m'
    · rw [hθ _ m']
      show _ = ((eu l _ ^ m * J.th N N a _ : (Ol l)ˣ) : Ol l)
      rw [eu_inv_mul_mul_pow]
      simp only [hd, inv_inv, Units.val_mul]
      ring
    · simp
  have rth : IsRep (Gal (cyc N)) (c1 (J.th N N a)) := J.rep N N a N0 hlN (two_le h) a0 as
  have ch : TensorProductLifting.IsCh (Gal (K ⊔ cyc N)) θ' := WeilDeligneTheory.A.isWeilCharacter_mul (isCh_eu_pow _ m) (WeilDeligneTheory.A.isRep_rankOne_iff_isWeilCharacter.1 (rth.mono leM))
  refine ⟨K ⊔ cyc N, θ', sg c, T, ⟨cm, N0.ne', WeilDeligneTheory.A.isRep_rankOne_iff_isWeilCharacter.2 ch, fun P hP lP hN g hg => ?_, ⟨fun τ => wb N (x * Z.tOf N τ j * b),
    fun _ => wb_eq_zero_or_eq_one _, fun j' c' hc' => ?_, fun P hP lP => ?_⟩, ⟨fun i => (sp i).1, fun g hg => ?_⟩, ind, fun g hg => ?_⟩, iT⟩
  · have e1 : eu l g = 1 := by rw [eu_eq_cyclotomic_epsO]; exact CyclotomicEmbeddingExponent.epsO_eq_one_of_mem_inertia hP lP hg.1
    have e2 : J.th N N a g = 1 := CyclotomicEmbeddingExponent.c1_one (J.unr N N a P N0 hlN (two_le h) a0 as hP lP hN g ⟨hg.1, leM hg.2⟩)
    simp [hθ', e1, e2]
  · have o' := om_neg_one_of_inv h fun z hz => complexConj_apply_rootOfUnity hc' N0.ne' hz
    have e := tOf_comp N0 j' j o'
    have u := ((ux.mul (tOf_spec N0 j' j).1).mul (show IsUnit b by rcases hb with rfl | rfl <;> simp))
    have := neZ h
    have : Nontrivial (ZMod N) := ZMod.nontrivial_iff.2 (by have := h.2; omega)
    show wb N _ + wb N _ = 1
    rw [show x * Z.tOf N (j'.comp (c' : Qb →+* Qb)) j * b = -(x * Z.tOf N j' j * b) by rw [← e]; ring]
    exact wb_add_wb_neg_eq_one h u.ne_zero
  · have cw : IsCrystallineCharOfWeight (cyc N) P (J.th N N a) fun τ => Z.wt N N a (x * Z.tOf N τ j) :=
      ⟨(J.cris N N a P N0 hlN (two_le h) a0 as hP lP).1, H j J a a0 as P hP lP⟩
    have cw2 := (cw.tw (m : ℤ)).res cm.fd (k' := K ⊔ cyc N) (fun g hg => ⟨hg.1, leM hg.2⟩)
    have cw3 : IsCrystallineCharOfWeight (K ⊔ cyc N) P (fun g => WeilDeligneTheory.A.integralCyclotomicCharacter₂ l g ^ (m : ℤ) * J.th N N a g) fun τ => wb N (x * Z.tOf N τ j * b) :=
      cw2.charWeight_congr fun j' _ => by
        rw [wt_eq h (ux.mul (tOf_spec N0 j' j).1) hb]
        ring
    have cw4 : IsCrystallineCharOfWeight (K ⊔ cyc N) P θ' fun τ => wb N (x * Z.tOf N τ j * b) :=
      cw3.congr fun g _ => by simp [hθ', eu_eq_cyclotomic_epsO]
    exact ⟨cw4.1, cw4.2⟩
  · have nc : c⁻¹ ∉ Gal (K ⊔ cyc N) := fun q => cm.cx c hc0 (by simpa using inv_mem q)
    by_cases mg : g ∈ Gal (K ⊔ cyc N)
    · refine ⟨0, by simpa [sg] using mg, fun i hi => ?_⟩
      fin_cases i
      · rfl
      · exact absurd ((FermatQuadraticExtension.mul_iff cm (inv_mem cK) hg).1 hi |>.2 mg) nc
    · refine ⟨1, (FermatQuadraticExtension.mul_iff cm (inv_mem cK) hg).2 (iff_of_false nc mg), fun i hi => ?_⟩
      fin_cases i
      · exact absurd (by simpa [sg] using hi) mg
      · rfl
  · obtain ⟨Y, hY⟩ := iT.gen
    have := det g hg
    rwa [hY g hg, Units.val_mul, Units.val_mul, Matrix.det_units_conj] at this

theorem fermatFibre_automorphic (stk : Z.StickelbergerHodgeTateWeights) (C : TotallyRealAndCMFunctoriality.FunctorialityTheorems) (cc : CentralCharacterFromSatake) (h : RankTwoDworkParameters N) (h1 : l ≡ 1 [MOD N]) (hl : 4 * N + 7 < l)
    (F : RankTwoDworkFamily N l j J) (ι : Ql l ≃+* ℂ) (K : Fld) [NumberField K] (tK : TR K) (hK : K0 N 2 (N - 1) ≤ K)
    (det : ∀ g ∈ Gal K, eps l g * (gen (WeightZeroOneTwistedFibre F 0) g).val.det = 1) : ∃ π : Cusp K (Fin 2), W2 π ∧
      (∀ P : Ideal Zb, P.IsMaximal → (N : Zb) ∉ P → Sph π P) ∧
      ∃ B : Finset ℕ, ∀ P hP, Off B P → Sph π P ∧ UnramifiedWithFrobeniusCharpoly ι K P (WeightZeroOneTwistedFibre F 0) (hp2 π P hP) := by
  have N0 : N ≠ 0 := by have := h.2; omega
  have lp : l.Prime := Fact.out
  obtain ⟨M, θ, σ, T, D, iT⟩ := exists_dihedralDatum_iso_fermatFibre stk h h1 hl F tK hK det
  have : NumberField M := { to_finiteDimensional := D.cm.fd }
  obtain ⟨π, w2, hπ⟩ := FermatQuadraticExtension.seed_o (ι := ι) RamanujanSelberg.parU C cc D
  refine ⟨π, w2, fun P hP hN => (hπ P hP hN).1, insert l N.primeFactors, fun P hP o => ?_⟩
  have hN : (N : Zb) ∉ P := off_N hP N0 fun p hp => o p (Finset.mem_insert_of_mem hp) (Nat.prime_of_mem_primeFactors hp)
  have lP : (l : Zb) ∉ P := o l (Finset.mem_insert_self _ _) lp
  obtain ⟨s, f⟩ := hπ P hP hN
  obtain ⟨f1, f2⟩ := f lP
  refine ⟨s, iT.unram f1, fun φ hφ => ?_⟩
  obtain ⟨Y, hY⟩ := iT.gen
  rw [hY _ (inv_mem hφ.1), Units.val_mul, Units.val_mul, Matrix.coe_units_inv, Matrix.charpoly_units_conj]
  exact f2 φ hφ

end TotallyRealModularity.D.w
end
end
section
open PadicHodge PadicHodge.Z TameTaylorWilesSystems.AinfFrobeniusEquations TameTaylorWilesSystems.Fr TameTaylorWilesSystems Matrix IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement
noncomputable section
namespace TotallyRealModularity.D.w
variable {l : ℕ} [Fact l.Prime] {n h : ℕ}

set_option maxHeartbeats 1600000 in
theorem auxiliary_property₃ (hex : ∀ (p : ℕ) [Fact p.Prime], TameTaylorWilesSystems.T.FontaineLaffailleExistence p) (hmor : ∀ (p : ℕ) [Fact p.Prime], TameTaylorWilesSystems.T.FontaineLaffailleFunctorial p)
    (hcr : ∀ (p : ℕ) [Fact p.Prime], TameTaylorWilesSystems.T.FontaineLaffailleCrystalline p) (hsub : ∀ (p : ℕ) [Fact p.Prime], TameTaylorWilesSystems.T.FontaineLaffailleSubobjects p)
    (hess : ∀ (p : ℕ) [Fact p.Prime], TameTaylorWilesSystems.T.FontaineLaffailleEssentialSurjectivity p) (k : Fld) (P : Ideal Zb)
    (σ : Rep n (Ol l)) (μ : Fin n → ℕ) (X : GL (Fin n) (kl l)) (hl : 4 * h + 7 < l) (a : LocalLiftingRing.At l k P) (hd : Dec P ≤ Gal k)
    (hμ : ∀ i, μ i ≤ h) (hc : PadicHodge.D.cris n l k P σ)
    (hdr : PadicHodge.D.dR n l k P σ fun _ => Finset.univ.val.map fun i => (μ i : ℤ))
    (htri : ∀ g ∈ AutomorphyLiftingStatement.loc k P, (LocalLiftingRing.cj X (red σ) g).val.BlockTriangular id) (g : G) (hg : g ∈ Ine P) (ε : Ol l)
    (hε : (ε : Ql l) * eps l g = 1) :
    (red σ g).val.charpoly = ∏ i, (Polynomial.X - Polynomial.C (residue (Ol l) ε ^ μ i)) := by
  obtain ⟨j, hj⟩ := (trans l).ex P a.2.1 a.2.2
  have hb : Box n h k P σ := ⟨hc, _, hdr, fun _ _ x hx => by
    obtain ⟨i, -, rfl⟩ := Multiset.mem_map.1 hx
    exact ⟨by positivity, by exact_mod_cast hμ i⟩⟩
  obtain ⟨E, ρ, X', μ', Y, fd, e, hf, hdr'⟩ := exists_isFontaineLaffaille (hess l) (hcr l) (by omega) a hd hj hb
  have hw : Finset.univ.val.map μ' = Finset.univ.val.map μ :=
    multiset_map_eq_of_intCast_eq ((deRhamWithHodgeTateWeights.ht hdr' hj 1).uniq (deRhamWithHodgeTateWeights.ht hdr hj 1))
  obtain ⟨E', le, fd', lift⟩ := ex_E' E X.val
  have hf' := ((hex l n h (OE E) X' μ' (finL E) (by omega) hf.le).2.2 (OE E') (inc le)).1 ρ Y hf
  have hF := ((hex l n h (OE E') _ μ' (finL E') (by omega) hf.le).2.2 (ResidueField (OE E'))
    (AinfFrobeniusEquations.res l (OE E'))).1 _ _ hf'
  have := fin_res E'
  choose o ho using lift
  let TF : Matrix (Fin n) (Fin n) (ResidueField (OE E')) := fun a b => AinfFrobeniusEquations.res l (OE E') (o a b)
  have hT : TF.map (iota E') = X.val := by ext a b; exact (iota_res E' (o a b)).trans (ho a b)
  have hdet : TF.det ≠ 0 := fun h0 => by
    have := congrArg (iota E') h0
    rw [RingHom.map_det, RingHom.mapMatrix_apply, hT, map_zero] at this
    exact ((Matrix.isUnit_iff_isUnit_det _).1 X.isUnit).ne_zero this
  let T := Matrix.GeneralLinearGroup.mkOfDetNeZero TF hdet
  have hFT := isFontaineLaffaille_conj hF T
  set ι := iota E'
  set ρF := BreuilKisin.psh (AinfFrobeniusEquations.res l (OE E')).toRingHom (BreuilKisin.psh (inc le).toRingHom ρ)
  have ent : ∀ γ, (ρF γ).val.map ι = (red σ (res j γ)).val := fun γ => by
    ext a b
    show LarsenPink.integersToResidueClosure E' (inc le ((ρ γ).val a b)) = residue (Ol l) ((σ (res j γ)).val a b)
    exact congrArg (residue (Ol l)) (Subtype.ext (FontaineLaffailleLifts.entry_eq_of_eq_pullback e γ a b))
  have hTv : T.val.map ι = X.val := hT
  have hinv : (T⁻¹ : GL (Fin n) _).val.map ι = (X⁻¹ : GL (Fin n) _).val := by
    have h1 : X.val * (T⁻¹ : GL (Fin n) _).val.map ι = 1 := by
      rw [← hTv, ← Matrix.map_mul, Units.mul_inv, Matrix.map_one _ (map_zero _) (map_one _)]
    calc _ = ((X⁻¹ : GL (Fin n) _).val * X.val) * (T⁻¹ : GL (Fin n) _).val.map ι := by
          rw [Units.inv_mul, Matrix.one_mul]
      _ = _ := by rw [Matrix.mul_assoc, h1, Matrix.mul_one]
  have cjmap : ∀ γ, (T * ρF γ * T⁻¹).val.map ι = (LocalLiftingRing.cj X (red σ) (res j γ)).val := fun γ => by
    simp only [Units.val_mul, Matrix.map_mul]
    rw [hTv, ent γ, hinv]; rfl
  have mem : ∀ γ, res j γ ∈ loc k P := fun γ => by
    have : γ ∈ localGaloisComap j k P := by rw [localSubgroup_eq_top hd hj]; trivial
    exact this
  have tri : ∀ γ, (T * ρF γ * T⁻¹).val.BlockTriangular id := fun γ a b hab => ι.injective (by
    rw [map_zero]
    have := congrFun (congrFun (cjmap γ) a) b
    rw [Matrix.map_apply] at this
    rw [this]
    exact htri (res j γ) (mem γ) hab)
  obtain ⟨t, ht, hdiag⟩ := flag (hsub l) (hmor l) (by omega) hFT tri
  obtain ⟨γ, rfl⟩ : g ∈ (res j).range := by rw [(trans l).range P j hj]; exact Ine_le_Dec P hg
  have hdeg : Deg γ 0 0 := ((trans l).ine P j γ hj).1 hg
  have hcj : (LocalLiftingRing.cj X (red σ) (res j γ)).val = X.val * (red σ (res j γ)).val * X.val⁻¹ := by
    simp [LocalLiftingRing.cj, Matrix.coe_units_inv]
  have hεO : ε * zO (chi γ) = 1 := Subtype.ext (by
    have e1 := (trans l).eps j γ
    rw [cyclotomicCharacter_val_eq_algebraMap] at e1
    change (ε : Ql l) * algebraMap ℤ_[l] (Ql l) (chi γ) = 1
    rw [← e1, hε])
  have dg : ∀ a, (LocalLiftingRing.cj X (red σ) (res j γ)).val a a = residue (Ol l) ε ^ t a := fun a => by
    have h1 := congrArg ι (hdiag γ hdeg a)
    rw [map_mul, map_pow, map_one, residueEmbedding_algebraMap_padicInt] at h1
    have h2 := congrFun (congrFun (cjmap γ) a) a
    rw [Matrix.map_apply] at h2
    rw [← h2]
    have h3 := congrArg (residue (Ol l)) hεO
    rw [map_mul, map_one] at h3
    have h4 := congrArg (· ^ t a) h3
    simp only [one_pow] at h4
    linear_combination (residue (Ol l) ε ^ t a) * h1 - ι ((T * ρF γ * T⁻¹).val a a) * h4
  rw [← charpoly_units_conj X, ← hcj, charpoly_tri (htri _ (mem γ))]
  simp only [dg]
  have pm : ∀ s : Fin n → ℕ, ∏ a, (Polynomial.X - Polynomial.C (residue (Ol l) ε ^ s a)) =
      ((Finset.univ.val.map s).map fun m => Polynomial.X - Polynomial.C (residue (Ol l) ε ^ m)).prod :=
    fun s => by rw [Multiset.map_map]; rfl
  rw [pm t, pm μ, ht, hw]

open EllipticTateModule.BigImagePersistence
open PolarisedDeformation (Big)

theorem big_core {L M : Fld} {ρb : Rep 2 (kl l)} (Y : GL (Fin 2) (kl l)) (l2 : 3 < l) (hom : IsHom (Gal L) ρb)
    (fi : (ρb '' (Gal L : Set G)).Finite)
    (dg : ∀ g ∈ Gal L, g ∈ Gal M → ∃ p q : kl l, (Y * ρb g * Y⁻¹).val = !![p, 0; 0, q])
    (an : ∀ g ∈ Gal L, g ∉ Gal M → (Y * ρb g * Y⁻¹).val 0 0 = 0 ∧ (Y * ρb g * Y⁻¹).val 1 1 = 0)
    (two : ∀ g ∈ Gal L, g * g ∈ Gal M) {t d : G} (tT : t ∈ Gal L ⊓ Gal (cyc l)) (tM : t ∉ Gal M)
    (dT : d ∈ Gal L ⊓ Gal (cyc l)) {p q : kl l} (hd : (Y * ρb d * Y⁻¹).val = !![p, 0; 0, q]) (pq : p ≠ q) :
    Big L ρb := by
  have hp : l.Prime := Fact.out
  have homT : IsHom (Gal L ⊓ Gal (cyc l)) ρb := fun a ha b hb => hom a ha.1 b hb.1
  have irr : Irr (Gal L ⊓ Gal (cyc l)) ρb := fun V hV =>
    eq_bot_or_top_of_conj_diagonal_antidiagonal_stable (ρb d) (ρb t) Y p q V pq hd (an t tT.1 tM).1 (an t tT.1 tM).2 (hV _ dT) (hV t tT)
  let φ : (Gal L ⊓ Gal (cyc l) : Subgroup G) →* GL (Fin 2) (kl l) :=
    MonoidHom.mk' (fun g => ρb g.1) (fun a b => homT a a.2 b b.2)
  have hU : ((φ.range : Subgroup _) : Set (GL (Fin 2) (kl l))) = ρb '' (Gal L ⊓ Gal (cyc l) : Subgroup G) := by
    ext x; simp [φ]
  have fin : Finite φ.range := by
    have : (φ.range : Set (GL (Fin 2) (kl l))).Finite := fi.subset (by
      rw [hU]; exact Set.image_mono fun g hg => hg.1)
    exact this.to_subtype
  have card : ¬ l ∣ Nat.card φ.range := fun dv => by
    obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' l dv
    obtain ⟨g, hg⟩ := x.2
    have gL := g.2.1
    have xl : ρb g.1 ^ l = 1 := by
      have := pow_orderOf_eq_one x
      rw [hx] at this
      have e := congrArg Subtype.val this
      rw [Subgroup.coe_pow, ← hg] at e
      exact e
    have e2 : (ρb g.1) ^ 2 = 1 := by
      obtain ⟨a, b, hab⟩ := dg _ (mul_mem gL gL) (two _ gL)
      have s : Y * ρb (g.1 * g.1) * Y⁻¹ = Y * (ρb g.1) ^ 2 * Y⁻¹ := by rw [hom _ gL _ gL, sq]
      have c : (Y * (ρb g.1) ^ 2 * Y⁻¹) ^ l = 1 := by
        rw [show Y * (ρb g.1) ^ 2 * Y⁻¹ = (Y * ρb g.1 * Y⁻¹) ^ 2 from conj_pow.symm, ← pow_mul, mul_comm, pow_mul,
          show (Y * ρb g.1 * Y⁻¹) ^ l = Y * ρb g.1 ^ l * Y⁻¹ from conj_pow, xl]
        simp
      rw [← s] at c
      have cv := congrArg Units.val c
      rw [Units.val_pow_eq_pow_val, hab, Units.val_one] at cv
      have pw : ∀ n : ℕ, (!![a, 0; 0, b] : Matrix (Fin 2) (Fin 2) (kl l)) ^ n = !![a ^ n, 0; 0, b ^ n] := fun n => by
        induction n with
        | zero => simp [Matrix.one_fin_two]
        | succ n ih => rw [pow_succ, ih]; simp [pow_succ]
      rw [pw] at cv
      have c0 := congrFun (congrFun cv 0) 0
      have c1 := congrFun (congrFun cv 1) 1
      simp at c0 c1
      have a1 : a = 1 := frobenius_inj (kl l) l (by simpa [frobenius_def] using c0)
      have b1 : b = 1 := frobenius_inj (kl l) l (by simpa [frobenius_def] using c1)
      have e3 : Y * ρb (g.1 * g.1) * Y⁻¹ = 1 := Units.ext (by
        rw [hab, a1, b1, Units.val_one, Matrix.one_fin_two])
      rw [s] at e3
      have := conj_eq_one_iff.1 e3
      exact this
    have xx : x ^ 2 = 1 := Subtype.ext (by rw [Subgroup.coe_pow, ← hg]; exact e2)
    have := orderOf_dvd_of_pow_eq_one xx
    rw [hx] at this
    exact absurd (Nat.le_of_dvd two_pos this) (by omega)
  obtain ⟨_, _, _, ad, _⟩ := TameTaylorWilesSystems.adPrime 2 l (Gal L ⊓ Gal (cyc l)) ρb φ.range (by norm_num) homT irr hU card
  exact ⟨irr, ad, fun e => by omega⟩

end TotallyRealModularity.D.w
end
end
section
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField
open EllipticTateModule (ez um)
noncomputable section
namespace TotallyRealModularity.D.w
open DworkFamily PolarisedDeformation CyclotomicEmbeddingExponent
open EllipticTateModule.BigImagePersistence (unitsToZMod_surjective um_ez_eq_modCyclotomicCharacter mem_cyc conj_mem_inertia_smul₉ max_smul nat_smul anti_ne comm_ne)
variable {N l : ℕ} [Fact l.Prime] {j : Qb →+* Ql l} {J : Jac l j}

theorem eps_neg {g : G} (e : modCyclotomicCharacter l g = -1) : ‖eps l g + 1‖ < 1 := by
  have h0 : eps l g + 1 = algebraMap ℚ_[l] (Ql l) (((ez l g).val + 1 : ℤ_[l]) : ℚ_[l]) := by
    simp [eps, ez]
  rw [h0, norm_algebraMap']
  refine PadicInt.mem_nonunits.1 ?_
  show _ ∈ IsLocalRing.maximalIdeal ℤ_[l]
  rw [← PadicInt.ker_toZMod, RingHom.mem_ker, map_add, map_one]
  have : PadicInt.toZMod (ez l g).val = -1 := by
    show (modCyclotomicCharacter l g : ZMod l) = -1
    rw [e]; simp
  rw [this]; simp

theorem inertia_le_gal_cyc (h : RankTwoDworkParameters N) {P : Ideal Zb} (hP : P.IsMaximal) (NP : (N : Zb) ∉ P) : Ine P ≤ Gal (cyc N) := fun g hg =>
  mem_Gal_cyc.2 fun z hz => by
    have := hP.isPrime
    have N0 : 0 < N := by have := h.2; omega
    let y : Zb := ⟨z, IsIntegral.of_pow N0 (hz ▸ isIntegral_one)⟩
    exact congrArg (fun x : Zb => (x : Qb)) (inertia_smul_rootOfUnity₃ (z := y) NP (NumberField.RingOfIntegers.ext hz) hg)

theorem t_const (h : RankTwoDworkParameters N) {Q : Ideal Zb} (hQ : Dec Q ≤ Gal (cyc N)) {j₁ j₂ : Qb →+* Ql l} (hj : PadicHodge.Ind j₁ Q)
    (hj' : PadicHodge.Ind j₂ Q) (j : Qb →+* Ql l) : Z.tOf N j₂ j = Z.tOf N j₁ j := by
  have N0 : 0 < N := by have := h.2; omega
  obtain ⟨γ, hγ⟩ := (PadicHodge.trans l).conj Q j₁ j₂ hj hj'
  have m : PadicHodge.res j₁ γ ∈ Dec Q := by
    rw [← (PadicHodge.trans l).range Q j₁ hj]
    exact ⟨γ, rfl⟩
  refine uniq_t N0 j₂ j (tOf_spec N0 j₂ j).2 fun z hz => ?_
  have e : j₂ z = j₁ z := by
    rw [hγ, ← PadicHodge.res_spec, mem_Gal_cyc.1 (hQ m) z hz]
  rw [e]
  exact (tOf_spec N0 j₁ j).2 z hz

theorem crystalline_character_on_inertia_eq_epsO_inv_pow {χ : G → (Ol l)ˣ} {k : Fld} {P : Ideal Zb} (hl : 11 < l) (hd : Dec P ≤ Gal k) {w : ℕ} (w1 : w ≤ 1)
    (c : IsCrystallineCharOfWeight k P χ fun _ => (w : ℤ)) {g : G} (hg : g ∈ Ine P) :
    IsLocalRing.residue (Ol l) (χ g : Ol l) = IsLocalRing.residue (Ol l) (((WeilDeligneTheory.A.integralCyclotomicCharacter₂ l g)⁻¹ : (Ol l)ˣ) : Ol l) ^ w := by
  have e := auxiliary_property₃ (h := 1) (fun p _ => TameTaylorWilesSystems.fLex p) (fun p _ => TameTaylorWilesSystems.fLmor p) (fun p _ => TameTaylorWilesSystems.fontaineLaffailleCrystalline_holds p) (fun p _ => TameTaylorWilesSystems.fLsub' p)
    (fun p _ => TameTaylorWilesSystems.fLess' p) k P (c1 χ) (fun _ => w) 1 (by omega) c.at hd (fun _ => w1) c.1 c.2
    (fun g _ a b hab => by
      exact absurd hab (by simp [Subsingleton.elim a b])) g hg (((WeilDeligneTheory.A.integralCyclotomicCharacter₂ l g)⁻¹ : (Ol l)ˣ) : Ol l) (by
      have := WeilDeligneTheory.A.coe_integralCyclotomicCharacter (l := l) g
      rw [← this]
      have : (((WeilDeligneTheory.A.integralCyclotomicCharacter₂ l g)⁻¹ * WeilDeligneTheory.A.integralCyclotomicCharacter₂ l g : (Ol l)ˣ) : Ol l) = 1 := by simp
      exact congrArg (fun x : Ol l => (x : Ql l)) this)
  rw [quotientKrullDim.charpoly1] at e
  have e2 : (red (c1 χ) g).val 0 0 = IsLocalRing.residue (Ol l) (χ g : Ol l) := by
    simp [red, TensorProductLifting.diagonalCharacters_val₂]
  rw [e2] at e
  simpa using e

theorem fermatFibre_big_and_exists_trace_zero (stk : Z.StickelbergerHodgeTateWeights) (h : RankTwoDworkParameters N) (h1 : l ≡ 1 [MOD N]) (hl : 4 * N + 7 < l) (F : RankTwoDworkFamily N l j J) {L : Fld}
    (fL : FiniteDimensional ℚ L) (hL : K0 N 2 (N - 1) ≤ L) (uL : UnramIn l L) {s₀ : G} (sL : s₀ ∈ Gal L)
    (sN : s₀ ∉ Gal (cyc N)) : Big L (red (WeightZeroOneTwistedFibre F 0)) ∧ ∃ g ∈ Gal L, ‖eps l g + 1‖ < 1 ∧ (red (WeightZeroOneTwistedFibre F 0) g).val.trace = 0 := by
  have N7 := h.2
  have N0 : 0 < N := by omega
  have hlN := l_not_N h hl
  have lp : l.Prime := Fact.out
  have o0 := (mem_gal_cyc_or_inv_on_rootsOfUnity h (Gal_anti hL sL)).resolve_left sN
  have om := om_neg_one_of_inv h o0
  have sp := sg_mem_gal_and_om h sL om
  obtain ⟨b, θ, W, hb, -, hθ, iW, iso⟩ := fermat_fibre_iso_induced_jacobi_character h F fL hL sp
  obtain ⟨x, ux, H⟩ := stickelberger_weight_fermat_exponents (l := l) stk h h1
  have a0 := aa_ne_zero_of_eq_one_or_neg_one h hb
  have as := sum_aa_eq_zero h b
  set a := aa N b with ha
  set m := (N - 3) / 2 with hm
  set σ := sg s₀ with hσ
  set ψ : Fin 2 → G → (Ol l)ˣ := fun i g => eu l g ^ m * J.th N N a ((σ i)⁻¹ * g * σ i) with hψ
  set A : Rep 2 (Ol l) := TensorProductLifting.tw W fun g => eu l g ^ m with hA'
  obtain ⟨X, hX⟩ := iso_tw (fun g => eu l g ^ m) iso
  set Y := (rd X)⁻¹ with hY
  have eY : ∀ g ∈ Gal L, Y * red (WeightZeroOneTwistedFibre F 0) g * Y⁻¹ = red A g := fun g hg => by
    have e : red (WeightZeroOneTwistedFibre F 0) g = rd X * red A g * (rd X)⁻¹ := by
      have := hX g hg
      show Matrix.GeneralLinearGroup.map _ (WeightZeroOneTwistedFibre F 0 g) = _
      rw [show WeightZeroOneTwistedFibre F 0 g = X * A g * X⁻¹ from this]
      simp [red, rd, map_mul, map_inv]
    rw [e, hY]
    group
  have dgA : ∀ g ∈ Gal (L ⊔ cyc N), A g = TensorProductLifting.dg ψ g := fun g hg => by
    have e := induced_eq_diagonal_conj_jacobiSum h (fun i => (sp i).1) (fun i => (sp i).2) hθ iW hg
    have := tw_conj W (fun g => eu l g ^ m) (fun i g => J.th N N a ((σ i)⁻¹ * g * σ i)) 1 g (by rw [e]; simp)
    simpa using this
  have dA : ∀ g ∈ Gal (L ⊔ cyc N), (red A g).val = !![IsLocalRing.residue (Ol l) (ψ 0 g : Ol l), 0; 0,
      IsLocalRing.residue (Ol l) (ψ 1 g : Ol l)] := fun g hg => by
    have e : ∀ i i', (red A g).val i i' = IsLocalRing.residue (Ol l) ((TensorProductLifting.dg ψ g).val i i') := fun i i' => by
      rw [← dgA g hg]; rfl
    ext i i'
    rw [e, TensorProductLifting.diagonalCharacters_val₂]
    fin_cases i <;> fin_cases i' <;> simp
  have nM : ∀ g ∈ Gal L, g ∉ Gal (L ⊔ cyc N) → g ∉ Gal (cyc N) := fun g hg n c =>
    n (by rw [Gal_sup]; exact Subgroup.mem_inf.2 ⟨hg, c⟩)
  have aA : ∀ g ∈ Gal L, g ∉ Gal (L ⊔ cyc N) → (red A g).val 0 0 = 0 ∧ (red A g).val 1 1 = 0 := fun g hg n => by
    have q : ∀ i, (A g).val i i = 0 := fun i => by
      rw [hA', tw_val, iW g hg i i, if_neg, mul_zero]
      intro c
      rw [Gal_sup] at c
      have := cyc_conj (Subgroup.mem_inf.1 c).2 (σ i)⁻¹
      exact nM g hg n (by simpa [mul_assoc] using this)
    have e : ∀ i, (red A g).val i i = IsLocalRing.residue (Ol l) ((A g).val i i) := fun _ => rfl
    rw [e, e, q, q]
    simp
  have two : ∀ g ∈ Gal L, g * g ∈ Gal (L ⊔ cyc N) := fun g hg => by
    rw [Gal_sup]
    refine Subgroup.mem_inf.2 ⟨mul_mem hg hg, ?_⟩
    rcases mem_gal_cyc_or_inv_on_rootsOfUnity h (Gal_anti hL hg) with c | c
    · exact mul_mem c c
    · refine mem_Gal_cyc.2 fun z hz => ?_
      show g (g z) = z
      rw [c z hz, c _ (by rw [inv_pow, hz, inv_one]), inv_inv]
  have rV : IsRep (Gal L) (WeightZeroOneTwistedFibre F 0) := AutomorphicRepresentationsGL.rep_tw (F.rep L 1 0 fL hL (one_mem _) (zero_mem _) one_ne_zero (by
    rw [zero_pow N0.ne']; exact zero_ne_one)) (isCh_eu_pow _ _)
  obtain ⟨P, hP, lP⟩ := exists_over lp
  have NQ : ∀ Q : Ideal Zb, Q.IsMaximal → (l : Zb) ∈ Q → (N : Zb) ∉ Q := fun Q hQ lQ =>
    LocalLiftingRing.B.not_mem_cop hQ lQ ((Nat.Prime.coprime_iff_not_dvd lp).2 hlN).symm
  have iL : ∀ Q : Ideal Zb, Q.IsMaximal → (l : Zb) ∈ Q → Ine Q ≤ Gal L := fun Q hQ lQ => uL Q hQ lQ
  have iM : ∀ Q : Ideal Zb, Q.IsMaximal → (l : Zb) ∈ Q → Ine Q ≤ Gal (L ⊔ cyc N) := fun Q hQ lQ => by
    rw [Gal_sup]
    exact le_inf (iL Q hQ lQ) (inertia_le_gal_cyc h hQ (NQ Q hQ lQ))
  have cor : ∀ β : (ZMod l)ˣ, ∃ t ∈ Gal L, t ∉ Gal (L ⊔ cyc N) ∧ modCyclotomicCharacter l t = β := fun β => by
    obtain ⟨u, hu⟩ := unitsToZMod_surjective ((modCyclotomicCharacter l s₀)⁻¹ * β)
    obtain ⟨i, iI, iu⟩ := EllipticTateModule.InertiaCyclotomicReciprocity.cyclotomic_surjective_on_inertia P hP lP u
    refine ⟨s₀ * i, mul_mem sL (iL P hP lP iI), fun c => ?_, ?_⟩
    · rw [Gal_sup] at c
      have := mul_mem (Subgroup.mem_inf.1 c).2 (inv_mem (inertia_le_gal_cyc h hP (NQ P hP lP) iI))
      exact sN (by simpa using this)
    · rw [map_mul, ← um_ez_eq_modCyclotomicCharacter i, iu, hu]; simp
  obtain ⟨w, wL, wM, we⟩ := cor (-1)
  have tr0 : (red (WeightZeroOneTwistedFibre F 0) w).val.trace = 0 := by
    have q := aA w wL wM
    rw [← Matrix.trace_units_conj Y, ← Units.val_mul, ← Units.val_mul, eY w wL, Matrix.trace_fin_two, q.1, q.2, add_zero]
  obtain ⟨t, tL, tM, te⟩ := cor 1
  have tT : t ∈ Gal L ⊓ Gal (cyc l) := Subgroup.mem_inf.2 ⟨tL, mem_cyc.2 te⟩
  have nz : ∀ n : ℕ, 0 < n → n < l → (n : ZMod l) ≠ 0 := fun n n0 nl e => by
    have := (ZMod.natCast_eq_zero_iff n l).1 e
    exact absurd (Nat.le_of_dvd n0 this) (by omega)
  have two0 : (2 : ZMod l) ≠ 0 := by exact_mod_cast nz 2 (by omega) (by omega)
  obtain ⟨u, hu⟩ := unitsToZMod_surjective (Units.mk0 (2 : ZMod l) two0)
  obtain ⟨y, yI, yu⟩ := EllipticTateModule.InertiaCyclotomicReciprocity.cyclotomic_surjective_on_inertia P hP lP u
  have eh : (modCyclotomicCharacter l y : ZMod l) = 2 := by rw [← um_ez_eq_modCyclotomicCharacter, yu, hu]; rfl
  have hdec : Dec P ≤ Gal (cyc N) := dec_cyc lp h1 hP lP (NQ P hP lP)
  obtain ⟨j₁, hj₁⟩ := (PadicHodge.trans l).ex P hP lP
  set yv := x * Z.tOf N j₁ j * b with hyv
  have cw : ∀ (i : Fin 2) (c : ZMod N), (c = 1 ∨ c = -1) → ActsOnRootsOfUnityByPow N (σ i) c → IsCrystallineCharOfWeight (cyc N) P (ψ i) fun _ => wb N (c * yv) := fun i c hc oc => by
    have c0 := cw_jacobiSum_conj h hlN a0 as (H j J a a0 as) (σ i) hP lP
    have c2 : IsCrystallineCharOfWeight (cyc N) P (fun g => WeilDeligneTheory.A.integralCyclotomicCharacter₂ l g ^ (m : ℤ) * J.th N N a ((σ i)⁻¹ * g * σ i)) fun _ => wb N (c * yv) :=
      (c0.tw (m : ℤ)).charWeight_congr fun j' hj' => by
        rw [wt_pair h ux hb hc oc j', t_const h hdec hj₁ hj' j]
        ring
    exact c2.congr fun g _ => by simp [hψ, eu_eq_cyclotomic_epsO]
  have o1 : ActsOnRootsOfUnityByPow N (σ 0) 1 := by
    have := (sp 0).2
    rwa [show un N 0 = 1 by simp [un]] at this
  have c0 := cw 0 1 (.inl rfl) o1
  have c1 := cw 1 (-1) (.inr rfl) om
  rw [one_mul] at c0
  rw [neg_one_mul] at c1
  set e1 := IsLocalRing.residue (Ol l) (((WeilDeligneTheory.A.integralCyclotomicCharacter₂ l y)⁻¹ : (Ol l)ˣ) : Ol l) with he1
  have e12 : e1 * 2 = 1 := by
    have r := ha2.res_eps (t := l) y
    rw [eh] at r
    have r2 : IsLocalRing.residue (Ol l) (WeilDeligneTheory.A.integralCyclotomicCharacter₂ l y : Ol l) = 2 := by rw [r]; exact map_ofNat _ 2
    have := congrArg (IsLocalRing.residue (Ol l)) (show ((((WeilDeligneTheory.A.integralCyclotomicCharacter₂ l y)⁻¹ : (Ol l)ˣ) : Ol l) * (WeilDeligneTheory.A.integralCyclotomicCharacter₂ l y : Ol l)) = 1 by simp)
    rwa [map_mul, r2, map_one] at this
  have ib : ∀ (χ : G → (Ol l)ˣ) (v : ZMod N), IsCrystallineCharOfWeight (cyc N) P χ (fun _ => wb N v) →
      IsLocalRing.residue (Ol l) (χ y : Ol l) = if wb N v = 0 then 1 else e1 := fun χ v c => by
    rcases wb_eq_zero_or_eq_one v with e | e
    · rw [if_pos e]
      have c' : IsCrystallineCharOfWeight (cyc N) P χ fun _ => ((0 : ℕ) : ℤ) := c.charWeight_congr fun _ _ => by rw [e]; rfl
      simpa using crystalline_character_on_inertia_eq_epsO_inv_pow (by omega) hdec (by omega) c' yI
    · rw [e, if_neg one_ne_zero]
      have c' : IsCrystallineCharOfWeight (cyc N) P χ fun _ => ((1 : ℕ) : ℤ) := c.charWeight_congr fun _ _ => by rw [e]; rfl
      have := crystalline_character_on_inertia_eq_epsO_inv_pow (by omega) hdec (by omega) c' yI
      rwa [pow_one] at this
  have y0 : yv ≠ 0 := by
    have u := ((ux.mul (tOf_spec N0 j₁ j).1).mul (show IsUnit b by rcases hb with rfl | rfl <;> simp))
    have := neZ h
    have : Nontrivial (ZMod N) := ZMod.nontrivial_iff.2 (by omega)
    exact u.ne_zero
  have wn := wb_add_wb_neg_eq_one h y0
  have ip := ib _ _ c0
  have iq := ib _ _ c1
  set p := IsLocalRing.residue (Ol l) (ψ 0 y : Ol l) with hp
  set q := IsLocalRing.residue (Ol l) (ψ 1 y : Ol l) with hq
  have hsqNeOne : e1 ^ 2 ≠ 1 := fun e => by
    have c3 : (3 : kl l) = 0 := by linear_combination (-(4 : kl l)) * e + (e1 * 2 + 1) * e12
    have : ((3 : ℕ) : kl l) = 0 := by exact_mod_cast c3
    rw [CharP.cast_eq_zero_iff (kl l) l] at this
    have := Nat.le_of_dvd (by norm_num) this
    omega
  have pq : p ^ 2 ≠ q ^ 2 := by
    rcases wb_eq_zero_or_eq_one yv with e | e
    · have e' : wb N (-yv) = 1 := by omega
      rw [ip, iq, if_pos e, e', if_neg one_ne_zero, one_pow]
      exact hsqNeOne.symm
    · have e' : wb N (-yv) = 0 := by omega
      rw [ip, iq, e, if_neg one_ne_zero, if_pos e', one_pow]
      exact hsqNeOne
  have homV : IsHom (Gal L) (red (WeightZeroOneTwistedFibre F 0)) := rV.1.red
  have DM : ∀ c ∈ Gal L, ∀ c' ∈ Gal L, red A (c * c') = red A c * red A c' := fun c hc c' hc' => by
    rw [← eY _ (mul_mem hc hc'), ← eY c hc, ← eY c' hc', homV c hc c' hc']
    group
  have yM := iM P hP lP yI
  have yL := iL P hP lP yI
  have h'I : t * y⁻¹ * t⁻¹ ∈ Ine (t • P) := conj_mem_inertia_smul₉ t (inv_mem yI)
  have h'M := iM _ (max_smul hP t) (nat_smul lP t) h'I
  have h'L := iL _ (max_smul hP t) (nat_smul lP t) h'I
  have rel : red A (t * y⁻¹ * t⁻¹) * red A t * red A y = red A t := by
    rw [← DM _ h'L _ tL, ← DM _ (mul_mem h'L tL) _ yL]
    congr 1
    group
  have hA := dA y yM
  have hB := dA _ h'M
  obtain ⟨w0, w1⟩ := aA t tL tM
  obtain ⟨n0, n1⟩ := anti_ne (red A t) w0 w1
  have ne := comm_ne hA hB w0 w1 n0 n1 (by rw [← Units.val_mul, ← Units.val_mul, rel]) pq
  have dT : y * (t * y⁻¹ * t⁻¹) ∈ Gal L ⊓ Gal (cyc l) :=
    Subgroup.mem_inf.2 ⟨mul_mem yL h'L, mem_cyc.2 (by simp [map_mul, te])⟩
  have hd : (red A (y * (t * y⁻¹ * t⁻¹))).val = !![p * IsLocalRing.residue (Ol l) (ψ 0 (t * y⁻¹ * t⁻¹) : Ol l), 0; 0,
      q * IsLocalRing.residue (Ol l) (ψ 1 (t * y⁻¹ * t⁻¹) : Ol l)] := by
    rw [DM _ yL _ h'L, Units.val_mul, hA, hB]
    simp
    exact ⟨hp.symm, hq.symm⟩
  refine ⟨big_core Y (by omega) homV (TensorProductLifting.fin_img fL rV) (fun g hg hm => ⟨_, _, by rw [eY g hg]; exact dA g hm⟩)
    (fun g hg hm => by rw [eY g hg]; exact aA g hg hm) two tT tM dT (by rw [eY _ (Subgroup.mem_inf.1 dT).1]; exact hd) ne,
    w, wL, eps_neg we, tr0⟩

end TotallyRealModularity.D.w
end
end
section
namespace TotallyRealModularity.D
theorem wtOf : DworkFibreWeightsImplication := w.wt0
theorem seedOf : InitialAutomorphyReduction := fun stk C cc N l _ j J F ι pr h1 hl =>
  ⟨fun K _ tK hK _ det => w.fermatFibre_automorphic stk C cc pr h1 hl F ι K tK hK det, fun _ fL hL uL ⟨_, sL, sN⟩ =>
    w.fermatFibre_big_and_exists_trace_zero stk pr h1 hl F fL hL uL sL sN⟩
end TotallyRealModularity.D
end
