import Gln.Functoriality.Statements.AutomorphicForms.Cuspidality.LocalIdentities
open NumberField IsDedekindDomain Filter RamanujanSelberg CyclicBaseChange
open scoped Classical Pointwise
noncomputable section
namespace TransferCuspidality.SymPowerDecompositions
section ring
variable {R : Type} [CommRing R]
theorem noTw (B : Based R) {p A e : R} (hp : p ∈ B.C) (hA : A ∈ B.C) (he : B.Char e) (hrk : B.rk p = 2)
    (hpA : p * B.θ p = 1 + A) (hep : e * p = p) : e = 1 := by
  by_contra hne
  have h1 : B.ip (e * p) p = B.ip e (p * B.θ p) := B.adj e p p
  rw [hep, B.orth p hp p hp, if_pos rfl, hpA, map_add, B.orth e he.1 1 B.one, if_neg hne, zero_add,
    B.orth e he.1 A hA] at h1
  have hEA : e = A := by
    by_contra h
    rw [if_neg h] at h1
    exact one_ne_zero h1
  have hr : B.rk (p * B.θ p) = B.rk (1 + A) := by rw [hpA]
  rw [map_mul, map_add, map_one, (B.dual p hp).2.2.1, hrk, ← hEA, he.2] at hr
  norm_num at hr
end ring
section fam
variable {F : Type} [Field F] [NumberField F] {R : Type} [CommRing R]
variable {M : Model F R}
theorem class_twistSatakeFamily_eq_mul (D : BasedRingDictionary M) {c : Pl F → ℂ} {a : Fam F} (hc : IsUnitaryHeckeCharacter₂ c) (ha : IsTemperedAutomorphic a) :
    M.g (tw c a) = M.g (sing c) * M.g a := ((D.chrT c hc).2 a ha).2
theorem isTemperedAutomorphic_twist (D : BasedRingDictionary M) {c : Pl F → ℂ} {a : Fam F} (hc : IsUnitaryHeckeCharacter₂ c) (ha : IsTemperedAutomorphic a) : IsTemperedAutomorphic (tw c a) :=
  ((D.chrT c hc).2 a ha).1
theorem temperedAutomorphic_add (K : DecompositionFacts F) (L : SatakeFamilyIdentities₂ F) {a b : Fam F} (ha : IsTemperedAutomorphic a) (hb : IsTemperedAutomorphic b) : IsTemperedAutomorphic (a + b) :=
  ⟨K.add a b ha.1 hb.1, (L.tempered_add_iff a b).2 ⟨ha.2, hb.2⟩⟩
theorem temperedAutomorphic_of_cuspidal (K : DecompositionFacts F) {a : Fam F} (ha : IsCuspidalFamily a) (ht : IsTemperedFamily₂ a) : IsTemperedAutomorphic a := ⟨K.ofCusp a ha, ht⟩
theorem gIso {a b : Fam F} (ha : IsTemperedAutomorphic a) (hb : IsTemperedAutomorphic b) (h : M.g a = M.g b) : Iso a b :=
  (M.inj a b ha hb).1 h
theorem twist_comm₂ (c d : Pl F → ℂ) (a : Fam F) : tw c (tw d a) = tw d (tw c a) := by
  funext v
  simp only [tw, Multiset.map_map, Function.comp_def]
  congr 1
  funext z
  ring
theorem nt (D : BasedRingDictionary M) {c : Pl F → ℂ} (hc : IsUnitaryHeckeCharacter₂ c) (h : M.g (sing c) ≠ 1) : IsNontrivialHeckeCharacter c :=
  ⟨hc, fun h' => h ((D.chr1 c hc).2 h')⟩
theorem powOne (D : BasedRingDictionary M) (K : DecompositionFacts F) {c : Pl F → ℂ} (hc : IsUnitaryHeckeCharacter₂ c) {n : ℕ} (h : M.g (sing c) ^ n = 1) :
    ∀ᶠ v in cofinite, c v ^ n = 1 := by
  have h1 : M.g (sing (c ^ n)) = 1 := by rw [D.chrP c n hc, h]
  have h2 := (D.chr1 _ ((K.chr c hc).2.2.2 n)).1 h1
  filter_upwards [h2] with v hv
  simpa using hv
theorem invOne (D : BasedRingDictionary M) (K : DecompositionFacts F) {c : Pl F → ℂ} (hc : IsUnitaryHeckeCharacter₂ c) :
    M.g (sing c) * M.B.θ (M.g (sing c)) = 1 := by
  have hi := (K.chr c hc).2.1
  have hcc := (K.chr c hc).2.2.1 _ hi
  rw [← D.chrI c hc, ← D.chrM c _ hc hi]
  refine (D.chr1 _ hcc).2 ?_
  have hnz := K.nz (sing c) (D.chrT c hc).1.1
  filter_upwards [hnz] with v hv
  have h0 : c v ≠ 0 := by
    intro h
    apply hv.1
    simp [sing, h]
  simp [h0]
end fam
section parts
variable {F : Type} [Field F] [NumberField F] {R : Type} [CommRing R] {M : Model F R}
theorem isUnitaryHeckeCharacter_mul₂ (K : DecompositionFacts F) {a b : Pl F → ℂ} (ha : IsUnitaryHeckeCharacter₂ a) (hb : IsUnitaryHeckeCharacter₂ b) : IsUnitaryHeckeCharacter₂ (a * b) := (K.chr a ha).2.2.1 b hb
theorem cpow (K : DecompositionFacts F) {a : Pl F → ℂ} (ha : IsUnitaryHeckeCharacter₂ a) (n : ℕ) : IsUnitaryHeckeCharacter₂ (a ^ n) := (K.chr a ha).2.2.2 n
theorem tetrahedral_symPower_decomposition (D : BasedRingDictionary M) (K : DecompositionFacts F) (L : SatakeFamilyIdentities₂ F) (l3 : RankTwoSatakeIdentities F) {α β : Pl F → ℂ} (hw : IsUnitaryHeckeCharacter₂ (α * β))
    (ht : IsTemperedAutomorphic (two α β)) (hs : ∀ k, IsTemperedAutomorphic (sym α β k)) (h0 : ∀ᶠ v in cofinite, 0 ∉ two α β v)
    (hd : M.B.TetrahedralDecomposition (M.g (two α β)) (M.g (sing (α * β))) fun k => M.g (sym α β k)) :
    ∃ μ, IsNontrivialHeckeCharacter μ ∧ (∀ᶠ v in cofinite, μ v ^ 3 = 1) ∧ Iso (tw μ (ad (two α β))) (ad (two α β)) ∧
      Iso (sym α β 3) (tw (α * β * μ) (two α β) + tw (α * β * μ ^ 2) (two α β)) ∧
      Iso (sym α β 4) (tw (α * β) (sym α β 2) + fun v => {(α v * β v) ^ 2 * μ v, (α v * β v) ^ 2 * μ v ^ 2}) := by
  obtain ⟨u, hu, hu1, hu3, hus, h3, h4⟩ := hd
  beta_reduce at hus h3 h4
  obtain ⟨c, hc, rfl⟩ := (D.chr u).1 hu
  have hc2 := cpow K hc 2
  have hwc := isUnitaryHeckeCharacter_mul₂ K hw hc
  have hwc2 := isUnitaryHeckeCharacter_mul₂ K hw hc2
  have hw2 := cpow K hw 2
  have hx := isUnitaryHeckeCharacter_mul₂ K hw2 hc
  have hy := isUnitaryHeckeCharacter_mul₂ K hw2 hc2
  refine ⟨c, nt D hc hu1, powOne D K hc hu3, ?_, ?_, ?_⟩
  · have hA := (l3.adj α β h0).1
    have hI : Iso (tw c (sym α β 2)) (sym α β 2) :=
      gIso (isTemperedAutomorphic_twist D hc (hs 2)) (hs 2) (by rw [class_twistSatakeFamily_eq_mul D hc (hs 2)]; exact hus)
    refine L.trans _ _ _ (L.twI c _ _ hA) ?_
    rw [twist_comm₂]
    exact L.trans _ _ _ (L.twI _ _ _ hI) (L.symm _ _ hA)
  · refine gIso (M := M) (hs 3) (temperedAutomorphic_add K L (isTemperedAutomorphic_twist D hwc ht) (isTemperedAutomorphic_twist D hwc2 ht)) ?_
    rw [M.add _ _ (isTemperedAutomorphic_twist D hwc ht) (isTemperedAutomorphic_twist D hwc2 ht), class_twistSatakeFamily_eq_mul D hwc ht, class_twistSatakeFamily_eq_mul D hwc2 ht, D.chrM _ _ hw hc,
      D.chrM _ _ hw hc2, D.chrP c 2 hc]
    exact h3
  · have e : (fun v => ({(α v * β v) ^ 2 * c v, (α v * β v) ^ 2 * c v ^ 2} : Multiset ℂ)) =
        sing ((α * β) ^ 2 * c) + sing ((α * β) ^ 2 * c ^ 2) := by
      funext v
      exact (Multiset.singleton_add _ _).symm
    rw [e]
    have tx := (D.chrT _ hx).1
    have ty := (D.chrT _ hy).1
    have tz := isTemperedAutomorphic_twist D hw (hs 2)
    refine gIso (M := M) (hs 4) (temperedAutomorphic_add K L tz (temperedAutomorphic_add K L tx ty)) ?_
    rw [M.add _ _ tz (temperedAutomorphic_add K L tx ty), M.add _ _ tx ty, class_twistSatakeFamily_eq_mul D hw (hs 2), D.chrM _ _ hw2 hc,
      D.chrM _ _ hw2 hc2, D.chrP _ 2 hw, D.chrP c 2 hc]
    exact h4
theorem octahedral_symPower_decomposition (D : BasedRingDictionary M) (K : DecompositionFacts F) (L : SatakeFamilyIdentities₂ F) {α β : Pl F → ℂ} (hw : IsUnitaryHeckeCharacter₂ (α * β))
    (hs : ∀ k, IsTemperedAutomorphic (sym α β k))
    (hd : M.B.OctahedralDecomposition (M.g (sing (α * β))) fun k => M.g (sym α β k)) :
    ∃ η σ, IsNontrivialHeckeCharacter η ∧ (∀ᶠ v in cofinite, η v ^ 2 = 1) ∧ Iso (tw η (sym α β 3)) (sym α β 3) ∧ IsCuspidalFamily σ ∧ Iso (tw η σ) σ ∧
      Iso (sym α β 4) (tw (α * β * η) (sym α β 2) + σ) := by
  obtain ⟨u, s, hsC, hu, hu1, hu2, hus, hsu, h4⟩ := hd
  beta_reduce at hus h4
  obtain ⟨c, hc, rfl⟩ := (D.chr u).1 hu
  obtain ⟨σ, hσ, hσt, rfl⟩ := (M.memC s).1 hsC
  have tσ := temperedAutomorphic_of_cuspidal K hσ hσt
  have hwc := isUnitaryHeckeCharacter_mul₂ K hw hc
  have tz := isTemperedAutomorphic_twist D hwc (hs 2)
  refine ⟨c, σ, nt D hc hu1, powOne D K hc hu2, ?_, hσ, ?_, ?_⟩
  · exact gIso (isTemperedAutomorphic_twist D hc (hs 3)) (hs 3) (by rw [class_twistSatakeFamily_eq_mul D hc (hs 3)]; exact hus)
  · exact gIso (isTemperedAutomorphic_twist D hc tσ) tσ (by rw [class_twistSatakeFamily_eq_mul D hc tσ]; exact hsu)
  · refine gIso (M := M) (hs 4) (temperedAutomorphic_add K L tz tσ) ?_
    rw [M.add _ _ tz tσ, class_twistSatakeFamily_eq_mul D hwc (hs 2), D.chrM _ _ hw hc]
    exact h4
theorem prodEq (D : BasedRingDictionary M) (K : DecompositionFacts F) (L : SatakeFamilyIdentities₂ F) (l3 : RankTwoSatakeIdentities F) {b : Fam F} {w : Pl F → ℂ} (tb : IsTemperedAutomorphic b)
    (hδ : IsUnitaryHeckeCharacter₂ fun v => (b v).prod) (hw : IsUnitaryHeckeCharacter₂ w) (hrank : Rank b 2) (hgC : M.g b ∈ M.B.C)
    (hA : M.g (ad b) ∈ M.B.C) (hrk : M.B.rk (M.g b) = 2) (hpA : M.g b * M.B.θ (M.g b) = 1 + M.g (ad b))
    (hθ : M.B.θ (M.g b) * M.g (sing w) = M.g b) : ∀ᶠ v in cofinite, (b v).prod = w v := by
  obtain ⟨x, y, hxy⟩ := l3.two b hrank
  have hnz := K.nz b tb.1
  have h0 : ∀ᶠ v in cofinite, 0 ∉ two x y v := by
    filter_upwards [hxy, hnz] with v h1 h2
    rw [← h1]
    exact h2.1
  have h1 := (l3.adj x y h0).2.1
  have h2 : Iso (tw (fun v => (b v).prod) (dual b)) (tw (x * y) (dual (two x y))) := by
    filter_upwards [hxy] with v hv
    have e : (b v).prod = x v * y v := by
      rw [hv]
      simp [two]
    show ((b v).map (·⁻¹)).map ((b v).prod * ·) = ((two x y v).map (·⁻¹)).map ((x * y) v * ·)
    rw [e, hv]
    rfl
  have h3 : Iso (tw (fun v => (b v).prod) (dual b)) b := L.trans _ _ _ h2 (L.trans _ _ _ h1 (L.symm _ _ hxy))
  have td : IsTemperedAutomorphic (dual b) := ⟨K.dualA b tb.1, L.tempered_dual b tb.2⟩
  have h4 : M.g (sing fun v => (b v).prod) * M.B.θ (M.g b) = M.g b := by
    rw [← M.du b tb, ← class_twistSatakeFamily_eq_mul D hδ td]
    exact (M.inj _ _ (isTemperedAutomorphic_twist D hδ td) tb).2 h3
  have hwi := (K.chr w hw).2.1
  have he := isUnitaryHeckeCharacter_mul₂ K hδ hwi
  have hee : M.g (sing ((fun v => (b v).prod) * w⁻¹)) = M.g (sing fun v => (b v).prod) * M.B.θ (M.g (sing w)) := by
    rw [D.chrM _ _ hδ hwi, D.chrI w hw]
  have h5 : M.g (sing ((fun v => (b v).prod) * w⁻¹)) * M.g b = M.g b := by
    rw [hee]
    calc M.g (sing fun v => (b v).prod) * M.B.θ (M.g (sing w)) * M.g b
        = M.g (sing fun v => (b v).prod) * M.B.θ (M.g (sing w)) * (M.B.θ (M.g b) * M.g (sing w)) := by rw [hθ]
      _ = (M.g (sing fun v => (b v).prod) * M.B.θ (M.g b)) * (M.g (sing w) * M.B.θ (M.g (sing w))) := by ring
      _ = M.g b := by rw [h4, invOne D K hw, mul_one]
  have h6 := noTw M.B hgC hA ((D.chr _).2 ⟨_, he, rfl⟩) hrk hpA h5
  have h7 := (D.chr1 _ he).1 h6
  filter_upwards [h7] with v hv
  have hv' : (b v).prod * (w v)⁻¹ = 1 := hv
  have hne : w v ≠ 0 := by
    intro h
    simp [h] at hv'
  exact (mul_inv_eq_one₀ hne).1 hv'
theorem icosahedral_sym_decomposition (D : BasedRingDictionary M) (K : DecompositionFacts F) (L : SatakeFamilyIdentities₂ F) (l3 : RankTwoSatakeIdentities F) {α β : Pl F → ℂ} (hw : IsUnitaryHeckeCharacter₂ (α * β))
    (ht : IsTemperedAutomorphic (two α β)) (hs : ∀ k, IsTemperedAutomorphic (sym α β k)) (hO : ∀ b : Fam F, IsCuspidalFamily b → IsUnitaryHeckeCharacter₂ fun v => (b v).prod)
    (hT : ∀ a b : Fam F, IsTemperedAutomorphic a → IsTemperedAutomorphic b → IsTemperedAutomorphic (tensorSatake a b))
    (hd : M.B.IcosahedralDecomposition (M.g (two α β)) (M.g (sing (α * β))) fun k => M.g (sym α β k)) :
    ∃ b, IsCuspidalFamily b ∧ (∀ v, (b v).card = 2 ∧ (b v).prod = α v * β v) ∧ IsCuspidalFamily (ad b) ∧ IsCuspidalFamily (tensorSatake b (two α β)) ∧
      Iso (sym α β 5) (tw ((α * β) ^ 2) (tensorSatake (ad b) (two α β))) ∧
      Iso (sym α β 6) (tw ((α * β) ^ 2) (tensorSatake b (two α β)) + tw ((α * β) ^ 3) (ad b)) := by
  obtain ⟨p, hp, A, hA, hrk, hpA, hpπ, hθ, h5, h6⟩ := hd
  beta_reduce at h5 h6
  obtain ⟨b, hb, hbt, rfl⟩ := (M.memC p).1 hp
  have tb := temperedAutomorphic_of_cuspidal K hb hbt
  obtain ⟨tad, hadj⟩ := D.adj b hb hbt
  have hAe : M.g (ad b) = A := (add_left_cancel (hpA.symm.trans hadj)).symm
  subst hAe
  have hcad : IsCuspidalFamily (ad b) := (D.cusp _ tad).1 hA
  have tt := hT b _ tb ht
  have hct : IsCuspidalFamily (tensorSatake b (two α β)) := (D.cusp _ tt).1 (by rw [M.mul b _ tb ht]; exact hpπ)
  have hrank : Rank b 2 := (D.rank b 2 tb).1 (by rw [hrk]; norm_num)
  have hprod := prodEq D K L l3 tb (hO b hb) hw hrank hp hA hrk hpA hθ
  have hgood : ∀ᶠ v in cofinite, (b v).card = 2 ∧ (b v).prod = α v * β v := by
    filter_upwards [hrank, hprod] with v h1 h2
    exact ⟨h1, h2⟩
  have hI : Iso (fun v => if (b v).card = 2 ∧ (b v).prod = α v * β v then b v else two α β v) b := by
    filter_upwards [hgood] with v hv
    exact if_pos hv
  have hJ := L.symm _ _ hI
  have hw2 := cpow K hw 2
  have hw3 := cpow K hw 3
  have tat := hT _ _ tad ht
  have tz := isTemperedAutomorphic_twist D hw2 tt
  have ty := isTemperedAutomorphic_twist D hw3 tad
  refine ⟨_, K.isoC b _ hJ hb, ?_, K.isoC _ _ (L.adI _ _ hJ) hcad,
    K.isoC _ _ (L.tensorIso₂ _ _ _ _ hJ (L.refl _)) hct, ?_, ?_⟩
  · intro v
    by_cases h : (b v).card = 2 ∧ (b v).prod = α v * β v
    · rw [if_pos h]
      exact h
    · rw [if_neg h]
      simp [two]
  · refine L.trans _ _ _ ?_ (L.twI _ _ _ (L.tensorIso₂ _ _ _ _ (L.adI _ _ hJ) (L.refl _)))
    refine gIso (M := M) (hs 5) (isTemperedAutomorphic_twist D hw2 tat) ?_
    rw [class_twistSatakeFamily_eq_mul D hw2 tat, M.mul _ _ tad ht, D.chrP _ 2 hw]
    exact h5
  · refine L.trans _ _ _ ?_ (L.addI _ _ _ _ (L.twI _ _ _ (L.tensorIso₂ _ _ _ _ hJ (L.refl _)))
      (L.twI _ _ _ (L.adI _ _ hJ)))
    refine gIso (M := M) (hs 6) (temperedAutomorphic_add K L tz ty) ?_
    rw [M.add _ _ tz ty, class_twistSatakeFamily_eq_mul D hw2 tt, class_twistSatakeFamily_eq_mul D hw3 tad, M.mul _ _ tb ht, D.chrP _ 2 hw, D.chrP _ 3 hw]
    exact h6
theorem mEq {m m' : ℕ∞} (h : ∀ k : ℕ, (k : ℕ∞) < m ↔ (k : ℕ∞) < m') : m = m' := by
  rcases lt_trichotomy m m' with h1 | h1 | h1
  · lift m to ℕ using h1.ne_top
    exact absurd ((h m).2 h1) (lt_irrefl _)
  · exact h1
  · lift m' to ℕ using h1.ne_top
    exact absurd ((h m').1 h1) (lt_irrefl _)
end parts
end TransferCuspidality.SymPowerDecompositions
namespace TransferCuspidality
theorem symDec : CuspidalityInputs → AdmissibleTransfers → MOD → BasedRingDictionaryHolds → Core → SymM → SymDec := by
  intro kit trf mod dict core hsm F _ _ adm f α β hpar
  have TR : TransfersOverField F := trf.1 F adm
  obtain ⟨R, _, ⟨M⟩⟩ := mod F TR
  have D : BasedRingDictionary M := dict F TR R M
  have K : DecompositionFacts F := kit.dec F
  have L : SatakeFamilyIdentities₂ F := kit.l0 F
  have l3 : RankTwoSatakeIdentities F := kit.l3 F
  have hC : IsCuspidalFamily (two α β) := ⟨f, hpar⟩
  obtain ⟨hw, ht, tow⟩ := D.tow α β hC
  have tena := kit.tena F TR
  have hs : ∀ k, IsTemperedAutomorphic (sym α β k) := fun k => tena.2.2.2.2.2 α β k hC
  obtain ⟨mc, hmc, -, -, -, -, -, -, d3, d4, d6, -⟩ := core R M.B _ _ _ tow
  obtain ⟨ms, hms, -, -, -, hT, hO, hI, -⟩ := hsm F adm f α β hpar
  have hm : mc = ms := SymPowerDecompositions.mEq fun k => by
    rw [← hmc k, ← hms k]
    exact D.cusp _ (hs k)
  subst hm
  have hops := (kit.ops F).2.2
  have h0 : ∀ᶠ v in cofinite, 0 ∉ two α β v := by
    filter_upwards [(hops _ hC).2.2.2] with v hv
    exact hv.1
  refine ⟨fun h => SymPowerDecompositions.tetrahedral_symPower_decomposition D K L l3 hw ht hs h0 (d3 (hT.1 h)),
    fun h => SymPowerDecompositions.octahedral_symPower_decomposition D K L hw hs (d4 (hO.1 h)),
    fun h => SymPowerDecompositions.icosahedral_sym_decomposition D K L l3 hw ht hs (fun b hb => (hops b hb).2.1)
      (fun a b ha hb => (tena.2.1 a b ha hb).1) (d6 (hI.1 h))⟩
end TransferCuspidality
end
