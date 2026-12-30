import Gln.Functoriality.Statements.Statements.Cuspidality.RepresentationsAndFamilies
open NumberField Filter RamanujanSelberg
open scoped Classical
noncomputable section
namespace TransferCuspidality.R.RepPolyhedralTypes
variable {F : Type} [Field F] [NumberField F]

theorem tw_mul (c d : Pl F → ℂ) (x : TransferCuspidality.Fam F) : tw c (tw d x) = tw (c * d) x := by
  funext v
  simp [tw, Multiset.map_map, mul_assoc]

theorem tw_comm (c d : Pl F → ℂ) (x : TransferCuspidality.Fam F) : tw c (tw d x) = tw d (tw c x) := by
  rw [tw_mul, tw_mul, mul_comm]

theorem tw_one {e : Pl F → ℂ} (he : ∀ᶠ v in cofinite, e v = 1) (x : TransferCuspidality.Fam F) : TransferCuspidality.Iso (tw e x) x := by
  filter_upwards [he] with v hv
  simp [tw, hv]

theorem tensorSatake_twist_left (h : SatakeFamilyIdentities₂ F) (c : Pl F → ℂ) (a b : TransferCuspidality.Fam F) : tensorSatake (tw c a) b = tw c (tensorSatake a b) := by
  rw [h.twE, h.twE, h.assoc]

theorem iso_one {c : Pl F → ℂ} : TransferCuspidality.Iso (sing c) triv ↔ ∀ᶠ v in cofinite, c v = 1 := by
  simp [TransferCuspidality.Iso, sing, triv]

theorem selfTw_of (h : SatakeFamilyIdentities₂ F) {x y : TransferCuspidality.Fam F} {d : Pl F → ℂ} (hy : TransferCuspidality.Iso y (tw d x)) (hs : SelfTw x) : SelfTw y := by
  obtain ⟨c, hc, e⟩ := hs
  refine ⟨c, hc, ?_⟩
  have e1 : TransferCuspidality.Iso (tw c y) (tw c (tw d x)) := h.twI _ _ _ hy
  rw [tw_comm] at e1
  exact h.trans _ _ _ e1 (h.trans _ _ _ (h.twI _ _ _ e) (h.symm _ _ hy))

theorem selfTw_iff (h : SatakeFamilyIdentities₂ F) {x y : TransferCuspidality.Fam F} {d : Pl F → ℂ} (hd : ∀ᶠ v in cofinite, d v ≠ 0)
    (hy : TransferCuspidality.Iso y (tw d x)) : SelfTw y ↔ SelfTw x := by
  refine ⟨fun hs => ?_, selfTw_of h hy⟩
  have e : TransferCuspidality.Iso x (tw d⁻¹ y) := by
    have e1 : TransferCuspidality.Iso (tw d⁻¹ y) (tw d⁻¹ (tw d x)) := h.twI _ _ _ hy
    rw [tw_mul] at e1
    refine h.symm _ _ (h.trans _ _ _ e1 (tw_one ?_ x))
    filter_upwards [hd] with v hv
    simp [hv]
  exact selfTw_of h e hs

theorem chi_par (hk : CuspidalityInputs) (h0 : SatakeFamilyBasicsOver F) (χ : AutomorphicRepresentation.Rep F 1) (hχ : IsUnitaryCuspidal χ) : ∃ c, IsUnitaryHeckeCharacter₂ c ∧ Par χ (sing c) := by
  obtain ⟨a, pa, ca, ra⟩ := h0.ex 1 χ hχ
  obtain ⟨c, hc, e⟩ := (hk.dec F).rank1 a ((hk.dec F).ofCusp a ca) ra
  exact ⟨c, hc, (h0.uniq 1 χ a _ hχ pa).2 e⟩

theorem self_iff (hk : CuspidalityInputs) (h0 : SatakeFamilyBasicsOver F) (hw : TwistCriterion) {n : ℕ} (π : AutomorphicRepresentation.Rep F n) (a : TransferCuspidality.Fam F) (hπ : IsUnitaryCuspidal π) (ha : Par π a) :
    SelfTwist π ↔ SelfTw a := by
  constructor
  · rintro ⟨χ, hn, ht⟩
    have hχ := ht.1
    obtain ⟨c, hc, pc⟩ := chi_par hk h0 χ hχ
    have e : TransferCuspidality.Iso a (tw c a) := ((hw F) n π π χ a a c hπ hπ hχ ha ha pc).1 ht
    exact ⟨c, ⟨hc, fun h1 => hn ((h0.one 1 χ _ hχ pc).2 (iso_one.2 h1))⟩, (hk.l0 F).symm _ _ e⟩
  · rintro ⟨c, ⟨hc, hn⟩, e⟩
    obtain ⟨χ, hχ, pc⟩ := h0.up 1 (sing c) hc ((hk.l0 F).rankS c)
    exact ⟨χ, fun h1 => hn (iso_one.1 ((h0.one 1 χ _ hχ pc).1 h1)),
      ((hw F) n π π χ a a c hπ hπ hχ ha ha pc).2 ((hk.l0 F).symm _ _ e)⟩

variable {rec : LocalCorrespondence.Rec}

theorem sym_self (hk : CuspidalityInputs) (h0 : SatakeFamilyBasicsOver F) (hw : TwistCriterion) (r4 : SingleTransfersOver rec F) {π : AutomorphicRepresentation.Rep F 2} {α β : Pl F → ℂ} (k : ℕ) (hπ : IsUnitaryCuspidal π)
    (hp : Par π (two α β)) {P : AutomorphicRepresentation.Rep F (k + 1)} (hP : IsSym rec k π P) : SelfTwist P ↔ SelfTw (sym α β k) := by
  have hU : IsUnitaryCuspidal P := by
    obtain ⟨ψ, -, h⟩ := hP
    exact h.1
  obtain ⟨p, pp, -, -⟩ := h0.ex _ P hU
  have e : TransferCuspidality.Iso p (sym α β k) := ((r4.sym π α β k hπ hp).1 P p hU pp).1 hP
  exact self_iff hk h0 hw P _ hU ((h0.uniq _ P p _ hU pp).2 e)

theorem ico_d (hk : CuspidalityInputs) (h0 : SatakeFamilyBasicsOver F) (hw : TwistCriterion) (r4 : SingleTransfersOver rec F) {π : AutomorphicRepresentation.Rep F 2} {α β : Pl F → ℂ} (hπ : IsUnitaryCuspidal π)
    (hp : Par π (two α β))
    (h : ∃ (π' : AutomorphicRepresentation.Rep F 2) (A : AutomorphicRepresentation.Rep F 3) (T P : AutomorphicRepresentation.Rep F 6) (χ : AutomorphicRepresentation.Rep F 1), IsUnitaryCuspidal π' ∧ IsSym rec 2 π' A ∧ IsCuspidalTensorProduct rec A π T ∧
      IsSym rec 5 π P ∧ Twist T χ P) :
    ∃ D, TransferCuspidality.IsCuspidalFamily D ∧ Rank D 3 ∧ TransferCuspidality.Iso (sym α β 5) (tensorSatake D (two α β)) := by
  obtain ⟨π', A, T, P, χ, h', hA, hT, hP, ht⟩ := h
  have l0 := hk.l0 F
  have uA : IsUnitaryCuspidal A := by
    obtain ⟨ψ, -, h⟩ := hA
    exact h.1
  have uT : IsUnitaryCuspidal T := by
    obtain ⟨ψ, -, h⟩ := hT
    exact h.1
  have uP : IsUnitaryCuspidal P := by
    obtain ⟨ψ, -, h⟩ := hP
    exact h.1
  obtain ⟨pA, ppA, cA, rA⟩ := h0.ex _ A uA
  obtain ⟨pT, ppT, -, -⟩ := h0.ex _ T uT
  obtain ⟨pP, ppP, -, -⟩ := h0.ex _ P uP
  obtain ⟨c, hc, pc⟩ := chi_par hk h0 χ ht.1
  have e1 : TransferCuspidality.Iso pP (tw c pT) := ((hw F) 6 T P χ pT pP c uT uP ht.1 ppT ppP pc).1 ht
  have e2 : TransferCuspidality.Iso pP (sym α β 5) := ((r4.sym π α β 5 hπ hp).1 P pP uP ppP).1 hP
  have e3 : TransferCuspidality.Iso pT (tensorSatake pA (two α β)) :=
    (((r4.ten 3 2 A π pA _ uA hπ ppA hp).2 (Or.inl (by norm_num))).1 T pT uT ppT).1 hT
  refine ⟨tw c pA, ((hk.ops F).2.2 pA cA).2.2.1 c hc, ?_, ?_⟩
  · have := l0.rank_tensorSatake (sing c) pA 1 3 (l0.rankS c) rA
    rw [← l0.twE] at this
    simpa using this
  · rw [tensorSatake_twist_left l0]
    exact l0.trans _ _ _ (l0.symm _ _ e2) (l0.trans _ _ _ e1 (l0.twI _ _ _ e3))

theorem ico_e (hk : CuspidalityInputs) (h0 : SatakeFamilyBasicsOver F) (hw : TwistCriterion) (r4 : SingleTransfersOver rec F) {π : AutomorphicRepresentation.Rep F 2} {α β : Pl F → ℂ} (hπ : IsUnitaryCuspidal π)
    (hp : Par π (two α β)) (ho : IsUnitaryHeckeCharacter₂ (α * β)) (c5 : TransferCuspidality.IsCuspidalFamily (sym α β 5)) {b : TransferCuspidality.Fam F} (hb : TransferCuspidality.IsCuspidalFamily b)
    (hbc : ∀ v, (b v).card = 2 ∧ (b v).prod = α v * β v) (had : TransferCuspidality.IsCuspidalFamily (ad b))
    (he : TransferCuspidality.Iso (sym α β 5) (tw ((α * β) ^ 2) (tensorSatake (ad b) (two α β)))) :
    ∃ (π' : AutomorphicRepresentation.Rep F 2) (A : AutomorphicRepresentation.Rep F 3) (T P : AutomorphicRepresentation.Rep F 6) (χ : AutomorphicRepresentation.Rep F 1), IsUnitaryCuspidal π' ∧ IsSym rec 2 π' A ∧ IsCuspidalTensorProduct rec A π T ∧
      IsSym rec 5 π P ∧ Twist T χ P := by
  have l0 := hk.l0 F
  have dc := hk.dec F
  have rb : Rank b 2 := Eventually.of_forall fun v => (hbc v).1
  obtain ⟨π', h', p0⟩ := h0.up 2 b hb rb
  obtain ⟨α', β', e'⟩ := (hk.l3 F).two b rb
  have p' : Par π' (two α' β') := (h0.uniq 2 π' b _ h' p0).2 e'
  have cu' : TransferCuspidality.IsCuspidalFamily (two α' β') := dc.isoC _ _ e' hb
  have nz' : ∀ᶠ v in cofinite, 0 ∉ two α' β' v := by
    filter_upwards [dc.nz _ (dc.ofCusp _ cu')] with v hv using hv.1
  have a1 : TransferCuspidality.Iso (ad (two α' β')) (tw (α' * β')⁻¹ (sym α' β' 2)) := ((hk.l3 F).adj α' β' nz').1
  have a2 : TransferCuspidality.Iso (ad b) (tw (α' * β')⁻¹ (sym α' β' 2)) := l0.trans _ _ _ (l0.adI _ _ e') a1
  have hone : ∀ᶠ v in cofinite, ((α * β) * (α' * β')⁻¹) v = 1 := by
    filter_upwards [e', nz'] with v hv hz
    have hx : α' v ≠ 0 := fun h => hz (by simp [two, h])
    have hy : β' v ≠ 0 := fun h => hz (by simp [two, h])
    have : α v * β v = α' v * β' v := by
      rw [← (hbc v).2, hv]
      simp [two]
    simp only [Pi.mul_apply, Pi.inv_apply, this]
    field_simp
  have e4 : TransferCuspidality.Iso (sym α' β' 2) (tw (α * β) (ad b)) := by
    have := l0.twI (α * β) _ _ a2
    rw [tw_mul] at this
    exact l0.symm _ _ (l0.trans _ _ _ this (tw_one hone _))
  have cs : TransferCuspidality.IsCuspidalFamily (sym α' β' 2) := dc.isoC _ _ (l0.symm _ _ e4) (((hk.ops F).2.2 _ had).2.2.1 _ ho)
  obtain ⟨A, uA, pA⟩ := h0.up (2 + 1) _ cs ((hk.l3 F).rank α' β' 2)
  have hA : IsSym rec 2 π' A := ((r4.sym π' α' β' 2 h' p').1 A _ uA pA).2 (l0.refl _)
  have e5 : TransferCuspidality.Iso (sym α β 5) (tw (α * β) (tensorSatake (sym α' β' 2) (two α β))) := by
    have e6 := l0.twI (α * β) _ _ (l0.tensorIso₂ _ _ _ _ e4 (l0.refl (two α β)))
    rw [tensorSatake_twist_left l0, tw_mul, ← pow_two] at e6
    exact l0.trans _ _ _ he (l0.symm _ _ e6)
  have hoi : IsUnitaryHeckeCharacter₂ (α * β)⁻¹ := (dc.chr _ ho).2.1
  have hoz : ∀ᶠ v in cofinite, (α * β) v ≠ 0 := by
    have hz := dc.nz _ (dc.ofCusp _ ho)
    filter_upwards [hz] with v hv
    intro h
    exact hv.1 (by simp [h])
  have cx : TransferCuspidality.IsCuspidalFamily (tensorSatake (sym α' β' 2) (two α β)) := by
    have e7 := l0.twI (α * β)⁻¹ _ _ e5
    rw [tw_mul] at e7
    have e8 := l0.trans _ _ _ e7 (tw_one (by
      filter_upwards [hoz] with v hv
      rw [Pi.mul_apply, Pi.inv_apply]
      exact inv_mul_cancel₀ hv) _)
    exact dc.isoC _ _ e8 (((hk.ops F).2.2 _ c5).2.2.1 _ hoi)
  have rx : Rank (tensorSatake (sym α' β' 2) (two α β)) 6 := by
    have r2 : Rank (two α β) 2 := Eventually.of_forall fun v => by simp [two]
    exact l0.rank_tensorSatake _ _ 3 2 ((hk.l3 F).rank α' β' 2) r2
  obtain ⟨T, uT, pT⟩ := h0.up 6 _ cx rx
  have hT : IsCuspidalTensorProduct rec A π T := (((r4.ten 3 2 A π _ _ uA hπ pA hp).2 (Or.inl (by norm_num))).1 T _ uT pT).2 (l0.refl _)
  obtain ⟨P, uP, pP⟩ := h0.up (5 + 1) _ c5 ((hk.l3 F).rank α β 5)
  have hP : IsSym rec 5 π P := ((r4.sym π α β 5 hπ hp).1 P _ uP pP).2 (l0.refl _)
  obtain ⟨χ, uχ, pχ⟩ := h0.up 1 (sing (α * β)) ho (l0.rankS _)
  exact ⟨π', A, T, P, χ, h', hA, hT, hP, ((hw F) 6 T P χ _ _ _ uT uP uχ pT pP pχ).2 e5⟩

theorem types (hk : CuspidalityInputs) (h0 : SatakeFamilyBasicsOver F) (hw : TwistCriterion) (r4 : SingleTransfersOver rec F) (hi : IcosahedralCriterionRankThree₂) (hc : TransferCuspidality.SymCrit) (hd : TransferCuspidality.SymDec)
    (adm : SolubleTowers.Admissible F) (π : AutomorphicRepresentation.Rep F 2) (α β : Pl F → ℂ) (hπ : IsUnitaryCuspidal π) (hp : Par π (two α β)) :
    (IsTetrahedralType rec π ↔ IsTetrahedral α β) ∧ (IsOctahedralType rec π ↔ IsOctahedral α β) ∧ (IsQuasiIcosahedralType rec π ↔ IsQuasiIcosahedral α β) := by
  have l0 := hk.l0 F
  have dc := hk.dec F
  obtain ⟨f, -, hs⟩ := h0.form 2 π hπ
  have hf : TransferCuspidality.Par f (two α β) := hp.mono fun v h => hs v _ h
  have hcu : TransferCuspidality.IsCuspidalFamily (two α β) := ⟨f, hf⟩
  have crit := fun k => ((hc F adm f α β hf).1 k).2.1
  have sD : SelfTwist π ↔ IsDihedral₂ α β := self_iff hk h0 hw π _ hπ hp
  have ho : IsUnitaryHeckeCharacter₂ (α * β) := by
    have := ((hk.ops F).2.2 _ hcu).2.1
    have e : (fun v => (two α β v).prod) = α * β := by
      funext v
      simp [two]
    rwa [e] at this
  have nz : ∀ᶠ v in cofinite, 0 ∉ two α β v := by
    filter_upwards [dc.nz _ (dc.ofCusp _ hcu)] with v hv using hv.1
  have hoz : ∀ᶠ v in cofinite, (α * β)⁻¹ v ≠ 0 := by
    filter_upwards [nz] with v hv
    have hx : α v ≠ 0 := fun h => hv (by simp [two, h])
    have hy : β v ≠ 0 := fun h => hv (by simp [two, h])
    simp [hx, hy]
  have sad : SelfTw (ad (two α β)) ↔ SelfTw (sym α β 2) := selfTw_iff l0 hoz ((hk.l3 F).adj α β nz).1
  have ex : ∀ k, TransferCuspidality.IsCuspidalFamily (sym α β k) → ∃ P, IsSym rec k π P := fun k h => (r4.sym π α β k hπ hp).2.1.2 h
  have c2 : ¬ IsDihedral₂ α β → TransferCuspidality.IsCuspidalFamily (sym α β 2) := fun nd =>
    (crit 2).2 ⟨fun h => absurd h nd, fun _ => by norm_num, fun _ => by norm_num, fun _ => by norm_num⟩
  have hTet : IsTetrahedralType rec π ↔ IsTetrahedral α β := by
    constructor
    · rintro ⟨n1, P, hP, h2⟩
      exact ⟨fun h => n1 (sD.2 h), sad.2 ((sym_self hk h0 hw r4 2 hπ hp hP).1 h2)⟩
    · rintro ⟨n1, h2⟩
      obtain ⟨P, hP⟩ := ex 2 (c2 n1)
      exact ⟨fun h => n1 (sD.1 h), P, hP, (sym_self hk h0 hw r4 2 hπ hp hP).2 (sad.1 h2)⟩
  have c3 : ¬ IsDihedral₂ α β → ¬ IsTetrahedral α β → TransferCuspidality.IsCuspidalFamily (sym α β 3) := fun nd nt =>
    (crit 3).2 ⟨fun h => absurd h nd, fun h => absurd h nt, fun _ => by norm_num, fun _ => by norm_num⟩
  have hOct : IsOctahedralType rec π ↔ IsOctahedral α β := by
    constructor
    · rintro ⟨n1, n2, P, hP, h2⟩
      exact ⟨fun h => n1 (sD.2 h), fun h => n2 (hTet.2 h), (sym_self hk h0 hw r4 3 hπ hp hP).1 h2⟩
    · rintro ⟨n1, n2, h2⟩
      obtain ⟨P, hP⟩ := ex 3 (c3 n1 n2)
      exact ⟨fun h => n1 (sD.1 h), fun h => n2 (hTet.1 h), P, hP, (sym_self hk h0 hw r4 3 hπ hp hP).2 h2⟩
  refine ⟨hTet, hOct, ?_⟩
  constructor
  · rintro ⟨n1, n2, n3, h⟩
    have m1 : ¬ IsDihedral₂ α β := fun h => n1 (sD.2 h)
    have m2 : ¬ IsTetrahedral α β := fun h => n2 (hTet.2 h)
    have m3 : ¬ IsOctahedral α β := fun h => n3 (hOct.2 h)
    exact hi F adm f α β hf m1 m2 m3 (ico_d hk h0 hw r4 hπ hp h)
  · intro h
    have h' := h
    obtain ⟨n1, n2, n3, -⟩ := h'
    obtain ⟨b, hb, hbc, had, -, he, -⟩ := (hd F adm f α β hf).2.2 h
    have c5 : TransferCuspidality.IsCuspidalFamily (sym α β 5) := (crit 5).2 ⟨fun h => absurd h n1, fun h => absurd h n2, fun h => absurd h n3, fun _ => by norm_num⟩
    exact ⟨fun h => n1 (sD.1 h), fun h => n2 (hTet.1 h), fun h => n3 (hOct.1 h), ico_e hk h0 hw r4 hπ hp ho c5 hb hbc had he⟩

end TransferCuspidality.R.RepPolyhedralTypes
namespace TransferCuspidality.R
open RepPolyhedralTypes

theorem icosahedralCriterionRankThree : TransferCuspidality.CuspidalityInputs → TransferCuspidality.AdmissibleTransfers → TransferCuspidality.MOD → TransferCuspidality.BasedRingDictionaryHolds → TransferCuspidality.Core → TransferCuspidality.SymM → IcosahedralCriterionRankThree₂ := by
  intro hk htr hm hd hcore hsm F _ _ adm f α β hf nD nT nO hD
  obtain ⟨Dd, hDc, hDr, hDi⟩ := hD
  have tr : TransfersOverField F := htr.1 F adm
  obtain ⟨R, _, ⟨M⟩⟩ := hm F tr
  have D : BasedRingDictionary M := hd F tr R M
  have hcu : TransferCuspidality.IsCuspidalFamily (two α β) := ⟨f, hf⟩
  obtain ⟨hchr, hta, tow⟩ := D.tow α β hcu
  have hts : ∀ k, IsTemperedAutomorphic (sym α β k) := fun k => (hk.tena F tr).2.2.2.2.2 α β k hcu
  have core := hcore R M.B _ _ _ tow
  beta_reduce at core
  obtain ⟨m, h1, -, -, -, -, -, h7, -⟩ := core
  obtain ⟨m', g1, -, g3, gD, gT, gO, gI, -⟩ := hsm F adm f α β hf
  have hmm : ∀ k : ℕ, (k : ℕ∞) < m ↔ (k : ℕ∞) < m' := fun k => by
    rw [← h1, D.cusp _ (hts k), g1]
  have n2 : m' ≠ 2 := fun h => nD (gD.2 h)
  have n3 : m' ≠ 3 := fun h => nT (gT.2 h)
  have n4 : m' ≠ 4 := fun h => nO (gO.2 h)
  have l4 : (4 : ℕ∞) < m' := by
    rcases g3 with h | h | h | h | h
    · exact absurd h n2
    · exact absurd h n3
    · exact absurd h n4
    · rw [h]; norm_num
    · rw [h]; exact_mod_cast ENat.natCast_lt_top 4
  have l4' : (4 : ℕ∞) < m := by exact_mod_cast (hmm 4).2 (by exact_mod_cast l4)
  have hDt : IsTemperedAutomorphic Dd := ⟨(hk.dec F).ofCusp _ hDc, (hk.tena F tr).2.2.2.2.1 Dd 3 hDc hDr (by norm_num)⟩
  have hten := ((hk.tena F tr).2.1 _ _ hDt hta).1
  have m6 : m = 6 := (h7 l4').1 ⟨M.g Dd, D.pos _ hDt, by
    rw [(M.inj _ _ (hts 5) hten).2 hDi, M.mul _ _ hDt hta, mul_comm]⟩
  refine gI.2 ?_
  rcases g3 with h | h | h | h | h
  · exact absurd h n2
  · exact absurd h n3
  · exact absurd h n4
  · exact h
  · have := (hmm 6).2 (by rw [h]; exact ENat.natCast_lt_top 6)
    rw [m6] at this
    exact absurd this (by norm_num)

theorem typ : TransferCuspidality.CuspidalityInputs → SatakeFamilyBasics → TwistCriterion → SingleTransfers → IcosahedralCriterionRankThree₂ → TransferCuspidality.SymCrit → TransferCuspidality.SymDec → SelfTwistTypeComparison := by
  intro hk h0 hw h4 hi hc hd a ε rec hL F _ _ adm
  have r0 : SatakeFamilyBasicsOver F := h0 F
  have r4 : SingleTransfersOver rec F := h4 a ε rec hL F adm
  exact ⟨fun n π b hπ hb => self_iff hk r0 hw π b hπ hb, fun π α β hπ hp => types hk r0 hw r4 hi hc hd adm π α β hπ hp⟩

end TransferCuspidality.R
