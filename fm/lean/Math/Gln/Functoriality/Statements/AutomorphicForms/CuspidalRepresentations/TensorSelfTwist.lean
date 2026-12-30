import Gln.Functoriality.Statements.Statements.Cuspidality.RepresentationsAndFamilies
open NumberField Matrix Filter RamanujanSelberg AutomorphicRepresentation
open scoped Classical
noncomputable section
namespace TransferCuspidality.R.RepTensorSelfTwistCriteria
variable {F : Type} [Field F] [NumberField F] {n n' : ℕ}

theorem cr (k : TransferCuspidality.CuspidalityInputs) (h0 : SatakeFamilyBasicsOver F) {π : AutomorphicRepresentation.Rep F n} {a : TransferCuspidality.Fam F} (hu : IsUnitaryCuspidal π) (ha : Par π a) :
    TransferCuspidality.IsCuspidalFamily a ∧ TransferCuspidality.Rank a n := by
  obtain ⟨a0, h1, h2, h3⟩ := h0.ex n π hu
  have i := (h0.uniq n π a0 a hu h1).1 ha
  exact ⟨(k.dec F).isoC _ _ i h2, (k.l0 F).rankI _ _ _ i h3⟩

theorem exists_form_parameter (h0 : SatakeFamilyBasicsOver F) {π : AutomorphicRepresentation.Rep F n} {a : TransferCuspidality.Fam F} (hu : IsUnitaryCuspidal π) (ha : Par π a) :
    ∃ f : Form F, f.n = n ∧ TransferCuspidality.Par f a := by
  obtain ⟨f, hn, hs⟩ := h0.form n π hu
  exact ⟨f, hn, ha.mono fun v h => hs v _ h⟩

theorem temperedAE_of_tempered_param {f : Form F} {a : TransferCuspidality.Fam F} (hp : TransferCuspidality.Par f a) (ht : TransferCuspidality.IsTemperedFamily₂ a) : f.IsTemperedAtAlmostAllPlaces := by
  filter_upwards [hp, ht] with v h1 h2
  exact ⟨_, h1, h2⟩

theorem cTriv (k : TransferCuspidality.CuspidalityInputs) : TransferCuspidality.IsCuspidalFamily (TransferCuspidality.triv : TransferCuspidality.Fam F) := (k.ops F).1

theorem occurs_tensor_iff_occurs_adjoint (k : TransferCuspidality.CuspidalityInputs) (hT : TransferCuspidality.TransfersOverField F) {a d : TransferCuspidality.Fam F} (ca : TransferCuspidality.IsCuspidalFamily a) (ta : TransferCuspidality.IsTemperedFamily₂ a) (cd : TransferCuspidality.IsCuspidalFamily d)
    (nd : ¬ TransferCuspidality.Iso d TransferCuspidality.triv) (hA : TransferCuspidality.Aut (TransferCuspidality.tensorSatake a d)) : TransferCuspidality.IsCuspidalConstituent a (TransferCuspidality.tensorSatake a d) ↔ TransferCuspidality.IsCuspidalConstituent d (TransferCuspidality.ad a) := by
  have P := k.pr F
  have D := k.dec F
  have L := k.l0 F
  have tn := k.tena F hT
  have Aa := D.ofCusp a ca
  have Ad := D.ofCusp d cd
  have tH := (tn.2.1 a a ⟨Aa, ta⟩ ⟨Aa, ta⟩).2
  obtain ⟨aA, iH, _⟩ := P.adj a ca tH.1
  have e1 : TransferCuspidality.hom a (TransferCuspidality.tensorSatake a d) = TransferCuspidality.hom (TransferCuspidality.hom a a) d := by
    simp only [L.homE, L.dualT, L.assoc]
  have z : TransferCuspidality.homPoleOrder TransferCuspidality.triv d = 0 := by
    rw [P.cusp _ _ (cTriv k) cd, if_neg fun h => nd (L.symm _ _ h)]
  have e2 : TransferCuspidality.homPoleOrder a (TransferCuspidality.tensorSatake a d) = TransferCuspidality.homPoleOrder (TransferCuspidality.ad a) d := by
    rw [P.congr a (TransferCuspidality.tensorSatake a d) (TransferCuspidality.hom a a) d (by rw [e1]; exact L.refl _), P.iso _ _ _ _ iH (L.refl d),
      P.addL _ _ _ (D.ofCusp _ (cTriv k)) aA Ad, z, zero_add]
  rw [P.occ a _ ca hA, P.occ d _ cd aA, e2, P.symm _ _ aA Ad]

theorem adjoint_automorphic_tempered (k : TransferCuspidality.CuspidalityInputs) (hT : TransferCuspidality.TransfersOverField F) {a : TransferCuspidality.Fam F} (ca : TransferCuspidality.IsCuspidalFamily a) (ta : TransferCuspidality.IsTemperedFamily₂ a) :
    TransferCuspidality.Aut (TransferCuspidality.ad a) ∧ TransferCuspidality.IsTemperedFamily₂ (TransferCuspidality.ad a) ∧ TransferCuspidality.homPoleOrder TransferCuspidality.triv (TransferCuspidality.ad a) = 0 := by
  have Aa := (k.dec F).ofCusp a ca
  have tH := ((k.tena F hT).2.1 a a ⟨Aa, ta⟩ ⟨Aa, ta⟩).2
  obtain ⟨aA, iH, i0⟩ := (k.pr F).adj a ca tH.1
  exact ⟨aA, (((k.l0 F).tempered_add_iff _ _).1 ((k.l0 F).tempered_of_iso₃ _ _ iH tH.2)).2, i0⟩

variable {rec : LocalCorrespondence.Rec}

theorem fixCrit (k : TransferCuspidality.CuspidalityInputs) (hT : TransferCuspidality.TransfersOverField F) (h0 : SatakeFamilyBasicsOver F) (h4 : SingleTransfersOver rec F) {π : AutomorphicRepresentation.Rep F n} {π' : AutomorphicRepresentation.Rep F n'}
    {a a' : TransferCuspidality.Fam F} (hu : IsUnitaryCuspidal π) (hu' : IsUnitaryCuspidal π') (pa : Par π a) (pa' : Par π' a') (ta' : TransferCuspidality.IsTemperedFamily₂ a') :
    (∀ d, TransferCuspidality.IsCuspidalConstituent d (TransferCuspidality.ad a') → ¬ TransferCuspidality.IsCuspidalConstituent a (TransferCuspidality.tensorSatake a d)) ↔
      ¬ ∃ (l : ℕ) (D : AutomorphicRepresentation.Rep F l), IsUnitaryCuspidal D ∧ ¬ IsOne D ∧ Fixes rec D π ∧ Fixes rec D π' := by
  have P := k.pr F
  have Dc := k.dec F
  have tn := k.tena F hT
  have ca' := (cr k h0 hu' pa').1
  obtain ⟨aA, tA, i0⟩ := adjoint_automorphic_tempered k hT ca' ta'
  constructor
  · rintro h ⟨l, D, uD, nD, f1, f2⟩
    obtain ⟨d, pd, cd, _⟩ := h0.ex l D uD
    have nd : ¬ TransferCuspidality.Iso d TransferCuspidality.triv := fun i => nD ((h0.one l D d uD pd).2 i)
    have o1 := ((h4.ten n l π D a d hu uD pa pd).1 f1).2
    have o2 := (h4.ten n' l π' D a' d hu' uD pa' pd).1 f2
    exact h d ((occurs_tensor_iff_occurs_adjoint k hT ca' ta' cd nd o2.1).1 o2.2) o1
  · intro h d od o1
    have cd := od.1
    have td : TransferCuspidality.IsTemperedFamily₂ d := tn.2.2.1 d _ od tA
    obtain ⟨l, _, rd⟩ := Dc.rankC d cd
    obtain ⟨D, uD, pd⟩ := h0.up l d cd rd
    have tD : D.RepTemperedAlmostEverywhere := (h0.temp l D d uD pd).2 td
    have nd : ¬ TransferCuspidality.Iso d TransferCuspidality.triv := by
      intro i
      have := (P.occ d _ cd aA).1 od
      rw [P.iso d _ TransferCuspidality.triv _ i ((k.l0 F).refl _), i0] at this
      exact lt_irrefl _ this
    have A' : TransferCuspidality.Aut (TransferCuspidality.tensorSatake a' d) := tn.1 a' d (Dc.ofCusp _ ca') ⟨Dc.ofCusp _ cd, td⟩
    refine h ⟨l, D, uD, fun e => nd ((h0.one l D d uD pd).1 e), ?_, ?_⟩
    · exact (((h4.ten n l π D a d hu uD pa pd).2 (Or.inr (Or.inr (Or.inr tD)))).2.2).2 o1
    · refine (((h4.ten n' l π' D a' d hu' uD pa' pd).2 (Or.inr (Or.inr (Or.inr tD)))).2.2).2 ?_
      exact (occurs_tensor_iff_occurs_adjoint k hT ca' ta' cd nd A').2 od

theorem tc (k : TransferCuspidality.CuspidalityInputs) (hT : TransferCuspidality.TransfersOverField F) (h0 : SatakeFamilyBasicsOver F) (h4 : SingleTransfersOver rec F) (hA : SolubleTowers.Admissible F) (C : TransferCuspidality.TemperedTensorCuspCriterion)
    {π : AutomorphicRepresentation.Rep F n} {π' : AutomorphicRepresentation.Rep F n'} {a a' : TransferCuspidality.Fam F} (hu : IsUnitaryCuspidal π) (hu' : IsUnitaryCuspidal π') (pa : Par π a) (pa' : Par π' a')
    (ta' : TransferCuspidality.IsTemperedFamily₂ a') : (TransferCuspidality.IsCuspidalFamily (TransferCuspidality.tensorSatake a a') ↔ TransferCuspidality.Pole (TransferCuspidality.hom (TransferCuspidality.tensorSatake a a') (TransferCuspidality.tensorSatake a a')) 1) ∧
      (TransferCuspidality.IsCuspidalFamily (TransferCuspidality.tensorSatake a a') ↔ ¬ ∃ (l : ℕ) (D : AutomorphicRepresentation.Rep F l), IsUnitaryCuspidal D ∧ ¬ IsOne D ∧ Fixes rec D π ∧ Fixes rec D π') := by
  obtain ⟨f, _, pf⟩ := exists_form_parameter h0 hu pa
  obtain ⟨f', _, pf'⟩ := exists_form_parameter h0 hu' pa'
  obtain ⟨_, c1, _, c2, _⟩ := C F hA f f' a a' pf pf' (Or.inl (temperedAE_of_tempered_param pf' ta'))
  exact ⟨c1, c2.trans (fixCrit k hT h0 h4 hu hu' pa pa' ta')⟩

theorem part1 (k : TransferCuspidality.CuspidalityInputs) (hT : TransferCuspidality.TransfersOverField F) (h0 : SatakeFamilyBasicsOver F) (h4 : SingleTransfersOver rec F) (hA : SolubleTowers.Admissible F) (C : TransferCuspidality.TemperedTensorCuspCriterion)
    {π : AutomorphicRepresentation.Rep F n} {π' : AutomorphicRepresentation.Rep F n'} {a a' : TransferCuspidality.Fam F} (hu : IsUnitaryCuspidal π) (hu' : IsUnitaryCuspidal π') (pa : Par π a) (pa' : Par π' a')
    (hc : n ≤ 6 ∨ n' ≤ 6 ∨ π.RepTemperedAlmostEverywhere ∨ π'.RepTemperedAlmostEverywhere) :
    ((∃ P, IsCuspidalTensorProduct rec π π' P) ↔ TransferCuspidality.Pole (TransferCuspidality.hom (TransferCuspidality.tensorSatake a a') (TransferCuspidality.tensorSatake a a')) 1) ∧
    ((∃ P, IsCuspidalTensorProduct rec π π' P) ↔ ¬ ∃ (l : ℕ) (D : AutomorphicRepresentation.Rep F l), IsUnitaryCuspidal D ∧ ¬ IsOne D ∧ Fixes rec D π ∧ Fixes rec D π') := by
  have e := ((h4.ten n n' π π' a a' hu hu' pa pa').2 hc).2.1
  have tn := k.tena F hT
  obtain ⟨ca, ra⟩ := cr k h0 hu pa
  obtain ⟨ca', ra'⟩ := cr k h0 hu' pa'
  have ht : TransferCuspidality.IsTemperedFamily₂ a ∨ TransferCuspidality.IsTemperedFamily₂ a' := by
    rcases hc with h | h | h | h
    · exact Or.inl (tn.2.2.2.2.1 a n ca ra h)
    · exact Or.inr (tn.2.2.2.2.1 a' n' ca' ra' h)
    · exact Or.inl ((h0.temp n π a hu pa).1 h)
    · exact Or.inr ((h0.temp n' π' a' hu' pa').1 h)
  rcases ht with t | t
  · have := tc k hT h0 h4 hA C hu' hu pa' pa t
    rw [(k.l0 F).comm a' a] at this
    refine ⟨e.trans this.1, e.trans (this.2.trans ?_)⟩
    refine not_congr ⟨?_, ?_⟩ <;> exact fun ⟨l, D, u, o, f1, f2⟩ => ⟨l, D, u, o, f2, f1⟩
  · have := tc k hT h0 h4 hA C hu hu' pa pa' t
    exact ⟨e.trans this.1, e.trans this.2⟩

theorem chrUp (k : TransferCuspidality.CuspidalityInputs) (h0 : SatakeFamilyBasicsOver F) {c : Pl F → ℂ} (hc : TransferCuspidality.IsUnitaryHeckeCharacter₂ c) :
    ∃ χ : AutomorphicRepresentation.Rep F 1, IsUnitaryCuspidal χ ∧ Par χ (TransferCuspidality.sing c) :=
  h0.up 1 (TransferCuspidality.sing c) hc ((k.l0 F).rankS c)

theorem chrDown (k : TransferCuspidality.CuspidalityInputs) (h0 : SatakeFamilyBasicsOver F) {χ : AutomorphicRepresentation.Rep F 1} (hu : IsUnitaryCuspidal χ) :
    ∃ c, TransferCuspidality.IsUnitaryHeckeCharacter₂ c ∧ Par χ (TransferCuspidality.sing c) := by
  obtain ⟨a0, p, c0, r⟩ := h0.ex 1 χ hu
  obtain ⟨c, hc, i⟩ := (k.dec F).rank1 a0 ((k.dec F).ofCusp _ c0) r
  exact ⟨c, hc, (h0.uniq 1 χ a0 _ hu p).2 i⟩

theorem twMul (k : TransferCuspidality.CuspidalityInputs) (c c' : Pl F → ℂ) (a : TransferCuspidality.Fam F) : TransferCuspidality.tw c (TransferCuspidality.tw c' a) = TransferCuspidality.tw (c * c') a := by
  have L := k.l0 F
  simp only [L.twE]
  rw [← L.assoc, L.singM]

theorem chrNz (k : TransferCuspidality.CuspidalityInputs) {c : Pl F → ℂ} (hc : TransferCuspidality.IsUnitaryHeckeCharacter₂ c) : ∀ᶠ v in cofinite, c v ≠ 0 := by
  refine ((k.dec F).nz (TransferCuspidality.sing c) ((k.dec F).ofCusp _ hc)).mono fun v h e => h.1 ?_
  simp [TransferCuspidality.sing, e]

theorem twBack (k : TransferCuspidality.CuspidalityInputs) {e : Pl F → ℂ} {a b : TransferCuspidality.Fam F} (he : TransferCuspidality.IsUnitaryHeckeCharacter₂ e) (i : TransferCuspidality.Iso a (TransferCuspidality.tw e b)) :
    TransferCuspidality.Iso (TransferCuspidality.tw e⁻¹ a) b := by
  have L := k.l0 F
  refine L.trans _ _ _ (L.twI _ _ _ i) ?_
  rw [twMul k]
  filter_upwards [chrNz k he] with v hv
  have : (e⁻¹ * e) v = 1 := by simp [hv]
  simp [TransferCuspidality.tw, this]

theorem twistIff (k : TransferCuspidality.CuspidalityInputs) (h0 : SatakeFamilyBasicsOver F) (W : TwistCriterion) {π π' : AutomorphicRepresentation.Rep F n} {a a' : TransferCuspidality.Fam F} (hu : IsUnitaryCuspidal π) (hu' : IsUnitaryCuspidal π')
    (pa : Par π a) (pa' : Par π' a') : (∃ χ, Twist π χ π') ↔ ∃ c, TransferCuspidality.IsUnitaryHeckeCharacter₂ c ∧ TransferCuspidality.Iso a' (TransferCuspidality.tw c a) := by
  constructor
  · rintro ⟨χ, h⟩
    obtain ⟨c, hc, pc⟩ := chrDown k h0 h.1
    exact ⟨c, hc, (W F n π π' χ a a' c hu hu' h.1 pa pa' pc).1 h⟩
  · rintro ⟨c, hc, i⟩
    obtain ⟨χ, uχ, pc⟩ := chrUp k h0 hc
    exact ⟨χ, (W F n π π' χ a a' c hu hu' uχ pa pa' pc).2 i⟩

theorem symPar (h0 : SatakeFamilyBasicsOver F) (h4 : SingleTransfersOver rec F) {π : AutomorphicRepresentation.Rep F 2} {α β : Pl F → ℂ} (hu : IsUnitaryCuspidal π) (pa : Par π (TransferCuspidality.two α β))
    {A : AutomorphicRepresentation.Rep F 3} (h : IsSym rec 2 π A) : IsUnitaryCuspidal A ∧ Par A (TransferCuspidality.sym α β 2) := by
  have uA : IsUnitaryCuspidal A := by
    obtain ⟨ψ, _, hI⟩ := h
    exact hI.1
  obtain ⟨p, pp, _, _⟩ := h0.ex 3 A uA
  exact ⟨uA, (h0.uniq 3 A p _ uA pp).2 (((h4.sym π α β 2 hu pa).1 A p uA pp).1 h)⟩

theorem symIff (k : TransferCuspidality.CuspidalityInputs) (h0 : SatakeFamilyBasicsOver F) (W : TwistCriterion) (h4 : SingleTransfersOver rec F) {π : AutomorphicRepresentation.Rep F 2} {π' : AutomorphicRepresentation.Rep F 3} {α β : Pl F → ℂ}
    {a' : TransferCuspidality.Fam F} (hu : IsUnitaryCuspidal π) (hu' : IsUnitaryCuspidal π') (pa : Par π (TransferCuspidality.two α β)) (pa' : Par π' a') :
    (∃ A χ, IsSym rec 2 π A ∧ Twist A χ π') ↔ ∃ c, TransferCuspidality.IsUnitaryHeckeCharacter₂ c ∧ TransferCuspidality.Iso a' (TransferCuspidality.tw c (TransferCuspidality.ad (TransferCuspidality.two α β))) := by
  have L := k.l0 F
  have D := k.dec F
  have ca := (cr k h0 hu pa).1
  have ca' := (cr k h0 hu' pa').1
  obtain ⟨_, hw, hcu, hnz⟩ := (k.ops F).2.2 _ ca
  have hω : TransferCuspidality.IsUnitaryHeckeCharacter₂ (α * β) := by
    convert hw using 1
    funext v
    simp [TransferCuspidality.two]
  have ad1 := ((k.l3 F).adj α β (hnz.mono fun v h => h.1)).1
  have ad2 : TransferCuspidality.Iso (TransferCuspidality.tw (α * β) (TransferCuspidality.ad (TransferCuspidality.two α β))) (TransferCuspidality.sym α β 2) := by
    have := twBack k ((D.chr _ hω).2.1) ad1
    rwa [inv_inv] at this
  constructor
  · rintro ⟨A, χ, hS, hT⟩
    obtain ⟨uA, pS⟩ := symPar h0 h4 hu pa hS
    obtain ⟨c, hc, pc⟩ := chrDown k h0 hT.1
    have i := (W F 3 A π' χ _ a' c uA hu' hT.1 pS pa' pc).1 hT
    refine ⟨c * (α * β), (D.chr c hc).2.2.1 _ hω, L.trans _ _ _ i ?_⟩
    rw [← twMul k]
    exact L.twI _ _ _ (L.symm _ _ ad2)
  · rintro ⟨c, hc, i⟩
    have he : TransferCuspidality.IsUnitaryHeckeCharacter₂ (c * (α * β)⁻¹) := (D.chr c hc).2.2.1 _ ((D.chr _ hω).2.1)
    have i2 : TransferCuspidality.Iso a' (TransferCuspidality.tw (c * (α * β)⁻¹) (TransferCuspidality.sym α β 2)) := by
      rw [← twMul k]
      exact L.trans _ _ _ i (L.twI _ _ _ ad1)
    have cs : TransferCuspidality.IsCuspidalFamily (TransferCuspidality.sym α β 2) :=
      D.isoC _ _ (twBack k he i2) (((k.ops F).2.2 _ ca').2.2.1 _ ((D.chr _ he).2.1))
    obtain ⟨A, hA⟩ := ((h4.sym π α β 2 hu pa).2.1).2 cs
    obtain ⟨uA, pS⟩ := symPar h0 h4 hu pa hA
    obtain ⟨χ, uχ, pc⟩ := chrUp k h0 he
    exact ⟨A, χ, hA, (W F 3 A π' χ _ a' _ uA hu' uχ pS pa' pc).2 i2⟩

end TransferCuspidality.R.RepTensorSelfTwistCriteria
namespace TransferCuspidality.R

theorem eTen : TransferCuspidality.CuspidalityInputs → TransferCuspidality.AdmissibleTransfers → SatakeFamilyBasics → TwistCriterion → SingleTransfers → SelfTwistTypeComparison → TransferCuspidality.TemperedTensorCuspCriterion → TransferCuspidality.RamakrishnanWangTensorCuspCriterion → TensorCriterionAdmissible := by
  intro k tr R0 W R4 Y C T2 x ε rec hL F _ _ hA
  have hT := tr.1 F hA
  have h0 := R0 F
  have h4 := R4 x ε rec hL F hA
  have Y1 := (Y x ε rec hL F hA).1
  refine ⟨fun n n' π π' a a' hu hu' pa pa' hc => RepTensorSelfTwistCriteria.part1 k hT h0 h4 hA C hu hu' pa pa' hc, fun π hu hs => ?_⟩
  obtain ⟨a0, p0, _, r0⟩ := h0.ex 2 π hu
  obtain ⟨α, β, i⟩ := (k.l3 F).two a0 r0
  have pa : Par π (TransferCuspidality.two α β) := (h0.uniq 2 π a0 _ hu p0).2 i
  obtain ⟨f, hf, pf⟩ := RepTensorSelfTwistCriteria.exists_form_parameter h0 hu pa
  have sT : ¬ TransferCuspidality.SelfTw (TransferCuspidality.two α β) := fun h => hs ((Y1 2 π _ hu pa).2 h)
  constructor
  · intro π' hu'
    obtain ⟨a', p', _, _⟩ := h0.ex 2 π' hu'
    obtain ⟨f', hf', pf'⟩ := RepTensorSelfTwistCriteria.exists_form_parameter h0 hu' p'
    have t := ((T2 F hA f f' _ a' pf pf' hf sT).1 hf').1
    have e := ((h4.ten 2 2 π π' _ a' hu hu' pa p').2 (Or.inl (by norm_num))).2.1
    rw [e, t, RepTensorSelfTwistCriteria.twistIff k h0 W hu hu' pa p']
  · intro π' hu'
    obtain ⟨a', p', _, _⟩ := h0.ex 3 π' hu'
    obtain ⟨f', hf', pf'⟩ := RepTensorSelfTwistCriteria.exists_form_parameter h0 hu' p'
    have t := (T2 F hA f f' _ a' pf pf' hf sT).2 hf'
    have e := ((h4.ten 2 3 π π' _ a' hu hu' pa p').2 (Or.inl (by norm_num))).2.1
    rw [e, t, RepTensorSelfTwistCriteria.symIff k h0 W h4 hu hu' pa p']

theorem eSelf : TransferCuspidality.CuspidalityInputs → TransferCuspidality.AdmissibleOfPrimeCyclic → SatakeFamilyBasics → SingleTransfers → SelfTwistTypeComparison → TransferCuspidality.SelfInd → SelfTwistCriterionForAll := by
  intro k M R0 R4 Y S x ε rec hL F _ _ hA n π hu
  have h0 := R0 F
  have h4 := R4 x ε rec hL F hA
  obtain ⟨a, pa, _, _⟩ := h0.ex n π hu
  obtain ⟨f, _, pf⟩ := RepTensorSelfTwistCriteria.exists_form_parameter h0 hu pa
  rw [(Y x ε rec hL F hA).1 n π a hu pa, S F hA f a pf]
  constructor
  · rintro ⟨K, _, _, _, g, hG, hp, b, hb, hs⟩
    have hK : SolubleTowers.Admissible K := M F K hG hp hA
    have pb : TransferCuspidality.Par g b := hb
    obtain ⟨σ, uσ, pσ⟩ := (R0 K).up g.n b ⟨g, pb⟩ ((k.dec K).rankP g b pb)
    refine ⟨K, _, _, _, g.n, σ, hG, hp, uσ, ?_⟩
    refine ((h4.ind K hK g.n σ b uσ pσ).2.1 n π a hu pa).2 ?_
    filter_upwards [pf, hs] with v h1 h2
    exact (k.ops F).2.1 f v _ _ h1 h2
  · rintro ⟨K, _, _, _, m, σ, hG, hp, uσ, hI⟩
    have hK : SolubleTowers.Admissible K := M F K hG hp hA
    obtain ⟨b, pb, _, _⟩ := (R0 K).ex m σ uσ
    obtain ⟨g, _, pg⟩ := RepTensorSelfTwistCriteria.exists_form_parameter (R0 K) uσ pb
    have i := ((h4.ind K hK m σ b uσ pb).2.1 n π a hu pa).1 hI
    refine ⟨K, _, _, _, g, hG, hp, b, pg, ?_⟩
    filter_upwards [pf, i] with v h1 h2
    rw [h2] at h1
    exact h1

end TransferCuspidality.R
