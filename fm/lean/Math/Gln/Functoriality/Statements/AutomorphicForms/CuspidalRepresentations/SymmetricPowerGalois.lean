import Gln.Functoriality.Statements.Statements.Cuspidality.RepresentationStatements
import Gln.Functoriality.Statements.AutomorphicForms.CuspidalRepresentations.TensorSelfTwist
open NumberField Matrix Filter RamanujanSelberg AutomorphicRepresentation
open scoped Classical
noncomputable section
namespace TransferCuspidality.R.RepSymPowerGaloisComparison

def tI : GL (Fin 2) ℂ ≃* GL (Fin 2) ℂ where
  toFun x := ⟨(x⁻¹).valᵀ, x.valᵀ, by
    rw [← Matrix.transpose_mul]; simp, by rw [← Matrix.transpose_mul]; simp⟩
  invFun x := ⟨(x⁻¹).valᵀ, x.valᵀ, by
    rw [← Matrix.transpose_mul]; simp, by rw [← Matrix.transpose_mul]; simp⟩
  left_inv x := by ext1; simp
  right_inv x := by ext1; simp
  map_mul' x y := by
    ext1
    simp [Matrix.transpose_mul]

theorem transposeInverse_val₂ (x : GL (Fin 2) ℂ) : (tI x).val = (x⁻¹).valᵀ := rfl

theorem tI_mem_center_iff (x : GL (Fin 2) ℂ) : tI x ∈ Subgroup.center (GL (Fin 2) ℂ) ↔ x ∈ Subgroup.center (GL (Fin 2) ℂ) := by
  simp only [Subgroup.mem_center_iff]
  constructor
  · intro h g
    have := h (tI g)
    rw [← map_mul, ← map_mul] at this
    exact tI.injective this
  · intro h g
    obtain ⟨g, rfl⟩ := tI.surjective g
    rw [← map_mul, ← map_mul, h g]

variable {G : Type} [Group G]

theorem proj_eq (ρ : G →* GL (Fin 2) ℂ) : projCard (tI.toMonoidHom.comp ρ) = projCard ρ := by
  unfold projCard
  have hk : ((QuotientGroup.mk' (Subgroup.center (GL (Fin 2) ℂ))).comp (tI.toMonoidHom.comp ρ)).ker =
      ((QuotientGroup.mk' (Subgroup.center (GL (Fin 2) ℂ))).comp ρ).ker := by
    ext g
    simp only [MonoidHom.mem_ker, MonoidHom.comp_apply, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
    exact tI_mem_center_iff (ρ g)
  exact Nat.card_congr ((QuotientGroup.quotientKerEquivRange _).symm.toEquiv.trans
    ((QuotientGroup.quotientMulEquivOfEq hk).toEquiv.trans (QuotientGroup.quotientKerEquivRange _).toEquiv))

def rangeEquivTransposeInverse (ρ : G →* GL (Fin 2) ℂ) : ρ.range ≃* (tI.toMonoidHom.comp ρ).range :=
  (tI.subgroupMap ρ.range).trans (MulEquiv.subgroupCongr (by
    rw [MonoidHom.range_eq_map, MonoidHom.range_eq_map, Subgroup.map_map]; rfl))

theorem abIdx {A B : Type} [Group A] [Group B] (e : A ≃* B)
    (h : ∃ H : Subgroup A, H.index = 2 ∧ ∀ x ∈ H, ∀ y ∈ H, x * y = y * x) :
    ∃ H : Subgroup B, H.index = 2 ∧ ∀ x ∈ H, ∀ y ∈ H, x * y = y * x := by
  obtain ⟨H, hi, hc⟩ := h
  refine ⟨H.map (e : A →* B), by rw [Subgroup.index_map_equiv]; exact hi, ?_⟩
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
  change e x * e y = e y * e x
  rw [← map_mul, ← map_mul, hc x hx y hy]


variable {F : Type} [Field F] [NumberField F] {rec : LocalCorrespondence.Rec}

theorem rkOne (k : TransferCuspidality.CuspidalityInputs) : TransferCuspidality.Rank (TransferCuspidality.triv : TransferCuspidality.Fam F) 1 := by
  have := (k.l0 F).rankS (fun _ : Pl F => 1)
  rwa [(k.l0 F).sing1] at this

theorem mulOne (k : TransferCuspidality.CuspidalityInputs) (hT : TransferCuspidality.TransfersOverField F) {a d : TransferCuspidality.Fam F} (ca : TransferCuspidality.IsCuspidalFamily a) (ta : TransferCuspidality.IsTemperedFamily₂ a) (ra : TransferCuspidality.Rank a 2)
    (cd : TransferCuspidality.IsCuspidalFamily d) : TransferCuspidality.homPoleOrder d (TransferCuspidality.hom a a) ≤ 1 := by
  have P := k.pr F
  have D := k.dec F
  have L := k.l0 F
  have tn := k.tena F hT
  have Aa := D.ofCusp a ca
  have Ad := D.ofCusp d cd
  have tH := (tn.2.1 a a ⟨Aa, ta⟩ ⟨Aa, ta⟩).2
  obtain ⟨n, hn, rd⟩ := D.rankC d cd
  by_cases h1 : n = 1
  · subst h1
    obtain ⟨c, hc, i⟩ := D.rank1 d Ad rd
    have e1 : TransferCuspidality.hom a (TransferCuspidality.tensorSatake a d) = TransferCuspidality.hom (TransferCuspidality.hom a a) d := by
      simp only [L.homE, L.dualT, L.assoc]
    have e2 : TransferCuspidality.homPoleOrder (TransferCuspidality.hom a a) d = TransferCuspidality.homPoleOrder a (TransferCuspidality.tw c a) := by
      rw [← P.congr a (TransferCuspidality.tensorSatake a d) (TransferCuspidality.hom a a) d (by rw [e1]; exact L.refl _)]
      refine P.iso _ _ _ _ (L.refl a) ?_
      rw [L.twE, L.comm (TransferCuspidality.sing c) a]
      exact L.tensorIso₂ _ _ _ _ (L.refl a) i
    rw [P.symm _ _ Ad tH.1, e2, P.cusp _ _ ca (((k.ops F).2.2 _ ca).2.2.1 c hc)]
    split_ifs <;> omega
  · by_contra hc
    have hc2 : 2 ≤ TransferCuspidality.homPoleOrder d (TransferCuspidality.hom a a) := by omega
    have nd : ¬ TransferCuspidality.Iso d TransferCuspidality.triv := fun i => h1 (D.rankU _ _ _ rd (L.rankI _ _ _ (L.symm _ _ i) (rkOne k)))
    obtain ⟨aA, iH, _⟩ := P.adj a ca tH.1
    have At : TransferCuspidality.Aut (TransferCuspidality.triv : TransferCuspidality.Fam F) := D.ofCusp _ (RepTensorSelfTwistCriteria.cTriv k)
    have h2 : 2 ≤ TransferCuspidality.homPoleOrder d (TransferCuspidality.ad a) := by
      rw [P.iso d _ d _ (L.refl d) iH, P.addR _ _ _ Ad At aA, P.cusp _ _ cd (RepTensorSelfTwistCriteria.cTriv k), if_neg nd] at hc2
      omega
    obtain ⟨r, Ar, ir⟩ := P.le (d + d) (TransferCuspidality.ad a) (D.add _ _ Ad Ad) aA (fun e ce => by
      rw [P.addR _ _ _ (D.ofCusp _ ce) Ad Ad, P.cusp _ _ ce cd]
      split_ifs with h
      · rw [P.iso e _ d _ h (L.refl _)]
        omega
      · omega)
    obtain ⟨m, rm⟩ := D.rankA _ aA
    obtain ⟨s, rs⟩ := D.rankA r Ar
    have r4 : TransferCuspidality.Rank (TransferCuspidality.hom a a) (2 * 2) := by
      rw [L.homE]
      exact L.rank_tensorSatake _ _ _ _ ra (L.rankDual _ _ ra)
    have e4 := D.rankU _ _ _ r4 (L.rankI _ _ _ (L.symm _ _ iH) (L.rankAdd _ _ _ _ (rkOne k) rm))
    have e3 := D.rankU _ _ _ rm (L.rankI _ _ _ (L.symm _ _ ir) (L.rankAdd _ _ _ _ (L.rankAdd _ _ _ _ rd rd) rs))
    omega

theorem fixIff (k : TransferCuspidality.CuspidalityInputs) (hT : TransferCuspidality.TransfersOverField F) (h0 : SatakeFamilyBasicsOver F) (h4 : SingleTransfersOver rec F) {l : ℕ} {π : AutomorphicRepresentation.Rep F 2} {D : AutomorphicRepresentation.Rep F l}
    {a d : TransferCuspidality.Fam F} (hu : IsUnitaryCuspidal π) (uD : IsUnitaryCuspidal D) (pa : Par π a) (pd : Par D d) :
    Fixes rec D π ↔ 0 < TransferCuspidality.homPoleOrder d (TransferCuspidality.hom a a) := by
  have P := k.pr F
  have Dc := k.dec F
  have L := k.l0 F
  have tn := k.tena F hT
  obtain ⟨ca, ra⟩ := RepTensorSelfTwistCriteria.cr k h0 hu pa
  have ta : TransferCuspidality.IsTemperedFamily₂ a := tn.2.2.2.2.1 a 2 ca ra (by norm_num)
  have cd := (RepTensorSelfTwistCriteria.cr k h0 uD pd).1
  have Aa := Dc.ofCusp a ca
  have Ad := Dc.ofCusp d cd
  have tH := (tn.2.1 a a ⟨Aa, ta⟩ ⟨Aa, ta⟩).2
  have A : TransferCuspidality.Aut (TransferCuspidality.tensorSatake a d) := by
    rw [L.comm]
    exact tn.1 d a Ad ⟨Aa, ta⟩
  have e1 : TransferCuspidality.hom a (TransferCuspidality.tensorSatake a d) = TransferCuspidality.hom (TransferCuspidality.hom a a) d := by
    simp only [L.homE, L.dualT, L.assoc]
  rw [((h4.ten 2 l π D a d hu uD pa pd).2 (Or.inl (by norm_num))).2.2, P.occ a _ ca A,
    P.congr a (TransferCuspidality.tensorSatake a d) (TransferCuspidality.hom a a) d (by rw [e1]; exact L.refl _), P.symm _ _ tH.1 Ad]

theorem adIff (k : TransferCuspidality.CuspidalityInputs) (hT : TransferCuspidality.TransfersOverField F) (h0 : SatakeFamilyBasicsOver F) (h4 : SingleTransfersOver rec F) {π π' : AutomorphicRepresentation.Rep F 2} {a a' : TransferCuspidality.Fam F}
    (hu : IsUnitaryCuspidal π) (hu' : IsUnitaryCuspidal π') (pa : Par π a) (pa' : Par π' a') :
    (∀ l (D : AutomorphicRepresentation.Rep F l), IsUnitaryCuspidal D → (Fixes rec D π ↔ Fixes rec D π')) ↔ TransferCuspidality.Iso (TransferCuspidality.ad a) (TransferCuspidality.ad a') := by
  have P := k.pr F
  have Dc := k.dec F
  have L := k.l0 F
  have tn := k.tena F hT
  obtain ⟨ca, ra⟩ := RepTensorSelfTwistCriteria.cr k h0 hu pa
  obtain ⟨ca', ra'⟩ := RepTensorSelfTwistCriteria.cr k h0 hu' pa'
  have ta : TransferCuspidality.IsTemperedFamily₂ a := tn.2.2.2.2.1 a 2 ca ra (by norm_num)
  have ta' : TransferCuspidality.IsTemperedFamily₂ a' := tn.2.2.2.2.1 a' 2 ca' ra' (by norm_num)
  have Aa := Dc.ofCusp a ca
  have Aa' := Dc.ofCusp a' ca'
  have tH := (tn.2.1 a a ⟨Aa, ta⟩ ⟨Aa, ta⟩).2
  have tH' := (tn.2.1 a' a' ⟨Aa', ta'⟩ ⟨Aa', ta'⟩).2
  obtain ⟨_, iH, _⟩ := P.adj a ca tH.1
  obtain ⟨_, iH', _⟩ := P.adj a' ca' tH'.1
  constructor
  · intro h
    have e : ∀ d, TransferCuspidality.IsCuspidalFamily d → TransferCuspidality.homPoleOrder d (TransferCuspidality.hom a a) = TransferCuspidality.homPoleOrder d (TransferCuspidality.hom a' a') := by
      intro d cd
      obtain ⟨l, _, rd⟩ := Dc.rankC d cd
      obtain ⟨D, uD, pd⟩ := h0.up l d cd rd
      have := (fixIff k hT h0 h4 hu uD pa pd).symm.trans ((h l D uD).trans (fixIff k hT h0 h4 hu' uD pa' pd))
      have m1 := mulOne k hT ca ta ra cd
      have m2 := mulOne k hT ca' ta' ra' cd
      omega
    have i := P.smo _ _ tH.1 tH'.1 e
    exact L.cancel _ _ _ (L.trans _ _ _ (L.symm _ _ iH) (L.trans _ _ _ i iH'))
  · intro h l D uD
    obtain ⟨d, pd, _, _⟩ := h0.ex l D uD
    have i : TransferCuspidality.Iso (TransferCuspidality.hom a a) (TransferCuspidality.hom a' a') :=
      L.trans _ _ _ iH (L.trans _ _ _ (L.addI _ _ _ _ (L.refl _) h) (L.symm _ _ iH'))
    rw [fixIff k hT h0 h4 hu uD pa pd, fixIff k hT h0 h4 hu' uD pa' pd, P.iso d _ d _ (L.refl d) i]

end TransferCuspidality.R.RepSymPowerGaloisComparison
namespace TransferCuspidality.R
open RepSymPowerGaloisComparison

theorem eMore : TransferCuspidality.CuspidalityInputs → TransferCuspidality.AdmissibleTransfers → SatakeFamilyBasics → TwistCriterion → SingleTransfers → SelfTwistTypeComparison → INFL → TransferCuspidality.SymCrit → TransferCuspidality.AdTwist → SymmetricPowerPoleCriterionForAll := by
  intro k tr R0 W R4 Y I SC AT x ε rec hL F _ _ hA π hu
  have hT := tr.1 F hA
  have h0 := R0 F
  have h4 := R4 x ε rec hL F hA
  have Y1 := (Y x ε rec hL F hA).1
  obtain ⟨a0, p0, _, r0⟩ := h0.ex 2 π hu
  obtain ⟨α, β, i⟩ := (k.l3 F).two a0 r0
  have pa : Par π (TransferCuspidality.two α β) := (h0.uniq 2 π a0 _ hu p0).2 i
  obtain ⟨f, hf, pf⟩ := RepTensorSelfTwistCriteria.exists_form_parameter h0 hu pa
  refine ⟨?_, ?_, ?_⟩
  · intro α' β' m p'
    obtain ⟨f', _, pf'⟩ := RepTensorSelfTwistCriteria.exists_form_parameter h0 hu p'
    rw [(h4.sym π α' β' m hu p').2.1]
    exact ((SC F hA f' α' β' pf').1 m).2.2
  · rintro hs ⟨φ, τ, b, l, s, hR, hW, hne⟩ m
    obtain ⟨g, τ', hn, hsat, hinf⟩ := I x ε rec hL F 2 π φ τ b l s hu hR hW
    have pg : TransferCuspidality.Par g (TransferCuspidality.two α β) := pa.mono fun v h => hsat v _ h
    have hd : ¬ TransferCuspidality.IsDihedral₂ α β := fun h => hs ((Y1 2 π _ hu pa).2 h)
    have hinf' : RamanujanSelberg.HasInfinitesimalCharacter τ' g.φ {s 0 + l 0 / 2, s 1 + l 1 / 2} := hinf
    have hx := (SC F hA g α β pg).2.2.2.2 hd ⟨τ', _, _, hinf', hne⟩ m
    exact (h4.sym π α β m hu pa).2.1.2 (((SC F hA g α β pg).1 m).1.1 hx)
  · intro π' hu'
    obtain ⟨a', p', _, _⟩ := h0.ex 2 π' hu'
    obtain ⟨f', hf', pf'⟩ := RepTensorSelfTwistCriteria.exists_form_parameter h0 hu' p'
    rw [adIff k hT h0 h4 hu hu' pa p', RepTensorSelfTwistCriteria.twistIff k h0 W hu hu' pa p']
    exact AT F hA f f' _ a' pf pf' hf hf'

theorem eGal : TransferCuspidality.CuspidalityInputs → SatakeFamilyBasics → ParameterFamilyComparison → SelfTwistTypeComparison → ContragredientArithFrobenius → TransferCuspidality.GalType → GaloisComparisonForAll := by
  intro k R0 R1 Y RG GT x ε rec hL F _ _ hA π φ ρ hu hc hR hG
  have h0 := R0 F
  have h1 := R1 x ε rec hL F
  obtain ⟨a0, p0, _, r0⟩ := h0.ex 2 π hu
  obtain ⟨α, β, i⟩ := (k.l3 F).two a0 r0
  have pa : Par π (TransferCuspidality.two α β) := (h0.uniq 2 π a0 _ hu p0).2 i
  obtain ⟨f, hf, pf⟩ := RepTensorSelfTwistCriteria.exists_form_parameter h0 hu pa
  have he : Eig φ (TransferCuspidality.two α β) := h1.eigR 2 π φ _ hu hR pa
  have ho : TransferCuspidality.OfGal (tI.toMonoidHom.comp ρ) (TransferCuspidality.two α β) :=
    RG F 2 φ ρ _ _ hc (fun g => by simp [transposeInverse_val₂]) hG he
  obtain ⟨g1, g2, g3⟩ := GT F hA f α β pf _ ho
  obtain ⟨T1, T2⟩ := Y x ε rec hL F hA
  have st := T1 2 π _ hu pa
  obtain ⟨tt, tq, tc⟩ := T2 π α β hu pa
  have ab : (∃ H : Subgroup (tI.toMonoidHom.comp ρ).range, H.index = 2 ∧ ∀ x ∈ H, ∀ y ∈ H, x * y = y * x) ↔
      ∃ H : Subgroup ρ.range, H.index = 2 ∧ ∀ x ∈ H, ∀ y ∈ H, x * y = y * x :=
    ⟨abIdx (rangeEquivTransposeInverse ρ).symm, abIdx (rangeEquivTransposeInverse ρ)⟩
  refine ⟨st.trans (g1.trans ab), fun hs => ?_, ?_⟩
  · rw [tt, tq, tc]
    have := g2 fun d => hs (st.2 d)
    rwa [proj_eq] at this
  · rw [st, tt, tq, tc]
    exact g3

end TransferCuspidality.R
