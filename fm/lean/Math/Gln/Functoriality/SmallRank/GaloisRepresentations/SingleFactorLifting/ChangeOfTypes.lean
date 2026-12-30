import Gln.Functoriality.SmallRank.GaloisRepresentations.TensorProductLifting.IrreducibleFactors
import Gln.Functoriality.SmallRank.GaloisRepresentations.AttachedRepresentations.MonomialIrreducibility
import Gln.Functoriality.SmallRank.GaloisRepresentations.Patching.PowerSeriesQuotients
import Gln.Functoriality.SmallRank.GaloisRepresentations.HarrisTrick.Statement

open scoped Matrix Pointwise Classical Kronecker
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp Fixes Hecke)

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section
namespace PolarisedDeformation
namespace b3b
open mt2 (enlargeN exists_typedIwahoriForm_attached_semisimple exists_galoisType_of_attached not_sph galOver_sup galOver_bot)
open mh1 (maximalReal_mono conj_mem_gal_of_cm_kp not_out reps_of le_of_fieldTower₃ loc_smul two_far residueCard_eq_of_split₂ inertia_inf_gal_eq_of_decomposition_le loc_eq nat_mem_smul isSupercuspidalAt_of_depthZeroType)

variable {l : ℕ} [Fact l.Prime]

lemma dv1 {K : Fld} {D : Set (Ideal Zb)} (d : IsSplitPlaceSetAwayFromEll l K D) : IsSplitPlaceSetAwayFromEll 1 K D :=
  ⟨d.max, d.spl, fun P h c => (d.max P h).ne_top (Ideal.eq_top_of_isUnit_mem _ (x := 1) (by simpa using c) isUnit_one),
    d.fin, d.inv⟩

lemma isSplitPlaceSetAwayFromEll_empty {K : Fld} {l : ℕ} : IsSplitPlaceSetAwayFromEll l K ∅ :=
  ⟨fun P h => absurd h (by simp), fun P h => absurd h (by simp), fun P h => absurd h (by simp),
    ⟨∅, fun P h => absurd h (by simp)⟩, fun P h => absurd h (by simp)⟩

theorem tyG_of_le_of_loc_le {K F : Fld} [NumberField K] [NumberField F] {n : ℕ} {P : Ideal Zb} {ι : Ql l ≃+* ℂ} {R : Rep n (Ol l)} {e : ℕ} (le : K ≤ F)
    (s : loc K P ≤ Gal F) (h : TyG ι K P R e) : TyG ι F P R e := by
  obtain ⟨a, b, c, d, f, ϑ, t, g, o, i⟩ := h
  have e1 := inertia_inf_gal_eq_of_decomposition_le le s
  have e2 := residueCard_eq_of_split₂ le d s
  refine ⟨a, b, c, d, f, ϑ, ?_, by rwa [e2], by rwa [e2], ?_⟩
  · unfold Tm at t ⊢; rwa [e1]
  · rw [e2]; unfold InT at i ⊢; rwa [e1]

theorem box_eq {E F : Fld} {n h : ℕ} {P : Ideal Zb} {R : Rep n (Ol l)} (fd : FiniteDimensional ℚ F)
    (e : loc E P = loc F P) (b : IsCrystallineWeightsInInterval h E P R) : IsCrystallineWeightsInInterval h F P R := by
  have eH : ∀ j : Qb →+* Ql l, PadicHodge.localGaloisComap j F P = PadicHodge.localGaloisComap j E P := fun j => by simp only [PadicHodge.localGaloisComap, e]
  obtain ⟨⟨⟨-, hm, hl, ir⟩, c⟩, M, a, ⟨⟨-, -, -, -⟩, d⟩, f⟩ := b
  refine ⟨⟨⟨fd, hm, hl, e ▸ ir⟩, fun j hj => by rw [eH]; exact c j hj⟩, M, a,
    ⟨⟨fd, hm, hl, e ▸ ir⟩, fun j hj => by rw [eH]; exact d j hj⟩, f⟩

end b3b
open b3b mt2 in
open mh1 (conj_mem_gal_of_cm_kp le_of_fieldTower₃ residueCard_eq_of_split₂ nat_mem_smul isSupercuspidalAt_of_depthZeroType) in
theorem B.move (hFl : K.Fl) (hKill : K.Kill) (hUp : K.Up) (hAt : K.At) (hBc : K.BaseChangeSupercuspidalSplit) (hLo : K.Lo)
    (hGt : K.InertialTypeCompatibility) (hTyI : K.TypeIrreducibleModEll) (hHtw : M.Htw) (hP92 : H.ResidualImageDichotomy) (hIrrT : H.IrreducibleOverCyclotomic) (hTw : B.Tw) (hTy : B.TypesTransfer)
    (hBUp : B.Up) (hDn : B.Dn) (hDe : B.TowerDescent₃) (hTrn : B.Trn) : B.Move := by
  intro m k pk
  obtain ⟨C₀, hC⟩ := hTrn m k pk
  refine ⟨max C₀ (m.factorial * (m * (m ^ 0 * 1) + 1) + 1), ?_⟩
  intro l _ K F _ _ ι πa πb ra rb D Da Db lrg dg kD ov ql dva dvb dis fa fb ty aa ab sa sb ia bx
  obtain ⟨dv, two, hq⟩ := dg
  have hm := pk.pm
  have m2 := pk.m2
  have lp : l.Prime := Fact.out
  have fdK := fa.rg.fd
  have fdF := ov.1
  have KF := ov.2.1
  have m0 : 0 < m := hm.pos
  have lbig := lrg.1
  obtain ⟨Ab, ⟨cb, bcb, ib⟩, sphb, scb⟩ := bx
  have ba : BXa πb Ab := ⟨cb, bcb, ib⟩
  have two' : Two (D ∪ Db) ∅ := by
    obtain ⟨a, ha, b, hb, r⟩ := two
    exact ⟨a, .inl ha, b, .inl hb, r⟩
  have ovb : IsSplitChainField K F (D ∪ Db) := ⟨ov.1, ov.2.1, fun P h => ov.2.2 P (h.elim (fun c => .inl (.inl c)) .inr)⟩
  have ova : IsSplitChainField K F (D ∪ Da) := ⟨ov.1, ov.2.1, fun P h => ov.2.2 P (.inl h)⟩
  obtain ⟨-, -, tyA⟩ := hTy m 1 K F πb Ab (D ∪ Db) (dv1 (th3.union_isSplitPlaceSetAwayFromEll dv dvb)) two' ovb fb.rg fb.ap fb.ty one_pos ba
    (fun P s _ => sphb P s) scb
  obtain ⟨B₀, hB₀⟩ := dv.fin
  set Z : Set (Ideal Zb) := Da ∪ Db with hZ
  have dvZ : IsSplitPlaceSetAwayFromEll l K Z := th3.union_isSplitPlaceSetAwayFromEll dva dvb
  obtain ⟨B₁, hB₁⟩ := dvZ.fin
  obtain ⟨N₁, f1, g1, k1⟩ := hKill m K πa Z B₁ fdK fa.rg.conjSelfDual₂.1 hB₁
  obtain ⟨N₂, f2, g2, k2⟩ := hKill m K πb Z B₁ fdK fb.rg.conjSelfDual₂.1 hB₁
  obtain ⟨N₃, f3, g3, k3⟩ := hKill m F Ab Z B₁ fdF cb.1 hB₁
  set N : Fld := N₁ ⊔ N₂ ⊔ N₃ with hN
  have fN : FiniteDimensional ℚ N := fd_sup (fd_sup f1 f2) f3
  have gN : GalOver ⊥ N := galOver_sup (galOver_sup g1 g2) g3
  set S : Set (Ideal Zb) := D ∪ Z ∪ {P | P.IsMaximal ∧ (l : Zb) ∈ P} with hS
  have hSm : ∀ P ∈ S, P.IsMaximal ∧ ¬ Off (insert l (B₀ ∪ B₁)) P := by
    rintro P ((h | h) | ⟨h, h'⟩)
    · exact ⟨dv.max P h, fun o => hB₀ P h fun p hp => o p (by simp [hp])⟩
    · exact ⟨dvZ.max P h, fun o => hB₁ P h fun p hp => o p (by simp [hp])⟩
    · exact ⟨h, fun o => o l (Finset.mem_insert_self _ _) lp h'⟩
  have zinv : ∀ (P : Ideal Zb) (g : G), g ∈ Gal (kp K) → (g • P ∈ Z ↔ P ∈ Z) := fun P g hg =>
    ⟨fun h => by simpa using dvZ.inv _ h g⁻¹ (inv_mem hg), fun h => dvZ.inv _ h g hg⟩
  obtain ⟨K₁, t1, fd1, -, -, s1⟩ := enlargeN hFl fdK (inferInstance : FiniteDimensional ℚ K)
    ⟨inf_le_left, fun g hg h hh => conj_mem_gal_of_cm_kp fdK.1 hg hh⟩ hSm (fun P => if P ∈ Z then N else ⊥)
    (fun P _ => by
      by_cases c : P ∈ Z
      · rw [if_pos c]; exact ⟨fN, gN⟩
      · rw [if_neg c]; exact ⟨inferInstance, galOver_bot⟩)
    (fun P hP g hg => ⟨by
      rcases hP with (h | h) | ⟨h, h'⟩
      · exact .inl (.inl (dv.inv P h g hg))
      · exact .inl (.inr (dvZ.inv P h g hg))
      · exact .inr ⟨smul_max g h, nat_mem_smul.2 h'⟩, by simp only [zinv P g hg]⟩)
  have le1 := le_of_fieldTower₃ t1
  have : FiniteDimensional ℚ K₁ := fd1.1.fd
  have : NumberField K₁ := mt1.nf fd1
  obtain ⟨tF, fdF₁, -⟩ := hTw K K₁ F fdK fdF KF t1
  have : FiniteDimensional ℚ (K₁ ⊔ F : Fld) := fdF₁.1.fd
  have : NumberField (K₁ ⊔ F : Fld) := mt1.nf fdF₁
  have locD : ∀ P ∈ S, P ∉ Z → loc K₁ P = loc K P := fun P hP c => by
    rw [(s1 P hP).2, if_neg c]
    exact inf_eq_left.2 fun x _ => Gal_bot x
  have nZD : ∀ P ∈ D, P ∉ Z := fun P h c => Set.disjoint_left.1 dis h c
  have nZl : ∀ P : Ideal Zb, (l : Zb) ∈ P → P ∉ Z := fun P h c => dvZ.ne P c h
  have loD : ∀ P ∈ D, loc K P ≤ Gal K₁ := fun P h => locD P (.inl (.inl h)) (nZD P h) ▸ loc_le
  have lol : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → loc K P ≤ Gal K₁ := fun P h h' =>
    locD P (.inr ⟨h, h'⟩) (nZl P h') ▸ loc_le
  have lZ : ∀ P ∈ Z, loc K₁ P ≤ Gal N := fun P h => by
    have := (s1 P (.inl (.inr h))).2
    rw [if_pos h] at this
    rw [this]
    exact inf_le_right
  have hN1 : Gal N ≤ Gal N₁ := Gal_anti (le_sup_left.trans le_sup_left)
  have hN2 : Gal N ≤ Gal N₂ := Gal_anti (le_sup_right.trans le_sup_left)
  have hN3 : Gal N ≤ Gal N₃ := Gal_anti le_sup_right
  obtain ⟨π₁, u₁, bc₁, fm₁, at₁, ss₁, -⟩ := exists_typedIwahoriForm_attached_semisimple (D := D) (Da := Da) (K₁ := K₁) hUp hAt hBc hLo hGt hTyI N fa
    (fun P h => (ty P h).1) aa sa dv two t1 loD (fun P h => lZ P (by simp [hZ, h]))
    fun π' u b P h s i => (k1 K₁ π' t1 u b P (by simp [hZ, h]) (s.trans hN1)).2 i
  obtain ⟨π₂, u₂, bc₂, fm₂, at₂, ss₂, -⟩ := exists_typedIwahoriForm_attached_semisimple (D := D) (Da := Db) (K₁ := K₁) hUp hAt hBc hLo hGt hTyI N fb
    (fun P h => (ty P h).2) ab sb dv two t1 loD (fun P h => lZ P (by simp [hZ, h]))
    fun π' u b P h s i => (k2 K₁ π' t1 u b P (by simp [hZ, h]) (s.trans hN2)).2 i
  have loF : ∀ P ∈ D, loc F P ≤ Gal (K₁ ⊔ F) := fun P h x hx =>
    mem_Gal_sup.2 ⟨loD P h ⟨hx.1, Gal_anti KF hx.2⟩, hx.2⟩
  have ov1 : IsSplitChainField K₁ (K₁ ⊔ F) D := ⟨fdF₁, le_sup_left, fun P h x hx =>
    mem_Gal_sup.2 ⟨hx.2, ov.2.2 P (.inl (.inl h)) ⟨hx.1, Gal_anti le1 hx.2⟩⟩⟩
  have up₁ := hUp m K K₁ πa π₁ fdK t1 fa.rg.conjSelfDual₂.1 u₁ bc₁
  have up₂ := hUp m K K₁ πb π₂ fdK t1 fb.rg.conjSelfDual₂.1 u₂ bc₂
  obtain ⟨P₀, h0, -⟩ := id two
  obtain ⟨A₁, ba₁, bcA⟩ := hBUp m K K₁ F (K₁ ⊔ F) πb π₂ Ab P₀ fdF le1 le_sup_left tF fb.rg.conjSelfDual₂.1 u₂ bc₂ up₂.2.2.1 ba
    (scb P₀ (.inl h0)).1 (loF P₀ h0)
  have uA₁ : A₁.Unitary := ba₁.1.1
  have upA := hUp m F (K₁ ⊔ F) Ab A₁ fdF tF cb.1 uA₁ bcA
  have bx₁ : HasTypedTransfer (K₁ ⊔ F) π₂ D := by
    refine ⟨A₁, ba₁, fun P s => ?_, fun P h => ?_⟩
    · by_cases c : P ∈ Db
      · obtain ⟨e, ϑ, -, -, -, t⟩ := fb.ty P (.inr c)
        have hz : P ∈ Z := .inr c
        exact ((k3 (K₁ ⊔ F) A₁ tF uA₁ bcA P hz (fun x hx =>
          hN3 (lZ P hz ⟨hx.1, Gal_anti le_sup_left hx.2⟩))).2 ⟨e, ϑ, tyA P (.inr c) e ϑ t⟩).1
      · refine (upA.2.2.2.2.2.2 P).2.1 (sphb P ?_)
        by_cases d : P ∈ D
        · exact ((up₂.2.2.2.2.2.2 P).2.2.2.2.2.2.2.2 (loD P d)).1 s
        · exact fb.sph P s.1 (by simp [c, d]) (by simp)
    · have L := (upA.2.2.2.2.2.2 P).2.2.2.2.2.2.2.2 (loF P h)
      obtain ⟨a, Y, b⟩ := scb P (.inl h)
      exact ⟨L.2.1 a, Y, (L.2.2.2.1 Y).1 b⟩
  have dv₁ : IsSplitPlaceSetAwayFromEll l K₁ D := mt1.isSplitPlaceSetAwayFromEll_of_le fdK fd1 le1 dv
  have qD : ∀ P ∈ D, GaloisComparison.qq K₁ P = GaloisComparison.qq K P := fun P h => residueCard_eq_of_split₂ le1 (dv.max P h) (loD P h)
  have dg1 : IsDivisionPlaceSet l m K₁ D := ⟨dv₁, two, fun P h => by rw [qD P h]; exact hq P h⟩
  have decF : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → Dec P ≤ Gal (K₁ ⊔ F) := fun P hP hl x hx =>
    mem_Gal_sup.2 ⟨lol P hP hl ⟨hx, Gal_anti KF (lrg.2 P hP hl hx)⟩, lrg.2 P hP hl hx⟩
  have lrg1 : Lrg C₀ l (K₁ ⊔ F) := ⟨lt_of_le_of_lt (le_max_left _ _) lbig, decF⟩
  have b1 : m.factorial * (m * (m ^ 0 * 1) + 1) + 1 < l := lt_of_le_of_lt (le_max_right _ _) lbig
  have unr : UnramIn l (K₁ ⊔ F : Fld) := fun P hP hl => (Ine_le_Dec P).trans (decF P hP hl)
  have box : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → IsCrystallineWeightsInInterval (m * (m ^ 0 * 1)) (K₁ ⊔ F) P ra := fun P hP hl => by
    refine box_eq inferInstance ?_ (hHtw l m m 1 0 K₁ ι π₁ ra D hm hm m2 le_rfl (.inl rfl) odd_one hm.ne_one.symm
      hm.ne_one.symm (by omega) (by simp) (fun z => absurd (by simpa using z) lp.ne_one) dg1
      (fun P h z => (dv.max P h).ne_top (Ideal.eq_top_of_isUnit_mem _ (x := 1) (by simpa using z) isUnit_one))
      (by simpa using fm₁) at₁ ss₁ P hP hl).1
    show Dec P ⊓ Gal K₁ = Dec P ⊓ Gal (K₁ ⊔ F)
    rw [inf_eq_left.2 ((decF P hP hl).trans (Gal_anti le_sup_left)), inf_eq_left.2 (decF P hP hl)]
  obtain ⟨e₁, te₁⟩ := exists_galoisType_of_attached hLo hGt fm₁ at₁ ss₁ dv₁ two h0
  have teF := tyG_of_le_of_loc_le le_sup_left (ov1.2.2 P₀ h0) te₁
  have irF : IsRep (Gal (K₁ ⊔ F)) ra := hu.isRep_mono (Gal_anti le_sup_left) at₁.1
  have imF := (hP92 l m (m * (m ^ 0 * 1)) (K₁ ⊔ F) ι ra P₀ e₁ hm m2 inferInstance irF teF).1 b1 unr box
  obtain ⟨i0, i1, -⟩ := hIrrT l m (K₁ ⊔ F) ι ra P₀ e₁ hm m2 inferInstance irF teF imF
  have im1 : CyclotomicImageCondition 1 (K₁ ⊔ F) ra := ⟨i0, i1, fun z => absurd (Nat.dvd_one.1 z) lp.ne_one⟩
  obtain ⟨A, baA, hs, scA⟩ := hC l 1 K₁ (K₁ ⊔ F) ι π₁ π₂ ra rb D ∅ (.inl rfl) lrg1 dg1 kD ov1
    (fun P h => by rw [qD P h]; exact ql P h) isSplitPlaceSetAwayFromEll_empty (by simp) fm₁ fm₂ at₁ at₂ ss₁ ss₂
    (ia.mono (Gal_anti le1)) im1 bx₁
  have baK : BXa πa A := (hDn m K K₁ (K₁ ⊔ F) πa π₁ A le_sup_left bc₁ up₁.2.2.1).1 baA
  have hsph : ∀ P, Sph πa P → Sph A P := fun P s => by
    by_cases c : P ∈ D
    · exfalso
      obtain ⟨e, ϑ, pe, _, _, t⟩ := (ty P c).1
      have sc : ∀ P ∈ D, IsSupercuspidalAt₂ πa P := fun P h => by
        obtain ⟨_, _, _, _, _, t⟩ := (ty P h).1
        exact isSupercuspidalAt_of_depthZeroType hLo m0 fdK fa.rg.conjSelfDual₂.1 t
      exact not_sph hLo hGt fa.rg aa sa dv two sc (dv.ne _ c) t pe.ne_one s
    · exact hs P s.1 c (by simp)
  obtain ⟨A₀, b0, -, s0, sc0⟩ := hDe m 1 K F (K₁ ⊔ F) πa A D Da (dv1 dv) two (dv1 dva) ova fa.rg fa.ap fa.ty one_pos tF loF
    baK (fun P h => ⟨1, one_mem _, by simpa using scA P h⟩) (fun P h c => hs P (dva.max P h) c (by simp))
    (fun P s _ => hsph P s)
  exact ⟨A₀, b0, fun P s => s0 P s (hsph P s), sc0⟩

end PolarisedDeformation
