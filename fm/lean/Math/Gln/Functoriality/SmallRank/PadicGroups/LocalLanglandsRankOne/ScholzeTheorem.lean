import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglandsRankOne.TateZetaIntegrals
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglandsRankOne.Statement
import Gln.Functoriality.SmallRank.PadicGroups.ZelevinskyClassification.SupercuspidalParameters
open scoped NumberField Classical Topology
open WeilDeligneTheory WeilDeligneTheory.F IsDedekindDomain NumberField Filter MeasureTheory SymmetricPowerDeduction.Loc Matrix AutomorphicRepresentationsGL
open AutomorphicComparison (Rp GLv)
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace LocalCoefficients.Loc
variable {x : Pt} {ω χ χ' : x.Kˣ →* ℂˣ} {ρ ρ' : Rp (GLv (Fin 1) x.v)}
def IsCharacterOfDet (ρ : Rp (GLv (Fin 1) x.v)) (χ : x.Kˣ →* ℂˣ) : Prop := ∀ g y, ρ.π g y = (χ (dt g) : ℂ) • y
theorem dt_scalar (z : x.Kˣ) : dt (GeneralLinearGroup.scalar (Fin 1) z) = z := Units.ext (by simp [GeneralLinearGroup.scalar])
theorem sc_of (i : IsIsomorphicRep (chr x χ) ρ) : IsCharacterOfDet ρ χ := fun g y => by
  obtain ⟨e, h⟩ := i
  obtain ⟨y, rfl⟩ := e.surjective y
  rw [← h, ← map_smul]; rfl
theorem IsCharacterOfDet.uniq (g : ρ.Good) (a : IsCharacterOfDet ρ χ) (b : IsCharacterOfDet ρ χ') : χ = χ' := MonoidHom.ext fun z => by
  obtain ⟨y, y0⟩ := @exists_ne _ g.2.1 0
  have := (a (GeneralLinearGroup.scalar _ z) y).symm.trans (b _ y)
  rw [dt_scalar] at this
  exact Units.ext (smul_left_injective ℂ y0 this)
def ch1 (ρ : Rp (GLv (Fin 1) x.v)) : x.Kˣ →* ℂˣ := Classical.epsilon fun χ => Continuous χ ∧ IsIsomorphicRep (chr x χ) ρ
theorem ch1_spec (g : ρ.Good) : Continuous (ch1 ρ) ∧ IsIsomorphicRep (chr x (ch1 ρ)) ρ := Classical.epsilon_spec (Ld.exists_iso_character_twist_of_gl_one g)
theorem ch1_eq (g : ρ.Good) (a : IsCharacterOfDet ρ χ) : ch1 ρ = χ := (sc_of (ch1_spec g).2).uniq g a
def s1 (ρ : Rp (GLv (Fin 1) x.v)) : x.W →* Mat 1 ℂ :=
  (scalar (Fin 1) : ℂ →+* _).toMonoidHom.comp ((Units.coeHom ℂ).comp ((ch1 ρ).comp (weilReciprocityMap x)))
theorem ch_s1_eq_chQ : ch (s1 ρ) = chQ x (ch1 ρ) := congrArg subgroupExtendByZero₃ (funext fun w => by simp [s1])
theorem chQ_mul : chQ x (χ * χ') = chQ x χ * chQ x χ' := (subgroupExtendByZero_mul _ _).symm ▸ congrArg subgroupExtendByZero₃ (funext fun w => by simp)
theorem chQ_inj (h : chQ x χ = chQ x χ') : χ = χ' := MonoidHom.ext fun z => by
  obtain ⟨w, rfl⟩ := WeilGroupRankOne.rc.surj x z
  exact Units.ext (congrFun (subgroupExtendByZero_inj h) w)
theorem sc_chr (k : Continuous χ) : SC (chr x χ) :=
  ⟨one_pos, ZelevinskyClassification.good_charTwist Lc.good_triv k, fun c ⟨b, hb⟩ => absurd (Subsingleton.elim c b) hb.ne⟩
theorem isLocalLanglandsRankOne_of_tate (T : Tate11) (x : Pt) : IsLocalLanglandsRankOne x s1 where
  irr ρ h := by
    obtain ⟨τ, ⟨N, a, b⟩, e⟩ := (WeilGroupRankOne.rc.ch1 x _).2 ⟨_, (ch1_spec h.2.1).1, rfl⟩
    refine ⟨⟨N, a, fun g p q => ?_⟩, one_pos, fun V _ => (isSimpleModule_iff_finrank_eq_one.2 (by simp)).eq_bot_or_eq_top V⟩
    have := congrFun (subgroupExtendByZero_inj (ch_s1_eq_chQ.trans e)) g
    rw [b g p q, trace_fin_one, trace_fin_one] at this
    exact Matrix.ext fun i j => by rw [Subsingleton.elim i 0, Subsingleton.elim j 0, this]
  inj ρ ρ' h h' := by
    rw [ch_s1_eq_chQ, ch_s1_eq_chQ]
    refine ⟨fun i => ?_, fun e => ?_⟩
    · rw [ch1_eq h'.2.1 (sc_of (ZelevinskyClassification.tr (ch1_spec h.2.1).2 i))]
    · exact ZelevinskyClassification.tr (Lc.RIso.symm (ch1_spec h.2.1).2) (chQ_inj e ▸ (ch1_spec h'.2.1).2)
  surj τ a _ := by
    obtain ⟨χ, k, e⟩ := (WeilGroupRankOne.rc.ch1 x _).1 ⟨τ, a, rfl⟩
    exact ⟨_, sc_chr k, by rw [ch_s1_eq_chQ, ch1_eq (sc_chr k).2.1 (sc_of Lc.RIso.refl), e]⟩
  tw ρ χ h k := by
    rw [ch_s1_eq_chQ, ch_s1_eq_chQ, ← chQ_mul, ch1_eq (χ := ch1 ρ * χ) (ZelevinskyClassification.good_charTwist h.2.1 k) fun g y => ?_]
    show (χ (dt g) : ℂ) • ρ.π g y = _
    rw [sc_of (ch1_spec h.2.1).2, smul_smul, mul_comm]; rfl
  cc ρ ω h c w := by
    rw [← ch1_eq (χ := ω) h.2.1 fun g y => ?_]
    · simp [s1]
    · have : g = GeneralLinearGroup.scalar _ (dt g) := Units.ext (Matrix.ext fun i j => by
        simp [GeneralLinearGroup.scalar, Subsingleton.elim i 0, Subsingleton.elim j 0])
      nth_rewrite 1 [this]
      rw [c]; rfl
  dual ρ ρ' h h' := by
    rintro ⟨B, b0, b⟩ g
    have : ch1 ρ' = (ch1 ρ)⁻¹ := MonoidHom.ext fun z => by
      obtain ⟨y, y', n⟩ : ∃ y y', B y y' ≠ 0 := by
        by_contra! c; exact b0 (LinearMap.ext fun y => LinearMap.ext (c y))
      have := b (GeneralLinearGroup.scalar _ z) y y'
      rw [sc_of (ch1_spec h.2.1).2, sc_of (ch1_spec h'.2.1).2, dt_scalar, map_smul, map_smul, LinearMap.smul_apply, smul_smul,
        smul_eq_mul] at this
      exact eq_inv_of_mul_eq_one_left (Units.ext (mul_right_cancel₀ n (this.trans (one_mul _).symm)))
    rw [ch_s1_eq_chQ, ch_s1_eq_chQ, this, chQ, chQ, ← congrFun (subgroupExtendByZero_inv _) g]
    simp
  pairL ρ ρ' ψ P h h' g L := by
    rw [ch_s1_eq_chQ, ch_s1_eq_chQ, ← chQ_mul]
    exact (T x _ _ ρ ρ' ψ (ch1_spec h.2.1).1 (ch1_spec h'.2.1).1 (Lc.RIso.symm (ch1_spec h.2.1).2)
      (Lc.RIso.symm (ch1_spec h'.2.1).2) g).1 P L
  pairE ρ ρ' ψ P Pd ε h h' g L z := by
    rw [ch_s1_eq_chQ, ch_s1_eq_chQ, ← chQ_mul]
    exact ((T x _ _ ρ ρ' ψ (ch1_spec h.2.1).1 (ch1_spec h'.2.1).1 (Lc.RIso.symm (ch1_spec h.2.1).2)
      (Lc.RIso.symm (ch1_spec h'.2.1).2) g).2 P Pd ε L z).2.2
end LocalCoefficients.Loc
