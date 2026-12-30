import Gln.AnabelianGeometry.Foundations.TraceFormula.UniversalCocycle.Statements

noncomputable section
namespace PadicSections
namespace G
namespace SemidirectIntRepresentation

open PadicSections.G.FiniteLevelTraceDefs PadicSections.G.ConjugationTraceFormula

variable {D : Type} [Group D] (α : D ≃* D) (U : Subgroup D) [U.Normal] (hS : Stable α U)

local notation "GG" => SG (D ⧸ U) (qAut α U hS)

lemma sGam_eq (γ : sGam (D ⧸ U) (qAut α U hS)) :
    (γ : GG) = SemidirectProduct.inl (γ : GG).left := by
  obtain ⟨q, hq⟩ := γ.2
  rw [← hq]; simp

lemma mk_twistedClassLift (γ : sGam (D ⧸ U) (qAut α U hS)) :
    ((twistedClassLift α U hS γ : D) : D ⧸ U) = qAut α U hS (γ : GG).left := by
  simp only [twistedClassLift]
  conv_rhs => rw [← QuotientGroup.out_eq' (γ : GG).left]
  rfl

lemma sig_inl (q : D ⧸ U) :
    sSig (D ⧸ U) (qAut α U hS) * SemidirectProduct.inl q =
      SemidirectProduct.inl (qAut α U hS q) * sSig (D ⧸ U) (qAut α U hS) := by
  have h := SemidirectProduct.inl_aut (φ := sAct (D ⧸ U) (qAut α U hS)) (Multiplicative.ofAdd 1) q
  have e : sAct (D ⧸ U) (qAut α U hS) (Multiplicative.ofAdd 1) q = qAut α U hS q := by
    simp [sAct]
  rw [e] at h
  rw [h, sSig, mul_assoc _ (SemidirectProduct.inr _), ← map_mul, inv_mul_cancel]
  exact (mul_one _).symm.trans (by rw [MonoidHom.map_one])

lemma conj_iff (e q q' : D ⧸ U) :
    (SemidirectProduct.inl e : GG) * (sSig (D ⧸ U) (qAut α U hS) * SemidirectProduct.inl q) *
        (SemidirectProduct.inl e : GG)⁻¹ = sSig (D ⧸ U) (qAut α U hS) * SemidirectProduct.inl q' ↔
      e * qAut α U hS q * (qAut α U hS e)⁻¹ = qAut α U hS q' := by
  have h2 : (sSig (D ⧸ U) (qAut α U hS)) * (SemidirectProduct.inl e : GG)⁻¹ =
      SemidirectProduct.inl (qAut α U hS e)⁻¹ * sSig (D ⧸ U) (qAut α U hS) := by
    rw [← map_inv, sig_inl, map_inv, map_inv]
  rw [sig_inl, sig_inl, mul_assoc, mul_assoc, h2, ← mul_assoc, ← mul_assoc, mul_left_inj,
    ← map_mul, ← map_mul, SemidirectProduct.inl_inj]

lemma twin_iff (h g g' : D) :
    g'⁻¹ * (h * g * (α h)⁻¹) ∈ U ↔
      (h : D ⧸ U) * (g : D ⧸ U) * (qAut α U hS (h : D ⧸ U))⁻¹ = (g' : D ⧸ U) := by
  rw [← QuotientGroup.eq, eq_comm, qAut_mk]
  simp only [QuotientGroup.mk_mul, QuotientGroup.mk_inv]

theorem twistedConjugacy_holds : StA := by
  intro D _ α U _ hS
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · intro γ γ' h
    simp only [mk_twistedClassLift] at h
    have h2 := (qAut α U hS).injective h
    apply Subtype.ext
    rw [sGam_eq α U hS γ, sGam_eq α U hS γ', h2]
  · intro q
    refine ⟨⟨SemidirectProduct.inl ((qAut α U hS).symm q), ⟨_, rfl⟩⟩, ?_⟩
    simp [mk_twistedClassLift]
  · intro γ γ'
    constructor
    · rintro ⟨δ, hδ⟩
      rw [sGam_eq α U hS δ, sGam_eq α U hS γ, sGam_eq α U hS γ', conj_iff] at hδ
      refine ⟨(δ : SG (D ⧸ U) (qAut α U hS)).left.out, ?_⟩
      rw [twin_iff α U hS, mk_twistedClassLift, mk_twistedClassLift, QuotientGroup.out_eq']
      exact hδ
    · rintro ⟨h, hh⟩
      rw [twin_iff α U hS, mk_twistedClassLift, mk_twistedClassLift] at hh
      refine ⟨⟨SemidirectProduct.inl (h : D ⧸ U), ⟨_, rfl⟩⟩, ?_⟩
      show _ = _
      rw [sGam_eq α U hS γ, sGam_eq α U hS γ', conj_iff]
      exact hh
  · intro γ
    unfold twistedCentralizerCard
    apply Nat.card_congr
    have key : ∀ e : D ⧸ U, (SemidirectProduct.inl e : SG (D ⧸ U) (qAut α U hS)) ∈ Subgroup.centralizer
        {sSig (D ⧸ U) (qAut α U hS) * (γ : SG (D ⧸ U) (qAut α U hS))} ↔
        e * qAut α U hS (γ : SG (D ⧸ U) (qAut α U hS)).left * (qAut α U hS e)⁻¹ = qAut α U hS (γ : SG (D ⧸ U) (qAut α U hS)).left := by
      intro e
      rw [Subgroup.mem_centralizer_singleton_iff, ← conj_iff, sGam_eq α U hS γ, eq_comm,
        mul_inv_eq_iff_eq_mul, SemidirectProduct.left_inl]
      constructor <;> intro h <;> simpa [mul_assoc] using h.symm
    have key2 : ∀ e : D ⧸ U, (∃ h' : D, (h' : D ⧸ U) = e ∧ (twistedClassLift α U hS γ)⁻¹ *
        (h' * twistedClassLift α U hS γ * (α h')⁻¹) ∈ U) ↔
        e * qAut α U hS (γ : SG (D ⧸ U) (qAut α U hS)).left * (qAut α U hS e)⁻¹ = qAut α U hS (γ : SG (D ⧸ U) (qAut α U hS)).left := by
      intro e
      constructor
      · rintro ⟨h', rfl, hh⟩
        rw [twin_iff α U hS, mk_twistedClassLift] at hh; exact hh
      · intro hh
        refine ⟨e.out, QuotientGroup.out_eq' e, ?_⟩
        rw [twin_iff α U hS, mk_twistedClassLift, QuotientGroup.out_eq']; exact hh
    exact
      { toFun := fun x => ⟨(x : SG (D ⧸ U) (qAut α U hS)).left, (key2 _).2 (by
            have hx := x.2.2
            rw [show (x : SG (D ⧸ U) (qAut α U hS)) = SemidirectProduct.inl (x : SG (D ⧸ U) (qAut α U hS)).left from
              sGam_eq α U hS ⟨x, x.2.1⟩] at hx
            exact (key _).1 hx)⟩
        invFun := fun h => ⟨SemidirectProduct.inl h.1, ⟨⟨h.1, rfl⟩, (key _).2 ((key2 _).1 h.2)⟩⟩
        left_inv := fun x => by
          apply Subtype.ext
          exact (sGam_eq α U hS ⟨x, x.2.1⟩).symm
        right_inv := fun h => by
          apply Subtype.ext
          simp }

end SemidirectIntRepresentation
end G
end PadicSections
