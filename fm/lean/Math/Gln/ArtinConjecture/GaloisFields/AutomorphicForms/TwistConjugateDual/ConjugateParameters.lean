import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.TwistConjugateDual.FieldAutomorphism

set_option autoImplicit false
open NumberField IsDedekindDomain Filter Matrix WithZero
open scoped Classical Pointwise
noncomputable section
namespace ArtinGaloisProofs.F8B_tw
open AutomorphicRepresentationsGL (plE completionTransportEquiv)

variable {F : Type} [Field F] [NumberField F] {n : ℕ} (σ : F ≃+* F) (u : RamanujanSelberg.Pl F)

theorem valuation_completionTransport (x : (plE σ u).adicCompletion F) : Valued.v (completionTransportEquiv σ u x) = Valued.v x := by
  by_cases h : x = 0
  · subst h; simp
  have h0 : Valued.v x ≠ 0 := by simpa using h
  have h1 : Valued.v (completionTransportEquiv σ u x) ≠ 0 := by simpa using h
  have e := AutomorphicRepresentationsGL.norm_completionTransportEquiv (σ := σ) u x
  rw [SymplecticTransfer.norm_of_val _ (exp_log h0).symm, SymplecticTransfer.norm_of_val _ (exp_log h1).symm, (AutomorphicRepresentationsGL.over_placeTransport σ u).residue_card_eq_of_over] at e
  rw [← exp_log h0, ← exp_log h1, zpow_right_injective₀ (SymplecticTransfer.residueCard_pos₃ _) (SymplecticTransfer.one_lt_residueCard₇ _).ne' e]

def lT : GL (Fin n) ((plE σ u).adicCompletion F) →* GL (Fin n) (u.adicCompletion F) :=
  GeneralLinearGroup.map (completionTransportEquiv σ u).toRingHom

def localTransportInv : GL (Fin n) (u.adicCompletion F) →* GL (Fin n) ((plE σ u).adicCompletion F) :=
  GeneralLinearGroup.map (completionTransportEquiv σ u).symm.toRingHom

theorem localTransport_localTransportInv (g : GL (Fin n) (u.adicCompletion F)) : lT σ u (localTransportInv σ u g) = g :=
  Units.ext (Matrix.ext fun _ _ => (completionTransportEquiv σ u).apply_symm_apply _)

theorem localTransportInv_localTransport (g : GL (Fin n) ((plE σ u).adicCompletion F)) : localTransportInv σ u (lT σ u g) = g :=
  Units.ext (Matrix.ext fun _ _ => (completionTransportEquiv σ u).symm_apply_apply _)

theorem localTransport_mem_maximalCompact {g : GL (Fin n) ((plE σ u).adicCompletion F)} (h : g ∈ RamanujanSelberg.KO (plE σ u) n) : lT σ u g ∈ RamanujanSelberg.KO u n := by
  obtain ⟨k, rfl⟩ := h
  let f : (plE σ u).adicCompletionIntegers F →+* u.adicCompletionIntegers F :=
    ((completionTransportEquiv σ u).toRingHom.comp ((plE σ u).adicCompletionIntegers F).subtype).codRestrict
      (u.adicCompletionIntegers F) fun x => (valuation_completionTransport σ u _).le.trans x.2
  exact ⟨GeneralLinearGroup.map f k, rfl⟩

theorem localTransportInv_mem_maximalCompact {g : GL (Fin n) (u.adicCompletion F)} (h : g ∈ RamanujanSelberg.KO u n) : localTransportInv σ u g ∈ RamanujanSelberg.KO (plE σ u) n := by
  obtain ⟨k, rfl⟩ := h
  let f : u.adicCompletionIntegers F →+* (plE σ u).adicCompletionIntegers F :=
    ((completionTransportEquiv σ u).symm.toRingHom.comp (u.adicCompletionIntegers F).subtype).codRestrict
      ((plE σ u).adicCompletionIntegers F) fun x => by
        have := valuation_completionTransport σ u ((completionTransportEquiv σ u).symm x.1)
        rw [RingEquiv.apply_symm_apply] at this
        exact this.symm.le.trans x.2
  exact ⟨GeneralLinearGroup.map f k, rfl⟩

def lQ : GL (Fin n) ((plE σ u).adicCompletion F) ⧸ RamanujanSelberg.KO (plE σ u) n → GL (Fin n) (u.adicCompletion F) ⧸ RamanujanSelberg.KO u n :=
  Quotient.map' (lT σ u) fun a b h => by
    rw [QuotientGroup.leftRel_apply] at h ⊢
    rw [← map_inv, ← map_mul]
    exact localTransport_mem_maximalCompact σ u h

theorem localCosetTransport_mk (g : GL (Fin n) ((plE σ u).adicCompletion F)) : lQ σ u g = (lT σ u g : _ ⧸ RamanujanSelberg.KO u n) := rfl

theorem localCosetTransport_injective : Function.Injective (lQ (n := n) σ u) := fun x y => by
  induction x using QuotientGroup.induction_on with
  | H a =>
  induction y using QuotientGroup.induction_on with
  | H b =>
    intro e
    rw [localCosetTransport_mk, localCosetTransport_mk, QuotientGroup.eq] at e
    have := localTransportInv_mem_maximalCompact σ u e
    rw [map_mul, map_inv, localTransportInv_localTransport, localTransportInv_localTransport] at this
    exact QuotientGroup.eq.2 this

def cjM : RamanujanSelberg.G F n →* RamanujanSelberg.G F n := (cjT σ).toMulEquiv.toMonoidHom

theorem conjugateMap_localEmbedding (g : GL (Fin n) ((plE σ u).adicCompletion F)) :
    cjM σ (RamanujanSelberg.finitePlaceEmbedding (plE σ u) g) = RamanujanSelberg.finitePlaceEmbedding u (lT σ u g) := conjGL_localEmbedding σ u g

theorem hecke_conjugate {ψ : RamanujanSelberg.G F n → ℂ} (hK : ∀ k ∈ RamanujanSelberg.KO u n, ∀ g, ψ (g * RamanujanSelberg.finitePlaceEmbedding u k) = ψ g)
    (t : GL (Fin n) ((plE σ u).adicCompletion F)) (g : RamanujanSelberg.G F n) :
    RamanujanSelberg.hecke (plE σ u) t (mv (cjM σ) 1 ψ) g = RamanujanSelberg.hecke u (lT σ u t) ψ (cjM σ g) := by
  refine finsum_mem_eq_of_bijOn (lQ σ u) ⟨?_, (localCosetTransport_injective σ u).injOn, ?_⟩ fun x _ => ?_
  · rintro _ ⟨k, rfl⟩
    refine ⟨⟨lT σ u k.1, localTransport_mem_maximalCompact σ u k.2⟩, ?_⟩
    show _ = lQ σ u ((k.1 * t : GL (Fin n) _) : _ ⧸ RamanujanSelberg.KO (plE σ u) n)
    rw [localCosetTransport_mk, map_mul]
    rfl
  · rintro _ ⟨k, rfl⟩
    refine ⟨((localTransportInv σ u k.1 * t : GL (Fin n) _) : _ ⧸ RamanujanSelberg.KO (plE σ u) n), ⟨⟨_, localTransportInv_mem_maximalCompact σ u k.2⟩, rfl⟩, ?_⟩
    rw [localCosetTransport_mk, map_mul, localTransport_localTransportInv]
    rfl
  · rw [mv_apply, MonoidHom.one_apply, mul_one, map_mul, conjugateMap_localEmbedding]
    obtain ⟨k, hk⟩ := QuotientGroup.mk_out_eq_mul (RamanujanSelberg.KO u n) (lT σ u x.out)
    have e : lQ σ u x = (lT σ u x.out : _ ⧸ RamanujanSelberg.KO u n) := by rw [← localCosetTransport_mk, QuotientGroup.out_eq']
    rw [e, hk, map_mul, ← mul_assoc, hK _ k.2]

theorem satake_conjugate {ψ : RamanujanSelberg.G F n → ℂ} {a : Multiset ℂ} (h : RamanujanSelberg.Sat u ψ a) : RamanujanSelberg.Sat (plE σ u) (mv (cjM σ) 1 ψ) a := by
  obtain ⟨hc, hK, hT⟩ := h
  refine ⟨hc, fun k hk g => ?_, fun ϖ hϖ i hi g => ?_⟩
  · simp only [mv_apply, MonoidHom.one_apply, mul_one, map_mul, conjugateMap_localEmbedding, hK _ (localTransport_mem_maximalCompact σ u hk)]
  · let ϖ' : (u.adicCompletion F)ˣ := Units.map (completionTransportEquiv σ u).toRingHom.toMonoidHom ϖ
    have e : lT σ u (RamanujanSelberg.blockScalarDiagonal (n := n) i ϖ) = RamanujanSelberg.blockScalarDiagonal i ϖ' := Units.ext (Matrix.ext fun a b => by
      show completionTransportEquiv σ u (Matrix.diagonal _ a b) = Matrix.diagonal _ a b
      by_cases hab : a = b
      · subst hab
        simp only [Matrix.diagonal_apply_eq]
        split_ifs
        · rfl
        · exact map_one _
      · simp [Matrix.diagonal_apply_ne _ hab])
    rw [hecke_conjugate σ u hK, e, hT ϖ' ((valuation_completionTransport σ u _).trans hϖ) i hi, mv_apply, MonoidHom.one_apply, mul_one]
    rw [show RamanujanSelberg.q u = RamanujanSelberg.q (plE σ u) from (AutomorphicRepresentationsGL.over_placeTransport σ u).residue_card_eq_of_over]

theorem conjugateMap_surjective : Function.Surjective (cjM (n := n) σ) := (cjT σ).surjective

theorem good_conjugateMap : Good (n := n) (cjM σ) 1 (plE σ) fun _ a => a :=
  ⟨fun ψ h => by
    rw [show mv (cjM σ) 1 ψ = fun g => ψ (cjT σ g) from funext fun g => mul_one _]
    exact isCuspForm_comp_conjGL σ h,
   fun ψ => Eventually.of_forall fun w a ha => satake_conjugate σ w ha, conjugateMap_surjective σ, fun _ => one_ne_zero⟩

end ArtinGaloisProofs.F8B_tw
