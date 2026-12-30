import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.FormHecke
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspidalBasics.FieldIsomorphismTransport
import Gln.Functoriality.SmallRank.ClassFieldTheory.HeckeCharacters.CMCharacters
set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace ArtinAllFieldsLemmas.KatzMeasureConjugateExistence
open NumberField IsDedekindDomain
open AutomorphicRepresentationsGL (IdeleGroup₃ Hecke cjI localIdeleEmbedding₂ ev upd plE completionTransportEquiv cpE rpE tau coE)
open AdelicSymplecticBasics (Pl Fv)

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] (σ : K ≃+* L)

theorem ideleTransport_localIdele (w : Pl L) (z : (Fv K (plE σ w))ˣ) :
    cjI σ (localIdeleEmbedding₂ (plE σ w) z) = localIdeleEmbedding₂ w (Units.mapEquiv (completionTransportEquiv σ w).toMulEquiv z) := by
  refine Prod.ext (Prod.ext rfl (funext fun _ => map_one _)) (Units.ext (AutomorphicRepresentationsGL.ext_ev fun u => ?_))
  show ev u (AutomorphicRepresentationsGL.afH σ (upd (plE σ w) 1 z.val)) = ev u (upd w 1 (completionTransportEquiv σ w z.val))
  rw [AutomorphicRepresentationsGL.ev_finiteAdeleTransport]
  by_cases h : u = w
  · subst h; rw [AutomorphicRepresentationsGL.ev_update_self, AutomorphicRepresentationsGL.ev_update_self]
  · rw [AutomorphicRepresentationsGL.ev_update_ne h, AutomorphicRepresentationsGL.ev_update_ne ((plE σ).injective.ne h)]; simp

def tp (η : Hecke K) : Hecke L :=
  ⟨η.χ.comp (AutomorphicRepresentationsGL.ideleConjHom σ.symm), η.cont.comp (AutomorphicRepresentationsGL.continuous_ideleConj σ.symm), fun a =>
    (congrArg η.χ (AutomorphicRepresentationsGL.ideleConj_principal σ.symm a)).trans (η.triv _)⟩

theorem transport_loc₂ (η : Hecke K) (w : Pl L) (z : (Fv K (plE σ w))ˣ) :
    (tp σ η).loc w (Units.mapEquiv (completionTransportEquiv σ w).toMulEquiv z) = η.loc (plE σ w) z := by
  rw [Hecke.loc_apply, Hecke.loc_apply]
  show η.χ (cjI σ.symm _) = _
  rw [← ideleTransport_localIdele, AutomorphicRepresentationsGL.ideleConj_symm_ideleConj]

theorem norm_units_mapEquiv_localEquiv (w : Pl L) (z : (Fv K (plE σ w))ˣ) :
    ‖(Units.mapEquiv (completionTransportEquiv σ w).toMulEquiv z).val‖ = ‖z.val‖ :=
  AutomorphicRepresentationsGL.norm_completionTransportEquiv w _

theorem transport_unramified_iff₂ (η : Hecke K) (w : Pl L) : (tp σ η).Unr w ↔ η.Unr (plE σ w) := by
  refine ⟨fun h u hu => ?_, fun h u hu => ?_⟩
  · rw [← transport_loc₂ σ η w u]; exact h _ ((norm_units_mapEquiv_localEquiv σ w u).trans hu)
  · obtain ⟨z, rfl⟩ := (Units.mapEquiv (completionTransportEquiv σ w).toMulEquiv).surjective u
    rw [transport_loc₂]; exact h _ ((norm_units_mapEquiv_localEquiv σ w z).symm.trans hu)

theorem residueCard_placeEquiv₂ (w : Pl L) : ((LocalCorrespondence.lf w).q : ℝ) = ((LocalCorrespondence.lf (plE σ w)).q : ℝ) := by
  have h := (AutomorphicRepresentationsGL.over_placeTransport σ w).residue_card_eq_of_over
  rw [SymplecticTransfer.residueCard_eq_card_quotient₂, SymplecticTransfer.residueCard_eq_card_quotient₂] at h
  exact h

theorem conjHom_eq {v : AutomorphicRepresentationsGL.CP L} {P Q : ℂ →+* ℂ} (hP : P = RingHom.id ℂ ∨ P = starRingEnd ℂ)
    (hQ : Q = RingHom.id ℂ ∨ Q = starRingEnd ℂ) (h : ∀ a, P (coE v a) = Q (coE v a)) : P = Q := by
  rcases hP with rfl | rfl <;> rcases hQ with rfl | rfl
  · rfl
  · exact absurd (RingHom.ext fun a => (h a).symm) (InfinitePlace.isComplex_iff.1 v.2)
  · exact absurd (RingHom.ext fun a => h a) (InfinitePlace.isComplex_iff.1 v.2)
  · rfl

theorem archimedeanComponentAt_ideleTransport (τ : L →+* ℂ) (x : IdeleGroup₃ L) :
    WeilDeligneTheory.R.archimedeanComponentAt (τ.comp (σ : K →+* L)) (cjI σ.symm x) = WeilDeligneTheory.R.archimedeanComponentAt τ x := by
  have hp : (InfinitePlace.mk (τ.comp (σ : K →+* L))).comap (σ.symm : L →+* K) = InfinitePlace.mk τ := by
    rw [InfinitePlace.comap_mk]
    exact congrArg _ (RingHom.ext fun a => congrArg τ (σ.apply_symm_apply a))
  have hr : (InfinitePlace.mk τ).IsReal ↔ (InfinitePlace.mk (τ.comp (σ : K →+* L))).IsReal := by
    rw [← hp, InfinitePlace.isReal_comap_iff]
  by_cases h : (InfinitePlace.mk τ).IsReal
  · unfold WeilDeligneTheory.R.archimedeanComponentAt
    rw [dif_pos h, dif_pos (hr.1 h)]
    have e : rpE σ.symm ⟨_, hr.1 h⟩ = ⟨_, h⟩ := Subtype.ext hp
    exact congrArg (fun i => Units.map _ (x.1.1 i)) e
  · have h' := mt hr.2 h
    have c := InfinitePlace.not_isReal_iff_isComplex.1 h
    have c' := InfinitePlace.not_isReal_iff_isComplex.1 h'
    have e : cpE σ.symm ⟨_, c'⟩ = ⟨_, c⟩ := Subtype.ext hp
    unfold WeilDeligneTheory.R.archimedeanComponentAt
    rw [dif_neg h, dif_neg h']
    refine Units.ext ?_
    classical
    let P : ℂ →+* ℂ :=
      if (InfinitePlace.mk (τ.comp (σ : K →+* L))).embedding = τ.comp (σ : K →+* L) then RingHom.id ℂ
      else starRingEnd ℂ
    let Q : ℂ →+* ℂ := if (InfinitePlace.mk τ).embedding = τ then RingHom.id ℂ else starRingEnd ℂ
    show P (tau σ.symm ⟨_, c'⟩ (x.1.2 (cpE σ.symm ⟨_, c'⟩)).val) = Q (x.1.2 ⟨_, c⟩).val
    rw [e]
    refine RingHom.congr_fun (f := P.comp (tau σ.symm ⟨_, c'⟩)) (conjHom_eq (v := ⟨_, c⟩) ?_ ?_ fun a => ?_) _
    · have hP : P = RingHom.id ℂ ∨ P = starRingEnd ℂ := by simp only [P]; split_ifs <;> simp
      rcases hP with hP | hP <;> rcases AutomorphicRepresentationsGL.tau_or σ.symm ⟨_, c'⟩ with ht | ht <;> rw [hP, ht]
      · exact .inl rfl
      · exact .inr rfl
      · exact .inr rfl
      · exact .inl (RingHom.ext fun z => Complex.conj_conj z)
    · simp only [Q]; split_ifs <;> simp
    · have emb : ∀ {F : Type} [Field F] [NumberField F] (ψ : F →+* ℂ) (b : F),
          (if (InfinitePlace.mk ψ).embedding = ψ then RingHom.id ℂ else starRingEnd ℂ)
            ((InfinitePlace.mk ψ).embedding b) = ψ b := by
        intro F _ _ ψ b
        split_ifs with g
        · exact RingHom.congr_fun g b
        · rcases InfinitePlace.embedding_mk_eq ψ with g' | g'
          · exact absurd g' g
          · rw [g']; exact Complex.conj_conj _
      have t := AutomorphicRepresentationsGL.complexEmbedding_transport σ.symm ⟨_, c'⟩ a
      rw [e] at t
      rw [RingHom.comp_apply, t]
      refine (emb (τ.comp (σ : K →+* L)) (σ.symm a)).trans ((congrArg τ (σ.apply_symm_apply a)).trans ?_)
      exact (emb τ a).symm

def embE : (L →+* ℂ) ≃ (K →+* ℂ) where
  toFun τ := τ.comp (σ : K →+* L)
  invFun ψ := ψ.comp (σ.symm : L →+* K)
  left_inv τ := RingHom.ext fun a => congrArg τ (σ.apply_symm_apply a)
  right_inv ψ := RingHom.ext fun a => congrArg ψ (σ.symm_apply_apply a)

theorem transport_algebraic {η : Hecke K} {k : (K →+* ℂ) → ℤ} (h : LocalCoefficients.Alg η (-k)) :
    LocalCoefficients.Alg (tp σ η) (-fun τ => k (τ.comp (σ : K →+* L))) := by
  intro x hx hpos
  refine (h (cjI σ.symm x) ?_ fun w => hpos _).trans ?_
  · show Units.map _ x.2 = 1
    rw [hx, map_one]
  refine (Fintype.prod_equiv (embE σ) _ _ fun τ => ?_).symm
  show WeilDeligneTheory.R.archimedeanComponentAt τ x ^ _ = WeilDeligneTheory.R.archimedeanComponentAt (τ.comp (σ : K →+* L)) (cjI σ.symm x) ^ _
  rw [archimedeanComponentAt_ideleTransport]
  rfl

end ArtinAllFieldsLemmas.KatzMeasureConjugateExistence
