import Gln.ArtinConjecture.GaloisFields.Statements.AutomorphicHypotheses.MultiplicityOneBaseChange
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.InfinitesimalCharacter.Main
import Gln.ArtinConjecture.GaloisFields.RealGroups.ArchimedeanParameter.Existence
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.SpanOfForm.CuspidalRepresentation
set_option autoImplicit false
open NumberField Filter
open scoped Classical
set_option linter.all false
noncomputable section
namespace ArtinGaloisProofs.F8B_inf

def ng (P : Multiset (ℤ × ℂ)) : Multiset (ℤ × ℂ) := P.map fun x => (-x.1, x.2)

theorem conjParameter_conjParameter₃ (P : Multiset (ℤ × ℂ)) : ng (ng P) = P := by
  simp [ng, Multiset.map_map]

theorem pExponents_conjParameter (P : Multiset (ℤ × ℂ)) : AutomorphicRepresentationsGL.pz (ng P) = AutomorphicRepresentationsGL.antiholomorphicExponents P := by
  simp only [AutomorphicRepresentationsGL.pz, AutomorphicRepresentationsGL.antiholomorphicExponents, ng, Multiset.map_map, Function.comp_def]
  refine Multiset.map_congr rfl fun x _ => ?_
  push_cast
  ring

theorem qExponents_conjParameter (P : Multiset (ℤ × ℂ)) : AutomorphicRepresentationsGL.antiholomorphicExponents (ng P) = AutomorphicRepresentationsGL.pz P := by
  rw [← conjParameter_conjParameter₃ P, pExponents_conjParameter, conjParameter_conjParameter₃]

variable {k : Type} [Field k] [NumberField k]

def pE (Q : ∀ w : InfinitePlace k, w.IsComplex → Multiset (ℤ × ℂ)) (e : k →+* ℂ) : Multiset (ℤ × ℂ) :=
  if hc : (InfinitePlace.mk e).IsComplex then
    (if e = (InfinitePlace.mk e).embedding then Q _ hc else ng (Q _ hc)) else 0

theorem emb_or {e : k →+* ℂ} {w : InfinitePlace k} (hm : InfinitePlace.mk e = w) :
    e = w.embedding ∨ e = ComplexEmbedding.conjugate w.embedding := by
  subst hm
  rcases InfinitePlace.mk_eq_iff.1 (InfinitePlace.mk_embedding (InfinitePlace.mk e)) with h | h
  · exact Or.inl h.symm
  · exact Or.inr h.symm

theorem conj_ne {w : InfinitePlace k} (hw : w.IsComplex) :
    ComplexEmbedding.conjugate w.embedding ≠ w.embedding := fun he =>
  InfinitePlace.not_isReal_iff_isComplex.2 hw (InfinitePlace.isReal_iff.2 he)

theorem mk_conj (e : k →+* ℂ) : InfinitePlace.mk (ComplexEmbedding.conjugate e) = InfinitePlace.mk e :=
  InfinitePlace.mk_conjugate_eq e

theorem pE_eq_of_eq_embedding (Q : ∀ w : InfinitePlace k, w.IsComplex → Multiset (ℤ × ℂ)) {e : k →+* ℂ} {w : InfinitePlace k}
    (hm : InfinitePlace.mk e = w) (hw : w.IsComplex) (h : e = w.embedding) : pE Q e = Q w hw := by
  subst hm
  unfold pE
  rw [dif_pos hw, if_pos h]

theorem pE_eq_ng_of_ne_embedding (Q : ∀ w : InfinitePlace k, w.IsComplex → Multiset (ℤ × ℂ)) {e : k →+* ℂ} {w : InfinitePlace k}
    (hm : InfinitePlace.mk e = w) (hw : w.IsComplex) (h : e ≠ w.embedding) : pE Q e = ng (Q w hw) := by
  subst hm
  unfold pE
  rw [dif_pos hw, if_neg h]

theorem parameterAtEmbedding_embedding (Q : ∀ w : InfinitePlace k, w.IsComplex → Multiset (ℤ × ℂ)) {w : InfinitePlace k}
    (hw : w.IsComplex) : pE Q w.embedding = Q w hw :=
  pE_eq_of_eq_embedding Q (InfinitePlace.mk_embedding w) hw rfl

theorem parameterAtEmbedding_conjugate (Q : ∀ w : InfinitePlace k, w.IsComplex → Multiset (ℤ × ℂ)) {w : InfinitePlace k}
    (hw : w.IsComplex) : pE Q (ComplexEmbedding.conjugate w.embedding) = ng (Q w hw) :=
  pE_eq_ng_of_ne_embedding Q (by rw [mk_conj, InfinitePlace.mk_embedding]) hw (conj_ne hw)

theorem embeddingParameter_iff₂ {K : DworkFamily.St.Fld} [NumberField K] {n : ℕ} {φ : RamanujanSelberg.G K n → ℂ}
    (Q : ∀ w : InfinitePlace K, w.IsComplex → Multiset (ℤ × ℂ))
    (hQ : ∀ w hw P, ArtinGalois.Aut.HasComplexLocalParameter w hw φ P ↔ P = Q w hw) (e : K →+* ℂ)
    (he : (InfinitePlace.mk e).IsComplex) (P : Multiset (ℤ × ℂ)) :
    ArtinGalois.Fam.HasEmbeddingParameter e φ P ↔ P = pE Q e := by
  unfold ArtinGalois.Fam.HasEmbeddingParameter
  constructor
  · intro H
    rcases emb_or (rfl : InfinitePlace.mk e = _) with h | h
    · rw [(hQ _ he P).1 ((H _ he).1 h)]
      exact (pE_eq_of_eq_embedding Q rfl he h).symm
    · have h' : e ≠ (InfinitePlace.mk e).embedding := fun c => conj_ne he (h.symm.trans c)
      have := (hQ _ he _).1 ((H _ he).2 h)
      change ng P = _ at this
      rw [← conjParameter_conjParameter₃ P, this]
      exact (pE_eq_ng_of_ne_embedding Q rfl he h').symm
  · intro hP w hw
    refine ⟨fun h => ?_, fun h => ?_⟩
    · subst h
      rw [parameterAtEmbedding_embedding Q hw] at hP
      exact (hQ w hw P).2 hP
    · subst h
      rw [parameterAtEmbedding_conjugate Q hw] at hP
      subst hP
      change ArtinGalois.Aut.HasComplexLocalParameter w hw φ (ng (ng (Q w hw)))
      rw [conjParameter_conjParameter₃]
      exact (hQ w hw _).2 rfl

theorem eq_of {X Y : Multiset (ℤ × ℂ)} (hX : ∀ x ∈ X, |x.2.re| < 1 / 2) (hY : ∀ x ∈ Y, |x.2.re| < 1 / 2)
    (h1 : AutomorphicRepresentationsGL.pz X = AutomorphicRepresentationsGL.pz Y) (h2 : AutomorphicRepresentationsGL.antiholomorphicExponents X = AutomorphicRepresentationsGL.antiholomorphicExponents Y) : X = Y :=
  CyclicBaseChange.C.pQ.1 X Y (fun x hx => (Multiset.mem_add.1 hx).elim (hX x) (hY x)) h1 h2

variable {n : ℕ}

def qC (π : AutomorphicRepresentationsGL.Cusp k (Fin n)) : ∀ w : InfinitePlace k, w.IsComplex → Multiset (ℤ × ℂ) :=
  fun w hw => π.parC ⟨w, hw⟩

theorem infChar_parameterAtEmbedding (π : AutomorphicRepresentationsGL.Cusp k (Fin n)) (e : k →+* ℂ) (he : (InfinitePlace.mk e).IsComplex) :
    AutomorphicRepresentationsGL.pz (pE (qC π) e) = π.inf e ∧ AutomorphicRepresentationsGL.antiholomorphicExponents (pE (qC π) e) = π.inf (ComplexEmbedding.conjugate e) := by
  obtain ⟨w, hm⟩ : ∃ w, InfinitePlace.mk e = w := ⟨_, rfl⟩
  have hw : w.IsComplex := hm ▸ he
  have hmc : InfinitePlace.mk (ComplexEmbedding.conjugate e) = w := (mk_conj e).trans hm
  rcases emb_or hm with h | h
  · have h' : ComplexEmbedding.conjugate e ≠ w.embedding := fun c => conj_ne hw (h ▸ c)
    rw [ArtinGaloisProofs.StepInfinitesimalCharacter.inf_emb π w hw e hm h, ArtinGaloisProofs.StepInfinitesimalCharacter.inf_conj π w hw _ hmc h', pE_eq_of_eq_embedding (qC π) hm hw h]
    exact ⟨rfl, rfl⟩
  · have h' : e ≠ w.embedding := fun c => conj_ne hw (h.symm.trans c)
    have h2 : ComplexEmbedding.conjugate e = w.embedding := by
      rw [h]; exact ComplexEmbedding.involutive_conjugate (K := k) w.embedding
    rw [ArtinGaloisProofs.StepInfinitesimalCharacter.inf_conj π w hw e hm h', ArtinGaloisProofs.StepInfinitesimalCharacter.inf_emb π w hw _ hmc h2, pE_eq_ng_of_ne_embedding (qC π) hm hw h',
      pExponents_conjParameter, qExponents_conjParameter]
    exact ⟨rfl, rfl⟩

theorem abs_re_lt_half_of_mem_pE (hn : 0 < n) (π : AutomorphicRepresentationsGL.Cusp k (Fin n)) (hu : π.Unitary) (e : k →+* ℂ) :
    ∀ x ∈ pE (qC π) e, |x.2.re| < 1 / 2 := by
  have B : ∀ w hw, ∀ x ∈ qC π w hw, |x.2.re| < 1 / 2 := fun w hw x hx =>
    (RankinSelbergTheory.Main.ms k n π hn hu).2 ⟨w, hw⟩ _ ((LocalHarmonicAnalysis.parC_jC_iff_eq _ _ _).2 rfl) x hx
  intro x hx
  unfold pE at hx
  split_ifs at hx with h1 h2
  · exact B _ h1 x hx
  · obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.1 hx
    exact B _ h1 y hy
  · simp at hx

theorem core (hn : 0 < n) (φ : RamanujanSelberg.G k n → ℂ) (hc : RamanujanSelberg.IsCuspForm φ) (hs : ArtinGalois.Aut.Sph φ) :
    ∃ π : AutomorphicRepresentationsGL.Cusp k (Fin n), π.Unitary ∧ (∀ w hw P, ArtinGalois.Aut.HasComplexLocalParameter w hw φ P ↔ P = qC π w hw) ∧
      (∀ τ l, RamanujanSelberg.HasInfinitesimalCharacter τ φ l → π.inf τ = l) ∧ ∃ χ : RamanujanSelberg.G k n → ℂ, RamanujanSelberg.IsCuspForm χ ∧ ArtinGalois.Aut.Sph χ ∧
        (∀ᶠ v in cofinite, ∀ a, RamanujanSelberg.Sat v φ a ↔ RamanujanSelberg.Sat v χ a) ∧ ∀ τ, RamanujanSelberg.HasInfinitesimalCharacter τ χ (π.inf τ) := by
  obtain ⟨e, hE⟩ := RamanujanSelberg.exists_adelicModelComparison k n
  obtain ⟨π, hu, hl⟩ := RamanujanSelberg.down k ⟨n, hn, φ, hc⟩
  obtain ⟨ψ, hψ, h0, -⟩ := RamanujanSelberg.upV k n π
  obtain ⟨hcχ, hsχ, hr⟩ := (ArtinGalois.AutomorphyLiftingGlobalData.toCusp_holds k n e hn hE).2 π hu ψ hψ h0
  have hev : ∀ᶠ v in cofinite, ∀ c, RamanujanSelberg.Sat v φ c ↔ RamanujanSelberg.Sat v (fun g => ψ (e g)) c :=
    (hs.and hsχ).mono fun v ⟨⟨a, ha⟩, ⟨a', ha'⟩⟩ => ArtinGaloisProofs.StepInfinitesimalCharacter.sat_iff e hE hl hψ h0 v ha ha'
  have hsp : ArtinGalois.Aut.SatakeSpan (fun g => ψ (e g)) = ArtinGalois.Aut.SatakeSpan φ := (ArtinGaloisProofs.StepInfinitesimalCharacter.sp_eq hs hsχ hev).symm
  have hR : ArtinGalois.AutomorphyLiftingGlobalData.Rel e φ π := by
    unfold ArtinGalois.AutomorphyLiftingGlobalData.Rel at hr ⊢
    rw [hsp] at hr
    exact hr
  refine ⟨π, hu, fun w hw P => ⟨fun h => ArtinGaloisProofs.StepInfinitesimalCharacter.eq_parC_of_parC e hE hR.1 w hw P h, ?_⟩,
    fun τ l h => hl.2 τ l h, _, hcχ, hsχ, hev,
    fun τ => (RamanujanSelberg.infE RamanujanSelberg.isoB k n e ψ τ _ hE).2 (RamanujanSelberg.fin_inf k n π ψ hψ τ)⟩
  rintro rfl
  exact ArtinGaloisProofs.StepInfinitesimalCharacter.parC_form_of_representation e hE hR.2 w hw

theorem complexParameter_rank_zero_iff (φ : RamanujanSelberg.G k 0 → ℂ) (hc : RamanujanSelberg.IsCuspForm φ) (hs : ArtinGalois.Aut.Sph φ) (w : InfinitePlace k)
    (hw : w.IsComplex) (P : Multiset (ℤ × ℂ)) : ArtinGalois.Aut.HasComplexLocalParameter w hw φ P ↔ P = (fun _ _ => 0 : ∀ w : InfinitePlace k, w.IsComplex → Multiset (ℤ × ℂ)) w hw := by
  constructor
  · exact ArtinGaloisProofs.InfinitesimalCharacterParameters.complexParameter_eq_zero_rank_zero w hw φ P
  · rintro rfl
    obtain ⟨Q, hQ⟩ := ArtinGaloisProofs.ArchimedeanParameterExistence.exists_complexParameter_rank_zero hc hs w hw
    rwa [ArtinGaloisProofs.InfinitesimalCharacterParameters.complexParameter_eq_zero_rank_zero w hw φ Q hQ] at hQ

theorem parameterAtEmbedding_zero (e : k →+* ℂ) : pE (fun _ _ => 0 : ∀ w : InfinitePlace k, w.IsComplex → Multiset (ℤ × ℂ)) e = 0 := by
  unfold pE
  split_ifs <;> simp [ng]

end ArtinGaloisProofs.F8B_inf
