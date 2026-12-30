import Gln.ArtinConjecture.AllFieldsProofs.Statements.KatzMeasureConstruction.LatticeVolumeUnit
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.ResidueDiscCovers.StandardCover.Completions
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.ClassNumber.Different

set_option autoImplicit false

noncomputable section
open NumberField IsDedekindDomain Filter Topology Function
open ArtinSoluble.Z.K (Induces)
open ArtinSoluble.C.Rec (Emb)
open ArtinSoluble.C.Rec.LF
open ArtinSoluble.C.Zeta.TateFactorsClassNumber.Lat (IsCompl)

namespace ArtinAllFieldsLemmas.CompletionEmbeddings

variable {p : ℕ} [Fact p.Prime] {ι : ℂ →+* ℂ_[p]} {k : Type} [Field k] [NumberField k] {w : ArtinAllFieldsProofs.Z.FinitePlaceType k}

theorem completionEmbedding_eq_of_continuous {σ : k →+* ℂ} (e : w.adicCompletion k →+* ℂ_[p]) (c : Continuous e)
    (he : ∀ x : k, e (algebraMap k _ x) = ι (σ x)) (x : w.adicCompletion k) : ArtinAllFieldsProofs.Z.X.completionEmbedding₃ ι σ w x = e x := by
  have : ((𝓝 x).comap (algebraMap k (w.adicCompletion k))).NeBot :=
    comap_neBot fun _ => (w.denseRange_algebraMap k).mem_nhds
  exact Tendsto.limUnder_eq (((c.tendsto x).comp tendsto_comap).congr he)

theorem exists_algHom {L : Type} [NormedField L] [NormedAlgebra ℚ_[p] L] [FiniteDimensional ℚ_[p] L] (τ : Emb p L) :
    ∃ τ' : L →ₐ[ℚ_[p]] PadicAlgCl p, ∀ x, algebraMap (PadicAlgCl p) ℂ_[p] (τ' x) = τ x := by
  let i := IsScalarTower.toAlgHom ℚ_[p] (PadicAlgCl p) ℂ_[p]
  have inj : Injective fun t : L →ₐ[ℚ_[p]] PadicAlgCl p => i.comp t := fun a b h =>
    AlgHom.ext fun x => (algebraMap (PadicAlgCl p) ℂ_[p]).injective (DFunLike.congr_fun h x)
  obtain ⟨t, rfl⟩ := ((Fintype.bijective_iff_injective_and_card _).2 ⟨inj, by rw [AlgHom.card, card_emb]⟩).2 τ
  exact ⟨t, fun _ => rfl⟩

theorem exists_completion_in_algebraicClosure (jc : ℂ ≃+* PadicAlgCl p) (hι : ι = (algebraMap (PadicAlgCl p) ℂ_[p]).comp jc.toRingHom)
    {σ : k →+* ℂ} (h : Induces ι σ w) :
    ∃ (L : IntermediateField ℚ_[p] (PadicAlgCl p)) (_ : FiniteDimensional ℚ_[p] L) (j : w.adicCompletion k ≃+* L)
      (s : Emb p L → k →+* ℂ), Continuous j ∧ (∀ x y, ‖j x‖ ≤ ‖j y‖ ↔ Valued.v x ≤ Valued.v y) ∧
      Injective s ∧ (∀ t, Induces ι t w ↔ ∃ τ, s τ = t) ∧ (∀ τ x, ArtinAllFieldsProofs.Z.X.completionEmbedding₃ ι (s τ) w x = τ (j x)) ∧
      IsCompl p w (j.toRingHom.comp (algebraMap k (w.adicCompletion k))) := by
  obtain ⟨e, c, he, le, -⟩ := ArtinSoluble.Z.K.Ad.padicEmb_spec h
  obtain ⟨L, _, j, τ₀, hj⟩ := ArtinSoluble.Z.K.ResidueDiscCover.StandardCover.AdeleSplitting.exists_inter e (ArtinSoluble.Z.K.ResidueDiscCover.StandardCover.AdeleSplitting.isClosed_range e c le)
    (jc.toRingHom.comp σ) fun x =>
      map_mem_closure c (w.denseRange_algebraMap k x) (by rintro _ ⟨a, rfl⟩; exact ⟨a, by rw [he, hι]; rfl⟩)
  have cj : Continuous j := (ArtinSoluble.C.Zeta.Flip.LubinTateCoverComparison.Fld.closedEmb τ₀).continuous_iff.2 (c.congr fun x => (hj x).symm)
  have nj (x) : ‖j x‖ = ‖e x‖ := by rw [← hj, norm_emb]
  have lj (x y) : ‖j x‖ ≤ ‖j y‖ ↔ Valued.v x ≤ Valued.v y := by rw [nj, nj, le]
  have dense : DenseRange (j.toRingHom.comp (algebraMap k (w.adicCompletion k))) :=
    j.surjective.denseRange.comp (w.denseRange_algebraMap k) cj
  have ex (τ : Emb p L) : ∃ s : k →+* ℂ, ∀ a, ι (s a) = τ (j (algebraMap k _ a)) :=
    (((Fintype.bijective_iff_injective_and_card fun s : k →+* ℂ => ι.comp s).2
      ⟨fun _ _ => (RingHom.cancel_left ι.injective).1, by rw [Embeddings.card, Embeddings.card]⟩).2
      (τ.toRingHom.comp (j.toRingHom.comp (algebraMap k _)))).imp fun _ => RingHom.congr_fun
  choose s hs using ex
  have onto (t : k →+* ℂ) (ht : Induces ι t w) : ∃ τ, s τ = t := by
    obtain ⟨e', -, he', le', -⟩ := ArtinSoluble.Z.K.Ad.padicEmb_spec ht
    obtain ⟨τ, q⟩ := ArtinSoluble.Z.K.ResidueDiscCover.StandardCover.AdeleSplitting.exists_emb (e'.comp j.symm.toRingHom)
      (j.surjective.forall₂.2 fun x y => by rw [lj, ← le']; simp)
    exact ⟨τ, RingHom.ext fun a => ι.injective (by rw [hs, q, ← he']; simp)⟩
  have cτ (τ : Emb p L) : Continuous τ := (ArtinSoluble.C.Zeta.Flip.LubinTateCoverComparison.Fld.closedEmb τ).continuous
  refine ⟨L, inferInstance, j, s, cj, lj, fun a b q => ?_, fun t => ⟨onto t, ?_⟩, fun τ x => ?_, dense,
    fun x y => ?_, fun t => ?_⟩
  · exact DFunLike.ext' (dense.equalizer (cτ a) (cτ b) (funext fun x => (hs a x).symm.trans (q ▸ hs b x)))
  · rintro ⟨τ, rfl⟩ a; rw [hs, norm_emb, nj, he]; exact h a
  · exact completionEmbedding_eq_of_continuous (τ.toRingHom.comp j.toRingHom) ((cτ τ).comp cj) (fun a => (hs τ a).symm) x
  · show ‖j (algebraMap k _ x)‖ ≤ ‖j (algebraMap k _ y)‖ ↔ _
    rw [lj, ArtinSoluble.Z.K.Ad.v_alg, ArtinSoluble.Z.K.Ad.v_alg]
  · have key (x : k) : ι ((jc.symm.toRingHom.comp t.toRingHom) x) = algebraMap (PadicAlgCl p) ℂ_[p] (t x) := by
      rw [hι]; simp
    obtain ⟨v, hv, -⟩ := ArtinSoluble.Z.K.Ad.existsUnique_induces ι (jc.symm.toRingHom.comp t.toRingHom)
    rcases eq_or_ne v w with rfl | ne
    · obtain ⟨τ, hτ⟩ := onto _ hv
      obtain ⟨τ', hτ'⟩ := exists_algHom τ
      refine .inl ⟨τ', fun x => (algebraMap (PadicAlgCl p) ℂ_[p]).injective ?_⟩
      rw [hτ', ← key x, ← hτ, hs]; rfl
    · refine .inr ⟨v, ne, fun x hx => ?_⟩
      have := (ArtinSoluble.Z.K.Ad.norm_le_one hv x).2 hx
      rwa [key, ← PadicComplex.coe_eq, PadicComplex.norm_extends] at this

theorem induces_mem_phi {E : Type} [Field E] [NumberField E] {ιE : E →+* ℂ} (hs : ArtinAllFieldsProofs.Z.Std ι E ιE) [Algebra E k]
    (hw : w ∈ ArtinAllFieldsProofs.Z.P ι E ιE k) {σ : k →+* ℂ} (hσ : Induces ι σ w) : σ ∈ ArtinAllFieldsProofs.Z.Φ E ιE k := by
  obtain ⟨σ₀, h₀, i₀⟩ := hw
  simp only [ArtinAllFieldsProofs.Z.Φ, Finset.mem_filter, Finset.mem_univ, true_and] at h₀ ⊢
  classical
  by_contra ne
  have hne : ComplexEmbedding.conjugate ιE ≠ ιE := fun q => by
    have := hs.imag
    exact InfinitePlace.not_isReal_iff_isComplex.2 (IsTotallyComplex.isComplex (InfinitePlace.mk ιE))
      (InfinitePlace.isReal_mk_iff.2 (ComplexEmbedding.isReal_iff.2 q))
  have two : σ.comp (algebraMap E k) = ComplexEmbedding.conjugate ιE := by
    by_contra q
    have h3 : ({ιE, ComplexEmbedding.conjugate ιE, σ.comp (algebraMap E k)} : Finset (E →+* ℂ)).card = 3 :=
      Finset.card_eq_three.2 ⟨_, _, _, Ne.symm hne, Ne.symm ne, Ne.symm q, rfl⟩
    have := Finset.card_le_univ ({ιE, ComplexEmbedding.conjugate ιE, σ.comp (algebraMap E k)} : Finset (E →+* ℂ))
    rw [h3, Embeddings.card, hs.quad] at this
    omega
  obtain ⟨x, h1, h2⟩ := hs.split
  have m : algebraMap (𝓞 E) (𝓞 k) x ∈ w.asIdeal := (i₀ _).2 (by rw [← h₀] at h1; exact h1)
  have := (hσ _).1 m
  rw [← two] at h2
  exact h2.not_gt this

end ArtinAllFieldsLemmas.CompletionEmbeddings
