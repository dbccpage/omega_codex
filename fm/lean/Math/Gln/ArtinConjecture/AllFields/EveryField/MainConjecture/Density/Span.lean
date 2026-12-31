import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Density.Dictionary
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Density.SpanOrder
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Removal
noncomputable section
open scoped Matrix
namespace ArtinAllFields.EF.MC.ParallelDensity
open ArtinSoluble ArtinSoluble.CA IsLocalRing Filter
open Gal (Mat triangularAlgebraMul opow orderPolyShift toMat tri)
variable {p n : ℕ} [Fact p.Prime] {D : Setting p} {S : D.K.Lev} {M : Mark D S} {O R : Type} [CommRing O] [IsScal p O] [CommRing R] [IsCNL R] [Algebra ℤ_[p] R]
  {A : D.Cls} {X : Set (RankInduction₂.WildPrime D.K)} {𝔭 : Ideal (LocalAtP.PlainUniversalRing O D Empty n)} {P : LocalAtP.Pl D Empty n R} {Z : Rep p n R} {Y : ParallelSolutionData M n R}
open RankInduction₂ LocalAtP

theorem Hyp.stout (h : Hyp S A X 𝔭 P Z) : ∃ u ≠ (0 : R), ∀ (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [IsCNL O] [CharZero O] [Algebra ℤ_[p] O]
    [Module.Finite ℤ_[p] O] (z : R →ₐ[ℤ_[p]] O) [IsLocalHom z], z u ≠ 0 → Stout D (Z.map z) := by
  obtain ⟨_, -, _, -, -, t0⟩ := h.ring
  have := h.isBase.prime
  obtain ⟨ι, -, e⟩ := h.emb
  let κ := FractionRing (PlainUniversalRing O D Empty n ⧸ 𝔭)
  let π := (algebraMap (_ ⧸ 𝔭) κ).comp (Ideal.Quotient.factor h.locus.le)
  let f := π.comp (Ideal.Quotient.mk _)
  have f0 (a) : f a = 0 ↔ a ∈ 𝔭 := (IsFractionRing.to_map_eq_zero_iff (K := κ) (x := Ideal.Quotient.mk 𝔭 a)).trans Ideal.Quotient.eq_zero_iff_mem
  have er (g) : (Z.x g).map (π.comp ι) = ((uP O D Empty n).r g).map f := h.x ▸ congrArg (fun Q => (Q.r g).map π) e
  obtain ⟨v, hv⟩ : ∃ v : D.K.Prime, v.place ∈ A.set := let ⟨w, m, _⟩ := A.dense 1 (one_mem _) D.F ∅ Set.finite_empty
    ⟨D.K.prime w, D.K.mover_smul w ▸ A.stable _ (D.K_le_F (D.K.mover_mem w)) w m⟩
  obtain ⟨w, ne⟩ := CommutatorSpan₂.exists_pows h.isRep (π.comp ι)
    (funext fun j => h.t ▸ (congrArg (fun Q => π (Q.t j)) e).trans ((f0 _).2 (h.isBase.level.choose_spec (Ideal.mem_sup_left (Ideal.mem_sup_right (Ideal.subset_span (.zero j trivial)))))))
    (fun y => by
      obtain ⟨u, nu, sp⟩ := h.isBase.spans
      set U := Submodule.span κ (.range fun g : D.K.G => (Z.x g).map (π.comp ι))
      let m : Mat n (PlainUniversalRing O D Empty n) →ₛₗ[f] Mat n κ := ⟨⟨(·.map f), fun _ _ => Matrix.ext fun _ _ => f.map_add _ _⟩, fun _ _ => Matrix.ext fun _ _ => f.map_mul _ _⟩
      have all (y) : m y ∈ U := by
        rw [← U.smul_mem_iff (mt (f0 u).1 nu), ← m.map_smulₛₗ]
        refine sup_le (c := U.comap m) (Submodule.span_le.2 ?_) (Submodule.smul_le.2 fun r k y _ => ?_) (sp y trivial)
        · rintro _ ⟨g, rfl⟩; exact Submodule.subset_span ⟨⟨g, D.Γ_le_K g.2⟩, er g⟩
        · rw [Submodule.mem_comap, m.map_smulₛₗ, (f0 r).2 k, zero_smul]; exact zero_mem _
      exact Matrix.induction_on y (fun _ _ => add_mem) fun i k c => by simpa [m] using U.smul_mem c (all (.single i k 1)))
    (Gal.frob v) fun m m0 i k q => by
      have d (i) : π.comp ι (Z.x (Gal.frob v) i i) = (atP 𝔭).r (Gal.frob v) i i := congr($(er _) i i)
      have := @h.isBase.indep v hv (Pi.single i m) (Pi.single k m) (by simp only [d] at q; simpa [Pi.single_apply] using q)
      by_contra c; simpa [c, m0] using congrFun this i
  refine ⟨_ * ∏ j, Z.t j, mul_ne_zero ne (Finset.prod_ne_zero_iff.2 fun j _ => h.t ▸ t0 j), fun O _ _ _ _ _ _ _ z l nz => ?_⟩
  have : IsLocalHom z.toRingHom := ⟨l.1⟩
  rw [map_mul, mul_ne_zero_iff, map_prod, Finset.prod_ne_zero_iff] at nz
  exact CommutatorSpan₂.stout (h.isRep.map z.toRingHom) (fun j => nz.2 j (Finset.mem_univ j)) (map_natCast z.toRingHom p ▸ map_nonunit _ _ (PComplete.mem_maximalIdeal p R)) (w := w)
    ((CommutatorSpan₂.map_mnr_eq_mnr_map z.toRingHom _).symm.trans_ne nz.1)

end ArtinAllFields.EF.MC.ParallelDensity
