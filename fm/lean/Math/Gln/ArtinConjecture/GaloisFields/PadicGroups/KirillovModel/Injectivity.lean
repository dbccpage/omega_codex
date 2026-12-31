import Gln.ArtinConjecture.GaloisFields.PadicGroups.LocalIdentity.InertSteps
import Gln.Functoriality.SmallRank.LFunctions.GammaStability.KirillovInjectivity
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.KirillovInjectivity₂
open LocalCorrespondence LocalCorrespondence.LF SymplecticTransfer LocalHarmonicAnalysis LocalHarmonicAnalysis.MirabolicRankinSelberg

theorem unitriangular_iff_blockTriangular {K : Type} [Field K] {m : ℕ} (u : GL (Fin m) K) :
    UniT u ↔ u.val.BlockTriangular id ∧ ∀ i, u.val i i = 1 := by
  refine ⟨fun h => ⟨fun i j l => by rw [h i j (le_of_lt l), one_apply_ne]; exact ne_of_gt l, fun i => by
    rw [h i i le_rfl, one_apply_eq]⟩, fun h i j l => ?_⟩
  rcases l.lt_or_eq with e | rfl
  · rw [h.1 e, one_apply_ne (ne_of_gt e)]
  · rw [h.2, one_apply_eq]

theorem superdiagonalSum_eq₂ {A : Type} [CommRing A] {m : ℕ} (u : Matrix (Fin m) (Fin m) A) :
    supA u = ∑ i, ∑ j, if i.val + 1 = j.val then u i j else 0 := by
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have e : i ⋖ j ↔ i.val + 1 = j.val := by rw [Fin.covBy_iff, Nat.covBy_iff_add_one_eq]
  simp [e]

theorem irred_of {x : LocalCorrespondence.LF} {n : ℕ} (σ : LocalCorrespondence.Irr x n) : SymplecticTransfer.Irred σ.π := by
  have h := σ.irr
  refine ⟨?_, fun W hW => ?_⟩
  · by_contra c
    rw [not_nontrivial_iff_subsingleton] at c
    have : Subsingleton σ.V := c
    exact (h.toNontrivial.exists_pair_ne).elim fun a ⟨b, e⟩ =>
      e (Subrepresentation.toSubmodule_injective (Subsingleton.elim _ _))
  · rcases h.eq_bot_or_eq_top ⟨W, fun g v hv => hW g v hv⟩ with e | e
    · exact .inl (congrArg Subrepresentation.toSubmodule e)
    · exact .inr (congrArg Subrepresentation.toSubmodule e)

theorem ev_d1 {x : LocalCorrespondence.LF} {m : ℕ} (W : x.G (m + 1) → ℂ) (g : x.G m) :
    LocalCorrespondence.ev W (ArtinGalois.EllipticWhittakerLocal.QL.d1 g.val) = W (emb m.le_succ g) := by
  have e : ArtinGalois.EllipticWhittakerLocal.QL.d1 g.val = (emb m.le_succ g).val := by
    refine Matrix.ext fun i j => ?_
    rw [emb_val, upperLeftEmbedMatrix_apply, ArtinGalois.EllipticWhittakerLocal.QL.d1, Matrix.of_apply, Matrix.one_apply]
    split_ifs <;> first | rfl | omega
  have d : (emb m.le_succ g).val.det ≠ 0 := Matrix.GeneralLinearGroup.det_ne_zero _
  rw [LocalCorrespondence.ev, dif_pos (by rw [e]; exact d)]
  exact congrArg W (Units.ext e)

theorem main {x : LocalCorrespondence.LF} (D : LocalCorrespondence.Ms x) {m : ℕ} (σ : LocalCorrespondence.Irr x (m + 1)) (W : x.G (m + 1) → ℂ) (hW : W ∈ σ.Wh D.ψ)
    (h : ∀ g : x.G m, LocalCorrespondence.ev W (ArtinGalois.EllipticWhittakerLocal.QL.d1 g.val) = 0) : W = 0 := by
  obtain ⟨Λ, a, hu, rfl⟩ := hW
  by_cases h0 : Λ = 0
  · funext g; simp [h0]
  have hw : IsWhittakerFunctionalGL σ.π D.ψ Λ := fun u hu' y => by
    rw [hu u ((unitriangular_iff_blockTriangular u).1 hu').1 ((unitriangular_iff_blockTriangular u).1 hu').2 y, superdiagonalSum_eq₂]
  have S : WhittakerFunctionalData σ.π D.ψ Λ := ⟨D.cont, D.ne, σ.smooth, irred_of σ, hw, h0⟩
  have h' : ∀ g : x.G m, Wf σ.π Λ a (emb m.le_succ g) = 0 := fun g => (ev_d1 _ g).symm.trans (h g)
  suffices z : a = 0 by funext g; simp [z]
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have ha : Λ a = 0 := by simpa [Wf] using h' 1
    refine (Module.forall_dual_apply_eq_zero_iff ℂ a).1 fun l => ?_
    have hl : IsWhittakerFunctionalGL σ.π D.ψ l := fun u hu' y => by
      have : u = 1 := Units.ext (Matrix.ext fun i j => hu' i j (le_of_eq (Subsingleton.elim (α := Fin 1) _ _)))
      subst this
      simp
    obtain ⟨c, hc⟩ := whittaker_functional_unique S.c S.c1 S.s S.i S.w hl S.ne
    simp [hc, ha]
  · exact BaseChangeAndInduction.S1.kirillov_injective₂ hm S h'

end ArtinGaloisProofs.KirillovInjectivity₂

theorem ArtinGalois.EllipticWhittakerLocal.kirillovInjectivity_holds : ArtinGalois.EllipticWhittakerLocal.KirillovInjectivity := by
  unfold ArtinGalois.EllipticWhittakerLocal.KirillovInjectivity ArtinGalois.EllipticWhittakerLocal.KirillovInjectivityLocal
  exact fun x D m σ _ W hW h => ArtinGaloisProofs.KirillovInjectivity₂.main D σ W hW h
