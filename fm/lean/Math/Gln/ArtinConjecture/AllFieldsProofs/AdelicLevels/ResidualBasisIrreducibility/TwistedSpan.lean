import Gln.ArtinConjecture.AllFieldsProofs.AdelicLevels.ResidualBasisIrreducibility.WeilDeligneIrreducibility
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.AutomorphicCount.Statement
import Gln.Functoriality.SmallRank.GaloisRepresentations.AutomorphyLifting.Descent
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.UnipotentResidualBasis
open ArtinSoluble ArtinSoluble.L NumberField ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.EveryFieldAutomorphy ArtinAllFieldsProofs.EligibleFormCount
variable {p : ℕ} [Fact p.Prime]

theorem span_top (hR : AlgDvd p) {C : Const p} {k : DworkFamily.St.Fld} [NumberField k] [IsCMField k] {w : ℕ}
    {r r₁ : DworkFamily.St.Rep p C.N} (hT : Twisted C k w r r₁) :
    Submodule.span (PadicAlgCl p) (Set.range fun g : k.fixingSubgroup => (r₁ g).val) = ⊤ := by
  rcases Nat.eq_zero_or_pos C.N with hN | hN
  · have : IsEmpty (Fin C.N) := by rw [hN]; infer_instance
    exact eq_top_iff.2 fun X _ => (Subsingleton.elim X 0) ▸ Submodule.zero_mem _
  have hirr : AutomorphyLiftingStatement.Irr (A := PadicAlgCl p) k.fixingSubgroup r₁ := fun V hV => by
    by_contra hV'
    push Not at hV'
    obtain ⟨g, -, -, ⟨-, rW, hW, hI⟩, -⟩ := hT.v1
    let W := (Fin C.N → PadicAlgCl p) ⧸ V
    let e := (Module.finBasis (PadicAlgCl p) W).equivFun
    let f : (Fin C.N → PadicAlgCl p) →ₗ[PadicAlgCl p] (Fin (Module.finrank (PadicAlgCl p) W) → PadicAlgCl p) :=
      e.toLinearMap ∘ₗ V.mkQ
    have hm : Module.finrank (PadicAlgCl p) W < C.N := by
      have h1 := V.finrank_quotient_add_finrank
      have h2 : 0 < Module.finrank (PadicAlgCl p) V := Nat.pos_of_ne_zero fun h => hV'.1 (Submodule.finrank_eq_zero.1 h)
      rw [Module.finrank_fin_fun] at h1
      change Module.finrank (PadicAlgCl p) W + _ = _ at h1
      omega
    have hf : ∀ x, f x = 0 ↔ x ∈ V := fun x => by
      simp [f, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, W]
    obtain ⟨P, hP⟩ := f.exists_rightInverse_of_surjective
      (LinearMap.range_eq_top.2 (e.surjective.comp V.mkQ_surjective))
    have key : LinearMap.toMatrix' f = 0 := no_quot hR hm hW hI (LinearMap.toMatrix' f)
      (fun s => LinearMap.toMatrix' (f ∘ₗ Matrix.toLin' (at' C r₁ g s).val ∘ₗ P)) fun s hs => by
        have hk : toAbsoluteGalois p (C.B.dec g s) ∈ k.fixingSubgroup := (C.B.fixingSubgroup_fld (LimitField.ofField p k) g).le hs
        apply Matrix.toLin'.injective
        rw [Matrix.toLin'_mul, Matrix.toLin'_mul, Matrix.toLin'_toMatrix', Matrix.toLin'_toMatrix']
        refine LinearMap.ext fun x => sub_eq_zero.1 ?_
        simp only [LinearMap.comp_apply, Matrix.toLin'_apply]
        rw [← map_sub, ← Matrix.mulVec_sub]
        refine (hf _).2 (hV _ hk _ ((hf _).1 ?_))
        rw [map_sub, sub_eq_zero]
        exact (LinearMap.congr_fun hP (f x)).symm
    refine hV'.2 (eq_top_iff.2 fun x _ => (hf x).1 ?_)
    rw [show f = 0 from LinearMap.toMatrix'.injective (key.trans (map_zero _).symm), LinearMap.zero_apply]
  have hb := AutomorphyLiftingStatement.burnside (A := PadicAlgCl p) hN hT.rep.1 hirr
  rw [Set.image_eq_range] at hb
  exact hb

end ArtinAllFieldsProofs.UnipotentResidualBasis
