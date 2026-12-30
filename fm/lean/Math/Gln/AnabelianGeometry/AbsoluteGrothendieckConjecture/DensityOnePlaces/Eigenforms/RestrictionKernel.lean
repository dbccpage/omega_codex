import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DensityOnePlaces.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MarkedLineExtensions.AbelianCover.LocalRestriction
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MarkedLineExtensions.MarkedExtensions.NormalisersSurjective

namespace AbsoluteGrothendieck.ProLQuotientsDensityOne.DensityOneEigenforms
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.L0 AbsoluteGrothendieck.LocalLinesDensityOne
noncomputable section

variable {k : Type} [Field k] {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  {pr : E →* AbsGaloisGroup₂ k} {p : ℕ} [Fact p.Prime] {ι : Kb k →+* Qb p}

theorem gm_isClosed (hc : Continuous pr) : IsClosed (Gam pr p ι : Set (E × padicAbsGaloisGroup p)) := by
  have h : (Gam pr p ι : Set (E × padicAbsGaloisGroup p)) =
      ⋂ z : Kb k, {g : E × padicAbsGaloisGroup p | (ι (pr g.1 z) = g.2 (ι z)) = True} := by
    ext g
    simp only [Set.mem_iInter, Set.mem_ofPred_eq, eq_iff_iff, iff_true]
    rfl
  rw [h]
  exact isClosed_iInter fun z => (((AbelianCover.gm_lc z).comp_continuous (hc.comp continuous_fst)).comp₂
    ((AbelianCover.gm_lc (ι z)).comp_continuous continuous_snd) (fun a b => ι a = b)).isClosed_fiber True

theorem continuous_padicRestrictionProj : Continuous (prT pr p ι) :=
  (continuous_snd.comp continuous_subtype_val).subtype_mk _

theorem padicRestrictionProj_surjective [Algebra k ℚ_[p]] (hs : Function.Surjective pr)
    (hι : ∀ c : k, ι (algebraMap k (Kb k) c) = algebraMap ℚ_[p] (Qb p) (algebraMap k ℚ_[p] c)) :
    Function.Surjective (prT pr p ι) := by
  rintro ⟨τ, -⟩
  let : Algebra (Kb k) (Qb p) := ι.toAlgebra
  have : IsScalarTower k (Kb k) (Qb p) := IsScalarTower.of_algebraMap_eq (fun c =>
    (IsScalarTower.algebraMap_apply k ℚ_[p] (Qb p) c).trans (hι c).symm)
  let φ : Qb p ≃ₐ[k] Qb p := τ.restrictScalars k
  obtain ⟨e, he⟩ := hs (φ.restrictNormal (Kb k))
  exact ⟨⟨(e, τ), fun z => by rw [he]; exact AlgEquiv.restrictNormal_commutes φ (Kb k) z⟩, rfl⟩

theorem snd_eq_one_of_mem_ker_prT (g : (prT pr p ι).ker) : ((g : Gam pr p ι) : E × padicAbsGaloisGroup p).2 = 1 :=
  congrArg Subtype.val (MonoidHom.mem_ker.1 g.2)

def kt : (prT pr p ι).ker →* pr.ker :=
  MonoidHom.mk' (fun g => ⟨_, AbelianCover.gm_ker (g : Gam pr p ι) (snd_eq_one_of_mem_ker_prT g)⟩) fun _ _ => rfl

def ks : pr.ker →* (prT pr p ι).ker :=
  (AbelianCover.th pr ι).codRestrict _ fun f => MonoidHom.mem_ker.2 (Subtype.ext rfl)

theorem kt_ks_apply (f : pr.ker) : kt (ks (p := p) (ι := ι) f) = f := rfl

theorem ks_kt_apply (g : (prT pr p ι).ker) : ks (kt g) = g :=
  Subtype.ext (Subtype.ext (Prod.ext rfl (snd_eq_one_of_mem_ker_prT g).symm))

theorem continuous_padicRestrictionKerMap : Continuous (kt (pr := pr) (p := p) (ι := ι)) :=
  (continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _

theorem continuous_ks : Continuous (ks (pr := pr) (p := p) (ι := ι)) :=
  ((continuous_subtype_val.prodMk continuous_const).subtype_mk _).subtype_mk _

theorem padicRestrictionKerMap_injective : Function.Injective (kt (pr := pr) (p := p) (ι := ι)) :=
  Function.LeftInverse.injective ks_kt_apply

end
end AbsoluteGrothendieck.ProLQuotientsDensityOne.DensityOneEigenforms
