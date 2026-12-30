import Gln.ArtinConjecture.AllFields.EveryField.Operators.CompactInduction.Thickness
import Gln.ArtinConjecture.AllFields.EveryField.Operators.CompactInduction.ParabolicInduction
import Gln.ArtinConjecture.AllFields.EveryField.Operators.CompactInduction.ParabolicIwahoriDatum
import Gln.ArtinConjecture.AllFieldsProofs.Operators.HidaResolution.ConjugationReduction
import Gln.ArtinConjecture.AllFieldsProofs.Operators.HidaResolution.PrincipalSeries
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.Op.BlockPoles
open CategoryTheory MonoidalCategory Ch _root_.ArtinAllFields.Cx Sh
variable {p N M : ℕ} [Fact p.Prime] {K R : Type} [Field K] [NumberField K] [CommRing R] [IsSt p R] [Algebra ℤ_[p] R] (X : Side p K) {δ : Fin N → (Af K)ˣ →* Rˣ}
  (sm : ∀ i, IsLocallyConstant (δ i ∘ part (wild p K)))
include sm

theorem thick_par {B : Blk N M K} (le : B.V ⊆ wild p K) {J} (co : IsCompactOpenSubgroupAt B.V J) (W : Rep.{0} R J) (h : IsSmoothRep W) [Module.Finite R W] :
    Thick p ((par X (wild p K) δ B).obj ((compactInductionFunctor R B.V J).obj W)) := by
  obtain ⟨J', int, co', k⟩ := ArtinAllFieldsProofs.BlockConjugationInduction.conj_reduce (R := R) le co
  obtain ⟨W', h', _, ⟨e⟩⟩ := k W h ‹_›
  have := IsSt.artinian (p := p) (R := R)
  obtain ⟨Q, σ, S, cl, V, m, triv⟩ := Th.exists_sub X W' ((Lc.finite_wild p K).subset le) IsSt.nil sm co' h'
  obtain ⟨I, C, L, τ, w, sub⟩ := Th.exists_iwahoriDatum X le co' int S.mem m
  exact .retract _ _ ((par X _ δ B).mapIso e).hom_inv_id (S.thick (Lc.finite_wild p K) le IsSt.nil (w.thick cl S.off fun q n => triv q (sub _ n)))

theorem thick_ps : Thick p (ps X (wild p K) δ) := by
  obtain ⟨e⟩ := ArtinAllFieldsProofs.BlockConjugationInduction.ps_iso X δ
  exact .retract _ _ e.hom_inv_id (thick_par X sm (Set.empty_subset _) ⟨Set.subsingleton_of_subsingleton.isCompact, by simp, fun _ _ => Subsingleton.elim _ _⟩ _
    fun _ => .of_forall fun _ => rfl)

end ArtinAllFields.EF.Op.BlockPoles
