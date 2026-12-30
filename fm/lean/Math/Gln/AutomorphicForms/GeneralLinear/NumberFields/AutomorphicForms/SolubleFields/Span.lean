import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SolubleFields.LevelSubgroup
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SolubleFields.EigenformCompleteness
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SolubleFields.CompactMean
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SolubleFields.FormSpace
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SolubleFields.CentralCharacter

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate
noncomputable section
namespace GeneralLinearForms.OneLevel
open GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.EigenvectorFromZeros GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters
open GeneralLinearForms.SatakeSystemBackground (Sys eulerFactorPolynomial ten Par qs)
open GeneralLinearForms.Arcs (FarRight)
open GeneralLinearForms.ArchimedeanConverse (IsSphericalWhittakerOff DD GluingInvariances ub Ety)

theorem s_span {k : Type} [Field k] [NumberField k] [IsTotallyComplex k] [AdeleTopologyProperties k] (E : Setting k) (r : ℕ) : St_span E r := by
  intro h F h2 hc hcu hli ht H
  have hB := Main.Top.s_converseTheoremPreliminaries_St_base
  obtain ⟨X, ξ, hX⟩ := s_type E r h2
  obtain ⟨M₀, hM₀, hu, hnear⟩ := hX.near
  have hinf : ∀ x ∈ X, glInfiniteComponent x = 1 := fun x hx => ((hX.mem x).1 hx).1
  refine Span.complete h F hc hcu hli fun φ hφ a b M he hz hM hl => ?_
  by_contra hne
  let f : Form k := ⟨r, h, φ, hφ⟩
  obtain ⟨φ', c1, l1, e1, b1⟩ := Span.mean f F X ξ M₀ φ a b hX.cpt
    (fun x hx => ⟨hinf x hx, fun v hv => ((hX.mem x).1 hx).2.2 v fun e => hu.ne (e ▸ hv)⟩) hnear hX.mul hc hcu.1 hli ((hX.typed F).1 ht)
    ⟨hφ, he.mono fun v ⟨a, ha⟩ => ⟨a, ha, ha⟩, M, hM, hl⟩ hne
  obtain ⟨v₀, hv₀, b2⟩ := Span.smooth E.A E.dual.1 f F φ' X ξ M₀ a b hinf hli c1 l1 e1 b1
  obtain ⟨𝒰, hcs, h𝒰⟩ := Span.space f M₀ X ξ hinf
  choose τ _ hτ using fun u => Main.Top.archimedean_converse_aux_one k u f
  have hL : ∀ w, ((E.Φ f w).toList : Multiset CharacterEntry) = E.Φ f w := fun w => Multiset.coe_toList _
  refine b2 (Span.dense E.A E.dual f F M₀ 𝒰 _ hli hcs (fun 𝒱 => (E.lists.mdl f _ he hL).2 (-1) M₀ 𝒱 (Or.inr rfl))
    (fun v hv v0 κ W hW hF x y => ?_) v₀ ((h𝒰 v₀).2 hv₀) a b)
  obtain ⟨p1, p2, -, p4⟩ := (h𝒰 v).1 hv
  have cv := p1.resolve_left v0
  obtain ⟨hcf, hS, -⟩ := id cv
  refine H v τ κ _ x y ⟨hcf, ⟨Span.centralInvariant_of_class (f := f) hz cv, (hX.typed _).2 fun z hz g => ?_, fun u hu => hτ u v cv ?_⟩, hF,
    fun w => ⟨_, (hL w).trans (congrFun (E.lists.same _ _ hS) w), W w, hW w, rfl⟩⟩
  · have e : v (g * z) = (ξ z)⁻¹ * v g := p4 z hz g
    show conj (v (g * z)) = ξ z * conj (v g)
    rw [e, map_mul, Complex.inv_eq_conj (hX.mul z hz).1, conj_conj]
  · exact Proofs₂.CuspidalLevelSubspace.invariant_maximalCompact_of_level (hB.bas k) (hB.cmp k r) (hM₀.2.2 u (by simpa using hu)) p2

end GeneralLinearForms.OneLevel
