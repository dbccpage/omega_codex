import Gln.AutomorphicForms.GeneralLinear.NumberFields.Statements.RepresentationsGoodField.Steps
import Gln.AutomorphicForms.GeneralLinear.NumberFields.Statements.Representations.Varieties
import Gln.AutomorphicForms.GeneralLinear.NumberFields.Parts.Footing

open NumberField ComplexConjugate GaussianVarieties GaussianFoundations GaussianFoundations.Integers Filter Setting Ground

noncomputable section
namespace GeneralLinearForms.MainStatements₂.GoodField₂
namespace Variety
open GeneralLinearForms.Link GeneralLinearForms.Link.BettiHodgeNumbers VarietiesAutomorphy GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.Twisted GeneralLinearForms.ExactTransfers
open GeneralLinearForms.GoodFieldModel (IsGoodFieldOrRankOne)

theorem places [Footing] [Ground] (s : BettiHodgeNumbers.Scene) {K : Type} [Field K] [NumberField K] (Λ : LanglandsGroupTheory.Labels s.N K) : ∃ b : s.Y.carrier ⧸ Λ.group ≃ (K →+* ℂ),
    ∀ (d : ℕ) (ρ : Param Λ.group d) α l, IsGoodFieldOrRankOne α → FiniteCoverTheory.Statement.HasEigenvalues Λ ρ α → HasIsobaricInfinitesimalCharacter₂ α l →
      ∀ (g : s.Y.carrier) (ζ : ℂ) (x : Λ.group), x.val = g⁻¹ * s.ι (FiniteCoverTheory.toWeil (expUnit₃ ζ)) * g → (ρ x).val.charpoly.roots = (l (b g)).map (ex · ζ) := by
  obtain ⟨M, rfl⟩ := I.exists_family s.equipped s.absolute s.infinite Λ
  exact GoodFieldModel.s_name GoodFieldModel.s_member (Descent.frame4 Footing.core s.equipped s.absolute M s.infinite.choose_spec.1 s.infinite.choose_spec.2) K

theorem names [Footing] [Ground] (s : BettiHodgeNumbers.Scene) (lab : s.St_labels) : ∃ e : Qbar →+* ℂ, (e = s.emb ∨ e = (starRingEnd ℂ).comp s.emb) ∧
    ∀ (K : Type) [Field K] [NumberField K] (i : K →+* Qbar) (T : Subgroup s.Y) m (ρ : Param T m) a l, IsGoodFieldOrRankOne a → s.Carries i ρ a → HasIsobaricInfinitesimalCharacter₂ a l → s.HasExponents ρ (l (e.comp i)) := by
  have named (K : Type) [Field K] [NumberField K] (i : K →+* Qbar) : ∃ β : K →+* ℂ, ∀ (T : Subgroup s.Y) m (ρ : Param T m) a l,
      IsGoodFieldOrRankOne a → s.Carries i ρ a → HasIsobaricInfinitesimalCharacter₂ a l → s.HasExponents ρ (l β) := by
    obtain ⟨⟨Λ, mem, ev⟩, res, -⟩ := lab K i
    obtain ⟨b, hb⟩ := places s Λ
    refine ⟨b ↑s.g⁻¹, fun T m ρ a l o c hl ζ => ?_⟩
    obtain ⟨ρ', c', e⟩ := res T Λ.group m ρ a mem c
    let u : Λ.group := ⟨s.g * s.ι (eW ζ) * s.g⁻¹, FiniteCoverTheory.Join.conj_mem Λ.isOpen (s.ι.comp FiniteCoverTheory.toWeil) s.g (expUnit₃ ζ)⟩
    obtain ⟨m, e⟩ := e u
    refine ⟨⟨_, m⟩, rfl, ?_⟩
    rw [← e, Matrix.trace_eq_sum_roots_charpoly, hb _ ρ' a l o ((ev _ ρ' a).1 c') hl s.g⁻¹ ζ u (by rw [inv_inv])]
    rfl
  choose β hβ using named
  have chr (k : Type) [Field k] [NumberField k] (i : k →+* Qbar) {κ} (c : Chr κ) : ∃ (T : Subgroup s.Y) (m : ℕ) (ρ : Param T m), s.Carries i ρ (ch κ) := by
    obtain ⟨⟨Λ, -, ev⟩, -⟩ := lab k i
    obtain ⟨m, ρ, r⟩ := (((GoodFieldModel.s_hecke GoodFieldModel.s_member L Θ s.equipped k _ (.of_forall fun _ => rfl)).2
      (IsUnimodularCuspidalOff.wa ⟨c, fun v _ _ hz => Multiset.mem_singleton.1 hz ▸ (s_chr k).norm κ c v⟩)).absolute s.absolute).2 Λ
    exact ⟨_, m, ρ, (ev m ρ _).2 r⟩
  obtain ⟨e, he, eq⟩ := ComplexEmbeddingChoice.exists_emb s.emb _ s.turn β (fun k K _ _ _ _ i f => by
    obtain ⟨t, κ, inj, -, c, l, l'⟩ := s_weil.2.2 k K
    obtain ⟨T, m, ρ, cr⟩ := chr k (i.comp f) c
    let _ := f.toAlgebra
    refine inj (Multiset.singleton_inj.1 (s_ex.auxiliaryMapInjective (funext fun ζ => ?_)))
    obtain ⟨u, a, b⟩ := hβ K i T m ρ _ _ (.inr (.of_forall fun _ => rfl)) ((lab K i).2.2 k T m ρ _ cr) (l' f) ζ
    obtain ⟨u', a', b'⟩ := hβ k _ T m ρ _ _ (.ch κ) cr l ζ
    rw [← b, ← b', Subtype.ext (a.trans a'.symm)]) fun K _ _ i real => by
    obtain ⟨t, κ, inj, cj, c, l, -⟩ := s_weil.2.2 K K
    obtain ⟨T, m, ρ, cr⟩ := chr K i c
    refine RingHom.congr_fun (inj (a₁ := ComplexEmbedding.conjugate (β K i)) (s_ex.inj (funext fun ζ => ?_)))
    obtain ⟨u, a, b⟩ := hβ K i T m ρ _ _ (.ch κ) cr l ζ
    obtain ⟨u', a', b'⟩ := hβ K i T m ρ _ _ (.ch κ) cr l (conj ζ)
    let j : T := ⟨_, cr.1 _ (RingHom.ext fun x => s.emb.injective ((s.turn (i x)).trans (real x)))⟩
    have e : u' = j⁻¹ * u * j := Subtype.ext (by
      rw [a', ← (s_weil.2.1 VH.quaternionJ ζ ((Weil.outer_iff _).2 ⟨rfl, rfl⟩)).2.1]
      simp only [Subgroup.coe_mul, Subgroup.coe_inv, a, j, map_mul, map_inv]
      group)
    rw [e, map_mul, Submonoid.coe_mul, Matrix.trace_mul_comm, ← Submonoid.coe_mul, ← map_mul, mul_inv_cancel_left, b] at b'
    simp only [tx, Multiset.map_singleton, Multiset.sum_singleton] at b'
    rw [b', cj]
    simp [ex]
  exact ⟨e, he, fun K _ _ i => eq K i ▸ hβ K i⟩

end Variety
open GeneralLinearForms.Link GeneralLinearForms.Link.BettiHodgeNumbers

theorem s_variety [Footing] : St_variety := fun K _ _ g sum X => by
  obtain ⟨gl, mo⟩ := Footing.fields.1.2.2.2.2 K g
  have hS := Var.smooth X
  refine Var.core sum gl.systems X fun α hα j l => ?_
  intro a
  obtain ⟨_, s, lab, par⟩ := varietiesParameterHodge
  obtain ⟨e, he, nm⟩ := Variety.names s lab
  have key (m) (h : GeneralLinearForms.ExactTransfers.HasIsobaricInfinitesimalCharacter₂ a m) (τ) : m τ = GeneralLinearForms.DeRham.exponents (coneAt X.S τ) j := by
    obtain ⟨i, rfl⟩ := End.exists_emb e τ
    obtain ⟨-, T, ρ, ex, ca⟩ := par K i _ _ _ hS α hα j l
    refine .trans (LanglandsGroupStatements.s_ex.auxiliaryMapInjective (funext fun ζ => ?_) : _ = GeneralLinearForms.DeRham.exponents (coneAt X.S (s.emb.comp i)) j) ?_
    · obtain ⟨u, a, b⟩ := nm K i T _ ρ _ m (.inl g) ca h ζ
      obtain ⟨u', a', b'⟩ := ex ζ
      rw [← b, ← b', Subtype.ext (a.trans a'.symm)]
    · obtain rfl | rfl := he
      · rfl
      · rw [RingHom.comp_assoc, End.cone_conj, (GeneralLinearForms.DeRham.s_forms _ _ j fun h => h.1 rfl).2.2.2]
  obtain ⟨Y, u, sat, inf⟩ := mo.automorphic.2 _ _ _ hS α hα j l
  choose m inf using inf
  have : (cofinite : Filter (Ideles.Place K)).NeBot := neBot_of_le (f := Automorphic.degOne K) inf_le_left
  refine ⟨⟨Y, u, sat, fun τ => ⟨?_, key m ⟨Y, sat, fun τ => (inf τ).1⟩ τ ▸ (inf τ).1⟩⟩, key⟩
  obtain ⟨v, x, y⟩ := (sat.and (varietiesBetti K _ _ _ hS α hα j l τ).2).exists
  rw [← GeneralLinearForms.Proofs₂.ExactTransfers_c1F.card_sat Y v _ x, Multiset.card_map, y]

end GeneralLinearForms.MainStatements₂.GoodField₂
