import Gln.AutomorphicForms.GeneralLinear.NumberFields.Motives.BettiHodgeNumbers.ComplexEmbeddings
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.ArchimedeanParameters.WeilGroup
import Gln.AutomorphicForms.GeneralLinear.Assembly.Artin.Exponents
import Gln.AutomorphicForms.GeneralLinear.Assembly.Towers.CuspidalSums
import Gln.AutomorphicForms.GeneralLinear.Assembly.Towers.IdeleClassCharacters

open NumberField ComplexConjugate GaussianVarieties GaussianFoundations GaussianFoundations.Integers Filter Setting Ground

noncomputable section
namespace GeneralLinearForms.Link.BettiHodgeNumbers
open VarietiesAutomorphy GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.Twisted GeneralLinearForms.ExactTransfers

theorem infinitePlacesMatchGeometry_holds [Ground] (s : Scene) : s.PlaceMatchingStatement := by
  intro lab h
  have named (K : Type) [Field K] [NumberField K] (i : K →+* Qbar) : ∃ β : K →+* ℂ, ∀ (T : Subgroup s.Y) m (ρ : Param T m) a l,
      s.Carries i ρ a → HasIsobaricInfinitesimalCharacter₂ a l → s.HasExponents ρ (l β) := by
    obtain ⟨⟨Λ, mem, ev⟩, res, -⟩ := lab K i
    obtain ⟨b, hb⟩ := (h K).1 Λ
    refine ⟨b ↑s.g⁻¹, fun T m ρ a l c hl ζ => ?_⟩
    obtain ⟨ρ', c', e⟩ := res T Λ.group m ρ a mem c
    let u : Λ.group := ⟨s.g * s.ι (eW ζ) * s.g⁻¹, FiniteCoverTheory.Join.conj_mem Λ.isOpen (s.ι.comp FiniteCoverTheory.toWeil) s.g (expUnit₃ ζ)⟩
    obtain ⟨m, e⟩ := e u
    refine ⟨⟨_, m⟩, rfl, ?_⟩
    rw [← e, Matrix.trace_eq_sum_roots_charpoly, hb _ ρ' a l ((ev _ ρ' a).1 c') hl s.g⁻¹ ζ u (by rw [inv_inv])]
    rfl
  choose β hβ using named
  have chr (k : Type) [Field k] [NumberField k] (i : k →+* Qbar) {κ} (c : Chr κ) : ∃ (T : Subgroup s.Y) (m : ℕ) (ρ : Param T m), s.Carries i ρ (ch κ) := by
    obtain ⟨⟨Λ, -, ev⟩, -⟩ := lab k i
    obtain ⟨m, ρ, r⟩ := (((h k).2 _ (IsUnimodularCuspidalOff.wa ⟨c, fun v _ _ hz => Multiset.mem_singleton.1 hz ▸ (s_chr k).norm κ c v⟩)).absolute s.absolute).2 Λ
    exact ⟨_, m, ρ, (ev m ρ _).2 r⟩
  obtain ⟨e, he, eq⟩ := ComplexEmbeddingChoice.exists_emb s.emb _ s.turn β (fun k K _ _ _ _ i f => by
    obtain ⟨t, κ, inj, -, c, l, l'⟩ := s_weil.2.2 k K
    obtain ⟨T, m, ρ, cr⟩ := chr k (i.comp f) c
    let _ := f.toAlgebra
    refine inj (Multiset.singleton_inj.1 (s_ex.auxiliaryMapInjective (funext fun ζ => ?_)))
    obtain ⟨u, a, b⟩ := hβ K i T m ρ _ _ ((lab K i).2.2 k T m ρ _ cr) (l' f) ζ
    obtain ⟨u', a', b'⟩ := hβ k _ T m ρ _ _ cr l ζ
    rw [← b, ← b', Subtype.ext (a.trans a'.symm)]) fun K _ _ i real => by
    obtain ⟨t, κ, inj, cj, c, l, -⟩ := s_weil.2.2 K K
    obtain ⟨T, m, ρ, cr⟩ := chr K i c
    refine RingHom.congr_fun (inj (a₁ := ComplexEmbedding.conjugate (β K i)) (s_ex.inj (funext fun ζ => ?_)))
    obtain ⟨u, a, b⟩ := hβ K i T m ρ _ _ cr l ζ
    obtain ⟨u', a', b'⟩ := hβ K i T m ρ _ _ cr l (conj ζ)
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

end GeneralLinearForms.Link.BettiHodgeNumbers
