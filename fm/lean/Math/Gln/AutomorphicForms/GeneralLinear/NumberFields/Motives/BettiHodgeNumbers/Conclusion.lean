import Gln.AutomorphicForms.GeneralLinear.NumberFields.Motives.BettiHodgeNumbers.Steps
import Gln.AutomorphicForms.GeneralLinear.NumberFields.Statements.AllNumberFields.FromTransfers
import Gln.AutomorphicForms.GeneralLinear.NumberFields.Motives.VarietiesAutomorphy.Algebraicity
import Gln.AutomorphicForms.GeneralLinear.Proofs.ExactTransfers.Transfers.Part01

open NumberField Filter GaussianFoundations GaussianFoundations.Integers GaussianVarieties GaussianVarieties.Weil Setting Ground ComplexConjugate
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Link.BettiHodgeNumbers
open VarietiesAutomorphy DeRham

theorem End.exists_emb {K : Type} [Field K] [NumberField K] (e : Qbar →+* ℂ) (τ : K →+* ℂ) : ∃ i : K →+* Qbar, e.comp i = τ := by
  have inj : Function.Injective (e.comp : (K →+* Qbar) → K →+* ℂ) := fun a b h => RingHom.ext fun x => e.injective (RingHom.congr_fun h x)
  exact ((Fintype.bijective_iff_injective_and_card _).2 ⟨inj, by rw [Embeddings.card, Embeddings.card]⟩).2 τ

theorem End.cone_conj {K ι : Type} [Field K] (S : Set (MvPolynomial ι (𝓞 K))) (τ : K →+* ℂ) : coneAt S ((starRingEnd ℂ).comp τ) = star '' coneAt S τ := by
  have k (x : ι → ℂ) : star x ∈ coneAt S ((starRingEnd ℂ).comp τ) ↔ x ∈ coneAt S τ := and_congr star_ne_zero <| forall₂_congr fun f _ => by
    rw [← map_eq_zero_iff (starRingEnd ℂ) (RingHom.injective _) (x := MvPolynomial.eval₂ _ x f), MvPolynomial.eval₂_comp_left]; rfl
  ext x
  obtain ⟨x, rfl⟩ := star_involutive.surjective x
  rw [k, star_involutive.injective.mem_set_image]

theorem s_end : St_end := by
  intro h1 _ s lab par
  have B : VarietiesBetti := fun K _ _ d c S hS α hα j l τ => by
    obtain ⟨i, rfl⟩ := End.exists_emb s.emb τ
    obtain ⟨dec, T, ρ, -, ca⟩ := par K i d c S hS α hα j l
    obtain ⟨⟨Λ, g, ev⟩, res, -⟩ := lab K i
    obtain ⟨ρ', ca', -⟩ := res T Λ.group _ ρ _ g ca
    refine ⟨dec, (Λ.eventually_exists.and ((ev _ ρ' _).1 ca')).mono fun v ⟨⟨u, a⟩, b⟩ => ?_⟩
    have := congrArg Multiset.card (b u a)
    rwa [Multiset.card_map, IsAlgClosed.card_roots_eq_natDegree, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin, eq_comm] at this
  refine ⟨B, fun names t K _ _ d c S hS α hα j l => ?_⟩
  intro a
  have E := (Descent.conclusionsOfTransfersAndPotential_of_geometry (fun _ _ _ _ _ f h a => by apply FormsAsCovers.Summit.Main.geometry <;> assumption) t (MainTheorems₃.potential t)).2.2.2
  obtain ⟨e, he, nm⟩ := names lab fun K _ _ => ⟨fun Λ => ((E K).2.1.1 s.equipped s.absolute s.infinite Λ).1, fun a => ((E K).1.2.1 L Θ s.equipped a).2⟩
  have key (m) (h : GeneralLinearForms.ExactTransfers.HasIsobaricInfinitesimalCharacter₂ a m) (τ) : m τ = exponents (coneAt S τ) j := by
    obtain ⟨i, rfl⟩ := End.exists_emb e τ
    obtain ⟨-, T, ρ, ex, ca⟩ := par K i d c S hS α hα j l
    refine .trans (LanglandsGroupStatements.s_ex.auxiliaryMapInjective (funext fun ζ => ?_) : _ = exponents (coneAt S (s.emb.comp i)) j) ?_
    · obtain ⟨u, a, b⟩ := nm K i T _ ρ _ m ca h ζ
      obtain ⟨u', a', b'⟩ := ex ζ
      rw [← b, ← b', Subtype.ext (a.trans a'.symm)]
    · obtain rfl | rfl := he
      · rfl
      · rw [RingHom.comp_assoc, End.cone_conj, (h1 _ _ j fun h => h.1 rfl).2.2.2]
  obtain ⟨Y, u, sat, inf⟩ := (joinVarietiesPotential t (MainTheorems₃.potential t) K).2 d c S hS α hα j l
  choose m inf using inf
  have : (cofinite : Filter (Ideles.Place K)).NeBot := neBot_of_le (f := Automorphic.degOne K) inf_le_left
  refine ⟨⟨Y, u, sat, fun τ => ⟨?_, key m ⟨Y, sat, fun τ => (inf τ).1⟩ τ ▸ (inf τ).1⟩⟩, key⟩
  obtain ⟨v, x, y⟩ := (sat.and (B K d c S hS α hα j l τ).2).exists
  rw [← GeneralLinearForms.Proofs₂.ExactTransfers_c1F.card_sat Y v _ x, Multiset.card_map, y]

end GeneralLinearForms.Link.BettiHodgeNumbers
