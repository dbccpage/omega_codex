import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Characters.TypesAndFrames
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Characters.ZetaFormComparison
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Characters.GaloisDataExistence
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.MixedTypes.ExponentOneCase
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.MixedTypes.SpreadingIdentities
import Gln.ArtinConjecture.SolubleLayers.PadicPeriods.CriterionTheorems
noncomputable section
namespace ArtinSoluble.L.CharacterCase
open C C.Mix Filter
open PadicHodge (Qp)
variable {p : ℕ} [Fact p.Prime] {B : Base p} {K : LimitField p} {P : Places B K} {S T : Set (Place p)} {z : ArtinSoluble.P.Roots p} {t : Bool}
  {W : Type} [CommRing W] [IsDomain W] [Algebra ℤ_[p] W] [Algebra W (𝕌 p)] [CA.IsCNL W] [PComplete p W] [Mix.Coef p W] {u : WeightSign B}
  {d : P.LocalDeterminantGenerators (Iwasawa W (Cl K.toSubgroup T))} {fr : Frame (halfSystemType B t) K} {e : P.EmbeddingIndex ≃ Fin fr.n}

namespace BlochKatoMultivector

variable (P) in
theorem nonempty (v) : Nonempty (Fin (P.a v)) := ⟨((P.list v).bij.2 (P.F v).val).choose.2⟩

theorem canSpread (hK : Ground B K) : CanSpread (halfSystemType B t) K 2 :=
  ⟨ArtinSoluble.P.padicPeriodTheoremForCharacter_holds p, ArtinSoluble.P.P9_2_holds p, B.seven_le, good B t, hK.isOver t, hK.mu, fun g _ s => by
    rw [show B.toZ.loc g s = toAbsoluteGalois p (B.dec (ofAbsGaloisRat p g) s) by simpa [B.dec_apply, B.dec₀_eq] using B.toZ.loc_mul_left 1 g s]
    exact (and_iff_right B.auxElement_mem_limitFieldOfE).trans (B.dec_mem_E₀.trans (by simp [ArtinSoluble.P.Over]))⟩

theorem isZeta_mul {u x} {F : fr.Form T W} (h : fr.IsZeta z u x F) (y) : fr.IsZeta z u (x * y) (y • F) :=
  ⟨Wt0.isForm_smul h.form y, fun χ k S χ' c pt cr al st n => by
    rw [map_mul, mul_ne_zero_iff] at n
    rw [Wt0.val_smul, mul_comm x, map_mul, mul_div_mul_left _ _ n.2]
    exact h.val χ k S χ' c pt cr al st n.1⟩

theorem exists_imports (h : P.IsFrame t fr e) (hK : Ground B K) (hW : ∀ v, Big (P.F v) W) (sm : Small B W) (hF : P.HasForms W z t u) :
    ∃ u' U, Imports W fr z u' U ∧ Wide (halfSystemType B t) K U ∧ ∀ T, IsLevel K T → ∀ d : P.LocalDeterminantGenerators (Iwasawa W (Cl K.toSubgroup T)), P.IsDets d →
      ∃ δ, IsUnit δ ∧ ∀ F x, P.IsForm F → P.Values z t u 1 d F x → fr.IsZeta z u' x fun g => δ * F (g ∘ e) := by
  obtain ⟨u', hu, H⟩ := h.exists_isZeta hK hW z u
  obtain ⟨U, _, _, wide, -, deep, -⟩ := exists_two_dirs B.odd (good B t) (hK.isOver t) (isLevel_pPlaces K.toSubgroup)
  obtain ⟨𝒞, ins⟩ := sm
  obtain ⟨co, un⟩ := hasCochains B t
  refine ⟨u', U, ⟨B.odd, good B t, hK.isOver t, hK.fixed, hK.mu, co, co.valUniform un (good B t), ⟨hu, wide.level, deep, fun a b loc => ?_⟩,
    (canSpread hK).spreads (𝒞 := 𝒞) fr ins⟩, wide, H⟩
  have i := fun v => (nonempty P v).some
  have mem : ∀ v (g : K.toSubgroup), ↑g ∈ (fr.place (e ⟨v, i v⟩)).D → ∃ s, P.loc v s = g := fun v g => by
    rw [Frame.place, h.base, ← B.place_eq, B.mem_D]
    exact fun ⟨s, e⟩ => ⟨⟨s, (P.fld _ s).2 (e ▸ g.2)⟩, Subtype.ext e⟩
  choose a' ha using fun v => mem v _ (loc _).1
  choose b' hb using fun v => mem v _ (loc _).2
  obtain ⟨N, N0, hF⟩ := hF a' b'
  refine ⟨N, N0, fun T hT k => ?_⟩
  obtain ⟨d, hd⟩ := P.exists_isDets W hK hT
  obtain ⟨F, form, val⟩ := hF 1 T isBranch_one (wide_mono wide hT k) (fun _ _ _ _ => rfl) d hd
  obtain ⟨δ, -, H⟩ := H T hT d hd
  obtain ⟨y, q⟩ : P.den W T a' b' ∣ fr.den W a b T := by
    rw [Frame.den, ← e.prod_comp, Fintype.prod_sigma]
    refine Finset.prod_dvd_prod_of_dvd _ _ fun v _ => dvd_trans ?_ (Finset.dvd_prod_of_mem _ (Finset.mem_univ (i v)))
    rw [ha, hb]
  rw [q, mul_pow]
  exact ⟨_, isZeta_mul (H F _ form val) _⟩

end ArtinSoluble.L.CharacterCase.BlochKatoMultivector
