import Gln.AnabelianGeometry.ReciprocityLaw.DeRham.GlobalStatements
import Gln.AnabelianGeometry.ReciprocityLaw.DeRham.Restriction
import Gln.AnabelianGeometry.ReciprocityLaw.HodgeTateWeights.FillingLayers

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.DeRham
open NumberField Filter

variable {p : ℕ} [Fact p.Prime] {P : DeRhamRing p}

theorem isDeRham_of_filtration (approximation : Approximation) (homology : HomologyIsSum)
    (sums : SumsAreDeRham P) (limit : LimitIsDeRham P) (filtered : FilteredIsDeRham P) (hp : p ≠ 2)
    {N : ℕ} {G : OpenSubgroup (LocalGroup p)} {τ : LocalRep p N} (hτ : IsRep G τ)
    (hT : IsHodgeTate τ) (hF : HasFiltration IsCurveRep τ) : P.IsDeRham τ := by
  obtain ⟨V₁, r, n, τ', q, hC, h⟩ := hF
  refine filtered N G τ hτ hT ⟨V₁, r, n, τ', q, fun i => ?_, h⟩
  obtain ⟨G', hG', hε⟩ := approximation p _ _ hp (hC i)
  refine ⟨⟨G', hG'⟩, fun hT' => limit _ G' _ hG' hT' fun ε h0 => ?_⟩
  obtain ⟨L, _, _, ρ, e, hρ, hg⟩ := hε ε h0
  obtain ⟨s, A, hA⟩ := homology L p _ ρ hρ
  refine ⟨localRep ρ e, isRep_localRep ρ e fun g h => (hg g h).imp fun _ => And.left,
    sums L _ s ρ A hA e, fun g h => ?_⟩
  obtain ⟨σ, hσ, hlt⟩ := hg g h
  rwa [localRep_eq ρ hσ]

theorem abelianOfWeights_of (layers : Step.LayersExist) (basis : Step.AbelianOfBasis)
    (fillings : Weights.FillingsExist) (filtration : FiltrationOfWeights) (duality : PoincareDuality)
    (approximation : Approximation) (homology : HomologyIsSum)
    (ring : ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 → ∃ P : DeRhamRing p,
      SumsAreDeRham P ∧ LimitIsDeRham P ∧ FilteredIsDeRham P ∧ AbelianOfDeRham P) :
    Step.AbelianOfWeights := by
  intro K _ _ X p _ hX hp hW hram hfin
  obtain ⟨P, sums, limit, filtered, abelian⟩ := ring p hp
  refine basis K X p hX fun R => ?_
  obtain ⟨Y, X', hR, ⟨F⟩, hX'⟩ := fillings K X hX R
  obtain ⟨V⟩ := (layers K X hX).2 Y p
  let V' : X'.topLevel.Layer p := Weights.Filling.topLayer F V
  obtain ⟨hN, hdual⟩ := duality Y.L X' p V' hp hX'
  refine ⟨Y, V, hR, abelian Y.L V.N V.ρ (hram Y V) hdual (hfin Y V) fun e => ?_⟩
  obtain ⟨w, hpw, hw⟩ := exists_place e
  have hWw : X'.WeightsAt w := (Weights.fillingsInherit K X hX Y X' F).weights w
    ⟨w.under (𝓞 K), hW _ (by simpa using hpw), ⟨rfl⟩⟩
  obtain ⟨htop, h0, h1⟩ : HodgeTateZeroOne V.ρ ((algebraMap (PadicAlgCl p) ℂ_[p]).comp e) :=
    hWw p X'.topLevel V' ((algebraMap (PadicAlgCl p) ℂ_[p]).comp e)
      (fun x hx => (PadicComplex.norm_extends p _).trans_lt (hw x hx)) hN
  have hle := hodgeTatePart_le V.ρ e
  obtain ⟨G, res, hres, -⟩ := exists_decomposition e
  refine ⟨isDeRham_of_filtration approximation homology sums limit filtered hp
    (isRep_localRep V.ρ e fun g hg => ⟨_, hres ⟨g, hg⟩⟩)
    (top_unique (htop.ge.trans (sup_le_sup (hle 0) (hle 1))))
    (filtration Y.L X' p V' e w hp hX' hw hWw), fun i hi => ?_⟩
  interval_cases i
  exacts [ne_bot_of_le_ne_bot h0 (hle 0), ne_bot_of_le_ne_bot h1 (hle 1)]

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.DeRham
