import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ArtinSchreierGenus.Statement02
import Gln.AnabelianGeometry.Foundations.Curves.ArtinSchreierGenus.TotallyRamified
import Gln.AnabelianGeometry.Foundations.Curves.ArtinSchreierGenus.UnipotentAutomorphism
import Gln.AnabelianGeometry.Foundations.Curves.ArtinSchreierGenus.GenusBound
import Gln.AnabelianGeometry.Foundations.Curves.ArtinSchreierGenus.ArtinSchreierExtension
import Gln.AnabelianGeometry.Foundations.Curves.GenericPoint.FiniteExtension
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties
import Gln.AnabelianGeometry.Foundations.Valuations.FundamentalIdentity.Main
import Gln.AnabelianGeometry.Foundations.Curves.FixedPlaces.PlaceCount
noncomputable section
open Classical
namespace PadicSections.G.RegularFunctionConstant
open PadicSections.B PadicSections.G.PoleData PadicSections.G.ArtinSchreierGenusStatement02

theorem const_of_reg {k F : Type} [Field k] [Field F] [Algebra k F]
    (h1 : Module.finrank k (LSp (0 : HDiv k F)) = 1) (a : F) (ha : ∀ Q : HPlace k F, a ∈ Q.1) :
    ∃ c : k, algebraMap k F c = a := by
  have hreg : ∀ b : F, (∀ Q : HPlace k F, b ∈ Q.1) → b ∈ LSp (0 : HDiv k F) := fun b hb =>
    Submodule.subset_span (fun Q s _ => by
      rw [Finsupp.zero_apply, neg_zero, zpow_zero]
      exact (ValuationSubring.valuation_le_one_iff _ _).2 (hb Q))
  let o : LSp (0 : HDiv k F) := ⟨1, hreg 1 (fun Q => Q.1.one_mem)⟩
  have ho : o ≠ 0 := fun h => one_ne_zero (congrArg Subtype.val h)
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' o ho).1 h1 ⟨a, hreg a ha⟩
  refine ⟨c, ?_⟩
  have := congrArg Subtype.val hc
  simpa [o, Algebra.smul_def] using this

theorem artinSchreier_gCore_holds : ArtinSchreierGenusGeTwo := by
  intro p k F X _ _ _ _ _ _ _ _ V f z hp hk hF hf hz g hg
  have : Fact p.Prime := ⟨hp⟩
  have : CharP F p := charP_of_injective_algebraMap (algebraMap k F).injective p
  obtain ⟨hreg, n, hn, hpn, hpole⟩ := hf
  obtain ⟨hfd, hsep, hle, hγ⟩ := PadicSections.G.ArtinSchreierAlgebraic.as_alg f z hz
  have hE : IsFunField k (IntermediateField.adjoin F ({z} : Set X)) := PadicSections.G.isFunField_of_finiteDimensional₅ hF
  obtain ⟨-, hunifF, hdivF, hL0F, -, hdegF, -⟩ := PadicSections.V.CBaseT_base k F hF
  obtain ⟨-, hunifE, hdivE, -, -, hdegE, -⟩ := PadicSections.V.CBaseT_base k _ hE
  have hextAll : ∀ Q : HPlace k F, ∃ Q' : HPlace k (IntermediateField.adjoin F ({z} : Set X)),
      Q'.1.comap (algebraMap F _) = Q.1 := fun Q => PadicSections.G.exists_place_comap_eq₆ Q
  obtain ⟨-, hfund⟩ := PadicSections.G.fundamentalIdentityRamification_holds k F _ hF hfd hsep
  obtain ⟨S, e, hmem, hram, hsum⟩ := hfund V
  have hzE : IntermediateField.AdjoinSimple.gen F z ^ p - IntermediateField.AdjoinSimple.gen F z =
      algebraMap F (IntermediateField.adjoin F ({z} : Set X)) f := Subtype.ext (by simp [hz])
  obtain ⟨hdeg, W, hW, huniq, hWv⟩ := PadicSections.G.TotallyRamified.uniq hp V f n (by omega) hpn hpole
    (hunifF V) hunifE hdivE (hextAll V)
    ⟨S, e, hmem, fun W hW => ⟨(hram W hW).1, (hram W hW).2.2⟩, hsum⟩ hle _ hzE
  obtain ⟨γ, hγz, hγp⟩ := hγ hdeg
  obtain ⟨t, ht⟩ := hunifF V
  obtain ⟨t', ht'⟩ := hunifE W
  obtain ⟨hram', hzv⟩ := hWv t t' ht ht'
  exact PadicSections.G.GenusLowerBound.genus_ge V W hW huniq hunifE hp ht ht' hram' hdivF (const_of_reg hL0F)
    hextAll hn hpn hzv γ hγz (PadicSections.G.AutomorphismFixedField.fix_base hp hdeg γ _ hγz)
    (PadicSections.G.AutomorphismFixedField.nil γ hγp) (hdegF V) (hdegE W) hg

end PadicSections.G.RegularFunctionConstant
