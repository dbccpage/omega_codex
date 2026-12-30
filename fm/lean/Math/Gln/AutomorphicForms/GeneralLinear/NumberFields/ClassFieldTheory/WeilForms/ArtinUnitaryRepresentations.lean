import Gln.AutomorphicForms.GeneralLinear.NumberFields.ClassFieldTheory.WeilForms.Lemmas
import Gln.AutomorphicForms.GeneralLinear.Assembly.Artin.Frobenius

open NumberField Filter RamanujanSelberg Matrix
open GaussianFoundations.Motives (Qbar)
open scoped Classical

noncomputable section
namespace GeneralLinearForms.WeilForms
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Local GeneralLinearForms.Twisted

namespace WeilUnitaryRepresentations
def none (K : Type) [Field K] [NumberField K] : Datum K K where
  ι := Empty
  E _ := K
  X _ := Gal(K/K)
  em k := k.elim
  embeddingEquivariant k := k.elim
  f k := k.elim
  δ k := k.elim
  has k := k.elim

theorem under {K N : Type} [Field K] [NumberField K] [Field N] [NumberField N] [Algebra K N] (Q : Pl N) (v : Pl K)
    (h : ∀ x, algebraMap (𝓞 K) (𝓞 N) x ∈ Q.asIdeal ↔ x ∈ v.asIdeal) : Q.under (𝓞 K) = v := IsDedekindDomain.HeightOneSpectrum.ext (Ideal.ext h)
end WeilUnitaryRepresentations

theorem s_artinWeil : St_artinWeil := by
  intro F R A K _ _ i L m r
  obtain ⟨S, hS, L⟩ := (L (WeilUnitaryRepresentations.none K)).lift
  let π : F.WeilFormLGroup (WeilUnitaryRepresentations.none K) i →ₜ* F.H i :=
    { toFun G := ⟨G.1.2, Pre.Over.mem G.2⟩
      map_one' := rfl
      map_mul' _ _ := rfl
      continuous_toFun := (Pre.continuous_weilFormLGroup_iff.1 continuous_id).2.subtype_mk _ }
  let s : F.H i → F.WeilFormLGroup (WeilUnitaryRepresentations.none K) i := fun w => ⟨(1, w), Pre.over_one.2 w.2⟩
  obtain ⟨Y, γ, l, c⟩ := L m (r.comp π)
  refine ⟨Y, γ, l.has.1, l.has.2, c.trans (and_congr_right fun _ => forall_congr' fun X => imp_congr_left ⟨fun h w => ?_, fun h G _ => h _⟩),
    fun e g w h => l.inf e g (s w) ⟨⟨fun y => ?_, fun k => k.elim⟩, h⟩, fun p e w => ⟨fun g h => l.fin p e g (s w) ⟨⟨fun y => ?_, fun k => k.elim⟩, h⟩, fun v hv h b => ?_⟩⟩
  · obtain ⟨G, hG, e⟩ := hS w w.2
    exact (show π G = w from Subtype.ext e) ▸ h G hG
  · exact (congrArg e (Pre.mem_H.1 w.2 y)).symm.trans (h.1 _)
  · exact (congrArg e (Pre.mem_H.1 w.2 y)).symm.trans (h.1 _)
  · obtain ⟨σ, hσ⟩ := (s_fr K K).ex v
    have u := WeilUnitaryRepresentations.under v v fun _ => .rfl
    have := l.sat p e v (s w) ⟨hv, ⟨fun k => k.elim, fun k => k.elim, by rw [pow_one, Subsingleton.elim (SemidirectProduct.right _) σ]; exact hσ, fun k => k.elim⟩, by rwa [u]⟩ b
    rw [u] at this
    exact this.trans (and_congr_right fun _ => ⟨fun h u hu => h (s u) ⟨rfl, hu⟩, fun h I hI => h _ hI.2⟩)

end GeneralLinearForms.WeilForms
