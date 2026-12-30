import Gln.ArtinConjecture.GaloisFields.Statements.LocalConstants.Propositions
import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.SatakeData.WeakTransfers
set_option autoImplicit false
open NumberField IsDedekindDomain
noncomputable section
namespace ArtinGaloisProofs.ExactTransferOfEqualFamilies
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.LocalGlobalCompatibilityInputs ArtinGalois.E
open LocalCorrespondence (lf WD)

theorem dim_eq {F : Type} [Field F] [NumberField F] {X θ : Fam F}
    (h : ∀ v, (X.fin v).tr = (θ.fin v).tr) : X.n = θ.n := by
  obtain ⟨P, hP⟩ := Ideal.exists_maximal (𝓞 F)
  let v : RamanujanSelberg.Pl F := ⟨P, hP.isPrime, Ring.ne_bot_of_isMaximal_of_not_isField hP (RingOfIntegers.not_isField F)⟩
  have e := congrFun (h v) 1
  simp only [WD.tr, map_one, Matrix.trace_one, Fintype.card_fin] at e
  exact_mod_cast e

theorem iso_cast (hb : SmallIsoOfTraceEq) {x : LocalCorrespondence.LF} {n m : ℕ} (h : n = m) {U : WD x n} {V : WD x m}
    (hU : SmallF U) (hV : SmallF V) (e : U.tr = V.tr) : (h ▸ U : WD x m).Iso V := by
  subst h
  exact hb _ _ U V hU hV e

theorem familyIso_of_small_of_sameSemisimplification (hb : SmallIsoOfTraceEq) {F : Type} [Field F] [NumberField F] {X θ : Fam F}
    (hX : Small X) (hθ : Small θ) (h : SameSemisimplification X θ) : IsLocallyIsomorphicFamily X θ :=
  ⟨h.2, dim_eq h.1, fun v => iso_cast hb _ (hX.1 v) (hθ.1 v) (h.1 v)⟩

theorem isSum_single {F : Type} [Field F] [NumberField F] {f : RamanujanSelberg.Form F} (h : Sph f.φ) :
    IsSum (single f) := ⟨fun _ => rfl, fun _ => h⟩

theorem main (hm : Main) (ho : Ops) (hb : SmallIsoOfTraceEq) : ExactOf := by
  intro F K _ _ _ _ _
  obtain ⟨hEx, hKeep, -⟩ := ho
  constructor
  · intro f S hw hf
    refine ⟨hw, fun a ε r hL => ?_⟩
    obtain ⟨φ, θ, X, hφ, hI, hX, he⟩ := hf a ε r hL
    have hφS : OfSum r (single f) φ := ((hEx a ε r hL K K).2.2.2.2.2 f φ).2 hφ
    have sφ := hm.small a ε r hL K _ φ (isSum_single hw.1) hφS
    have sX := hm.small a ε r hL F S X ((ArtinGalois.Pair.weakTransferIffDataEq_holds F K).2.2.1 f S hw) hX
    have sθ := ((hKeep a ε r hL F K).1 φ θ hI).1 sφ
    exact ⟨φ, θ, hφ, hI, (((hEx a ε r hL F F).2.2.1 X θ X X).2.2 (familyIso_of_small_of_sameSemisimplification hb sX sθ he)).2.2.2 S hX⟩
  · intro f S hw hf
    refine ⟨hw, fun a ε r hL => ?_⟩
    obtain ⟨φ, θ, X, hφ, hR, hX, he⟩ := hf a ε r hL
    have hφS : OfSum r (single f) φ := ((hEx a ε r hL F F).2.2.2.2.2 f φ).2 hφ
    have sφ := hm.small a ε r hL F _ φ (isSum_single hw.1) hφS
    have sX := hm.small a ε r hL K S X ((ArtinGalois.Pair.weakTransferIffDataEq_holds F K).2.2.2 f S hw) hX
    have sθ := ((hKeep a ε r hL F K).2.1 φ θ hR).1 sφ
    exact ⟨φ, θ, hφ, hR, (((hEx a ε r hL K K).2.2.1 X θ X X).2.2 (familyIso_of_small_of_sameSemisimplification hb sX sθ he)).2.2.2 S hX⟩

end ArtinGaloisProofs.ExactTransferOfEqualFamilies

theorem ArtinGalois.EN.nExactOf_holds : ArtinGalois.EN.NExactOf := by
  unfold ArtinGalois.EN.NExactOf
  exact fun hm _ ho hb => ArtinGaloisProofs.ExactTransferOfEqualFamilies.main hm ho hb
