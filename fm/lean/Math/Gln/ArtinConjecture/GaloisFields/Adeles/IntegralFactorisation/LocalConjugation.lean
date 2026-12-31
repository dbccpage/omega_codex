import Gln.ArtinConjecture.GaloisFields.Adeles.IntegralFactorisation.LocalContinuity
import Gln.ArtinConjecture.GaloisFields.LFunctions.SatakePowerSums.ConjugatePlaces
import Gln.ArtinConjecture.GaloisFields.Adeles.Conjugation.Main
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open NumberField IsDedekindDomain Filter Topology Complex MeasureTheory Matrix
open NumberField.InfinitePlace.Completion
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.GlobalIntegralFactorisation
open ArtinGalois.AutomorphicHeckeAnalysis.AntiInvariantHaarMeasure
open DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.EllipticWhittakerLocal ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.SliceCentralCharacter ArtinGalois.BaseChangeLemmaOfInputs ArtinGalois.AutomorphicHeckeAnalysis.Sx ArtinGalois.AutomorphicHeckeAnalysis
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

variable {k : Fld} [NumberField k] [IsCMField k]

theorem adeleOfParts_add_add (a a' : InfiniteAdeleRing k) (b b' : FiniteAdeleRing (𝓞 k) k) :
    mkA (a + a') (b + b') = mkA a b + mkA a' b' := rfl

theorem adeleOfParts_neg (a : InfiniteAdeleRing k) (b : FiniteAdeleRing (𝓞 k) k) : mkA (-a) (-b) = - mkA a b := rfl

theorem adeleOfParts_zero : mkA (0 : InfiniteAdeleRing k) (0 : FiniteAdeleRing (𝓞 k) k) = 0 := rfl

theorem adeleSingle_snd_self (w : RamanujanSelberg.Pl k) (y : w.adicCompletion k) : (ArtinGalois.AutomorphicHeckeAnalysis.Fg.singleTerm₂ w y).2 w = y :=
  RestrictedProduct.single_eq_same _ w y

theorem adeleSingle_snd_of_ne {w p : RamanujanSelberg.Pl k} (y : w.adicCompletion k) (h : p ≠ w) : (ArtinGalois.AutomorphicHeckeAnalysis.Fg.singleTerm₂ w y).2 p = 0 :=
  RestrictedProduct.single_eq_of_ne _ y h

theorem adeleSingle_snd_of_eq {w p : RamanujanSelberg.Pl k} (y : FiniteAdeleRing (𝓞 k) k) (h : p = w) :
    (ArtinGalois.AutomorphicHeckeAnalysis.Fg.singleTerm₂ w (y w)).2 p = y p := by
  subst h; exact adeleSingle_snd_self p _

def HasLocalConjugation (g : GlobalChoices k) : Prop := (∀ x : RamanujanSelberg.Ad k, x.1 = 0 → (g.c x).1 = 0) ∧
  (∀ w : RamanujanSelberg.Pl k, ∃ τ : (conjOf w).adicCompletion k →+* w.adicCompletion k, (∀ y, ‖τ y‖ = ‖y‖) ∧
    ∀ x : RamanujanSelberg.Ad k, (g.c x).2 w = τ (x.2 (conjOf w))) ∧
  (∀ v h (x : RamanujanSelberg.Ad k), (g.c x).2 (g.Qi v h).w = (g.Qi v h).σ (x.2 (g.Qi v h).w))

theorem cl_of (hL : ArtinGalois.AutomorphicHeckeAnalysis.Fg.ConjLoc) (g : GlobalChoices k) : HasLocalConjugation g := by
  obtain ⟨-, h1, h2, h3, -⟩ := hL ArtinGalois.BaseChangeLemmaOfInputs.tConj_holds k g
  exact ⟨h1, fun w => by obtain ⟨τ, -, hn, -, hx⟩ := h2 w; exact ⟨τ, hn, hx⟩, h3⟩

theorem exists_isometry_component_eq_neg_of_antiInvariant {g : GlobalChoices k} (hcl : HasLocalConjugation g) {z : FiniteAdeleRing (𝓞 k) k} (hz : z ∈ AntiInvariantFiniteAdeles g) (p : RamanujanSelberg.Pl k) :
    ∃ τ : (conjOf p).adicCompletion k →+* p.adicCompletion k, (∀ y, ‖τ y‖ = ‖y‖) ∧ z p = - τ (z (conjOf p)) := by
  obtain ⟨τ, hn, hx⟩ := hcl.2.1 p
  refine ⟨τ, hn, ?_⟩
  have h := congrArg (fun x : RamanujanSelberg.Ad k => x.2 p) (show g.c (mkA 0 z) = - mkA 0 z from hz)
  rw [hx] at h
  have h' : τ (z (conjOf p)) = - z p := h
  rw [h', neg_neg]

theorem norm_component_eq_conjOf_of_antiInvariant {g : GlobalChoices k} (hcl : HasLocalConjugation g) {z : FiniteAdeleRing (𝓞 k) k} (hz : z ∈ AntiInvariantFiniteAdeles g) (p : RamanujanSelberg.Pl k) :
    ‖z p‖ = ‖z (conjOf p)‖ := by
  obtain ⟨τ, hn, he⟩ := exists_isometry_component_eq_neg_of_antiInvariant hcl hz p
  rw [he, norm_neg, hn]

theorem sigma_component_eq_neg_of_antiInvariant {g : GlobalChoices k} (hcl : HasLocalConjugation g) {z : FiniteAdeleRing (𝓞 k) k} (hz : z ∈ AntiInvariantFiniteAdeles g) (v : (places k).V)
    (h : ¬ (places k).split v) : (g.Qi v h).σ (z (g.Qi v h).w) = - z (g.Qi v h).w := by
  have e := congrArg (fun x : RamanujanSelberg.Ad k => x.2 (g.Qi v h).w) (show g.c (mkA 0 z) = - mkA 0 z from hz)
  rw [hcl.2.2 v h] at e
  exact e

theorem comp_eq {g : GlobalChoices k} {p : RamanujanSelberg.Pl k} {τ : (conjOf p).adicCompletion k →+* p.adicCompletion k}
    (hx : ∀ x : RamanujanSelberg.Ad k, (g.c x).2 p = τ (x.2 (conjOf p))) {z : FiniteAdeleRing (𝓞 k) k} (hz : z ∈ AntiInvariantFiniteAdeles g) :
    z p = - τ (z (conjOf p)) := by
  have h := congrArg (fun x : RamanujanSelberg.Ad k => x.2 p) (show g.c (mkA 0 z) = - mkA 0 z from hz)
  rw [hx] at h
  have h' : τ (z (conjOf p)) = - z p := h
  rw [h', neg_neg]

theorem not_split {v : (places k).V} (h : ¬ (places k).split v) : conjOf v.1 = v.1 := not_not.1 h

theorem local_part_reconstruct_split {g : GlobalChoices k} (hcl : HasLocalConjugation g) {z : FiniteAdeleRing (𝓞 k) k} (hz : z ∈ AntiInvariantFiniteAdeles g) (v : (places k).V)
    (h : (places k).split v) :
    ArtinGalois.AutomorphicHeckeAnalysis.Fg.componentAbovePlace v (mkA 0 z) = ArtinGalois.AutomorphicHeckeAnalysis.Fg.singleTerm₂ (g.Qs v h).w (z (g.Qs v h).w) -
      g.c (ArtinGalois.AutomorphicHeckeAnalysis.Fg.singleTerm₂ (g.Qs v h).w (z (g.Qs v h).w)) := by
  rw [(g.hs v h).1]
  unfold ArtinGalois.AutomorphicHeckeAnalysis.Fg.componentAbovePlace
  rw [if_neg h, sub_eq_add_neg]
  congr 1
  refine Prod.ext ?_ ?_
  · show (0 : InfiniteAdeleRing k) = -(g.c (ArtinGalois.AutomorphicHeckeAnalysis.Fg.singleTerm₂ v.1 (z v.1))).1
    rw [hcl.1 _ rfl, neg_zero]
  · refine Subtype.ext (funext fun p => ?_)
    obtain ⟨τ, -, hx⟩ := hcl.2.1 p
    show (ArtinGalois.AutomorphicHeckeAnalysis.Fg.singleTerm₂ (conjOf v.1) (z (conjOf v.1))).2 p = -((g.c (ArtinGalois.AutomorphicHeckeAnalysis.Fg.singleTerm₂ v.1 (z v.1))).2 p)
    rw [hx]
    by_cases hp : p = conjOf v.1
    · have hcp : conjOf p = v.1 := by rw [hp, ArtinGaloisProofs.g1true.conjOf_conjOf]
      rw [adeleSingle_snd_of_eq z hp, adeleSingle_snd_of_eq z hcp]
      exact comp_eq hx hz
    · have hcp : conjOf p ≠ v.1 := fun e => hp (by rw [← e, ArtinGaloisProofs.g1true.conjOf_conjOf])
      rw [adeleSingle_snd_of_ne _ hp, adeleSingle_snd_of_ne _ hcp, map_zero, neg_zero]

theorem local_part_reconstruct_inert {g : GlobalChoices k} (hcl : HasLocalConjugation g) {z : FiniteAdeleRing (𝓞 k) k} (hz : z ∈ AntiInvariantFiniteAdeles g) (v : (places k).V)
    (h : ¬ (places k).split v) :
    ArtinGalois.AutomorphicHeckeAnalysis.Fg.componentAbovePlace v (mkA 0 z) = ArtinGalois.AutomorphicHeckeAnalysis.Fg.singleTerm₂ (g.Qi v h).w
      ((g.Qi v h).δv * (g.Qi v h).e.f (rho (g.Qi v h) (z (g.Qi v h).w))) := by
  rw [emb_rho _ _ (sigma_component_eq_neg_of_antiInvariant hcl hz v h), (g.hi v h).1]
  unfold ArtinGalois.AutomorphicHeckeAnalysis.Fg.componentAbovePlace
  rw [if_pos (not_split h)]
  rfl

theorem placesAbove_ne_of_ne {v v' : (places k).V} (h : v ≠ v') :
    v'.1 ≠ v.1 ∧ v'.1 ≠ conjOf v.1 ∧ conjOf v'.1 ≠ v.1 ∧ conjOf v'.1 ≠ conjOf v.1 := by
  have h1 : v'.1 ≠ v.1 := fun e => h (Subtype.ext e).symm
  have h2 : v'.1 ≠ conjOf v.1 := by
    intro e
    have hc : Chosen (conjOf v.1) := e ▸ v'.2
    exact h1 (e.trans (ArtinGaloisProofs.g1true.conjOf_of_chosen v.2 hc))
  refine ⟨h1, h2, fun e => h2 (by rw [← e, ArtinGaloisProofs.g1true.conjOf_conjOf]), fun e => h1 ?_⟩
  have := congrArg conjOf e
  rwa [ArtinGaloisProofs.g1true.conjOf_conjOf, ArtinGaloisProofs.g1true.conjOf_conjOf] at this

theorem exists_place_eq_or_eq_conjOf (p : RamanujanSelberg.Pl k) : ∃ v : (places k).V, p = v.1 ∨ p = conjOf v.1 := by
  rcases ArtinGaloisProofs.g1true.chosen_or p with hp | hp
  · exact ⟨⟨p, hp⟩, Or.inl rfl⟩
  · exact ⟨⟨conjOf p, hp⟩, Or.inr (ArtinGaloisProofs.g1true.conjOf_conjOf p).symm⟩

theorem cc (g : GlobalChoices k) (x : RamanujanSelberg.Ad k) : g.c (g.c x) = x := (ArtinGalois.BaseChangeLemmaOfInputs.tConj_holds k g.c g.hc).1 x

def splitPlaceEmbedding (g : GlobalChoices k) (ι : Type) (v : (places k).V) (h : (places k).split v) (y : ι → (g.Qs v h).x.K) : ι → RamanujanSelberg.Ad k :=
  fun a => ArtinGalois.AutomorphicHeckeAnalysis.Fg.singleTerm₂ (g.Qs v h).w (y a) - g.c (ArtinGalois.AutomorphicHeckeAnalysis.Fg.singleTerm₂ (g.Qs v h).w (y a))
def inertPlaceEmbedding (g : GlobalChoices k) (ι : Type) (v : (places k).V) (h : ¬ (places k).split v) (b : ι → (g.Qi v h).y.K) : ι → RamanujanSelberg.Ad k :=
  fun a => ArtinGalois.AutomorphicHeckeAnalysis.Fg.singleTerm₂ (g.Qi v h).w ((g.Qi v h).δv * (g.Qi v h).e.f (b a))

theorem fst_zero_eq {x : RamanujanSelberg.Ad k} (h : x.1 = 0) : mkA 0 x.2 = x := Prod.ext h.symm rfl

theorem splitPlaceEmbedding_fst {g : GlobalChoices k} (hcl : HasLocalConjugation g) (ι : Type) (v : (places k).V) (h : (places k).split v)
    (y : ι → (g.Qs v h).x.K) (a : ι) : (splitPlaceEmbedding g ι v h y a).1 = 0 := by
  show (ArtinGalois.AutomorphicHeckeAnalysis.Fg.singleTerm₂ (g.Qs v h).w (y a)).1 - (g.c (ArtinGalois.AutomorphicHeckeAnalysis.Fg.singleTerm₂ (g.Qs v h).w (y a))).1 = 0
  rw [hcl.1 _ rfl]
  exact sub_zero _

theorem splitPlaceEmbedding_snd_mem_antiInvariant {g : GlobalChoices k} (hcl : HasLocalConjugation g) (ι : Type) (v : (places k).V) (h : (places k).split v)
    (y : ι → (g.Qs v h).x.K) (a : ι) : (splitPlaceEmbedding g ι v h y a).2 ∈ AntiInvariantFiniteAdeles g := by
  show g.c (mkA 0 (splitPlaceEmbedding g ι v h y a).2) = - mkA 0 (splitPlaceEmbedding g ι v h y a).2
  rw [fst_zero_eq (splitPlaceEmbedding_fst hcl ι v h y a)]
  unfold splitPlaceEmbedding
  rw [map_sub, cc, neg_sub]

theorem inertPlaceEmbedding_fst (g : GlobalChoices k) (ι : Type) (v : (places k).V) (h : ¬ (places k).split v)
    (b : ι → (g.Qi v h).y.K) (a : ι) : (inertPlaceEmbedding g ι v h b a).1 = 0 := rfl

theorem sig_emb {F' k' : Type} [Field F'] [NumberField F'] [Field k'] [NumberField k'] [Algebra F' k'] {G : Glob F' k'}
    (Q : QL G) (b : Q.y.K) : Q.σ (Q.δv * Q.e.f b) = - (Q.δv * Q.e.f b) := by
  rw [map_mul, sigma_delta_eq_neg, (Q.fix _).2 ⟨b, rfl⟩, neg_mul]

theorem inertPlaceEmbedding_snd_mem_antiInvariant {g : GlobalChoices k} (hcl : HasLocalConjugation g) (ι : Type) (v : (places k).V) (h : ¬ (places k).split v)
    (b : ι → (g.Qi v h).y.K) (a : ι) : (inertPlaceEmbedding g ι v h b a).2 ∈ AntiInvariantFiniteAdeles g := by
  show g.c (mkA 0 (inertPlaceEmbedding g ι v h b a).2) = - mkA 0 (inertPlaceEmbedding g ι v h b a).2
  rw [fst_zero_eq (inertPlaceEmbedding_fst g ι v h b a)]
  refine Prod.ext ?_ (Subtype.ext (funext fun p => ?_))
  · show (g.c (inertPlaceEmbedding g ι v h b a)).1 = -(0 : InfiniteAdeleRing k)
    rw [hcl.1 _ rfl, neg_zero]
  · show (g.c (inertPlaceEmbedding g ι v h b a)).2 p = -((inertPlaceEmbedding g ι v h b a).2 p)
    have hw : (g.Qi v h).w = v.1 := (g.hi v h).1
    by_cases hp : p = (g.Qi v h).w
    · subst hp
      rw [hcl.2.2 v h]
      unfold inertPlaceEmbedding
      rw [adeleSingle_snd_self]
      exact sig_emb _ _
    · obtain ⟨τ, -, hx⟩ := hcl.2.1 p
      have hcp : conjOf p ≠ (g.Qi v h).w := by
        intro e
        apply hp
        rw [← ArtinGaloisProofs.g1true.conjOf_conjOf p, e, hw, not_split h]
      rw [hx]
      unfold inertPlaceEmbedding
      rw [adeleSingle_snd_of_ne _ hcp, adeleSingle_snd_of_ne _ hp, map_zero, neg_zero]

theorem splitPlaceEmbedding_snd_apply_self {g : GlobalChoices k} (hcl : HasLocalConjugation g) (ι : Type) (v : (places k).V) (h : (places k).split v)
    (y : ι → (g.Qs v h).x.K) (a : ι) : (splitPlaceEmbedding g ι v h y a).2 (g.Qs v h).w = y a := by
  obtain ⟨τ, -, hx⟩ := hcl.2.1 (g.Qs v h).w
  have hc : conjOf (g.Qs v h).w ≠ (g.Qs v h).w := by rw [(g.hs v h).1]; exact h
  show (ArtinGalois.AutomorphicHeckeAnalysis.Fg.singleTerm₂ (g.Qs v h).w (y a)).2 (g.Qs v h).w - (g.c (ArtinGalois.AutomorphicHeckeAnalysis.Fg.singleTerm₂ (g.Qs v h).w (y a))).2 (g.Qs v h).w = y a
  rw [hx, adeleSingle_snd_self, adeleSingle_snd_of_ne _ hc, map_zero, sub_zero]

theorem splitPlaceEmbedding_snd_apply_of_ne {g : GlobalChoices k} (hcl : HasLocalConjugation g) (ι : Type) (v : (places k).V) (h : (places k).split v)
    (y : ι → (g.Qs v h).x.K) (a : ι) {p : RamanujanSelberg.Pl k} (h1 : p ≠ v.1) (h2 : p ≠ conjOf v.1) :
    (splitPlaceEmbedding g ι v h y a).2 p = 0 := by
  obtain ⟨τ, -, hx⟩ := hcl.2.1 p
  have hw : (g.Qs v h).w = v.1 := (g.hs v h).1
  have hc : conjOf p ≠ (g.Qs v h).w := by
    rw [hw]; intro e; apply h2; rw [← e, ArtinGaloisProofs.g1true.conjOf_conjOf]
  show (ArtinGalois.AutomorphicHeckeAnalysis.Fg.singleTerm₂ (g.Qs v h).w (y a)).2 p - (g.c (ArtinGalois.AutomorphicHeckeAnalysis.Fg.singleTerm₂ (g.Qs v h).w (y a))).2 p = 0
  rw [hx, adeleSingle_snd_of_ne _ (hw ▸ h1), adeleSingle_snd_of_ne _ hc, map_zero, sub_zero]

theorem inertPlaceEmbedding_snd_apply_self (g : GlobalChoices k) (ι : Type) (v : (places k).V) (h : ¬ (places k).split v)
    (b : ι → (g.Qi v h).y.K) (a : ι) :
    (inertPlaceEmbedding g ι v h b a).2 (g.Qi v h).w = (g.Qi v h).δv * (g.Qi v h).e.f (b a) := adeleSingle_snd_self _ _

theorem inertPlaceEmbedding_snd_apply_of_ne (g : GlobalChoices k) (ι : Type) (v : (places k).V) (h : ¬ (places k).split v)
    (b : ι → (g.Qi v h).y.K) (a : ι) {p : RamanujanSelberg.Pl k} (h1 : p ≠ v.1) : (inertPlaceEmbedding g ι v h b a).2 p = 0 :=
  adeleSingle_snd_of_ne _ ((g.hi v h).1 ▸ h1)

end ArtinGaloisProofs.GlobalIntegralFactorisation
