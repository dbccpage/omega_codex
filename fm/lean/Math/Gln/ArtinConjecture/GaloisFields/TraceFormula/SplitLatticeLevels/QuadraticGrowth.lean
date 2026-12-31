import Gln.ArtinConjecture.GaloisFields.PadicGroups.LocalIdentity.UnitaryCentralCharacter
import Gln.ArtinConjecture.GaloisFields.TraceFormula.SplitLatticeLevels.RapidGrowth
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Filter
open scoped Classical ComplexConjugate Topology
noncomputable section
namespace ArtinGaloisProofs.InertSplitLevel
open LocalCorrespondence LocalCorrespondence.LF ArtinGalois.EllipticWhittakerLocal ArtinGalois.EllipticWhittakerLocal.QL ArtinGalois.EllipticWhittakerLocal.QS
open ArtinGaloisProofs.InertSplitRootExchange (core q_gt lam_ne scalarFactor_ne_zero scalarFactor_mul split_scalarFactor_ne_zero split_scalarFactor_mul)

def lev (N L : ℕ) : ℕ → ℕ
  | 0 => 2 * L + N
  | i + 1 => 2 * lev N L i + (2 * L + N)

theorem lev_zero (N L : ℕ) : lev N L 0 = 2 * L + N := rfl

theorem lev_succ (N L i : ℕ) : lev N L (i + 1) = 2 * lev N L i + (2 * L + N) := rfl

variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k] {G : Glob F k}

theorem inert (h1 : InertUnfoldingQuadraticLatticeGrowth (F := F) (k := k)) (h3 : InertFoldingCoprime (F := F) (k := k)) (h4 : InertMeanIdentityLatticeLevels (F := F) (k := k))
    (hT : TestAvgISt (F := F) (k := k)) (m r' : ℕ) (hodd : Odd (m + 1)) (hr : 2 * (r' + 1) < m + 1) :
    InertLocalIdentityUnitary G m r' := by
  intro Q a εf rr lam hL hlam hnx hny
  obtain ⟨c₁, j₁, M₁, H1⟩ := h1 G m r' hodd hr Q a εf rr lam hL hlam hnx hny
  obtain ⟨c₃, j₃, C₃, H3⟩ := h3 G m r' hodd hr Q a εf rr lam hL hlam hnx hny
  refine ⟨c₁ * c₃, j₁ + j₃, max M₁ (C₃ + 1), ?_⟩
  intro ω Φ E hΦ hU hω σ' ωP hg hexp hcc pa pb descentField2 V hV hVc hVm hHH hE W' hW hsp
  obtain ⟨L₁, K1⟩ := H1 ω Φ hΦ hω σ' ωP hg hexp hcc V hV hVc hVm hHH W' hW hsp
  obtain ⟨L₄, K4⟩ := h4 G m r' hodd hr Q a εf rr hL hnx hny ω Φ E hΦ hU σ' hg hexp V hV hVc hVm hE W' hW hsp
  obtain ⟨ha, hb, hb0, hmean, hlim⟩ := core Q.x.q (q_gt Q.x) _ _ _ _ C₃ _ _ L₄
    (fun L hL₄ => K4 L (lev (L₁ + L₄) L) hL₄ (by rw [lev_zero]; omega) (fun i => by rw [lev_succ]; omega))
    (fun L => H3 ω _ (hT G Q m r' ω Φ hΦ L (lev (L₁ + L₄) L)) σ' ωP hg hexp hcc pa pb descentField2 W' hW)
  refine ⟨ha, hb, hb0, hmean, fun s hs => ?_⟩
  obtain ⟨hs1, hs3⟩ := max_le_iff.1 hs
  obtain ⟨J, hJ, ht⟩ := K1 (fun L => lev (L₁ + L₄) L)
    (fun L => ⟨by rw [lev_zero]; omega, fun i => by rw [lev_succ]; omega⟩) s hs1
  refine ⟨J, hJ, ?_⟩
  rw [scalarFactor_mul Q c₁ c₃ j₁ j₃ (lam_ne Q hL hlam) ωP s]
  exact hlim s (by linarith) J _ (scalarFactor_ne_zero Q c₁ j₁ (lam_ne Q hL hlam) ωP s) ht

theorem split (h1 : SplitUnfoldingQuadraticLatticeGrowth (F := F) (k := k)) (h3 : SplitFoldingCoprime (F := F) (k := k)) (h4 : SplitMeanIdentityLatticeLevels (F := F) (k := k))
    (hT : TestAvgSSt (F := F) (k := k)) (m r' : ℕ) (hodd : Odd (m + 1)) (hr : 2 * (r' + 1) < m + 1) :
    SplitLocalIdentityUnitary G m r' := by
  intro Q a εf rr hL hn hny
  obtain ⟨c₁, M₁, H1⟩ := h1 G m r' hodd hr Q a εf rr hL hn hny
  obtain ⟨c₃, C₃, H3⟩ := h3 G m r' hodd hr Q a εf rr hL hn hny
  refine ⟨c₁ * c₃, max M₁ (C₃ + 1), ?_⟩
  intro ω Φ E hΦ hU hω σ₁ σ₂ ω₁ ω₂ hg₁ hg₂ he₁ he₂ hc₁ hc₂ V hV hVc hVm hHH pa pb descentField2 hE W₁ hW₁ W₂ hW₂ hsp₁ hsp₂
  obtain ⟨L₁, K1⟩ := H1 ω Φ hΦ hω σ₁ σ₂ ω₁ ω₂ hg₁ hg₂ he₁ he₂ hc₁ hc₂ V hV hVc hVm hHH W₁ hW₁ W₂ hW₂ hsp₁ hsp₂
  obtain ⟨L₄, K4⟩ := h4 G m r' hodd hr Q a εf rr hL hn hny ω Φ E hΦ hU σ₁ σ₂ hg₁ hg₂ he₁ he₂ V hV hVc hVm hE
    W₁ hW₁ W₂ hW₂ hsp₁ hsp₂
  obtain ⟨ha, hb, hb0, hmean, hlim⟩ := core Q.x.q (q_gt Q.x) _ _ _ _ C₃ _ _ L₄
    (fun L hL₄ => K4 L (lev (L₁ + L₄) L) hL₄ (by rw [lev_zero]; omega) (fun i => by rw [lev_succ]; omega))
    (fun L => H3 ω _ (hT G Q m r' ω Φ hΦ L (lev (L₁ + L₄) L)) σ₁ σ₂ ω₁ ω₂ hg₁ hg₂ he₁ he₂ hc₁ hc₂ pa pb descentField2
      W₁ hW₁ W₂ hW₂)
  refine ⟨ha, hb, hb0, hmean, fun s hs => ?_⟩
  obtain ⟨hs1, hs3⟩ := max_le_iff.1 hs
  obtain ⟨J, hJ, ht⟩ := K1 (fun L => lev (L₁ + L₄) L)
    (fun L => ⟨by rw [lev_zero]; omega, fun i => by rw [lev_succ]; omega⟩) s hs1
  refine ⟨J, hJ, ?_⟩
  rw [split_scalarFactor_mul Q c₁ c₃ ω₁ ω₂ s]
  exact hlim s (by linarith) J _ (split_scalarFactor_ne_zero Q c₁ ω₁ ω₂ s) ht

end ArtinGaloisProofs.InertSplitLevel

theorem ArtinGalois.EllipticWhittakerLocal.localIdentitiesUnitaryOfParts_holds : ArtinGalois.EllipticWhittakerLocal.LocalIdentitiesUnitaryOfParts := by
  unfold ArtinGalois.EllipticWhittakerLocal.LocalIdentitiesUnitaryOfParts
  intro F k _ _ _ _ _ h1 h3 h4 hs1 hs3 hs4 hT hTS G m r' hodd hr
  exact ⟨ArtinGaloisProofs.InertSplitLevel.inert h1 h3 h4 hT m r' hodd hr, ArtinGaloisProofs.InertSplitLevel.split hs1 hs3 hs4 hTS m r' hodd hr⟩
