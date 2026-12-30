import Mathlib
import Gln.AnabelianGeometry.Foundations.FrobeniusConjugacy
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.FrobeniusCorrespondenceConjugation.ConstantFieldChange

noncomputable section

namespace PadicSections
namespace G
namespace PartnerConjugateToLevel

open HE ConstantsValuationRigidity PartnerTransport PrimeConstantsFixed PartnerConstantSubfield

variable {p : ℕ} [hp : Fact p.Prime]

def EvGood {K : Type} [Field K] (D : Datum K) (i : ℕ) (u : ValuationSubring (Cl K)) : Prop :=
  D.ev i u 1 = 1 ∧
    (∀ x ∈ D.R i, ∀ y ∈ D.R i, D.ev i u (x + y) = D.ev i u x + D.ev i u y ∧
      D.ev i u (x * y) = D.ev i u x * D.ev i u y) ∧
    (∀ x ∈ D.R i, D.ev i u x ∈ kSet (K := K) p) ∧
    (∀ j, i ≤ j → ∀ x ∈ D.R i, D.ev j u x = D.ev i u x) ∧
    (∀ (g : GK K), ∀ x ∈ D.R i, D.ev i (act g u) (g • x) = g (D.ev i u x))

theorem step {K : Type} [Field K] [CharP (Cl K) p] (l : ℕ) (D : Datum K) (hc : (p : D.Om) = 0)
    (hfin : LevelZeroConjugationFacts.FiniteFieldEmbeddingsFrobenius) (σF : RatFuncZModGaloisGroup p)
    (hσF : ∀ c ∈ kSet (K := RatFunc (ZMod p)) p, σF c = c ^ p)
    (e1 : D.Om → RatFuncZModClosure p) (he : IsConstantFieldEmbedding p D e1) (t : D.Om) (m' b : ℕ)
    [Finite (levelConstantsCharP l D hc m' b)]
    (i0 : ℕ) (ht0 : t ∈ D.R i0) (hk0 : ∀ z ∈ LevelConstants p l D m' b, z ∈ D.R i0)
    (u : ValuationSubring (Cl K)) (hgood0 : EvGood (p := p) D i0 u)
    (hevt : ∀ i, t ∈ D.R i → D.ev i0 u t = D.ev i u t)
    (hfix : ∀ g ∈ GLa l D m' b, act g u = u → ∀ z ∈ LevelCompositumField l D m' b, g • z = z)
    (g' : GK K) (hg' : g' ∈ GLa l D m' b) (n : ℕ) (x' : RatFuncZModGaloisGroup p)
    (hP : CPartner p D e1 t (CkP p D) g' u n x') :
    ∃ σ : RatFuncZModGaloisGroup p, σ⁻¹ * x' * σ ∈ ConstantsFixingSubgroup₂ p D e1 (LevelConstants p l D m' b) ∧
      CPartner p D e1 t (LevelConstants p l D m' b) g' u n (σ⁻¹ * x' * σ) := by
  have : CharP D.Om p := ringChar.of_eq (CharP.ringChar_of_prime_eq_zero hp.out hc)
  obtain ⟨hFr, i, hti, -, W, hW, c, hc', hcv, j, hj, hjr, -, hjc⟩ := hP
  have hj01 := j_zero_one j (cs_zero (p := p) (F := RatFuncZModClosure p)) (cs_one (p := p) (F := RatFuncZModClosure p))
    hj.injOn hj.mapsTo hjr
  have overlapIso_one_tmul := j_zero_one e1 (cs_zero (p := p) (F := D.Om)) (cs_one (p := p) (F := D.Om))
    he.1 he.2.1 he.2.2.2
  have hev0 : D.ev i0 u 0 = 0 := by
    have := (hgood0.2.1 0 (D.R i0).zero_mem 0 (D.R i0).zero_mem).1
    rw [add_zero] at this
    have h2 : D.ev i0 u 0 + D.ev i0 u 0 = D.ev i0 u 0 + 0 := by rw [← this, add_zero]
    exact add_left_cancel h2
  let φ : levelConstantsCharP l D hc m' b →+* Cl K :=
    { toFun := fun z => j (e1 z)
      map_one' := by
        show j (e1 1) = 1
        rw [overlapIso_one_tmul.2, hj01.2]
      map_mul' := fun z w => by
        show j (e1 (z * w)) = j (e1 z) * j (e1 w)
        rw [(he.2.2.2 z z.2.2 w w.2.2).2]
        exact (hjr _ (he.2.1 z.2.2) _ (he.2.1 w.2.2)).2
      map_zero' := by
        show j (e1 0) = 0
        rw [overlapIso_one_tmul.1, hj01.1]
      map_add' := fun z w => by
        show j (e1 (z + w)) = j (e1 z) + j (e1 w)
        rw [(he.2.2.2 z z.2.2 w w.2.2).1]
        exact (hjr _ (he.2.1 z.2.2) _ (he.2.1 w.2.2)).1 }
  let ψ : levelConstantsCharP l D hc m' b →+* Cl K :=
    { toFun := fun z => D.ev i0 u z
      map_one' := hgood0.1
      map_mul' := fun z w => (hgood0.2.1 z (hk0 z z.2) w (hk0 w w.2)).2
      map_zero' := hev0
      map_add' := fun z w => (hgood0.2.1 z (hk0 z z.2) w (hk0 w w.2)).1 }
  obtain ⟨a, ha⟩ := hfin p D.Om (Cl K) (levelConstantsCharP l D hc m' b) φ ψ
  have hjm : ∀ x ∈ kSet (K := RatFunc (ZMod p)) p, ∀ y ∈ kSet (K := RatFunc (ZMod p)) p,
      j (x * y) = j x * j y := fun x hx y hy => (hjr x hx y hy).2
  have hkm : ∀ x ∈ kSet (K := RatFunc (ZMod p)) p, ∀ y ∈ kSet (K := RatFunc (ZMod p)) p,
      x * y ∈ kSet (K := RatFunc (ZMod p)) p := fun x hx y hy => cs_mul (p := p) hx hy
  let σ := σF ^ a
  have hsz : ∀ z ∈ LevelConstants p l D m' b, j (σ (e1 z)) = D.ev i0 u z := by
    intro z hz
    have hy : e1 z ∈ kSet (K := RatFunc (ZMod p)) p := he.2.1 hz.2
    rw [sigma_pow hσF a hy, (j_pow j (cs_one (p := p) (F := RatFuncZModClosure p)) hkm hj01.2 hjm hy _).2]
    exact (ha ⟨z, hz⟩).symm
  refine ⟨σ, ?_, partner_transport D e1 t _ g' u n x' σ i i0 W c j hFr ht0 hk0 hW hc' hcv hj
    hjr hjc (hevt i hti) hsz⟩
  refine mem_cFix D e1 _ _ (fun z hz => ?_)
  have hy : e1 z ∈ kSet (K := RatFunc (ZMod p)) p := he.2.1 hz.2
  have hσy : σ (e1 z) ∈ kSet (K := RatFunc (ZMod p)) p := cs_map σ hy
  have h1 : (σ⁻¹ * x' * σ) (e1 z) = e1 z ^ (p ^ n) := by
    show σ.symm (x' (σ (e1 z))) = _
    rw [fr_const hW hσy, ← map_pow, AlgEquiv.symm_apply_apply]
  rw [h1]
  have hz0 := hk0 z hz
  have hevz : D.ev i0 u z ^ (p ^ n) = D.ev i0 u z := by
    rw [← fr_const hFr (hgood0.2.2.1 z hz0), ← hgood0.2.2.2.2 g' z hz0, act_eq hFr,
      hfix g' hg' (act_eq hFr) z hz.1]
  have hpow : e1 z ^ (p ^ n) ∈ kSet (K := RatFunc (ZMod p)) p := cs_pow (p := p) hy _
  have h2 : j (σ (e1 z ^ (p ^ n))) = j (σ (e1 z)) := by
    rw [map_pow, (j_pow j (cs_one (p := p) (F := RatFuncZModClosure p)) hkm hj01.2 hjm hσy _).2, hsz z hz, hevz]
  exact σ.injective (hj.injOn (cs_map σ hpow) hσy h2)

end PartnerConjugateToLevel
end G
end PadicSections

end
