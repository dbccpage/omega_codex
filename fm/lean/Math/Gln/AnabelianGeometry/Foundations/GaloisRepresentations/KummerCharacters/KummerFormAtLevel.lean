import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.KummerCharacters.ConstantsEmbeddingPowers
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.FrobeniusCharacters.PowerResidueValue
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.KummerCharacters.EvaluationMap

noncomputable section

namespace PadicSections
namespace G

open HE

theorem kummer_at_level (p l : ℕ) (hp : p.Prime) (hl : l.Prime) (hpl : p ≠ l) (ka K : Type)
    [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K] (hK : B.IsFunField ka K)
    (D : Datum K) (hR : DensityEvaluationRootConditions p l D) (io : D.Om → Cl K) (ch : ℕ → ℕ → D.Om → GK K → Cl K)
    (hKO : EmbeddingWithCharacters p l D io ch) (m b : ℕ) (hb : 1 ≤ b) (x : D.Om) (hx : x ∈ D.Omm m) (hx0 : x ≠ 0)
    (g : GK K) (hg : g ∈ barPart (K := K) p (D.Km m).fixingSubgroup) :
    (∀ i, x ∈ D.R i → ∃ N, OpenNormalIn (GLa l D m b) N ∧ AA D fun u =>
      ∀ ph ∈ GLa l D m b, g⁻¹ * ph ∈ N → ∀ n, Fr p ph u n →
        (D.ev i u x) ^ ((p ^ n - 1) / (Qb l D b - 1) *
          ((Qb l D b - 1) / l ^ padicValNat l (Qb l D b - 1))) = 1) ↔
      ch m b x g ^ ((Qb l D b - 1) / l ^ padicValNat l (Qb l D b - 1)) = 1 := by
  classical
  have : CharP (Cl K) p := charP_algClosure_of_algebra₂ (K := K) p ka
  have : CharP D.Om p := charP_of_evaluation hp hR.1 hR.2.2.1
  have hE := hR.2.2.1
  have hio := hKO.1
  have hxL : x ∈ LevelCompositumField l D m b := (le_sup_left : D.Omm m ≤ LevelCompositumField l D m b) hx
  have hgG : g ∈ GLa l D m b := geometricPart_levelGroup hp hl hpl hg
  obtain ⟨hmul, ⟨N0, ⟨hN0le, hN0o, _⟩, hN01⟩, _, hfr⟩ := hKO.2.1 m b hb x hxL hx0
  have hFin := rootsField_finite p l hp hl hpl b (F := D.Om)
  have hchg : ∀ ph ∈ GLa l D m b, g⁻¹ * ph ∈ N0 → ch m b x ph = ch m b x g := by
    intro ph _ h
    have e : ph = g * (g⁻¹ * ph) := by group
    rw [e, hmul g hgG _ (hN0le h), hN01 _ h, mul_one]
  have hphG : ∀ ph, g⁻¹ * ph ∈ N0 → ph ∈ GLa l D m b := by
    intro ph h
    have := (GLa l D m b).mul_mem hgG (hN0le h)
    rwa [mul_inv_cancel_left] at this
  set c := (Qb l D b - 1) / l ^ padicValNat l (Qb l D b - 1)
  constructor
  · intro hKer
    obtain ⟨j, _, hj⟩ := exists_level_ring_containing_finite hE (hFin.insert x) 0
    have hxj : x ∈ D.R j := hj x (Set.mem_insert _ _)
    have hFbj : ∀ z ∈ rootsField D.Om l b, z ∈ D.R j := fun z hz => hj z (Set.mem_insert_of_mem _ hz)
    obtain ⟨N1, ⟨_, hN1o, _⟩, hKaa⟩ := hKer j hxj
    obtain ⟨N, hNle, hNo, hNn⟩ := exists_open_normal_le_of_isOpen₃ (N0 ⊓ N1)
      (by rw [Subgroup.coe_inf]; exact hN0o.inter hN1o)
    have hAA := almostAll_and (almostAll_and hKaa (hfr j hxj hFbj))
      (existsUnique_powerResidue_mem_rootsField p l hp hl hpl ka K hK D hR m b x hxL j hxj hFbj)
    obtain ⟨u, _, ⟨⟨hk, hc⟩, hG, hz⟩, ph, n, _, hFr, hgph⟩ := exists_frobenius_mem_coset_open_normal p hR.1 hAA N hNo hNn g
    have hN' := hNle hgph
    have hph : ph ∈ GLa l D m b := hphG ph hN'.1
    obtain ⟨_, z, ⟨hzF, hzev⟩, _⟩ := hz ph hph n hFr
    have hchph : ch m b x ph = io z := hc ph hph n hFr z hzF hzev
    have hKu := hk ph hph hN'.2 n hFr
    have hzc : z ^ c = 1 := by
      apply evaluationClauseAt_ev_injOn hG (rootsField D.Om l b) hFbj (pow_mem hzF c) (one_mem _)
      rw [evaluationClauseAt_ev_pow hG (hFbj z hzF), hzev, ← pow_mul, hKu, hG.1]
    rw [← hchg ph hph hN'.1, hchph, ← constantEmbedding_pow hio (rootsField_mem_constants p D l hp hl hpl b z hzF) c,
      hzc, hio.2.2.1]
  · intro hch i hxi
    obtain ⟨j, hij, hj⟩ := exists_level_ring_containing_finite hE hFin i
    have hxj : x ∈ D.R j := hE.1 hij hxi
    have hFbj : ∀ z ∈ rootsField D.Om l b, z ∈ D.R j := hj
    refine ⟨N0, ⟨hN0le, hN0o, by assumption⟩, ?_⟩
    obtain ⟨S, hS, hP⟩ := almostAll_and (almostAll_and (hfr j hxj hFbj)
      (existsUnique_powerResidue_mem_rootsField p l hp hl hpl ka K hK D hR m b x hxL j hxj hFbj)) (almostAll_evaluationClauseAt p D hE i)
    refine ⟨S, hS, fun u hu hbu => ?_⟩
    obtain ⟨⟨hc, hG, hz⟩, hGi⟩ := hP u hu hbu
    intro ph hph hgph n hFr
    obtain ⟨_, z, ⟨hzF, hzev⟩, _⟩ := hz ph hph n hFr
    have hchph : ch m b x ph = io z := hc ph hph n hFr z hzF hzev
    have hzk := rootsField_mem_constants p D l hp hl hpl b z hzF
    have hioc : io (z ^ c) = io 1 := by
      rw [constantEmbedding_pow hio hzk c, ← hchph, hchg ph hph hgph, hch, hio.2.2.1]
    have hzc : z ^ c = 1 := hio.1 (pow_mem_omegaConstants hzk c) one_mem_omegaConstants hioc
    rw [← hGi.2.2.2.1 j hij x hxi, pow_mul, ← hzev, ← evaluationClauseAt_ev_pow hG (hFbj z hzF), hzc, hG.1]

end G
end PadicSections
