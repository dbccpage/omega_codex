import Gln.ArtinConjecture.GaloisFields.Families.TraceApproximation.Statement
import Gln.ArtinConjecture.GaloisFields.Families.EulerFactors.CrossMultiplication
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Polynomial Topology Matrix Finset
open scoped Classical Pointwise TensorProduct
noncomputable section
namespace ArtinGaloisProofs.TwistedEulerPolynomialsAnalytic
open ArtinGalois.Fam
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat Gal)
open LocalCorrespondence (lf)
set_option maxHeartbeats 800000

section ctx
variable [CanP] {B : Base} {D : Datum B} {c : Coef B} {𝔊 : Loci D c} {φ0 : RamanujanSelberg.G D.K D.N → ℂ}

def coefficientToHecke (𝓕 : FamilyThroughAnchor 𝔊 φ0) (o : c.O) : 𝓕.TT := algebraMap (WeightDiamondIwasawaAlgebra D c) 𝓕.TT (algebraMap c.O (WeightDiamondIwasawaAlgebra D c) o)

lemma classicalPoint_apply_const (𝓕 : FamilyThroughAnchor 𝔊 φ0) {χ : Arith D} {x : 𝓕.TT →+* Ql B.p} (hx : 𝓕.Cl χ x) (o : c.O) :
    x (coefficientToHecke 𝓕 o) = o :=
  hx.2.2.1 o

def Wθ {w : RamanujanSelberg.Pl D.K} (θ0 : Fin D.N → (lf w).W → ℂ) : Finset (Equiv.Perm (Fin D.N)) :=
  univ.filter fun s => ∀ j u, LocalCorrespondence.LF.deg u = 0 → θ0 (s j) u = θ0 j u

def αU {w : RamanujanSelberg.Pl D.K} (Φ0 : (lf w).W) (U : Fin D.N → LocalCorrespondence.WD (lf w) 1) : Fin D.N → Ql B.p :=
  fun j => B.iC.symm ((U j).ρ Φ0 0 0)

def SplitsParameterEventually {w : RamanujanSelberg.Pl D.K} (r : LocalCorrespondence.Rec) (θ0 : Fin D.N → (lf w).W → ℂ) (Fs : ℕ → RamanujanSelberg.G D.K D.N → ℂ)
    (U : ℕ → Fin D.N → LocalCorrespondence.WD (lf w) 1) : Prop :=
  ∀ᶠ n in NatHyperfilter₂, ∃ V, ArtinGalois.Aut.HasFiniteLocalParameter r w (Fs n) V ∧ LocalCorrespondence.WD.IsSum (U n) 0 V ∧ ∀ j u, LocalCorrespondence.LF.deg u = 0 → (U n j).ρ u 0 0 = θ0 j u

theorem perM {H : Type} (C : Cx D c H) (𝓕 : FamilyThroughAnchor C.loci φ0) (w : RamanujanSelberg.Pl D.K) (r : LocalCorrespondence.Rec)
    (θ0 : Fin D.N → (lf w).W → ℂ) (Φ0 : (lf w).W) (m : Fin D.N → ℤ)
    (hT : ∃ (h : H) (κ : Ql B.p), κ ≠ 0 ∧ κ ∈ c.Ep ∧ ∀ (n : ℕ) (χ : Arith D) φ (f : AbstractLevelHeckeAlgebra D c n →+* Ql B.p),
      IsOfFinOrder χ.μ → IsForm n χ φ → EvF n χ φ f → ∀ V (U : Fin D.N → LocalCorrespondence.WD (lf w) 1), ArtinGalois.Aut.HasFiniteLocalParameter r w φ V →
      LocalCorrespondence.WD.IsSum U 0 V → (∀ j u, LocalCorrespondence.LF.deg u = 0 → (U j).ρ u 0 0 = θ0 j u) →
      C.TrOn (f.comp (prT D c n)) h (κ * (C.hdim (f.comp (prT D c n)) D.β : Ql B.p) * MonomialOrbitSum (Wθ θ0) (αU Φ0 U) m))
    (hP : ∀ h : H, ∃ u v : 𝓕.TT, v ≠ 0 ∧ ∀ χ x Fs, 𝓕.Appr χ x Fs → ∀ f : ∀ n, AbstractLevelHeckeAlgebra D c n →+* Ql B.p,
      (∀ᶠ n in NatHyperfilter₂, IsForm n χ (Fs n) ∧ EvF n χ (Fs n) (f n)) → IsLim (x.comp 𝓕.πT) f →
      (∀ᶠ n in NatHyperfilter₂, C.hdim ((f n).comp (prT D c n)) D.β ≠ 0) ∧
      ∃ s t : 𝓕.TT, x s ≠ 0 ∧ s * u = t * v ∧ ∀ z : ℕ → Ql B.p,
        (∀ᶠ n in NatHyperfilter₂, C.TrOn ((f n).comp (prT D c n)) h (z n)) →
        Tendsto (fun n => z n / (C.hdim ((f n).comp (prT D c n)) D.β : Ql B.p)) NatHyperfilter₂ (𝓝 (x t / x s)))
    (hcl : ∃ χ x Fs, 𝓕.Appr χ x Fs) :
    ∃ Rn Rd : 𝓕.TT, Rd ≠ 0 ∧ ∀ χ x Fs, 𝓕.Appr χ x Fs → ∀ U, SplitsParameterEventually r θ0 Fs U →
      ∃ val, IsRegularWithValue x Rn Rd val ∧ Tendsto (fun n => MonomialOrbitSum (Wθ θ0) (αU Φ0 (U n)) m) NatHyperfilter₂ (𝓝 val) := by
  obtain ⟨h, κ, hκ, hκE, htr⟩ := hT
  obtain ⟨u, v, hv, hPu⟩ := hP h
  have key : ∀ χ x Fs, 𝓕.Appr χ x Fs → ∀ U, SplitsParameterEventually r θ0 Fs U → ∃ s t : 𝓕.TT, x s ≠ 0 ∧ s * u = t * v ∧
      Tendsto (fun n => MonomialOrbitSum (Wθ θ0) (αU Φ0 (U n)) m) NatHyperfilter₂ (𝓝 (κ⁻¹ * (x t / x s))) := by
    intro χ x Fs hA U hU
    obtain ⟨f, hf, hlim⟩ := hA.2.1
    obtain ⟨hd, s, t, hs, hst, hz⟩ := hPu χ x Fs hA f hf hlim
    refine ⟨s, t, hs, hst, ?_⟩
    have hz' := hz (fun n => κ * (C.hdim ((f n).comp (prT D c n)) D.β : Ql B.p) * MonomialOrbitSum (Wθ θ0) (αU Φ0 (U n)) m)
      ((hf.and hU).mono fun n hn => by
        obtain ⟨⟨hF, hE⟩, V, hV, hSum, hθ⟩ := hn
        exact htr n χ (Fs n) (f n) hA.1.2.1 hF hE V (U n) hV hSum hθ)
    refine (hz'.const_mul κ⁻¹).congr' (hd.mono fun n hn => ?_)
    have hn' : (C.hdim ((f n).comp (prT D c n)) D.β : Ql B.p) ≠ 0 := Nat.cast_ne_zero.mpr hn
    field_simp
  obtain ⟨χ1, x1, Fs1, hA1⟩ := hcl
  rcases ((Valued.v : Valuation (Ql B.p) NNReal).valuationSubring).mem_or_inv_mem κ with h1 | h1
  · let k : c.O := ⟨κ, Subring.mem_inf.mpr ⟨hκE, h1⟩⟩
    have hk : coefficientToHecke 𝓕 k ≠ 0 := by
      intro h0
      have := classicalPoint_apply_const 𝓕 hA1.1 k
      rw [h0, map_zero] at this
      exact hκ this.symm
    refine ⟨u, coefficientToHecke 𝓕 k * v, mul_ne_zero hk hv, fun χ x Fs hA U hU => ?_⟩
    obtain ⟨s, t, hs, hst, hlim⟩ := key χ x Fs hA U hU
    refine ⟨_, ⟨coefficientToHecke 𝓕 k * s, t, ?_, ?_, ?_⟩, hlim⟩
    · rw [map_mul, classicalPoint_apply_const 𝓕 hA.1 k]; exact mul_ne_zero hκ hs
    · linear_combination (coefficientToHecke 𝓕 k) * hst
    · rw [map_mul, classicalPoint_apply_const 𝓕 hA.1 k]
      show x t = κ⁻¹ * (x t / x s) * (κ * x s)
      field_simp
  · have hκi : κ⁻¹ ∈ c.Ep := inv_mem hκE
    let k : c.O := ⟨κ⁻¹, Subring.mem_inf.mpr ⟨hκi, h1⟩⟩
    refine ⟨coefficientToHecke 𝓕 k * u, v, hv, fun χ x Fs hA U hU => ?_⟩
    obtain ⟨s, t, hs, hst, hlim⟩ := key χ x Fs hA U hU
    refine ⟨_, ⟨s, coefficientToHecke 𝓕 k * t, hs, ?_, ?_⟩, hlim⟩
    · linear_combination (coefficientToHecke 𝓕 k) * hst
    · rw [map_mul, classicalPoint_apply_const 𝓕 hA.1 k]
      show κ⁻¹ * x t = κ⁻¹ * (x t / x s) * x s
      field_simp

end ctx
end ArtinGaloisProofs.TwistedEulerPolynomialsAnalytic
