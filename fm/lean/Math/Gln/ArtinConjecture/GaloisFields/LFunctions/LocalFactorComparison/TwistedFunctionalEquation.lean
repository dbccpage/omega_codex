import Gln.ArtinConjecture.GaloisFields.LFunctions.LocalFactorComparison.InfinitePart
import Gln.ArtinConjecture.GaloisFields.LFunctions.LocalFactorComparison.UnramifiedPlaces
import Gln.ArtinConjecture.GaloisFields.Statements.BaseChange.WeilRepresentations
set_option autoImplicit false
noncomputable section
namespace ArtinGaloisProofs.LocalFactorComparisonTwist
open Complex ArtinGalois.Par NumberField Filter
open LocalCorrespondence (lf WD)
open scoped Classical

def FiniteComparisonFactor {x : LocalCorrespondence.LF} {n m : ℕ} (ε : LocalCorrespondence.EpsilonFactorFunction) (A : WD x n) (B' : WD x m) (Φ : x.W) (ψ : AddChar x.K Circle) (s : ℂ) : ℂ :=
  A.eps ε Φ ψ s * A.WeilDeligneLFactorInv Φ s * B'.WeilDeligneLFactorInv Φ (1 - s)

lemma eps_ent {a : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {r : LocalCorrespondence.Rec} (hL : LocalCorrespondence.IsLocalLanglandsData a ε r) (hM : ArtinGalois.DeligneLocalConstants.EpsMono) {x : LocalCorrespondence.LF}
    (D : LocalCorrespondence.Ms x) {n : ℕ} (V : WD x n) (Φ : x.W) (hΦ : LocalCorrespondence.LF.deg Φ = -1) : Ent (V.eps ε Φ D.ψ) := by
  obtain ⟨b, f, hb, he⟩ := (hM a ε r hL x D n V Φ hΦ).1
  have e : V.eps ε Φ D.ψ = fun s : ℂ => b * (x.q : ℂ) ^ (-(f * s)) := funext he
  rw [e]
  exact (mono_ent x b f hb).1

lemma entire_XF {a : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {r : LocalCorrespondence.Rec} (hL : LocalCorrespondence.IsLocalLanglandsData a ε r) (hM : ArtinGalois.DeligneLocalConstants.EpsMono) {x : LocalCorrespondence.LF}
    (D : LocalCorrespondence.Ms x) {n m : ℕ} (A : WD x n) (B' : WD x m) (Φ : x.W) (hΦ : LocalCorrespondence.LF.deg Φ = -1) :
    Ent (FiniteComparisonFactor ε A B' Φ D.ψ) :=
  ent_mul (ent_mul (eps_ent hL hM D A Φ hΦ) (entire_inverse_lFactor A Φ)) (ent_refl (entire_inverse_lFactor B' Φ))

variable {F : Type} [Field F] [NumberField F]

theorem char_identity {a : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {r : LocalCorrespondence.Rec} (hL : LocalCorrespondence.IsLocalLanglandsData a ε r) (hM : ArtinGalois.DeligneLocalConstants.EpsMono)
    (hOps : ArtinGalois.E.OpsEx) (hWD : ArtinGalois.EL.WDa) (φ ψ : Fam F) (hGam : GamEq ε r φ ψ)
    (D : ∀ v : RamanujanSelberg.Pl F, LocalCorrespondence.Ms (lf v)) (hD : StdPsi D) (Φ : ∀ v : RamanujanSelberg.Pl F, (lf v).W) (hΦ : IsGeometricFrobeniusFamily Φ)
    (T : Finset (RamanujanSelberg.Pl F)) (hgood : ∀ u ∉ T, (φ.fin u).N = 0 ∧ (ψ.fin u).N = 0 ∧ (φ.fin u).tr = (ψ.fin u).tr)
    (χ : RamanujanSelberg.Form F) (c : Fam F) (hχ : χ.n = 1) (hc : OfForm r χ c)
    {nA nA' nB nB' : ℕ} (A : ∀ u : RamanujanSelberg.Pl F, WD (lf u) nA) (A' : ∀ u : RamanujanSelberg.Pl F, WD (lf u) nA')
    (B : ∀ u : RamanujanSelberg.Pl F, WD (lf u) nB) (B' : ∀ u : RamanujanSelberg.Pl F, WD (lf u) nB')
    (μ : ∀ u : RamanujanSelberg.Pl F, (lf u).W → ℂ) (z : RamanujanSelberg.Pl F → ℂ)
    (hcu : ∀ u ∈ T, ∀ w, (c.fin u).ρ w = (μ u w * LocalCorrespondence.LF.nrm (-(z u)) w) • (1 : LocalCorrespondence.Mat c.n))
    (hA : nA = φ.n) (hAρ : ∀ u ∈ T, ∀ w, (hA ▸ A u : WD (lf u) φ.n).ρ w = μ u w • (φ.fin u).ρ w)
    (hAN : ∀ u ∈ T, (hA ▸ A u : WD (lf u) φ.n).N = (φ.fin u).N)
    (hA2 : nA = nA') (hAd : ∀ u ∈ T, (hA2 ▸ A u : WD (lf u) nA').IsDual (A' u))
    (hB : nB = ψ.n) (hBρ : ∀ u ∈ T, ∀ w, (hB ▸ B u : WD (lf u) ψ.n).ρ w = μ u w • (ψ.fin u).ρ w)
    (hBN : ∀ u ∈ T, (hB ▸ B u : WD (lf u) ψ.n).N = (ψ.fin u).N)
    (hB2 : nB = nB') (hBd : ∀ u ∈ T, (hB2 ▸ B u : WD (lf u) nB').IsDual (B' u))
    (e : ∀ w : InfinitePlace F, w.IsReal → Bool) (k : ∀ w : InfinitePlace F, w.IsComplex → ℤ)
    (t : InfinitePlace F → ℝ) (hre : ∀ w hw, c.re w hw = {(.inl (e w hw, t w), 0)})
    (hco : ∀ w hw, c.co w hw = {(k w hw, (t w : ℂ) * I)}) :
    ∀ s, (∏ u ∈ T, FiniteComparisonFactor ε (A u) (B' u) (Φ u) (D u).ψ (s - z u)) * ∏ w, InfiniteComparisonFactor φ ψ e k w (s + t w * I) =
      (∏ u ∈ T, FiniteComparisonFactor ε (B u) (A' u) (Φ u) (D u).ψ (s - z u)) * ∏ w, InfiniteComparisonFactor ψ φ e k w (s + t w * I) := by
  have hcn : c.n = 1 := by obtain ⟨h, -⟩ := hc; rw [← h, hχ]
  have hOF := (hOps a ε r hL F F).1
  obtain ⟨φ₁, hT1⟩ := (hOF φ c).1
  obtain ⟨φ₂, hD1⟩ := (hOF φ₁ c).2.1
  obtain ⟨ψ₁, hT2⟩ := (hOF ψ c).1
  obtain ⟨ψ₂, hD2⟩ := (hOF ψ₁ c).2.1
  obtain ⟨S0, hS0⟩ := Filter.eventually_atTop.1 (hGam χ c φ₁ φ₂ ψ₁ ψ₂ D Φ hχ hc hT1 hD1 hT2 hD2 hD hΦ)
  have hS := hS0 (T ∪ S0) Finset.subset_union_right
  have hD1' := hD1
  have hD2' := hD2
  obtain ⟨h12, hd12, -, -⟩ := hD1'
  obtain ⟨h12', hd12', -, -⟩ := hD2'
  let X : RamanujanSelberg.Pl F → ℂ → ℂ := fun u s => (φ₁.fin u).eps ε (Φ u) (D u).ψ s * (φ₁.fin u).WeilDeligneLFactorInv (Φ u) s *
    (ψ₂.fin u).WeilDeligneLFactorInv (Φ u) (1 - s)
  let Y : RamanujanSelberg.Pl F → ℂ → ℂ := fun u s => (ψ₁.fin u).eps ε (Φ u) (D u).ψ s * (ψ₁.fin u).WeilDeligneLFactorInv (Φ u) s *
    (φ₂.fin u).WeilDeligneLFactorInv (Φ u) (1 - s)
  have hXent : ∀ u, Ent (X u) := fun u => entire_XF hL hM (D u) (φ₁.fin u) (ψ₂.fin u) (Φ u) (hΦ u)
  have hYent : ∀ u, Ent (Y u) := fun u => entire_XF hL hM (D u) (ψ₁.fin u) (φ₂.fin u) (Φ u) (hΦ u)
  have hXi : Differentiable ℂ (fun s => epsilonInfinite φ₁ * invLFactorInfinite φ₁ s * invLFactorInfinite ψ₂ (1 - s)) :=
    ((differentiable_const _).mul (invLFactorInfinite_ent φ₁).1).mul (ent_refl (invLFactorInfinite_ent ψ₂)).1
  have hYi : Differentiable ℂ (fun s => epsilonInfinite ψ₁ * invLFactorInfinite ψ₁ s * invLFactorInfinite φ₂ (1 - s)) :=
    ((differentiable_const _).mul (invLFactorInfinite_ent ψ₁).1).mul (ent_refl (invLFactorInfinite_ent φ₂)).1
  have hred := reduce (T ∪ S0) T Finset.subset_union_left X Y _ _
    (fun u _ hu s => by
      obtain ⟨hN1, hN2, htr⟩ := hgood u hu
      obtain ⟨g1, g2, g3⟩ := good_place ε (hWD (lf u)).1 (φ.fin u) (ψ.fin u) (c.fin u) (φ₁.fin u) (ψ₁.fin u)
        (φ₂.fin u) (ψ₂.fin u) hcn htr hN1 hN2 (hT1.1 u) (hT2.1 u) h12 (hd12 u) h12' (hd12' u) (Φ u) (D u).ψ s
      obtain ⟨-, -, g4⟩ := good_place ε (hWD (lf u)).1 (φ.fin u) (ψ.fin u) (c.fin u) (φ₁.fin u) (ψ₁.fin u)
        (φ₂.fin u) (ψ₂.fin u) hcn htr hN1 hN2 (hT1.1 u) (hT2.1 u) h12 (hd12 u) h12' (hd12' u) (Φ u) (D u).ψ (1 - s)
      simp only [X, Y, g1, g2, g4])
    (fun u _ _ => hXent u) (fun u _ => (hXent u).1) (fun u _ => (hYent u).1) hXi hYi
    (fun s => by rw [← num_mul_den_eq_prod_local, ← num_mul_den_eq_prod_local]; exact hS s)
  intro s
  have hx := hred s
  rw [inf_part φ ψ c φ₁ ψ₁ ψ₂ hT1 hT2 hD2 e k t hre hco s,
    inf_part ψ φ c ψ₁ φ₁ φ₂ hT2 hT1 hD1 e k t hre hco s] at hx
  convert hx using 2
  · refine Finset.prod_congr rfl fun u hu => ?_
    obtain ⟨p1, p2, -⟩ := twisted_place ε (φ.fin u) (c.fin u) (φ₁.fin u) (φ₂.fin u) (A u) (A' u) (μ u) (z u) hcn
      (hcu u hu) (hT1.1 u) h12 (hd12 u) hA (hAρ u hu) (hAN u hu) hA2 (hAd u hu) (Φ u) (hΦ u) (D u).ψ s
    obtain ⟨-, -, p3⟩ := twisted_place ε (ψ.fin u) (c.fin u) (ψ₁.fin u) (ψ₂.fin u) (B u) (B' u) (μ u) (z u) hcn
      (hcu u hu) (hT2.1 u) h12' (hd12' u) hB (hBρ u hu) (hBN u hu) hB2 (hBd u hu) (Φ u) (hΦ u) (D u).ψ (1 - s)
    simp only [X, FiniteComparisonFactor, p1, p2, p3]
    ring_nf
  · refine Finset.prod_congr rfl fun u hu => ?_
    obtain ⟨p1, p2, -⟩ := twisted_place ε (ψ.fin u) (c.fin u) (ψ₁.fin u) (ψ₂.fin u) (B u) (B' u) (μ u) (z u) hcn
      (hcu u hu) (hT2.1 u) h12' (hd12' u) hB (hBρ u hu) (hBN u hu) hB2 (hBd u hu) (Φ u) (hΦ u) (D u).ψ s
    obtain ⟨-, -, p3⟩ := twisted_place ε (φ.fin u) (c.fin u) (φ₁.fin u) (φ₂.fin u) (A u) (A' u) (μ u) (z u) hcn
      (hcu u hu) (hT1.1 u) h12 (hd12 u) hA (hAρ u hu) (hAN u hu) hA2 (hAd u hu) (Φ u) (hΦ u) (D u).ψ (1 - s)
    simp only [Y, FiniteComparisonFactor, p1, p2, p3]
    ring_nf

end ArtinGaloisProofs.LocalFactorComparisonTwist
