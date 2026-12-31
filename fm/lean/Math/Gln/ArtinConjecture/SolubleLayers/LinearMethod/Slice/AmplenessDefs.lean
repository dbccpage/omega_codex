import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Slice.Defs
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.GaloisRepresentations.GaloisNumbers.Defs
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.SliceData.KuriharaNumbers
noncomputable section
namespace ArtinSoluble.L.SliceTheory
open Function Charts
open G (Spec Full SkewPair polys rk deg Distinct)
open G.Can (BundledLayer Case Ker)
variable {p : ℕ} [Fact p.Prime] {D : Setting p} {X : R.Slice D.toR} {O O' ι κ σ : Type} [CommRing O] [CommRing O']
  [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype σ] [DecidableEq σ] {M : Meas X} {Q : Finset D.Probe}

def Meas.Flips (M : Meas X) : Prop := ∀ t b (hL : ∀ g ∈ D.K.toSubgroup, D.c * g * D.c⁻¹ ∈ D.K.toSubgroup) (T : KuriharaNumbers.KuriharaLevel D.K)
  (hT : ∀ w, D.c • w ∈ T.S → w ∈ T.S), G.DeepLevel D.toR D.K T.S →
    Associated (M.Θ t b .K T) (Edge.map (Fam.isHom_conj_inv D.B D.c hL hT) (.id X.Λ) (M.Θ t b .K T))

def Meas.IsTrue (M : Meas X) : Prop := ∀ (k : Type) [Field k] (x : Pt X k) (b : Bool),
  letI A := Iwasawa X.Λbar (Cl D.K.toSubgroup x.T.S)
  ∀ [Algebra A k], letI ρ := (D.univ X.V b x.T.S).base k
  (∀ r, algebraMap A k (Iwasawa.mapCoeff _ (Ideal.Quotient.mk X.𝔓) r) = x.tw.iwasawaTwist r) → x.Anti → x.Near →
  (x.T.S \ pPlaces p).Nonempty → Rep.Point.TotReg (K := D.K) A ρ x.T.S →
  ∃ c : Bool × Fin (Rep.half D.K (ZMod p)) → _, Rep.Indep (K := D.K) A ρ c ∧
    ∀ t (ι : Type) [Fintype ι] [DecidableEq ι] (W : ι → Marked p) (ℓ : ι → ZMod p → k), (M.sys t b .K).Through x.tw W →
      (∀ i, IsLineMat 1 (ρ (ArtinSoluble.Lines.inK D.K (W i).φ)) (ℓ i) 0 0) →
      ∃ (N : Rep.LModel (K := D.K) A ρ x.T.S W), ∃ u ≠ 0, ∀ J, (M.sys t b .K).kurihara₂ x.tw W J = u * N.num W ℓ (fun i => c (t, i)) J

end ArtinSoluble.L.SliceTheory
