import Gln.ArtinConjecture.AllFieldsProofs.Statements.KatzMeasureRankOne.Properties
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.AlgebraicCharacterExistence
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.Twists
import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.LocalFactors.ConjugateTransport
set_option autoImplicit false

noncomputable section

namespace ArtinAllFieldsLemmas.KatzUniquenessSigma
open ArtinSoluble ArtinSoluble.Z Filter Polynomial
open C.Zeta (grp emb)
open PadicHodge (Qp)
open P (padicLogarithm toPadicComplex₂)

variable {p : ℕ} [Fact p.Prime]

theorem exists_senWeights_padicAvatar {B : Base p} {α : Form} {χ : GQ → ℂ_[p]} (a : α.IsPadicAvatar B.ι χ) :
    ∃ (ν : GQ → Qp p) (k : GQ → ℤ), IsChar α.G Set.univ ν ∧ PadicHeckeCharacter.HasSenWeights B ν k ∧
      (∀ g ∈ α.G, (ν g : ℂ_[p]) = χ g) ∧ ∀ g, α.wt g = {k g} := by
  obtain ⟨η, k, h, av⟩ := a.exists_hecke
  obtain ⟨j, c⟩ := PadicHeckeCharacter.exists_compatible_embedding B.ι
  obtain ⟨ν, r, e⟩ := av.exists_rChar c h.alg
  refine ⟨_, k ∘ emb α.K, PadicHeckeCharacter.char_of_rc r.rc, PadicHeckeCharacter.hasSenWeights_of_reciprocity c h.alg r.rc, e, fun g => ?_⟩
  simp [Form.wt, h.weights, C.Zeta.emb]

theorem isAlg_of_integer_weights {B : Base p} (π : Form) {S : Set QPlace} {ν : GQ → Qp p} {k : GQ → ℤ}
    (w : PadicHeckeCharacter.HasSenWeights B ν k) (h : IsChar π.G S ν) : C.IsAlg B π.G (fun g => (ν g : ℂ_[p])) k := by
  obtain ⟨η, a, al, rfl, av⟩ := PadicHeckeCharacter.HasSenWeights.exists_hecke (K := π.K) w h
  refine ⟨Form.ofHecke al, rfl, (Form.isHecke_ofHecke al).isPadicAvatar_iff.2 av, fun g => ?_⟩
  simp [Form.wt, Form.ofHecke, C.Zeta.emb]

theorem wt_eq {ι : ℂ →+* ℂ_[p]} {π π' : Form} (hG : π'.G = π.G)
    (h : ∀ᶠ v in almostAll, π'.H ι v = π.H ι v) (g : GQ) : π'.wt g = π.wt g := by
  have c : π.IsConj 1 π' := ⟨fun x => by simp [hG],
    h.mono fun v e => by simpa using Polynomial.map_injective ι ι.injective e⟩
  simpa using (X.D10.FactorInvariance.conj c).2.1 g

theorem mem_of_char {B : Base p} {G : Subgroup GQ} {S T : Set QPlace}
    (m : B.IsModulus false G S T) {v : QPlace} (h : v.char = p) : v ∈ S := by
  obtain ⟨g, rfl⟩ := B.exists_inducedPlace h
  by_cases e : g ∈ B.E
  · refine m.sub (m.P_sub ?_)
    rw [Base.P, B.placesOf_eq]
    exact ⟨g, by simpa [Base.type] using e, rfl⟩
  · refine (m.ConjugatePlaces_subset ?_).1
    rw [Base.P, B.placesOf_eq]
    exact ⟨g, by simpa [Base.type] using e, rfl⟩

theorem exists_negChar {B : Base p} (π : Form) {ν : GQ → Qp p} {k : GQ → ℤ} {S : Set QPlace}
    (h : IsChar π.G Set.univ ν) (w : PadicHeckeCharacter.HasSenWeights B ν k) (hS : ∀ v : QPlace, v.char = p → v ∈ S) :
    ∃ a : GQ → Qp p, IsChar π.G S a ∧ PadicHeckeCharacter.HasSenWeights B a (-k) ∧ ∀ g, a g ≠ 0 := by
  obtain ⟨E, cE, hE⟩ := PadicHeckeCharacter.exists_exp p
  have o : IsOpen (π.G : Set GQ) := PadicHeckeCharacter.open_grp (K := π.K)
  have ct : ContinuousOn (fun g => padicLogarithm (ν g)) (π.G : Set GQ) :=
    fun g m => (P.continuousAt_padicLogarithm (PadicHeckeCharacter.char_norm o h m)).comp_continuousWithinAt (h.cont g m)
  have ct' : ContinuousOn (fun g => -1 * padicLogarithm (ν g)) (π.G : Set GQ) := continuousOn_const.mul ct
  refine ⟨fun g => E (-1 * padicLogarithm (ν g)),
    ⟨cE.comp_continuousOn ct', ?_, fun x m y n => ?_, fun v hv i m I => ?_⟩, fun g => ?_, fun g e => ?_⟩
  · simp [h.one]
  · rw [← E.map_add_eq_mul, h.mul x m y n, P.padicLogarithm_mul₂ (PadicHeckeCharacter.char_norm o h m) (PadicHeckeCharacter.char_norm o h n)]
    congr 1; ring
  · have := PadicHeckeCharacter.HasSenWeights.padicLog_inertia_eq_zero (K := π.K) w h (fun e => hv (hS v e)) m I
    simp [this]
  · simp only [fun a => (hE a).2]
    refine (congrArg (P.HasWt (p := p) _ (1 : PadicHodge.Γ p)) ?_).mp ((w g).const_mul (-1 : Qp p))
    simp
  · have := (hE (-1 * padicLogarithm (ν g))).1
    simp only at e
    rw [e] at this
    simp at this

theorem senWeights_mul {B : Base p} (π : Form) {S S' : Set QPlace} {a b : GQ → Qp p} {k l : GQ → ℤ}
    (ha : IsChar π.G S a) (hb : IsChar π.G S' b) (wa : PadicHeckeCharacter.HasSenWeights B a k) (wb : PadicHeckeCharacter.HasSenWeights B b l) :
    PadicHeckeCharacter.HasSenWeights B (a * b) (k + l) := by
  have o : IsOpen (π.G : Set GQ) := PadicHeckeCharacter.open_grp (K := π.K)
  refine PadicHeckeCharacter.hasSenWeights_of_log o (f := fun g => padicLogarithm (a g) + padicLogarithm (b g))
    (fun g m => P.padicLogarithm_mul₂ (PadicHeckeCharacter.char_norm o ha m) (PadicHeckeCharacter.char_norm o hb m)) fun g => ?_
  refine (congrArg (P.HasWt _ 1) ?_).mp ((wa g).add (wb g))
  simp

end ArtinAllFieldsLemmas.KatzUniquenessSigma

end
