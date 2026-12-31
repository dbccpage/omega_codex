import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.AddingPlace.FrobeniusExtension
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.AddingPlace.EigenvalueTransport
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenericTower.CharacterDatum
import Gln.AnabelianGeometry.Foundations.Statements.GenericTower.FrobeniusPush

noncomputable section

namespace PadicSections
namespace G

open B

theorem mulEquiv_pow_apply_eq_iterate {G : Type} [Group G] (φ : G ≃* G) (n : ℕ) (a : G) :
    (φ ^ n) a = (⇑φ)^[n] a := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ, Function.iterate_succ_apply]
    exact ih (φ a)

section
variable {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] {l : ℕ}

theorem twIsConj_pow_iterate {S : Set (HPlace k L)} {ψ : twT k L A l S ≃+* twT k L A l S}
    {c : towerGaloisGroup₂ k L A l S → towerGaloisGroup₂ k L A l S} (hc : ∀ g, twIsConj ψ g (c g)) (n : ℕ)
    (g : towerGaloisGroup₂ k L A l S) : twIsConj (ψ ^ n) g (c^[n] g) := by
  induction n generalizing g with
  | zero => intro a; rfl
  | succ n ih =>
    rw [pow_succ, Function.iterate_succ_apply]
    exact twIsConj_mul₂ (hc g) (ih (c g))

theorem e_incl {S : Set (HPlace k L)} {x : HPlace k L}
    (hle : twT k L A l S ≤ twT k L A l (insert x S)) {E : Type} [Group E]
    (e : E → towerGaloisGroup₂ k L A l (insert x S)) (eb : E → towerGaloisGroup₂ k L A l S)
    (hcomp : ∀ (g : E) (y : twT k L A l S) (y' : twT k L A l (insert x S)), (y' : A) = (y : A) →
      ((eb g y : twT k L A l S) : A) = ((e g y' : twT k L A l (insert x S)) : A))
    (g : E) (v : twT k L A l S) :
    e g (IntermediateField.inclusion hle v) = IntermediateField.inclusion hle (eb g v) :=
  Subtype.ext ((hcomp g v _ (intermediateField_coe_inclusion hle v)).symm.trans (intermediateField_coe_inclusion hle _).symm)

theorem extension_apply_inclusion {S S' : Set (HPlace k L)} (hle : twT k L A l S ≤ twT k L A l S')
    (ψ : twT k L A l S ≃+* twT k L A l S) (php : twT k L A l S' ≃+* twT k L A l S')
    (hag : ∀ (y : twT k L A l S) (y' : twT k L A l S'), (y' : A) = (y : A) →
      ((php y' : twT k L A l S') : A) = ψ y) (w : twT k L A l S) :
    php (IntermediateField.inclusion hle w) = IntermediateField.inclusion hle (ψ w) :=
  Subtype.ext ((hag w _ (intermediateField_coe_inclusion hle w)).trans (intermediateField_coe_inclusion hle _).symm)

end

section
variable {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] {l : ℕ}

theorem towerPlace_full (hDat : TwDatumC) (hEig : TwEigC) (hPu : frobeniusPush) (hC : frobeniusConjIsHomeomorph)
    (hMo : TowerMonotoneRestrictionOnto) {S : Set (HPlace k L)} {x : HPlace k L} (hx : x ∉ S)
    (hT : twTowHyp k L A l S) (z : ℕ → k) (hz : twRoots k l z)
    (W : towerPlace k L A l (insert x S)) (hW : W.1.comap (algebraMap L _) = x.1) (r : ℕ)
    (Wc : Fin r → towerPlace k L A l (insert x S))
    (hWc1 : ∀ i, ∃ V ∈ S, (Wc i).1.comap (algebraMap L _) = V.1)
    (hWc2 : ∀ V ∈ S, ∃! i, (Wc i).1.comap (algebraMap L _) = V.1) {Q : ℕ}
    (ψ : twT k L A l S ≃+* twT k L A l S) (hψ : twFrob Q ψ) (hQ : Q % l = 1)
    (php : twT k L A l (insert x S) ≃+* twT k L A l (insert x S))
    (hag : ∀ (y : twT k L A l S) (y' : twT k L A l (insert x S)), (y' : A) = (y : A) →
      ((php y' : twT k L A l (insert x S)) : A) = ψ y)
    (hphp : twFrob Q php) (hfixW : W.1.comap php.toRingHom = W.1)
    (hPL : ∀ N : Subgroup (towerGaloisGroup₂ k L A l S), N.Normal → IsOpen (N : Set (towerGaloisGroup₂ k L A l S)) →
      (∀ g g', twIsConj ψ g g' → (g ∈ N ↔ g' ∈ N)) →
      ∃ a : ℕ, ∀ g g', twIsConj (ψ ^ (l ^ a)) g g' → g' * g⁻¹ ∈ N) :
    ∃ (F : SdFull l) (e : F.D.E ≃ₜ* towerGaloisGroup₂ k L A l (insert x S)) (hr : F.D.r = r)
      (eb : DatumQuotientGroup F.D ≃ₜ* towerGaloisGroup₂ k L A l S),
      isTowerDatum z W Wc F.D e hr eb ∧ F.q = Q ∧ characterLiftRankFormula F.D ∧
      (∀ g, twIsConj ψ (eb g) (eb (F.ph g))) ∧
      (∀ g g' : F.D.E, twIsConj php (e g) (e g') → F.rho 1 1 g = g') := by
  have hB := twTowHyp_twBase hT
  have hle := (hMo k L A l S _ hB (Set.subset_insert x S)).1
  obtain ⟨D, e, hr, eb, hcomp, hcan, hcanc, hstW, hstc, hJ, hfr, hres, hnm, hrk⟩ :=
    hDat k L A l S x hT hx z hz W hW r Wc hWc1 hWc2
  obtain ⟨c1, hc1⟩ := hC k L A l S Q ψ hT hψ
  let phD : DatumQuotientGroup D ≃ₜ* DatumQuotientGroup D := eb.trans (c1.trans eb.symm)
  have hphD : ∀ g, eb (phD g) = c1 (eb g) := fun g => eb.apply_symm_apply _
  have hpush : ∀ g g' : D.E, twIsConj php (e g) (e g') → phD (g : DatumQuotientGroup D) = (g' : DatumQuotientGroup D) := by
    intro g g' hgg
    have h1 : twIsConj ψ (eb (g : DatumQuotientGroup D)) (eb (g' : DatumQuotientGroup D)) := by
      intro y
      apply Subtype.ext
      have hs : php.symm (IntermediateField.inclusion hle y) =
          IntermediateField.inclusion hle (ψ.symm y) := by
        rw [RingEquiv.symm_apply_eq, extension_apply_inclusion hle ψ php hag, RingEquiv.apply_symm_apply]
      rw [← intermediateField_coe_inclusion hle (eb (g' : DatumQuotientGroup D) y),
        ← e_incl hle (fun u => e u) (fun u => eb (u : DatumQuotientGroup D)) hcomp g' y, hgg, hs,
        e_incl hle (fun u => e u) (fun u => eb (u : DatumQuotientGroup D)) hcomp g,
        extension_apply_inclusion hle ψ php hag, intermediateField_coe_inclusion]
    have h2 : c1 (eb (g : DatumQuotientGroup D)) = eb (g' : DatumQuotientGroup D) := twIsConj_unique₂ (hc1 _) h1
    show eb.symm (c1 (eb (g : DatumQuotientGroup D))) = _
    rw [h2, ContinuousMulEquiv.symm_apply_apply]
  obtain ⟨rho, hrho, hrho11⟩ := hPu k L A l S x z W r Wc ⟨hT, hx, hz, hW, hWc1, hWc2⟩ D e hr eb
    ⟨hcomp, hcan, hcanc, hstW, hstc, hJ⟩ Q php hphp hQ hfixW phD hpush
  have hiter : ∀ n g, eb ((⇑phD)^[n] g) = c1^[n] (eb g) := by
    intro n; induction n with
    | zero => intro g; rfl
    | succ n ih => intro g; rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih, hphD]
  have hpl : sdProLAut D phD := by
    intro N hN hNo hNs
    have hmem : ∀ g, g ∈ N.map eb.toMulEquiv.toMonoidHom ↔ eb.symm g ∈ N := fun g =>
      Subgroup.mem_map_equiv (f := eb.toMulEquiv)
    obtain ⟨a, ha⟩ := hPL (N.map eb.toMulEquiv.toMonoidHom)
      (Subgroup.Normal.map hN _ eb.surjective)
      (by
        have : ((N.map eb.toMulEquiv.toMonoidHom : Subgroup _) : Set (towerGaloisGroup₂ k L A l S)) = eb '' N := by
          ext y; constructor
          · rintro ⟨u, hu, rfl⟩; exact ⟨u, hu, rfl⟩
          · rintro ⟨u, hu, rfl⟩; exact ⟨u, hu, rfl⟩
        rw [this]; exact eb.toHomeomorph.isOpenMap _ hNo)
      (by
        intro g g' hgg
        rw [← twIsConj_unique₂ (hc1 g) hgg, hmem, hmem]
        have : eb.symm (c1 g) = phD (eb.symm g) := by
          show eb.symm (c1 g) = eb.symm (c1 (eb (eb.symm g)))
          rw [ContinuousMulEquiv.apply_symm_apply]
        rw [this]; exact hNs _)
    refine ⟨a, fun u => ?_⟩
    have := ha (eb u) _ (twIsConj_pow_iterate hc1 (l ^ a) (eb u))
    rw [← hiter, hmem] at *
    simpa using this
  have heig : sdEigC D phD := by
    intro ga s hs
    apply eigF_transport eb
    apply hEig k L A l S hT Q ψ hψ (eb ga) s hs
    intro g
    have : (eb ga)⁻¹ * ((eb.symm.toMulEquiv.trans ((phD.toMulEquiv ^ s).trans (MulAut.conj ga))).trans
        eb.toMulEquiv) g * eb ga = c1^[s] g := by
      show (eb ga)⁻¹ * eb (ga * (phD.toMulEquiv ^ s) (eb.symm g) * ga⁻¹) * eb ga = _
      rw [mulEquiv_pow_apply_eq_iterate, map_mul, map_mul, map_inv]
      show (eb ga)⁻¹ * (eb ga * eb ((⇑phD)^[s] (eb.symm g)) * (eb ga)⁻¹) * eb ga = _
      rw [hiter, ContinuousMulEquiv.apply_symm_apply]; group
    rw [this]; exact twIsConj_pow_iterate hc1 s g
  refine ⟨⟨D, phD, Q, rho, hfr, hres, hnm, hrk, hpl, heig, hrho⟩, e, hr, eb,
    ⟨hcomp, hcan, hcanc, hstW, hstc, hJ⟩, rfl, hrk, fun g => ?_, hrho11⟩
  show twIsConj ψ (eb g) (eb (phD g))
  rw [hphD]; exact hc1 _

end

end G
end PadicSections

end
