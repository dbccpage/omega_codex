import Gln.ArtinConjecture.AllFieldsProofs.Analysis.EigenvalueSupport.FamilyLift
import Gln.ArtinConjecture.AllFieldsProofs.Analysis.EigenvalueSupport.FamilyClosed
import Gln.ArtinConjecture.AllFieldsProofs.Analysis.EigenvalueSupport.MarkUnit
import Gln.ArtinConjecture.AllFieldsProofs.Analysis.EigenvalueSupport.Ultrapower
import Gln.ArtinConjecture.AllFieldsProofs.Analysis.EigenvalueSupport.HeckeCommutation
import Gln.ArtinConjecture.AllFieldsProofs.Analysis.EigenvalueSupport.ReverseCharacteristicPolynomial
import Gln.ArtinConjecture.AllFields.EveryField.Analysis.Block.Existence
import Gln.ArtinConjecture.AllFields.EveryField.Analysis.TestComplex.FiniteSlope
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.BaseChange
set_option autoImplicit false

namespace ArtinAllFieldsProofs.InducedTowerSupport
open ArtinAllFields.EF ArtinAllFields.EF.An ArtinAllFields.EF.An.Block ArtinSoluble.L ArtinSoluble.L.Loc CategoryTheory ArtinAllFields.EF.Sh
variable {p : ℕ} [Fact p.Prime] {D : Setting p} {𝔫 : Sh.Num D.K} (V : An.Block D 𝔫) {S : D.K.Lev}

theorem closed_phi_of (deep : S.IsDeep) {E₀ : PField p} (hE : ∀ u, IntermediateField.normalClosure ℚ_[p] (V.𝒦 u) (PadicAlgCl p) ≤ E₀)
    (hiff : ∀ {δ ρ η} (L : V.Lift S δ ρ η) (w : L.B) {e c : ℕ} {x : V.ι → Fin D.N → L.B} {z : EveryFieldAutomorphy.InV D → Fin D.N → PadicAlgCl p},
      (∀ u i, x u i ∣ p ^ c ∧ L.b.f (x u i) * z (V.idx u) i = p ^ e * V.q u ^ (V.𝒱.hw i + i.rev)) →
      (V.Φ S (L.b.f w) z δ ρ η ↔ L.HeckePolynomialsOccur fun _ _ r => V.critTest (fun u => r.comp (L.j u)) (r w) e fun u i => r (x u i))) :
    EveryFieldAutomorphy.Closed D S E₀ (V.Φ S) := by
  intro E hE₀ B P w m δ hP _hw hm hδ hD
  have hL : ∀ b : B.Pt, (V.Φ S (b.f w) (m · · b)).SupportContains δ P b.f →
      Nonempty (V.Lift S (fun v g i => b.f (δ v g i)) (P.map b.f).x (P.map b.f).η) := by
    intro b hb
    obtain ⟨L, -⟩ := hb
    exact ⟨L⟩
  obtain ⟨alg, j, y, ysm, hy⟩ := exists_family V deep hE hE₀ B P δ hP hδ _ hD hL
  let ι₀ : B →+* ArtinAllFields.Pat.OO B := (ArtinAllFields.Pat.ultraLimitHom B.R).comp (Pi.constRingHom ArtinAllFields.Pat.StageIndex₂ B)
  let eqv : B ≃+* ArtinAllFields.Pat.OO B := RingEquiv.ofBijective ι₀ (ultrapower_diagonal_bijective B)
  let fb : B.Pt → (ArtinAllFields.Pat.OO B →+* PadicAlgCl p) := fun b => b.f.comp eqv.symm.toRingHom
  have hfb : ∀ (b : B.Pt) (a : B), fb b (ArtinAllFields.Pat.ultraLimitHom B fun _ => a) = b.f a := fun b a => by
    have : (ArtinAllFields.Pat.ultraLimitHom B fun _ => a) = eqv a := rfl
    simp only [fb, RingHom.comp_apply, this, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom, RingEquiv.symm_apply_apply]
  let L : ∀ b : B.Pt, V.Lift S (fun v g i => b.f (δ v g i)) (P.map b.f).x (P.map b.f).η := fun b =>
    Lift.mk E B b (fb b) (hfb b) j (hy b).1 y ysm (hy b).2.1 (hy b).2.2
  obtain ⟨e, c, x, hxc, hxe⟩ := ClosedPhi.exists_marks V B m hm
  have hΦ : ∀ b : B.Pt, (V.Φ S (b.f w) (m · · b)).SupportContains δ P b.f ↔
      (L b).HeckePolynomialsOccur fun _ _ r => V.critTest (fun u => r.comp (j u)) (r w) e fun u i => r (x u i) :=
    fun b => hiff (L b) w fun u i => ⟨hxc u i, hxe b u i⟩
  let W : Tower D.N 𝔫.K (TruncatedStageRing B) := (𝔫.blkWild y.st V.blk).obj fun i =>
    V.critTest (fun u => (algebraMap B (TruncatedStageRing B i.1)).comp (j u)) (algebraMap B (TruncatedStageRing B i.1) w) e
      fun u k => algebraMap B (TruncatedStageRing B i.1) (x u k)
  let T : {v : D.K.Prime // v ∉ S.primes} × ℕ → 𝔫.Ops D.N S (TruncatedStageRing B) := fun a => 𝔫.hecke D.N S (TruncatedStageRing B) a.1.1 a.2
  let cf : {v : D.K.Prime // v ∉ S.primes} × ℕ → B := fun a => (P.x (ArtinAllFields.Gal.frob a.1.1)).charpolyRev.coeff a.2
  have hcf : ∀ (b : B.Pt) a, b.f (cf a) = ((P.map b.f).x (ArtinAllFields.Gal.frob a.1.1)).charpolyRev.coeff a.2 := fun b a => by
    simp only [cf, EveryFieldAutomorphy.Sol.map, ClosedPhi.charpolyRev_map, Polynomial.coeff_map]
  have key : ∀ b : B.Pt, ((L b).HeckePolynomialsOccur fun _ _ r => V.critTest (fun u => r.comp (j u)) (r w) e fun u i => r (x u i)) ↔
      EigenvaluesOccurAt y.st W T cf b (fb b) := by
    intro b
    exact ClosedPhi.occurs_iff_occursAt V (L b) _ cf (hcf b)
  have nil : ∀ n, IsNilpotent (p : TruncatedStageRing B n) := fun n => (isSt_st B.p_nonunit n).nil
  have hp : 2 < p := by have := D.B.seven_le; omega
  have hN : 2 ≤ D.N := by have := D.two_le; simp only [Const.N]; omega
  let jS : ∀ (i : ArtinAllFields.Pat.StageIndex₂) u, NormalClosureIntegers (V.𝒦 u) →+* TruncatedStageRing B i.1 := fun i u => (algebraMap B (TruncatedStageRing B i.1)).comp (j u)
  let wS : StageRingProduct (TruncatedStageRing B) := fun i => algebraMap B (TruncatedStageRing B i.1) w
  let xS : ∀ i : ArtinAllFields.Pat.StageIndex₂, V.ι → Fin D.N → TruncatedStageRing B i.1 := fun i u k => algebraMap B (TruncatedStageRing B i.1) (x u (k - 1))
  have test := V.toPlaces.isTest_crit V.𝒱 V.k e nil jS wS xS hp
  obtain ⟨s, slope⟩ := V.toPlaces.isSlope_crit V.𝒱 V.k e nil jS wS xS hp hN (c := c) fun i u k => by
    have := map_dvd (algebraMap B (TruncatedStageRing B i.1)) (hxc u (k - 1))
    rwa [map_pow, map_natCast] at this
  have fin : 𝔫.IsFin y.st (p ^ s) W := Num.IsFin.blk V.blk _ s V.set_le (IsTest.isTower 𝔫 test) slope
  have ok : y.st.Ok := Datum.Small.ok ysm deep B.p_nonunit
  have comm : ∀ a a', ArtinAllFields.OperatorCalculus.Htpy ((𝔫.op (Sh.lim B) ⊥ (T a)).app ((𝔫.sharp y.st).obj W) ≫ (𝔫.op (Sh.lim B) ⊥ (T a')).app ((𝔫.sharp y.st).obj W))
      ((𝔫.op (Sh.lim B) ⊥ (T a')).app ((𝔫.sharp y.st).obj W) ≫ (𝔫.op (Sh.lim B) ⊥ (T a)).app ((𝔫.sharp y.st).obj W)) :=
    fun a a' => hecke_comm 𝔫 S (Sh.lim B) ⊥ ((𝔫.sharp y.st).obj W) a.1.1 a'.1.1 a.2 a'.2
  have hocc : ∀ b : B.Pt, (V.Φ S (b.f w) (m · · b)).SupportContains δ P b.f →
      ∃ f : ArtinAllFields.Pat.OO B →+* PadicAlgCl p, (∀ a, f (ArtinAllFields.Pat.ultraLimitHom B fun _ => a) = b.f a) ∧ EigenvaluesOccurAt y.st W T cf b f :=
    fun b hb => ⟨fb b, hfb b, (key b).1 ((hΦ b).1 hb)⟩
  intro b
  exact (hΦ b).2 ((key b).2 (family_closed B fin ok T comm cf _ hD hocc b (fb b) (hfb b)))

end ArtinAllFieldsProofs.InducedTowerSupport
