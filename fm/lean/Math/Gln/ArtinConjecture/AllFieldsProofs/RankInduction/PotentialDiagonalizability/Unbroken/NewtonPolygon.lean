import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.PotentialDiagonalizability.Unbroken.CyclotomicPower
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.PotentialDiagonalizability.Unbroken.FrobeniusComparison
import Gln.ArtinConjecture.AllFieldsProofs.PotentialDiagonalizability.UnbrokenNewtonPolygon.Reduction
import Gln.ArtinConjecture.AllFieldsProofs.PotentialDiagonalizability.UnbrokenNewtonPolygon.Minors
import Gln.ArtinConjecture.AllFieldsProofs.PotentialDiagonalizability.UnbrokenNewtonPolygon.LeastEntriesSum
import Gln.ArtinConjecture.AllFieldsProofs.PotentialDiagonalizability.UnbrokenNewtonPolygon.ExteriorPowerEigenvalues
noncomputable section
namespace ArtinAllFieldsProofs.PotentialDiagonalisability
open PadicHodge
open scoped TensorProduct Matrix Classical
variable {p : ℕ} [Fact p.Prime] {n : ℕ}

theorem newton_slopes_at_point (C : ArtinAllFields.EF.Const p) (w : ℕ) (B : Base p) {E : PadicCoeffField p} [FiniteDimensional ℚ_[p] E] (ϖ : OE E)
    (hE : IsSplittingCoefficientField B E ϖ) (X : DistinguishedElementData B.𝒦 E) (hX : X.u = B.x) {N : ℕ}
    (st : Fin N → SgK B.𝒦 E × ℕ) (h : Fin (N + 1) → GL (Fin C.N) (IntegersTensorAinf E)) (hP : X.ExactPositionPoint st h) (V : LRep p C.N)
    (hroot : C.B.j C.B.root ∈ B.𝒦) (hcrys : ArtinAllFields.EF.EveryFieldAutomorphy.IsCrys B.𝒦 (ArtinAllFields.EF.EveryFieldAutomorphy.hodge C w) V) (k : ℕ)
    (hsl : ∃ (f : ℕ) (A : Matrix (Fin C.N) (Fin C.N) (Qp p)), EichlerShimuraIwahori.ResidueFieldDegreeDivides B.𝒦.fixingSubgroup f ∧
      EichlerShimuraIwahori.HasFrobeniusMatrix B.𝒦.fixingSubgroup (fun g => (Units.map (Matrix.scalar (Fin C.N)).toMonoidHom (epsPow k g)⁻¹) * V g) f A ∧
      ∀ s ≤ A.charpoly.roots, 0 < s.card → s.card < C.N →
        ‖s.prod‖ ^ 2 < (p : ℝ) ^ ((f : ℤ) * ((w : ℤ) + 2 * ∑ i ∈ Finset.univ.filter (fun i : Fin C.N => i.val < s.card), (C.h i - (k : ℤ)))))
    (δ : Dat (liftLam (lamOfK C.N st)) (inc (le_refl E)))
    (hD : IsDatOf ((X.mat st h).map (toR (inc (le_refl E)))) δ) (ρV : Γ p → GL (Fin C.N) (OE E))
    (hρV : ∀ g ∈ B.𝒦.fixingSubgroup, toL ρV g = (Units.map (Matrix.scalar (Fin C.N)).toMonoidHom (epsPow k g)⁻¹) * V g)
    (hinv : ∀ g ∈ B.𝒦.fixingSubgroup, (ρV g).val.map ((rB p _).comp (aR p _)) * δ.P.map (mσ _ g).B = δ.P) :
    X.IsUnbrokenTuple st (X.red st h) := by
  classical
  obtain ⟨f, A, hf, hA, hs⟩ := hsl
  intro i hi hin
  have hBm : ∃ Bm : SpecialFibreComponents E → Matrix {s : Finset (Fin C.N) // s.card = i} {s : Finset (Fin C.N) // s.card = i} (Fl p),
      ∀ ψ, minorsM i (((X.sf C.N st).mat (X.red st h) ψ).map X.S.subtype) =
        (∏ τ, (PadicHodge.red ψ (X.ξ τ)) ^ sLeast i (lamOfK C.N st τ)) • Bm ψ := by
    have hdvd : ∀ ψ : SpecialFibreComponents E, ArtinAllFieldsProofs.CauchyBinetNewtonPolygon.MinDvd i (∏ τ, (PadicHodge.red ψ (X.ξ τ)) ^ sLeast i (lamOfK C.N st τ))
        (((X.sf C.N st).mat (X.red st h) ψ).map X.S.subtype) := by
      intro ψ
      have e1 : ((X.sf C.N st).mat (X.red st h) ψ).map X.S.subtype =
          PadicHodge.tup (fun j => ((X.red st h ψ j).val).map X.S.subtype)
            (fun j => PadicHodge.Dm C.N (PadicHodge.red ψ (X.ξ (st j).1)) (st j).2) := by
        rw [show (X.sf C.N st).mat (X.red st h) ψ = PadicHodge.tup (fun j => (X.red st h ψ j).val)
            (fun j => PadicHodge.Dm C.N ((X.sf C.N st).d ψ j) ((X.sf C.N st).a j)) from rfl,
          ArtinAllFieldsProofs.CauchyBinetNewtonPolygon.tupleMatrix_map]
        congr 1
        funext j
        rw [ArtinAllFieldsProofs.CauchyBinetNewtonPolygon.diagonalMatrix_map]
        rfl
      have e2 : (∏ τ, (PadicHodge.red ψ (X.ξ τ)) ^ sLeast i (lamOfK C.N st τ)) =
          ∏ j, (PadicHodge.red ψ (X.ξ (st j).1)) ^ (i + min (st j).2 C.N - C.N) := by
        simp_rw [ArtinAllFieldsProofs.CauchyBinetNewtonPolygon.sLeast_lamOfK C.N st _ i hin.le]
        rw [← Finset.prod_fiberwise Finset.univ (fun j => (st j).1)
          (fun j => PadicHodge.red ψ (X.ξ (st j).1) ^ (i + min (st j).2 C.N - C.N))]
        refine Finset.prod_congr rfl fun τ _ => ?_
        rw [← Finset.prod_pow_eq_pow_sum]
        refine Finset.prod_congr rfl fun j hj => ?_
        rw [(Finset.mem_filter.1 hj).2]
      rw [e1, e2]
      exact ArtinAllFieldsProofs.CauchyBinetNewtonPolygon.minDvd_tupleMatrix i _ _ _
    refine ⟨fun ψ => Matrix.of fun s t => Classical.choose (hdvd ψ s t), fun ψ => ?_⟩
    ext s t
    exact Classical.choose_spec (hdvd ψ s t)
  obtain ⟨Bm, hBm⟩ := hBm
  refine ⟨Bm, hBm, fun ψ => ?_⟩
  obtain ⟨At, hAt, hrest⟩ := frobenius_matrix_comparison_at_point C w B ϖ hE X hX st h hP V hroot hcrys k δ hD ρV hρV hinv f A hf hA ψ
  obtain ⟨c, Bt, hc, hmin, hred⟩ := hrest i hi hin
  have hBt := hred Bm hBm
  have hext : ∀ x ∈ (minorsM i (At.map ((↑) : OE E → Qp p))).charpoly.roots,
      ∃ s ≤ (At.map ((↑) : OE E → Qp p)).charpoly.roots, s.card = i ∧ x = s.prod :=
    fun x hx => ArtinAllFieldsProofs.CauchyBinetNewtonPolygon.ext_roots _ i x hx
  have hc0 : c ≠ 0 := by
    intro h0
    rw [h0, norm_zero, zero_pow two_ne_zero] at hc
    exact (zpow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) _).ne' hc.symm
  set Bq := Bt.map ((↑) : OE E → Qp p) with hBq
  have hroots : ∀ y ∈ Bq.charpoly.roots, ‖y‖ < 1 := by
    intro y hy
    have h1 : c * y ∈ (minorsM i (At.map ((↑) : OE E → Qp p))).charpoly.roots := by
      have := ArtinAllFieldsProofs.CauchyBinetNewtonPolygon.minorsM_map (OE E).val.toRingHom i At
      have e : (minorsM i At).map ((↑) : OE E → Qp p) = minorsM i (At.map ((↑) : OE E → Qp p)) := this
      rw [← e, hmin]
      exact ArtinAllFieldsProofs.CauchyBinetNewtonPolygon.mem_roots_smul Bq c hy
    obtain ⟨s, hsle, hscard, hseq⟩ := hext _ h1
    have hlt := hs s (hAt ▸ hsle) (hscard ▸ hi) (hscard ▸ hin)
    rw [← hseq, hscard, ← hc, norm_mul, mul_pow] at hlt
    have hcpos : 0 < ‖c‖ ^ 2 := by positivity
    have : ‖y‖ ^ 2 < 1 := by nlinarith
    nlinarith [norm_nonneg y]
  have hent : ∀ a b, ‖Bq a b‖ ≤ 1 := fun a b => (Bt a b).2.2
  obtain ⟨ε, hε, hpow⟩ := ArtinAllFieldsProofs.CauchyBinetNewtonPolygon.pow_card_entries_lt Bq hent hroots
  set M := Fintype.card {s : Finset (Fin C.N) // s.card = i}
  have hzero : (Bt.map ψ) ^ M = 0 := by
    have e1 : (Bt.map ψ) ^ M = (Bt ^ M).map ψ := (RingHom.map_pow (ψ.toRingHom.mapMatrix) Bt M).symm
    have e2 : Bq ^ M = (Bt ^ M).map ((↑) : OE E → Qp p) :=
      (RingHom.map_pow ((OE E).val.toRingHom.mapMatrix) Bt M).symm
    rw [e1]
    ext a b
    rw [Matrix.map_apply, Matrix.zero_apply]
    apply ArtinAllFieldsProofs.CauchyBinetNewtonPolygon.psi_eq_zero_of_norm_lt
    have := hpow a b
    rw [e2, Matrix.map_apply] at this
    exact lt_of_le_of_lt this hε
  refine ⟨(f / Function.minimalPeriod frobeniusInvComponent ψ) * M, ?_⟩
  have e3 : (cycProd Bm ψ).map (pi0 p) ^ (f / Function.minimalPeriod frobeniusInvComponent ψ) =
      ((cycProd Bm ψ) ^ (f / Function.minimalPeriod frobeniusInvComponent ψ)).map (pi0 p) :=
    by rw [← RingHom.mapMatrix_apply, ← RingHom.mapMatrix_apply, map_pow]
  rw [pow_mul, e3, ← hBt]
  exact hzero
end ArtinAllFieldsProofs.PotentialDiagonalisability
