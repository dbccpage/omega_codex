module
public import Gln.AbcConjecture.NumberFields.ThetaHeights.ThetaCone.Forms
public import Gln.AbcConjecture.NumberFields.Preliminaries.Integral.LiftAlgebraicallyClosed

@[expose] public section

noncomputable section

namespace AbcNumberFields.ThetaHeights

open MvPolynomial

variable {g M : ℕ}

theorem ThetaPresentation.exists_point (P : ThetaPresentation g M) {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : Siegel τ) : ∃ v : P.η → ℂ, ∀ (G : MvPolynomial P.Index ℤ) (F : BaseRing g),
      aeval P.allGen G = algebraMap (BaseRing g) (BaseField g) F → ∀ x : baseOpen g, x.1 none = 1 →
        baseMatrix x.1 = τ → aeval (Sum.elim (thetaConstant M τ) v) G = F.1 x := by
  classical
  have hC : ∀ {σ S : Type} [CommRing S] (f f' : MvPolynomial σ ℤ →+* S) (n : ℤ), f (C n) = f' (C n) :=
    fun f f' n => RingHom.congr_fun (RingHom.ext_int (f.comp C) (f'.comp C)) n
  obtain ⟨x₀, hx₀τ, hx₀1⟩ := exists_baseOpen hτ 1
  let j := algebraMap (BaseRing g) (BaseField g)
  have hj : Function.Injective j := IsFractionRing.injective (BaseRing g) (BaseField g)
  let ι : MvPolynomial P.Index ℤ ⧸ P.ideal →+* BaseField g :=
    Ideal.Quotient.lift P.ideal (aeval P.allGen).toRingHom fun a ha => ha
  have hι : Function.Injective ι := RingHom.lift_injective_of_ker_le_ideal _ _ le_rfl
  have hιmk : ∀ G, ι (Ideal.Quotient.mk P.ideal G) = aeval P.allGen G := fun G => rfl
  let e : BaseRing g ≃+* j.range :=
    RingEquiv.ofBijective j.rangeRestrict
      ⟨fun a b h => hj (congrArg Subtype.val h), j.rangeRestrict_surjective⟩
  let A : Subring (MvPolynomial P.Index ℤ ⧸ P.ideal) := j.range.comap ι
  let φ : A →+* ℂ := (AbcNumberFields.Preliminaries₃.smoothRing.value x₀).toRingHom.comp
    (e.symm.toRingHom.comp ((ι.comp A.subtype).codRestrict j.range fun a => a.2))
  have hφ : ∀ (r : A) (F : BaseRing g), ι r = j F → φ r = F.1 x₀ := by
    intro r F h
    have he : e.symm ⟨ι r, r.2⟩ = F := e.symm_apply_eq.mpr (Subtype.ext h)
    change AbcNumberFields.Preliminaries₃.smoothRing.value x₀ (e.symm ⟨ι r, r.2⟩) = F.1 x₀
    rw [he]
    rfl
  have memA : ∀ a, Ideal.Quotient.mk P.ideal (X (Sum.inl a)) ∈ A := fun a =>
    ⟨thetaNull M a, by simp [hιmk, ThetaPresentation.allGen, thetaField, j]⟩
  let θA : MvPolynomial (Characteristic g M) ℤ →+* A :=
    eval₂Hom (Int.castRingHom A) fun a => ⟨_, memA a⟩
  have hθA : ι.comp ((algebraMap A (MvPolynomial P.Index ℤ ⧸ P.ideal)).comp θA) =
      eval₂Hom (Int.castRingHom (BaseField g)) (thetaField M) := by
    refine MvPolynomial.ringHom_ext (fun n => ?_) (fun a => ?_)
    · exact hC _ _ n
    · simp only [RingHom.comp_apply, θA, eval₂Hom_X']
      exact (hιmk (X (Sum.inl a))).trans (by simp [ThetaPresentation.allGen])
  have hX : ∀ i, Ideal.Quotient.mk P.ideal (X i) ∈
      integralClosure A (MvPolynomial P.Index ℤ ⧸ P.ideal) := by
    rintro (a | y)
    · exact (integralClosure A _).algebraMap_mem ⟨_, memA a⟩
    · obtain ⟨q, hq, hq0⟩ := P.integral y
      refine ⟨q.map θA, hq.map θA, hι ?_⟩
      rw [Polynomial.eval₂_map, Polynomial.hom_eval₂, hθA, map_zero, hιmk]
      simpa [ThetaPresentation.allGen] using hq0
  have : Algebra.IsIntegral A (MvPolynomial P.Index ℤ ⧸ P.ideal) := by
    refine ⟨fun r => ?_⟩
    obtain ⟨G, rfl⟩ := Ideal.Quotient.mk_surjective r
    change Ideal.Quotient.mk P.ideal G ∈ integralClosure A _
    induction G using MvPolynomial.induction_on with
    | C n =>
      rw [show Ideal.Quotient.mk P.ideal (C n) = (n : MvPolynomial P.Index ℤ ⧸ P.ideal) from
        eq_intCast ((Ideal.Quotient.mk P.ideal).comp C) n]
      exact intCast_mem _ n
    | add p q hp hq => rw [map_add]; exact add_mem hp hq
    | mul_X p i hp => rw [map_mul]; exact mul_mem hp (hX i)
  obtain ⟨ψ, hψ⟩ := AbcNumberFields.Preliminaries₃.exists_ringHom_comp_eq_of_isIntegral
    (B := MvPolynomial P.Index ℤ ⧸ P.ideal) φ (by
    intro a ha
    rw [RingHom.mem_ker] at ha ⊢
    rw [show a = 0 from Subtype.ext ha, map_zero])
  refine ⟨fun y => ψ (Ideal.Quotient.mk P.ideal (X (Sum.inr y))), ?_⟩
  intro G F hGF x hx1 hxτ
  have hx : x = x₀ := by
    refine Subtype.ext (funext fun o => ?_)
    rcases o with _ | p
    · exact hx1.trans hx₀1.symm
    · exact congrFun (siegelMatrix_injective (hxτ.trans hx₀τ.symm)) p
  subst hx
  have hψA : ∀ r : A, ψ r = φ r := fun r => RingHom.congr_fun hψ r
  have key : (aeval (Sum.elim (thetaConstant M τ) fun y =>
      ψ (Ideal.Quotient.mk P.ideal (X (Sum.inr y))))).toRingHom =
      ψ.comp (Ideal.Quotient.mk P.ideal) := by
    refine MvPolynomial.ringHom_ext (fun n => ?_) (fun i => ?_)
    · exact hC _ _ n
    · rcases i with a | y
      · have h := hψA ⟨_, memA a⟩
        rw [hφ _ (thetaNull M a) (by simp [hιmk, ThetaPresentation.allGen, thetaField, j]),
          thetaNull_apply, hx1, hxτ, one_mul] at h
        simpa using h.symm
      · simp
  have hmem : Ideal.Quotient.mk P.ideal G ∈ A := ⟨F, by rw [hιmk, hGF]⟩
  exact (RingHom.congr_fun key G).trans ((hψA ⟨_, hmem⟩).trans (hφ _ F (by rw [hιmk, hGF])))

end AbcNumberFields.ThetaHeights
