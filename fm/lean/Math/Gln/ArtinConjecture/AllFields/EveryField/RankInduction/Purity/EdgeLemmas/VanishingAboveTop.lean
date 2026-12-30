import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.EdgeLemmas.ForcedFactors
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.EdgeLemmas.FaceAnnihilator
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.EdgeLemmas.AnnihilatorDescent
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.Clear
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.GaloisDerivations
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.RankInduction₂.Purity₃.EdgeLemmas
open CategoryTheory IsLocalRing Gal Filter ArtinSoluble.CA
open Pat (OO ultraLimitHom StageIndex₂)
variable {p : ℕ} [Fact p.Prime] {W W₀ R : Type} [CommRing W] [IsScal p W] [Algebra ℤ_[p] W] [CommRing W₀] [Algebra ℤ_[p] W₀] [IsCoef p W₀] [Algebra W₀ W] [CommRing R]
  {D : Setting p} {A : D.Cls} {n b : ℕ} {S : D.K.Lev} {𝔱 : ComplexChoices W D} {𝒪 : OrdTh D.E W₀} {𝔶 𝔰 𝔦 : Ideal (𝒰 (OO W) D.K n)} {C : Cut n} {ν : NumberedSplittingAlgebra (𝔱.fr n S)}

seal Sh.Num.patchedFlagComplex Sh.Num.patchedOperatorEnd Sh.Num.ordinaryRestriction faceOp ArtinAllFields.OperatorCalculus.tens FaceLemmas.ProductConstituents.IsConstituentOf

namespace AnnihilatorDescent
variable {K : Type} [Field K]

theorem evalAt_rules {H E : Type} [Ring E] [Algebra K E] (φ : R →+* K) (t : H → E) : (∀ a, evalAt φ t (algebraMap R _ a) = algebraMap K E (φ a)) ∧ ∀ h, evalAt φ t (.ι R h) = t h :=
  letI := Algebra.compHom E φ
  ⟨(FreeAlgebra.lift R t).commutes, FreeAlgebra.lift_ι_apply t⟩

seal evalAt

theorem descend_kill {H k : Type} [Field k] {Y : ArtinAllFields.OperatorCalculus.Cx R} (T : H → (Y ⟶ Y)) (φ : R →+* k) (ι : k →+* K) (t : H → k) (j : ℤ)
    (h : ∃ a, FreeAlgebra.lift K (fun h => ι (t h)) a = 1 ∧ ∀ i > j, Kill a i fun h => (ArtinAllFields.OperatorCalculus.tens (ι.comp φ)).cx.map (T h)) :
    ∃ u, evalAt φ t u ≠ 0 ∧ ∀ (L : Type) [Field L] (ψ : R →+* L), RingHom.ker ψ = RingHom.ker φ → ∀ i > j, Sh.OperatorProjectors.act ψ (fun h => Sh.OperatorProjectors.hm ψ i (T h)) u = 0 := by
  obtain ⟨a, one, z⟩ := h
  obtain ⟨u, ne, h⟩ := descend_free T (ι.comp φ) (ι.comp (evalAt φ t)) (fun a => congrArg ι ((evalAt_rules φ t).1 a)) (fun h => congrArg ι ((evalAt_rules φ t).2 h)) one z
  exact ⟨u, (map_ne_zero ι).1 ne, fun L _ ψ e => h L ψ (e.trans (φ.ker_comp_of_injective ι.injective).symm)⟩

theorem rel_le {W : Type} [CommRing W] [IsScal p W] {s : 𝒰 W D.K n →+* R} {𝔠 : Cond D.K} (le : 𝔠.all W n S ≤ RingHom.ker s) : rel₀ W n S ≤ RingHom.ker (s.comp (data W D.K n).toRingHom) := by
  have : rels W D n S ≤ RankInduction₂.hecke (RingHom.ker s) := (RankInduction₂.rels_le (b := 0)).trans (Ideal.comap_mono ((blockTriangularIdeal_le_all {}).trans ((sheet_le_all 𝔠).trans le)))
  rw [← RingHom.comap_ker]
  exact (le_sup_left.trans le_sup_left).trans this

theorem splits_map {f : _ →+* R} {g} (h : ν.Splits C f g) (ι : R →+* K) : ν.Splits C (ι.comp f) (ι.comp g) := fun v => by
  rw [RingHom.comp_assoc, ← Polynomial.map_map, h v, Polynomial.map_prod]
  simp only [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, ι.map_sub, ι.map_one, RingHom.comp_apply]

variable [IsAlgClosed K] (dp : S.IsDeep) {s : 𝒰 (OO W) D.K n →+* K} (fo : Forced S 𝔱 (RingHom.ker s) C) {f : OO ν.Λ →+* K}
  (ov : f.comp ν.oo = (s.comp (data _ _ n).toRingHom).comp (𝔱.fr n S).ι) (ker : rel₀ _ n S ≤ RingHom.ker (s.comp (data _ _ n).toRingHom)) (sp : ν.Splits C f (s.comp (C.data₃ _ _).toRingHom))
include dp fo ov ker sp

theorem low (un : p * f (Sh.lim _ ν.y.st.disc) ≠ 0) (ω : FaceLemmas.NumberedSubdatum ν C.c C.k true) (ω' : FaceLemmas.NumberedSubdatum ν C.c' C.k' false) : letI θ (h : HIx S) := s (data _ _ n ((uT _ _ n).rev h.1.1 h.2))
    Low 𝔱.𝔫 (f.comp (Sh.lim _)) θ ω.y.st ω'.y.st ∧ Low 𝔱.𝔫 (f.comp (Sh.lim _)) θ ω'.y.st ω.y.st := by
  have H (j j' : ℤ) := sum_le (ω := ω) (ω' := ω') dp fo ov ker sp (AnnihilatorDescent.fac dp ω un j :) (AnnihilatorDescent.fac dp ω' un j' :)
  dsimp only at H
  exact ⟨fun j j' o => H j j' (.inl o), fun j j' o => (H j' j (.inr o)).symm⟩

seal Kill Low in
theorem kill_cut (un : p * f (Sh.lim _ ν.y.st.disc) ≠ 0) (c) : ∃ q, FreeAlgebra.lift K (fun h : HIx S => s (data _ _ n ((uT _ _ n).rev h.1.1 h.2))) q = 1 ∧ ∀ i > Sh.top (n + 1) 𝔱.𝔫.K,
    Kill q i fun h => (ArtinAllFields.OperatorCalculus.tens f).cx.map (faceOp 𝔱.𝔫 (Sh.lim ν.Λ) ν.y.st (C.edge + 1) (n - C.edge) c (𝔱.𝔫.hecke _ S _ h.1.1.1 h.2)) := by
  have fit : C.c + C.k ≤ n ∧ C.c' + C.k' ≤ n := by have := C.sum; rw [Cut.c, Cut.c']; cases C.first <;> dsimp only [cond_true, cond_false] <;> omega
  obtain ⟨ω⟩ := FaceLemmas.nonempty_numberedSubdatum ν true dp fit.1
  obtain ⟨ω'⟩ := FaceLemmas.nonempty_numberedSubdatum ν false dp fit.2
  have H := low dp fo ov ker sp un ω ω'
  have key {d d' a a' w w'} (ω : FaceLemmas.NumberedSubdatum ν d a w) (ω' : FaceLemmas.NumberedSubdatum ν d' a' w') {θ} (H : Low 𝔱.𝔫 (f.comp (Sh.lim _)) θ ω.y.st ω'.y.st)
      (e : d = 0 ∧ d' = a + 1 ∧ n = a + 1 + a' ∧ C.edge + 1 = a + 1 ∧ n - C.edge = a' + 1) : ∃ q, FreeAlgebra.lift K θ q = 1 ∧ ∀ i > Sh.top (n + 1) 𝔱.𝔫.K,
      Kill q i fun h => (ArtinAllFields.OperatorCalculus.tens f).cx.map (faceOp 𝔱.𝔫 (Sh.lim ν.Λ) ν.y.st (C.edge + 1) (n - C.edge) c (𝔱.𝔫.hecke _ S _ h.1.1.1 h.2)) := by
    obtain ⟨rfl, rfl, e⟩ := e
    exact (exists_annihilator_faceOp_above_top dp ω ω' e un c H :)
  have := C.sum
  cases e : C.first
  · exact key ω' ω H.2 (by simp only [Cut.c, Cut.c', Cut.edge, e, cond_false, true_and]; omega)
  · exact key ω ω' H.1 (by simp only [Cut.c, Cut.c', Cut.edge, e, cond_true, true_and]; omega)
end AnnihilatorDescent

seal AnnihilatorDescent.Kill Sh.OperatorProjectors.act Sh.OperatorProjectors.hm in
theorem exists_above (dp : S.IsDeep) (large : S.Large) {k : Type} [Field k] [CharZero k] {s : 𝒰 (OO W) D.K n →+* k} (le : Cond.all (OO W) n { zero := {C.edge} } S ≤ RingHom.ker s)
    (fo : Forced S 𝔱 (RingHom.ker s) C) {φ : OO ν.Λ →+* k} (ov : ∀ a, φ (ν.oo a) = s (data _ _ n ((𝔱.fr n S).ι a))) (disc : φ (Sh.lim _ ν.y.st.disc) ≠ 0)
    (sp : ν.Splits C φ (s.comp (C.data₃ _ _).toRingHom)) (c : Bool) : ∃ w : FreeAlgebra (OO ν.Λ) (HIx S),
      evalAt φ (fun h => s (data _ _ n ((uT _ _ n).rev h.1.1 h.2))) w ≠ 0 ∧ ∀ (L : Type) [Field L] (ψ : OO ν.Λ →+* L), RingHom.ker ψ = RingHom.ker φ → ∀ i > Sh.top (n + 1) 𝔱.𝔫.K,
        Sh.OperatorProjectors.act ψ (fun h => Sh.OperatorProjectors.hm ψ i (faceOp 𝔱.𝔫 (Sh.lim ν.Λ) ν.y.st (C.edge + 1) (n - C.edge) c (𝔱.𝔫.hecke _ S _ h.1.1.1 h.2))) w = 0 := by
  obtain ⟨K, _, _, ⟨ι⟩⟩ : ∃ (K : Type) (_ : Field K), IsAlgClosed K ∧ Nonempty (k →+* K) := ⟨AlgebraicClosure k, inferInstance, inferInstance, ⟨algebraMap _ _⟩⟩
  have un : p * ι.comp φ (Sh.lim _ ν.y.st.disc) ≠ 0 := by
    rw [RingHom.comp_apply, ← map_natCast ι, ← map_mul, map_ne_zero]; exact mul_ne_zero (NeZero.ne (p : k)) disc
  rw [← s.ker_comp_of_injective ι.injective] at fo
  have H := AnnihilatorDescent.kill_cut (ν := ν) (f := ι.comp φ) (s := ι.comp s) dp fo (RingHom.ext fun a => by simp only [RingHom.comp_apply, ov, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom])
    (AnnihilatorDescent.rel_le (le.trans (s.ker_comp_of_injective ι.injective).ge)) (by rw [RingHom.comp_assoc]; exact AnnihilatorDescent.splits_map sp ι) un c
  simp only [RingHom.comp_apply ι s] at H
  exact (AnnihilatorDescent.descend_kill (fun h : HIx S => faceOp 𝔱.𝔫 (Sh.lim ν.Λ) ν.y.st (C.edge + 1) (n - C.edge) c (𝔱.𝔫.hecke _ S _ h.1.1.1 h.2)) φ ι
    (fun h => s (data _ _ n ((uT _ _ n).rev h.1.1 h.2))) (Sh.top (n + 1) 𝔱.𝔫.K) H :)

end ArtinAllFields.EF.RankInduction₂.Purity₃.EdgeLemmas
