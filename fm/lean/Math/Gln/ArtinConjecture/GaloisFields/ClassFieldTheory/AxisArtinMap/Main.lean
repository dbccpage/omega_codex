import Gln.ArtinConjecture.GaloisFields.ClassFieldTheory.AxisArtinMap.Statements
set_option autoImplicit false
open NumberField IsDedekindDomain
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.AxisClassFieldTheory
open ArtinGalois.Fam ArtinGalois.Fam.AxisClassFieldTheory
open DworkFamily.St (Qb Zb Ql AbsGaloisRat Gal)
open ArtinGalois.Data (LieOverSamePlace)

theorem axis_eq_one_of_isOfFinOrder {B : Base} {D : Datum B} (A : F0 D) (w : A.Wax) (h : IsOfFinOrder w) : w = 1 := by
  obtain ⟨n, hn, hw⟩ := (isOfFinOrder_iff_pow_eq_one).1 h
  have h0 : n • Multiplicative.toAdd w = 0 := by
    rw [← toAdd_pow, hw]; rfl
  have h1 : Multiplicative.toAdd w = 0 := by
    funext k
    have := congrFun h0 k
    simp only [Pi.smul_apply, Pi.zero_apply, nsmul_eq_mul] at this
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h (by exact_mod_cast hn.ne')
    · exact h
  exact h1

theorem map_mk_localUnit_eq_of_rel {B : Base} {D : Datum B} (A : F0 D) {j : WeightGroup D →* A.Wax} (hj : A.IsWeightToAxisArtinMap j) (ar : LocalCorrespondence.ArtinMapFamily) (ε : LocalCorrespondence.EpsilonFactorFunction)
    (r : LocalCorrespondence.Rec) (hL : LocalCorrespondence.IsLocalLanglandsData ar ε r) (v : D.P) (x : (v.1.adicCompletionIntegers D.F)ˣ) (y : A.Wax)
    (h : Rel A ar v x y) : j (QuotientGroup.mk (atv v x)) = y := by
  obtain ⟨i, σ, P, u, g, h1, h2, h3, h4, h5, rfl⟩ := h
  exact hj.2 ar ε r hL v i σ P h1 h2 h3 x u g h4 h5

theorem join (h1 : LocWd) (h2 : LocTot) (h3 : UnitImageInjectiveModTorsion) (h4 : UnitImageFiniteIndex) : AxisWeightMapImplication := by
  intro _ hL' _ B D A
  obtain ⟨ar0, ε0, r0, hL0⟩ := hL'.2.2.1
  obtain ⟨hfin, htot⟩ := h2 B D A hL'
  letI : Fintype D.P := hfin.fintype
  choose f hfc hfr using h1 B D A hL'
  let Φ : (∀ v : D.P, (v.1.adicCompletionIntegers D.F)ˣ) →* A.Wax :=
    ∏ v : D.P, (f v).comp (Pi.evalMonoidHom (fun v : D.P => (v.1.adicCompletionIntegers D.F)ˣ) v)
  have hΦ : ∀ z, Φ z = ∏ v : D.P, f v (z v) := by
    intro z; simp [Φ, MonoidHom.finsetProd_apply]
  have hΦa : ∀ v x, Φ (atv v x) = f v x := by
    intro v x
    rw [hΦ]
    rw [Finset.prod_eq_single v]
    · simp [atv]
    · intro w _ hw; simp [atv, Pi.mulSingle_eq_of_ne hw]
    · intro hv; exact absurd (Finset.mem_univ v) hv
  have hrel : ∀ v x, Rel A ar0 v x (f v x) := by
    intro v x
    obtain ⟨y, hy⟩ := htot ar0 ε0 r0 hL0 v x
    rwa [hfr v ar0 ε0 r0 hL0 x y hy]
  have hJΦ : ∀ j : WeightGroup D →* A.Wax, A.IsWeightToAxisArtinMap j → ∀ z, j (QuotientGroup.mk z) = Φ z := by
    intro j hj z
    have hz : z = ∏ v : D.P, atv v (z v) := by
      simp only [atv]; exact (Finset.univ_prod_mulSingle z).symm
    rw [hΦ]
    conv_lhs => rw [hz]
    have e1 : (QuotientGroup.mk (∏ v : D.P, atv v (z v)) : WeightGroup D) =
        ∏ v : D.P, (QuotientGroup.mk (atv v (z v)) : WeightGroup D) := by
      exact map_prod (QuotientGroup.mk' _) _ _
    rw [e1, map_prod]
    refine Finset.prod_congr rfl (fun v _ => ?_)
    exact map_mk_localUnit_eq_of_rel A hj ar0 ε0 r0 hL0 v _ _ (hrel v (z v))
  have hker : CommGroup.torsion (∀ v : D.P, (v.1.adicCompletionIntegers D.F)ˣ) ≤ Φ.ker := by
    intro z hz
    exact MonoidHom.mem_ker.2 (axis_eq_one_of_isOfFinOrder A _ (MonoidHom.isOfFinOrder Φ ((CommGroup.mem_torsion _).1 hz)))
  let j0 : WeightGroup D →* A.Wax := QuotientGroup.lift _ Φ hker
  have hliftMk : ∀ z, j0 (QuotientGroup.mk z) = Φ z := fun z => QuotientGroup.lift_mk _ hker z
  have hΦc : Continuous Φ := by
    have : (Φ : (∀ v : D.P, (v.1.adicCompletionIntegers D.F)ˣ) → A.Wax) = fun z => ∏ v : D.P, f v (z v) :=
      funext hΦ
    rw [this]
    exact continuous_finsetProd _ (fun v _ => (hfc v).comp (continuous_apply v))
  have hj0c : Continuous j0 := by
    rw [(QuotientGroup.isQuotientMap_mk _).continuous_iff]
    have : (j0 ∘ QuotientGroup.mk : (∀ v : D.P, (v.1.adicCompletionIntegers D.F)ˣ) → A.Wax) = Φ :=
      funext hliftMk
    rw [this]; exact hΦc
  have hj0 : A.IsWeightToAxisArtinMap j0 := by
    refine ⟨hj0c, ?_⟩
    intro ar ε r hL v i σ P e1 e2 e3 x u g e4 e5
    rw [hliftMk, hΦa]
    exact hfr v ar ε r hL x _ ⟨i, σ, P, u, g, e1, e2, e3, e4, e5, rfl⟩
  have heq : ∀ j, A.IsWeightToAxisArtinMap j → j = j0 := by
    intro j hj
    refine MonoidHom.ext fun w => ?_
    induction w using QuotientGroup.induction_on with
    | H z => rw [hJΦ j hj z, hliftMk]
  refine ⟨⟨j0, hj0, fun j hj => heq j hj⟩, fun j hj => ?_⟩
  constructor
  · rw [injective_iff_map_eq_one]
    intro w hw
    induction w using QuotientGroup.induction_on with
    | H z =>
      rw [hJΦ j hj z, hΦ] at hw
      have ht := h3 B D A ar0 ε0 r0 hL0 z (fun v => f v (z v)) (fun v => hrel v (z v)) Finset.univ
        (fun v => Finset.mem_univ v) hw
      exact (QuotientGroup.eq_one_iff z).2 ((CommGroup.mem_torsion _).2 (IsOfFinOrder.pi ht))
  · haveI := h4 B D A ar0 ε0 r0 hL0
    refine Subgroup.finiteIndex_of_le (H := Subgroup.closure {y : A.Wax | ∃ (v : D.P) (x : (v.1.adicCompletionIntegers D.F)ˣ), Rel A ar0 v x y}) ((Subgroup.closure_le _).2 ?_)
    rintro y ⟨v, x, hy⟩
    exact ⟨_, map_mk_localUnit_eq_of_rel A hj ar0 ε0 r0 hL0 v x y hy⟩

end ArtinGaloisProofs.AxisClassFieldTheory

namespace ArtinGalois.Fam.AxisClassFieldTheory
theorem n_join_holds : N_join := fun h1 h2 h3 h4 => ArtinGaloisProofs.AxisClassFieldTheory.join h1 h2 h3 h4
end ArtinGalois.Fam.AxisClassFieldTheory
