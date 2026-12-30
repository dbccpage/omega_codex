import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.FaceLemmas.Defs
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.RootNumbering
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.HeckePoints.Factorisation
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.RankInduction₂.Purity₃.FaceLemmas
open CategoryTheory IsLocalRing Gal Filter MC
open Pat (OO ultraLimitHom StageIndex₂)
variable {p : ℕ} [Fact p.Prime] {W k : Type} [CommRing W] [IsScal p W] [Algebra ℤ_[p] W] [Field k] {D : Setting p} {n b c c' a a' : ℕ} {S : D.K.Lev} {𝔱 : ComplexChoices W D}
  {ν : NumberedSplittingAlgebra (𝔱.fr n S)} {w w' r : Bool} {f : OO ν.Λ →+* k}

section
variable {g₀ : 𝕋 (OO W) D.K n →+* k}

private theorem selfNumbering_lim (ν : NumberedSplittingAlgebra (𝔱.fr n S)) (z) : ν.oo (ultraLimitHom _ z) = ultraLimitHom _ fun i => algebraMap _ ν.Λ (z i) := by
  rw [← Sh.lim_red, ← Sh.lim_red, ν.ultrapowerMap_lim]; exact congrArg _ (funext fun i => (ν.st i.1).commutes (z i))
private theorem oo_limO_eq_limO_phi (ω : NumberedSubdatum ν c a w) (z) : ω.oo (ultraLimitHom _ z) = ultraLimitHom _ fun i => ω.φ (z i) := by
  rw [← Sh.lim_red, ← Sh.lim_red, ω.ultrapowerMap_lim]; exact congrArg _ (funext fun i => ω.st_eq i.1 (z i))

variable (ov : f.comp ν.oo = g₀.comp (𝔱.fr n S).ι) (ker : rel₀ _ n S ≤ RingHom.ker g₀)
include ov

private theorem const_eq (z) : f (Fr.const _ (algebraMap _ ν.Λ z)) = g₀ ((𝔱.fr n S).ι (Fr.const _ z)) :=
  (congrArg f (selfNumbering_lim ν fun _ => z)).symm.trans (RingHom.congr_fun ov _)

include ker

private theorem selfNumbering_agree : HeckePoints₂.Agree ((uT _ D.K n).map g₀) ν.y (f.comp (Fr.const _)) := by
  rw [HeckePoints₂.agree_same ν.same, show (f.comp (Fr.const _)).comp (algebraMap _ _) = (g₀.comp (𝔱.fr n S).ι).comp (Fr.const _) from RingHom.ext (const_eq ov)]
  exact HeckePoints₂.agree_frame _ ker

private theorem comp_oo_eq_of_factorisation (ω : NumberedSubdatum ν c a w) {g A} (h : HeckePoints₂.IsPart (𝔱.fr n S) ν.oo f g (HeckePoints₂.part ((uT _ D.K n).map g₀) c a w A))
    (hA : ∀ v : Sh.Tame S, A ⟨v.1.1, v.2⟩ = ∏ i : Fin (a + 1), (.X - .C (f.comp (Fr.const _) (ν.y.δ (sh c i) v.φ) - 1))) : f.comp ω.oo = g.comp (𝔱.fr a S).ι := by
  have e (z) : f (ω.oo (Fr.const _ z)) = f (Fr.const _ (ω.φ z)) := congrArg f (oo_limO_eq_limO_phi ω fun _ => z)
  obtain ⟨d, hd⟩ := ν.disc
  have : IsDomain (𝔱.fr n S).Λ := NoZeroDivisors.to_isDomain _
  have : IsDomain ν.Λ := d.symm.toMulEquiv.isDomain
  refine h.ov _ _ (fun z => ?_) ?_ ?_
  · rw [oo_limO_eq_limO_phi, selfNumbering_lim]; exact congrArg _ (funext fun i => (ω.φ.commutes (z i)).trans (IsScalarTower.algebraMap_apply W (𝔱.fr n S).Λ ν.Λ _))
  · rw [show (f.comp ω.oo).comp (Fr.const _) = (f.comp (Fr.const _)).comp ω.φ.toRingHom from RingHom.ext e, ← HeckePoints₂.agree_same ω.same]
    refine (selfNumbering_agree ov ker).part ν.nb (fun v i j h => ?_) ω.le (HeckePoints₂.numbered_of HeckePoints₂.st_inj ω.nb) ω.δ hA
    obtain ⟨x, hx⟩ := HeckePoints₂.exists_var (𝔱.fr n S) v i
    obtain ⟨y, hy⟩ := HeckePoints₂.exists_var (𝔱.fr n S) v j
    obtain rfl := MvPowerSeries.X_inj.1 (d.injective (((hd x).1 v i hx).trans (h.trans ((hd y).1 v j hy).symm)))
    exact (TCo.a.inj (hx.symm.trans hy)).2
  · rw [e, ω.φ_w]
    cases w
    · exact (f.comp (Fr.const _)).map_zero
    · exact (const_eq ov _).trans (congrArg g₀ (((𝔱.fr n S).ι_X _).trans (congrArg _ (𝔱.fr n S).var_w)))
end

theorem exists_point (dp : S.IsDeep) {C : Cut n} (ω : NumberedSubdatum ν C.c C.k true) (ω' : NumberedSubdatum ν C.c' C.k' false) {g₀ : 𝕋 (OO W) D.K n →+* k}
    (ov : f.comp ν.oo = g₀.comp (𝔱.fr n S).ι) (ker : rel₀ _ n S ≤ RingHom.ker g₀) {e e' : HIx S → k} (one : ∀ v, e (v, 0) = 1 ∧ e' (v, 0) = 1)
    (deg : ∀ h, (C.k + 1 < h.2 → e h = 0) ∧ (C.k' + 1 < h.2 → e' h = 0))
    (mul : ∀ h : HIx S, g₀ ((uT _ _ n).rev h.1.1 h.2) = ∑ i ∈ .range (h.2 + 1), e (h.1, i) * e' (h.1, h.2 - i)) :
    ∃ g : C.𝕋₃ (OO W) D.K →+* k, g.comp (C.in₀ _ _).toRingHom = g₀ ∧ C.prod ⊥ (.span {(uT _ _ _).w}) ≤ RingHom.ker g ∧ ν.Splits C f g ∧
      f.comp ω.oo = (g.comp (C.in₁ _ _).toRingHom).comp (𝔱.fr _ S).ι ∧ f.comp ω'.oo = (g.comp (C.in₂ _ _).toRingHom).comp (𝔱.fr _ S).ι ∧
      ∀ h : HIx S, g (C.in₁ _ _ ((uT _ _ _).rev h.1.1 h.2)) = e h ∧ g (C.in₂ _ _ ((uT _ _ _).rev h.1.1 h.2)) = e' h := by
  have ex (v : TamePrime D.K) : ∃ A B, Summands₂.Mon C.k A ∧ Summands₂.Mon C.k' B ∧ ((uT _ D.K n).map g₀).Q v = A * B ∧
      (∀ m, A = ∏ i : Fin (C.k + 1), (.X - .C (f.comp (Fr.const _) (ν.y.δ (sh C.c i) (Sh.Tame.φ ⟨⟨v.1, m⟩, v.2⟩)) - 1)) ∧
        B = ∏ i : Fin (C.k' + 1), (.X - .C (f.comp (Fr.const _) (ν.y.δ (sh C.c' i) (Sh.Tame.φ ⟨⟨v.1, m⟩, v.2⟩)) - 1))) ∧
      ∀ m i, (HeckePoints₂.rv C.k A).coeff i = e (⟨v, m⟩, i) ∧ (HeckePoints₂.rv C.k' B).coeff i = e' (⟨v, m⟩, i) := by
    by_cases m : v.1 ∈ S.primes
    · exact ⟨_, _, HeckePoints₂.mon_prod _, HeckePoints₂.mon_prod _, ((selfNumbering_agree ov ker).roots ν.nb ⟨⟨v.1, m⟩, v.2⟩).trans (HeckePoints₂.prod_cut C _), fun _ => ⟨rfl, rfl⟩, fun h => (h m).elim⟩
    obtain ⟨A, B, a, b, c, d⟩ := HeckePoints₂.exists_factors C (e := fun i => e (⟨v, m⟩, i)) (e' := fun i => e' (⟨v, m⟩, i)) (one _) (fun i => deg (_, i))
      fun j => (HeckePoints₂.map_rev (uT _ D.K n) g₀ v j).symm.trans (mul (⟨v, m⟩, j))
    exact ⟨A, B, a, b, c, fun h => (m h).elim, fun _ => d⟩
  choose A B a b m lv off using ex
  obtain ⟨g, e₀, pr, h₁, h₂⟩ := HeckePoints₂.exists_glue (𝔱.fr n S) (ν.ok dp).2.1 ov ker a b m
  refine ⟨g, e₀, pr, fun v => ?_, comp_oo_eq_of_factorisation ov ker ω h₁ fun v => (lv ⟨v.1.1, v.2⟩ v.1.2).1, comp_oo_eq_of_factorisation ov ker ω' h₂ fun v => (lv ⟨v.1.1, v.2⟩ v.1.2).2, fun h =>
    ⟨(HeckePoints₂.map_rev _ (g.comp (C.in₁ _ _).toRingHom) _ _).trans ?_, (HeckePoints₂.map_rev _ (g.comp (C.in₂ _ _).toRingHom) _ _).trans ?_⟩⟩
  · rw [← Summands₂.Q_map, h₁.eq, HeckePoints₂.part_Q (a _)]; exact (lv ⟨v.1.1, v.2⟩ v.1.2).1
  · rw [h₁.eq, HeckePoints₂.part_Q (a _)]; exact (off _ h.1.2 _).1
  · rw [h₂.eq, HeckePoints₂.part_Q (b _)]; exact (off _ h.1.2 _).2

end ArtinAllFields.EF.RankInduction₂.Purity₃.FaceLemmas
