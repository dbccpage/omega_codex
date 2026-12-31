import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.FaceLemmas.KunnethCases
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.FaceLemmas.FactorLetters
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.FaceLemmas.BoundaryValues
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.FaceLemmas.HeckeFactorisation
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.FaceLemmas.MeasureProduct
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.ThetaPoles
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.RootNumbering
noncomputable section
namespace ArtinAllFields.EF.RankInduction₂.Purity₃
open CategoryTheory IsLocalRing Gal Filter
open Pat (OO ultraLimitHom StageIndex₂)
variable {p : ℕ} [Fact p.Prime] {W : Type} [CommRing W] [IsScal p W] [Algebra ℤ_[p] W] {D : Setting p} {A : D.Cls} {n b : ℕ} {S T : D.K.Lev} {𝔱 : ComplexChoices W D}
  {𝔶 𝔰 𝔭 𝔮 : Ideal (𝒰 (OO W) D.K n)} {C : Cut n} [Algebra (ArtinSoluble.L.Op.Witt p) W] {𝔷 : ZetaOperatorFamily 𝔱} {u : 𝔷.Units n S} {r : Bool}

namespace FaceLemmas.FactorLetters
open ProductConstituents
open TensorProduct (dualDistrib)
variable {V V' : Type} [AddCommGroup V] [AddCommGroup V']

theorem IsCoh.isIn {k : Type} [Field k] [IsAlgClosed k] [CharZero k] [Module k V] {𝔞 : LevelAlphabet 𝔱 S} {τ : (𝔱.fr n S).Tower 𝔱.𝔫} {x} {σ : _ → Module.End k V} (h : IsCoh 𝔞 τ x σ)
    (Q : ProductConstituents.Con (FreeAlgebra.lift k σ)) {g : _ →+* k} (ov : x = g.comp (𝔱.fr n S).ι) (sc : ∀ h : HIx S, Q.r (σ (.inr h)) = g ((uT _ _ n).rev h.1.1 h.2) • 1) :
    𝔞.OccursInTower τ ⟨k, Fin (Q.m + 1) → k, g, fun l => Q.r (σ (.inl l))⟩ ∧ ∃ j, (𝔱.fr n S).Occurs τ g j := by
  have := h.fin
  obtain ⟨j, e, he⟩ := h.equiv g ov
  refine ⟨⟨top_unique (Q.simple.ge.trans (Algebra.adjoin_le (Set.range_subset_iff.2 ?_))), j, IsSubquotient₂.pull (σ' := σ) ?_ e.toLinearMap e.surjective he⟩, j, ?_⟩
  · rintro (l | v)
    · exact Algebra.subset_adjoin ⟨l, rfl⟩
    · rw [sc]; exact Subalgebra.smul_mem _ (one_mem _) _
  · exact (congrArg (IsSubquotient₂ σ) (funext (Sum.rec (fun _ => rfl) sc))).mp Q.isSubquotient_quotient
  obtain ⟨N, π, t, H⟩ := Q.isSubquotient_quotient
  obtain ⟨x, n, z⟩ := IsSubquotient₂.eigen (σ := fun h => σ (.inr h)) (e := fun h => g ((uT _ _ n).rev h.1.1 h.2)) ⟨N, π, t, fun v => by simpa only [sc] using H (.inr v)⟩ fun _ _ => h.comm _ _
  obtain ⟨x, rfl⟩ := e.surjective x
  exact ⟨x, e.map_ne_zero_iff.1 n, fun v m i => e.injective ((he (.inr (⟨v, m⟩, i)) x).trans ((z _).trans (e.map_smul ..).symm))⟩

set_option maxHeartbeats 1600000 in
theorem conclude (dp : S.IsDeep) {ν : NumberedSplittingAlgebra (𝔱.fr n S)} {M : GeometricPointModule (𝕋 (OO W) D.K n) (𝔷.zetaAlphabet r S).L} {f : OO ν.Λ →+* M.k} (ov : f.comp ν.oo = M.g.comp (𝔱.fr n S).ι) (si : M.Simple)
    (ker : rel₀ _ n S ≤ RingHom.ker M.g) (C : Cut n) {c a w c' a' w'} (ω : NumberedSubdatum ν c a w) (ω' : NumberedSubdatum ν c' a' w') [Module M.k V] [Module M.k V'] (t : Test) {t₁ t₂ : Test} {σ : _ → Module.End M.k V}
    {σ' : _ → Module.End M.k V'} (h : IsCoh (𝔷.zetaAlphabet r S) (t₁.tower a b S 𝔱) (f.comp ω.oo) σ) (h' : IsCoh (𝔷.zetaAlphabet r S) (t₂.tower a' b S 𝔱) (f.comp ω'.oo) σ')
    (P : Pair u (f.comp ν.oo) (M.full S) σ σ')
    (eq : C.c = c ∧ C.k = a ∧ true = w ∧ t = t₁ ∧ C.c' = c' ∧ C.k' = a' ∧ false = w' ∧ .ord = t₂) : ∃ g : C.𝕋₃ (OO W) D.K →+* M.k, g.comp (C.in₀ _ _).toRingHom = M.g ∧
    C.prod ⊥ (.span {(uT _ _ _).w}) ≤ RingHom.ker g ∧ ν.Splits C f g ∧ (∃ j, (𝔱.fr C.k' S).Occurs ((𝔱.fr _ S).ord 𝔱.𝔫) (g.comp (C.in₂ _ _).toRingHom) j) ∧
    ∀ θ, (𝔷.zetaAlphabet r S).Only (g.comp (C.in₂ _ _).toRingHom) θ → ∃ (m : ℕ) (ρ₁ ρ : (𝔷.zetaAlphabet r S).L → Module.End M.k (Fin (m + 1) → M.k)),
      (𝔷.zetaAlphabet r S).OccursInTower (t.tower C.k b S 𝔱) ⟨M.k, Fin (m + 1) → M.k, g.comp (C.in₁ _ _).toRingHom, ρ₁⟩ ∧ ZetaOperatorFamily.IsProd u g ρ₁ θ ρ ∧ IsSubquotient₂ ρ M.ρ := by
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := eq
  rw [Test.tower] at h'
  have := h.fin
  have := h'.fin
  obtain ⟨z, o, hk, tm⟩ := P
  obtain ⟨Q, Q', o⟩ := o.exists_con (FreeAlgebra.lift M.k σ) (FreeAlgebra.lift M.k σ') fun l ℓ ℓ' v => by
    replace v : (∀ l, ℓ (σ l) = 0) ∨ ∀ l, ℓ' (σ' l) = 0 := by refine v.imp ?_ ?_ <;> exact fun v l => by simpa only [FreeAlgebra.lift_ι_apply] using v (FreeAlgebra.ι _ l)
    have t := tm ℓ ℓ'
    obtain l | l := l
    · obtain v | v := v <;> simp only [v] at t
      exacts [congrFun (Times'.eq_zero dp t) l, congrFun (Times'.eq_zero dp (times_symm t)) l]
    · obtain v | v := v <;> simp [hk, v]
  choose e he using fun v => Q.scalar (.inr v) (h.comm v)
  choose e' he' using fun v => Q'.scalar (.inr v) (h'.comm v)
  have ev {m} {X : Module.End M.k (Fin (m + 1) → M.k)} {c : M.k} (h : X = c • 1) : c = X 1 0 := by simp [h]
  obtain ⟨g, g₀, pr, sp, o₁, o₂, val⟩ := FaceLemmas.exists_point dp ω ω' ov ker (e := e) (e' := e')
    (fun v => by rw [ev (he _), ev (he' _), h.one, h'.one, Q.r_one, Q'.r_one]; exact ⟨rfl, rfl⟩)
    (fun v => ⟨fun l => by simp [ev (he v), h.big v l], fun l => by simp [ev (he' v), h'.big v l]⟩) fun v => o.scalar (.inr v) rfl (by
      simp only [hk, map_sum, TensorProduct.map_tmul, he, he', TensorProduct.smul_tmul_smul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_smul]; rfl)
  obtain ⟨i, j, oc⟩ := h.isIn Q o₁ fun v => by rw [he, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, (val v).1]
  obtain ⟨i', j', oc'⟩ := h'.isIn Q' o₂ fun v => by rw [he', RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, (val v).2]
  refine ⟨g, g₀, pr, sp, ⟨j', oc'⟩, fun θ only => ?_⟩
  have hθ : ∀ l, Q'.r (σ' (.inl l)) = θ l • 1 := only ⟨M.k, Fin (Q'.m + 1) → M.k, _, _⟩ (.id _) (RingHom.id_comp _).symm i'
  obtain ⟨ε, hε⟩ : ∃ ε : Module.Dual M.k (Module.End M.k V'), ∀ X, Q'.r X = ε X • 1 := ⟨.proj 0 ∘ₗ LinearMap.applyₗ (1 : Fin (Q'.m + 1) → M.k) ∘ₗ Q'.r, fun X => by
    obtain ⟨c, hc⟩ := Algebra.mem_bot.1 (Algebra.adjoin_le (Set.range_subset_iff.2 (Sum.rec (fun l => ⟨θ l, (hθ l).symm⟩) fun v => ⟨e' v, (he' v).symm⟩))
      (Q'.simple.ge (Algebra.mem_top (x := Q'.r X))))
    simp [← hc, Algebra.algebraMap_eq_smul_one]⟩
  obtain ⟨P, hP⟩ : ∃ P : TensorProduct M.k (Module.End M.k V) (Module.End M.k V') →ₗ[M.k] _, ∀ x y, P (x ⊗ₜ y) = ε y • Q.r x :=
    ⟨(TensorProduct.rid _ _).toLinearMap ∘ₗ TensorProduct.map Q.r ε, fun _ _ => rfl⟩
  refine ⟨Q.m, _, fun l => P (z (.inl l)), i, fun ℓ => Times'.times dp ?_ (by rwa [g₀]) pr oc oc', ?_⟩
  · have t := tm (ℓ ∘ₗ Q.r) ε
    rwa [show dualDistrib M.k _ _ ((ℓ ∘ₗ Q.r) ⊗ₜ ε) = ℓ ∘ₗ P from TensorProduct.ext' (by simp [hP, mul_comm]),
      show (fun l => ε (σ' (.inl l))) = θ from funext fun l => (ev (hε _)).trans (ev (hθ l)).symm, ov, ← g₀] at t
  rw [show TensorProduct.map Q.r Q'.r = (Algebra.TensorProduct.includeLeft (S := M.k)).toLinearMap ∘ₗ P from TensorProduct.ext' (by simp [hP, hε])] at o
  obtain ⟨N, π, t, H⟩ := (IsConstituentOf.of_map (z := fun l => P (z l)) Algebra.TensorProduct.includeLeft o).isSubquotient_of_constituent
    (top_unique (si.ge.trans (Algebra.adjoin_mono (Set.range_subset_iff.2 fun l => ⟨.inl l, rfl⟩))))
  exact ⟨N, π, t, fun l => H (.inl l)⟩

theorem hasFace (dp : S.IsDeep) {a a' : ℕ} {C : Cut (a + 1 + a')} {u : 𝔷.Units (a + 1 + a') S} {s} (ha : C.edge = a) (ha' : (bif C.first then C.k' else C.k) = a')
    (H : ∀ (t : Test) (k : Type) [Field k] [CharZero k] (g : 𝕋 (OO W) D.K _ →+* k),
      t.ideal W (a + 1 + a') ((bif C.first then 0 else a + 1) + b) S ≤ RingHom.ker g →
      ∀ (ν : NumberedSplittingAlgebra (𝔱.fr (a + 1 + a') S)) (f : OO ν.Λ →+* k) (ω : NumberedSubdatum ν 0 a C.first) (ω' : NumberedSubdatum ν (a + 1) a' (!C.first)) {Y op 𝒵 Y' op' 𝒵'},
      ω.IsFac f b (bif C.first then t else .ord) Y op 𝒵 → ω'.IsFac f b (bif C.first then .ord else t) Y' op' 𝒵' →
      ∃ υ : StageUnits 𝔷 (a + 1 + a') S, υ.Near u (g.comp (𝔱.fr _ S).ι) ∧ ∀ l : 𝔷.Kind × MC.ThetaCoefficientIndex D.K, 𝔷.X l.1 ⊔ S ≤ l.2.S → ∀ᶠ i : StageIndex₂ in Pat.StageUltrafilter₃,
        Sh.Oper.HasBdLoc (n := a + 1) (n' := a' + 1) s (𝒵 i) (𝒵' i) (𝔱.𝔫.push S (fun i => (ν.st i.1).toRingHom) (𝔷.op (a + 1 + a') S l) i)
          (atTop.map (υ.ser ω ω' l i))) : ZetaOperatorFamily.HasFace u C b s := fun r ν t M f fit on si ker => by
  have hc : C.c = bif C.first then 0 else a + 1 := by clear * - ha; obtain ⟨k, k', _ | _, e⟩ := C; exacts [congrArg (· + 1) ha, rfl]
  obtain ⟨ω⟩ := nonempty_numberedSubdatum ν C.first dp (c := 0) (a := a) (by omega)
  obtain ⟨ω'⟩ := nonempty_numberedSubdatum ν (!C.first) dp (c := a + 1) (a := a') le_rfl
  have un := mul_ne_zero (NeZero.ne (p : M.k)) on.disc
  have F : OnFaceBlocks f (C.edge + 1) (a + 1 + a' - C.edge) (C.c + b) t s (fun l => 𝔱.𝔫.push S (fun i => (ν.st i.1).toRingHom) ((𝔷.zetaAlphabet r S).ops _ l)) (M.full S) := ⟨on.ord, on.blk⟩
  rw [hc, ha, show a + 1 + a' - a = a' + 1 by omega] at F
  obtain ⟨Y, op, 𝒵, Y', op', 𝒵', h, h', I⟩ := F.inProd dp ω ω' un (fit.imp_right fun l => l.trans (by clear * - ha ha'; obtain ⟨k, k', _ | _, e⟩ := C; exacts [ha'.le, ha.le]))
  obtain ⟨υ, near, bd⟩ := H t M.k M.g (hc ▸ ker) ν f ω ω' h h'
  have ov := on.ov
  obtain ⟨j, j', P⟩ := pair dp h h' un (ov ▸ near) bd I
  have c := isCoh dp h un (𝔷.zetaAlphabet r S) j
  have c' := isCoh dp h' un (𝔷.zetaAlphabet r S) j'
  have k₀ : rel₀ _ _ S ≤ RingHom.ker M.g := le_trans (by cases t <;> simp [Test.ideal, fixed, sup_assoc]) ker
  obtain e | e := C.first.eq_false_or_eq_true
  · have R := conclude dp ov si k₀ C ω ω' t c c' P (by clear * - e ha ha'; simp_all [Cut.c, Cut.c', Cut.edge])
    exact R
  · have R := conclude dp ov si k₀ C ω' ω t c' c P.symm (by clear * - e ha ha'; simp_all [Cut.c, Cut.c', Cut.edge])
    exact R

end FaceLemmas.FactorLetters

open FaceLemmas FaceLemmas.FactorLetters in
variable (𝔷 C) in
theorem ZetaOperatorFamily.exists_face (dp : S.IsDeep) (hS : S.Large) (b) : ∃ u : Bool → 𝔷.Units n S, (∀ κ, ∃ c : ℤ_[p], (u true κ).1 = algebraMap (OO (𝔱.fr n S).Λ) _ (ultraLimitHom _ fun _ => algebraMap ℤ_[p] _ c) * (u false κ).1) ∧
    ∀ s, ZetaOperatorFamily.KatzConst (u s) ∧ ZetaOperatorFamily.HasFace (u s) C b s := by
  obtain ⟨a, a', ha, ha', rfl⟩ : ∃ a a', C.edge = a ∧ (bif C.first then C.k' else C.k) = a' ∧ a + 1 + a' = n :=
    ⟨_, _, rfl, rfl, by obtain ⟨k, k', _ | _, e⟩ := C <;> simp [Cut.edge] <;> omega⟩
  obtain ⟨u, sg, H⟩ := FaceLemmas.exists_units 𝔷 dp hS a a' b C.first
  exact ⟨u, sg, fun s => ⟨(H s).1, hasFace dp ha ha' (H s).2⟩⟩

end ArtinAllFields.EF.RankInduction₂.Purity₃
