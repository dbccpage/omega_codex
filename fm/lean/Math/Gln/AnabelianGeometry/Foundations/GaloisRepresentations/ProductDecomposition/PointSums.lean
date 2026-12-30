import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.ProductDecomposition.ConstantExtension
import Gln.AnabelianGeometry.Foundations.TraceFormula.MomentMethod.ConjugateBounds
noncomputable section
open Classical MvPolynomial
namespace PadicSections.G.FunctionFieldLanglands.LocalSystemEquidistribution.PointSums
open HE FrobeniusElementExistence₄ RealPushforwardPurity ProductConstantExtension
variable {l : ℕ} [Fact l.Prime] {ka kb K : Type} [Field ka] [Field kb] [Field K] [Algebra ka K] [Algebra ka kb] {C : FunctionFieldLanglands.CoordinateChart K} {S : ValuationSubringSet K} {Λ : Subring (PadicAlgCl l)}
theorem pointSum_property_congr {σ : Type} {h h' : ℕ → (σ → kb) → PadicAlgCl l} (H : IsGenericallySystemCombination ka Λ h) (e : ∀ n, 1 ≤ n → ∀ z, h' n z = h n z) : IsGenericallySystemCombination ka Λ h' :=
  fun I _ => RealPushforwardPurity.congr (H I) one_ne_zero fun n hn _ _ => e n hn _
theorem fin1 [Finite ka] {n : ℕ} (hn : 1 ≤ n) : {t : kb | t ^ Nat.card ka ^ n = t}.Finite :=
  (Polynomial.finite_setOfPred_isRoot (FiniteField.X_pow_card_sub_X_ne_zero kb (Nat.one_lt_pow (n := n) (by omega) (Finite.one_lt_card (α := ka))))).subset fun t ht => by
    simpa [sub_eq_zero] using ht
theorem split {X E : Type} [AddCommMonoid E] {p : X → Prop} (hp : {t | p t}.Finite) (M : ℕ) (F : (Fin (M + 1) → X) → E) :
    ∑ᶠ (w : Fin (M + 1) → X) (_ : ∀ i, p (w i)), F w = ∑ᶠ (t : X) (_ : p t), ∑ᶠ (w : Fin M → X) (_ : ∀ i, p (w i)), F (Fin.cons t w) := by
  have e : ∀ (M : ℕ) (F : (Fin M → X) → E), ∑ᶠ (w : Fin M → X) (_ : ∀ i, p (w i)), F w = ∑ w ∈ Fintype.piFinset fun _ => hp.toFinset, F w := fun M F =>
    finsum_cond_eq_sum_of_cond_iff _ (by simp)
  rw [finsum_cond_eq_sum_of_cond_iff (t := hp.toFinset) _ (by simp)]
  simp only [e]
  rw [← Finset.sum_product']
  exact (Finset.sum_equiv (Fin.consEquiv fun _ => X) (by simp [Fin.forall_fin_succ, Fin.consEquiv]) fun _ _ => rfl).symm
theorem iter (ha : TeichmullerTraceCharacters) (hr : RPush) (hb : Base ka kb l) {p f : ℕ} [Fact p.Prime] (hq : Nat.card ka = p ^ f) (M : ℕ) : ∀ (σ : Type) [Finite σ] (ι : Type) (L : List ι)
    (ψ : ι → AddChar (WittVector p kb) (PadicAlgCl l)) (P : ι → MvPolynomial (σ ⊕ Fin M) ka), (∀ x ∈ L, ∃ j, ∀ w, ψ x ((p ^ j) • w) = 1) →
    IsGenericallySystemCombination ka Λ fun n (z : σ → kb) => ∑ᶠ (w : Fin M → kb) (_ : ∀ i, w i ^ Nat.card ka ^ n = w i),
      (L.map fun y => ψ y (∑ i ∈ Finset.range (f * n), WittVector.teichmuller p (aeval (Sum.elim z w) (P y) ^ p ^ i))).prod := by
  have := hb.1
  induction M with
  | zero =>
    intro σ _ ι L ψ P h
    refine pointSum_property_congr (ha ka kb σ l p f Λ (L.map fun y => (ψ y, rename (Sum.elim id Fin.elim0) (P y))) hb hq (by simpa using h)) fun n _ z => ?_
    have : z ∘ Sum.elim id Fin.elim0 = Sum.elim z (default : Fin 0 → kb) := by ext (u | u); rfl; exact u.elim0
    simp [finsum_unique, aeval_rename, this, Function.comp_def]
  | succ M ih =>
    intro σ _ ι L ψ P h
    refine pointSum_property_congr ((hr ka kb σ l Λ hb).1 _ (ih (Option σ) ι L ψ (fun y => rename (Sum.elim (fun u => .inl (some u)) (Fin.cases (.inl none) .inr)) (P y)) h)) fun n hn z => ?_
    rw [split (fin1 hn)]
    have : ∀ t (w : Fin M → kb), Sum.elim (fun i : Option σ => i.elim t z) w ∘ Sum.elim (fun u => .inl (some u)) (Fin.cases (.inl none) .inr) = Sum.elim z (Fin.cons t w) :=
      fun t w => by
        ext (u | u)
        · rfl
        · cases u using Fin.cases <;> rfl
    simp only [aeval_rename, this]
theorem term [Fact C.p.Prime] (ha : TeichmullerTraceCharacters) (hr : RPush) (hb : Base ka kb l) (h : IsAdmissibleCurveCoordinates C ka S) (j : HR.Qb →+* PadicAlgCl l) (j₀ : kb →ₐ[ka] Cl K) (hΛ : ∀ a, Cyc a → j a ∈ Λ)
    {σ : Type} [Finite σ] (T : Term C 1 σ) : IsGenericallySystemCombination ka Λ fun n (z : σ → kb) => j (T.val n fun u => j₀ (z u)) := by
  have := hb.1
  have := hb.2.1.isAlgClosed
  have e : ∀ n, C.p ^ (C.f * n) = Nat.card ka ^ n := fun n => by rw [h.2.1, pow_mul]
  choose! P hP using fun y (hy : y ∈ T.L) => (mem_range_map_iff_coeffs_subset (f := algebraMap ka (Cl K)) (x := y.2)).2 fun x hx => by
    obtain ⟨u, -, rfl⟩ := mem_coeffs_iff.1 hx
    exact fixed ka (by simpa [Fx, h.2.1] using (T.hL y hy).2 u)
  have H := iter (Λ := Λ) ha hr hb h.2.1 T.M σ _ T.L (fun y => j.toMonoidHom.compAddChar (y.1.compAddMonoidHom (WittVector.map j₀.toRingHom).toAddMonoidHom)) P fun y hy =>
    ((T.hL y hy).1).imp fun k hk w => by
      show j (y.1 (WittVector.map _ _)) = 1
      rw [map_nsmul, hk, map_one]
  have := isAlgebraic_rat_Qb
  refine pointSum_property_congr ((hr ka kb σ l Λ hb).2 _ _ ⟨_, hΛ _ T.ha⟩ (j T.ga) H H (by simp) ((Algebra.IsAlgebraic.isAlgebraic _).algHom j.toRatAlgHom)).2.2 fun n hn z => ?_
  rw [Term.val, map_mul, map_mul, map_pow, Nat.div_one]
  congr 1
  have hf : {w : Fin T.M → Cl K | ∀ i, Fx C n (w i)}.Finite := Set.Finite.pi' fun _ => (fin1 (ka := ka) hn).subset fun x hx => by rw [← e]; exact hx
  refine (j.toAddMonoidHom.map_finsum_mem _ hf).trans (finsum_mem_eq_of_bijOn (s := {w : Fin T.M → kb | ∀ i, w i ^ Nat.card ka ^ n = w i})
    (t := {w : Fin T.M → Cl K | ∀ i, Fx C n (w i)}) (fun w i => j₀ (w i))
    ⟨fun w hw i => by rw [Fx, e, ← map_pow, hw], fun w _ w' _ h => funext fun i => j₀.injective (congrFun h i), fun w hw => ?_⟩ fun w _ => ?_).symm
  · have hw : ∀ i, w i ^ Nat.card ka ^ n = w i := fun i => by rw [← e]; exact hw i
    choose v hv using fun i => (IsAlgClosed.splits _).mem_range_of_isRoot
      (FiniteField.X_pow_card_sub_X_ne_zero kb (Nat.one_lt_pow (n := n) (by omega) (Finite.one_lt_card (α := ka)))) (i := j₀.toRingHom) (x := w i) (by simp [hw])
    exact ⟨v, fun i => j₀.toRingHom.injective (by rw [map_pow, hv, hw]), funext hv⟩
  · show _ = j _
    rw [map_list_prod, List.map_map]
    refine congrArg _ (List.map_congr_left fun y hy => ?_)
    show j (y.1 (WittVector.map _ _)) = j _
    congr 2
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [WittVector.map_teichmuller, map_pow]
    congr 2
    conv_rhs => rw [← hP y hy, eval_map, ← aeval_def]
    refine (comp_aeval_apply _ j₀ _).trans ?_
    congr 2; ext (u | u) <;> rfl
end PadicSections.G.FunctionFieldLanglands.LocalSystemEquidistribution.PointSums
