import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedExtensions.UnipotentPartStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.Assembly.FiniteOrderExponent

noncomputable section
namespace ProPGrothendieck.MarkedExtensions₂.B
open Multiplicative ProPGrothendieck.MeasureValuedCocycles ProPGrothendieck.CuspidalExtension Filter
variable {p : ℕ} [Fact p.Prime] {O : Type} [Group O] [TopologicalSpace O]
def coordinateHom {I : Type} (l : O →ₜ* Multiplicative (I → ℤ_[p])) (i : I) : O →ₜ* Multiplicative ℤ_[p] where
  toFun x := ofAdd ((l x).toAdd i)
  map_one' := by simp
  map_mul' := by simp [ofAdd_add]
  continuous_toFun := (continuous_apply i).comp l.continuous
theorem additive_eq_sum_coord_mul_generators [Pf O] {g : ℕ} (S : CuspidalExtension.ProPSurfaceGroup p g 0 O) : ∃ ab : O →ₜ* Multiplicative (Fin g ⊕ Fin g → ℤ_[p]), Function.Surjective ab ∧ (∀ i, ab (Sum.elim S.a S.b i) = ofAdd (Pi.single i 1)) ∧
    ∀ (R : Type) [CommRing R] [TopologicalSpace R] [IsTopologicalRing R] [T2Space R] (φ : ℤ_[p] →+* R) (z : O → R), Continuous φ → Continuous z → (∀ x y, z (x * y) = z x + z y) →
      ∀ x, z x = ∑ i, φ ((ab x).toAdd i) * z (Sum.elim S.a S.b i) := by
  obtain ⟨dn, un, zp, -⟩ := surfaceGroupBasicProperties_holds
  obtain ⟨_, pp, zp⟩ := zp p
  have h (k : Fin g ⊕ Fin g) := (un p g 0 O S _ pp (fun i => ofAdd ((Pi.single (.inl i) 1 : _ → ℤ_[p]) k)) (fun i => ofAdd ((Pi.single (.inr i) 1 : _ → ℤ_[p]) k)) Fin.elim0 (by simp [CuspidalExtension.rel])).exists
  choose t ta tb using h
  let ab : O →ₜ* Multiplicative (Fin g ⊕ Fin g → ℤ_[p]) := ⟨⟨⟨fun x => ofAdd fun k => (t k x).toAdd, by simp; rfl⟩, fun x y => by simp; rfl⟩, continuous_pi fun k => (t k).continuous⟩
  have e (i) : ab (Sum.elim S.a S.b i) = ofAdd (Pi.single i 1) := by
    rcases i with i | i <;> funext k
    exacts [ta k i, (tb k).1 i]
  refine ⟨ab, fun v => ?_, e, fun R _ _ _ _ φ z c c' a => ?_⟩
  · rw [← ofAdd_toAdd v, ← Finset.univ_sum_single v.toAdd, ofAdd_sum]
    refine prod_mem (S := ab.toMonoidHom.range) fun i _ => ?_
    refine PadicInt.denseRange_natCast.induction_on (p := fun s : ℤ_[p] => ofAdd (Pi.single i s : _ → ℤ_[p]) ∈ ab.toMonoidHom.range) _ ((isCompact_range ab.continuous).isClosed.preimage (continuous_single (A := fun _ => ℤ_[p]) i)) fun n => ?_
    exact ⟨Sum.elim S.a S.b i ^ n, (map_pow ab _ n).trans (by rw [e, ← ofAdd_nsmul, ← Pi.single_smul, nsmul_one])⟩
  let f : O →* Multiplicative R := .mk' (fun x => ofAdd (z x)) a
  let f' : O →* Multiplicative R := .mk' (fun x => ofAdd (∑ i, φ ((ab x).toAdd i) * z (Sum.elim S.a S.b i))) fun x y => by simp [add_mul, Finset.sum_add_distrib, ofAdd_add]
  have k (i) : f (Sum.elim S.a S.b i) = f' (Sum.elim S.a S.b i) := by
    show z _ = ∑ k, φ ((ab _).toAdd k) * z _
    rw [e, Finset.sum_eq_single i (fun k _ n => by simp [n]) (by simp)]
    simp
  refine congrFun (Continuous.ext_on (dn p g 0 O S) c' (continuous_finsetSum _ fun i _ => (c.comp (coordinateHom ab i).continuous).mul continuous_const) (MonoidHom.eqOn_closure (f := f) (g := f') ?_))
  rintro _ ((⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨i, -⟩)
  exacts [k (.inl i), k (.inr i), i.elim0]
variable {E : Type} [Group E] [TopologicalSpace E] (W : FrobeniusGroupData₂ p E)
theorem exists_maximal_rank_killing_unipotent [Pf O] {g : ℕ} (S : CuspidalExtension.ProPSurfaceGroup p g 0 O) (κ : E →* MulAut O) (c : ∀ e, Continuous (κ e)) : ∃ (d : ℕ) (l : O →ₜ* Multiplicative (Fin d → ℤ_[p])), Function.Surjective l ∧ (∀ x, l x = 1 ↔ IsInUnipotentPart W κ x) ∧
    ∀ d₀ (f : O →ₜ* Multiplicative (Fin d₀ → ℤ_[p])) (s : ℤ_[p]), s ≠ 0 → (∀ x, IsInUnipotentPart W κ x → f x = 1) → (∀ v, ∃ x, (f x).toAdd = s • v) → d₀ ≤ d := by
  obtain ⟨ab, sj, -, h⟩ := additive_eq_sum_coord_mul_generators S
  have li {J : Type} (f : O →ₜ* Multiplicative (J → ℤ_[p])) : ∃ M : _ →ₗ[ℤ_[p]] _, ∀ x, (f x).toAdd = M (ab x).toAdd :=
    ⟨Fintype.linearCombination _ fun i => (f (Sum.elim S.a S.b i)).toAdd, fun x => funext fun k => by
      simpa [Fintype.linearCombination_apply] using h _ (.id _) (fun x => (f x).toAdd k) continuous_id (coordinateHom f k).continuous (by simp) x⟩
  choose τ hτ using fun e => li (ab.comp ⟨(κ e).toMonoidHom, c e⟩)
  let D (u : List E) : Module.End ℤ_[p] _ := (u.map fun y => τ y - 1).prod
  have e (x) (u : List E) : (ab (u.foldr (fun y z => κ y z * z⁻¹) x)).toAdd = D u (ab x).toAdd := by
    induction u with
    | nil => rfl
    | cons y u ih => simp only [D, List.foldr_cons, List.map_cons, List.prod_cons, Module.End.mul_apply] at ih ⊢; rw [← ih, LinearMap.sub_apply, ← hτ, map_mul, map_inv, sub_eq_add_neg]; rfl
  have mo {v} {U : OpenSubgroup E} {k} (a : ∀ u : List E, u.length = k → (∀ y ∈ u, y ∈ U ∧ y ∈ W.G) → D u v = 0) (u : List E) (b : k ≤ u.length) (m : ∀ y ∈ u, y ∈ U ∧ y ∈ W.G) : D u v = 0 := by
    have := a (u.drop (u.length - k)) (by simp; omega) fun y n => m y (List.mem_of_mem_drop n)
    rw [← u.take_append_drop (u.length - k)]
    simp only [D, List.map_append, List.prod_append, Module.End.mul_apply] at this ⊢
    rw [this, map_zero]
  let T : Submodule ℤ_[p] (Fin g ⊕ Fin g → ℤ_[p]) := ⟨⟨⟨{v | ∃ (U : OpenSubgroup E) (k : ℕ), ∀ u : List E, u.length = k → (∀ y ∈ u, y ∈ U ∧ y ∈ W.G) → D u v = 0},
    fun ⟨U, k, a⟩ ⟨U', k', a'⟩ => ⟨U ⊓ U', k + k', fun u n m => by
      rw [map_add, mo a u (by omega) fun y b => ⟨(m y b).1.1, (m y b).2⟩, mo a' u (by omega) fun y b => ⟨(m y b).1.2, (m y b).2⟩, add_zero]⟩⟩, ⊤, 0, fun _ _ _ => map_zero _⟩,
    fun s v ⟨U, k, a⟩ => ⟨U, k, fun u n m => by rw [map_smul, a u n m, smul_zero]⟩⟩
  have hT (x) : (ab x).toAdd ∈ T ↔ IsInUnipotentPart W κ x := exists₂_congr fun U k => forall₃_congr fun u _ _ => by
    rw [← e]
    exact ⟨fun a l => by simpa [a] using h _ (.id _) (fun x => (l x).toAdd) continuous_id l.continuous (by simp) (u.foldr (fun y z => κ y z * z⁻¹) x), fun a => funext fun k => a (coordinateHom ab k)⟩
  have : Module.IsTorsionFree ℤ_[p] (_ ⧸ T) := .of_smul_eq_zero fun s v a => or_iff_not_imp_left.2 fun n => by
    obtain ⟨v, rfl⟩ := T.mkQ_surjective v
    obtain ⟨U, k, b⟩ := (Submodule.Quotient.mk_eq_zero T).1 a
    exact (Submodule.Quotient.mk_eq_zero T).2 ⟨U, k, fun u m r => (smul_eq_zero.1 ((map_smul _ _ _).symm.trans (b u m r))).resolve_left n⟩
  let β := (Module.finBasis ℤ_[p] (_ ⧸ T)).equivFun
  let q := β.toLinearMap ∘ₗ T.mkQ
  refine ⟨_, ⟨q.toAddMonoidHom.toMultiplicative.comp ab.toMonoidHom, q.continuous_on_pi.comp ab.continuous⟩, (β.surjective.comp T.mkQ_surjective).comp sj,
    fun x => (β.map_eq_zero_iff.trans (Submodule.Quotient.mk_eq_zero T)).trans (hT x), fun d₀ f s s0 k o => ?_⟩
  obtain ⟨M, hM⟩ := li f
  let M' := T.liftQ M fun v m => by
    obtain ⟨x, rfl⟩ := sj (ofAdd v)
    exact (hM x).symm.trans (k x ((hT x).1 m))
  have := LinearMap.finrank_le_finrank_of_injective (f := (LinearMap.lsmul ℤ_[p] _ s).codRestrict (LinearMap.range M') fun v => (o v).elim fun x a => ⟨T.mkQ (ab x).toAdd, (hM x).symm.trans a⟩)
    fun v w a => smul_right_injective _ s0 (congrArg Subtype.val a)
  simpa using this.trans M'.finrank_range_le
end ProPGrothendieck.MarkedExtensions₂.B
