import Gln.Functoriality.SmallRank.PadicGroups.SphericalCriterion.ChainIndices
import Gln.Functoriality.SmallRank.TraceFormula.EigenspaceSeparation.BlockTraces
section
open NumberField IsDedekindDomain Matrix Filter Topology
open scoped Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryBaseChange.SphericalIntertwinerFunctionals
open SymplecticTransfer UnitaryLift UnitaryLift.Wh SymplecticTransfer.LB
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {v : V E} {ψ : Psi v}
abbrev Fn (n : ℕ) (v : V E) := LocalOddUnitary n v → ℂ
def IsBorelEigenfunctional (α β : FlagIndex n → ℂ) (L : Fn n v →ₗ[ℂ] ℂ) : Prop :=
  ∀ f ∈ PSa v α, ∀ b ∈ UpperTriangularSubgroup₂ n v, L (rt b f) = cw v β (nv b) * L f
theorem isBorelEigenfunctional_evalOne (α : FlagIndex n → ℂ) : IsBorelEigenfunctional (v := v) α α (LinearMap.proj 1) := fun f hf b hb => evalOne_eigenfunctional α b hb ⟨f, hf⟩
def op (S : Finset (LocalOddUnitary n v)) : Module.End ℂ (Fn n v) := ∑ c ∈ S, AutomorphicComparison.rtR _ ℂ c
theorem op_apply (S : Finset (LocalOddUnitary n v)) (f g) : op S f g = ∑ c ∈ S, f (g * c) := by
  rw [op, LinearMap.sum_apply, Finset.sum_apply]; rfl
theorem op_mem (S : Finset (LocalOddUnitary n v)) {W : Submodule ℂ (Fn n v)} (h : IsRightInvariantSpace W) {f} (hf : f ∈ W) : op S f ∈ W := by
  rw [op, LinearMap.sum_apply]; exact sum_mem fun c _ => h c f hf
variable (I : Subgroup (LocalOddUnitary n v))
def ActsByScalarOnEigenfunctionals (A : Module.End ℂ (Fn n v)) (l : (FlagIndex n → ℂ) → ℂ) : Prop :=
  (∀ α, Sym α → ∀ f ∈ PrincipalSeriesIwahoriFixed I α, A f ∈ PrincipalSeriesIwahoriFixed I α ∧ ∀ β, Sym β → ∀ L, IsBorelEigenfunctional α β L → L (A f) = l β * L f) ∧
  ∀ W : Submodule ℂ (Fn n v), IsRightInvariantSpace W → ∀ f ∈ W, A f ∈ W
variable {I}
theorem ActsByScalarOnEigenfunctionals.one : ActsByScalarOnEigenfunctionals I 1 1 := ⟨fun α _ f hf => ⟨hf, fun β _ L _ => by simp⟩, fun _ _ _ h => h⟩
theorem ActsByScalarOnEigenfunctionals.mul {A B l m} (a : ActsByScalarOnEigenfunctionals I A l) (b : ActsByScalarOnEigenfunctionals I B m) : ActsByScalarOnEigenfunctionals I (A * B) (l * m) :=
  ⟨fun α x f hf => ⟨(a.1 α x _ (b.1 α x f hf).1).1, fun β y L e => by
    rw [Module.End.mul_apply, (a.1 α x _ (b.1 α x f hf).1).2 β y L e, (b.1 α x f hf).2 β y L e, Pi.mul_apply, mul_assoc]⟩,
    fun W w f h => a.2 W w _ (b.2 W w f h)⟩
theorem ActsByScalarOnEigenfunctionals.sub {A B l m} (a : ActsByScalarOnEigenfunctionals I A l) (b : ActsByScalarOnEigenfunctionals I B m) (c : ℂ) : ActsByScalarOnEigenfunctionals I (A - c • B) (l - c • m) :=
  ⟨fun α x f hf => ⟨sub_mem (a.1 α x f hf).1 (Submodule.smul_mem _ c (b.1 α x f hf).1), fun β y L e => by
    simp [(a.1 α x f hf).2 β y L e, (b.1 α x f hf).2 β y L e, sub_mul, mul_assoc]⟩,
    fun W w f h => sub_mem (a.2 W w f h) (Submodule.smul_mem _ c (b.2 W w f h))⟩
variable (I) in
structure IwahoriHeckeData where
  S0 : Finset (LocalOddUnitary n v)
  S : FlagIndex n → Finset (LocalOddUnitary n v)
  l0 : (FlagIndex n → ℂ) → ℂ
  c : FlagIndex n → ℂ
  c0 : ∀ i, c i ≠ 0
  l00 : ∀ β, Sym β → l0 β ≠ 0
  cont : ∀ (β : ℂ → FlagIndex n → ℂ), (∀ a, ContinuousAt (fun u => β u a) 1) → Sym (β 1) → ContinuousAt (fun u => l0 (β u)) 1
  s0 : ActsByScalarOnEigenfunctionals I (op S0) l0
  s : ∀ i, ActsByScalarOnEigenfunctionals I (op (S i)) fun β => c i * β i * l0 β
def IwahoriHeckeData.A (H : IwahoriHeckeData I) (l : List (FlagIndex n × ℂ)) : Module.End ℂ (Fn n v) :=
  (l.map fun x => op (H.S x.1) - (H.c x.1 * x.2) • op H.S0).prod
theorem IwahoriHeckeData.sc (H : IwahoriHeckeData I) (l : List (FlagIndex n × ℂ)) :
    ActsByScalarOnEigenfunctionals I (H.A l) fun β => (l.map fun x => H.c x.1 * H.l0 β * (β x.1 - x.2)).prod := by
  induction l with
  | nil => exact ActsByScalarOnEigenfunctionals.one
  | cons x l ih =>
    convert ((H.s x.1).sub H.s0 (H.c x.1 * x.2)).mul ih using 1
    · rfl
    funext β; simp; left; ring
variable (v) in
def IsGenericSatakeParameter (α : FlagIndex n → ℂ) : Prop := ∀ i j, i ≠ j → α i * α j.rev ≠ 1 ∧ α i * α j.rev ≠ residueCardAbove v ∧ α i * α j.rev ≠ -residueCardAbove v / mj v 0
theorem IsGenericSatakeParameter.inj {α : FlagIndex n → ℂ} (g : IsGenericSatakeParameter v α) (h : Sym α) : Function.Injective α := fun i j e =>
  not_not.1 fun x => (g i j x).1 (e ▸ h.1 j)
theorem IsGenericSatakeParameter.comp {α : FlagIndex n → ℂ} (g : IsGenericSatakeParameter v α) {π} (hπ : CommutesWithReversal π) : IsGenericSatakeParameter v (α ∘ π) := fun i j e => by
  simpa [hπ j] using g _ _ (π.injective.ne e)
theorem m_ne (h : ¬ Split v) (o : IsUnramifiedAdditiveDatum ψ) : (mj v 0 : ℂ) ≠ 0 := left_ne_zero_of_mul (mC h o ▸ qC)
theorem IsGenericSatakeParameter.cF (h : ¬ Split v) (o : IsUnramifiedAdditiveDatum ψ) {α : FlagIndex n → ℂ} (g : IsGenericSatakeParameter v α) (s : Sym α) (i j) (e : i ≠ j) : cF v α i j ≠ 0 := by
  have q := qC (v := v); have m := m_ne h o
  unfold SphericalIntertwinerFunctionals.cF; split_ifs with c
  · obtain ⟨-, a, b⟩ := g i (mid n) fun x => e (by rw [c, x, rev_mid])
    rw [rev_mid, s.2, mul_one] at a b
    refine mul_ne_zero (fun x => a ?_) fun x => b ?_
    · field_simp at x; linear_combination -x
    · field_simp at x ⊢; linear_combination x
  · exact fun x => (g i j e).2.1 (by field_simp at x; linear_combination -x)
theorem inversionProduct_ne_zero {f : FlagIndex n → FlagIndex n → ℂ} (h : ∀ i j, i ≠ j → f i j ≠ 0) (π) : InversionProduct (ConditionalPairFactor f) π ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun x _ => by
    unfold ConditionalPairFactor; split_ifs with a b
    exacts [h _ _ a.2.ne, one_ne_zero, one_ne_zero]
variable (hI : IsIwahoriSubgroup₂ I) (h : ¬ Split v) (o : IsUnramifiedAdditiveDatum ψ)
include hI h o
theorem funcs' {α : FlagIndex n → ℂ} (hα : Sym α) (w : UnitaryWeylGroup n) : ∃ L : Fn n v →ₗ[ℂ] ℂ, IsBorelEigenfunctional α (α ∘ w.1) L ∧
    (∀ e ∈ PSa v α, (∀ k ∈ UnitaryLift.OddUnitaryIntegralPoints n v, ∀ g, e (g * k) = e g) → L e = InversionProduct (ConditionalPairFactor (cF v α)) w.1 * e 1) ∧
    ∀ φ ∈ PrincipalSeriesIwahoriFixed I α, (∀ τ, CommutesWithReversal τ → τ ≠ w0 n → φ (wp v τ) = 0) →
      L φ = if w.1 = w0 n then InversionProduct (ConditionalPairFactor (uF α)) (w0 n) * φ (wp v (w0 n)) else 0 := by
  obtain ⟨L, a, b, c⟩ := triangular_functionals hI h o hα w.2
  obtain ⟨L', e⟩ := LinearMap.exists_extend L
  have e : ∀ f : PSa v α, L' f = L f := fun f => LinearMap.congr_fun e f
  refine ⟨L', fun f hf x hx => (e (πP v α x ⟨f, hf⟩)).trans ((a x hx _).trans (by rw [← e])),
    fun f hf k => (e ⟨f, hf⟩).trans (b _ fun x hx => Subtype.ext (funext (k x hx))), fun φ x z => ?_⟩
  obtain ⟨c1, c2⟩ := c ⟨φ, x.1⟩ (fun i hi => Subtype.ext (funext (x.2 i hi))) z
  rw [show L' φ = _ from e ⟨φ, x.1⟩]
  have ww : w0 n * w0 n = 1 := Equiv.ext Fin.rev_rev
  split_ifs with y
  · rw [y, ww, wp_one, map_one] at c1; exact c1
  · refine not_not.1 fun ne => ?_
    rcases c2 1 (fun _ => rfl) (by rwa [wp_one, map_one]) with k | k
    · exact y (by rw [← one_mul w.1, ← ww, mul_assoc, ← k, mul_one])
    · rw [show TwoPowInversionCount (1 : Equiv.Perm (FlagIndex n)) = 1 from inversionProduct_one _] at k
      have := Ln_perm_pos (w0 n * w.1); omega
omit o in
theorem ev_inj (α : FlagIndex n → ℂ) : Function.Injective
    (LinearMap.pi (fun τ : UnitaryWeylGroup n => LinearMap.proj (wp v τ.1)) ∘ₗ (PrincipalSeriesIwahoriFixed I α).subtype) :=
  (injective_iff_map_eq_zero _).2 fun f z => Subtype.ext (principalSeriesIwahoriFixed_eq_zero hI h f.2 fun τ a => congrFun z ⟨τ, a⟩)
theorem gen (H : IwahoriHeckeData I) {α : FlagIndex n → ℂ} (hα : Sym α) (g : IsGenericSatakeParameter v α) {ℓ : UnitaryWeylGroup n → Fn n v →ₗ[ℂ] ℂ}
    (e : ∀ w, IsBorelEigenfunctional α (α ∘ w.1) (ℓ w)) (ne : ∀ w, ∃ f ∈ PrincipalSeriesIwahoriFixed I α, ℓ w f ≠ 0) :
    (∃ m : Module.Basis (UnitaryWeylGroup n) ℂ (PrincipalSeriesIwahoriFixed I α), (∀ w f, m.repr f w = ℓ w f) ∧
      ∀ w w' : UnitaryWeylGroup n, w' ≠ w → ∀ L, IsBorelEigenfunctional α (α ∘ w'.1) L → L (m w).1 = 0) := by
  have k : ∀ w : UnitaryWeylGroup n, ∃ m : PrincipalSeriesIwahoriFixed I α, ℓ w m.1 = 1 ∧ ∀ w' : UnitaryWeylGroup n, w' ≠ w → ∀ L, IsBorelEigenfunctional α (α ∘ w'.1) L → L m.1 = 0 := fun w => by
    have : ∀ w' : UnitaryWeylGroup n, w' ≠ w → ∃ i, w'.1 i ≠ w.1 i := fun w' x => not_forall.1 fun y => x (Subtype.ext (Equiv.ext y))
    choose! i hi using this
    obtain ⟨f, f1, f2⟩ := ne w
    obtain ⟨a, b⟩ := (H.sc ((Finset.univ.erase w).toList.map fun w' => (i w', α (w'.1 (i w'))))).1 α hα f f1
    beta_reduce at b
    have c := b _ (hα.comp w.2) _ (e w)
    have d : ℓ w (H.A _ f) ≠ 0 := c ▸ mul_ne_zero (List.prod_ne_zero (by
      simp only [List.map_map, List.mem_map, Finset.mem_toList, Finset.mem_erase, not_exists, not_and, Function.comp]
      exact fun x y => mul_ne_zero (mul_ne_zero (H.c0 _) (H.l00 _ (hα.comp w.2)))
        (sub_ne_zero.2 ((g.inj hα).ne (hi x y.1).symm)))) f2
    refine ⟨(ℓ w (H.A _ f))⁻¹ • ⟨_, a⟩, by rw [Submodule.coe_smul, map_smul]; exact inv_mul_cancel₀ d, fun w' x L y => ?_⟩
    rw [Submodule.coe_smul, map_smul, b _ (hα.comp w'.2) L y, List.prod_eq_zero (by
      simp only [List.map_map, List.mem_map, Finset.mem_toList, Finset.mem_erase, Function.comp]
      exact ⟨w', ⟨x, Finset.mem_univ _⟩, by simp⟩)]
    simp
  choose m m1 m2 using k
  have z : ∀ (c : UnitaryWeylGroup n → ℂ) w, ℓ w (∑ x, c x • m x : PrincipalSeriesIwahoriFixed I α) = c w := fun c w => by
    rw [Submodule.coe_sum, map_sum, Finset.sum_eq_single w (fun x _ y => by
      rw [Submodule.coe_smul, map_smul, m2 x w y.symm _ (e w), smul_zero]) (by simp), Submodule.coe_smul, map_smul, m1]
    simp
  have li : LinearIndependent ℂ m := Fintype.linearIndependent_iff.2 fun c x w => by rw [← z c w, x]; simp
  have fd := FiniteDimensional.of_injective _ (ev_inj hI h α)
  have : Nonempty (UnitaryWeylGroup n) := ⟨⟨1, fun _ => rfl⟩⟩
  let b := basisOfLinearIndependentOfCardEqFinrank li (li.fintype_card_le_finrank.antisymm (by
    simpa using LinearMap.finrank_le_finrank_of_injective (ev_inj hI h α)))
  have hb : ∀ w, b w = m w := fun w => by simp [b]
  refine ⟨b, fun w f => ?_, fun w => hb w ▸ m2 w⟩
  conv_rhs => rw [← b.sum_repr f]
  simp only [hb, z]
theorem gen' (H : IwahoriHeckeData I) {α : FlagIndex n → ℂ} (hα : Sym α) (g : IsGenericSatakeParameter v α) : ∃ ℓ : UnitaryWeylGroup n → Fn n v →ₗ[ℂ] ℂ,
    (∀ w, IsBorelEigenfunctional α (α ∘ w.1) (ℓ w)) ∧
    (∀ w, ∀ e ∈ PSa v α, (∀ k ∈ UnitaryLift.OddUnitaryIntegralPoints n v, ∀ g, e (g * k) = e g) → ℓ w e = InversionProduct (ConditionalPairFactor (cF v α)) w.1 * e 1) ∧
    (∀ w, ∀ φ ∈ PrincipalSeriesIwahoriFixed I α, (∀ τ, CommutesWithReversal τ → τ ≠ w0 n → φ (wp v τ) = 0) →
      ℓ w φ = if w.1 = w0 n then InversionProduct (ConditionalPairFactor (uF α)) (w0 n) * φ (wp v (w0 n)) else 0) ∧
    ∃ m : Module.Basis (UnitaryWeylGroup n) ℂ (PrincipalSeriesIwahoriFixed I α), (∀ w f, m.repr f w = ℓ w f) ∧
      ∀ w w' : UnitaryWeylGroup n, w' ≠ w → ∀ L, IsBorelEigenfunctional α (α ∘ w'.1) L → L (m w).1 = 0 := by
  choose ℓ a b c using funcs' hI h o hα
  obtain ⟨e, e1, e2, e3⟩ := ex_sph hI h hα
  exact ⟨ℓ, a, b, c, gen hI h o H hα g a fun w => ⟨e, e1, by
    rw [b w e e1.1 e3, e2, mul_one]; exact inversionProduct_ne_zero (g.cF h o hα) _⟩⟩
omit hI h o
def ga (n : ℕ) (u : ℂ) (a : FlagIndex n) : ℂ := u ^ ((n : ℤ) - (a : ℕ))
theorem sym_ga_of_ne_zero {u : ℂ} (x : u ≠ 0) : Sym (ga n u) := ⟨fun a => by
  have := a.2
  rw [ga, ga, ← zpow_add₀ x, a.val_rev, show (n : ℤ) - (a : ℕ) + (n - ((2 * n + 1 - (a + 1) : ℕ) : ℤ)) = 0 by omega, zpow_zero],
  by simp [ga, mid]⟩
theorem deformationParam_one : ga n 1 = 1 := funext fun a => one_zpow _
theorem continuousAt_deformationParam (a : FlagIndex n) : ContinuousAt (fun u => ga n u a) 1 := continuousAt_zpow₀ _ _ (.inl one_ne_zero)
theorem Sym.mul {α β : FlagIndex n → ℂ} (a : Sym α) (b : Sym β) : Sym (α * β) :=
  ⟨fun i => by rw [Pi.mul_apply, Pi.mul_apply, mul_mul_mul_comm, a.1, b.1, one_mul], by simp [a.2, b.2]⟩
theorem fin_zpow {k : ℤ} (k0 : k ≠ 0) (c : ℂ) : {u : ℂ | u ^ k = c}.Finite := by
  have a : ∀ (m : ℕ) (c : ℂ), 0 < m → {u : ℂ | u ^ m = c}.Finite := fun m c x =>
    (Polynomial.nthRoots m c).toFinset.finite_toSet.subset fun u hu => by simpa [Polynomial.mem_nthRoots x] using hu
  obtain ⟨m, rfl | rfl⟩ := k.eq_nat_or_neg
  · simpa using a m c (by omega)
  · simpa [inv_eq_iff_eq_inv] using a m c⁻¹ (by omega)
theorem ev_gen {α : FlagIndex n → ℂ} (hα : Sym α) : ∀ᶠ u in 𝓝[≠] (1 : ℂ), u ≠ 0 ∧ IsGenericSatakeParameter v (α * ga n u) := by
  refine nhdsNE_le_cofinite _ ?_
  have k : ∀ (c : ℂ) (i j : FlagIndex n), i ≠ j → ∀ᶠ u in cofinite, u ≠ 0 → (α * ga n u) i * (α * ga n u) j.rev ≠ c := fun c i j e => by
    refine (fin_zpow (k := ((j : ℕ) : ℤ) - (i : ℕ)) (by rw [Ne, Fin.ext_iff] at e; omega)
      (c / (α i * α j.rev))).eventually_cofinite_notMem.mono fun u a b d => a ?_
    have := j.2
    rw [Set.mem_setOf, eq_div_iff (mul_ne_zero (hα.ne _) (hα.ne _)), ← d, Pi.mul_apply, Pi.mul_apply, mul_mul_mul_comm, ga, ga,
      ← zpow_add₀ b, j.val_rev, mul_comm]
    congr 2; omega
  filter_upwards [eventually_cofinite_ne 0, eventually_all.2 fun i => eventually_all.2 fun j => eventually_all.2 fun e =>
    (k 1 i j e).and ((k (residueCardAbove v) i j e).and (k (-residueCardAbove v / mj v 0) i j e))] with u a b
  exact ⟨a, fun i j e => ⟨(b i j e).1 a, (b i j e).2.1 a, (b i j e).2.2 a⟩⟩
theorem lim {F G : ℂ → ℂ} (a : ContinuousAt F 1) (b : ContinuousAt G 1) (e : ∀ᶠ u in 𝓝[≠] (1 : ℂ), F u = G u) :
    F 1 = G 1 := tendsto_nhds_unique_of_eventuallyEq (a.tendsto.mono_left nhdsWithin_le_nhds)
  (b.tendsto.mono_left nhdsWithin_le_nhds) e
end UnitaryBaseChange.SphericalIntertwinerFunctionals
end
end
section
open NumberField IsDedekindDomain Matrix Filter Topology
open scoped Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryBaseChange.SphericalIntertwinerFunctionals
open SymplecticTransfer UnitaryLift UnitaryLift.Wh SymplecticTransfer.LB
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {v : V E} {ψ : Psi v} {I : Subgroup (LocalOddUnitary n v)}
def PointwiseContinuousAtOne (F : ℂ → Fn n v) : Prop := ∀ g, ContinuousAt (fun u => F u g) 1
theorem PointwiseContinuousAtOne.op {F : ℂ → Fn n v} (h : PointwiseContinuousAtOne F) (S) : PointwiseContinuousAtOne fun u => op S (F u) := fun g => by
  simp only [op_apply]; exact tendsto_finset_sum _ fun c _ => h _
theorem Ct_tw_ga (f : Fn n v) : PointwiseContinuousAtOne fun u => tw (ga n u) f := fun g => by
  refine ContinuousAt.mul (tendsto_finset_prod _ fun a _ => ?_) continuousAt_const
  split_ifs
  exacts [((continuousAt_deformationParam a).zpow₀ _ (.inl (by simp [ga]))).tendsto, tendsto_const_nhds]
theorem tw_one (f : Fn n v) : tw (ga n 1) f = f := funext fun g => by simp [tw, pw, ga]
theorem PointwiseContinuousAtOne.A (H : IwahoriHeckeData I) {F : ℂ → Fn n v} (h : PointwiseContinuousAtOne F) {ι : Type} (l : List ι) (i : ι → FlagIndex n) (y : ι → ℂ → ℂ)
    (hy : ∀ x, ContinuousAt (y x) 1) : PointwiseContinuousAtOne fun u => H.A (l.map fun x => (i x, y x u)) (F u) := by
  induction l with
  | nil => exact h
  | cons x l ih =>
    intro g
    have := (ih.op (H.S (i x)) g).sub (((continuousAt_const (y := H.c (i x))).mul (hy x)).mul (ih.op H.S0 g))
    simp only [IwahoriHeckeData.A, List.map_cons, List.prod_cons, Module.End.mul_apply, LinearMap.sub_apply, LinearMap.smul_apply,
      Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at this ⊢
    exact this
theorem continuousAt_mul_deformationParam (α : FlagIndex n → ℂ) (a) : ContinuousAt (fun u => (α * ga n u) a) 1 := continuousAt_const.mul (continuousAt_deformationParam a)
variable (hI : IsIwahoriSubgroup₂ I) (h : ¬ Split v) (o : IsUnramifiedAdditiveDatum ψ) (H : IwahoriHeckeData I)
include hI h o H
theorem exφ {α : FlagIndex n → ℂ} (hα : Sym α) (τ : UnitaryWeylGroup n) :
    ∃ φ ∈ PrincipalSeriesIwahoriFixed I α, ∀ σ : UnitaryWeylGroup n, φ (wp v σ.1) = if σ = τ then 1 else 0 := by
  obtain ⟨u, u0, g⟩ := (ev_gen (v := v) hα).exists
  obtain ⟨-, -, -, -, m, -⟩ := gen' hI h o H (hα.mul (sym_ga_of_ne_zero u0)) g
  have := FiniteDimensional.of_injective _ (ev_inj hI h (α * ga n u))
  obtain ⟨φ, e⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by
    simp [Module.finrank_eq_card_basis m])).1 (ev_inj hI h (α * ga n u)) fun σ => if σ = τ then 1 else 0
  refine ⟨tw (ga n u⁻¹) φ, ?_, fun σ => (tw_K hI h _ _ (wp_K _)).trans (congrFun e σ)⟩
  convert tw_mem hI h (sym_ga_of_ne_zero (inv_ne_zero u0)) φ.2 using 2
  funext a; simp [ga, mul_assoc, ← zpow_add₀ u0]
theorem tr_eq {α : FlagIndex n → ℂ} (hα : Sym α) (φ : UnitaryWeylGroup n → Fn n v) (h1 : ∀ τ, φ τ ∈ PrincipalSeriesIwahoriFixed I α)
    (h2 : ∀ τ σ : UnitaryWeylGroup n, φ τ (wp v σ.1) = if σ = τ then 1 else 0) (A : Module.End ℂ (Fn n v))
    (U : Module.End ℂ (PrincipalSeriesIwahoriFixed I α)) (e : ∀ f, (U f).1 = A f.1) :
    LinearMap.trace ℂ _ U = ∑ τ, A (φ τ) (wp v τ.1) := by
  let ev : PrincipalSeriesIwahoriFixed I α →ₗ[ℂ] (UnitaryWeylGroup n → ℂ) := LinearMap.pi (fun τ : UnitaryWeylGroup n => LinearMap.proj (wp v τ.1)) ∘ₗ (PrincipalSeriesIwahoriFixed I α).subtype
  have ea : ∀ f σ, ev f σ = f.1 (wp v σ.1) := fun _ _ => rfl
  have hs : Function.Surjective ev := fun c => ⟨∑ τ, c τ • ⟨φ τ, h1 τ⟩, funext fun σ => by
    simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, ea]; simp [h2]⟩
  obtain ⟨q, hq⟩ : ∃ q : PrincipalSeriesIwahoriFixed I α ≃ₗ[ℂ] (UnitaryWeylGroup n → ℂ), ∀ f σ, q f σ = f.1 (wp v σ.1) :=
    ⟨LinearEquiv.ofBijective ev ⟨ev_inj hI h α, hs⟩, ea⟩
  rw [LinearMap.trace_eq_matrix_trace ℂ (Module.Basis.ofEquivFun q), Matrix.trace]
  refine Finset.sum_congr rfl fun τ _ => ?_
  have : Module.Basis.ofEquivFun q τ = ⟨φ τ, h1 τ⟩ := q.injective (by
    funext σ
    rw [hq ⟨φ τ, h1 τ⟩, ← Module.Basis.ofEquivFun_repr_apply, Module.Basis.repr_self, Finsupp.single_apply]
    simp [h2, eq_comm])
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply, this, Module.Basis.ofEquivFun_repr_apply, hq, e]
theorem trace_all {S l} (s : ActsByScalarOnEigenfunctionals I (op S) l)
    (c : ∀ β : ℂ → FlagIndex n → ℂ, (∀ a, ContinuousAt (fun u => β u a) 1) → Sym (β 1) → ContinuousAt (fun u => l (β u)) 1)
    {α : FlagIndex n → ℂ} (hα : Sym α) (U : Module.End ℂ (PrincipalSeriesIwahoriFixed I α)) (e : ∀ f, (U f).1 = op S f.1) :
    LinearMap.trace ℂ _ U = ∑ w : UnitaryWeylGroup n, l (α ∘ w.1) := by
  choose φ h1 h2 using exφ hI h o H hα
  rw [tr_eq hI h o H hα φ h1 h2 _ U e]
  have := lim (F := fun u => ∑ τ, op S (tw (ga n u) (φ τ)) (wp v τ.1)) (G := fun u => ∑ w : UnitaryWeylGroup n, l ((α * ga n u) ∘ w.1))
    (tendsto_finset_sum _ fun τ _ => (Ct_tw_ga _).op S _)
    (tendsto_finset_sum _ fun w _ => c _ (fun a => continuousAt_mul_deformationParam α _) (by simpa [deformationParam_one] using hα.comp w.2))
    ((ev_gen (v := v) hα).mono fun u ⟨u0, g⟩ => by
      have sy := hα.mul (sym_ga_of_ne_zero u0)
      obtain ⟨ℓ, a, -, -, m, m1, m2⟩ := gen' hI h o H sy g
      let U' : Module.End ℂ (PrincipalSeriesIwahoriFixed I (α * ga n u)) := (op S).restrict fun f hf => (s.1 _ sy f hf).1
      show _ = _
      rw [← tr_eq hI h o H sy _ (fun τ => tw_mem hI h (sym_ga_of_ne_zero u0) (h1 τ))
        (fun τ σ => (tw_K hI h _ _ (wp_K _)).trans (h2 τ σ)) _ U' fun _ => rfl,
        LinearMap.trace_eq_matrix_trace ℂ m, Matrix.trace]
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [Matrix.diag_apply, LinearMap.toMatrix_apply, m1, show (U' (m w)).1 = op S (m w).1 from rfl,
        (s.1 _ sy _ (m w).2).2 _ (sy.comp w.2) _ (a w), ← m1]; simp)
  simp only [tw_one] at this
  simpa [deformationParam_one] using this
end UnitaryBaseChange.SphericalIntertwinerFunctionals
namespace UnitaryBaseChange.SphericalIntertwinerFunctionals
open SymplecticTransfer UnitaryLift UnitaryLift.Wh SymplecticTransfer.LB
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {v : V E} {ψ : Psi v} {I : Subgroup (LocalOddUnitary n v)}
variable (hI : IsIwahoriSubgroup₂ I) (h : ¬ Split v) (o : IsUnramifiedAdditiveDatum ψ) (H : IwahoriHeckeData I)
theorem comb {w : Equiv.Perm (FlagIndex n)} (hw : CommutesWithReversal w) (z : ∀ x ∈ PS' n, w x.1 ≠ x.2) : w = 1 := by
  have k : ∀ (m : ℕ) (a : FlagIndex n), (a : ℕ) = m → m < n → w a = a := fun m => by
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro a e l
      have := (w a).2; have := (w a).val_rev
      have a1 : w a ≠ mid n := fun x => by
        have := congrArg Fin.val (w.injective (x.trans hw.mid.symm)); simp only [mid] at this; omega
      have a2 : ¬ (w a : ℕ) < m := fun x => by
        have := congrArg Fin.val (w.injective (ih _ x (w a) rfl (by omega))); omega
      have a3 : ¬ ((w a).rev : ℕ) < m := fun x => by
        have y := ih _ x (w a).rev rfl (by omega)
        rw [hw, Fin.rev_inj] at y
        have := congrArg Fin.val (w.injective y); omega
      have := z (a, w a)
      simp only [PS', PP, Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def, ne_eq, not_true, a1, imp_false] at this
      ext; simp only [not_false_eq_true, and_true] at this; omega
  ext a : 1
  rcases lt_trichotomy (a : ℕ) n with l | l | l
  · exact k _ a rfl l
  · rw [show a = mid n from Fin.ext l]; exact hw.mid
  · have := k _ a.rev rfl (by have := a.val_rev; omega)
    rwa [hw, Fin.rev_inj] at this
def AA (α : FlagIndex n → ℂ) : Module.End ℂ (Fn n v) := H.A ((PS' n).toList.map fun x => (x.1, α x.2))
theorem Sc_AA_prod (α : FlagIndex n → ℂ) : ActsByScalarOnEigenfunctionals I (AA H α) fun β => ∏ x ∈ PS' n, H.c x.1 * H.l0 β * (β x.1 - α x.2) := by
  convert H.sc ((PS' n).toList.map fun x => (x.1, α x.2)) using 2
  · rfl
  rw [List.map_map, Finset.prod_map_toList]; rfl
variable {SK : Finset (LocalOddUnitary n v)} (K1 : ∀ c ∈ SK, c ∈ UnitaryLift.OddUnitaryIntegralPoints n v)
  (K2 : ∀ f : Fn n v, (∀ i ∈ I, ∀ g, f (g * i) = f g) → ∀ k ∈ UnitaryLift.OddUnitaryIntegralPoints n v, ∀ g, op SK f (g * k) = op SK f g)
include hI h o K2
theorem key {α : FlagIndex n → ℂ} (hα : Sym α) (g : IsGenericSatakeParameter v α) {φ} (p1 : φ ∈ PrincipalSeriesIwahoriFixed I (α ∘ w0 n))
    (p2 : ∀ σ : UnitaryWeylGroup n, φ (wp v σ.1) = if σ = ⟨w0 n, sy0⟩ then 1 else 0) {f} (hf : f ∈ PrincipalSeriesIwahoriFixed I α) :
    op SK (AA H α f) 1 = (∏ x ∈ PS' n, H.c x.1 * H.l0 α * α x.1) * f 1 *
      ((∏ x ∈ PS' n, cF v (α ∘ w0 n) x.1 x.2) * op SK φ 1) := by
  obtain ⟨ℓ, a, -, -, m, m1, m2⟩ := gen' hI h o H hα g
  obtain ⟨ℓ', a', b', c', m', m1', m2'⟩ := gen' hI h o H (hα.comp sy0) (g.comp sy0)
  let W0 : UnitaryWeylGroup n := ⟨w0 n, sy0⟩
  let W1 : UnitaryWeylGroup n := ⟨1, fun _ => rfl⟩
  have ww : w0 n * w0 n = 1 := Equiv.ext Fin.rev_rev
  have p3 : ∀ τ, CommutesWithReversal τ → τ ≠ w0 n → φ (wp v τ) = 0 := fun τ x y =>
    (p2 ⟨τ, x⟩).trans (if_neg fun e => y (congrArg Subtype.val e))
  let T : Fn n v →ₗ[ℂ] Fn n v := LinearMap.pi fun x => ℓ' W0 ∘ₗ AutomorphicComparison.rtR _ ℂ x
  have T1 : ∀ y x, T y x = ℓ' W0 (rt x y) := fun _ _ => rfl
  have T2 : ∀ y x, T (rt x y) = rt x (T y) := fun y x => funext fun z => by rw [T1, AutomorphicComparison.rightTranslate_rightTranslate₂]; rfl
  have T3 : ∀ y ∈ PSa v (α ∘ w0 n), T y ∈ PSa v α := fun y hy => ⟨isOpen_iff_mem_nhds.2 fun x hx => mem_of_superset
      ((hy.1.preimage (continuous_const_mul x⁻¹)).mem_nhds (by simpa using AutomorphicComparison.rt_one y)) fun z hz => by
        have e : rt (x⁻¹ * z) y = y := hz
        show rt z (T y) = _
        rw [show z = x * (x⁻¹ * z) by group, ← AutomorphicComparison.rightTranslate_rightTranslate₂, ← T2 y, e]; exact hx, fun b hb x => by
    rw [T1, ← AutomorphicComparison.rightTranslate_rightTranslate₂, a' W0 _ (principalSeries_rightInvariant₂ _ x y hy) b hb, T1]
    congr 2; funext i; simp [W0]⟩
  have Tφ : T φ ∈ PrincipalSeriesIwahoriFixed I α := ⟨T3 φ p1.1, fun i hi x => by
    rw [show T φ (x * i) = rt i (T φ) x from rfl, ← T2, show rt i φ = φ from funext (p1.2 i hi)]⟩
  have e1 : φ = ℓ' W0 φ • (m' W0).1 := by
    have := congrArg Subtype.val (m'.sum_repr ⟨φ, p1⟩)
    rw [Submodule.coe_sum, Finset.sum_eq_single W0 (fun x _ y => by
      rw [m1', c' x φ p1 p3, if_neg fun e => y (Subtype.ext e), zero_smul]; rfl) (by simp), m1'] at this
    exact this.symm
  have one : ∀ y ∈ PrincipalSeriesIwahoriFixed I α, (∀ w ≠ W1, ℓ w y = 0) → y = ℓ W1 y • (m W1).1 := fun y hy z => by
    have := congrArg Subtype.val (m.sum_repr ⟨y, hy⟩)
    rw [Submodule.coe_sum, Finset.sum_eq_single W1 (fun x _ c => by rw [m1, z x c, zero_smul]; rfl) (by simp), m1] at this
    exact this.symm
  have e2 := one _ Tφ fun w x => by
    have := m2' W0 ⟨w0 n * w.1, sy0.mul w.2⟩ (fun e => x (Subtype.ext (by simpa [W0] using congrArg Subtype.val e)))
      (ℓ w ∘ₗ T) fun y hy b hb => by
        rw [LinearMap.comp_apply, T2, a w _ (T3 y hy) b hb]
        congr 2; funext i; simp
    rw [e1, map_smul, map_smul, show ℓ w (T _) = 0 from this, smul_zero]
  obtain ⟨s1, s2⟩ := (Sc_AA_prod H α).1 α hα f hf
  beta_reduce at s2
  have e3 := one _ s1 fun w x => by
    obtain ⟨y, y1, y2⟩ : ∃ y ∈ PS' n, w.1 y.1 = y.2 := by
      by_contra! z; exact x (Subtype.ext (comb w.2 z))
    rw [s2 _ (hα.comp w.2) _ (a w), Finset.prod_eq_zero y1 (by simp [y2]), zero_mul]
  have f1 : T φ 1 = ∏ x ∈ PS' n, uF (α ∘ w0 n) x.1 x.2 := by
    rw [T1, AutomorphicComparison.rt_one, c' W0 φ p1 p3, if_pos rfl, p2 W0, if_pos rfl, mul_one, Pr_HP_w0_eq_prod]
  have f2 : op SK (T φ) 1 = (∏ x ∈ PS' n, cF v (α ∘ w0 n) x.1 x.2) * op SK φ 1 := by
    rw [← Pr_HP_w0_eq_prod, ← b' W0 _ (op_mem SK (principalSeries_rightInvariant₂ _) p1.1) (K2 φ p1.2), op_apply, op, LinearMap.sum_apply, map_sum]
    simp only [one_mul]; rfl
  have f3 : AA H α f 1 = _ := s2 α hα _ (isBorelEigenfunctional_evalOne α)
  have f4 : T φ 1 * op SK (AA H α f) 1 = AA H α f 1 * op SK (T φ) 1 := by
    rw [e2, e3]; simp only [map_smul, Pi.smul_apply, smul_eq_mul]; ring
  have f5 : (∏ x ∈ PS' n, uF (α ∘ w0 n) x.1 x.2) ≠ 0 := Finset.prod_ne_zero_iff.2 fun x hx =>
    sub_ne_zero.2 (g.comp sy0 _ _ (Finset.mem_filter.1 hx).2.1.ne).1.symm
  refine mul_left_cancel₀ f5 ?_
  rw [← f2, ← f1, f4, f3, f1, ← mul_assoc, ← mul_assoc, ← Finset.prod_mul_distrib]
  congr 2
  refine Finset.prod_congr rfl fun x _ => ?_
  simp only [uF, Function.comp, Fin.revPerm_apply, Fin.rev_rev]
  linear_combination H.c x.1 * H.l0 α * α x.2 * hα.1 x.1
include K1 in
theorem sph {α : FlagIndex n → ℂ} (hα : Sym α) (N : Antitone fun i => ‖α i‖) (K3 : ∀ k ∈ UnitaryLift.OddUnitaryIntegralPoints n v, ∃ c ∈ SK, ∃ i ∈ I, c = k * i)
    {f} (hf : f ∈ PrincipalSeriesIwahoriFixed I α) (f1 : f 1 ≠ 0) : op SK (AA H α f) 1 ≠ 0 := by
  obtain ⟨φ, p1, p2⟩ := exφ hI h o H (hα.comp sy0) ⟨w0 n, sy0⟩
  have := lim (F := fun u => op SK (AA H (α * ga n u) (tw (ga n u) f)) 1)
    (G := fun u => (∏ x ∈ PS' n, H.c x.1 * H.l0 (α * ga n u) * (α * ga n u) x.1) * f 1 *
      ((∏ x ∈ PS' n, cF v ((α * ga n u) ∘ w0 n) x.1 x.2) * op SK φ 1))
    (((Ct_tw_ga f).A H _ _ _ fun x : FlagIndex n × FlagIndex n => continuousAt_mul_deformationParam α x.2).op SK 1)
    (((ContinuousAt.mul (tendsto_finset_prod _ fun x _ => ((continuousAt_const.mul (H.cont _ (continuousAt_mul_deformationParam α)
      (by simpa [deformationParam_one] using hα))).mul (continuousAt_mul_deformationParam α _)).tendsto) continuousAt_const)).mul
      (ContinuousAt.mul (tendsto_finset_prod _ fun x _ => ContinuousAt.tendsto (by
        have := continuousAt_mul_deformationParam α
        simp only [cF, Function.comp]; split_ifs <;> fun_prop)) continuousAt_const))
    ((ev_gen (v := v) hα).mono fun u ⟨u0, g⟩ => by
      have sy := (sym_ga_of_ne_zero (n := n) u0).comp sy0
      have := key hI h o H K2 (hα.mul (sym_ga_of_ne_zero u0)) g (tw_mem hI h sy p1)
        (fun σ => (tw_K hI h _ _ (wp_K _)).trans (p2 σ)) (tw_mem hI h (sym_ga_of_ne_zero u0) hf)
      rw [tw_K hI h _ _ (one_mem _), op_apply SK (tw _ φ), Finset.sum_congr rfl fun c hc =>
        tw_K hI h _ _ (mul_mem (one_mem _) (K1 c hc)), ← op_apply] at this
      exact this)
  simp only [tw_one] at this
  simp only [deformationParam_one, mul_one] at this
  rw [this]
  refine mul_ne_zero (mul_ne_zero (Finset.prod_ne_zero_iff.2 fun x _ => mul_ne_zero (mul_ne_zero (H.c0 _)
    (H.l00 _ hα)) (hα.ne _)) f1) (mul_ne_zero (Finset.prod_ne_zero_iff.2 fun x hx => ?_) ?_)
  · have l := (Finset.mem_filter.1 hx).2.1
    have q := one_lt_placeResidueCard v
    have k : ∀ z : ℂ, ‖z‖ < residueCardAbove v → 1 - z / residueCardAbove v ≠ 0 := fun z y e => by
      rw [sub_eq_zero, eq_div_iff qC, one_mul] at e
      rw [← e, Complex.norm_real, Real.norm_of_nonneg (residueCardAbove_pos₂ v).le] at y; exact y.false
    have k1 : ∀ a b, a ≤ b → ‖α a.rev * α b‖ ≤ 1 := fun a b e => by
      rw [← norm_one (α := ℂ), ← hα.1 a, norm_mul, norm_mul, mul_comm]
      exact mul_le_mul_of_nonneg_right (N e) (norm_nonneg _)
    simp only [cF, Function.comp, Fin.revPerm_apply, Fin.rev_rev]
    split_ifs with c
    · have y := k1 x.1 (mid n) (by
        have := x.1.val_rev; rw [c, Fin.lt_def] at l; rw [Fin.le_def]; simp only [mid]; omega)
      rw [hα.2, mul_one] at y
      refine mul_ne_zero (k _ (y.trans_lt q)) ?_
      rw [← sub_neg_eq_add, ← neg_div]
      refine k _ ?_
      have m : (mj v 0 : ℝ) * mj v 0 = residueCardAbove v := by rw [← cast_QN_eq_qE, ← mj_mul_self_eq_QN h o 0]; simp
      rw [norm_neg, norm_mul, Complex.norm_natCast]
      have m0 := Nat.cast_nonneg (α := ℝ) (mj v 0)
      have m1 : (1 : ℝ) < mj v 0 := by nlinarith
      exact (mul_le_of_le_one_right m0 y).trans_lt (by nlinarith)
    · exact k _ ((k1 _ _ l.le).trans_lt q)
  · have z : ∀ c ∈ SK, φ (1 * c) = 0 ∨ φ (1 * c) = 1 := fun c hc => by
      obtain ⟨b, a, π, x, i, d, e⟩ := bruhat_iwahori_decomposition h hI c
      have : b ∈ UnitaryLift.OddUnitaryIntegralPoints n v := by
        simpa [e, mul_assoc] using mul_mem (K1 c hc) (inv_mem (mul_mem (wp_K (v := v) π) ((hI i).1 d).1))
      rw [one_mul, e, p1.2 i d, p1.1.2 b a, nv_eq_zero_of_mem_KG h a this, cw_zero_eq_one, one_mul, p2 ⟨π, x⟩]
      split_ifs <;> simp
    obtain ⟨c, c1, i, i1, e⟩ := K3 _ (wp_K (w0 n))
    rw [op_apply, Finset.sum_congr rfl (g := fun c => if φ (1 * c) = 1 then 1 else 0) fun c hc => by
      rcases z c hc with e | e <;> simp [-one_mul, e], Finset.sum_boole, Nat.cast_ne_zero, Finset.card_ne_zero]
    exact ⟨c, Finset.mem_filter.2 ⟨c1, by rw [one_mul, e, p1.2 i i1, p2 ⟨w0 n, sy0⟩, if_pos rfl]⟩⟩
end UnitaryBaseChange.SphericalIntertwinerFunctionals
end
end
