import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.Centralizers.RelatorMultiplier

noncomputable section
namespace ProPGrothendieck.SO.C
open Filter Topology FreeAbelianGroup Module LinearMap ProPGrothendieck.IR ProPGrothendieck.IR.J2
variable {p : ℕ} [Fact p.Prime] {Γ κ : Type} [Group Γ] (O : Subgroup Γ) [O.Normal]
variable (p) in
def rmR : Γ →* End ℂ_[p] (Γ ⧸ O → ℂ_[p]) := ⟨⟨fun s => funLeft _ _ (· * (s : Γ ⧸ O)), LinearMap.ext fun f => _root_.funext fun y => congrArg f (mul_one y)⟩, fun s t => LinearMap.ext fun f => _root_.funext fun y => congrArg f (mul_assoc y s t).symm⟩
variable [TopologicalSpace Γ]
variable (p) in
def rmB : Submodule ℂ_[p] (Γ → ℂ_[p]) where
  carrier := {β | Continuous β ∧ ∀ o ∈ O, ∀ y, β (o * y) = β o - β 1 + β y}
  add_mem' a b := ⟨a.1.add b.1, fun o m y => by simp only [Pi.add_apply, a.2 o m y, b.2 o m y]; ring⟩
  zero_mem' := ⟨continuous_const, by simp⟩
  smul_mem' c _ a := ⟨continuous_const.mul a.1, fun o m y => by simp only [Pi.smul_apply, smul_eq_mul, a.2 o m y]; ring⟩
variable {O}
def rmE (y : Γ) : rmB p O →ₗ[ℂ_[p]] ℂ_[p] := ⟨⟨fun β => β.1 y, fun _ _ => rfl⟩, fun _ _ => rfl⟩
def rmC (β : rmB p O) (s : Γ) (y : Γ ⧸ O) : ℂ_[p] := β.1 (y.out * s) - β.1 y.out
theorem exists_mem_out_eq_mul (y : Γ) : ∃ o ∈ O, (y : Γ ⧸ O).out = o * y := (QuotientGroup.mk_out_eq_mul O y).elim fun n e => ⟨y * n * y⁻¹, ‹O.Normal›.conj_mem _ n.2 y, by simp [e]⟩
theorem rmC_eq_translate_sub (β : rmB p O) (s y : Γ) : rmC β s y = β.1 (y * s) - β.1 y := by
  obtain ⟨o, m, e⟩ := exists_mem_out_eq_mul (O := O) y
  rw [rmC, e, mul_assoc, β.2.2 o m, β.2.2 o m y]; ring
theorem tmC_rmC (β : rmB p O) : isTwistedCocycle (rmR p O) (rmC β) := fun s t => _root_.funext (QuotientGroup.mk_surjective.forall.2 fun y => by
  show rmC β (s * t) y = rmC β s y + rmC β t (y * s : Γ)
  rw [rmC_eq_translate_sub, rmC_eq_translate_sub, rmC_eq_translate_sub, mul_assoc]; ring)
omit [TopologicalSpace Γ] in
theorem translation_mul_of_mem (y n) (k : n ∈ O) : rmR p O (y * n) = rmR p O y := congrArg (fun s : Γ ⧸ O => funLeft ℂ_[p] ℂ_[p] (· * s)) (QuotientGroup.mk_mul_of_mem y k)
variable {h : ℕ} {π : FreeGroup (Fin h ⊕ Fin h) →* Γ} {U : Filter κ}
omit [TopologicalSpace Γ] in
theorem tmW_lift_translation {a : κ → FreeAbelianGroup (FreeGroup (Fin h ⊕ Fin h))} {t} (k : ∀ f : Γ → ℂ_[p], (∀ y, ∀ n ∈ O, f (y * n) = f y) → Tendsto (fun z => lift (f ∘ π) (a z)) U (𝓝 (rmS p f t))) :
    tmW p U (fun z => lift ((rmR p O).comp π) (a z)) (rmS p (rmR p O) t) := fun L => by
  simp only [map_freeAbelianGroup_lift, map_rmS]
  exact k (L ∘ rmR p O) fun y n j => congrArg L (translation_mul_of_mem y n j)
variable [IsTopologicalGroup Γ] {v : Γ →* Γ} (cv : Continuous v) (vO : ∀ y, v y ∈ O ↔ y ∈ O) (x₀ : Γ)
omit [TopologicalSpace Γ] [IsTopologicalGroup Γ] in
def rmT (y : Γ ⧸ O) : Γ ⧸ O := (x₀ : Γ ⧸ O) * QuotientGroup.map O O v (fun y => (vO y).2) y
omit [IsTopologicalGroup Γ] in
include vO in
theorem rmB_twisted_apply_mul (β : rmB p O) (y) (k : y ∈ O) (z) : β.1 (x₀ * v (y * z)) = β.1 (x₀ * v y * x₀⁻¹) - β.1 1 + β.1 (x₀ * v z) := by
  rw [← β.2.2 _ (‹O.Normal›.conj_mem _ ((vO y).2 k) _), map_mul]; congr 1; group
variable (p) in
def rmA : End ℂ_[p] (rmB p O) := (funLeft ℂ_[p] ℂ_[p] fun y => x₀ * v y).restrict fun β k => ⟨k.1.comp (continuous_const.mul cv), fun y j z => by
  have := rmB_twisted_apply_mul vO x₀ ⟨β, k⟩ y j 1
  rw [mul_one] at this
  exact (rmB_twisted_apply_mul vO x₀ ⟨β, k⟩ y j z).trans (congrArg (· + _) (eq_sub_of_add_eq this.symm))⟩
variable (o : IsOpen (O : Set Γ))
include o
theorem continuous_comp_translation {X : Type} [TopologicalSpace X] (L : _ → X) : Continuous (L ∘ rmR p O) :=
  have := QuotientGroup.discreteTopology o
  (continuous_of_discreteTopology (f := fun s : Γ ⧸ O => L (funLeft ℂ_[p] ℂ_[p] (· * s)))).comp QuotientGroup.continuous_mk
theorem trace_rmA_eq_trace_add_sum [Fintype (Γ ⧸ O)] {ι : Type} [Fintype ι] [DecidableEq ι] {l : ι → Γ → ℂ_[p]} {x : ι → Γ} (l1 : ∀ a, Continuous (l a) ∧ (∀ y ∈ O, ∀ z ∈ O, l a (y * z) = l a y + l a z) ∧ x a ∈ O ∧ ∀ b, l a (x b) = if a = b then 1 else 0)
    (l2 : ∀ f : Γ → ℂ_[p], Continuous f → (∀ y ∈ O, ∀ z ∈ O, f (y * z) = f y + f z) → ∀ y ∈ O, f y = ∑ a, l a y * f (x a)) : Module.Finite ℂ_[p] (rmB p O) ∧ Fintype.card ι + Fintype.card (Γ ⧸ O) = finrank ℂ_[p] (rmB p O) ∧
    trace ℂ_[p] _ (rmA p cv vO x₀) = trace ℂ_[p] _ (funLeft ℂ_[p] ℂ_[p] (rmT vO x₀)) + ∑ a, l a (x₀ * v (x a) * x₀⁻¹) := by
  have := QuotientGroup.discreteTopology o
  let i : (Γ ⧸ O → ℂ_[p]) →ₗ[ℂ_[p]] rmB p O := (funLeft ℂ_[p] ℂ_[p] QuotientGroup.mk).codRestrict _ fun f => ⟨(continuous_of_discreteTopology (f := f)).comp QuotientGroup.continuous_mk, fun y k z => by
    simp [funLeft_apply, (QuotientGroup.eq_one_iff y).2 k]⟩
  let q : rmB p O →ₗ[ℂ_[p]] ι → ℂ_[p] := pi fun a => rmE (x a) - rmE 1
  have sp (β : rmB p O) : ∀ y ∈ O, β.1 y - β.1 1 = ∑ a, l a y * q β a := l2 (fun y => β.1 y - β.1 1) (β.2.1.sub continuous_const) fun y j z _ => by rw [β.2.2 y j]; ring
  have qs : Function.Surjective q := fun ξ => by
    have t (y : Γ) : y * (y : Γ ⧸ O).out⁻¹ ∈ O := (exists_mem_out_eq_mul (O := O) y).elim fun _ e => by simpa [e.2] using e.1
    have u a : (fun y : Γ => l a (y * (y : Γ ⧸ O).out⁻¹)) ∈ rmB p O ∧ ∀ y ∈ O, l a (y * (y : Γ ⧸ O).out⁻¹) - l a (1 * ((1 : Γ) : Γ ⧸ O).out⁻¹) = l a y := by
      have k y (j : y ∈ O) z : l a (y * z * ((y * z : Γ) : Γ ⧸ O).out⁻¹) = l a y + l a (z * (z : Γ ⧸ O).out⁻¹) := by rw [QuotientGroup.mk_mul, (QuotientGroup.eq_one_iff y).2 j, one_mul, mul_assoc, (l1 a).2.1 y j _ (t z)]
      have k' y (j : y ∈ O) := sub_eq_of_eq_add (k y j 1)
      simp only [mul_one] at k'
      exact ⟨⟨(l1 a).1.comp (continuous_id.mul ((continuous_of_discreteTopology (f := fun y : Γ ⧸ O => y.out⁻¹)).comp QuotientGroup.continuous_mk)), fun y j z => (k y j z).trans (congrArg (· + _) (k' y j).symm)⟩, k'⟩
    refine ⟨∑ a, ξ a • ⟨_, (u a).1⟩, _root_.funext fun b => ?_⟩
    rw [map_sum, Finset.sum_apply, Finset.sum_congr rfl fun a _ => show q (ξ a • ⟨_, (u a).1⟩) b = ξ a * if a = b then 1 else 0 by rw [map_smul, ← (l1 a).2.2.2 b, ← (u a).2 _ (l1 b).2.2.1]; rfl]
    simp
  have ii : Function.Injective i := fun f g e => funLeft_injective_of_surjective _ _ _ QuotientGroup.mk_surjective (congrArg Subtype.val e)
  have ex : ker q = range i := le_antisymm (fun β k => ⟨fun y => β.1 y.out, Subtype.ext (_root_.funext fun y => (exists_mem_out_eq_mul (O := O) y).elim fun z e => by
    show β.1 (y : Γ ⧸ O).out = β.1 y
    rw [e.2, β.2.2 z e.1, sp β z e.1, show q β = 0 from k]; simp)⟩) (by
    rintro _ ⟨f, rfl⟩
    exact _root_.funext fun a => sub_eq_zero.2 (congrArg f ((QuotientGroup.eq_one_iff _).2 (l1 a).2.2.1)))
  have fB : Module.Finite ℂ_[p] (rmB p O) := .of_exact (f := i) (g := q) (exact_iff.2 ex) qs
  have nB := q.finrank_range_add_finrank_ker
  rw [ex, finrank_range_of_inj ii, range_eq_top.2 qs, finrank_top, finrank_fintype_fun_eq_card, finrank_fintype_fun_eq_card] at nB
  have t1 := trace_eq_add_of_short_exact i q ii qs ex (a := funLeft ℂ_[p] ℂ_[p] (rmT vO x₀)) (A := rmA p cv vO x₀) (b := Matrix.toLin' (.of fun a b => l b (x₀ * v (x a) * x₀⁻¹))) (fun _ => rfl) fun β => _root_.funext fun a => by
    have := rmB_twisted_apply_mul vO x₀ β _ (l1 a).2.2.1 1
    rw [mul_one, sp β _ (‹O.Normal›.conj_mem _ ((vO _).2 (l1 a).2.2.1) _)] at this
    exact sub_eq_of_eq_add this
  exact ⟨fB, nB, t1.trans (by rw [Matrix.trace_toLin'_eq]; rfl)⟩
variable {D} (hD : tmF (I := Fin h ⊕ Fin h) D) {r : FreeGroup (Fin h ⊕ Fin h)}
include hD
theorem sum_lift_relator_mul_eq [U.NeBot] {w : κ → _ → FreeGroup (Fin h ⊕ Fin h)} {m : κ → _} (h1 : ∀ i, Tendsto (fun z => π (w z i)) U (𝓝 (v (π (.of i))))) (h2 : ∀ f : Γ → ℂ_[p], Continuous f → ∀ j, Tendsto (fun z => lift (f ∘ π) (D (FreeGroup.lift (w z) r) j - m z * D r j)) U (𝓝 0))
    (j) {J : _ → End ℂ_[p] (Γ ⧸ O → ℂ_[p])} {μ} (hJ : ∀ i, tmW p U (fun z => lift ((rmR p O).comp π) (D (w z i) j)) (J i)) (hμ : tmW p U (fun z => lift ((rmR p O).comp π) (m z)) μ) :
    ∑ i, lift (((rmR p O).comp v).comp π) (D r i) * J i = μ * lift ((rmR p O).comp π) (D r j) := by
  refine weakLimit_unique (weakLimit_sum fun i => weakLimit_map (hJ i) (mulLeft ℂ_[p] (lift (((rmR p O).comp v).comp π) (D r i)))) fun L => ?_
  have := (h2 _ (continuous_comp_translation o L) j).add (weakLimit_map hμ (mulRight ℂ_[p] (lift ((rmR p O).comp π) (D r j))) L)
  rw [zero_add] at this
  let _ : TopologicalSpace (End ℂ_[p] (Γ ⧸ O → ℂ_[p])) := ⊥
  have : DiscreteTopology (End ℂ_[p] (Γ ⧸ O → ℂ_[p])) := ⟨rfl⟩
  refine Tendsto.congr' ?_ ‹_›
  filter_upwards [eventually_all.2 fun i => tendsto_pure.1 (nhds_discrete (End ℂ_[p] (Γ ⧸ O → ℂ_[p])) ▸ ((continuous_comp_translation o _root_.id).tendsto _).comp (h1 i))] with z k
  have e := twistedCocycle_eq_fox_sum hD (φ := ((rmR p O).comp π).comp (FreeGroup.lift (w z))) (c := fun s => lift ((rmR p O).comp π) (D (FreeGroup.lift (w z) s) j)) (fun s t => by
    beta_reduce; rw [map_mul]; exact (fox_derivative_cocycle_and_generator_values hD _ j).1 _ _) r
  rw [show ((rmR p O).comp π).comp (FreeGroup.lift (w z)) = ((rmR p O).comp v).comp π from FreeGroup.ext_hom _ _ fun i => by simpa using k i] at e
  simp only [FreeGroup.lift_apply_of, smul_eq_mul] at e
  simp only [mulLeft_apply, ← e, mulRight_apply]
  rw [Function.comp_assoc, ← map_freeAbelianGroup_lift, ← map_add, ← MonoidHom.coe_comp, ← liftMonoid_coe, map_sub, map_mul, sub_add_cancel]
theorem ker_sum_eq_range [Fintype (Γ ⧸ O)] (hr : r = rel (.of ∘ .inl) (.of ∘ .inr)) (P1 : DenseRange π) {d2 : (_ → Γ ⧸ O → ℂ_[p]) →ₗ[ℂ_[p]] Γ ⧸ O → ℂ_[p]} (dd : ∀ ξ, d2 ξ = ∑ j, lift ((rmR p O).comp π) (D r j) (ξ j))
    {ε : (Γ ⧸ O → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p]} (ee : ∀ f, ε f = ∑ y, f y) (ε1 : ∀ s f, ε (rmR p O s f) = ε f) : ker ε = range d2 := by
  classical
  have := QuotientGroup.discreteTopology o
  refine le_antisymm (fun f k => ?_) ?_
  · have iv := invariant_of_kills_relator_derivatives hD (φ := (rmR p O).comp π) (range d2).mkQ.toAddMonoidHom fun ξ => (Submodule.Quotient.mk_eq_zero _).2 ⟨ξ, hr ▸ dd ξ⟩
    have s1 (y : Γ ⧸ O) : (range d2).mkQ (Pi.single y 1) = (range d2).mkQ (Pi.single 1 1) := by
      obtain ⟨s, rfl⟩ := P1.exists_mem_open (s := {s : Γ | (s : Γ ⧸ O) = y}) ((isOpen_discrete {y}).preimage QuotientGroup.continuous_mk) ⟨y.out, y.out_eq'⟩
      exact (iv s _).symm.trans (congrArg (range d2).mkQ (_root_.funext fun z => show (Pi.single (π s : Γ ⧸ O) 1 : Γ ⧸ O → ℂ_[p]) (z * (π s : Γ ⧸ O)) = _ by simp [Pi.single_apply]))
    rw [← Submodule.Quotient.mk_eq_zero, pi_eq_sum_univ' f]
    show (range d2).mkQ _ = 0
    simp only [map_sum, map_smul, s1, ← Finset.sum_smul, ← ee, show ε f = 0 from k, zero_smul]
  · rintro _ ⟨ξ, rfl⟩
    rw [LinearMap.mem_ker, dd, map_sum]
    refine Finset.sum_eq_zero fun j _ => ?_
    have := map_freeAbelianGroup_lift (toSpanSingleton ℂ_[p] ℂ_[p] (ε (ξ j))) (1 : FreeGroup (Fin h ⊕ Fin h) →* ℂ_[p]) (D r j)
    rw [hr, twistedCocycle_rel (ψ := (1 : _ →* ℂ_[p])) (c := fun s => lift (1 : FreeGroup (Fin h ⊕ Fin h) →* ℂ_[p]) (D s j)) (fox_derivative_cocycle_and_generator_values hD 1 j).1, ← hr] at this
    rw [show ε (lift ((rmR p O).comp π) (D r j) (ξ j)) = _ from map_freeAbelianGroup_lift (ε ∘ₗ applyₗ (ξ j)) ((rmR p O).comp π) (D r j),
      show (ε ∘ₗ applyₗ (ξ j)) ∘ (rmR p O).comp π = toSpanSingleton ℂ_[p] ℂ_[p] (ε (ξ j)) ∘ (1 : FreeGroup (Fin h ⊕ Fin h) →* ℂ_[p]) from _root_.funext fun s => (ε1 (π s) (ξ j)).trans (one_smul ℂ_[p] (ε (ξ j))).symm, ← this]
    simp
omit o hD in
theorem rmA_differential_eq_sum [Fintype (Γ ⧸ O)] [U.NeBot] (β : rmB p O) {w : κ → FreeGroup (Fin h ⊕ Fin h)} {t} (h1 : Tendsto (fun z => π (w z)) U (𝓝 (v t))) {ξ : Fin h ⊕ Fin h → Γ ⧸ O → ℂ_[p]} (cc : ∀ s, rmC β (π s) = ∑ j, lift ((rmR p O).comp π) (D s j) (ξ j))
    {J : _ → End ℂ_[p] (Γ ⧸ O → ℂ_[p])} (hJ : ∀ j, tmW p U (fun z => lift ((rmR p O).comp π) (D (w z) j)) (J j)) :
    rmC (rmA p cv vO x₀ β) t = (∑ j, ((funLeft ℂ_[p] ℂ_[p] (rmT vO x₀) * J j) ∘ₗ proj j : (Fin h ⊕ Fin h → Γ ⧸ O → ℂ_[p]) →ₗ[ℂ_[p]] Γ ⧸ O → ℂ_[p])) ξ := _root_.funext (QuotientGroup.mk_surjective.forall.2 fun y => by
  have a := (weakLimit_sum fun j => weakLimit_map (hJ j) (applyₗ (ξ j))) (proj (φ := fun _ : Γ ⧸ O => ℂ_[p]) ((x₀ * v y : Γ) : Γ ⧸ O))
  simp only [applyₗ_apply_apply, ← cc, proj_apply, rmC_eq_translate_sub] at a
  have := tendsto_nhds_unique (((β.2.1.tendsto _).comp (h1.const_mul (x₀ * v y))).sub_const _) a
  rw [mul_assoc, ← map_mul] at this
  rw [rmC_eq_translate_sub]
  refine this.trans ?_
  simp only [LinearMap.sum_apply, Finset.sum_apply]; rfl)
end ProPGrothendieck.SO.C
