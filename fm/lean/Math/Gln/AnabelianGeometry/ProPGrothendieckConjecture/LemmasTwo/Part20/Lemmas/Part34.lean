import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part20.Reduction.Part01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.FiniteOrderCharacters.KernelDomain
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.FiniteOrderCharacters.LayerCoordinates
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.Logarithms.IndexOfCharacter.ExtensionByZero

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.CurveAtEachPlace
open Filter Topology ProPGrothendieck.IR AbsoluteGrothendieck.SecondMomentDistributions Multiplicative MvPowerSeries
open AbsoluteGrothendieck.ProcyclicUniformWeights (Cyc)
open ProPGrothendieck.SurfaceGroupOuterActions (mu)
open scoped MvPowerSeries.WithPiTopology Classical
theorem coeff_single_mul_X₂ {σ R : Type} [CommSemiring R] (G : MvPowerSeries σ R) (i k : σ) : coeff (Finsupp.single k 1) (G * X i) = if i = k then constantCoeff G else 0 := by
  rw [X, coeff_mul_monomial]
  by_cases e : i = k
  · subst e
    simp
  · rw [if_neg e, if_neg]
    intro le
    have := le i
    simp [Ne.symm e] at this
theorem exists_mem_cyc_padic_power {p : ℕ} [Fact p.Prime] {V I : Type} [Group V] [TopologicalSpace V] [IsTopologicalGroup V] [CompactSpace V] (l : I → V →* Multiplicative ℤ_[p]) (c : ∀ i, Continuous (l i)) (z : V) (s : ℤ_[p]) :
    ∃ t ∈ Cyc z, ∀ i, (l i t).toAdd = s * (l i z).toAdd := by
  have cF : Continuous fun (y : V) (i : I) => (l i y).toAdd := continuous_pi fun i => continuous_toAdd.comp (c i)
  have cl : IsClosed ((fun (y : V) (i : I) => (l i y).toAdd) '' (Cyc z : Set V)) := ((Subgroup.isClosed_topologicalClosure _).isCompact.image cF).isClosed
  obtain ⟨t, m, e⟩ := DenseRange.induction_on (p := fun s : ℤ_[p] => (fun i => s * (l i z).toAdd) ∈ (fun (y : V) (i : I) => (l i y).toAdd) '' (Cyc z : Set V)) PadicInt.denseRange_natCast s
    (cl.preimage (continuous_pi fun i => continuous_id.mul continuous_const)) fun n => ⟨z ^ n, Subgroup.le_topologicalClosure _ (Subgroup.pow_mem _ (Subgroup.mem_zpowers z) n), funext fun i => by simp [toAdd_pow]⟩
  exact ⟨t, m, congrFun e⟩
theorem exists_ne_and_swap_ne {h : ℕ} (h2 : 2 ≤ h) (i : Fin h ⊕ Fin h) : ∃ k : Fin h ⊕ Fin h, k ≠ i ∧ k.swap ≠ i := by
  have := Fin.nontrivial_iff_two_le.2 h2
  obtain ⟨b, hb⟩ := exists_ne (i.elim id id)
  refine ⟨.inl b, ?_⟩
  rcases i with c | c <;> simp_all
def relationVector {h : ℕ} {R : Type} [Ring R] (ξ : Fin h ⊕ Fin h → R) : Fin h ⊕ Fin h → R := Sum.elim (fun i => -ξ (.inr i)) fun i => ξ (.inl i)
theorem mu_eq_sum_relationVector {h : ℕ} {R : Type} [CommRing R] (ξ w : Fin h ⊕ Fin h → R) : mu ξ w = ∑ m, relationVector ξ m * w m := by
  simp only [mu, Fintype.sum_sum_type, relationVector, Sum.elim_inl, Sum.elim_inr, Finset.sum_sub_distrib, neg_mul, Finset.sum_neg_distrib]
  ring
theorem sum_mul_single_sub_single₂ {I R : Type} [Fintype I] [DecidableEq I] [CommRing R] (β : I → R) (j k : I) (s t : R) : ∑ i, β i * (Pi.single j s - Pi.single k t : I → R) i = β j * s - β k * t := by
  simp [mul_sub, Finset.sum_sub_distrib, Pi.single_apply]
theorem mu_single_sub_single_eq_zero₂ {h : ℕ} {R : Type} [CommRing R] (ξ : Fin h ⊕ Fin h → R) (j k) : mu ξ (Pi.single j (relationVector ξ k) - Pi.single k (relationVector ξ j)) = 0 := by
  rw [mu_eq_sum_relationVector, sum_mul_single_sub_single₂]
  ring
theorem map_relationVector {h : ℕ} {R R' : Type} [Ring R] [Ring R'] (e : R →+* R') (ξ : Fin h ⊕ Fin h → R) (m) : e (relationVector ξ m) = relationVector (e ∘ ξ) m := by
  rcases m with m | m <;> simp [relationVector]
theorem coeff_single_relationVector_sub_ne_zero {h : ℕ} {σ R : Type} [CommRing R] (π : MvPowerSeries (Fin h ⊕ Fin h) R →+* MvPowerSeries σ R) (G H : MvPowerSeries σ R) (k j : Fin h ⊕ Fin h) {κ κ' : σ} (n : κ' ≠ κ) (e : π (X k.swap) = X κ) (e' : π (X j.swap) = X κ')
    (g : constantCoeff G ≠ 0) : coeff (Finsupp.single κ 1) (G * π (relationVector X k) - H * π (relationVector X j)) ≠ 0 := by
  have a : ∀ m : Fin h ⊕ Fin h, π (relationVector X m) = π (X m.swap) ∨ π (relationVector X m) = -π (X m.swap) := fun m => by
    rcases m with m | m <;> simp [relationVector]
  rcases a k with c | c <;> rcases a j with b | b <;> simp [c, b, e, e', coeff_single_mul_X₂, n, g]
variable {p : ℕ} [Fact p.Prime] {Q : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q] {O : Subgroup Q} {h : ℕ} {x : Fin h ⊕ Fin h → O} {χ : O →* SurfacePowerSeriesRing p h}
theorem constantCoeff_character_eq_one₂ (hQ : ProP p Q) (u : IsUniversalSurfaceCharacter x χ) (y : O) : constantCoeff (χ y) = 1 :=
  VirtuallySolubleAction.mem_closed_subgroup_of_generators_mem₄ (VirtuallySolubleAction.ub_of_uv hQ u) ((constantCoeff.toMonoidHom.comp χ).eqLocus 1) (isClosed_eq ((WithPiTopology.continuous_constantCoeff ℤ_[p]).comp u.2.2.1) continuous_const) (fun i => show constantCoeff (χ _) = 1 by simp [u.2.2.2]) y
theorem continuous_zC₂ : Continuous (zC p) := (continuous_algebraMap _ _).comp continuous_subtype_val
theorem zC_injective₂ : Function.Injective (zC p) := (algebraMap ℚ_[p] ℂ_[p]).injective.comp Subtype.val_injective
theorem padic_hom_eq_sum_constantCoeff_mul (hQ : ProP p Q) (u : IsUniversalSurfaceCharacter x χ) {l : O →* Multiplicative ℤ_[p]} (cl : Continuous l) {y : O} {α : Fin h ⊕ Fin h → SurfacePowerSeriesRing p h}
    (a : ∀ ev : SurfacePowerSeriesRing p h →+* ℂ_[p], Continuous ev → ∀ c ∈ ContinuousTwistedCocycles (ev.toMonoidHom.comp χ), c y = ∑ i, ev (α i) * c (x i)) : (l y).toAdd = ∑ i, constantCoeff (α i) * (l (x i)).toAdd := by
  have := a ((zC p).comp constantCoeff) (continuous_zC₂.comp (WithPiTopology.continuous_constantCoeff ℤ_[p])) (fun v => zC p (l v).toAdd)
    (Submodule.subset_span ⟨continuous_zC₂.comp (continuous_toAdd.comp cl), fun a b => by simp [constantCoeff_character_eq_one₂ hQ u]⟩)
  exact zC_injective₂ (by simpa using this)
theorem padic_coordinate_eq_coeff_character_sub_one (p2 : p ≠ 2) (hQ : ProP p Q) (u : IsUniversalSurfaceCharacter x χ) {l : Fin h ⊕ Fin h → O →* Multiplicative ℤ_[p]} (l1 : ∀ i, Continuous (l i) ∧ ∀ k, (l i (x k)).toAdd = if i = k then 1 else 0) (y : O) (k) :
    (l k y).toAdd = coeff (Finsupp.single k 1) (χ y - 1) := by
  obtain ⟨α, a, b⟩ := (VirtuallySolubleAction.cocycle_determined_by_values_on_generators p2 hQ u).1 y
  rw [padic_hom_eq_sum_constantCoeff_mul hQ u (l1 k).1 b, ← a, map_sum]
  simp [coeff_single_mul_X₂, (l1 k).2, eq_comm]
theorem exists_cocycle_ne_zero_on_wall (p2 : p ≠ 2) (hQ : ProP p Q) (u : IsUniversalSurfaceCharacter x χ) {I' : Type} [Fintype I'] (ι : I' → Fin h ⊕ Fin h) (A : O →* Multiplicative (I' → ℤ_[p])) (cA : Continuous A) (Ax : ∀ i, A (x (ι i)) = ofAdd (Pi.single i 1))
    (su : Function.Surjective A) {B : Set O} (hB : ∀ y, y ∈ B ↔ A y = 1) {z : O} {j k : Fin h ⊕ Fin h} {κ κ' : I'} (n : κ' ≠ κ) (ek : ι κ = k.swap) (ej : ι κ' = j.swap) {α : Fin h ⊕ Fin h → SurfacePowerSeriesRing p h}
    (a : ∀ ev : SurfacePowerSeriesRing p h →+* ℂ_[p], Continuous ev → ∀ c ∈ ContinuousTwistedCocycles (ev.toMonoidHom.comp χ), c z = ∑ i, ev (α i) * c (x i)) (aj : constantCoeff (α j) ≠ 0) : VirtuallySolubleAction.HoldsOffFinitelyManyWalls B 1 fun ψ : O →* ℂ_[p] => ∃ c ∈ ContinuousTwistedCocycles ψ, c z ≠ 0 := by
  have ub := VirtuallySolubleAction.ub_of_uv hQ u
  have := ub.1
  have f2 := (VirtuallySolubleAction.cocycle_determined_by_values_on_generators p2 hQ u).2
  have cc := WithPiTopology.continuous_constantCoeff (σ := Fin h ⊕ Fin h) ℤ_[p]
  have cc' := WithPiTopology.continuous_constantCoeff (σ := I') ℤ_[p]
  obtain ⟨χ', c', e'⟩ := VirtuallySolubleAction.exists_universal_character_single_eq_one_add_X p I'
  have k' : ∀ y, constantCoeff (χ' y) = 1 := VirtuallySolubleAction.mem_closed_submonoid_of_single_mem ((constantCoeff.toMonoidHom.comp χ').eqLocusM 1) (isClosed_eq (cc'.comp c') continuous_const) fun i => show constantCoeff (χ' _) = 1 by simp [e']
  obtain ⟨π, cπ, eπ⟩ := exists_continuous_eval_mvPowerSeries (fun i => χ' (A (x i)) - 1) fun i => by simp [k']
  have πχ : ∀ y, π (χ y) = χ' (A y) := VirtuallySolubleAction.mem_closed_subgroup_of_generators_mem₄ ub ((π.toMonoidHom.comp χ).eqLocus (χ'.comp A)) (isClosed_eq (cπ.comp u.2.2.1) (c'.comp cA)) fun i => show π (χ _) = χ' (A _) by simp [u.2.2.2, eπ]
  have πX : ∀ i, π (X (ι i)) = X i := fun i => by rw [eπ, Ax, e', add_sub_cancel_left]
  have πc : ∀ g, constantCoeff (π g) = constantCoeff g := DFunLike.congr_fun (continuous_eval_mvPowerSeries_ext (e := constantCoeff.comp π) (e' := constantCoeff) (cc'.comp cπ) cc fun i => by simp [eπ, k'])
  obtain ⟨f, hf⟩ : ∃ f, f = α j * relationVector X k - α k * relationVector X j := ⟨_, rfl⟩
  have ne : coeff (Finsupp.single κ 1) (π f) ≠ 0 := by
    rw [hf, map_sub, map_mul, map_mul]
    exact coeff_single_relationVector_sub_ne_zero π _ _ k j n (by rw [← ek, πX]) (by rw [← ej, πX]) (by rwa [πc])
  obtain ⟨S', s1, s2⟩ := VirtuallySolubleAction.mk_holds p I' Unit (fun _ => π f) (fun _ => 1) (Finsupp.single κ 1) (by
    simp only [Finset.univ_unique, Finset.sum_singleton, one_mul]
    exact fun o => ne (zC_injective₂ (o.trans (map_zero _).symm)))
  choose Y hY using su
  refine ⟨S'.image Y, fun y m o => ?_, fun ψ hψ b1 b2 => ?_⟩
  · obtain ⟨s, ms, rfl⟩ := Finset.mem_image.1 m
    exact s1 s ms ((hY s).symm.trans ((hB _).1 o))
  obtain ⟨ψ', m', e⟩ := VirtuallySolubleAction.tw_ext cA hψ fun y o => by simpa using b1 y ((hB y).2 o)
  obtain ⟨ev', ce, ee⟩ := exists_continuous_eval_X_eq (zC p) continuous_zC₂ (fun t => (SenTheoryCharts.norm_zC₂ t).trans_le t.norm_le_one) (fun i => ψ' (ofAdd (Pi.single i 1)) - 1) fun i => let ⟨_, q⟩ := VirtuallySolubleAction.mk_or m' (ofAdd (Pi.single i 1)); VirtuallySolubleAction.mk_lt q
  have q1 : ∀ v, ev' (χ' v) = ψ' v := VirtuallySolubleAction.mem_closed_submonoid_of_single_mem ((ev'.toMonoidHom.comp χ').eqLocusM ψ') (isClosed_eq (ce.comp c') m'.continuous) fun i => show ev' (χ' _) = _ by simp [e', ee]
  have nz := s2 ψ' m' (by simp) (fun s ms => by
    have := b2 (Y s) (Finset.mem_image_of_mem _ ms)
    rwa [← e, MonoidHom.comp_apply, hY] at this) ev' ce fun i => by simp [ee]
  simp only [Finset.univ_unique, Finset.sum_singleton, one_mul] at nz
  obtain ⟨ev, hev⟩ : ∃ ev, ev = ev'.comp π := ⟨_, rfl⟩
  have cev : Continuous ev := hev ▸ ce.comp cπ
  have q2 : ev.toMonoidHom.comp χ = ψ := MonoidHom.ext fun y => by simp [hev, πχ, q1, ← e]
  subst q2
  obtain ⟨c, mc, hc⟩ := (f2 ev cev _).1 (mu_single_sub_single_eq_zero₂ (ev ∘ X) j k)
  refine ⟨c, mc, ?_⟩
  rw [a ev cev c mc]
  simp only [show ∀ i, c (x i) = _ from congrFun hc]
  rw [sum_mul_single_sub_single₂ fun i => ev (α i), ← map_relationVector, ← map_relationVector, ← map_mul, ← map_mul, ← map_sub, ← hf, hev]
  exact nz
theorem sum_swap_ne_self {τ : Type} (i : τ ⊕ τ) : i.swap ≠ i := by rcases i with i | i <;> simp
theorem padicInt_exists_eq_mul_of_norm_le {a b : ℤ_[p]} (b0 : b ≠ 0) (le : ‖a‖ ≤ ‖b‖) : ∃ w, a = b * w := by
  have n : (b : ℚ_[p]) ≠ 0 := fun o => b0 (PadicInt.ext o)
  obtain ⟨w, hw⟩ : ∃ w : ℤ_[p], (w : ℚ_[p]) = a / b := ⟨⟨(a : ℚ_[p]) / b, by
    rw [norm_div]
    exact div_le_one_of_le₀ le (norm_nonneg _)⟩, rfl⟩
  have e : (a : ℚ_[p]) = ((b * w : ℤ_[p]) : ℚ_[p]) := by
    rw [PadicInt.coe_mul, hw]
    field_simp
  exact ⟨w, PadicInt.ext e⟩
theorem gw_exists_mem_zc_ne_zero (p2 : p ≠ 2) (hQ : ProP p Q) (u : IsUniversalSurfaceCharacter x χ) (z : O) (hz : χ z ≠ 1) : VirtuallySolubleAction.HoldsOffFinitelyManyWalls {y | ∃ (n : ℕ) (t : Cyc z), n ≠ 0 ∧ χ y ^ n = χ t} 1 fun ψ : O →* ℂ_[p] => ∃ c ∈ ContinuousTwistedCocycles ψ, c z ≠ 0 := by
  have ub := VirtuallySolubleAction.ub_of_uv hQ u
  have := ub.1
  obtain ⟨l, l1, l2, -, -, l4⟩ := SurfaceGroupOuterActions.A.padicCharacterCoordinates_holds p O h _ _ ub.2.2.1 u.2.1
  rw [Sum.elim_comp_inl_inr] at l1
  have kx : ∀ y, (∀ i, (l i y).toAdd = 0) → χ y = 1 := fun y e => l4 χ.ker (isClosed_eq u.2.2.1 continuous_const) (fun a b => by
    rw [MonoidHom.mem_ker, map_mul, map_mul, map_mul, mul_right_comm (χ a), mul_assoc, ← map_mul, ← map_mul, ← map_mul]
    simp) y (.inl e)
  have co := padic_coordinate_eq_coeff_character_sub_one p2 hQ u l1
  obtain ⟨α, -, α2⟩ := (VirtuallySolubleAction.cocycle_determined_by_values_on_generators p2 hQ u).1 z
  obtain ⟨a, ha⟩ : ∃ a : Fin h ⊕ Fin h → ℤ_[p], ∀ i, (l i z).toAdd = a i := ⟨_, fun _ => rfl⟩
  have αc : ∀ k, constantCoeff (α k) = a k := fun k => by
    rw [← ha, padic_hom_eq_sum_constantCoeff_mul hQ u (l1 k).1 α2]
    simp [(l1 k).2]
  obtain ⟨i1, n1⟩ : ∃ i, a i ≠ 0 := by
    by_contra o
    exact hz (kx z fun i => (ha i).trans (by_contra fun q => o ⟨i, q⟩))
  obtain ⟨i₀, -, hm⟩ := Finset.exists_max_image Finset.univ (fun i => ‖a i‖) ⟨i1, Finset.mem_univ _⟩
  have a0 : a i₀ ≠ 0 := fun e => n1 (norm_le_zero_iff.1 ((hm i1 (Finset.mem_univ _)).trans (by simp [e])))
  choose w hw using fun i => padicInt_exists_eq_mul_of_norm_le a0 (hm i (Finset.mem_univ _))
  have w0 : w i₀ = 1 := mul_left_cancel₀ a0 (by rw [← hw, mul_one])
  obtain ⟨A, hA⟩ : ∃ A : O →* Multiplicative ({i // i ≠ i₀} → ℤ_[p]), ∀ y i, (A y).toAdd i = (l i.1 y).toAdd - (l i₀ y).toAdd * w i.1 :=
    ⟨MonoidHom.mk' (fun y => ofAdd fun i => (l i.1 y).toAdd - (l i₀ y).toAdd * w i.1) fun y y' => toAdd.injective (funext fun i => by
      simp only [map_mul, toAdd_mul, toAdd_ofAdd, Pi.add_apply]
      ring), fun _ _ => rfl⟩
  have cA : Continuous A := continuous_ofAdd.comp (continuous_pi fun i => by
    simp only [hA]
    exact (continuous_toAdd.comp (l1 i.1).1).sub ((continuous_toAdd.comp (l1 i₀).1).mul continuous_const) : Continuous fun y => (A y).toAdd)
  have ey : ∀ y, A y = 1 ↔ ∀ k, (l k y).toAdd = (l i₀ y).toAdd * w k := fun y => ⟨fun e k => by
    by_cases o : k = i₀
    · rw [o, w0, mul_one]
    · have := congrFun (congrArg toAdd e) ⟨k, o⟩
      rw [hA] at this
      exact sub_eq_zero.1 this, fun e => toAdd.injective (funext fun i => by
    rw [hA, e i.1, sub_self]
    rfl)⟩
  have Az : A z = 1 := (ey z).2 fun k => by rw [ha, ha, hw k]
  obtain ⟨k, k1, k2⟩ := exists_ne_and_swap_ne u.2.1.1 i₀
  refine exists_cocycle_ne_zero_on_wall p2 hQ u Subtype.val A cA (fun i => ?_) (fun s => ?_) (fun y => ⟨?_, fun e => ?_⟩) (κ := ⟨k.swap, k2⟩) (κ' := ⟨i₀.swap, sum_swap_ne_self i₀⟩) (j := i₀) (k := k)
    (fun o => k1 (by simpa using congrArg Sum.swap (congrArg Subtype.val o).symm)) rfl rfl α2 (by rwa [αc])
  · refine toAdd.injective (funext fun m => ?_)
    rw [hA, (l1 _).2, (l1 _).2, if_neg i.2.symm, zero_mul, sub_zero]
    simp [Pi.single_apply, Subtype.ext_iff]
  · obtain ⟨q, hq⟩ := l2 fun i => if o : i ≠ i₀ then s.toAdd ⟨i, o⟩ else 0
    exact ⟨q, toAdd.injective (funext fun m => by rw [hA, hq, hq, dif_pos m.2, dif_neg (not_not.2 rfl), zero_mul, sub_zero])⟩
  · rintro ⟨n, t, n0, e⟩
    have At : A t.1 = 1 := Subgroup.topologicalClosure_minimal _ (Subgroup.zpowers_le.2 (show z ∈ A.ker from Az)) (isClosed_eq cA continuous_const) t.2
    have e2 : ∀ k, (n : ℤ_[p]) * (l k y).toAdd = (l k t.1).toAdd := fun k => by
      rw [co t.1 k, ← e, ← map_pow, ← co]
      simp [toAdd_pow]
    refine (ey y).2 fun k => mul_left_cancel₀ (Nat.cast_ne_zero.2 n0 : (n : ℤ_[p]) ≠ 0) ?_
    rw [e2, (ey t.1).1 At k, ← e2]
    ring
  · have hE : ((PadicInt.unitCoeff a0)⁻¹ : ℤ_[p]ˣ).1 * a i₀ = (p : ℤ_[p]) ^ (a i₀).valuation :=
      (congrArg (((PadicInt.unitCoeff a0)⁻¹ : ℤ_[p]ˣ).1 * ·) (PadicInt.unitCoeff_spec a0)).trans (by rw [← mul_assoc, Units.inv_mul, one_mul])
    obtain ⟨t, m, et⟩ := exists_mem_cyc_padic_power l (fun i => (l1 i).1) z ((l i₀ y).toAdd * ((PadicInt.unitCoeff a0)⁻¹ : ℤ_[p]ˣ).1)
    refine ⟨p ^ (a i₀).valuation, ⟨t, m⟩, pow_ne_zero _ (Fact.out : p.Prime).ne_zero, ?_⟩
    have o : χ (y ^ p ^ (a i₀).valuation * t⁻¹) = 1 := kx _ fun k => by
      rw [map_mul, map_pow, map_inv, toAdd_mul, toAdd_pow, toAdd_inv, et, ha, (ey y).1 e k, hw k, nsmul_eq_mul, Nat.cast_pow]
      linear_combination (-((l i₀ y).toAdd * w k)) * hE
    calc χ y ^ p ^ (a i₀).valuation = χ (y ^ p ^ (a i₀).valuation * t⁻¹ * t) := by simp
      _ = χ t := by rw [map_mul, o, one_mul]
theorem measureValuedCocycles_holds : ClassNonzeroOnWall := by
  intro p _ Y k G _ _ _ O h x χ u _ D _ z hz B hB
  subst hB
  exact gw_exists_mem_zc_ne_zero Y.odd (fun N o _ => Y.pro ⟨N, o⟩) u z hz
end ProPGrothendieck.MotivicMarkedExtensions.CurveAtEachPlace
