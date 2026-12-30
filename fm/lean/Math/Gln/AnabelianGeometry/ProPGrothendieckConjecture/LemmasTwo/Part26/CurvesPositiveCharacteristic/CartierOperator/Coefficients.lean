import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.CurvesPositiveCharacteristic.CartierOperator.FrobeniusCoefficients

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.CurvesPositiveChar
open AbsoluteGrothendieck.ResiduesAndForms.C.Res MvPowerSeries AbsoluteGrothendieck.ClassGroupPTorsion.C
open AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch (ord deg Dv LL dm IsRiemannGenus)
section
variable {k : Type} [Field k] [IsAlgClosed k] {Y : Fn k} {g : ℕ}
structure ijD (d : Derivation k Y.F Y.F) (K D : Dv k Y.F) (P : Fin g → Place k Y.F) (u : Fin g → Y.F) (θ : Fin g → Y.F →ₐ[k] LaurentSeries k) : Prop where
  lx : ∀ i, IsExpansionAtPlace (P i) (u i) (θ i)
  du : ∀ i, d (u i) = 1
  hD : D = ∑ i, Finsupp.single (P i) 1
  ns : dm k (LL D) = 1
  sd : ∀ (n : Fin g → ℤ) (φ : Fin g → LaurentSeries k), (∀ h ∈ LL (K + ∑ i, Finsupp.single (P i) (n i)), ∑ i, (θ i (h / d (u i)) * φ i).coeff (-1) = 0) ↔
    ∃ f, (∀ V ∉ Set.range P, f ∈ V.1) ∧ ∀ i, ∀ j < n i, (θ i f).coeff j = (φ i).coeff j
  rk : ∀ E, (dm k (LL E) : ℤ) - dm k (LL (K - E)) = deg E + 1 - g
  hl : ∀ i a (j : ℤ), (θ i (d a)).coeff j = (j + 1) * (θ i a).coeff (j + 1)
def sectionComponentModule (θ : Fin g → Y.F →ₐ[k] LaurentSeries k) (E : Dv k Y.F) (q : ℕ) : Submodule (MvPowerSeries (Fin g) k) (Fin g × Fin q → MvPowerSeries (Fin g) k) :=
  Submodule.span (MvPowerSeries (Fin g) k) (componentVector θ q '' LL E)
variable {d : Derivation k Y.F Y.F} {K D : Dv k Y.F} {P : Fin g → Place k Y.F} {u : Fin g → Y.F} {θ : Fin g → Y.F →ₐ[k] LaurentSeries k}
omit [IsAlgClosed k] in
theorem add_nsmul_eq_add_sum_single (H : ijD d K D P u θ) (n : ℕ) : K + n • D = K + ∑ i, Finsupp.single (P i) (n : ℤ) := by
  rw [H.hD, Finset.smul_sum]
  simp
omit [IsAlgClosed k] in
theorem sum_residues_eq_zero₂ (H : ijD d K D P u θ) (n : ℕ) {h : Y.F} (hh : h ∈ LL (K + n • D)) : ∑ i, (θ i h).coeff (-1) = 0 := by
  have := (H.sd (fun _ => n) fun _ => 1).2 ⟨1, fun V _ => V.1.one_mem, fun i j _ => by rw [map_one]⟩ h (by rwa [← add_nsmul_eq_add_sum_single H])
  simpa [H.du] using this
omit [IsAlgClosed k] in
theorem constantCoeff_eq_zero_of_mem_sectionComponentModule (H : ijD d K D P u θ) (n : ℕ) (o : Fin g) (r : MvPowerSeries (Fin g) k)
    (hr : r • (Pi.single (o, Fin.last n) 1 : Fin g × Fin (n + 1) → MvPowerSeries (Fin g) k) ∈ sectionComponentModule θ (K + (n + 1) • D) (n + 1)) : constantCoeff r = 0 := by
  have key : ∀ x ∈ sectionComponentModule θ (K + (n + 1) • D) (n + 1), ∑ i, constantCoeff (x (i, Fin.last n)) = 0 := fun x hx => by
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨h, hh, rfl⟩ := hx
      rw [← sum_residues_eq_zero₂ H (n + 1) hh]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [componentVector_apply, constantCoeff_component_series]
      congr 1
      simp
    | zero => simp
    | add x y _ _ hx hy => simp [Finset.sum_add_distrib, hx, hy]
    | smul a x _ hx => simp [← Finset.mul_sum, hx]
  have := key _ hr
  rw [Finset.sum_eq_single o (fun i _ hi => by simp [hi]) (by simp)] at this
  simpa using this
theorem functional_eq_zero_of_principal_parts (H : ijD d K D P u θ) (n : ℕ) (o : Fin g) (f : (Fin g × Fin (n + 1) → k) →ₗ[k] k)
    (h1 : ∀ h ∈ LL (K + (n + 1) • D), f (fun x => (θ x.1 h).coeff ((x.2 : ℕ) - ((n + 1 : ℕ) : ℤ))) = 0) (h2 : f (Pi.single (o, Fin.last n) 1) = 0) : f = 0 := by
  obtain ⟨l, hl⟩ : ∃ l : Fin g × Fin (n + 1) → k, ∀ x, l x = f (Pi.single x 1) := ⟨_, fun _ => rfl⟩
  have fl : ∀ w, f w = ∑ i, ∑ r, w (i, r) * l (i, r) := fun w => by
    rw [← Fintype.sum_prod_type', LinearMap.pi_apply_eq_sum_univ f w]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [hl, smul_eq_mul]
    congr 2
    ext y
    simp [Pi.single_apply, eq_comm]
  obtain ⟨φ, hφ⟩ : ∃ φ : Fin g → LaurentSeries k, ∀ i, φ i = ∑ r : Fin (n + 1), HahnSeries.single ((n : ℤ) - (r : ℕ)) (l (i, r)) := ⟨_, fun _ => rfl⟩
  have cφ : ∀ i (j : ℤ), (φ i).coeff j = ∑ r : Fin (n + 1), if j = (n : ℤ) - (r : ℕ) then l (i, r) else 0 := fun i j => by
    rw [hφ, HahnSeries.coeff_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    by_cases e : j = (n : ℤ) - (r : ℕ) <;> simp [e]
  obtain ⟨f0, r0, c0⟩ := (H.sd (fun _ => ((n + 1 : ℕ) : ℤ)) φ).1 fun h hh => by
    rw [← add_nsmul_eq_add_sum_single H] at hh
    rw [← h1 h hh, fl]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [H.du, div_one, hφ, Finset.mul_sum, HahnSeries.coeff_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [show (-1 : ℤ) = ((r : ℕ) - ((n + 1 : ℕ) : ℤ)) + ((n : ℤ) - (r : ℕ)) by push_cast; ring, HahnSeries.coeff_mul_single_add]
  obtain ⟨c, rfl⟩ : ∃ c : k, f0 = algebraMap k Y.F c := const_of_regular fun V => by
    by_cases hV : V ∈ Set.range P
    · obtain ⟨i, rfl⟩ := hV
      rcases ((H.lx i).2.2 f0 0).2 fun j hj => by
        rw [c0 i j (by push_cast; omega), cφ]
        exact Finset.sum_eq_zero fun r _ => if_neg (by omega) with e | e
      · rw [e, ord_zero]
      · exact e
    · exact (mem_iff_ord V f0).1 (r0 V hV)
  have ll : ∀ i (r : Fin (n + 1)), l (i, r) = if (n : ℤ) - (r : ℕ) = 0 then c else 0 := fun i r => by
    rw [← coeff_laurentExpansion_algebraMap (θ i) c, c0 i _ (by push_cast; omega), cφ, Finset.sum_eq_single r (fun s _ hs => if_neg fun e => hs (Fin.ext (by omega))) (by simp), if_pos rfl]
  have cz : c = 0 := by
    have := ll o (Fin.last n)
    rw [hl, h2, if_pos (by simp)] at this
    exact this.symm
  refine LinearMap.ext fun w => ?_
  rw [fl]
  simp [ll, cz]
theorem sectionComponentModule_sup_span_eq_top (H : ijD d K D P u θ) (n : ℕ) (o : Fin g) :
    sectionComponentModule θ (K + (n + 1) • D) (n + 1) ⊔ Submodule.span (MvPowerSeries (Fin g) k) {(Pi.single (o, Fin.last n) 1 : Fin g × Fin (n + 1) → MvPowerSeries (Fin g) k)} = ⊤ := by
  obtain ⟨T, hT⟩ : ∃ T : Y.F →ₗ[k] (Fin g × Fin (n + 1) → k), ∀ h x, T h x = constantCoeff (componentVector θ (n + 1) h x) :=
    ⟨((coeff (0 : Fin g →₀ ℕ) : MvPowerSeries (Fin g) k →ₗ[k] k).compLeft (Fin g × Fin (n + 1))) ∘ₗ componentVector θ (n + 1), fun h x => rfl⟩
  have W : (RiemannRochSubmodule₅ (K + (n + 1) • D)).map T ⊔ Submodule.span k {(Pi.single (o, Fin.last n) 1 : Fin g × Fin (n + 1) → k)} = ⊤ := by
    by_contra ne
    obtain ⟨f, f0, le⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 ne)
    refine f0 (functional_eq_zero_of_principal_parts H n o f (fun h hh => ?_) (le (Submodule.mem_sup_right (Submodule.mem_span_singleton_self _))))
    have := le (Submodule.mem_sup_left (Submodule.mem_map_of_mem (f := T) (Submodule.subset_span hh : h ∈ RiemannRochSubmodule₅ (K + (n + 1) • D))))
    rw [LinearMap.mem_ker] at this
    rw [← this]
    congr 1
    ext x
    rw [hT, componentVector_apply, constantCoeff_component_series]
  refine eq_top_of_constantCoeff_surjective_via_nakayama _ fun w => ?_
  obtain ⟨y, hy, z, hz, e⟩ := Submodule.mem_sup.1 (W ▸ Submodule.mem_top : w ∈ _)
  obtain ⟨h, hh, rfl⟩ := Submodule.mem_map.1 hy
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hz
  refine ⟨componentVector θ (n + 1) h + C c • Pi.single (o, Fin.last n) 1, Submodule.add_mem_sup (Submodule.subset_span ⟨h, (mem_riemannRochSpace _ h).1 hh, rfl⟩)
    (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)), fun b => ?_⟩
  rw [← e, Pi.add_apply, Pi.add_apply, map_add, hT]
  congr 1
  by_cases hb : b = (o, Fin.last n) <;> simp [hb]
theorem deg_sum_single₃ (P : Fin g → Place k Y.F) (c : ℤ) (s : Finset (Fin g)) : deg (∑ i ∈ s, Finsupp.single (P i) c) = s.card * c := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [deg_zero]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, deg_add, deg_single, ih, Finset.card_insert_of_notMem hi]
    push_cast
    ring
theorem dm_and_deg_canonical (H : ijD d K D P u θ) : dm k (LL K) = g ∧ deg K = 2 * g - 2 := by
  have r0 := H.rk 0
  have rK := H.rk K
  rw [sub_zero, riemannRochDim_zero, deg_zero] at r0
  rw [sub_self, riemannRochDim_zero] at rK
  push_cast at r0 rK
  exact ⟨by omega, by omega⟩
theorem dim_canonical_add_nsmul_add_one (H : ijD d K D P u θ) (n : ℕ) (o : Fin g) : dm k (LL (K + (n + 1) • D)) + 1 = g * (n + 1) + g := by
  have rE := H.rk (K + (n + 1) • D)
  have nn : ∀ i V, 0 ≤ (Finsupp.single (P i) ((n + 1 : ℕ) : ℤ)) V := fun i V => by
    classical
    rw [Finsupp.single_apply]
    split_ifs <;> positivity
  have z : dm k (LL (K - (K + (n + 1) • D))) = 0 := by
    by_contra ne
    obtain ⟨f, f0, hf⟩ := (riemannRochDim_pos_iff _).1 (Nat.pos_of_ne_zero ne)
    have ev : ∀ V, (K - (K + (n + 1) • D)) V = -∑ i, (Finsupp.single (P i) ((n + 1 : ℕ) : ℤ)) V := fun V => by
      rw [add_nsmul_eq_add_sum_single H, sub_add_cancel_left, Finsupp.neg_apply, Finsupp.finsetSum_apply]
    obtain ⟨c, rfl⟩ := const_of_regular (f := f) fun V => le_trans (by
      rw [ev, neg_neg]
      exact Finset.sum_nonneg fun i _ => nn i V) (hf V)
    have h1 := hf (P o)
    rw [ev, neg_neg, ord_const] at h1
    have l2 : ((n + 1 : ℕ) : ℤ) ≤ ∑ i, (Finsupp.single (P i) ((n + 1 : ℕ) : ℤ)) (P o) :=
      le_trans (by rw [Finsupp.single_eq_same]) (Finset.single_le_sum (f := fun i => (Finsupp.single (P i) ((n + 1 : ℕ) : ℤ)) (P o)) (fun i _ => nn i _) (Finset.mem_univ o))
    push_cast at l2 h1
    omega
  have dE : deg (K + (n + 1) • D) = deg K + g * (n + 1) := by
    rw [add_nsmul_eq_add_sum_single H, deg_add, deg_sum_single₃, Finset.card_univ, Fintype.card_fin]
    push_cast
    ring
  rw [z, dE, (dm_and_deg_canonical H).2] at rE
  push_cast at rE
  have : (dm k (LL (K + (n + 1) • D)) : ℤ) + 1 = g * (n + 1) + g := by linarith
  exact_mod_cast this
omit [IsAlgClosed k] in
theorem coeff_iterate_derivation (H : ijD d K D P u θ) (i : Fin g) (m : ℕ) (a : Y.F) (j : ℤ) :
    (θ i (d^[m] a)).coeff j = (∏ s ∈ Finset.range m, ((j : k) + s + 1)) * (θ i a).coeff (j + m) := by
  induction m generalizing a with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply, ih, H.hl, Finset.prod_range_succ]
    push_cast
    rw [add_assoc j]
    ring
omit [IsAlgClosed k] in
theorem cartier_coeff_pow (H : ijD d K D P u θ) (p : ℕ) [hp : Fact p.Prime] [CharP k p] (c : Y.F → Y.F) (hc : ∀ h, c h ^ p = -d^[p - 1] h) (i : Fin g) (h : Y.F) (j : ℤ) :
    (θ i (c h)).coeff j ^ p = (θ i h).coeff (p * j + p - 1) := by
  have wl : ((p - 1).factorial : k) = -1 := by
    have := congrArg (ZMod.castHom (dvd_refl p) k) (ZMod.wilsons_lemma p)
    rwa [map_natCast, map_neg, map_one] at this
  have pr : ∏ s ∈ Finset.range (p - 1), ((((p : ℤ) * j : ℤ) : k) + s + 1) = -1 := by
    rw [← wl, ← Finset.prod_range_add_one_eq_factorial]
    push_cast
    simp
  rw [← laurent_coeff_pow_char, ← map_pow, hc, map_neg, HahnSeries.coeff_neg, coeff_iterate_derivation H, pr, Nat.cast_pred hp.out.pos, neg_one_mul, neg_neg]
  congr 1
  ring
end
end ProPGrothendieck.MotivicMarkedExtensions.T1.CurvesPositiveChar
