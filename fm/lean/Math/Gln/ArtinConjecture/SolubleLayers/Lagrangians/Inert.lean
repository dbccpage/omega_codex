import Gln.ArtinConjecture.SolubleLayers.Lagrangians.MixedModel
import Gln.ForMathlib.Compatibility.Lemmas
import Gln.ArtinConjecture.SolubleLayers.Lagrangians.OrthogonalSums
import Gln.ArtinConjecture.SolubleLayers.Lagrangians.Cocycle
set_option linter.unusedSectionVars false
noncomputable section
namespace ArtinSoluble.T.Weil
open Finset Module
open scoped Classical
variable {F R W V E Ω : Type} [Field F] [StarRing F] [Fintype F] [Quad F] [CommRing R]
  [AddCommGroup W] [Module F W] [Herm F W] [Fintype W] [AddCommGroup V] [Module F V] [Herm F V] [Fintype V]
  [AddCommGroup E] [Module F E] [Herm F E] [Fintype E] [AddCommGroup Ω] [Module R Ω]
  {Ω' M : Type} [AddCommGroup Ω'] [Module R Ω'] [AddCommGroup M] [Module R M] {ψ : Psi F R}
  (T : Tens F W V E) (H : Heis E Ω ψ) (H' : Heis W Ω' ψ) {a : unitary F → Ω} {a' : unitary F → Ω'} {b : ℕ}
open TensorProduct

instance instIsCyclicSubtypeMemSubmonoidUnitary : IsCyclic (unitary F) := isCyclic_of_injective Unitary.toUnits Unitary.toUnits_injective
instance : Finite (Uni F V) := .of_injective (fun g => (g.1 : V → V)) fun _ _ h => Uni.ext (congrFun h)

variable {H} in
lemma Cocycle.inv_sum (ha : Cocycle H.S a) : H.Inv (∑ t, a t) := fun s => by
  simp only [map_sum, ha.act, sum_sub_distrib, ψ.sum_unitary, sub_zero]; exact Equiv.sum_comp (Equiv.mulLeft s) a
variable {H} in
lemma Heis.Normal.cocycle {w : End R Ω} (hw : H.Normal w) (ha : Cocycle H.S a) : ∃ y, ∀ t, w (a t) = a t + (H.S t y - y) := by
  obtain ⟨β, h⟩ := hw.exists_trace
  refine ⟨∑ s, H.S s (β (a s⁻¹)), fun t => ?_⟩
  simp only [h, ha.act, map_sub, sum_sub_distrib, map_sum]
  congr 2; exact (Fintype.sum_equiv (Equiv.mulLeft t) _ _ fun s => by simp).symm
variable {H} in
lemma Heis.Normal.coinv {w : End R Ω} (hw : H.Normal w) (π : Ω →ₗ[R] M) (hπ : ∀ t x, π (H.S t x) = π x) {x : Ω}
    (hx : ∑ t, H.S t x = 0) : π (w x) = π x := by
  obtain ⟨β, h⟩ := hw.exists_trace
  have e : ∑ t : unitary F, H.S t⁻¹ x = 0 := (Equiv.sum_comp (Equiv.inv _) fun t => H.S t x).trans hx
  rw [h, map_add, map_sum]; simp only [hπ]; rw [← map_sum, ← map_sum, e]; simp

def phi (ζ : unitary F) (a : unitary F → Ω) (a' : unitary F → Ω') (X : MaximalIsotropic F (V × F)) : Ω ⊗[R] Ω' :=
  (H.tensor H').proj (T.addLine.sub ⊤ X) (cupTwo H.S H'.S ζ (a ζ) (a' ζ))

lemma inv_cup (ha : Cocycle H.S a) (ha' : Cocycle H'.S a') (g : unitary F) : (H.tensor H').Inv (∑ t, a t ⊗ₜ H'.S t (a' g)) := fun s => by
  simp only [map_sum, Heis.S_tensor, ha.act, sub_tmul, sum_sub_distrib]
  rw [← tmul_sum, ← map_sum, ha'.norm, map_zero, tmul_zero, sub_zero]
  exact Fintype.sum_equiv (Equiv.mulLeft s) _ _ fun t => by simp

variable (hW : finrank F W = 2 * b + 1) (hV : finrank F V = 2 * b + 1) (ha : Cocycle H.S a) (ha' : Cocycle H'.S a')
include hW hV ha ha'

omit hW ha ha' in
lemma even_addLine : Even (finrank F (V × F)) := ⟨b + 1, by simp; omega⟩

omit hW in
lemma phi_eq {g : unitary F} {k : ℕ} (hg : ∀ x, x ∈ Subgroup.zpowers g) (hk : k * orderOf (g ^ k) = orderOf g)
    (hn : (orderOf (g ^ k) : R) = 0) (X : MaximalIsotropic F (V × F)) :
    phi T H H' (g ^ k) a a' X = (H.tensor H').proj (T.addLine.sub ⊤ X) (∑ t, a t ⊗ₜ H'.S t (a' g)) := by
  have e := cupTwo_pow ha ha' ((H.tensor H').proj (T.addLine.sub ⊤ X)) (fun t x y => by
    rw [← Heis.S_tensor, Heis.proj_S _ (Tens.sub_le_perp _ (.inr X.2.iso))]
    exact T.addLine.perp_top_le.trans (by rw [X.2.perp_eq (even_addLine hV)])) g k hk
  rw [← Nat.cast_smul_eq_nsmul R, hn, zero_smul, add_zero] at e
  rw [phi, e, ← IsCyclic.image_range_orderOf hg, sum_image (by simpa using pow_injOn_Iio_orderOf)]
  simp only [cupTwo, ← sum_tmul, ha.pow]

omit hW in
theorem weil_phi {ζ : unitary F} (hn : (orderOf ζ : R) = 0) (u : Uni F W × Uni F (V × F)) (X : MaximalIsotropic F (V × F)) :
    (H.tensor H').weil (T.addLine.map u) (phi T H H' ζ a a' X) = phi T H H' ζ a a' (u.2 • X) := by
  obtain ⟨g, k, hg, rfl, hk⟩ := exists_gen_pow ζ
  have e := weil_canonical T.addLine _ (inv_cup H H' ha ha' g) u (Classical.arbitrary _) X
  rwa [Tens.lagrangian_eq_of_even_finrank _ X.2 (even_addLine hV), Tens.lagrangian_eq_of_even_finrank _ (u.2 • X).2 (even_addLine hV),
    ← phi_eq T H H' hV ha ha' hg hk hn, ← phi_eq T H H' hV ha ha' hg hk hn] at e

theorem sum_phi {ζ : unitary F} (hn : (orderOf ζ : R) = 0) : ∑ X, phi T H H' ζ a a' X = 0 := by
  obtain ⟨g, k, hg, rfl, hk⟩ := exists_gen_pow ζ
  simp only [phi_eq T H H' hV ha ha' hg hk hn]
  exact sum_canonical _ _ ⟨b, hW⟩ (by simp; omega) (inv_cup H H' ha ha' g)

theorem partial_sum {ζ : unitary F} (hn : (orderOf ζ : R) = 0) {ι : Type} [Fintype ι] {r : ι → MaximalIsotropic F (V × F)} (hr : IsReps (refl V ζ) r)
    (π₀ : Ω ⊗[R] Ω' →ₗ[R] M) (hπ₀ : ∀ x, π₀ ((H'.S ζ).lTensor Ω x) = π₀ x) :
    π₀ (∑ i, phi T H H' ζ a a' (r i)) = π₀ (hvec T H (∑ t, a t) ⊗ₜ a' ζ) := by
  have hsum0 := sum_phi T H H' hW hV ha ha' hn
  let K := H.tensor H'
  have hS : ∀ t x y, K.snd.S t (x ⊗ₜ y) = x ⊗ₜ H'.S t y := fun t x y => by rw [Heis.snd_S]; rfl
  have hφ : ∀ t X, phi T H H' ζ a a' (refl V t • X) = K.snd.S t (phi T H H' ζ a a' X) := fun t X => by
    rw [Heis.snd_S, ← H.weil_refl H' T, weil_phi T H H' hV ha ha' hn]
  rw [← H.snd_S H'] at hπ₀
  obtain ⟨g, k, hg, rfl, hk⟩ := exists_gen_pow ζ
  have hφ' := phi_eq T H H' hV ha ha' hg hk hn
  generalize phi T H H' (g ^ k) a a' = φ at *
  obtain ⟨s, hs, hB⟩ := exists_section (F := F) (V := V) ⟨b, hV⟩
  let π : Ω ⊗[R] Ω' →ₗ[R] M := ∑ j ∈ range k, π₀ ∘ₗ K.snd.S (g ^ j)
  have π_apply : ∀ x, π x = ∑ j ∈ range k, π₀ (K.snd.S (g ^ j) x) := fun x => LinearMap.sum_apply _ _ _
  clear_value π
  have hπ : ∀ t x, π (K.snd.S t x) = π x := fun t => by
    obtain ⟨j, rfl⟩ := hg t
    refine invariant_zpow (fun x => ?_) j
    have e := sum_range_sub (fun j => π₀ (K.snd.S (g ^ j) x)) k
    rw [hπ₀, pow_zero, map_one, End.one_apply, sub_self, sum_sub_distrib, sub_eq_zero] at e
    simpa only [π_apply, pow_succ, map_mul, End.mul_apply] using e
  have k0 : 0 < k := Nat.pos_of_mul_pos_right (hk ▸ orderOf_pos g)
  have hr' : IsReps (refl V (g ^ k)) fun x : MaximalIsotropic F V × Fin k => refl V (g ^ x.2.1) • s x.1 := fun X => by
    obtain ⟨⟨t, B⟩, rfl⟩ := hs.2 X
    obtain ⟨l, rfl⟩ := (Submonoid.mem_powers_iff _ _).1 (mem_powers_iff_mem_zpowers.2 (hg t))
    simp only [smul_smul, ← map_zpow, ← map_mul]
    refine ⟨(B, ⟨l % k, Nat.mod_lt _ k0⟩), ⟨(l / k : ℕ), by rw [zpow_natCast, ← pow_mul, ← pow_add, Nat.div_add_mod]⟩, ?_⟩
    rintro ⟨B', i⟩ ⟨j, e⟩
    obtain ⟨e1, e2⟩ := Prod.mk.inj (@hs.1 (_, _) (_, _) e)
    refine Prod.ext e2 (Fin.ext ?_)
    simp only [← zpow_natCast, ← zpow_mul, ← zpow_add] at e1
    have e3 := (zpow_eq_zpow_iff_modEq.1 e1).of_dvd (Int.natCast_dvd_natCast.2 (Dvd.intro _ hk))
    rw [Int.ModEq, Int.mul_add_emod_self_left] at e3
    exact (Nat.mod_eq_of_lt i.2).symm.trans (by exact_mod_cast e3)
  have e1 : π₀ (∑ i, φ (r i)) = π (∑ B, φ (s B)) := by
    rw [map_sum, hr.sum_eq hr' (fun X => π₀ (φ X)) fun j X => by rw [← map_zpow, hφ]; exact invariant_zpow hπ₀ j _]
    simp only [Fintype.sum_prod_type, map_sum, π_apply, hφ, sum_range]; exact sum_comm
  have e2 : ∀ x, π₀ (x ⊗ₜ a' (g ^ k)) = π (x ⊗ₜ a' g) := fun x => by
    rw [← ha'.pow]; simp only [tmul_sum, map_sum, π_apply, hS]
  obtain ⟨A⟩ : Nonempty (MaximalIsotropic F W) := inferInstance
  rw [e1, e2, ← hsum_eq T H hW hV ha.inv_sum A, ← (K.snd.normal_proj A.1).coinv π hπ (x := ∑ B, φ (s B)),
    ← (K.snd.normal_proj A.1).coinv π hπ (x := _ ⊗ₜ _)]
  rotate_left
  · simp only [hS, ← tmul_sum, ha'.norm, tmul_zero]
  · rw [← hsum0, ← hs.sum_comp φ]; simp only [Fintype.sum_prod_type, hφ, map_sum]
  rw [hsum, sum_tmul, map_sum, map_sum, map_sum, map_sum]
  refine sum_congr rfl fun B _ => ?_
  have hX : K.Fixed (T.addLine.sub ⊤ (s B)) (φ (s B)) := hφ' (s B) ▸ K.fixed_proj (T.addLine.sub_le_perp (A := ⊤) (.inr (s B).2.iso)) _
  have hc : ∀ x, ∀ w ∈ A.1, ∀ ξ, K.fst.ρ x (K.snd.proj A.1 ξ) = K.snd.proj A.1 (K.ρ (x, w) ξ) := fun x w hw ξ => by
    rw [show (x, w) = (0, w) + (x, 0) by simp, K.add (by simp)]
    refine Eq.trans ?_ (K.snd.proj_ρ A.2.iso hw _).symm
    simp only [Heis.proj_apply, map_sum]
    exact sum_congr rfl fun y _ => LinearMap.congr_fun (K.commute (x := (x, 0)) (y := (0, y.1)) (by simp)).eq ξ
  have hf : K.fst.Fixed (T.lag A B) (K.snd.proj A.1 (φ (s B))) := by
    refine fixed_lagrangian T _ A.2 B.2 (fun w y hy => ?_) fun w hw y hy => ?_
    · rw [hc _ ((0 : F) • w) (by simp)]; exact congrArg _ (hX _ (T.addLine.mem_sub (A := ⊤) (a := w) trivial ((hB B).1 y hy)))
    · obtain ⟨c, h⟩ := (hB B).2 y hy
      rw [hc _ _ (A.1.smul_mem c hw)]; exact congrArg _ (hX _ (T.addLine.mem_sub (A := ⊤) (a := w) trivial h))
  have hp : ∀ (x : unitary F → Ω) y, π (K.fst.proj (T.lag A B) (K.snd.proj A.1 (∑ t, x t ⊗ₜ H'.S t y))) =
      π (K.snd.proj A.1 (H.proj (T.lag A B) (∑ t, x t) ⊗ₜ y)) := fun x y => by
    rw [Heis.fst_proj, Heis.snd_proj]
    simp only [map_sum, sum_tmul, LinearMap.lTensor_tmul, LinearMap.rTensor_tmul, ← H'.S_proj]
    simp only [← hS, hπ]
  obtain ⟨y, hy⟩ := (K.normal_proj (T.addLine.sub ⊤ (s B))).exists_norm (inv_cup H H' ha ha' g)
  rw [← hf.proj_eq, hφ', hy, map_add, map_add, map_add, hp, add_eq_left]
  clear hy
  induction y with
  | zero => simp
  | tmul x y => rw [sum_congr rfl fun t _ => H.S_tensor H' t x y, hp, H.proj_norm (T.maxIsotropic_lagrangian A.2 B.2)]; simp
  | add x y h k => simp only [map_add, sum_add_distrib, h, k, add_zero]

theorem exists_kappa : ∃ κ : Uni F W × Uni F (V × F) → Ω ⊗[R] Ω', Cocycle ((H.tensor H').weil.comp T.addLine.map) κ ∧
    ∀ (ζ : unitary F) (M : Type) [AddCommGroup M] [Module R M] (π : Ω ⊗[R] Ω' →ₗ[R] M), (∀ x, π ((H'.S ζ).lTensor Ω x) = π x) →
      π (κ (1, refl V ζ)) = π (hvec T H (∑ t, a t) ⊗ₜ a' ζ) := by
  have hh := weil_map_hvec_eq_self T H hW hV ha.inv_sum
  generalize hvec T H (∑ t, a t) = h at *
  let S : Representation R _ _ := (H.tensor H').weil.comp T.addLine.map
  have hS : ∀ u g y, S (u, block g) (h ⊗ₜ y) = h ⊗ₜ H'.weil u (H'.S g.2 y) := fun u g y =>
    (H.weil_block H' T u g h y).trans (by rw [hh])
  obtain ⟨κ, h1, h2, h3⟩ := exists_cores (S.comp (.inr _ _)) block block_injective (fun g => h ⊗ₜ a' g.2) fun s t => by
    simp [hS, ha' _ _, tmul_add]
  obtain ⟨k, hk, e⟩ := exists_extend S κ h1 (fun x hx => no_invariants T.addLine (H.tensor H') ⟨b, hW⟩ (by simp; omega) hx) fun u => by
    obtain ⟨y, hy⟩ := (H'.isWeil u).1.cocycle ha'
    refine h2 (S (u, 1)) (h ⊗ₜ y) (fun g x => ?_) fun g => ?_
    · simp only [MonoidHom.comp_apply, MonoidHom.inr_apply, ← End.mul_apply, ← map_mul, Prod.mk_mul_mk, mul_one, one_mul]
    · have e := hS u 1
      rw [map_one] at e; simp [e, hS, hy, tmul_add, tmul_sub]
  refine ⟨k, hk, fun ζ M _ _ π hπ => ?_⟩
  rw [e]; rw [← H.weil_refl H' T] at hπ
  refine h3 (1, ζ) ?_ M π hπ
  rintro s hs j hj ⟨u, hu⟩
  rw [show block ((1 : Uni F V), ζ) = refl V ζ from rfl] at *
  rw [← map_zpow] at hj hu
  generalize ζ ^ j = t at hj hu
  have e1 : u.2.1 • s.1 (0, 1) = (refl V t).1 (s.1 (0, 1)) := by
    rw [← map_smul]; simpa using congrArg (fun g : Uni F (V × F) => g.1 (0, 1)) (eq_inv_mul_iff_mul_eq.1 hu)
  have v0 : (s.1 (0, 1)).1 ≠ 0 := fun k => hs ((exists_block s (c := (s.1 (0, 1)).2) (Prod.ext k rfl)).imp fun _ => And.right)
  rw [smul_left_injective F v0 ((congrArg Prod.fst e1).trans (one_smul F _).symm), one_smul] at e1
  have c0 : (s.1 (0, 1)).2 = 0 := by
    by_contra k
    exact hj (by rw [show t = 1 from Subtype.ext ((mul_eq_right₀ k).1 (congrArg Prod.snd e1).symm), map_one])
  obtain ⟨w, w1, hw⟩ := exists_block (s⁻¹ * (refl V ζ * s)) (c := 1) (s.1.symm_apply_eq.2 (Prod.ext rfl (by simp [c0])))
  exact ⟨w, by rw [show w.2 = 1 from Subtype.ext w1, ha'.one, tmul_zero], by rw [hw, mul_inv_cancel_left]⟩
end ArtinSoluble.T.Weil
