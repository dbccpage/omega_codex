import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.Rigidity.Statement
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.CrossRatioCovering

noncomputable section
namespace ProPGrothendieck.AbsoluteGenusZero
open Multiplicative ProPGrothendieck.CuspidalExtension ProPGrothendieck.SurfaceActionLimitTower IntermediateField
open ProPGrothendieck.MeasureValuedCocycles (Pf cy)
open scoped Classical
theorem pow_appr_eq_zpow_of_dvd_sub {p : ℕ} [Fact p.Prime] {k : Type} [Field k] {ζ : k} {m : ℕ} (z : ζ ^ p ^ m = 1) (t : ℤ_[p]) (n : ℤ) (h : (p : ℤ_[p]) ^ m ∣ t - n) :
    ζ ^ t.appr m = ζ ^ n := by
  have z0 : ζ ≠ 0 := by rintro rfl; simp [(Fact.out : p.Prime).ne_zero] at z
  have h1 := Ideal.mem_span_singleton.1 (PadicInt.appr_spec m t)
  have h2 : (p : ℤ_[p]) ^ m ∣ (((t.appr m : ℤ) - n : ℤ) : ℤ_[p]) := by
    have := dvd_sub h h1
    push_cast
    convert this using 1; ring
  obtain ⟨j, hj⟩ := (PadicInt.pow_p_dvd_int_iff _ _).1 h2
  rw [← zpow_natCast, eq_add_of_sub_eq hj, zpow_add₀ z0, zpow_mul, ← Nat.cast_pow, zpow_natCast, z, one_zpow, one_mul]
theorem pow_appr_sum_eq_prod {p : ℕ} [Fact p.Prime] {k I : Type} [Field k] {ζ : k} {m : ℕ} (z : ζ ^ p ^ m = 1) (D : Finset I) (e : I → ℤ) (t : I → ℤ_[p]) :
    ζ ^ (∑ v ∈ D, (e v : ℤ_[p]) * t v).appr m = ∏ v ∈ D, (ζ ^ (t v).appr m) ^ e v := by
  have z0 : ζ ≠ 0 := by rintro rfl; simp [(Fact.out : p.Prime).ne_zero] at z
  rw [pow_appr_eq_zpow_of_dvd_sub z _ (∑ v ∈ D, ((t v).appr m : ℤ) * e v)]
  · induction D using Finset.induction_on with
    | empty => simp
    | insert a s n ih => rw [Finset.sum_insert n, Finset.prod_insert n, zpow_add₀ z0, ih, zpow_mul, zpow_natCast]
  · push_cast
    rw [← Finset.sum_sub_distrib]
    refine Finset.dvd_sum fun v _ => ?_
    rw [mul_comm, ← sub_mul]
    exact (Ideal.mem_span_singleton.1 (PadicInt.appr_spec m (t v))).mul_right _
theorem crossRatio_sub_crossRatio {F : Type} [Field F] {A B C d w : F} (h : C - A ≠ 0) (hd : d - B ≠ 0) (hw : w - B ≠ 0) :
    xr A B C w - xr A B C d = (C - B) * (A - B) / ((C - A) * (d - B)) * ((w - d) / (w - B)) := by
  unfold xr; field_simp; ring
theorem eq_sub_div_crossRatio {F : Type} [Field F] {A B C w : F} (h : C - A ≠ 0) (h' : C - B ≠ 0) (hd : A - B ≠ 0) (hw : w - B ≠ 0) :
    w = B - (C - B) * (A - B) / (xr A B C w * (C - A) - (C - B)) := by
  have : xr A B C w * (C - A) - (C - B) = -((C - B) * (A - B) / (w - B)) := by unfold xr; field_simp; ring
  rw [this]; field_simp; ring
theorem ringHom_map_crossRatio {k F : Type} [Field k] [Field F] (f : k →+* F) (A B C d : k) : f (xr A B C d) = xr (f A) (f B) (f C) (f d) := by simp [xr]
theorem sub_algebraMap_ne_zero_of_trdeg_eq_one {k F : Type} [Field k] [Field F] [Algebra k F] {M : IntermediateField k F} {w : F} (t : Algebra.trdeg k M = 1) (l : M ≤ k⟮w⟯) (c : k) : w - algebraMap k F c ≠ 0 := by
  intro e
  have : k⟮w⟯ = ⊥ := adjoin_simple_eq_bot_iff.2 (sub_eq_zero.1 e ▸ IntermediateField.algebraMap_mem _ c)
  obtain rfl : M = ⊥ := le_bot_iff.1 (this ▸ l)
  rw [trdeg_eq_zero] at t
  exact zero_ne_one t
theorem algEquiv_intermediateField_apply_algebraMap {k F : Type} [Field k] [Field F] [Algebra k F] {M : IntermediateField k F} (s : F ≃ₐ[M] F) (c : k) : s (algebraMap k F c) = algebraMap k F c :=
  s.commutes ⟨_, IntermediateField.algebraMap_mem M c⟩
theorem character_eq_sum_mul_ps {p : ℕ} [Fact p.Prime] {r : ℕ} {P k : Type} [Group P] [TopologicalSpace P] {S : CuspidalExtension.ProPSurfaceGroup p 0 r P} {O : Subgroup P} (lk : LayerProperties S O) {b : Cusp₂ S} {D : Finset k} {e : k → ℤ}
    {f : Cusp₂ S → k} {ψ} {g : k → Cusp₂ S} (hg : ∀ v ∈ D, ¬ SameCuspClass O (g v) b ∧ ∀ d, ¬ SameCuspClass O d b → (SameCuspClass O d (g v) ↔ f d = v))
    (h : IsCuspCharacter O (fun d => if SameCuspClass O d b then -∑ v ∈ D, (e v : ℤ_[p]) else if f d ∈ D then (e (f d) : ℤ_[p]) else 0) ψ) {y} (m : y ∈ O) :
    ψ y = ∑ v ∈ D, (e v : ℤ_[p]) * ps O (g v) b y := lk.un _ _ (fun y => ∑ v ∈ D, (e v : ℤ_[p]) * ps O (g v) b y) h
  ⟨continuousOn_finsetSum _ fun v _ => continuousOn_const.mul (lk.ps _ b).1, fun x m y n => by simp only [(lk.ps _ b).2.1 x m y n, mul_add, Finset.sum_add_distrib], fun d => by
    simp only [(lk.ps _ b).2.2, dv]
    by_cases i : SameCuspClass O d b
    · rw [if_pos i, if_pos i, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun v hv => by rw [if_neg fun j => (hg v hv).1 (j.symm.trans i)]; ring
    · rw [if_neg i, if_neg i, ← Finset.sum_ite_eq D (f d) fun v => (e v : ℤ_[p])]
      exact Finset.sum_congr rfl fun v hv => by simp [(hg v hv).2 d i]⟩ y m
theorem rigidityRoot_of_layersGenusZero (ly : ProPGrothendieck.AbsoluteGenusZero.LayersGenusZero) : ProPGrothendieck.AbsoluteGenusZero.RigidityRoot := by
  intro p _ n P _ _ _ S F _ _ _ M C h p2 mc u w ζ O a b c D e ψ x fm l t hD hψ hx
  obtain ⟨⟨ch1, ch2, -⟩, ku, -⟩ := fm.2 O l
  have lk := (ly p n P S O l).2.1
  have sp := fun a b => fm.1.sep O a b l
  have ne := fun {a b} (h : ¬ SameCuspClass O a b) => sub_ne_zero.2 (mt (sp a b).1 h)
  have ne' := fun {a b} (h : ¬ SameCuspClass O a b) => show algebraMap _ F (u O a) - algebraMap _ F (u O b) ≠ 0 by
    rw [← map_sub]; exact (map_ne_zero _).2 (ne h)
  have nc := sub_algebraMap_ne_zero_of_trdeg_eq_one mc.1.2.1 ch1
  have sol := eq_sub_div_crossRatio (ne' t.2.1) (ne' t.2.2) (ne' t.1) (nc (u O b))
  rw [← wn, ← hx] at sol
  refine ⟨ch1.trans (adjoin_simple_le_iff.2 ?_), fun s => (ch2 s).trans ⟨fun i => ?_, fun i => ?_⟩, fun m => ?_⟩
  · have k := IntermediateField.algebraMap_mem (PadicAlgCl p)⟮x⟯
    rw [sol]
    exact sub_mem (k _) (div_mem (mul_mem (sub_mem (k _) (k _)) (sub_mem (k _) (k _))) (sub_mem (mul_mem (mem_adjoin_simple_self _ x) (sub_mem (k _) (k _))) (sub_mem (k _) (k _))))
  · simp only [hx, wn, xr, map_div₀, map_mul, map_sub, algEquiv_intermediateField_apply_algebraMap, i]
  · rw [sol]; simp only [map_div₀, map_mul, map_sub, algEquiv_intermediateField_apply_algebraMap, i]
  have : Nonempty (Cusp₂ S) := ⟨a⟩
  choose! g g1 g2 using hD
  have pm : 0 < p ^ m := pow_pos (Fact.out : p.Prime).pos m
  choose y hy using fun v => IsAlgClosed.exists_pow_nat_eq ((w O - algebraMap _ F (u O (g v))) / (w O - algebraMap _ F (u O b))) pm
  choose q hq using fun v => IsAlgClosed.exists_pow_nat_eq ((u O c - u O b) * (u O a - u O b) / ((u O c - u O a) * (u O (g v) - u O b))) pm
  have key : ∀ v ∈ D, (algebraMap _ F (q v) * y v) ^ p ^ m = x - algebraMap _ F v := fun v hv => by
    conv_rhs => rw [← g2 v hv, hx, wn, cr, ringHom_map_crossRatio, crossRatio_sub_crossRatio (ne' t.2.1) (ne' (g1 v hv)) (nc _)]
    rw [mul_pow, ← map_pow, hq, hy]; simp only [map_div₀, map_mul, map_sub]
  refine ⟨∏ v ∈ D, (algebraMap _ F (q v) * y v) ^ e v, Finset.prod_ne_zero_iff.2 fun v hv => zpow_ne_zero _ (mul_ne_zero ((map_ne_zero _).2 ?_) ?_), ?_, fun s hs => ?_⟩
  · intro z
    have := hq v
    rw [z, zero_pow pm.ne'] at this
    exact div_ne_zero (mul_ne_zero (ne t.2.2) (ne t.1)) (mul_ne_zero (ne t.2.1) (ne (g1 v hv))) this.symm
  · intro z
    have := hy v
    rw [z, zero_pow pm.ne'] at this
    exact div_ne_zero (nc _) (nc _) this.symm
  · rw [← Finset.prod_pow]
    exact Finset.prod_congr rfl fun v hv => by rw [← key v hv, ← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul, mul_comm (e v)]
  rw [character_eq_sum_mul_ps lk (g := g) (fun v hv => ⟨g1 v hv, fun d i => ?_⟩) hψ hs, pow_appr_sum_eq_prod (fm.1.prim m).pow_eq_one, Algebra.smul_def, map_prod, map_prod, ← Finset.prod_mul_distrib]
  · refine Finset.prod_congr rfl fun v hv => ?_
    have := ku _ b m (y v) (g1 v hv) (hy v) s hs
    rw [Algebra.smul_def] at this
    rw [map_zpow₀, map_zpow₀, ← mul_zpow, map_mul, algEquiv_intermediateField_apply_algebraMap, mul_left_comm, this]
  · conv_rhs => rw [← g2 v hv, ← sub_eq_zero, cr, cr, crossRatio_sub_crossRatio (ne t.2.1) (ne (g1 v hv)) (ne i)]
    simp [← sp, sub_eq_zero, mt (sp _ _).1 t.1, mt (sp _ _).1 t.2.1, mt (sp _ _).1 t.2.2, mt (sp _ _).1 i, mt (sp _ _).1 (g1 v hv)]
end ProPGrothendieck.AbsoluteGenusZero
