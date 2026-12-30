import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.DiscMatrix.PointAndFibre
import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.DiscMatrix.FlatFrame
import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.DiscMatrix.IntegersAtPlace

open Matrix Filter Topology
noncomputable section
namespace MumfordTateTateForms.LG.LevelRing.S
variable {q n g : ℕ} [Fact q.Prime] {κ : Type} [Fintype κ] {Y : Amb q n g κ} {Z : Amb q 0 g κ}

structure Sp (φ : Amb.Hm Y Z) (v : Y.X.L →+* ℚ_[q]) : Prop where
  le : ∀ x, ‖φ x‖ ≤ ‖x‖
  u : ∀ i j, φ (Y.X.u i j) = Z.X.u i j ∧ ∀ s, φ (Y.X.d s (Y.X.u i j)) = Z.X.d s (Z.X.u i j)
  ph : ∀ i j, φ (Y.X.ph i j) = Z.X.ph i j ∧ ∀ s, φ (Y.X.d s (Y.X.ph i j)) = Z.X.d s (Z.X.ph i j)
  L : ∀ x : Y.X.L, φ x = algebraMap _ _ (v x)

variable (hM : MovRow) (hU : UniRow) (hN : NatRow) (h : Y.Ok) (k : Z.Ok) (et : IsBuiltBySimpleRoots (yL h.rules.1)) {φ : Amb.Hm Y Z} {v : Y.X.L →+* ℚ_[q]} (sp : Sp φ v)
  {F : κ → Amb.Hm Y Y} (fr : Amb.Fr F) (hy : ∀ i ν, F i (Y.X.y ν) = Y.X.y ν ^ q) {E : κ → Amb.Hm Z Z} (fe : Amb.Fr E)
include h k sp
theorem Sp.v_le (x) : ‖v x‖ ≤ 1 := by
  haveI := one k
  rw [← norm_algebraMap' Z.A, ← sp.L]; exact (sp.le _).trans (norm_base_le_one h x)
theorem Sp.mp : Amb.Mp φ := ⟨sp.le, fun x hx => by rw [sp.L ⟨x, hx⟩]; exact alg_mem k (sp.v_le h k _)⟩
include fe
theorem Sp.res (x) : ‖v x - v x ^ q‖ ≤ (q : ℝ)⁻¹ := by
  haveI := one k
  obtain ⟨i⟩ := k.rules.1.coc.1
  have := (fe.2 i).2.2 _ (completed_base_le_chartRing k _ (alg_mem k (sp.v_le h k x)))
  rw [alg_fix _ (cont_of (fe.1 i).1.1), ← map_pow, ← map_sub] at this
  rw [← norm_algebraMap' Z.A]; exact k.odd.2.2 _ this

include hM hU hN et fr hy
theorem fib {T} (hT : Amb.Has F T) {T₀} (hE : Amb.Has E T₀) : T.map φ = (of fun i j => algebraMap ℚ_[q] Z.A
    (∑' a, dq (fun ν => v (yL h.rules.1 ν) ^ q - v (yL h.rules.1 ν)) a • v (gL h.rules.1 a i j))) * T₀ := by
  classical
  haveI := one h
  haveI := one k
  obtain ⟨o⟩ := k.rules.1.coc.1
  have mv : ∀ (F : κ → Amb.Hm Y Y) T (t : Fin n → ℚ_[q]), Amb.Has F T → (∀ s, ‖t s‖ ≤ (q : ℝ)⁻¹) → ∃ F' : κ → Amb.Hm Y Y,
      Amb.Has F' (Y.Jt (F o) (fun s => algebraMap _ _ (t s)) * T) ∧ ∀ i, (∀ ν, F' i (Y.X.y ν) = F i (Y.X.y ν) + algebraMap _ _ (t ν)) ∧
        ∀ x, ‖x‖ ≤ 1 → ‖F' i x - F i x‖ < 1 := fun F T t hT ht => by
    obtain ⟨F', a⟩ := hM q n n g κ Y Y h h F T (fun s => algebraMap _ _ (t s)) hT
      ((pi_norm_lt_iff one_pos).2 fun s => by rw [norm_algebraMap']; exact (ht s).trans_lt qi1) fun s => alg_mem h ((ht s).trans qi1.le)
    exact ⟨F', (a o).2, fun i => ⟨translate_coordinate_eq_add h (a i).1, fun x => norm_translate_sub_lt_one h (hT.1 i).1 ht (a i).1⟩⟩
  have ht := fun ν => sp.res h k fe (yL h.rules.1 ν)
  have hs : ∀ ν, ‖v (yL h.rules.1 ν) ^ q - v (yL h.rules.1 ν)‖ ≤ (q : ℝ)⁻¹ := fun ν => by rw [norm_sub_rev]; exact ht ν
  obtain ⟨F', a1, a2⟩ := mv F T _ hT ht
  generalize Y.Jt (F o) _ * T = T' at a1
  obtain ⟨F'', b1, b2⟩ := mv F' T' _ a1 hs
  have cφ := cont_of sp.le
  have nr : ∀ i x, ‖x‖ ≤ 1 → ‖F i x - F'' i x‖ < 1 := fun i x hx => by rw [norm_sub_rev]; exact tri ((b2 i).2 x hx) ((a2 i).2 x hx)
  obtain ⟨w, hw⟩ := hT.2
  obtain ⟨w', hw'⟩ := b1.2
  have e1 := hU q n n g κ Y Y h h κ id _ F F'' _ _ w w' (cov h) hT.1 b1.1 (fun i => ⟨fun x hx =>
    et.hom (f := (F i).comp Y.X.L.subtype) (g := (F'' i).comp Y.X.L.subtype) ((cont_of (hT.1 i).1.1).comp continuous_subtype_val)
      ((cont_of (b1.1 i).1.1).comp continuous_subtype_val) (fun x => ((hT.1 i).1.1 _).trans (norm_base_le_one h x)) (fun x => ((b1.1 i).1.1 _).trans (norm_base_le_one h x))
      (fun x => nr i _ (norm_base_le_one h x)) (fun ν => show F i (Y.X.y ν) = F'' i (Y.X.y ν) by rw [(b2 i).1, (a2 i).1, add_assoc, ← map_add]; simp) ⟨x, hx⟩,
    fun a b => nr i _ (nu h a b)⟩) hw hw'
  have pw : ∀ i, ∀ x ∈ Y.X.B Set.univ, ‖x‖ ≤ 1 → ‖φ (F' i x) - φ x ^ q‖ < 1 := fun i x hx nx => by
    rw [← map_pow, ← map_sub]; exact (sp.le _).trans_lt (tri ((a2 i).2 x nx) ((fr.2 i).2.2 x hx))
  have fx : ∀ i (x : Y.X.L), φ (F' i x) = φ x := fun i =>
    et.hom (f := (φ.comp (F' i)).comp Y.X.L.subtype) (g := φ.comp Y.X.L.subtype) ((cφ.comp (cont_of (a1.1 i).1.1)).comp continuous_subtype_val)
      (cφ.comp continuous_subtype_val) (fun x => (sp.le _).trans (((a1.1 i).1.1 _).trans (norm_base_le_one h x))) (fun x => (sp.le _).trans (norm_base_le_one h x))
      (fun x => tri (pw i _ (completed_base_le_chartRing h _ x.2) (norm_base_le_one h x)) (show ‖φ x ^ q - φ x‖ < 1 by
        rw [sp.L, ← map_pow, ← map_sub, norm_algebraMap', norm_sub_rev]; exact (sp.res h k fe x).trans_lt qi1))
      fun ν => show φ (F' i (Y.X.y ν)) = φ (Y.X.y ν) by
        have : φ (Y.X.y ν) = _ := sp.L (yL h.rules.1 ν)
        rw [(a2 i).1, hy, map_add, map_pow, alg_fix φ cφ, this]; simp
  have e2 := hN q n 0 g κ Y Z h k κ id id _ φ 1 F' E T' T₀ (cov k) (sp.mp h k)
    (jac_gen h k (sp.mp h k) (fun i j t => by simp [(sp.u i j).1, (sp.u i j).2, Matrix.one_apply])
      fun i j t => by simp [(sp.ph i j).1, (sp.ph i j).2, Matrix.one_apply])
    (fun s t => by rw [Matrix.one_apply]; split_ifs; exacts [one_mem _, zero_mem _])
    (fun a b => Matrix.one_apply_ne fun e => by have := congrArg Fin.val e; have := a.2; simp at *; omega) a1 hE
    (fun i => ⟨le_rfl, (hE.1 i).2.1, G_le h (V := (Z.X.G {i}).comap φ) ((satG k i).1.preimage cφ) (fun x hx => completed_chartRing_le_largeRing k _ (completed_base_le_chartRing k _ ((sp.mp h k).2 x hx)))
      (fun a ha j => by rw [Subring.mem_comap, (sp.u a j).1]; exact completed_chartRing_le_largeRing k _ (uB k ha j)) fun a ha j => by rw [Subring.mem_comap, (sp.ph a j).1]; exact pG k ha j,
      fun x hx => show φ (F' i x) = E i (φ x) by rw [fx i ⟨x, hx⟩, sp.L ⟨x, hx⟩, alg_fix _ (cont_of (hE.1 i).1.1)],
      fun a b => tri (pw i _ (uB h (Set.mem_univ a) b) (nu h a b)) (show ‖φ _ ^ q - E i (φ _)‖ < 1 by
        rw [norm_sub_rev, (sp.u a b).1]; exact (fe.2 i).2.2 _ (uB k (Set.mem_univ a) b))⟩) o
  rw [Matrix.map_one _ (map_zero _) (map_one _), one_mul, mul_one] at e2
  rw [e1, e2, Matrix.map_mul]
  congr 1
  ext i j
  have s1 := (summable_dividedPower_smul h.odd.1 hs (fun a => F' o (gL h.rules.1 a i j)) fun a => ((a1.1 o).1.1 _).trans (norm_base_le_one h _)).hasSum.map φ cφ
  have s2 := (summable_dividedPower_smul h.odd.1 hs (fun a => v (gL h.rules.1 a i j)) fun a => sp.v_le h k _).hasSum.map (algebraMap ℚ_[q] Z.A) (continuous_algebraMap _ _)
  simp only [Matrix.map_apply, Amb.Jt, of_apply, dp_alg, ← coe_iteratedConnection_apply h.rules.1]
  refine s1.unique (by
    convert s2 using 1
    ext a
    simp only [Function.comp_apply, Algebra.smul_def, map_mul, alg_fix φ cφ, fx, sp.L]; rfl)

open MvPowerSeries in
theorem pnt (hH : HorRow) {T : Mx g Y.X.L} (hT : Amb.Has F (T.map Subtype.val)) {T₀ : Mx g ℚ_[q]} (hE : Amb.Has E (T₀.map (algebraMap _ _)))
    (τ : Y.X.L →+* BoundedPowerSeries ℂ_[q] n) (le : ∀ x, ‖τ x‖ ≤ 1) {y₀ : Fin n → ℂ_[q]} (ty : ∀ ν, τ (yL h.rules.1 ν) = algebraMap _ _ (y₀ ν) + BoundedSeriesVariable ν)
    (t0 : ∀ x, coeff 0 (τ x).1 = algebraMap _ _ (v x)) (J : Mx g (SlowGrowthSeriesRing ℂ_[q] n)) (J0 : (J.map fun f => constantCoeff f.1) = 1)
    (hJ : ∀ ν i j, pderiv (R := ℂ_[q]) ν (J i j).1 = ((((cL h.rules.1 ν).map τ).map bg * J) i j).1) {w : Fin n → ℂ_[q]} (hw : ‖w‖ < 1) :
    T.map (pt τ hw) * (J.map fun f => ev w f.1) = (J.map fun f => ev (S.fr q y₀ w) f.1) * T₀.map (algebraMap _ _) := by
  haveI := one k
  haveI := NormOneClass.nontrivial (G := Z.A)
  obtain ⟨o⟩ := k.rules.1.coc.1
  have hq : ‖(q : BoundedPowerSeries ℂ_[q] n)‖ ≤ (q : ℝ)⁻¹ := by rw [← map_natCast (algebraMap ℂ_[q] _), norm_algebraMap', nq]
  have ta : Tau q (yL h.rules.1) y₀ τ := ⟨et, hom_cont h hq τ le, le, hom_lt h hq τ le, ty, fun x => by
    rw [t0, ← map_pow, ← map_sub, norm_algebraMap', norm_sub_rev]; exact (sp.res h k fe x).trans_lt qi1⟩
  obtain ⟨N, hN'⟩ := exists_pow_lt_of_lt_one (qi0 (q := q)) hw
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_pow_nat_eq (q : ℂ_[q]) (Nat.pos_of_ne_zero (n := N) (by rintro rfl; exact (qi1 (q := q)).not_gt (by simpa using hN')))
  have a1 : ‖w‖ < ‖a‖ := lt_of_pow_lt_pow_left₀ N (norm_nonneg _) (by rwa [← norm_pow a, ha, nq])
  have a2 : ‖a‖ < 1 := lt_of_pow_lt_pow_left₀ N zero_le_one (by rw [← norm_pow, ha, nq, one_pow]; exact qi1)
  refine sub_eq_zero.1 (disc ta _ (continuous_baseDerivation h) (baseDerivation_coordinate_eq_ite _) (rs (hT.1 o).1) (continuous_restrictHom _) (fun ν => Subtype.ext (hy o ν)) (fun x => (fr.2 o).2.2 _ (completed_base_le_chartRing h _ x.2)) _ J hJ T
    (hor_L h hH et hT o) (T₀.map (algebraMap _ _)) (fun z => sub_eq_zero.2 ?_) hw a a1 a2)
  show _ = _ * T₀.map (algebraMap ℚ_[q] ℂ_[q])
  have hs : ∀ ν, ‖v (yL h.rules.1 ν) ^ q - v (yL h.rules.1 ν)‖ ≤ (q : ℝ)⁻¹ := fun ν => by rw [norm_sub_rev]; exact sp.res h k fe _
  have e1 : T.map v = (of fun i j => ∑' a, dq (fun ν => v (yL h.rules.1 ν) ^ q - v (yL h.rules.1 ν)) a • v (gL h.rules.1 a i j)) * T₀ :=
    Matrix.map_injective (algebraMap ℚ_[q] Z.A).injective (by
      refine Eq.trans ?_ ((fib hM hU hN h k et sp fr hy fe hT hE).trans Matrix.map_mul.symm)
      ext i j; exact (sp.L _).symm)
  have e2 : T.map (pt τ z) = (T.map v).map (algebraMap _ _) := by
    ext i j; exact (ev_zero _).trans (t0 _)
  have e3 : J.map (evH z) = 1 := by
    rw [← J0]; ext i j; exact ev_zero _
  have y0 : ∀ ν, y₀ ν = algebraMap _ _ (v (yL h.rules.1 ν)) := fun ν => by
    rw [← t0, ty]
    show _ = coeff 0 (C (y₀ ν) + X ν)
    simp
  rw [e2, e3, mul_one, e1, Matrix.map_mul]
  congr 1
  ext i j
  have s2 := (summable_dividedPower_smul h.odd.1 hs (fun a => v (gL h.rules.1 a i j)) fun a => sp.v_le h k _).hasSum.map (algebraMap ℚ_[q] ℂ_[q]) (continuous_algebraMap _ _)
  refine s2.tsum_eq.symm.trans ((tsum_congr fun a => ?_).trans
    (Finsupp.equivFunOnFinite.symm.tsum_eq fun d => coeff d (J i j).1 • mo (S.fr q y₀ (0 : Fin n → ℂ_[q])) d))
  let ι := (BoundedPowerSeries ℂ_[q] n).val.toRingHom.comp τ
  let J' := J.map (SlowGrowthSeriesRing ℂ_[q] n).subtype
  have m1 := mon_map (d := fun ν (N : Mx g Y.X.L) => N.map (dL h.rules.1 ν) + N * cL h.rules.1 ν)
    (d' := fun ν (N : Mx g (PS n q)) => N.map (pderiv (R := ℂ_[q]) ν)) (fun N => N.map ι * J') (fun ν N => by
      have c1 : J'.map (pderiv (R := ℂ_[q]) ν) = (cL h.rules.1 ν).map ι * J' := Matrix.ext fun i j => (hJ ν i j).trans
        (congrFun (congrFun (Matrix.map_mul (f := (SlowGrowthSeriesRing ℂ_[q] n).subtype)) i) j)
      have c2 : (N.map ι).map (pderiv (R := ℂ_[q]) ν) = (N.map (dL h.rules.1 ν)).map ι := Matrix.ext fun i j =>
        (congrArg Subtype.val (tau_der et _ (continuous_baseDerivation h ν) (baseDerivation_coordinate_eq_ite _ ν) τ ta.cont ty (N i j))).symm
      rw [map_der_mul, c1, c2, Matrix.map_add _ (map_add _), Matrix.map_mul, add_mul, mul_assoc]) a 1
  have m2 := mon_map (d := fun ν (N : Mx g (PS n q)) => N.map (pderiv (R := ℂ_[q]) ν)) (d' := fun ν => pderiv (R := ℂ_[q]) ν) (fun N => N i j)
    (fun _ _ => rfl) a J'
  simp only [Matrix.map_one _ (map_zero ι) (map_one ι), one_mul] at m1
  have m3 := coeff_zero_iterated_pderiv a (J' i j)
  rw [← m2, ← m1] at m3
  have m4 : (((gL h.rules.1 a).map ι * J').map constantCoeff) i j = algebraMap _ _ (v (gL h.rules.1 a i j)) := by
    rw [Matrix.map_mul, show J'.map constantCoeff = 1 from J0, mul_one]; exact t0 _
  have m5 : algebraMap _ _ (v (gL h.rules.1 a i j)) = _ * coeff _ (J i j).1 := m4.symm.trans m3
  have f0 : ((∏ s, (a s).factorial : ℕ) : ℂ_[q]) ≠ 0 := Nat.cast_ne_zero.2 (Finset.prod_ne_zero_iff.2 fun s _ => Nat.factorial_ne_zero _)
  simp only [Function.comp_apply, smul_eq_mul, map_mul, m5, dq, map_inv₀, map_natCast, map_prod, map_pow, map_sub, ← y0, mo, S.fr, Pi.zero_apply, add_zero,
    Algebra.algebraMap_self, RingHom.id_apply, Finsupp.equivFunOnFinite_symm_apply_apply]
  field_simp

end MumfordTateTateForms.LG.LevelRing.S
