import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.DiscMatrix.IteratedDerivations

open Matrix Filter Topology
noncomputable section
namespace MumfordTateTateForms.LG.LevelRing.S
section
variable {A κ : Type} [CommRing A] {n g : ℕ} {X : Dat A n g κ} (h : X.Rules)
def dL (ν : Fin n) : Derivation ℤ X.L X.L := Derivation.mk' (AddMonoidHom.mk' (fun x : X.L => (⟨X.D ν x, (h.base.2 ν).1 _ x.2⟩ : X.L))
  fun a b => Subtype.ext (map_add (X.D ν) a.1 b.1)).toIntLinearMap fun a b => Subtype.ext ((X.D ν).leibniz a.1 b.1)
theorem baseDerivation_val (ν x) : (dL h ν x).1 = X.D ν x := rfl
def yL (ν : Fin n) : X.L := ⟨X.y ν, (h.base.2 ν).2.2.1⟩
def cL (ν : Fin n) : Mx g X.L := of fun s t => ⟨X.c ν s t, (h.base.2 ν).2.1 s t⟩
def gL (a : Fin n → ℕ) : Mx g X.L := mon (fun ν (N : Mx g X.L) => N.map (dL h ν) + N * cL h ν) a 1
theorem baseDerivation_coordinate_eq_ite (ν μ) : dL h ν (yL h μ) = if ν = μ then 1 else 0 := Subtype.ext (by
  rw [baseDerivation_val]; refine ((h.base.2 ν).2.2.2 μ).trans ?_; split_ifs <;> rfl)
theorem coe_iteratedConnection_apply (a i j) : (gL h a i j).1 = mon (fun ν (N : Mx g A) => N.map (X.D ν) + N * X.c ν) a 1 i j := by
  have := mon_map (d := fun ν (N : Mx g X.L) => N.map (dL h ν) + N * cL h ν) (d' := fun ν (N : Mx g A) => N.map (X.D ν) + N * X.c ν)
    (fun N => X.L.subtype.mapMatrix N) (fun ν N => by rw [map_add, map_mul]; rfl) a 1
  rw [map_one] at this
  exact congrFun (congrFun this i) j
end

variable {q n n' g : ℕ} [Fact q.Prime] {κ : Type} [Fintype κ] {Y : Amb q n g κ} {Y' : Amb q n' g κ}
def rs {F : Amb.Hm Y Y'} (hF : Amb.Mp F) : Y.X.L →+* Y'.X.L := (F.comp Y.X.L.subtype).codRestrict _ fun x => hF.2 _ x.2
theorem continuous_restrictHom {F : Amb.Hm Y Y'} (hF : Amb.Mp F) : Continuous (rs hF) := ((cont_of hF.1).comp continuous_subtype_val).subtype_mk _
section
variable (h : Y.Ok)
include h
theorem one : NormOneClass Y.A := ⟨h.odd.2.1⟩
theorem norm_base_le_one (x : Y.X.L) : ‖x.1‖ ≤ 1 := h.sat.1.2.1 _ x.2
theorem alg_mem {c : ℚ_[q]} (hc : ‖c‖ ≤ 1) : algebraMap _ Y.A c ∈ Y.X.L :=
  PadicInt.denseRange_intCast.induction_on (p := fun c : ℤ_[q] => algebraMap ℚ_[q] Y.A c ∈ Y.X.L) ⟨c, hc⟩
    (h.sat.1.1.preimage ((continuous_algebraMap ℚ_[q] Y.A).comp continuous_subtype_val)) fun k => by simp
theorem dvd_of (N : ℕ) (x : Y.X.L) (hx : ‖x.1‖ ≤ (q : ℝ)⁻¹ ^ N) : (q : Y.X.L) ^ N ∣ x := by
  induction N generalizing x with
  | zero => simp
  | succ N ih =>
    have q0 : (q : ℚ_[q]) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : q.Prime).ne_zero
    have e : (q : Y.A) * ((q : ℚ_[q])⁻¹ • x.1) = x.1 := by
      rw [← map_natCast (algebraMap ℚ_[q] Y.A), ← Algebra.smul_def, smul_inv_smul₀ q0]
    have k : ‖(q : ℚ_[q])⁻¹ • x.1‖ ≤ (q : ℝ)⁻¹ ^ N := by
      rw [norm_smul, norm_inv, Padic.norm_p, inv_mul_le_iff₀ qi0, ← pow_succ']; exact hx
    have m := h.sat.1.2.2 _ (k.trans (pow_le_one₀ qi0.le qi1.le)) (e.symm ▸ x.2)
    rw [show x = q * ⟨_, m⟩ from Subtype.ext e.symm, pow_succ']
    exact mul_dvd_mul_left _ (ih _ k)
section
variable {B : Type} [NormedCommRing B] [NormOneClass B] (hq : ‖(q : B)‖ ≤ (q : ℝ)⁻¹) (f : Y.X.L →+* B) (hf : ∀ x, ‖f x‖ ≤ 1)
include hq hf
theorem hom_le (N : ℕ) (x : Y.X.L) (hx : ‖x.1‖ ≤ (q : ℝ)⁻¹ ^ N) : ‖f x‖ ≤ (q : ℝ)⁻¹ ^ N := by
  obtain ⟨c, rfl⟩ := dvd_of h N x hx
  rw [map_mul, map_pow, map_natCast]
  exact (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) (hf c)).trans ((norm_pow_le _ _).trans (pow_le_pow_left₀ (norm_nonneg _) hq N)))
theorem hom_lt (x : Y.X.L) (hx : ‖x‖ < 1) : ‖f x‖ < 1 :=
  (hom_le h hq f hf 1 x (by rw [pow_one]; exact h.odd.2.2 _ hx)).trans_lt (by rw [pow_one]; exact qi1)
theorem hom_cont : Continuous f := Metric.continuous_iff.2 fun b ε e0 => by
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one e0 (qi1 (q := q))
  refine ⟨_, pow_pos (qi0 (q := q)) N, fun a ha => ?_⟩
  rw [dist_eq_norm] at ha ⊢
  rw [← map_sub]
  exact (hom_le h hq f hf N _ ha.le).trans_lt hN
end
theorem continuous_baseDerivation (ν) : Continuous (dL h.rules.1 ν) :=
  AddMonoidHomClass.continuous_of_bound _ 1 fun x => by rw [one_mul]; exact (h.bd x.1).2 ν
theorem cov : Amb.Cov fun i => Y.X.G {i} := ⟨h.rules.1.coc.1, satG h, fun _ hx => hx⟩

theorem hor_L (hH : HorRow) (et : IsBuiltBySimpleRoots (yL h.rules.1)) {F : κ → Amb.Hm Y Y} {T : Mx g Y.X.L} (hT : Amb.Has F (T.map Subtype.val)) (i ν) :
    T.map (dL h.rules.1 ν) + T * cL h.rules.1 ν =
      ∑ μ, dL h.rules.1 ν (rs (hT.1 i).1 (yL h.rules.1 μ)) • ((cL h.rules.1 μ).map (rs (hT.1 i).1) * T) := by
  classical
  have k := et.der (rs (hT.1 i).1) (AddMonoidHom.mk' (fun x => dL h.rules.1 ν (rs (hT.1 i).1 x) -
      ∑ μ, dL h.rules.1 ν (rs (hT.1 i).1 (yL h.rules.1 μ)) * rs (hT.1 i).1 (dL h.rules.1 μ x)) fun a b => by
        simp only [map_add, mul_add, Finset.sum_add_distrib]; ring)
    (((continuous_baseDerivation h ν).comp (continuous_restrictHom _)).sub (continuous_finset_sum _ fun μ _ => continuous_const.mul ((continuous_restrictHom _).comp (continuous_baseDerivation h μ))))
    (fun a b => by
      simp only [AddMonoidHom.mk'_apply, map_mul, Derivation.leibniz, map_add, smul_eq_mul, mul_add, Finset.sum_add_distrib, mul_sub, Finset.mul_sum,
        mul_left_comm (dL h.rules.1 ν _)]
      ring)
    (fun μ => by simp [baseDerivation_coordinate_eq_ite, apply_ite])
  have := hH q n n g κ Y Y h h F _ i ν hT fun x hx => by
    have := congrArg Subtype.val (sub_eq_zero.1 (k ⟨x, hx⟩))
    rw [AddSubmonoidClass.coe_finset_sum] at this
    exact this
  ext s t
  have := congrFun (congrFun this s) t
  simp only [Matrix.add_apply, Matrix.sum_apply, Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, Subring.coe_add, Subring.coe_mul,
    AddSubmonoidClass.coe_finset_sum] at this ⊢
  exact this

variable {F F' : Amb.Hm Y Y} (hF : Amb.Mp F) {t : Fin n → ℚ_[q]} (ht : ∀ s, ‖t s‖ ≤ (q : ℝ)⁻¹)
  (hs : ∀ x, HasSum (fun a => Y.dp (fun s => algebraMap _ _ (t s)) a * F (mon (fun ν => Y.X.D ν) a x)) (F' x))
include hs
theorem translate_coordinate_eq_add (ν) : F' (Y.X.y ν) = F (Y.X.y ν) + algebraMap _ _ (t ν) := by
  classical
  have c := h.rules.1.com.2.1
  have dy := fun μ => (h.rules.1.base.2 μ).2.2.2 ν
  have ne : (0 : Fin n → ℕ) ≠ Pi.single ν 1 := fun e => by simpa using congrFun e ν
  refine ((hs _).unique (hasSum_sum_of_ne_finset_zero (s := {0, Pi.single ν 1}) fun a ha => ?_)).trans ?_
  swap
  · rw [Finset.sum_pair ne, ← zero_add (Pi.single ν 1), mon_succ c, mon_zero, mon_zero, dy, dp_alg, dp_alg, zero_add, dq, dq,
      Finset.prod_eq_single (f := fun s => t s ^ (Pi.single ν 1 : Fin n → ℕ) s) ν (fun b _ e => by simp [e]) (by simp),
      Finset.prod_eq_single (f := fun s => ((Pi.single ν 1 : Fin n → ℕ) s).factorial) ν (fun b _ e => by simp [e]) (by simp)]
    simp [Algebra.algebraMap_eq_smul_one]
  · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ha
    obtain ⟨s, hs⟩ := Function.ne_iff.1 ha.1
    by_cases e : s = ν
    · subst e
      obtain ⟨a, rfl⟩ := split hs
      obtain ⟨r, hr⟩ := Function.ne_iff.1 (show a ≠ 0 from fun e => ha.2 (by rw [e, zero_add]))
      rw [mon_succ c, mon_kill c (fun _ => map_zero _) hr (by simp [dy]), map_zero, mul_zero]
    · rw [mon_kill c (fun _ => map_zero _) hs (by simp [dy, e]), map_zero, mul_zero]
include hF ht
theorem norm_translate_sub_lt_one {x} (hx : ‖x‖ ≤ 1) : ‖F' x - F x‖ < 1 := by
  classical
  rw [← (hs x).tsum_eq, (hs x).summable.tsum_eq_add_tsum_ite 0, mon_zero, dp_alg, show dq t 0 = 1 by simp [dq], one_smul, add_sub_cancel_left]
  refine (IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg (Real.sqrt_nonneg _) fun a => ?_).trans_lt (sq1 (q := q))
  split_ifs with e
  · simp
  rw [dp_alg, norm_smul]
  refine (mul_le_of_le_one_right (norm_nonneg _) ((hF.1 _).trans (mon_mem (‖·‖ ≤ 1) (fun s x k => ((h.bd x).2 s).trans k) a hx))).trans
    ((dq_le h.odd.1 ht a).trans (pow_le_of_le_one (Real.sqrt_nonneg _) sq1.le fun z => e (funext fun s => ?_)))
  exact Finset.sum_eq_zero_iff.1 z s (Finset.mem_univ s)
end

end MumfordTateTateForms.LG.LevelRing.S
