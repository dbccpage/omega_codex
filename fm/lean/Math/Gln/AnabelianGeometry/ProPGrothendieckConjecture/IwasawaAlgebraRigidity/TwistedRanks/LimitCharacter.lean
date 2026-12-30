import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IwasawaAlgebraRigidity.PlacesStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.RestrictedRamification.DecompositionGroups.KummerClass
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.RestrictedRamification.DecompositionGroups.Part02

noncomputable section
namespace ProPGrothendieck.FreeQuotientUniqueCurveFinGen
open Multiplicative ProPGrothendieck.MeasureValuedCocycles ProPGrothendieck.RestrictedRamification ProPGrothendieck.RestrictedRamification.B
variable {p : ℕ} [hp : Fact p.Prime]
theorem a2_z (x : ℤ_[p]) : PadicInt.toZMod x = 0 ↔ (p : ℤ_[p]) ∣ x := by
  rw [← Ideal.mem_span_singleton, ← PadicInt.maximalIdeal_eq_span_p, ← PadicInt.ker_toZMod, RingHom.mem_ker]
theorem a2_ball (j : ℕ) (y : ℤ_[p]) : {x : ℤ_[p] | (p : ℤ_[p]) ^ j ∣ x - y} = Metric.closedBall y ((p : ℝ) ^ (-j : ℤ)) := Set.ext fun x => by
  rw [mem_closedBall_iff_norm, PadicInt.norm_le_pow_iff_mem_span_pow, Ideal.mem_span_singleton]; rfl
theorem a2_op (j : ℕ) : IsOpen {x : ℤ_[p] | (p : ℤ_[p]) ^ j ∣ x} := by
  have := a2_ball j (0 : ℤ_[p])
  simp only [sub_zero] at this
  exact this ▸ IsUltrametricDist.isOpen_closedBall _ (zpow_ne_zero _ (Nat.cast_ne_zero.2 hp.out.ne_zero))
theorem a2_w (n j : ℕ) : p ^ n • invPrimePowClass p (j + n) = invPrimePowClass p j := by
  refine (map_nsmul (Submodule.mkQ _) _ _).symm.trans (congrArg Submodule.Quotient.mk ?_)
  have : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.2 hp.out.ne_zero
  rw [nsmul_eq_mul, Nat.cast_pow, pow_add]
  field_simp
variable (p) in
def a2_i : Multiplicative (ZMod p) →* Multiplicative (PadicQuotientModule p) := (ZMod.lift p ⟨zmultiplesHom _ (invPrimePowClass p 1), by rw [zmultiplesHom_apply, zsmul_invPrimePowClass_eq_zero_iff, pow_one]⟩).toMultiplicative
theorem modPInclusion_toZMod (x : ℤ_[p]) : a2_i p (ofAdd (PadicInt.toZMod x)) = ofAdd (x • invPrimePowClass p 1) := by
  obtain ⟨k, e⟩ := ZMod.intCast_surjective (PadicInt.toZMod x)
  rw [← e]
  refine congrArg ofAdd ((ZMod.lift_coe p _ k).trans ?_)
  rw [zmultiplesHom_apply, ← Int.cast_smul_eq_zsmul ℤ_[p], ← sub_eq_zero, ← sub_smul, smul_invPrimePowClass_eq_zero_iff, pow_one, ← a2_z, map_sub, map_intCast, e, sub_self]
theorem modPInclusion_injective : Function.Injective (a2_i p) := (injective_iff_map_eq_one _).2 fun x h => by
  obtain ⟨y, e⟩ := ZMod.ringHom_surjective (PadicInt.toZMod (p := p)) x.toAdd
  rw [← ofAdd_toAdd x, ← e] at h ⊢
  rw [modPInclusion_toZMod, ofAdd_eq_one, smul_invPrimePowClass_eq_zero_iff, pow_one, ← a2_z] at h
  rw [h]; rfl
omit hp in
theorem a2_div {X : Type} [CommGroup X] (f : {x : X | x ^ p = 1}.Finite) {c : X} (h : ∀ n, ∃ d, d ^ p ^ n = c) : ∃ d, d ^ p = c ∧ ∀ n, ∃ e, e ^ p ^ n = d := by
  by_contra! o
  choose! k hk using o
  obtain ⟨d, e⟩ := h 1
  have : {x : X | x ^ p = c}.Finite := (f.image (· * d)).subset fun x m => ⟨x / d, by simp [div_pow, show x ^ p = c from m, ← e], by simp⟩
  obtain ⟨n, b⟩ := (this.image k).bddAbove
  obtain ⟨y, u⟩ := h (n + 1)
  rw [pow_succ, pow_mul] at u
  obtain ⟨i, v⟩ := Nat.exists_eq_add_of_le' (b ⟨_, u, rfl⟩)
  exact hk _ u (y ^ p ^ i) (by rw [← pow_mul, ← pow_add, ← v])
variable {A : Type} [Group A] [TopologicalSpace A] [IsTopologicalGroup A]
variable (p A) in
def a2_X : Subgroup (A →* Multiplicative (PadicQuotientModule p)) where
  carrier := {c | IsOpen (c.ker : Set A)}
  mul_mem' {a b} u v := Subgroup.isOpen_mono (H₁ := a.ker ⊓ b.ker) (fun x m => by rw [MonoidHom.mem_ker, MonoidHom.mul_apply, m.1, m.2, mul_one]) (u.inter v)
  one_mem' := by simp
  inv_mem' {a} u := Subgroup.isOpen_mono (H₁ := a.ker) (fun x m => by rw [MonoidHom.mem_ker, MonoidHom.inv_apply, m, inv_one]) u
variable (p A) in
def a2_L (n : ℕ) : Subgroup (A →* Multiplicative (ZMod p)) := ((a2_X p A).map (powMonoidHom (p ^ n))).comap (MonoidHom.compHom (a2_i p))
theorem a2_m {n} {β : A →* Multiplicative (ZMod p)} : β ∈ a2_L p A n ↔ ∃ c : A →* Multiplicative (PadicQuotientModule p), IsOpen (c.ker : Set A) ∧ ∀ u, c u ^ p ^ n = a2_i p (β u) :=
  exists_congr fun _ => and_congr .rfl MonoidHom.ext_iff
omit [IsTopologicalGroup A] in
def a2_r (κ : A →ₜ* Multiplicative ℤ_[p]) : A →* Multiplicative (ZMod p) := (PadicInt.toZMod (p := p)).toAddMonoidHom.toMultiplicative.comp κ.toMonoidHom
omit [IsTopologicalGroup A] in
theorem a2_r1 (κ : A →ₜ* Multiplicative ℤ_[p]) (u) : a2_r κ u = 1 ↔ (p : ℤ_[p]) ∣ (κ u).toAdd := a2_z _
omit [IsTopologicalGroup A] in
theorem a2_rc (κ : A →ₜ* Multiplicative ℤ_[p]) : a2_r κ ∈ ContinuousCharactersModN p A := by
  show IsOpen _
  convert (a2_op 1).preimage (continuous_toAdd.comp κ.continuous) using 1
  exact Set.ext fun u => (a2_r1 κ u).trans (by rw [pow_one]; rfl)
theorem reduction_mem_liftableCharacters (κ : A →ₜ* Multiplicative ℤ_[p]) (n) : a2_r κ ∈ a2_L p A n := by
  refine a2_m.2 ⟨(LinearMap.toSpanSingleton ℤ_[p] _ (invPrimePowClass p (1 + n))).toAddMonoidHom.toMultiplicative.comp κ.toMonoidHom, ?_, fun u => Eq.trans ?_ (modPInclusion_toZMod (κ u).toAdd).symm⟩
  · convert (a2_op (1 + n)).preimage (continuous_toAdd.comp κ.continuous) using 1
    exact Set.ext fun u => smul_invPrimePowClass_eq_zero_iff _ _
  · exact congrArg ofAdd ((smul_comm (p ^ n) (κ u).toAdd _).trans (congrArg _ (a2_w n 1)))
theorem a2_lim (f : (ContinuousCharactersModN p A).Finite) {β} (h : ∀ n, β ∈ a2_L p A n) : ∃ z : A →ₜ* Multiplicative ℤ_[p], a2_r z = β := by
  have t : {x : a2_X p A | x ^ p = 1}.Finite := ((f.image (a2_i p).comp).preimage Subtype.val_injective.injOn).subset fun x m => by
    have : ∀ u, x.1 u ∈ (a2_i p).range := fun u => by
      obtain ⟨i, e⟩ := exists_eq_nsmul_invPrimePowClass (n := 1) (t := (x.1 u).toAdd) (by rw [pow_one]; exact DFunLike.congr_fun (congrArg Subtype.val m) u)
      exact ⟨_, (modPInclusion_toZMod (i : ℤ_[p])).trans (by rw [Nat.cast_smul_eq_nsmul, ← e]; rfl)⟩
    choose g e using this
    refine ⟨.mk' g fun a b => modPInclusion_injective (by rw [map_mul, e, e, e, map_mul]), ?_, MonoidHom.ext e⟩
    exact Subgroup.isOpen_mono (H₁ := x.1.ker) (fun u o => modPInclusion_injective ((e u).trans (o.trans (map_one _).symm))) x.2
  obtain ⟨c0, b0, e0⟩ := h 0
  have g0 : ∀ n, ∃ d : a2_X p A, d ^ p ^ n = ⟨c0, b0⟩ := fun n => (h n).elim fun d o => ⟨⟨d, o.1⟩, Subtype.ext (o.2.trans (e0.symm.trans (by simp)))⟩
  choose F F1 F2 using fun c : {c : a2_X p A // ∀ n, ∃ d, d ^ p ^ n = c} => a2_div t c.2
  let s : ℕ → {c : a2_X p A // ∀ n, ∃ d, d ^ p ^ n = c} := Nat.rec ⟨_, g0⟩ fun _ c => ⟨F c, F2 c⟩
  let c : ℕ → A → PadicQuotientModule p := fun i u => ((s i).1.1 u).toAdd
  have c1 : ∀ i u, p • c (i + 1) u = c i u := fun i u => DFunLike.congr_fun (congrArg Subtype.val (F1 (s i))) u
  have c0' : ∀ u, ofAdd (c 0 u) = a2_i p (β u) := fun u => show c0 u = _ by simpa using DFunLike.congr_fun e0 u
  have c2 : ∀ i u, p ^ (i + 1) • c i u = 0 := fun i u => by
    induction i with
    | zero => exact (congrArg (· ^ p ^ 1) (c0' u)).trans (by rw [← map_pow, pow_one, multiplicative_zmod_pow_self, map_one])
    | succ i o => rw [pow_succ, mul_smul, c1, o]
  have : ∀ u, ∃ z : ℤ_[p], ∀ i, z • invPrimePowClass p (i + 1) = c i u := fun u => by
    have k : ∀ i, ∃ y, {z : ℤ_[p] | z • invPrimePowClass p (i + 1) = c i u} = {x | (p : ℤ_[p]) ^ (i + 1) ∣ x - y} := fun i => by
      obtain ⟨y, e⟩ := exists_eq_nsmul_invPrimePowClass (c2 i u)
      exact ⟨y, Set.ext fun x => by rw [Set.mem_ofPred, Set.mem_ofPred, ← smul_invPrimePowClass_eq_zero_iff, sub_smul, sub_eq_zero, e, Nat.cast_smul_eq_nsmul]⟩
    have cl : ∀ i, IsClosed {z : ℤ_[p] | z • invPrimePowClass p (i + 1) = c i u} := fun i => (k i).elim fun y e => by rw [e, a2_ball]; exact Metric.isClosed_closedBall
    simpa [Set.Nonempty] using IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed (fun i => {z : ℤ_[p] | z • invPrimePowClass p (i + 1) = c i u}) (fun i z (e : _ = _) => show _ = _ by
      rw [← c1, ← e, smul_comm, ← a2_w 1 (i + 1), pow_one]) (fun i => (k i).elim fun y e => ⟨y, e.ge (by simp)⟩) (cl 0).isCompact cl
  choose z hz using this
  have sm : ∀ ε > 0, ∃ i, ∀ x : ℤ_[p], x • invPrimePowClass p (i + 1) = 0 → ‖x‖ < ε := fun ε o => by
    obtain ⟨i, e⟩ := PadicInt.exists_pow_neg_lt p o
    exact ⟨i, fun x u => ((PadicInt.norm_le_pow_iff_mem_span_pow x i).2 (Ideal.mem_span_singleton.2 ((pow_dvd_pow _ i.le_succ).trans ((smul_invPrimePowClass_eq_zero_iff _ _).1 u)))).trans_lt e⟩
  let y : A →* Multiplicative ℤ_[p] := .mk' (fun u => ofAdd (z u)) fun a b => congrArg ofAdd (eq_of_forall_dist_le fun ε o => (sm ε o).elim fun i e => (dist_eq_norm _ _).trans_le (e _ (by
    rw [sub_smul, sub_eq_zero]
    exact (hz _ i).trans ((map_mul (s i).1.1 a b).trans ((congrArg₂ (· + ·) (hz a i) (hz b i)).symm.trans (add_smul (z a) (z b) (invPrimePowClass p (i + 1))).symm)))).le)
  refine ⟨⟨y, continuous_of_continuousAt_one y (Metric.continuousAt_iff'.2 fun ε o => (sm ε o).elim fun i e => ?_)⟩, MonoidHom.ext fun u => modPInclusion_injective ((modPInclusion_toZMod (z u)).trans ((congrArg ofAdd (hz u 0)).trans (c0' u)))⟩
  filter_upwards [(s i).1.2.mem_nhds (one_mem (s i).1.1.ker)] with u m
  rw [map_one]
  exact (dist_zero_right (z u)).trans_lt (e _ ((hz u i).trans m))
end ProPGrothendieck.FreeQuotientUniqueCurveFinGen
