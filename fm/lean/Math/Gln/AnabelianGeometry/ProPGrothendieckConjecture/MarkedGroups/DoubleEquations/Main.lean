import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedGroups.DoubleDefs
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedSurfaceWeights.ActionOnDouble.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedSurfaceWeights.CuspGroups.Malnormality
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedSurfaceWeights.Double.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalSurfaceGroups.MaximalProcyclicSubgroups

noncomputable section
namespace ProPGrothendieck.MarkedSurfaceGroups
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions ProPGrothendieck.SurfaceActionWeightCriterion
open AbsoluteGrothendieck.ProcyclicUniformWeights (Cyc)
open AbsoluteGrothendieck.CuspedSurfaceGroupWeights (MarkSys Dbl)
variable {p : ℕ} [Fact p.Prime] (M : MarkedGroupWithDouble p)

def doubleEquations (k : MulAut M.Q) (τ : Fin (M.n + 1) → M.Q) (φ : M.Y.Q → M.Y.Q) : Prop :=
  (∀ z, φ (M.i z) = M.i (k z) ∧ φ (M.i' z) = M.i (τ M.o) * (M.i' (τ M.o))⁻¹ * M.i' (k z) * (M.i (τ M.o) * (M.i' (τ M.o))⁻¹)⁻¹) ∧
    ∀ c, φ (M.t c) = M.i (τ c) * M.t c * (M.i' (τ c))⁻¹ * (M.i (τ M.o) * (M.i' (τ M.o))⁻¹)⁻¹

variable {M} {k k' : MulAut M.Q} {v v' : ℤ_[p]ˣ} {τ τ' : Fin (M.n + 1) → M.Q}

theorem canonical_iff_exists_doubleEquations {φ : MulAut M.Y.Q} : M.IsDoubleOfAut k v φ ↔ Continuous φ ∧ ∃ τ, M.RaisesMarksToPower k v τ ∧ doubleEquations M k τ φ :=
  ⟨fun ⟨h, τ, _, b, rfl, e⟩ => ⟨h, τ, b, e⟩, fun ⟨h, τ, b, e⟩ => ⟨h, τ, _, b, rfl, e⟩⟩

theorem inclusion_eq_conj_of_mem_cyclic {c : Fin (M.n + 1)} {w : M.Q} (h : w ∈ Cyc (M.x c)) : M.i w = M.t c * M.i' w * (M.t c)⁻¹ := by
  obtain ⟨-, -, hi, hi', -, -, -, -, hr, -⟩ := M.dbl
  exact Subgroup.topologicalClosure_minimal (t := M.i.eqLocus ((MulAut.conj (M.t c)).toMonoidHom.comp M.i')) _
    (Subgroup.zpowers_le.2 (hr c)) (isClosed_eq hi ((continuous_const.mul hi').mul continuous_const)) h

theorem loop_power_mem_cyclic (c : Fin (M.n + 1)) (a : Multiplicative ℤ_[p]) : M.u c a ∈ Cyc (M.x c) :=
  (M.lop c).2 ▸ CuspedSurfaceGroupWeights.CuspGroups₂.padicInt_hom_mem_cyc p (M.u c) (M.lop c).1 a

theorem ext_of_doubleEquations {φ ψ : M.Y.Q →* M.Y.Q} (h : Continuous φ) (h' : Continuous ψ) (e : doubleEquations M k τ φ) (e' : doubleEquations M k τ ψ) : φ = ψ := by
  obtain ⟨hP, -, hi, hi', -, -, -, ho, hr, up, -⟩ := M.dbl
  exact (up _ hP (φ.comp M.i) (φ.comp M.i') (fun c => φ (M.t c)) (h.comp hi) (h.comp hi') (by simp only [ho, map_one])
    fun c => by simp only [MonoidHom.comp_apply, hr c, map_mul, map_inv]).unique ⟨h, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
    ⟨h', fun z => (e'.1 z).1.trans (e.1 z).1.symm, fun z => (e'.1 z).2.trans (e.1 z).2.symm, fun c => (e'.2 c).trans (e.2 c).symm⟩

theorem map_loop_power_eq_conj (b : M.RaisesMarksToPower k v τ) (c : Fin (M.n + 1)) (a : ℤ_[p]) : k (M.u c (.ofAdd a)) = τ c * M.u c (.ofAdd (v * a)) * (τ c)⁻¹ :=
  CuspedSurfaceGroupWeights.ActionOnDouble.padicInt_continuous_hom_ext_one p (k.toMonoidHom.comp (M.u c)) ((MulAut.conj (τ c)).toMonoidHom.comp ((M.u c).comp (CuspedSurfaceGroupWeights.CuspGroups₂.padicMulHom p v)))
    (b.1.comp (M.lop c).1) ((continuous_const.mul ((M.lop c).1.comp (CuspedSurfaceGroupWeights.CuspGroups₂.padicMulHom_cont p v))).mul continuous_const) (by
      show k (M.u c (.ofAdd 1)) = τ c * M.u c (.ofAdd ((v : ℤ_[p]) * 1)) * (τ c)⁻¹
      rw [(M.lop c).2, mul_one, b.2]) a

theorem conjugator_twist_eq_of_actsOnSecondHomologyBy (b : M.RaisesMarksToPower k v τ) (b' : M.RaisesMarksToPower k v' τ') (c : Fin (M.n + 1)) :
    M.i (τ c) * M.t c * (M.i' (τ c))⁻¹ = M.i (τ' c) * M.t c * (M.i' (τ' c))⁻¹ := by
  obtain ⟨h1, -, h3⟩ := CuspedSurfaceGroupWeights.CuspGroups₂.cusp_main_of p (CuspedSurfaceGroupWeights.SurfaceGroupDouble.dbl_main p) M.Y.odd M.Q _ _ _ _ _ M.pro M.mk'
  have e : (τ' c)⁻¹ * τ c * M.u c (.ofAdd v) * ((τ' c)⁻¹ * τ c)⁻¹ = M.u c (.ofAdd v') := by
    have := (b.2 c).symm.trans (b'.2 c)
    calc _ = (τ' c)⁻¹ * (τ c * M.u c (.ofAdd v) * (τ c)⁻¹) * τ' c := by group
      _ = _ := by rw [this]; group
  have r := inclusion_eq_conj_of_mem_cyclic (h3 c c ((τ' c)⁻¹ * τ c) _ (fun h => (h1 c).1 (k.injective (by rw [b.2, h, map_one]; group))) (loop_power_mem_cyclic c _) (e ▸ loop_power_mem_cyclic c _)).2
  rw [map_mul, map_mul, map_inv, map_inv, inv_mul_eq_iff_eq_mul] at r
  rw [r]; group

theorem doubleEquations_change_conjugators {φ : M.Y.Q → M.Y.Q} (b : M.RaisesMarksToPower k v τ) (b' : M.RaisesMarksToPower k v' τ') (e : doubleEquations M k τ φ) : doubleEquations M k τ' φ := by
  have o := conjugator_twist_eq_of_actsOnSecondHomologyBy b b' M.o
  rw [M.dbl.2.2.2.2.2.2.2.1, mul_one, mul_one] at o
  unfold doubleEquations at e ⊢
  simpa only [o, conjugator_twist_eq_of_actsOnSecondHomologyBy b b'] using e

theorem exists_continuous_doubleEquations (b : M.RaisesMarksToPower k v τ) : ∃ φ : M.Y.Q →* M.Y.Q, Continuous φ ∧ doubleEquations M k τ φ := by
  obtain ⟨hP, -, hi, hi', -, -, -, ho, hr, up, -⟩ := M.dbl
  obtain ⟨φ, ⟨h, h1, h2, h3⟩, -⟩ := up _ hP (M.i.comp k.toMonoidHom)
    ((MulAut.conj (M.i (τ M.o) * (M.i' (τ M.o))⁻¹)).toMonoidHom.comp (M.i'.comp k.toMonoidHom))
    (fun c => M.i (τ c) * M.t c * (M.i' (τ c))⁻¹ * (M.i (τ M.o) * (M.i' (τ M.o))⁻¹)⁻¹) (hi.comp b.1)
    ((continuous_const.mul (hi'.comp b.1)).mul continuous_const) (by simp only [ho]; group) fun c => by
      show M.i (k _) = _ * (_ * M.i' (k _) * _) * _
      simp only [b.2, map_mul, map_inv, inclusion_eq_conj_of_mem_cyclic (loop_power_mem_cyclic c _)]
      group
  exact ⟨φ, h, fun z => ⟨h1 z, h2 z⟩, h3⟩

theorem actsOnSecondHomologyBy_mul (b : M.RaisesMarksToPower k v τ) (b' : M.RaisesMarksToPower k' v' τ') : M.RaisesMarksToPower (k * k') (v * v') fun c => k (τ' c) * τ c :=
  ⟨b.1.comp b'.1, fun c => by
    rw [MulAut.mul_apply, b'.2, map_mul, map_mul, map_inv, map_loop_power_eq_conj b, Units.val_mul]; group⟩

theorem actsOnSecondHomologyBy_inv (b : M.RaisesMarksToPower k v τ) : M.RaisesMarksToPower k⁻¹ v⁻¹ fun c => k⁻¹ (τ c)⁻¹ :=
  ⟨(Continuous.homeoOfEquivCompactToT2 (f := k.toEquiv) b.1).symm.continuous, fun c => k.injective (by
    simp only [map_mul, map_inv, MulAut.apply_inv_self, map_loop_power_eq_conj b, Units.mul_inv, (M.lop c).2]; group)⟩

theorem doubleEquations_comp {φ φ' : M.Y.Q →* M.Y.Q} (e : doubleEquations M k τ φ) (e' : doubleEquations M k' τ' φ') : doubleEquations M (k * k') (fun c => k (τ' c) * τ c) (φ.comp φ') := by
  refine ⟨fun z => ⟨?_, ?_⟩, fun c => ?_⟩ <;>
    simp only [MonoidHom.comp_apply, MulAut.mul_apply, e'.1, e'.2, e.1, e.2, map_mul, map_inv]
  all_goals group

theorem doubleEquations_id : doubleEquations M 1 (fun _ => 1) (MonoidHom.id _) := ⟨fun z => by simp, fun c => by simp⟩

theorem exists_double_automorphism (b : M.RaisesMarksToPower k v τ) : ∃ φ, M.IsDoubleOfAut k v φ := by
  obtain ⟨φ, h, e⟩ := exists_continuous_doubleEquations b
  obtain ⟨ψ, h', e'⟩ := exists_continuous_doubleEquations (actsOnSecondHomologyBy_inv b)
  refine ⟨MonoidHom.toMulEquiv φ ψ (ext_of_doubleEquations (h'.comp h) continuous_id ?_ doubleEquations_id) (ext_of_doubleEquations (h.comp h') continuous_id ?_ doubleEquations_id), canonical_iff_exists_doubleEquations.2 ⟨h, τ, b, e⟩⟩
  · simpa only [inv_mul_cancel, map_inv, mul_inv_cancel] using doubleEquations_comp e' e
  · simpa only [inv_mul_cancel, MulAut.apply_inv_self, mul_inv_cancel] using doubleEquations_comp e e'

theorem double_automorphism_unique {φ ψ : MulAut M.Y.Q} (h : M.IsDoubleOfAut k v φ) (h' : M.IsDoubleOfAut k v' ψ) : φ = ψ := by
  obtain ⟨c, τ, b, e⟩ := canonical_iff_exists_doubleEquations.1 h
  obtain ⟨c', τ', b', e'⟩ := canonical_iff_exists_doubleEquations.1 h'
  exact MulEquiv.toMonoidHom_injective (ext_of_doubleEquations (φ := φ.toMonoidHom) (ψ := ψ.toMonoidHom) c c' (doubleEquations_change_conjugators b b' e) e')

theorem double_automorphism_conj (q : M.Q) : M.IsDoubleOfAut (MulAut.conj q) 1 (MulAut.conj (M.i q)) :=
  canonical_iff_exists_doubleEquations.2 ⟨(continuous_const.mul continuous_id).mul continuous_const, fun _ => q,
    ⟨(continuous_const.mul continuous_id).mul continuous_const, fun c => by rw [Units.val_one, (M.lop c).2]; rfl⟩,
    fun z => by simp only [MulAut.conj_apply, map_mul, map_inv, true_and]; group, fun c => by rw [MulAut.conj_apply]; group⟩

theorem double_automorphism_mul {φ ψ : MulAut M.Y.Q} (h : M.IsDoubleOfAut k v φ) (h' : M.IsDoubleOfAut k' v' ψ) : M.IsDoubleOfAut (k * k') (v * v') (φ * ψ) := by
  obtain ⟨c, τ, b, e⟩ := canonical_iff_exists_doubleEquations.1 h
  obtain ⟨c', τ', b', e'⟩ := canonical_iff_exists_doubleEquations.1 h'
  exact canonical_iff_exists_doubleEquations.2 ⟨c.comp c', _, actsOnSecondHomologyBy_mul b b', doubleEquations_comp (φ := φ.toMonoidHom) (φ' := ψ.toMonoidHom) e e'⟩

theorem actsOnSecondHomologyBy_of_double_automorphism {φ : MulAut M.Y.Q} (h : M.IsDoubleOfAut k v φ) : NodalSurfaceGroup.ActsOnSecondHomologyBy p (tp M.Y.a) (tp M.Y.b) φ v := by
  obtain ⟨c, τ, b, e⟩ := canonical_iff_exists_doubleEquations.1 h
  exact CuspedSurfaceGroupWeights.ActionOnDouble.double_form_comp_eq_mul p M.dbl M.mk' (fun h => M.one (by omega)) M.u (fun c => (M.lop c).1) (fun c => (M.lop c).2) k.toMonoidHom v
    (fun c => ⟨_, b.2 c⟩) φ.toMonoidHom c (fun z => (e.1 z).1) ⟨_, fun z => (e.1 z).2⟩
    fun c => ⟨τ c, (τ c)⁻¹ * τ M.o, (τ M.o)⁻¹, (e.2 c).trans (by simp only [map_mul, map_inv]; group)⟩

theorem actsOnSecondHomologyBy_scalar_unique (b : M.RaisesMarksToPower k v τ) (b' : M.RaisesMarksToPower k v' τ') : v' = v := by
  obtain ⟨φ, h⟩ := exists_double_automorphism b
  obtain ⟨ψ, h'⟩ := exists_double_automorphism b'
  obtain rfl := double_automorphism_unique h h'
  have S := M.dbl.2.1
  obtain ⟨l, hl, e⟩ := MM.exists_isHom_of_isAbelianPPowerBasis p (MM.gen_of_surf p S) fun _ => 1
  obtain ⟨m, hm, n⟩ := CuspedSurfaceGroupWeights.ActionOnDouble.phi_nondeg p S hl _ ((e (.inl ⟨0, by have := S.1; omega⟩)).trans_ne one_ne_zero)
  exact Units.ext (mul_right_cancel₀ n ((actsOnSecondHomologyBy_of_double_automorphism h' m l hm hl).symm.trans (actsOnSecondHomologyBy_of_double_automorphism h m l hm hl)))

theorem proTwoSectionsEllipticCurve_holds₄ : DoubleOfMapProperties := by
  intro p _ M
  refine ⟨double_automorphism_conj, fun k v => ⟨fun τ b => ⟨?_, fun _ _ => actsOnSecondHomologyBy_scalar_unique b⟩, fun φ h => ⟨actsOnSecondHomologyBy_of_double_automorphism h, ?_, fun _ _ _ => double_automorphism_mul h, ?_, ?_⟩⟩⟩
  · obtain ⟨φ, h⟩ := exists_double_automorphism b
    exact ⟨φ, h, fun _ h' => double_automorphism_unique h' h⟩
  · obtain ⟨-, τ, b, -⟩ := canonical_iff_exists_doubleEquations.1 h
    obtain ⟨ψ, h'⟩ := exists_double_automorphism (actsOnSecondHomologyBy_inv b)
    have o := double_automorphism_conj (M := M) 1
    have e := double_automorphism_mul h h'
    rw [mul_inv_cancel] at e
    simp only [map_one] at o
    rwa [← eq_inv_of_mul_eq_one_right (double_automorphism_unique e o)]
  · rintro d rfl
    obtain ⟨-, τ, -, e⟩ := canonical_iff_exists_doubleEquations.1 h
    have hr := M.dbl.2.2.2.2.2.1
    obtain rfl : k = MulAut.conj (M.r d) := MulEquiv.ext fun z => by
      simpa only [MulAut.conj_apply, map_mul, map_inv, hr] using congrArg M.r (e.1 z).1.symm
    refine ⟨M.r d, eq_of_inv_mul_eq_one (NodalSurfaceGroup.as_center M.dbl.1 M.dbl.2.1 fun s => ?_), rfl⟩
    have := DFunLike.congr_fun (double_automorphism_unique h (double_automorphism_conj _)) s
    simp only [MulAut.conj_apply] at this
    calc _ = d⁻¹ * (d * s * d⁻¹) * M.i (M.r d) := by group
      _ = _ := by rw [this]; group
  · rintro τ' _ b' rfl
    obtain ⟨-, τ, b, e⟩ := canonical_iff_exists_doubleEquations.1 h
    exact ⟨fun z => ((doubleEquations_change_conjugators b b' e).1 z).2, (doubleEquations_change_conjugators b b' e).2⟩
end ProPGrothendieck.MarkedSurfaceGroups
