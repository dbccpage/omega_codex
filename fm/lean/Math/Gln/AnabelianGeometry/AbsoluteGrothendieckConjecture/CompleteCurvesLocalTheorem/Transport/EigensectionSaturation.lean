import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.EigensectionClasses.Basic
import Mathlib.RingTheory.Filtration
import Mathlib.RingTheory.PowerSeries.Inverse

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Tr
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.W71.Ch PowerSeries
noncomputable section
variable {CC : Type} [NontriviallyNormedField CC] [CharZero CC] {R : ℕ}
  {T : Matrix (Fin R) (Fin R) (PowerSeries CC)} {N : Submodule (PowerSeries CC) (Fin R → PowerSeries CC)}
local notation "s" => (PowerSeries.X : PowerSeries CC)

def tr_Th (T : Matrix (Fin R) (Fin R) (PowerSeries CC)) : (Fin R → PowerSeries CC) →+ (Fin R → PowerSeries CC) :=
  AddMonoidHom.mk' (ThetaConnection T) (thetaOperator_add T)

theorem tr_Th_smul (f : PowerSeries CC) (w : Fin R → PowerSeries CC) :
    tr_Th T (f • w) = (s * derivative (R := CC) f) • w + f • tr_Th T w := funext fun i => thetaOperator_smul₂ T f w i

def tr_St (T : Matrix (Fin R) (Fin R) (PowerSeries CC)) (N : Submodule (PowerSeries CC) (Fin R → PowerSeries CC)) :
    Prop := ∀ u ∈ N, ∃ u' ∈ N, tr_Th T u - u = s • u'

theorem tr_St_span {n : ℕ} (w : Fin n → Fin R → PowerSeries CC) (x : Fin n → CC)
    (hw : ∀ f i, ThetaConnection T (w f) i = (1 + C (x f) * s) * w f i) : tr_St T (Submodule.span _ (Set.range w)) := by
  intro u hu
  obtain ⟨g, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 hu
  refine ⟨∑ f, (derivative (R := CC) (g f) + g f * C (x f)) • w f,
    Submodule.sum_mem _ fun f _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨f, rfl⟩), ?_⟩
  rw [map_sum, Finset.smul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [tr_Th_smul]
  funext i
  have : tr_Th T (w f) i = _ := hw f i
  simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, this]
  ring

theorem tr_St_mem (hN : tr_St T N) {u : Fin R → PowerSeries CC} (hu : u ∈ N) : tr_Th T u ∈ N := by
  obtain ⟨u', h1, h2⟩ := hN u hu
  rw [eq_add_of_sub_eq h2]
  exact N.add_mem (N.smul_mem _ h1) hu

theorem tr_pole (hN : tr_St T N) (k : ℕ) {v : Fin R → PowerSeries CC} (hv : s ^ (k + 1) • v ∈ N) :
    s ^ k • (tr_Th T v + (k : PowerSeries CC) • v) ∈ N := by
  obtain ⟨u', h1, h2⟩ := hN _ hv
  convert h1 using 1
  funext i
  have h3 := congrFun h2 i
  rw [tr_Th_smul, Derivation.leibniz_pow, derivative_X] at h3
  simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, nsmul_eq_mul, Nat.add_sub_cancel] at h3 ⊢
  refine mul_left_cancel₀ X_ne_zero ?_
  rw [← h3]
  push_cast
  ring

theorem tr_sat_pow {c : PowerSeries CC} (hc : c ≠ 0) {v : Fin R → PowerSeries CC} (hv : c • v ∈ N) :
    ∃ k, s ^ k • v ∈ N := by
  obtain ⟨k, u, hu⟩ := IsDiscreteValuationRing.associated_pow_irreducible hc (X_irreducible (R := CC))
  exact ⟨k, by rw [← hu, mul_comm, mul_smul]; exact N.smul_mem _ hv⟩

theorem tr_idem {B : Matrix (Fin R) (Fin R) (PowerSeries CC)} (hT : (1 - T) * T = s • B)
    (v : Fin R → PowerSeries CC) : ∃ v', tr_Th T (tr_Th T v - v) = s • v' := by
  refine ⟨(fun i => derivative (R := CC) ((tr_Th T v - v) i)) + T.mulVec (fun i => derivative (R := CC) (v i)) - B.mulVec v, ?_⟩
  have e1 : ∀ u, tr_Th T u = s • (fun i => derivative (R := CC) (u i)) + T.mulVec u := fun u => rfl
  have e2 : T.mulVec v - T.mulVec (T.mulVec v) = s • B.mulVec v := by
    rw [← Matrix.smul_mulVec, ← hT, ← Matrix.mulVec_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec]
  rw [e1 (tr_Th T v - v), smul_sub, smul_add, ← e2, Matrix.mulVec_sub, e1 v, Matrix.mulVec_add, Matrix.mulVec_smul]
  abel

theorem tr_sat (hN : tr_St T N) {B : Matrix (Fin R) (Fin R) (PowerSeries CC)} (hT : (1 - T) * T = s • B)
    {c : PowerSeries CC} (hc : c ≠ 0) {v : Fin R → PowerSeries CC} (hv : c • v ∈ N) : s • v ∈ N := by
  have up : ∀ (k : ℕ) (v : Fin R → PowerSeries CC), s ^ k • v ∈ N → s ^ (k + 1) • v ∈ N := fun k v h => by
    rw [pow_succ', mul_smul]; exact N.smul_mem _ h
  have step : ∀ K : ℕ, (∀ v, s ^ (K + 3) • v ∈ N → s ^ (K + 2) • v ∈ N) →
      ∀ v, s ^ (K + 2) • v ∈ N → s ^ (K + 1) • v ∈ N := by
    intro K ih v hv
    obtain ⟨v', hv'⟩ := tr_idem hT v
    have h1 := tr_pole hN (K + 1) hv
    have h2 := up _ _ (tr_pole hN K h1)
    have e : s • v' = (tr_Th T (tr_Th T v + ((K + 1 : ℕ) : PowerSeries CC) • v) + (K : PowerSeries CC) •
        (tr_Th T v + ((K + 1 : ℕ) : PowerSeries CC) • v)) - ((2 * K + 2 : ℕ) : PowerSeries CC) •
        (tr_Th T v + ((K + 1 : ℕ) : PowerSeries CC) • v) + (((K + 2) * (K + 1) : ℕ) : PowerSeries CC) • v := by
      rw [← hv']
      simp only [Nat.cast_smul_eq_nsmul, map_add, map_sub, map_nsmul]
      module
    have h3 : s ^ (K + 3) • v' ∈ N := by
      rw [pow_succ, mul_smul, e, smul_add, smul_sub, smul_comm _ ((2 * K + 2 : ℕ) : PowerSeries CC),
        smul_comm _ (((K + 2) * (K + 1) : ℕ) : PowerSeries CC)]
      exact N.add_mem (N.sub_mem (up _ _ h2) (N.smul_mem _ (up _ _ h1))) (N.smul_mem _ hv)
    have h4 := ih v' h3
    rw [pow_succ, mul_smul, e, smul_add, smul_sub, smul_comm _ ((2 * K + 2 : ℕ) : PowerSeries CC),
      smul_comm _ (((K + 2) * (K + 1) : ℕ) : PowerSeries CC),
      N.add_mem_iff_right (N.sub_mem h2 (N.smul_mem _ h1))] at h4
    have h5 := N.smul_mem (C ((((K + 2) * (K + 1) : ℕ) : CC)⁻¹)) h4
    rwa [smul_smul, ← map_natCast (C : CC →+* _), ← map_mul, inv_mul_cancel₀ (Nat.cast_ne_zero.2 (by positivity)),
      map_one, one_smul] at h5
  let ch : ℕ →o Submodule (PowerSeries CC) (Fin R → PowerSeries CC) :=
    ⟨fun k => N.comap (LinearMap.lsmul _ _ (s ^ k)), monotone_nat_of_le_succ fun k v h => up k v h⟩
  obtain ⟨K0, hK0⟩ := monotone_stabilizes_iff_noetherian.2 inferInstance ch
  have all : ∀ (m K : ℕ), K0 ≤ K + m → ∀ v, s ^ (K + 2) • v ∈ N → s ^ (K + 1) • v ∈ N := by
    intro m
    induction m with
    | zero =>
      intro K hK v h
      have : v ∈ ch (K + 2) := h
      rw [← hK0 _ (by omega), hK0 (K + 1) (by omega)] at this
      exact this
    | succ m ih => exact fun K hK => step K (ih (K + 1) (by omega))
  obtain ⟨k, hk⟩ := tr_sat_pow hc hv
  have : ∀ k, s ^ (k + 1) • v ∈ N → s • v ∈ N := fun k => by
    induction k with
    | zero => simp
    | succ k ih => exact fun h => ih (all K0 k (by omega) v h)
  exact this k (up k v hk)

theorem tr_nopole (hN : tr_St T N) {v : Fin R → PowerSeries CC} (hv : s • v ∈ N) {x : CC}
    (he : tr_Th T v - (1 + C x * s) • v ∈ N) : v ∈ N := by
  have h1 := tr_pole hN 0 (v := v) (by simpa using hv)
  rw [pow_zero, one_smul, Nat.cast_zero, zero_smul, add_zero] at h1
  have h2 := N.sub_mem (N.sub_mem h1 he) (N.smul_mem (C x) hv)
  rwa [add_smul, one_smul, mul_smul, sub_sub_cancel, add_sub_cancel_right] at h2

theorem tr_krull {v : Fin R → PowerSeries CC} (hv : ∀ k : ℕ, ∃ u ∈ N, ∃ v', v = u + s ^ (k + 1) • v') : v ∈ N := by
  have h := Ideal.iInf_pow_smul_eq_bot_of_isLocalRing (M := (Fin R → PowerSeries CC) ⧸ N) (Ideal.span {s})
    (Ideal.span_singleton_ne_top X_irreducible.not_isUnit)
  rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mem_bot (PowerSeries CC), ← h, Submodule.mem_iInf]
  intro k
  obtain ⟨u, hu, v', rfl⟩ := hv k
  rw [Submodule.Quotient.mk_add, (Submodule.Quotient.mk_eq_zero N).2 hu, zero_add, pow_succ, mul_smul,
    Submodule.Quotient.mk_smul]
  exact Submodule.smul_mem_smul (Ideal.pow_mem_pow (Ideal.mem_span_singleton_self _) k) trivial

end
end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Tr
