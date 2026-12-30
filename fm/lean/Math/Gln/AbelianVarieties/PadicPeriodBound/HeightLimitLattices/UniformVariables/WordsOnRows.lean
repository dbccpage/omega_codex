import Gln.AbelianVarieties.PadicPeriodBound.HeightLimitLattices.UniformVariables.LimitCalculus

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace HeightLimitLattices
open AbcFoundations HCone
universe u v
open Setup
variable {R Kd : Type} [Fintype R] [DecidableEq R] [Fintype Kd] {S : Setup R Kd}

theorem comap_eq_of_le {Ω : Type} [Finite Ω] {Y : Setoid Ω} {e : Ω → Ω} (he : Function.Injective e)
    (h : Y ≤ Setoid.comap e Y) : Setoid.comap e Y = Y := by
  refine le_antisymm (fun x y a => ?_) h
  have := ((Set.toFinite {p : Ω × Ω | Y p.1 p.2}).injOn_iff_bijOn_of_mapsTo (f := Prod.map e e) fun p k => h k).1
    (he.prodMap he).injOn
  obtain ⟨p, k, e'⟩ := this.surjOn (show (e x, e y) ∈ {p : Ω × Ω | Y p.1 p.2} from a)
  rwa [← he (congrArg Prod.fst e'), ← he (congrArg Prod.snd e')]

namespace Ka
open Classical in
theorem unif_sym (R₁ : Set R) (f : ∀ j, S.Ω j → R → ℤ) (i : S.LevelPrimeIndex) {Γ : Type} [Fintype Γ] {y : S.Ω i.1 → Γ} (h : Unif y) :
    Unif fun w : S.RowsResiduesBoxes i => (fun r : R₁ => w.1 r - (f i.1 w.2 r : ZMod i.2.1.1), y w.2) :=
  (Unif.prod (f := fun w : S.RowsResiduesBoxes i => fun r : R₁ => w.1 r - (f i.1 w.2 r : ZMod i.2.1.1)) (fun b =>
    (unif_restrict (W := fun _ => ZMod i.2.1.1) (Subtype.val_injective (p := (· ∈ R₁)))).comp_bij
      (Equiv.subRight fun r : R₁ => (f i.1 b r : ZMod i.2.1.1)).bijective) h.ins).ins
open Classical in
theorem wt_rows (R₁ : Set R) : S.W (fun i => R₁ → ZMod i.2.1.1) (∑ _r : R₁, 1) := Wt.pi fun _ => S.wt_P
open Classical in
theorem sym' (Pl : Plain S) (R₁ : Set R) (f : ∀ j, S.Ω j → R → ℤ) {Γ : ℕ → Type} [∀ j, Fintype (Γ j)] (y : ∀ j, S.Ω j → Γ j)
    (hf : ∀ j ω r, |f j ω r| ≤ S.N j) (hy : ∀ᶠ j in (S.U : Filter ℕ), Unif (y j)) {c : ℝ} (hc : S.W (fun i => Γ i.1) c) :
    Sml (sym R₁ f y) ∧ ∀ k, ∀ h ∈ S.BoundedTranslationShearSubgroup, Pl.pt (sym R₁ f y) ∈ Pl.K ∧
      Pl.m k h (Pl.pt (sym R₁ f y)) = Pl.pt (pb k h (sym R₁ f y)) := by
  haveI : ∀ j, Nonempty (Γ j) := fun j => ⟨y j (Classical.arbitrary _)⟩
  refine ⟨HasFewClasses.ker S.tendsto_logScale_index_atTop ((wt_rows R₁).prod hc) _, fun k h hh => ?_⟩
  have u := (ev_F hy).mono fun i a => unif_sym R₁ f i a
  have u' := u.mono fun i a => a.precomp (act_bij k h i)
  have iso : Iso (Pl.m k h) := Pl.mv_iso k h
  have rows := Pl.sys.induct (fun (r : R₁) i (w : S.RowsResiduesBoxes i) => w.1 r - (f i.1 w.2 r : ZMod i.2.1.1))
    (fun (r : R₁) i (w : S.RowsResiduesBoxes i) => (act k h i w).1 r - (f i.1 (act k h i w).2 r : ZMod i.2.1.1)) _
    (.of_unif (u.mono fun i a => a.fst)) (.of_unif (u'.mono fun i a => a.fst)) (fun _ => S.wt_P)
    (fun x x' => x ∈ Pl.K ∧ Pl.m k h x = x') ⟨Pl.cn.1, by simpa using iso.2.1 0 0⟩
    (fun x x' z z' a b => ⟨Pl.cn.2.2 _ a.1 _ b.1, a.2 ▸ b.2 ▸ iso.2.2 x z⟩) fun r =>
      (Pl.atom r (fun j ω => f j ω r) fun j ω => hf j ω r).imp_right fun a => a k h hh
  have par := Pl.party (fun j => Setoid.ker (y j)) (HasFewClasses.ker S.tendsto_logScale_index_atTop hc fun i (w : S.RowsResiduesBoxes i) => y i.1 w.2)
  have e := (Pl.sys.pair _ _ (.of_unif u) (wt_rows R₁) hc).1
  have e' := (Pl.sys.pair _ _ (.of_unif u') (wt_rows R₁) hc).1
  refine ⟨Set.mem_of_eq_of_mem e (Pl.cn.2.2 _ rows.1 _ par.1), (congrArg _ e).trans ((iso.2.2 _ _).trans ?_)⟩
  exact (congrArg₂ _ rows.2 (par.2 k h)).trans e'.symm

variable {R₁ : Set R} {ν : ℕ → R → ℕ}
def vl (j) (ω : S.Ω j) (r : R) : ℤ := (ω.1 r).val
def cell₃ (R₁ : Set R) (hν : ∀ j r, ν j r ∣ S.N j) (j) (ω : S.Ω j) (r : R₁) : Fin (S.N j / ν j r) := hi (hν j r) (ω.1 r)
theorem kap_iff {i : S.LevelPrimeIndex} {w w' : S.RowsResiduesBoxes i} : kap R₁ ν i w w' ↔ ∀ r ∈ R₁,
    w.1 r - (vl _ w.2 r : ZMod _) = w'.1 r - (vl _ w'.2 r : ZMod _) ∧ (w.2.1 r).val / ν i.1 r = (w'.2.1 r).val / ν i.1 r := by
  simp only [vl, Int.cast_natCast]
  exact ⟨fun e r h => Prod.ext_iff.1 (congrFun e ⟨r, h⟩), fun e => funext fun r => Prod.ext_iff.2 (e r r.2)⟩
theorem kap_eq (hν : ∀ j r, ν j r ∣ S.N j) : kap R₁ ν = sym R₁ vl (cell₃ R₁ hν) := funext fun _ => Setoid.ext fun _ _ =>
  kap_iff.trans ⟨fun e => Prod.ext (funext fun r => (e r r.2).1) (funext fun r => Fin.ext (e r r.2).2),
    fun e r h => ⟨congrArg (fun p => p.1 ⟨r, h⟩) e, congrArg (fun p => (p.2 ⟨r, h⟩ : ℕ)) e⟩⟩
theorem kap_one {i : S.LevelPrimeIndex} {w w' : S.RowsResiduesBoxes i} : kap R₁ 1 i w w' ↔ ∀ r ∈ R₁, w.1 r = w'.1 r ∧ w.2.1 r = w'.2.1 r := by
  refine kap_iff.trans (forall₂_congr fun r _ => ?_)
  simp only [Pi.one_apply, Nat.div_one, (ZMod.val_injective _).eq_iff, vl]
  exact and_congr_left fun e => by rw [e, sub_left_inj]
theorem abs_rowValue_le (j) (ω : S.Ω j) (r) : |vl j ω r| ≤ S.N j := by
  rw [vl, Nat.abs_cast]; exact_mod_cast (ZMod.val_lt _).le
open Classical in
theorem unif_Z (R₁ : Set R) (j) : Unif fun (ω : S.Ω j) (r : R₁) => ω.1 r :=
  (unif_fst.comp (unif_restrict (W := fun _ => ZMod (S.N j)) (Subtype.val_injective (p := (· ∈ R₁))))).ins
open Classical in
theorem uniform_cell (hν : ∀ j r, ν j r ∣ S.N j) (j) : Unif (cell₃ R₁ hν j) :=
  ((unif_Z R₁ j).hi_lo (M := fun r : R₁ => ν j r) fun r => hν j r).fst
open Classical in
theorem exists_weight_cell (R₁ : Set R) (hν : ∀ j r, ν j r ∣ S.N j) : ∃ c, S.W (fun i => ∀ r : R₁, Fin (S.N i.1 / ν i.1 r)) c ∧
    Tendsto (fun j => ∑ r : R₁, Real.log (S.N j / ν j r) / S.LevelLogScale j) S.U (𝓝 c) := by
  choose c _ a b using fun r : R₁ => S.exists_wt_fin (fun j => S.N j / ν j r) fun _ => Nat.div_le_self _ _
  haveI : ∀ (r : R₁) (i : S.LevelPrimeIndex), Nonempty (Fin (S.N i.1 / ν i.1 r)) := fun r i => ⟨hi (hν _ _) 0⟩
  refine ⟨_, Wt.pi b, tendsto_finset_sum _ fun r _ => (a r).congr fun j => ?_⟩
  rw [Nat.cast_div (hν j r) (by exact_mod_cast (Nat.pos_of_dvd_of_pos (hν j r) (NeZero.pos _)).ne')]
theorem kap' (Pl : Plain S) (R₁ : Set R) (hν : ∀ j r, ν j r ∣ S.N j) : Sml (S := S) (kap R₁ ν) ∧ ∀ k, ∀ h ∈ S.BoundedTranslationShearSubgroup,
    Pl.pt (kap R₁ ν) ∈ Pl.K ∧ Pl.m k h (Pl.pt (kap R₁ ν)) = Pl.pt (pb k h (kap R₁ ν)) := by
  classical
  obtain ⟨c, a, -⟩ := exists_weight_cell R₁ hν
  rw [kap_eq hν]
  exact sym' Pl R₁ vl _ abs_rowValue_le (.of_forall (uniform_cell hν)) a

def lift (h : S.IntegralAffineSequences) (j) (ω : S.Ω j) : R → ℤ := (h j).1.app (vl j ω) (ω.ξ ℤ)
theorem app_cast {C F : Type} [Fintype C] [CommRing F] (h : Aff R C ℤ) (x ξ r) :
    ((h.app x ξ r : ℤ) : F) = (Aff.map (Int.castRingHom F) h).app (fun r => x r) (fun c => ξ c) r := by
  simp [Aff.app, Aff.map, mulVec, dotProduct]
theorem act_Z (h : S.IntegralAffineSequences) (i : S.LevelPrimeIndex) (w r) : (act (dg h) h i w).2.1 r = ((lift h i.1 w.2 r : ℤ) : ZMod _) := by
  rw [lift, app_cast]
  simp only [vl, ResiduesAndBoxes.ξ, Int.cast_natCast, ZMod.natCast_zmod_val]
  rfl
theorem act_A (k) (h : S.IntegralAffineSequences) (i : S.LevelPrimeIndex) (w r) : (act k h i w).1 r =
    ∑ r', ((h i.1).1.a r r' : ZMod _) * (w.1 r' - (vl _ w.2 r' : ZMod _)) + ((lift h i.1 w.2 r : ℤ) : ZMod _) := by
  simp [lift, Setup.act, Aff.app, Aff.map, mulVec, dotProduct, ResiduesAndBoxes.ξ, mul_sub, ← add_assoc]
theorem carry {n n' : ℤ} {ν N : ℕ} (h : ν ∣ N) (h0 : 0 < ν) (e : n / ν = n' / ν) :
    n - n % N = n' - n' % N ∧ n % N / ν = n' % N / ν := by
  obtain ⟨K, rfl⟩ := h
  have p : (0 : ℤ) < ν := by exact_mod_cast h0
  have a : ∀ n : ℤ, n / (ν * K : ℕ) = n / ν / K := fun n => by
    rw [Nat.cast_mul, Int.ediv_ediv_of_nonneg p.le]
  have b : ∀ n : ℤ, n % (ν * K : ℕ) = n + ν * -(K * (n / ν / K)) := fun n => by
    rw [Int.emod_def, a]; push_cast; ring
  rw [b, b, Int.add_mul_ediv_left _ _ p.ne', Int.add_mul_ediv_left _ _ p.ne', e]
  exact ⟨by ring, rfl⟩
open Classical in
theorem det_kap (hν : ∀ j r, ν j r ∣ S.N j) (h : S.IntegralAffineSequences) (i : S.LevelPrimeIndex) (c : ℕ) (hz : ∀ r ∈ R₁, ∀ r' ∉ R₁, (h i.1).1.a r r' = 0)
    (hb : ∀ w w', kap R₁ ν i w w' → ∀ r ∈ R₁, |lift h i.1 w'.2 r - lift h i.1 w.2 r| ≤ c * ν i.1 r) :
    Det (1 * (2 * c + 1) ^ card R₁) (kap R₁ ν i) (pb (dg h) h (kap R₁ ν) i) := by
  have p := fun r => Nat.pos_of_dvd_of_pos (hν i.1 r) (NeZero.pos _)
  refine ((Det.of_le le_rfl).inf (Det.pi (f := fun (w : S.RowsResiduesBoxes i) (r : R₁) => lift h i.1 w.2 r / ν i.1 r) fun r =>
    det_int fun w w' e => ?_)).mono_right fun w w' e => kap_iff.2 fun r hr => ?_
  · have p' : (0 : ℤ) < ν i.1 r := by exact_mod_cast p r
    obtain ⟨a, b⟩ := abs_le.1 (hb w w' e r r.2)
    have a' := Int.ediv_le_ediv p' (show lift h i.1 w.2 r ≤ lift h i.1 w'.2 r + c * ν i.1 r by linarith)
    have b' := Int.ediv_le_ediv p' (show lift h i.1 w'.2 r ≤ lift h i.1 w.2 r + c * ν i.1 r by linarith)
    rw [Int.add_mul_ediv_right _ _ p'.ne'] at a' b'
    exact abs_le.2 ⟨by linarith, by linarith⟩
  · obtain ⟨a, b⟩ := carry (hν i.1 r) (p r) (congrFun e.2 ⟨r, hr⟩)
    have v : ∀ w, vl _ (act (dg h) h i w).2 r = lift h i.1 w.2 r % S.N i.1 := fun w => by
      rw [vl, act_Z, ZMod.val_intCast]
    refine ⟨?_, ?_⟩
    · change (act _ _ i w).1 r - (vl _ (act _ _ i w).2 r : ZMod _) = (act _ _ i w').1 r - (vl _ (act _ _ i w').2 r : ZMod _)
      rw [v, v, act_A, act_A, add_sub_assoc, add_sub_assoc, ← Int.cast_sub, ← Int.cast_sub, a]
      refine congrArg (· + _) (Finset.sum_congr rfl fun r' _ => ?_)
      by_cases k : r' ∈ R₁
      · rw [(kap_iff.1 e.1 r' k).1]
      · simp [hz r hr r' k]
    · rw [← v, ← v] at b
      simp only [vl] at b
      exact_mod_cast b
theorem det_back {m : ℕ} {Y : S.Var} {k h i} (a : Det m (Y i) (pb k⁻¹ h⁻¹ Y i)) : Det m (pb k h Y i) (Y i) :=
  (a.comap (act k h i)).mono_right fun w w' e => by
    change Y i (act _ _ i (act _ _ i w)) (act _ _ i (act _ _ i w')) at e
    rwa [act_inv, act_inv] at e
theorem abs_rowValue_sub_le (hν : ∀ j r, ν j r ∣ S.N j) {i : S.LevelPrimeIndex} {w w' : S.RowsResiduesBoxes i} (e : kap R₁ ν i w w') {r} (h : r ∈ R₁) :
    |vl _ w'.2 r - vl _ w.2 r| ≤ ν i.1 r := by
  have p := Nat.pos_of_dvd_of_pos (hν i.1 r) (NeZero.pos _)
  have a := Nat.div_add_mod (w.2.1 r).val (ν i.1 r)
  have b := Nat.div_add_mod (w'.2.1 r).val (ν i.1 r)
  rw [← (kap_iff.1 e r h).2] at b
  have := Nat.mod_lt (w.2.1 r).val p
  have := Nat.mod_lt (w'.2.1 r).val p
  rw [vl, vl, abs_le]; omega
theorem ξ_sub {j} (ω ω' : S.Ω j) (x) : |ω'.ξ ℤ x - ω.ξ ℤ x| ≤ S.M j x.1 := by
  have := (ω.2 x).2
  have := (ω'.2 x).2
  rw [ResiduesAndBoxes.ξ, ResiduesAndBoxes.ξ, abs_le]; omega
theorem lift_sub (hν : ∀ j r, ν j r ∣ S.N j) (h : S.IntegralAffineSequences) {i : S.LevelPrimeIndex} {w w' : S.RowsResiduesBoxes i} (e : kap R₁ ν i w w') {r}
    (hz : ∀ r' ∉ R₁, (h i.1).1.a r r' = 0) : |lift h i.1 w'.2 r - lift h i.1 w.2 r| ≤
      ∑ r', |(h i.1).1.a r r'| * ν i.1 r' + ∑ x, |(h i.1).1.b r x| * S.M i.1 x.1 := by
  simp only [lift, Aff.app, Pi.add_apply, mulVec, dotProduct]
  rw [add_sub_add_comm, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine (abs_add_le _ _).trans (add_le_add ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun r' _ => ?_))
    ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ => ?_))) <;> rw [← mul_sub, abs_mul]
  · by_cases k : r' ∈ R₁
    · exact mul_le_mul_of_nonneg_left (abs_rowValue_sub_le hν e k) (abs_nonneg _)
    · simp [hz r' k]
  · exact mul_le_mul_of_nonneg_left (ξ_sub _ _ _) (abs_nonneg _)
open Classical in
theorem nrm_kap (Pl : Plain S) (hν : ∀ j r, ν j r ∣ S.N j) {c} (a : S.W (fun i => ∀ r : R₁, Fin (S.N i.1 / ν i.1 r)) c) :
    nrm (Pl.pt (kap R₁ ν)) ^ 2 = ∑ _r : R₁, 1 + c ∧ ip (Pl.pt (kap R₁ 1)) (Pl.pt (kap R₁ ν)) = ∑ _r : R₁, 1 + c := by
  haveI : ∀ (r : R₁) (i : S.LevelPrimeIndex), Nonempty (Fin (S.N i.1 / ν i.1 r)) := fun r i => ⟨hi (hν _ _) 0⟩
  have u := NearlyUniformInLimit.of_unif (𝓕 := S.F) (.of_forall fun i => unif_sym R₁ vl i (uniform_cell (R₁ := R₁) hν i.1))
  have l : ∀ i : S.LevelPrimeIndex, kap R₁ 1 i ≤ kap R₁ ν i := fun i w w' e => kap_iff.2 fun r h => by
    obtain ⟨p, q⟩ := kap_one.1 e r h
    simp only [vl, p, q, and_self]
  rw [kap_eq hν] at l ⊢
  exact ⟨Pl.sys.nrm_ker S.tendsto_logScale_index_atTop u ((wt_rows R₁).prod a),
    Pl.sys.ip_le _ _ _ (kap' Pl R₁ fun _ _ => one_dvd _).1 u ((wt_rows R₁).prod a) (.of_forall l)⟩
end Ka
open Ka

theorem kapStmt : PartsDef10 := fun {R Kd} _ _ _ S Pl => by
  classical
  refine ⟨fun R₁ f Γ _ y hf hy ⟨c, hc⟩ => ?_, fun R₁ ν hν => ?_, fun R₁ ν c h hh hν hb => ?_, fun R₁ k h hh hz => ?_,
    fun R₁ ν hν => ?_⟩
  · obtain ⟨w, -, a⟩ := S.exists_wt (fun j => card (Γ j)) c (hc.mono fun j a => by
      have := a ()
      rw [Real.norm_natCast] at this
      exact_mod_cast this)
    obtain ⟨p, q⟩ := sym' Pl R₁ f y hf hy (a.comp S.fst_F)
    exact ⟨p, (q 1 1 (one_mem _)).1, fun k h hh => (q k h hh).2⟩
  · obtain ⟨p, q⟩ := kap' Pl R₁ hν
    exact ⟨p, (q 1 1 (one_mem _)).1, fun k h hh => (q k h hh).2⟩
  · obtain ⟨p, q⟩ := kap' Pl R₁ hν
    refine (q _ h hh).2.trans (Pl.sys.det_const S.tendsto_logScale_index_atTop _ p ((ev_F hb).mono fun i a => ⟨det_kap hν h i c
      (fun r hr => (a _ (.inl rfl) r hr).1) fun w w' e r hr => ?_, det_back ?_⟩)).symm
    · exact (lift_sub hν h e (a _ (.inl rfl) r hr).1).trans (a _ (.inl rfl) r hr).2
    · rw [← affineSequenceMap_inv]
      exact det_kap hν h⁻¹ i c (fun r hr => (a _ (.inr rfl) r hr).1) fun w w' e r hr =>
        (lift_sub hν h⁻¹ e (a _ (.inr rfl) r hr).1).trans (a _ (.inr rfl) r hr).2
  · refine ((kap' Pl R₁ fun _ _ => one_dvd _).2 k h hh).2.trans (congrArg _ (funext fun i =>
      comap_eq_of_le (act_bij k h i).1 fun w w' e => kap_one.2 fun r hr => ?_))
    obtain ⟨a, b, d⟩ := hz i.1 r hr
    simp only [Setup.act, ResiduesAndBoxes.mv, Aff.app, Aff.map, Pi.add_apply, mulVec, dotProduct, MonoidHom.coe_mk, OneHom.coe_mk,
      Matrix.map_apply, a, b, Pi.zero_apply, map_zero, zero_mul, add_left_inj]
    constructor <;> refine Finset.sum_congr rfl fun r' _ => ?_ <;> by_cases k : r' ∈ R₁
    exacts [by rw [(kap_one.1 e r' k).1], by simp [(d r' k).2], by rw [(kap_one.1 e r' k).2], by simp [(d r' k).1]]
  · obtain ⟨c, a, b⟩ := exists_weight_cell R₁ hν
    obtain ⟨p, q⟩ := nrm_kap Pl hν a
    refine ⟨q.trans p.symm, p ▸ (b.const_add _).congr fun j => ?_⟩
    rw [Finset.sum_add_distrib]

end HeightLimitLattices
