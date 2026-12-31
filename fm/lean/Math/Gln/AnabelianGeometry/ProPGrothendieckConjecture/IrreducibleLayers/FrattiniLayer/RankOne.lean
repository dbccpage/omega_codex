import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.FrattiniLayerStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SurfaceGroupCase.Main.Main
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.FrattiniLayer.RankOneFiniteOrder

noncomputable section
namespace ProPGrothendieck.IR
open MvPowerSeries Matrix
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open scoped MvPowerSeries.WithPiTopology
theorem r4_of (t3 : T3) (rk : SurfaceRankInPowerSeriesRing) : R4 := by
  intro p pp Q _ _ _ _ _ _ g a b G hp pr sf inn hG E _ _ _ _ κ M O O' h x χ ck eG hO hO' le hx hM ir nt nr c hc cc
  classical
  have t := t3 p Q g a b G hp pr sf inn hG E κ M O O' h x χ ck eG hO hO' le hx hM ir nt
  obtain ⟨f1, -, -, f4⟩ := foxVectorStatement_holds p Q g a b G hp pr sf inn hG O h x χ hO hx
  have jm := foxMatrixStatement_holds p Q g a b G hp pr sf inn hG O h x χ hO hx
  have h2 : 2 ≤ h := hx.2.1.1
  let i0 : Fin h ⊕ Fin h := .inl ⟨0, by omega⟩
  have : Nontrivial (Fin h ⊕ Fin h) := ⟨i0, .inr ⟨0, by omega⟩, by simp [i0]⟩
  have cχ := hx.2.2.1
  have c1 : ∀ y, constantCoeff (χ y) = 1 := kl_one f1 _ fun i => constantCoeff_X i
  obtain ⟨m, mc, ma, mx, hm⟩ : ∃ m : O → (Fin h ⊕ Fin h) → ℤ_[p], (∀ i, Continuous (m · i)) ∧ (∀ u v, m (u * v) = m u + m v) ∧ of (m ∘ x) = 1 ∧
      ∀ (R : Type) [CommRing R] [TopologicalSpace R] [IsTopologicalRing R] [T2Space R] (ι : ℤ_[p] →+* R) (l : O → R), Continuous ι → Continuous l → (∀ u v, l (u * v) = l u + l v) →
        ∀ y, l y = ∑ i, ι (m y i) * l (x i) := by
    choose α hα _ using f1
    have k : ∀ (R : Type) [CommRing R] [TopologicalSpace R] [IsTopologicalRing R] [T2Space R] (ι : ℤ_[p] →+* R) (l : O → R), Continuous ι → Continuous l → (∀ u v, l (u * v) = l u + l v) →
        ∀ y, l y = ∑ i, ι (constantCoeff (α y i)) * l (x i) := fun R _ _ _ _ ι l cι cl la y =>
      hα y R (ι.comp constantCoeff) (cι.comp (WithPiTopology.continuous_constantCoeff _)) l (Submodule.subset_span ⟨cl, fun u v => by simp [c1, la]⟩)
    have mc i : Continuous fun y => constantCoeff (onePlusXMulPderiv i (χ y)) := (WithPiTopology.continuous_constantCoeff _).comp ((continuous_onePlusXMulPderiv i).comp cχ)
    have ma i u v : constantCoeff (onePlusXMulPderiv i (χ (u * v))) = constantCoeff (onePlusXMulPderiv i (χ u)) + constantCoeff (onePlusXMulPderiv i (χ v)) := by simp [onePlusXMulPderiv_mul, c1, add_comm]
    have mx i j : constantCoeff (onePlusXMulPderiv i (χ (x j))) = if j = i then 1 else 0 := by simp [hx.2.2.2, onePlusXMulPderiv, pderiv_X, Pi.single_apply, apply_ite]
    refine ⟨fun y i => constantCoeff (onePlusXMulPderiv i (χ y)), mc, fun u v => funext fun i => ma i u v, Matrix.ext fun j i => mx i j, fun R _ _ _ _ ι l cι cl la y => ?_⟩
    rw [k R ι l cι cl la y]
    refine Finset.sum_congr rfl fun i _ => ?_
    beta_reduce
    rw [k _ (.id _) _ continuous_id (mc i) (ma i) y]
    simp [mx, -Fintype.sum_sum_type]
  have dχ : ∀ i y, onePlusXMulPderiv i (χ y) = C (m y i) * χ y := fun i y => by
    have iv : ∀ u, χ u * χ u⁻¹ = 1 := fun u => by rw [← map_mul, mul_inv_cancel, map_one]
    have := hm _ C (fun u => onePlusXMulPderiv i (χ u) * χ u⁻¹) WithPiTopology.continuous_C (((continuous_onePlusXMulPderiv i).comp cχ).mul (cχ.comp continuous_inv)) (fun u v => by
      simp only [_root_.mul_inv_rev, map_mul, onePlusXMulPderiv_mul]
      linear_combination onePlusXMulPderiv i (χ v) * χ v⁻¹ * iv u + onePlusXMulPderiv i (χ u) * χ u⁻¹ * iv v) y
    have k j : onePlusXMulPderiv i (χ (x j)) * χ (x j)⁻¹ = if j = i then 1 else 0 := by
      split_ifs with e
      · rw [← iv (x j), hx.2.2.2, e]; simp [onePlusXMulPderiv]
      · simp [hx.2.2.2, onePlusXMulPderiv, pderiv_X_of_ne e]
    simp only [k, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true] at this
    linear_combination χ y * this - onePlusXMulPderiv i (χ y) * iv y
  let N : Subgroup (MulAut Q) := Subgroup.normalizer (G : Set (MulAut Q)) ⊓
    { carrier := {s | Continuous s}
      mul_mem' := fun {s _} u v => Continuous.comp (g := s) u v
      one_mem' := continuous_id
      inv_mem' := fun {s} u => Continuous.continuous_symm_of_equiv_compact_to_t2 (f := s.toEquiv) u }
  lift c to N using ⟨hc, cc⟩
  let r : N →* MulAut O :=
    { toFun := fun c =>
        { toFun := fun v => ⟨c.1 v, hO.2 c c.2.2 _ v.2⟩
          invFun := fun v => ⟨c⁻¹.1 v, hO.2 _ c⁻¹.2.2 _ v.2⟩
          left_inv := fun v => Subtype.ext (by simp)
          right_inv := fun v => Subtype.ext (by simp)
          map_mul' := fun u v => Subtype.ext (by simp) }
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  have rc : ∀ c, Continuous (r c) := fun c => (Continuous.comp c.2.2 continuous_subtype_val).subtype_mk _
  choose σ cσ eσ using fun s : N => (f4 _ (χ.comp (r s).toMonoidHom) (cχ.comp (rc s)) fun y => c1 _).exists
  replace eσ : ∀ s y, σ s (χ y) = χ (r s y) := fun s => DFunLike.congr_fun (eσ s)
  let A : N → Matrix _ _ ℤ_[p] := fun s => of fun j => m (r s (x j))
  have Am : ∀ s u, A (s * u) = A u * A s := fun s u => Matrix.ext fun j i => hm _ (.id _) (fun y => m (r s y) i) continuous_id ((mc i).comp (rc s)) (fun u v => by simp [ma]) (r u (x j))
  have A1 : A 1 = 1 := mx
  have Ap : ∀ n, A c ^ n = A (c ^ n) := fun n => by
    induction n with
    | zero => rw [pow_zero, pow_zero, A1]
    | succ n i => rw [pow_succ' c, Am, pow_succ, i]
  have key : ∀ k ∈ HomologyTrivialStabilizer₂ p (cs G) O, ∀ J t δ u, IsSurfaceCohomologyMatrix x χ k J t δ → u * δ = t ^ (2 * h - 2) → ∀ e : SurfacePowerSeriesRing p h →+* ℂ_[p], Continuous e → (∃ y, e (χ y) ≠ 1) →
      ∀ γ, IsTracePowerOverDet (e.toMonoidHom.comp χ) k γ ↔ γ = e u := by
    rintro k hk J t δ u hJ e ev hev ⟨v, hv⟩ γ
    obtain ⟨⟨B⟩, A, A1, A2, A3⟩ := (jm k hk).2 J t δ hJ _ ev _ hev rfl (by
      by_contra! n
      exact hv (kl_one f1 ev (fun i => by simpa using n i) v))
    rw [← ((isUnit_of_isSurfaceCohomologyMatrix hJ).map ev).mul_left_inj, ← map_mul, e, map_pow, ← A2, ← A3, ← Fintype.card_fin (2 * h - 2), ← Module.finrank_eq_card_basis B]
    exact ⟨fun ⟨A', s, t⟩ => (induced_cohomology_map_unique s A1 : A' = A) ▸ t, fun t => ⟨A, A1, t⟩⟩
  refine (exists_pow_eq_one_of_rank_one {γ | ∃ k ∈ HomologyTrivialStabilizer₂ p (cs G) O, ∃ J t δ, IsSurfaceCohomologyMatrix x χ k J t δ ∧ γ * δ = t ^ (2 * h - 2)} (fun n => σ (c ^ n)) (A c)
    (left_ne_zero_of_mul_eq_one (b := (A c⁻¹).det) (by rw [← det_mul, ← Am, inv_mul_cancel, A1, det_one]))
    (fun n i => onePlusXMulPderiv_chain_rule (cσ _) i _ fun j => by rw [← hx.2.2.2, eσ, dχ, Ap]; rfl) (fun n => ?_) ?_ (fun l H => ?_) ?_).imp fun n ⟨n0, hn⟩ => ⟨n0, fun l hl => funext fun y => ?_⟩
  rotate_right
  · by_cases o : y ∈ O
    · have k := fun s => hm _ (zC p) (fun y => l (r s y)) continuous_padicInt_to_padicComplex₂ (hl.1.comp (continuous_subtype_val.comp (rc s))) fun u v => by rw [map_mul]; exact hl.2.2 _ (r s u).2 _ (r s v).2
      refine (k (c ^ n) ⟨y, o⟩).trans ((Finset.sum_congr rfl fun i _ => congrArg _ ?_).trans (k 1 ⟨y, o⟩).symm)
      refine (k 1 (r (c ^ n) (x i))).trans ((Finset.sum_congr rfl fun j _ => ?_).trans (k 1 (x i)).symm)
      rw [show m (r (c ^ n) (x i)) j = m (x i) j from congrFun₂ ((Ap n).symm.trans (hn.trans mx.symm)) i j]
    · rw [hl.2.1 y o]
      exact hl.2.1 _ fun z => o (by simpa using hO.2 _ (c ^ n)⁻¹.2.2 _ z)
  · rintro γ ⟨k, hk, J, t, δ, hJ, e⟩
    generalize c ^ n = s
    have hk' : r s ∘ k ∘ (r s).symm ∈ HomologyTrivialStabilizer₂ p (cs G) O := by
      obtain ⟨⟨_, ⟨c', hc', rfl⟩, k1⟩, k2⟩ := hk
      exact ⟨⟨_, ⟨s.1 * c' * s.1⁻¹, (s.2.1 c').1 hc', rfl⟩, fun u => congrArg s.1 (k1 _)⟩, fun w cw u =>
        (k2 (w.comp (r s).toMonoidHom) (cw.comp (rc s)) ((r s).symm u)).trans (congrArg w ((r s).apply_symm_apply u))⟩
    obtain ⟨J', t', δ', hJ'⟩ := (jm _ hk').1
    obtain ⟨u, hu⟩ := (isUnit_of_isSurfaceCohomologyMatrix hJ').exists_left_inv
    have e' : t' ^ (2 * h - 2) * u * δ' = t' ^ (2 * h - 2) := by rw [mul_assoc, hu, mul_one]
    refine ⟨_, hk', _, _, _, hJ', (congrArg (· * δ') (mul_left_cancel₀ (tt_x0 i0) (sub_eq_zero.1 (eq_zero_of_finiteOrderPoint_vanishing fun ev ⟨cv, _⟩ => ?_)))).trans e'⟩
    rw [← mul_sub, map_mul, mul_eq_zero, or_iff_not_imp_left, map_sub, sub_eq_zero]
    intro z
    replace z : ev (χ (x i0)) ≠ 1 := by simpa [hx.2.2.2] using z
    obtain ⟨B, B1, B2⟩ := (key k hk _ _ _ _ hJ e (ev.comp (σ s)) (cv.comp (cσ s)) ⟨(r s).symm (x i0), by simpa [eσ] using z⟩ _).2 rfl
    obtain ⟨D, D1, D2, D3⟩ := kl_cj' (ψ' := ev.toMonoidHom.comp χ) (r s) (rc s) (rc s⁻¹) (fun v => by simp [eσ]) B1
    exact (key _ hk' _ _ _ _ hJ' e' ev cv ⟨_, z⟩ _).1 ⟨D, D1, by rw [D2, D3, ← B2]; rfl⟩
  · rintro γ ⟨k, hk⟩ γ' ⟨k', hk'⟩ i j
    have := mt (rk p Q g a b G hp pr sf inn hG O h x χ hO hx _ le_rfl).2 nr
    push Not at this
    have := this ![k, k'] ![γ, γ'] ![i, j] fun l => by fin_cases l; exacts [hk, hk']
    simp only [det_fin_two, of_apply, cons_val_zero, cons_val_one] at this
    simp only [onePlusXMulPderiv]
    linear_combination (1 + X i) * (1 + X j) * this
  · let L : O → ℂ_[p] := fun y => ∑ i, zC p (m y i) * l i
    have e0 : ∀ v : O, Function.extend Subtype.val L 0 v.1 = L v := Subtype.val_injective.extend_apply _ _
    have ho := additive_indicator_of_continuousAdditiveOn hO.1 (f := Function.extend Subtype.val L 0) ⟨continuousOn_iff_continuous_domRestrict.2
      (Continuous.congr (continuous_finsetSum _ fun i _ => (continuous_padicInt_to_padicComplex₂.comp (mc i)).mul continuous_const) fun v => (e0 v).symm), fun u a v b =>
      (e0 (⟨u, a⟩ * ⟨v, b⟩)).trans (by rw [e0 ⟨u, a⟩, e0 ⟨v, b⟩]; simp only [L, ma, Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib])⟩
    have e1 : ∀ i, (O : Set Q).indicator (Function.extend Subtype.val L 0) (x i).1 = l i := fun i => (Set.indicator_of_mem (x i).2 _).trans ((e0 _).trans (by
      simp [L, show ∀ j, m (x i) j = _ from congrFun₂ mx i, one_apply, apply_ite, -Fintype.sum_sum_type]))
    have := t _ ho ((y_KL p Q g a b G hp pr sf inn hG O h x χ hO hx (x i0) _ (by simpa [hx.2.2.2] using tt_x0 i0) (by rwa [Set.indicator_indicator, Set.inter_self])).2.1.2
      fun k hk J t δ γ d hJ e => by simpa only [e1, kl_co] using H γ ⟨k, hk, J, t, δ, hJ, e⟩ d)
    exact funext fun i => (e1 i).symm.trans (congrFun this _)
  · rintro e ⟨ce, d, hd⟩
    obtain ⟨τ, ⟨-, eτ⟩, -⟩ := f4 _ (χ ^ p ^ d) (cχ.pow _) fun y => by simp [c1]
    replace eτ : ∀ y, τ (χ y) = χ y ^ p ^ d := DFunLike.congr_fun eτ
    have tr : ∀ y, e (χ y) ∈ Polynomial.nthRootsFinset (p ^ d) (1 : ℂ_[p]) := fun y => (Polynomial.mem_nthRootsFinset (pow_pos pp.out.pos d) 1).2 (by
      rw [← map_pow, ← eτ]
      exact kl_one f1 (e.comp τ) (fun i => by simpa [hx.2.2.2, hd] using congrArg e (eτ (x i))) y)
    have uq : ∀ s u, (∀ i, e (χ (r s (x i))) = e (χ (r u (x i)))) → ∀ f, e (σ s f) = e (σ u f) := fun s u H =>
      DFunLike.congr_fun (continuous_eval_mvPowerSeries_ext (e := e.comp (σ s)) (e' := e.comp (σ u)) (ce.comp (cσ s)) (ce.comp (cσ u)) fun i => by simpa [← eσ, hx.2.2.2] using H i)
    obtain ⟨u, v, l, H⟩ := Set.finite_univ.exists_lt_map_eq_of_forall_mem (f := fun (n : ℕ) i => (⟨_, tr (r (c ^ n) (x i))⟩ : Polynomial.nthRootsFinset (p ^ d) (1 : ℂ_[p]))) fun _ => Set.mem_univ _
    obtain ⟨w, rfl⟩ := Nat.exists_eq_add_of_le' l.le
    have k : ∀ y, e (χ (r (c ^ w) y)) = e (χ y) := fun y => by
      simpa [eσ, pow_add] using (uq _ _ (fun i => congrArg Subtype.val (congrFun H i)) (χ (r (c ^ u)⁻¹ y))).symm
    refine ⟨w, by omega, fun j f => (uq _ 1 (fun i => ?_) f).trans (congrArg e (DFunLike.congr_fun (continuous_eval_mvPowerSeries_ext (cσ 1) (e' := .id _) continuous_id fun i => by simpa [hx.2.2.2] using eσ 1 (x i)) f))⟩
    induction j with
    | zero => rw [mul_zero, pow_zero]
    | succ j ih => rw [mul_add_one, add_comm, pow_add, map_mul, MulAut.mul_apply, k, ih]
end ProPGrothendieck.IR
