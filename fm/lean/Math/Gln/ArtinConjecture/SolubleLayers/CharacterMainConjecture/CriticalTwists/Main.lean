import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.CriticalTwists.Level
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.CriticalTwists.Series

noncomputable section
namespace ArtinSoluble.C.Crit
open scoped Mix.SpreadingBranches
open Mix Wt0 Iwasawa System Filter Topology Lines
open Z (Twist Coords)
open PadicHodge (Qp)

variable {p : ℕ} [Fact p.Prime] {B : Z.Base p} {t : Typ B} {K L : LimitField p} {S T U : Set (Place p)} {w : Place p}
  {fr : Frame t K} {z : P.Roots p} {k : GQ → ℤ} {χ : Twist K} {σ : Type} [Fintype σ]
  {W : Type} [CommRing W] [IsDomain W] [Algebra ℤ_[p] W] [Algebra W (𝕌 p)] [CA.IsCNL W] [PComplete p W] [Coef p W] {γ : Coords K σ}

theorem norm_root {R : Type} [CommRing R] {f : R →+* 𝕌 p} (le : ∀ x, ‖f x‖ ≤ 1) {μ : Polynomial R} (m : μ.Monic) (un : IsUnit (μ.coeff 0)) {x}
    (h : μ.eval₂ f x = 0) : ‖x‖ = 1 := by
  let v := NormedField.valuation (K := 𝕌 p)
  let g : R →+* v.integer := f.codRestrict _ le
  have I := Valuation.integer.integers v
  have mem : x ∈ v.integer := I.mem_of_integral ⟨_, m.map g, by rwa [Polynomial.eval₂_map]⟩
  have : (μ.map g).IsRoot ⟨x, mem⟩ := v.integer.subtype_injective (by rwa [Polynomial.eval_map, Polynomial.hom_eval₂])
  exact congrArg NNReal.toReal (I.one_of_isUnit (isUnit_of_dvd_unit this.dvd_coeff_zero (by rw [Polynomial.coeff_map]; exact un.map g)))

theorem hm_mem {O R A A' : Type} [CommRing O] [CommRing R] [CommRing A] [CommRing A'] [Algebra O A] [Algebra O A'] (G : Subalgebra O (A × A'))
    {f : R →+* A} {g : R →+* A'} (h : ∀ x, (f x, g x) ∈ G) {a a' b b' μ} {r : O} (ha : (a, a') ∈ G) (hb : (b, b') ∈ G) : (hm f μ (r • a) b, hm g μ (r • a') b') ∈ G := by
  rw [hm, hm, prod_mk_sum]
  exact sum_mem fun j _ => mul_mem (mul_mem (h _) (pow_mem (G.smul_mem ha r) j)) (pow_mem hb _)

theorem loc_tame (ht : t.Good) (hK : t.Over K) (tame : IsTame T γ) (ξ : P.Chars p σ) : fr.loc (χ * ξ.comp γ) = fr.loc χ := funext₂ fun i s => by
  suffices γ (inK _ (decAt B (fr.base i) s)) = 1 by simp [Frame.loc, this]
  refine tame.triv _ (conn_subset (mixed_subset (fr.place_mem ht hK i))) _ ?_
  unfold inK; split_ifs; exacts [(Loc.D_eq fr i).ge ⟨s, rfl⟩, one_mem _]

variable (W) in
theorem isXi_base (ht : t.Good) (hK : t.Over K) (hT : IsLevel K T) {Δ : fr.Form T ℤ_[p]} (xi : fr.IsXi Δ) :
    ∃ Δ' : fr.Form T W, fr.IsXi Δ' ∧ ∀ χ c, IsPt T χ → val Δ' χ c = val Δ χ c := by
  have := zpFinite hT
  obtain ⟨y, hy, h⟩ := xi
  have : IsLocalHom (algebraMap ℤ_[p] W) := ⟨fun a u => by_contra fun n => by
    obtain ⟨b, e⟩ := u.exists_right_inv
    have := mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg _) (Coef.lt (p := p) a n) (Coef.le (p := p) b)
    rw [show algebraMap ℤ_[p] (𝕌 p) a = _ from (Coef.zp (W := ℤ_[p]) a).trans (Coef.zp (W := W) a).symm, ← norm_mul, ← map_mul, e] at this
    simp at this⟩
  let j := mapCoeff (Cl K.toSubgroup T) (algebraMap ℤ_[p] W)
  have b := h.map hT.toIsPrimeSet (Mix.primeSet_etale ht hK hT).stable (isRep_universalChar _ hT) j j fun _ => rfl
  rw [show (univ K T).map j = .ofChar (universalChar W K.toSubgroup T) from MonoidHom.ext fun g => Matrix.ext fun _ _ => by simp [j]] at b
  refine ⟨_, ⟨y, hy, b⟩, fun χ c pt => ?_⟩
  rw [val, val, ← pt.eq_ev (W := ℤ_[p]) hT ⟨(ev T W χ).toRingHom.comp j, fun a => .trans (by simp [j, Coef.zp]) (Coef.zp (W := ℤ_[p]) a).symm⟩ (by simp [j, pt.ev_of hT])]
  rfl

theorem CritEq.torus {u} (H : CritEq T fr z χ W u) (hu : IsWtUnit u) (ht : t.Good) (hK : t.Over K) (hT : IsLevel K T) (pt : IsPt T χ) (crit : t.Crit k)
    (wt : k 1 + k Qb.conj ≠ 0) {c} (star : fr.IsStar z χ c) (bk : fr.BK .univ χ c) (tame : IsTame T γ) {Δ : fr.Form T ℤ_[p]} (xi : fr.IsXi Δ)
    {a b : MvPowerSeries σ (𝕌 p)} (ha : ∀ ξ, IsOfFinOrder ξ → ∃ v, (a, v) ∈ graph ξ ∧ HasVal t T k (χ * ξ.comp γ) t.conn v)
    (hb : ∀ ξ, (b, val Δ (χ * ξ.comp γ) c) ∈ graph ξ) : ∃ q, a = q * b ∧ ‖q.constantCoeff‖ = ‖∏ i, ((-k (embOf fr i)).toNat.factorial : 𝕌 p)‖ := by
  obtain ⟨Δ', xi', eΔ⟩ := isXi_base W ht hK hT xi
  obtain ⟨μ, x, m, un, x0, H⟩ := H Δ' xi'
  obtain ⟨s, -, hs⟩ := exists_comul W hT tame.unr
  obtain ⟨f, hf⟩ : ∃ f : Iwasawa W (Cl K.toSubgroup T) →+* MvPowerSeries σ (𝕌 p), ∀ ξ x, (f x, ev T W (χ * ξ.comp γ) x) ∈ graph ξ :=
    ⟨(MvPowerSeries.map (ev T W χ).toRingHom).comp s.toRingHom, hs χ pt⟩
  have f0 : ∀ x, (f x).constantCoeff = ev T W χ x := fun x => by
    have := (hf 1 x).2.unique (hasSum_single 0 fun m h => by simp [P.coord, Finset.prod_eq_zero_iff, show ∃ i, ¬ m i = 0 from Finsupp.ne_iff.1 h])
    simpa [show (1 : P.Chars p σ).comp γ = 1 from rfl] using this.symm
  replace H := fun ψ v br => H ψ k c v br crit wt
  have nr : ‖(algebraMap ℂ_[p] (𝕌 p) (u k / ∏ i, ((-k (embOf fr i)).toNat.factorial : ℂ_[p])))⁻¹‖ = ‖∏ i, ((-k (embOf fr i)).toNat.factorial : 𝕌 p)‖ := by simp [hu.norm]
  generalize algebraMap ℂ_[p] (𝕌 p) (u k / _) = r at H nr
  have r0 : r ≠ 0 := by
    rw [Ne, ← inv_eq_zero, ← norm_eq_zero, nr, norm_eq_zero]; exact Finset.prod_ne_zero_iff.2 fun _ _ => Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  have key : f x * hm f μ (r • a) b = 0 := by
    suffices h : ∀ ξ, IsOfFinOrder ξ → (f x * hm f μ (r • a) b, (0 : 𝕌 p)) ∈ graph ξ from PointsOnArcs.eq_zero (h 1 .one).1 1 fun ξ fin => by rw [one_mul]; exact (h ξ fin).2
    intro ξ fin
    obtain ⟨v, ga, hv⟩ := ha ξ fin
    have br := onBranch pt tame.unr ξ
    have lc := loc_tame (fr := fr) (χ := χ) ht hK tame ξ
    have := H _ v br ⟨star.mem, by rw [lc]; exact star.val⟩ ⟨by rw [Frame.Hyp, lc]; exact bk.hyp, by rw [lc]; exact bk.ne_eps, by rw [lc]; exact bk.gen, bk.mem,
      by unfold Frame.sub; rw [lc]; exact bk.kill⟩ hv
    rw [← mul_eq_zero.2 (or_iff_not_imp_left.2 this), eΔ _ c br.toIsPt, ← Prod.mk_mul_mk, ← smul_eq_mul r]
    exact mul_mem (hf ξ x) (hm_mem _ (hf ξ) ga (hb ξ))
  replace key := (mul_eq_zero.1 key).resolve_left fun e => x0 (by rw [← f0, e, map_zero])
  suffices ∃ q, r • a = q * b ∧ ‖q.constantCoeff‖ = 1 from this.elim fun q h =>
    ⟨r⁻¹ • q, by rw [smul_mul_assoc, ← h.1, inv_smul_smul₀ r0], by rw [← nr, MvPowerSeries.constantCoeff_smul, norm_smul, h.2, mul_one]⟩
  have : IsDomain (MvPowerSeries σ (𝕌 p)) := NoZeroDivisors.to_isDomain _
  obtain rfl | b0 := eq_or_ne b 0
  · rw [hm, Finset.sum_range_succ, Finset.sum_eq_zero fun j h => by rw [zero_pow (Nat.sub_ne_zero_of_lt (Finset.mem_range.1 h)), mul_zero],
      m.coeff_natDegree, map_one, Nat.sub_self, pow_zero, mul_one, one_mul, zero_add] at key
    exact ⟨1, by rw [eq_zero_of_pow_eq_zero key, mul_zero], by simp⟩
  obtain ⟨q, e, root⟩ := exists_root_of_hm_eq_zero m b0 key
  replace root := congrArg MvPowerSeries.constantCoeff root
  rw [Polynomial.hom_eval₂, map_zero] at root
  exact ⟨q, e, norm_root (fun x => by rw [RingHom.comp_apply, f0]; exact pt.norm_le hT x) m un root⟩

end ArtinSoluble.C.Crit
