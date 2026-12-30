import Gln.ArtinConjecture.AllFields.EveryField.Analysis.LinearForm.Defs
import Gln.ArtinConjecture.AllFieldsProofs.Analysis.AnalyticSubquotient.PadicSums
import Gln.ArtinConjecture.AllFieldsProofs.Analysis.AnalyticSubquotient.ConvolutionMatrix
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Filter Topology
open ArtinSoluble ArtinSoluble.L ArtinSoluble.L.Loc
open ArtinSoluble.C.Rec (Pole)
open ArtinAllFields.EF.An ArtinAllFieldsProofs.CompleteSubmoduleRetraction.SubConvPsum ArtinAllFieldsProofs.CompleteSubmoduleRetraction.SubConvMat

namespace ArtinAllFieldsProofs.CompleteSubmoduleRetraction.SubConvMv
variable {p N : ℕ} [Fact p.Prime] {𝔈 : Curve p} {K : PField p} [FiniteDimensional ℚ_[p] K] (F : Model 𝔈 K)
  {B T R : Type} [Ring B] [CommMonoid T] [CommRing R] [Algebra R B] (j : Z2 p →+* B) (ψ : Kˣ → T)

theorem mv_def (t : T → Pole p (F.Idx N) → B) (g h : GL (Fin N) K) (c : T) (β : Pole p (F.Idx N)) :
    mv F j ψ t g h c β = psum p (fun α => j (𝔈.mat (F.mulMat g⁻¹.1 h⁻¹.1) α β) * t (c * ψ (g * h).det⁻¹) α) := rfl

theorem mv_null (hB : IsAdicComplete (Ideal.span {(p : R)}) B) {t : T → Pole p (F.Idx N) → B} (ht : ∀ c, IsPadicNull p (t c))
    (g h : GL (Fin N) K) (c : T) : IsPadicNull p (mv F j ψ t g h c) :=
  psum_null hB (ht _) fun α => mat_null_B 𝔈 j (isUnit_mulMat 𝔈 F g⁻¹ h⁻¹) α

theorem mv_comp (hB : IsAdicComplete (Ideal.span {(p : R)}) B) (hψ : ∀ a b, ψ (a * b) = ψ a * ψ b)
    {t : T → Pole p (F.Idx N) → B} (ht : ∀ c, IsPadicNull p (t c)) (g h g' h' : GL (Fin N) K) (c : T) (β : Pole p (F.Idx N)) :
    mv F j ψ (mv F j ψ t g' h') g h c β = mv F j ψ t (g * g') (h' * h) c β := by
  have hA : F.mulMat g'⁻¹.1 h'⁻¹.1 * F.mulMat g⁻¹.1 h⁻¹.1 = F.mulMat (g * g')⁻¹.1 (h' * h)⁻¹.1 := by
    rw [F.mulMat_mul, mul_inv_rev, mul_inv_rev, Units.val_mul, Units.val_mul]
  have hc : c * ψ (g * h).det⁻¹ * ψ (g' * h').det⁻¹ = c * ψ ((g * g') * (h' * h)).det⁻¹ := by
    rw [mul_assoc, ← hψ]
    congr 2
    simp only [map_mul, mul_inv]
    ac_rfl
  show psum p (fun α => j (𝔈.mat (F.mulMat g⁻¹.1 h⁻¹.1) α β) *
      psum p (fun γ => j (𝔈.mat (F.mulMat g'⁻¹.1 h'⁻¹.1) γ α) * t (c * ψ (g * h).det⁻¹ * ψ (g' * h').det⁻¹) γ)) = _
  rw [psum_comp hB (ht _) (fun γ => mat_null_B 𝔈 j (isUnit_mulMat 𝔈 F g'⁻¹ h'⁻¹) γ)
    (fun _ _ => (Commute.all _ _).map j) (fun γ => mat_mul_B 𝔈 j (isUnit_mulMat 𝔈 F g'⁻¹ h'⁻¹) (isUnit_mulMat 𝔈 F g⁻¹ h⁻¹) γ β),
    hA, hc]
  rfl

theorem mv_mul_left (hB : IsAdicComplete (Ideal.span {(p : R)}) B) (hj : ∀ z x, Commute (j z) x)
    {t : T → Pole p (F.Idx N) → B} (ht : ∀ c, IsPadicNull p (t c)) (a : B) (g h : GL (Fin N) K) (c : T) (β : Pole p (F.Idx N)) :
    mv F j ψ (fun c α => a * t c α) g h c β = a * mv F j ψ t g h c β := by
  rw [mv_def, mv_def, ← psum_mul_left hB ((ht _).mul_left _)]
  congr 1; funext α
  rw [← mul_assoc, (hj _ a).eq, mul_assoc]

theorem mv_mul_right (hB : IsAdicComplete (Ideal.span {(p : R)}) B)
    {t : T → Pole p (F.Idx N) → B} (ht : ∀ c, IsPadicNull p (t c)) (a : B) (g h : GL (Fin N) K) (c : T) (β : Pole p (F.Idx N)) :
    mv F j ψ (fun c α => t c α * a) g h c β = mv F j ψ t g h c β * a := by
  rw [mv_def, mv_def, ← psum_mul_right hB ((ht _).mul_left _)]
  congr 1; funext α
  rw [mul_assoc]

theorem pow_dvd_mv_mul_sub_mv (hB : IsAdicComplete (Ideal.span {(p : R)}) B)
    {t : T → Pole p (F.Idx N) → B} (ht : ∀ c, IsPadicNull p (t c)) {e : ℕ} {u : T} (hu : ∀ c α, (p : B) ^ e ∣ t (c * u) α - t c α)
    (g h : GL (Fin N) K) (c : T) (β : Pole p (F.Idx N)) :
    (p : B) ^ e ∣ mv F j ψ t g h (c * u) β - mv F j ψ t g h c β := by
  rw [mv_def, mv_def, ← psum_sub hB ((ht _).mul_left _) ((ht _).mul_left _)]
  refine psum_dvd hB (((ht _).mul_left _).sub ((ht _).mul_left _)) fun α => ?_
  rw [← mul_sub, mul_right_comm c u]
  exact dvd_mul_left' _ (hu _ α)

end ArtinAllFieldsProofs.CompleteSubmoduleRetraction.SubConvMv

namespace ArtinAllFieldsProofs.CompleteSubmoduleRetraction.SubConvMv
variable {p N : ℕ} [Fact p.Prime] {𝔈 : Curve p} {K : PField p} [FiniteDimensional ℚ_[p] K] (F : Model 𝔈 K)
  {B T R : Type} [Ring B] [CommMonoid T] [CommRing R] [Algebra R B] (j : Z2 p →+* B) (ψ : Kˣ → T)

theorem mv_sum (hB : IsAdicComplete (Ideal.span {(p : R)}) B) {ι : Type} (S : Finset ι)
    {x : ι → T → Pole p (F.Idx N) → B} (hx : ∀ q c, IsPadicNull p (x q c)) (g h : GL (Fin N) K) (c : T) (β : Pole p (F.Idx N)) :
    mv F j ψ (fun c α => ∑ q ∈ S, x q c α) g h c β = ∑ q ∈ S, mv F j ψ (x q) g h c β := by
  simp only [mv_def, Finset.mul_sum]
  exact psum_finset_sum hB S fun q _ => (hx q _).mul_left _

theorem finite_supp {J : Subgroup (GL (Fin N) K)} (hJ : IsOpen (J : Set (GL (Fin N) K))) {H : GL (Fin N) K → B}
    (hH : HasCompactSupport H) : {q : GL (Fin N) K ⧸ J | H q.out⁻¹ ≠ 0}.Finite := by
  haveI := QuotientGroup.discreteTopology hJ
  have hc : IsCompact ((fun x : GL (Fin N) K => (QuotientGroup.mk x⁻¹ : GL (Fin N) K ⧸ J)) '' tsupport H) :=
    hH.image (QuotientGroup.continuous_mk.comp continuous_inv)
  refine hc.finite_of_discrete.subset fun q hq => ⟨q.out⁻¹, subset_tsupport _ hq, ?_⟩
  simp only [inv_inv]
  exact QuotientGroup.out_eq' q

end ArtinAllFieldsProofs.CompleteSubmoduleRetraction.SubConvMv

namespace ArtinAllFieldsProofs.CompleteSubmoduleRetraction.SubConvMv
variable {p N : ℕ} [Fact p.Prime] {𝔈 : Curve p} {K : PField p} [FiniteDimensional ℚ_[p] K] (F : Model 𝔈 K)
  {B T R : Type} [Ring B] [CommMonoid T] [CommRing R] [Algebra R B] (j : Z2 p →+* B) (ψ : Kˣ → T)

theorem conv_main (hB : IsAdicComplete (Ideal.span {(p : R)}) B) (hj : ∀ z x, Commute (j z) x)
    (hψ : ∀ a b, ψ (a * b) = ψ a * ψ b)
    {J : Subgroup (GL (Fin N) K)} (hJ : IsOpen (J : Set (GL (Fin N) K))) {σ H : GL (Fin N) K → B}
    (hσ1 : σ 1 = 1) (hσ : ∀ a ∈ J, ∀ b ∈ J, σ (a * b) = σ b * σ a) (hH : IsHecke J σ H)
    {t : T → Pole p (F.Idx N) → B} (ht : IsVec F j ψ J σ t) :
    IsVec F j ψ J σ (conv F j ψ J H t) ∧
      ∀ (e : ℕ) (u : T), (∀ c α, (p : B) ^ e ∣ t (c * u) α - t c α) →
        ∀ c α, (p : B) ^ e ∣ conv F j ψ J H t (c * u) α - conv F j ψ J H t c α := by
  classical
  have ht0 : ∀ c, IsPadicNull p (t c) := fun c e => ht.null c e
  have hfin := finite_supp (B := B) hJ hH.compact
  set S := hfin.toFinset with hSdef
  have hS {q : GL (Fin N) K ⧸ J} (hq : q ∉ S) : H q.out⁻¹ = 0 := by simpa [S] using hq
  have hconv : conv F j ψ J H t = fun c α => ∑ q ∈ S, H q.out⁻¹ * mv F j ψ t 1 q.out⁻¹ c α := by
    funext c α
    refine finsum_eq_sum_of_support_subset _ fun q hq => ?_
    by_contra hn
    exact hq (by beta_reduce; rw [hS hn, zero_mul])
  have hm : ∀ (x : GL (Fin N) K) (c : T), IsPadicNull p (mv F j ψ t 1 x c) := fun x c => mv_null F j ψ hB ht0 1 x c
  have hinv1 {k : GL (Fin N) K} (hk : k ∈ J) : σ k * σ k⁻¹ = 1 := by
    rw [← hσ _ (J.inv_mem hk) _ hk, inv_mul_cancel, hσ1]
  have hinv2 {k : GL (Fin N) K} (hk : k ∈ J) : σ k⁻¹ * σ k = 1 := by
    rw [← hσ _ hk _ (J.inv_mem hk), mul_inv_cancel, hσ1]
  have hleft {k : GL (Fin N) K} (hk : k ∈ J) : mv F j ψ t 1 k⁻¹ = fun c α => σ k * t c α := by
    funext c α
    have := ht.act 1 J.one_mem k⁻¹ (J.inv_mem hk) c α
    rw [hσ1, mul_one] at this
    rw [← this, ← mul_assoc, hinv1 hk, one_mul]
  have hright {g : GL (Fin N) K} (hg : g ∈ J) : mv F j ψ t g 1 = fun c α => t c α * σ g⁻¹ := by
    funext c α
    have := ht.act g hg 1 J.one_mem c α
    rw [hσ1, one_mul] at this
    rw [← this, mul_assoc, hinv1 hg, mul_one]
  have hφ (c : T) (β : Pole p (F.Idx N)) (x : GL (Fin N) K) {k : GL (Fin N) K} (hk : k ∈ J) :
      H (x * k)⁻¹ * mv F j ψ t 1 (x * k)⁻¹ c β = H x⁻¹ * mv F j ψ t 1 x⁻¹ c β := by
    have e1 : H (x * k)⁻¹ = H x⁻¹ * σ k⁻¹ := by
      have := hH.act k⁻¹ (J.inv_mem hk) 1 J.one_mem x⁻¹
      rw [mul_one, hσ1, one_mul] at this
      rw [mul_inv_rev, this]
    have e2 : mv F j ψ t 1 (x * k)⁻¹ c β = σ k * mv F j ψ t 1 x⁻¹ c β := by
      have := mv_comp F j ψ hB hψ ht0 1 x⁻¹ 1 k⁻¹ c β
      rw [mul_one] at this
      rw [mul_inv_rev, ← this, hleft hk]
      exact mv_mul_left F j ψ hB hj ht0 (σ k) 1 x⁻¹ c β
    rw [e1, e2, mul_assoc, ← mul_assoc (σ k⁻¹), hinv2 hk, one_mul]
  have hterm (c : T) (β : Pole p (F.Idx N)) {g h : GL (Fin N) K} (hg : g ∈ J) (hh : h ∈ J) (x : GL (Fin N) K) :
      σ h * (H x⁻¹ * mv F j ψ t (g * 1) (x⁻¹ * h) c β) * σ g = H (h⁻¹ * x)⁻¹ * mv F j ψ t 1 (h⁻¹ * x)⁻¹ c β := by
    set y := h⁻¹ * x with hy
    have hx : x = h * y := by rw [hy, mul_inv_cancel_left]
    have e1 : H x⁻¹ = σ h⁻¹ * H y⁻¹ := by
      have := hH.act 1 J.one_mem h⁻¹ (J.inv_mem hh) y⁻¹
      rw [one_mul, hσ1, mul_one] at this
      rw [hx, mul_inv_rev, this]
    have e2 : mv F j ψ t (g * 1) (x⁻¹ * h) c β = mv F j ψ t 1 y⁻¹ c β * σ g⁻¹ := by
      have := mv_comp F j ψ hB hψ ht0 1 y⁻¹ g 1 c β
      rw [one_mul, one_mul, hright hg, mv_mul_right F j ψ hB ht0] at this
      rw [mul_one, hx, mul_inv_rev, inv_mul_cancel_right]
      exact this.symm
    rw [e1, e2]
    simp only [mul_assoc]
    rw [← mul_assoc (σ h), hinv1 hh, one_mul, hinv2 hg, mul_one]
  refine ⟨{ null := ?_, act := ?_ }, ?_⟩
  · intro c e
    rw [hconv]
    exact IsPadicNull.sum S (fun q _ => (hm q.out⁻¹ c).mul_left fun _ => H q.out⁻¹) e
  · intro g hg h hh c β
    have e1 : mv F j ψ (conv F j ψ J H t) g h c β = ∑ q ∈ S, H q.out⁻¹ * mv F j ψ t (g * 1) (q.out⁻¹ * h) c β := by
      rw [hconv]
      refine (mv_sum F j ψ hB S (x := fun q c α => H q.out⁻¹ * mv F j ψ t 1 q.out⁻¹ c α)
        (fun q c => (hm q.out⁻¹ c).mul_left fun _ => H q.out⁻¹) g h c β).trans (Finset.sum_congr rfl fun q _ => ?_)
      beta_reduce
      rw [mv_mul_left F j ψ hB hj (hm _), mv_comp F j ψ hB hψ ht0]
    rw [e1, Finset.mul_sum, Finset.sum_mul, Finset.sum_congr rfl fun q _ => hterm c β hg hh q.out]
    set φ : GL (Fin N) K → B := fun x => H x⁻¹ * mv F j ψ t 1 x⁻¹ c β with hφdef
    have s1 : ∑ q ∈ S, φ (h⁻¹ * q.out) = ∑ᶠ q : GL (Fin N) K ⧸ J, φ (h⁻¹ * q.out) := by
      refine (finsum_eq_sum_of_support_subset _ fun q hq => ?_).symm
      by_contra hn
      apply hq
      show H (h⁻¹ * q.out)⁻¹ * mv F j ψ t 1 (h⁻¹ * q.out)⁻¹ c β = 0
      rw [← hterm c β hg hh q.out, hS hn, zero_mul, mul_zero, zero_mul]
    have s2 : ∀ q : GL (Fin N) K ⧸ J, φ (h⁻¹ * q.out) = φ (h⁻¹ • q).out := by
      intro q
      obtain ⟨k, hk⟩ := QuotientGroup.mk_out_eq_mul J (h⁻¹ * q.out)
      have : h⁻¹ • q = ((h⁻¹ * q.out : GL (Fin N) K) : GL (Fin N) K ⧸ J) := by
        conv_lhs => rw [← QuotientGroup.out_eq' q]
        rw [MulAction.Quotient.smul_mk, smul_eq_mul]
      rw [this, hk]
      exact (hφ c β _ k.2).symm
    show ∑ q ∈ S, φ (h⁻¹ * q.out) = ∑ᶠ q : GL (Fin N) K ⧸ J, φ q.out
    rw [s1, finsum_congr s2]
    exact finsum_comp_equiv (MulAction.toPerm h⁻¹ : Equiv.Perm (GL (Fin N) K ⧸ J)) (f := fun q : GL (Fin N) K ⧸ J => φ q.out)
  · intro e u hu c α
    rw [hconv]
    beta_reduce
    rw [← Finset.sum_sub_distrib]
    exact Finset.dvd_sum fun q _ => by
      rw [← mul_sub]; exact dvd_mul_left' _ (pow_dvd_mv_mul_sub_mv F j ψ hB ht0 hu 1 _ c α)

end ArtinAllFieldsProofs.CompleteSubmoduleRetraction.SubConvMv
