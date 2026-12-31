import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.GoodPosition.Eigenperiods.TestConsequences
import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.GoodPosition.Eigenperiods.LiftingObstruction
open scoped Matrix TensorProduct
noncomputable section
namespace ArtinAllFields.EF.LocalAtP
open ArtinSoluble ArtinSoluble.L ArtinSoluble.L.Blk
variable {p : ℕ} [Fact p.Prime] {K : PField p} [FiniteDimensional ℚ_[p] K] {C S ν ι n n' : Type}
  [NormedField C] [NormedAlgebra (PadicAlgCl p) C] [IsUltrametricDist C] [CompleteSpace C] [CommRing S] [Algebra C S]
  [Fintype ν] [DecidableEq ν] [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n']
variable [HasQuad K]

def Second (t : Bool) (V : MatRep K.fixingSubgroup ν C) (P : Germ K C t → (Kˣ →ₜ* Cˣ) → Prop) : Prop :=
  ∀ (j : ν) (B : ℕ), ∃ σ ∉ cmType K t, ∃ (m : Emb p K → ℤ) (G : _) (δ : _), P G δ ∧ wt G.χ σ = 0 ∧ m σ ≤ -B ∧ (∀ x ≠ σ, B ≤ m x) ∧
    ∀ w, V (weilToGalois w) j j * δ (recip w) = algebraMap _ C (mono m (recip w) * absK (recip w))

def First (t : Bool) (P : Germ K C t → (Kˣ →ₜ* Cˣ) → Prop) : Prop :=
  ∀ B : ℕ, ∃ (m : Emb p K → ℤ) (G G' : _), P G (Sen.xz C m) ∧ P G' (Sen.xz C m) ∧ LinearIndependent C ![G.dir, G'.dir] ∧
    (∀ x ∈ cmType K t, B ≤ m x) ∧ ∀ x ∉ cmType K t, m x ≤ -B

open ArtinSoluble.L.Blk.Sen
variable (hp : p ≠ 2) {t : Bool} {h : ν → ℤ}
include hp

theorem lift_step (F : Frame K) {V : MatRep K.fixingSubgroup ν C} (o : IsOrd V h) {W : ContinuousWeilRep K C ν} (eq : ∀ w, W w = V (weilToGalois w))
    {U : ContinuousWeilRep K C n} {U' : ContinuousWeilRep K C n'} {X Y} (s : IsShortExactSequence W U U' X Y) (a : IsAlg U')
    (two : Second t V fun G δ => G.Onto (twist U δ) (twist U' δ) Y) (one : First t fun G δ => G.Mid (twist W δ) (twist U δ) X)
    {k : ℕ} {e'} (he : ∀ w, tw U' w e' = nrm C w ^ k • e') :
    ∃ (j : ℕ) (e : _), (∀ w, tw U w e = nrm C w ^ (k + j) • e) ∧ ∀ i, ∑ l, Y i l • e l = Sen.lk C F (fun _ => j) * e' i := by
  obtain ⟨H, hH⟩ := Finite.exists_le fun i => (h i).natAbs
  obtain ⟨P, Q, sp⟩ := o.exists_splits F hp (k := 2 * H) fun i j => by have := hH i; have := hH j; omega
  generalize 2 * H = κ at sp
  simp only [← eq] at sp
  have dg (w i) : W w i i = CriticalPoints₂.ch o i (recip w) := by rw [eq, CriticalPoints₂.diag_galK_eq_ch o]
  obtain ⟨m, G, G', mid, mid', ind, hi, lo⟩ := one (k + 2 * κ + H + 1)
  obtain ⟨u, r, rig, ur⟩ : ∃ u r : Emb p K → ℕ, (∀ σ ∉ cmType K t, u σ = 0) ∧ ∀ σ, m σ + k + 2 * κ + r σ = u σ :=
    ⟨fun σ => (m σ + k + 2 * κ).toNat, fun σ => (-(m σ + k + 2 * κ)).toNat, fun σ n => by have := lo σ n; beta_reduce; omega,
      fun σ => by beta_reduce; omega⟩
  obtain ⟨c, ob⟩ : ∃ c, CriticalPoints₂.IsEigenperiodObstruction F U X Y k e' (0 + (fun _ => 2 * κ) + r) (lk C F u • c) := by
    obtain ⟨c, ob⟩ := CriticalPoints₂.exists_isEigenperiodObstruction F s he
    refine (ob.fix hp sp dg s (lk C F u) fun j => CriticalPoints₂.chinese_remainder_coboundary F hp fun ς => ?_).elim fun d od =>
      ⟨lk C F r • d, smul_comm (lk C F r) (lk C F u) d ▸ od.shift hp r⟩
    by_cases! hς : ς ∉ cmType K t
    · simp [rig ς hς]
    obtain ⟨σ, mov, m, G, δ, on, fix, neg, pos, col⟩ := two j (u ς + H + κ + 1)
    obtain ⟨e, -, hc⟩ := ob
    have ty := CriticalPoints₂.type_of_col o col
    have := pos ς (by rintro rfl; exact mov hς)
    have := hH j
    obtain ⟨v, hv⟩ := Int.eq_ofNat_of_zero_le (a := k + (m ς - h j)) (by omega)
    obtain ⟨z, hz⟩ := second F hp s (CriticalPoints₂.solv_mono (o.solv eq) fun _ ⟨_, x⟩ => ⟨_, x⟩) a (η := xz C fun _ : Emb p K => k) (e := e) (c := c)
      (funext fun w => Eq.trans (by simp [← xz_neg]) (hc w)) (CriticalPoints₂.row_period sp dg j) ⟨_, ty⟩ on mov fix hς (k := v)
      (m := fun x => m x + -κ) (by rw [wt_mul, wt_xz, CriticalPoints₂.wt_of_type ty, ← Int.cast_add, hv, Int.cast_natCast])
      (recip_surjective.forall.2 fun w => by
        rw [mul_right_comm, CriticalPoints₂.mul_val, CriticalPoints₂.mul_val, ← CriticalPoints₂.diag_galK_eq_ch, col, map_mul, map_mul, ← xz_apply, ← xz_apply, xz_add, CriticalPoints₂.mul_val,
          mul_right_comm]) (by omega) fun x n => by have := pos x n; omega
    rw [div_eq_mul_inv, mul_assoc, ← xz_neg, CriticalPoints₂.xz_mul (m := fun σ => -k - (0 : Emb p K → ℕ) σ - κ) fun _ => by simp; ring] at hz
    exact ⟨z, fun w => (pow_dvd_pow _ (by omega)).trans (hz w)⟩
  have ext (G : Germ K C t) : ∃ z, G.InPos (twist U (xz C m)) z ∧ G.ev G.centre z = app X c := by
    obtain ⟨e, -, hc⟩ := ob
    refine G.extend_polar F hp rig (x := e) (funext fun w => Eq.trans ?_ ((hc w).trans (CriticalPoints₂.mvec_smul_comm _ (c w))))
    rw [CriticalPoints₂.twist_twist, ← xz_neg, CriticalPoints₂.xz_mul]
    intro σ; simp [← ur]; ring
  have hc : c ∈ Z1 (twist W (xz C m)) := (ext G).elim fun z ⟨i, e⟩ => CriticalPoints₂.mem_of_app (s.twist _) (e ▸ CriticalPoints₂.centre_mem G i.1)
  obtain ⟨M, q, le, hq⟩ : ∃ (M : ℕ) (q : Emb p K → ℕ), (∀ σ, H ≤ q σ) ∧ 0 + (fun _ => 2 * κ) + r + q + (fun _ => 2 * κ) = fun _ => M := by
    obtain ⟨M, hM⟩ := Finite.exists_le r
    exact ⟨M + H + 4 * κ, fun σ => M - r σ + H, by simp, funext fun σ => by have := hM σ; simp; omega⟩
  obtain ⟨d, e, ye, ce⟩ := (ob.shift hp q).fix hp sp dg s 0 fun j => by
    have per := CriticalPoints₂.period_twist (CriticalPoints₂.row_period sp dg j) (xz C m)
    rw [CriticalPoints₂.twist_char] at per
    refine (CriticalPoints₂.first F hp ind hc ((ext G).elim fun z ⟨i, e⟩ => mid z i c hc (by rw [e]))
      ((ext G').elim fun z ⟨i, e⟩ => mid' z i c hc (by rw [e])) per (k := q + u)
      (η := CriticalPoints₂.ch o j * xz C fun σ => -k - (0 + (fun _ : Emb p K => 2 * κ) + r + q : Emb p K → ℕ) σ - κ)
      (CriticalPoints₂.type_mul (CriticalPoints₂.type_mul (CriticalPoints₂.ofType_ch o j) (CriticalPoints₂.type_xz _)) (CriticalPoints₂.type_xz _)) (fun σ x => ?_) ?_).imp fun z hz w => ?_
    · have := hi σ x; have := ur σ; have := le σ; have := hH j
      simp only [Pi.add_apply]; omega
    · rw [shift_iff, mul_assoc, mul_assoc, ← xz_add, CriticalPoints₂.xz_mul]
      intro σ; simp [← ur]; ring
    · rw [← hz, smul_smul, ← ellMonomial_add, Pi.smul_apply, Matrix.mulVec_smul]; exact zero_dvd_iff.2 (sub_self _)
  rw [hq] at ye ce
  refine ⟨M, e, fun w => ?_, congrFun ye⟩
  rw [nrm, ← CriticalPoints₂.xz_const]
  refine (CriticalPoints₂.vectorCoboundary_eq_zero_iff (A := fun w => (U w).map (algebraMap C _))).1 ?_
  rw [← CriticalPoints₂.cob_twist_eq_dv, ← xz_neg, Nat.cast_add, neg_add', ce]; ext; simp [mvec]

theorem lift_module [Module.Finite C S] [IsLocalRing S] {D : Def K C S ν} (o : IsOrd D.V h) {i : ν} (triv : ∀ g, D.V g i i = 1)
    (two : Second t D.V fun G δ => G.Good 0 D δ) (one : First t fun G δ => ∃ o, G.Good o D δ) {d : ℕ}
    (μ : S →ₐ[C] Matrix (Fin d) (Fin d) C) {l} (ne : l ≠ 0) (hl : ∀ s, l ᵥ* μ s = D.r s • l) :
    ∃ (k : ℕ) (e : _), (∀ w, tw (D.on μ) w e = nrm C w ^ k • e) ∧ ∑ a, l a • e (i, a) ≠ 0 := by
  obtain ⟨F⟩ := nonempty_frame K hp
  obtain ⟨H, hH⟩ := Finite.exists_le fun i => (h i).natAbs
  have sv := o.solv (W := D.res) fun _ => rfl
  have alg : IsAlg D.res := CriticalPoints₂.solv_mono sv fun _ ⟨_, x⟩ => ⟨_, x⟩
  have h0 {δ : Kˣ →ₜ* Cˣ} {m} (ty : OfType δ m) (σ) (lt : H < m σ) : Function.Injective (cob (twist D.res δ)) :=
    Solv.cob_injective hp <| CriticalPoints₂.solv_mono sv fun η ⟨j, x⟩ a neg => BlockBundleRank.avoids0.2 fun e => (neg σ).not_gt <|
      (BlockBundleRank.pos_iff_exponent_pos e).1 <| (BlockBundleRank.pos_iff (CriticalPoints₂.wt_of_type (CriticalPoints₂.type_mul x ty) σ)).2 (by have := hH j; omega)
  induction d with
  | zero => exact (ne (Subsingleton.elim ..)).elim
  | succ d ih =>
  obtain ⟨μ', x, y, s⟩ := exists_small D.r μ (Fintype.card_fin _)
  by_cases! z : l ⬝ᵥ x ≠ 0
  · obtain ⟨v, vi, -, hv⟩ := (CriticalPoints₂.ord_tri o).col F hp (κ := 2 * H) (CriticalPoints₂.ord_bd o fun i j => by have := hH i; have := hH j; omega) i
    simp only [← CriticalPoints₂.diag_galK_eq_ch, triv, mul_one] at hv
    refine ⟨2 * H, mvec (inc ν x) v, fun w => ?_, ?_⟩
    · rw [CriticalPoints₂.tw_mvec_comm (s.isShortExactSequence_of_small.left w)]; exact (congrArg _ (hv w)).trans ((matVecLin _ (inc ν x)).map_smul ..)
    have := (fontaineHom (p := p) (R := C)).domain_nontrivial
    simpa [mvec, inc, dotProduct, Finset.sum_smul, mul_smul, vi] using
      smul_ne_zero z (IsLeftRegular.ne_zero (eigen_ellMonomial C F (fun _ => 2 * H) hp).emb.injective)
  obtain ⟨q, hq⟩ := Matrix.mulVec_surjective_iff_exists_right_inverse.1 s.surj
  obtain ⟨l, rfl⟩ : ∃ l', l' ᵥ* y = l := ⟨l ᵥ* q, dotProduct_eq _ _ fun v => by
    obtain ⟨a, ha⟩ := (s.exact (q *ᵥ y *ᵥ v - v)).1 (by rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, hq]; simp)
    rw [← Matrix.dotProduct_mulVec, ← Matrix.dotProduct_mulVec, ← sub_eq_zero, ← dotProduct_sub, ← ha, dotProduct_smul, z, smul_zero]⟩
  obtain ⟨k, e', he, n⟩ := ih μ' (l := l) (by rintro rfl; simp at ne) fun a => by
    simpa [s.right, Matrix.mul_assoc, hq, Matrix.smul_vecMul] using congrArg (· ᵥ* q) (hl a)
  obtain ⟨j, e, a, b⟩ := lift_step hp (t := t) F o (W := D.res) (fun _ => rfl) s.isShortExactSequence_of_small (Def.solv_on alg μ') (fun j B => by
      obtain ⟨σ, mov, m, G, δ, g, fix, neg, pos, col⟩ := two j (B + 2 * H + 1)
      have ty := CriticalPoints₂.type_of_col o col
      have : Nontrivial (Emb p K) := BlockBundleRank.exists_two.elim fun a ⟨b, n⟩ => ⟨b, a, n⟩
      obtain ⟨τ, n⟩ := exists_ne σ
      exact ⟨σ, mov, m, G, δ, g.onto hp s alg ty (h0 ty τ (by have := pos τ n; have := hH j; omega)), fix, by omega,
        fun x n => by have := pos x n; omega, col⟩)
    (fun B => by
      obtain ⟨m, G, G', ⟨_, g⟩, ⟨_, g'⟩, ind, hi, lo⟩ := one (B + H + 1)
      obtain ⟨τ, n⟩ := CriticalPoints₂.exists_rigid K t
      have inj := h0 (CriticalPoints₂.type_xz m) τ (by have := hi τ n; omega)
      exact ⟨m, G, G', g.mid hp s alg (CriticalPoints₂.type_xz m) inj, g'.mid hp s alg (CriticalPoints₂.type_xz m) inj, ind, fun x n => by have := hi x n; omega,
        fun x n => by have := lo x n; omega⟩) he
  refine ⟨_, e, a, fun z => n ((eigen_ellMonomial C F (fun _ => j) hp).emb.injective ?_)⟩
  simp only [Finset.mul_sum, mul_smul_comm, ← b, mul_zero]
  simp only [Matrix.vecMul, dotProduct, Finset.sum_smul] at z
  rw [← z, Finset.sum_comm]; simp [Fintype.sum_prod_type, prj, Finset.smul_sum, mul_smul]

theorem criterion [Module.Finite C S] [IsLocalRing S] {D : Def K C S ν} (o : IsOrd D.V h) {i : ν} (triv : ∀ g, D.V g i i = 1)
    (two : Second t D.V fun G δ => G.Good 0 D δ) (one : First t fun G δ => ∃ o, G.Good o D δ) : HasPeriod C D.U := by
  have b := Module.finBasis C S
  have key (s a) : ∑ x, Algebra.leftMulMatrix b s x a • b x = s * b a := by simp [Algebra.leftMulMatrix_eq_repr_mul]
  obtain ⟨k, e, he, ne⟩ := lift_module hp o triv two one (Algebra.leftMulMatrix b) (l := fun a => D.r (b a))
    (fun z => by simpa using LinearMap.congr_fun (b.ext (f₁ := D.r.toLinearMap) (f₂ := 0) (congrFun z)) 1)
    fun s => funext fun a => by simpa [Matrix.vecMul, dotProduct, mul_comm] using congrArg D.r (key s a)
  refine ⟨k, fun i => ∑ a, b a ⊗ₜ e (i, a), fun w i => ?_, D.r, i, by simpa using ne⟩
  have (a : _) : nrm C w ^ k • e (i, a) = ∑ j : ν × _, Algebra.leftMulMatrix b (D.U (weilToGalois w) i j.1) a j.2 • w.1 • e j :=
    (congrFun (he w) (i, a)).symm
  conv_rhs => simp only [Finset.smul_sum, ← TensorProduct.tmul_smul, this, TensorProduct.tmul_sum]
  rw [Finset.sum_comm]
  simp only [← TensorProduct.smul_tmul, ← TensorProduct.sum_tmul, key, Fintype.sum_prod_type, map_sum, Finset.smul_sum]; rfl

end ArtinAllFields.EF.LocalAtP
