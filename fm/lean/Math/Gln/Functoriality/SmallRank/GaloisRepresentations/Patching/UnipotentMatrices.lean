import Gln.Functoriality.SmallRank.GaloisRepresentations.Patching.DefiniteUnitaryForms
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Functoriality.SmallRank.GaloisRepresentations.TameLiftingRings.JordanTypeLift
import Gln.Functoriality.SmallRank.HeckeAlgebras.AutomorphicSystems.TameCharacters
import Gln.Functoriality.SmallRank.GaloisRepresentations.TameLiftingRings.LocalGaloisGroupStructure
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalLiftingRings.AnalyticCurves
import Gln.Functoriality.SmallRank.GaloisRepresentations.TameLiftingRings.PowerSeriesRing
section

open scoped Matrix
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing LocalLiftingRing.A TameTaylorWilesSystems TameTaylorWilesSystems.TameRingJordanTypes Polynomial

noncomputable section
namespace RankTwoModularityLifting.UnipotentMatrixRanks
variable {l a : ℕ} [Fact l.Prime]

section rk
variable {K : Type} [Field K] (N : Matrix (Fin a) (Fin a) K) {e : ℕ}

theorem rk_drop (hN : N ^ e = 0) (j : ℕ) (h : (N ^ j).rank ≠ 0) : (N ^ (j + 1)).rank < (N ^ j).rank := by
  obtain ⟨μ, c⟩ := jordan N hN
  rw [c.rank] at h
  rw [c.rank, c.rank, Sh.r_succ μ j, Sh.card_lev]
  obtain ⟨x, hx⟩ := Finset.card_pos.1 (Nat.pos_of_ne_zero h)
  have h1 := (Finset.mem_filter.1 hx).2
  have h2 := μ.lt x
  have : 0 < (Finset.univ.filter fun i => j < μ.ν i).card :=
    Finset.card_pos.2 ⟨μ.blk x, by simp; omega⟩
  omega

theorem rk_mono (j : ℕ) : (N ^ (j + 1)).rank ≤ (N ^ j).rank := by
  rw [pow_succ]; exact Matrix.rank_mul_le_left _ _

theorem rk_le (hN : N ^ e = 0) (j : ℕ) : (N ^ j).rank ≤ a - j := by
  induction j with
  | zero => simp
  | succ j ih =>
    by_cases h : (N ^ j).rank = 0
    · have := rk_mono N j; omega
    · have := rk_drop N hN j h; omega

theorem rk_ne {M : Matrix (Fin a) (Fin a) K} (h : M ≠ 0) : M.rank ≠ 0 := fun e => h (by
  rw [Matrix.rank, Submodule.finrank_eq_zero, LinearMap.range_eq_bot, ← Matrix.toLin'_apply'] at e
  exact Matrix.toLin'.map_eq_zero_iff.1 e)

theorem rk_ge (hN : N ^ e = 0) (h : N ^ (a - 1) ≠ 0) (d j : ℕ) (hj : j + d = a - 1) :
    a ≤ (N ^ j).rank + j := by
  have ne : ∀ i, i ≤ a - 1 → (N ^ i).rank ≠ 0 := fun i hi => rk_ne fun z => h (by
    rw [← Nat.sub_add_cancel hi, pow_add, z, mul_zero])
  induction d generalizing j with
  | zero => have := ne j (by omega); omega
  | succ d ih =>
    have := ih (j + 1) (by omega)
    have := rk_drop N hN j (ne j (by omega))
    omega
end rk

theorem jordanTypeEquations_one_of_unipotent {s : ℕ} (n : Fin s → ℕ) (σ : Matrix (Fin a) (Fin a) (Ql l)) (h1 : ∀ j, n j = 1)
    (ha : ∑ j, n j = a) (h : (σ - 1) ^ a = 0) :
    JordanTypeEquations n (fun _ => 1) σ ∧ ((σ - 1) ^ (a - 1) ≠ 0 → TameTaylorWilesSystems.Exact (l := l) n σ) := by
  have hs : s = a := by simpa [h1] using ha
  subst hs
  refine ⟨⟨?_, fun I => ?_⟩, fun h' j hj => ?_⟩
  · simp [h1, charpoly_of_unipotent σ h]
  · rw [rkLe_iff]
    simpa [h1] using rk_le (σ - 1) h I.card
  · obtain ⟨I, -, hI⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin s))) (n := j) (by simpa using hj)
    refine ⟨I, hI, ?_⟩
    simp only [h1, Finset.sum_const, smul_eq_mul, mul_one]
    rw [hI]
    by_cases e : j = s
    · omega
    · exact rk_ge (σ - 1) h h' (s - 1 - j) j (by omega)

theorem pow_nil {σ : Matrix (Fin a) (Fin a) (Ql l)} {N : ℕ} (h : ∀ α, σ.charpoly.IsRoot α → α ^ N = 1) :
    (σ ^ N - 1) ^ a = 0 := by
  have hs : σ.charpoly.Splits := IsAlgClosed.splits _
  have e := hs.eq_prod_roots_of_monic (Matrix.charpoly_monic σ)
  have hc : σ.charpoly.roots.card = a := by
    rw [← hs.natDegree_eq_card_roots, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  have d : σ.charpoly ∣ (X ^ N - 1 : (Ql l)[X]) ^ a := by
    have d1 := Multiset.prod_dvd_prod_of_dvd (S := σ.charpoly.roots) (fun α => X - C α)
      (fun _ => (X ^ N - 1 : (Ql l)[X])) fun α hα => dvd_iff_isRoot.2 (by
        simp [h α (isRoot_of_mem_roots hα)])
    rw [← e, Multiset.map_const', Multiset.prod_replicate, hc] at d1
    exact d1
  obtain ⟨p, hp⟩ := d
  have := congrArg (aeval σ) hp
  simpa [Matrix.aeval_self_charpoly] using this

theorem ev_of_root {σ : Matrix (Fin a) (Fin a) (Ql l)} {α : Ql l} (h : σ.charpoly.IsRoot α) :
    ∃ v : Fin a → Ql l, v ≠ 0 ∧ σ *ᵥ v = α • v := by
  rw [IsRoot.def, Matrix.eval_charpoly] at h
  obtain ⟨v, hv, e⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h
  refine ⟨v, hv, ?_⟩
  rw [Matrix.sub_mulVec, sub_eq_zero] at e
  rw [← e]; ext i; simp [Matrix.scalar_apply, Matrix.mulVec_diagonal]

theorem root_of_ev {σ : Matrix (Fin a) (Fin a) (Ql l)} {α : Ql l} {v : Fin a → Ql l} (hv : v ≠ 0)
    (h : σ *ᵥ v = α • v) : σ.charpoly.IsRoot α := by
  rw [IsRoot.def, Matrix.eval_charpoly]
  refine Matrix.exists_mulVec_eq_zero_iff.1 ⟨v, hv, ?_⟩
  rw [Matrix.sub_mulVec, sub_eq_zero, h]; ext i; simp [Matrix.scalar_apply, Matrix.mulVec_diagonal]

theorem root_pow {σ : Matrix (Fin a) (Fin a) (Ql l)} {α : Ql l} (h : σ.charpoly.IsRoot α) (n : ℕ) :
    (σ ^ n).charpoly.IsRoot (α ^ n) := by
  obtain ⟨v, hv, e⟩ := ev_of_root h
  refine root_of_ev hv ?_
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, ← Matrix.mulVec_mulVec, e, Matrix.mulVec_smul, ih, smul_smul, pow_succ, mul_comm]

theorem eig_le {σ : Matrix (Fin a) (Fin a) (Ql l)} {α : Ql l} {c : ℝ} (c0 : 0 ≤ c)
    (hc : ∀ i j, ‖(σ - 1) i j‖ ≤ c) (h : σ.charpoly.IsRoot α) : ‖α - 1‖ ≤ c := by
  obtain ⟨v, hv, e⟩ := ev_of_root h
  obtain ⟨i₀, h0⟩ := Function.ne_iff.1 hv
  have : Nonempty (Fin a) := ⟨i₀⟩
  obtain ⟨i, hi⟩ := Finite.exists_max fun i => ‖v i‖
  have p : 0 < ‖v i‖ := (norm_pos_iff.2 h0).trans_le (hi i₀)
  have e1 : (α - 1) * v i = ∑ j, (σ - 1) i j * v j := by
    have := congrFun (Matrix.sub_mulVec σ 1 v) i
    rw [e, Matrix.one_mulVec] at this
    simpa [sub_mul, Matrix.mulVec, dotProduct] using this.symm
  have e2 : ‖(α - 1) * v i‖ ≤ c * ‖v i‖ := by
    rw [e1]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun j _ => ?_
    rw [norm_mul]
    exact mul_le_mul (hc i j) (hi j) (norm_nonneg _) c0
  rw [norm_mul] at e2
  exact le_of_mul_le_mul_right e2 p

theorem norm_pow_sub_one_le_norm_sub_one₇ {α : Ql l} (h : ‖α‖ = 1) (N : ℕ) : ‖α ^ N - 1‖ ≤ ‖α - 1‖ := by
  induction N with
  | zero => simp
  | succ N ih =>
    have : α ^ (N + 1) - 1 = α ^ N * (α - 1) + (α ^ N - 1) := by ring
    rw [this]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ih)
    simp [h]

theorem root_of_unity_eq_one_of_norm_sub_one_pow_le {α : Ql l} {m : ℕ} (h : α ^ l ^ m = 1) (hl : a + 1 < l) (hn : ‖α - 1‖ ^ a ≤ ‖(l : Ql l)‖) :
    α = 1 := by
  by_contra hα
  have pl : l.Prime := Fact.out
  have n1 : ‖α‖ = 1 := RootOfUnityCharacter₂.norm_root (pow_ne_zero _ pl.ne_zero) h
  obtain ⟨k, -, hk⟩ := (Nat.dvd_prime_pow pl).1 (orderOf_dvd_of_pow_eq_one h)
  have k0 : k ≠ 0 := by
    rintro rfl
    exact hα (orderOf_eq_one_iff.1 (by simpa using hk))
  have ob : orderOf (α ^ l ^ (k - 1)) = l := by
    have := orderOf_pow_orderOf_div (x := α) (n := l) (by rw [hk]; exact pow_ne_zero _ pl.ne_zero)
      (by rw [hk]; exact dvd_pow_self _ k0)
    rwa [hk, show l ^ k / l = l ^ (k - 1) by
      rw [Nat.div_eq_iff_eq_mul_left pl.pos (dvd_pow_self _ k0), ← pow_succ]
      congr 1; omega] at this
  have pb := IsPrimitiveRoot.orderOf (α ^ l ^ (k - 1))
  rw [ob] at pb
  have : NeZero l := ⟨pl.ne_zero⟩
  have e2 : (l : Ql l) = ∏ μ ∈ primitiveRoots l (Ql l), (1 - μ) := by
    have := congrArg (eval 1) (cyclotomic_eq_prod_X_sub_primitiveRoots pb)
    rw [eval_one_cyclotomic_prime] at this
    simpa [eval_prod] using this
  have e0 : 0 < ‖α - 1‖ := norm_pos_iff.2 (sub_ne_zero.2 hα)
  have a0 : a ≠ 0 := by
    rintro rfl
    exact absurd (norm_l (l := l)) (not_lt.2 (by simpa using hn))
  have e1 : ‖α - 1‖ < 1 := by
    by_contra c
    exact absurd (norm_l (l := l)) (not_lt.2 ((one_le_pow₀ (not_lt.1 c)).trans hn))
  have hb : ∀ μ ∈ primitiveRoots l (Ql l), ‖1 - μ‖ ≤ ‖α - 1‖ := fun μ hμ => by
    obtain ⟨i, -, rfl⟩ := pb.eq_pow_of_pow_eq_one ((mem_primitiveRoots pl.pos).1 hμ).pow_eq_one
    rw [norm_sub_rev, ← pow_mul]
    exact norm_pow_sub_one_le_norm_sub_one₇ n1 _
  have h3 : ‖(l : Ql l)‖ ≤ ‖α - 1‖ ^ (l - 1) := by
    rw [e2, norm_prod]
    refine (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) hb).trans_eq ?_
    rw [Finset.prod_const, pb.card_primitiveRoots, Nat.totient_prime pl]
  have := pow_lt_pow_right_of_lt_one₀ e0 e1 (show a < l - 1 by omega)
  linarith
end RankTwoModularityLifting.UnipotentMatrixRanks
end
end
section

open scoped Matrix
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing LocalLiftingRing.A LocalLiftingRing.B TameTaylorWilesSystems TameTaylorWilesSystems.TameRingComponents IsLocalRing Matrix.GeneralLinearGroup Topology

noncomputable section
namespace RankTwoModularityLifting.UnipotentMatrixRanks
variable {l a : ℕ} [Fact l.Prime] {K : Fld} {P : Ideal Zb} {R : Rep a (Ol l)} {τ φ : G}

def J (l : ℕ) [Fact l.Prime] (c : ℝ) (h : 0 ≤ c) : Ideal (Ol l) where
  carrier := {x | ‖(x : Ql l)‖ ≤ c}
  add_mem' {x y} hx hy := (IsUltrametricDist.norm_add_le_max (x : Ql l) (y : Ql l)).trans (max_le hx hy)
  zero_mem' := by show ‖(0 : Ql l)‖ ≤ c; simpa using h
  smul_mem' r x hx := by
    show ‖(r : Ql l) * (x : Ql l)‖ ≤ c
    have h1 : ‖(r : Ql l)‖ ≤ 1 := mem_padicClosureIntegers_iff_norm_le_one₂.1 r.2
    have h2 : ‖(x : Ql l)‖ ≤ c := hx
    rw [norm_mul]
    nlinarith [norm_nonneg (r : Ql l), norm_nonneg (x : Ql l)]

theorem mem_J {c : ℝ} {h : 0 ≤ c} {x : Ol l} : x ∈ J l c h ↔ ‖(x : Ql l)‖ ≤ c := Iff.rfl

theorem J_pow {c : ℝ} (h : 0 ≤ c) (k : ℕ) : J l c h ^ k ≤ J l (c ^ k) (pow_nonneg h k) := by
  induction k with
  | zero => exact fun x _ => by simpa [mem_J] using LocalLiftingRing.B.nle x
  | succ k ih =>
    rw [pow_succ]
    refine Ideal.mul_le.2 fun x hx y hy => ?_
    have := mul_le_mul (ih hx) hy (norm_nonneg _) (pow_nonneg h k)
    rw [mem_J, ← pow_succ] at *
    simpa using this

abbrev mk (ε : ℝ) (he : 0 < ε) := Ideal.Quotient.mk (J l ε he.le)

theorem map_sub_one_apply₂ (u : GL (Fin a) (Ol l)) (i j : Fin a) : ((map (algebraMap (Ol l) (Ql l)) u).val - 1) i j =
    ((u.val i j - (1 : GL (Fin a) (Ol l)).val i j : Ol l) : Ql l) := by
  by_cases h : i = j <;> simp [h, Matrix.one_apply]

theorem tors (u : GL (Fin a) (Ol l)) (h : map (residue (Ol l)) u = 1) {ε : ℝ} (he : 0 < ε) :
    ∃ b : ℕ, map (mk (l := l) ε he) u ^ l ^ b = 1 := by
  obtain ⟨c, c0, c1, hc⟩ := exists_lt (lt_of_red (ρ := fun _ => u) (g := 1) h)
  have d0 : 0 ≤ max c ‖(l : Ql l)‖ := c0.trans (le_max_left _ _)
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one he (max_lt c1 (norm_l (l := l)))
  refine lpow' (𝔟 := J l _ d0) (mem_J.2 ?_) (fun i j => mem_J.2 ?_) _ (k := k) ?_
  · simpa using le_max_right c _
  · exact le_max_of_le_left ((congrArg norm (map_sub_one_apply₂ u i j)).symm.le.trans (hc i j))
  · rw [Ideal.mk_ker]
    exact (J_pow d0 k).trans fun x hx => mem_J.2 ((mem_J.1 hx).trans hk.le)

theorem sm {H : Subgroup G} (h : IsRep H R) {ε : ℝ} (he : 0 < ε) : Sm H (push (mk (l := l) ε he) R) := by
  have h1 : (gen R 1).val = 1 := by simp [gen, AutomorphyLiftingStatement.IsHom.one h.1]
  have h2 : ∀ i j, ∀ᶠ g in 𝓝[(H : Set G)] 1, ‖((gen R g).val - 1) i j‖ < ε := fun i j => by
    have := Metric.tendsto_nhds.1 (continuousOn_pi.1 (continuousOn_pi.1 h.2 i) j 1 H.one_mem) ε he
    simpa [h1, dist_eq_norm, Matrix.sub_apply] using this
  obtain ⟨U, hU, hs⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1
    (Filter.eventually_all.2 fun i => Filter.eventually_all.2 (h2 i))
  obtain ⟨N, fd, hN⟩ := (krullTopology_mem_nhds_one_iff _ _ _).1 hU
  refine ⟨N, fd, fun g a b => ?_⟩
  have h3 : Cong (J l ε he.le) (R g) 1 := fun i j => mem_J.2
    ((congrArg norm (map_sub_one_apply₂ (R g) i j)).symm.le.trans (hs ⟨hN b, a⟩ i j).le)
  simpa [push] using cong_mk.1 h3

theorem zp (hτ : GeneratesProLInertia l K P τ) (hR : IsRep (loc K P) R) (hr : ∀ g ∈ loc K P, red R g = 1) {g : G}
    (hg : g ∈ Ine P ⊓ Gal K) {ε : ℝ} (he : 0 < ε) :
    ∃ n : ℤ, map (mk (l := l) ε he) (R τ) ^ n = map (mk ε he) (R g) :=
  Subgroup.mem_zpowers_iff.1 (hτ.2 _ (push (mk ε he) R) (IsHom.push _ (hR.1.mono ile))
    (sm ⟨hR.1.mono ile, hR.2.mono ile⟩ he) (fun g hg => tors (R g) (hr g (LocalLiftingRing.B.mem_loc_of_mem_inertia hg)) he) g hg)

theorem sep {x : Ol l} (h : ∀ ε (he : 0 < ε), x ∈ J l ε he.le) : x = 0 := by
  by_contra c
  have p : 0 < ‖(x : Ql l)‖ := norm_pos_iff.2 (by simpa using c)
  have := mem_J.1 (h _ (half_pos p))
  linarith

theorem generalLinear_eq_of_forall_quotient_eq {u v : GL (Fin a) (Ol l)} (h : ∀ ε (he : 0 < ε), map (mk (l := l) ε he) u = map (mk ε he) v) :
    u = v :=
  Units.ext (Matrix.ext fun i j => sub_eq_zero.1 (sep (l := l) fun ε he => cong_mk.2 (h ε he) i j))

theorem nat_nil {A : Type} [Ring A] {w : A} {k : ℕ} (h : (w - 1) ^ k = 0) (n : ℕ) : (w ^ n - 1) ^ k = 0 := by
  have c0 : Commute (w - 1) w := (Commute.refl w).sub_left (Commute.one_left w)
  have c : Commute (w - 1) (∑ i ∈ Finset.range n, w ^ i) :=
    Commute.sum_right _ _ _ fun i _ => c0.pow_right i
  rw [← mul_geom_sum, c.mul_pow, h, zero_mul]

theorem z_nil {A : Type} [Ring A] {w : Aˣ} {k : ℕ} (h : ((w : A) - 1) ^ k = 0) (n : ℤ) :
    (((w ^ n : Aˣ) : A) - 1) ^ k = 0 := by
  have hi : (((w⁻¹ : Aˣ) : A) - 1) ^ k = 0 := by
    have e : ((w⁻¹ : Aˣ) : A) - 1 = (-((w⁻¹ : Aˣ) : A)) * ((w : A) - 1) := by
      rw [neg_mul, mul_sub, Units.inv_mul, mul_one, neg_sub]
    have c : Commute (-((w⁻¹ : Aˣ) : A)) ((w : A) - 1) :=
      (((Commute.refl (w : A)).units_inv_left).sub_right (Commute.one_right _)).neg_left
    rw [e, c.mul_pow, h, mul_zero]
  cases n with
  | ofNat n => simpa using nat_nil h n
  | negSucc n =>
    rw [zpow_negSucc, ← inv_pow]
    simpa using nat_nil hi (n + 1)

theorem lift_nil (hτ : GeneratesProLInertia l K P τ) (hR : IsRep (loc K P) R) (hr : ∀ g ∈ loc K P, red R g = 1) {c k : ℕ}
    (h : (((R τ) ^ c).val - 1) ^ k = 0) {g : G} (hg : g ∈ Ine P ⊓ Gal K) : (((R g) ^ c).val - 1) ^ k = 0 := by
  refine Matrix.ext fun i j => sep (l := l) fun ε he => ?_
  obtain ⟨n, hn⟩ := zp hτ hR hr hg he
  have mv : ∀ u : GL (Fin a) (Ol l), (mk (l := l) ε he).mapMatrix ((u.val - 1) ^ k) =
      ((map (mk (l := l) ε he) u).val - 1) ^ k := fun u => by simp [map_pow, map_sub]
  have h1 := mv (R τ ^ c)
  rw [h, map_zero] at h1
  have h2 := z_nil h1.symm n
  have h3 : map (mk (l := l) ε he) (R τ ^ c) ^ n = map (mk ε he) (R g ^ c) := by
    rw [map_pow, map_pow, ← hn, ← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul, mul_comm]
  rw [h3, ← mv] at h2
  exact Ideal.Quotient.eq_zero_iff_mem.1 (congrFun₂ h2 i j)

theorem rel (A : Away l K P) (hτ : GeneratesProLInertia l K P τ) (hφ : IsFrob K P φ) (hR : IsRep (loc K P) R)
    (hr : ∀ g ∈ loc K P, red R g = 1) : R φ * R τ * (R φ)⁻¹ = R τ ^ residueFieldCard₃ K P := by
  have f1 := LocalLiftingRing.B.frob_loc A.1 A.2.1 hφ
  have t1 := LocalLiftingRing.B.mem_loc_of_mem_inertia hτ.1
  have hc := cI f1 hτ.1
  have e : R (φ * τ * φ⁻¹) = R τ ^ residueFieldCard₃ K P := generalLinear_eq_of_forall_quotient_eq fun ε he => by
    have := trel A (IsHom.push (mk (l := l) ε he) (hR.1.mono ile)) (sm ⟨hR.1.mono ile, hR.2.mono ile⟩ he) f1 hφ.2
      hτ.1 (by
        obtain ⟨b, hb⟩ := tors (R (φ * τ * φ⁻¹) * (R τ ^ residueFieldCard₃ K P)⁻¹) (by
          have r1 : map (residue (Ol l)) (R (φ * τ * φ⁻¹)) = 1 := hr _ (LocalLiftingRing.B.mem_loc_of_mem_inertia hc)
          have r2 : map (residue (Ol l)) (R τ) = 1 := hr _ t1
          rw [map_mul, map_inv, map_pow, r1, r2]; simp) he
        exact ⟨b, by simpa [push, residueFieldCard₃] using hb⟩)
    simpa [push, residueFieldCard₃] using this
  rw [← e, hR.1 _ (mul_mem f1 t1) _ (inv_mem f1), hR.1 _ f1 _ t1, AutomorphyLiftingStatement.IsHom.inv hR.1 f1]
end RankTwoModularityLifting.UnipotentMatrixRanks
end
end
section

open scoped Matrix NumberField
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing LocalLiftingRing.A LocalLiftingRing.B TameTaylorWilesSystems TameTaylorWilesSystems.TameRingJordanTypes TameTaylorWilesSystems.TameRingComponents IsLocalRing Matrix.GeneralLinearGroup Polynomial

noncomputable section
namespace RankTwoModularityLifting.UnipotentMatrixRanks
variable {l a : ℕ} [Fact l.Prime] {K : Fld} [NumberField K] {P : Ideal Zb} {R : Rep a (Ol l)} {τ φ : G}

theorem one_lt_q (hP : P.IsMaximal) : 1 < residueFieldCard₃ K P := by
  have : Finite (𝓞 K ⧸ P.under (𝓞 K)) := Ideal.finiteQuotientOfFreeOfNeBot _ (under_ne_bot K P)
  have h1 : 0 < Nat.card (𝓞 K ⧸ P.under (𝓞 K)) := Nat.card_pos
  have h2 := qv_ne_one_of_isMaximal (P := P) K
  unfold residueFieldCard₃ at *
  omega

theorem rt (A : Away l K P) (hτ : GeneratesProLInertia l K P τ) (hφ : IsFrob K P φ) (hR : IsRep (loc K P) R)
    (hr : ∀ g ∈ loc K P, red R g = 1) {α : Ql l} (h : (gen R τ).val.charpoly.IsRoot α) :
    ∃ b : ℕ, α ^ l ^ b = 1 := by
  have q1 : 1 < residueFieldCard₃ K P := one_lt_q A.2.1
  have e : gen R φ * gen R τ * (gen R φ)⁻¹ = gen R τ ^ residueFieldCard₃ K P := by
    have := congrArg (Matrix.GeneralLinearGroup.map (algebraMap (Ol l) (Ql l))) (rel A hτ hφ hR hr)
    rwa [map_mul, map_mul, map_inv, map_pow] at this
  have cp : ((gen R τ).val ^ residueFieldCard₃ K P).charpoly = (gen R τ).val.charpoly := by
    rw [← Units.val_pow_eq_pow_val, ← e, Units.val_mul, Units.val_mul, Matrix.coe_units_inv]
    exact Matrix.charpoly_units_conj (gen R φ) (gen R τ).val
  have it : ∀ i, (gen R τ).val.charpoly.IsRoot (α ^ residueFieldCard₃ K P ^ i) := fun i => by
    induction i with
    | zero => simpa using h
    | succ i ih => rw [pow_succ, pow_mul]; exact cp ▸ root_pow ih _
  obtain ⟨c, c0, c1, hc⟩ := exists_lt (lt_of_red (hr τ (LocalLiftingRing.B.mem_loc_of_mem_inertia hτ.1)))
  have n1 : ‖α - 1‖ < 1 := (eig_le c0 hc h).trans_lt c1
  have a0 : α ≠ 0 := by rintro rfl; simp at n1
  have key : ∀ i j, i < j → α ^ residueFieldCard₃ K P ^ i = α ^ residueFieldCard₃ K P ^ j → ∃ b : ℕ, α ^ l ^ b = 1 := fun i j hij e => by
    have hlt : residueFieldCard₃ K P ^ i < residueFieldCard₃ K P ^ j := Nat.pow_lt_pow_right q1 hij
    have hN : α ^ (residueFieldCard₃ K P ^ j - residueFieldCard₃ K P ^ i) = 1 := mul_left_cancel₀ (pow_ne_zero (residueFieldCard₃ K P ^ i) a0) (by
      rw [← pow_add, Nat.add_sub_cancel' hlt.le, mul_one, e])
    have N0 : residueFieldCard₃ K P ^ j - residueFieldCard₃ K P ^ i ≠ 0 := by omega
    obtain ⟨b, m, hm, e'⟩ := Nat.exists_eq_pow_mul_and_not_dvd N0 l (Fact.out : l.Prime).ne_one
    exact ⟨b, HeckeEigensystems.pow_l_eq_one (e' ▸ hN) n1 hm⟩
  obtain ⟨i, j, hij, e⟩ : ∃ i j : ℕ, i ≠ j ∧ α ^ residueFieldCard₃ K P ^ i = α ^ residueFieldCard₃ K P ^ j := by
    by_contra c
    exact Set.infinite_of_injective_forall_mem (f := fun i : ℕ => α ^ residueFieldCard₃ K P ^ i)
      (fun i j e => by_contra fun n => c ⟨i, j, n, e⟩) (fun i => it i)
      (finite_setOfPred_isRoot (Matrix.charpoly_monic (gen R τ).val).ne_zero)
  rcases lt_or_gt_of_ne hij with h' | h'
  · exact key i j h' e
  · exact key j i h' e.symm

theorem unif {S : Set (Ql l)} (hS : S.Finite) (h : ∀ x ∈ S, ∃ b : ℕ, x ^ l ^ b = 1) :
    ∃ c : ℕ, ∀ x ∈ S, x ^ l ^ c = 1 := by
  choose! b hb using h
  refine ⟨hS.toFinset.sup b, fun x hx => ?_⟩
  obtain ⟨d, e⟩ := Nat.exists_eq_add_of_le (Finset.le_sup (f := b) (hS.mem_toFinset.2 hx))
  rw [e, pow_add, pow_mul, hb x hx, one_pow]

theorem gm (u : GL (Fin a) (Ol l)) (c k : ℕ) : (algebraMap (Ol l) (Ql l)).mapMatrix (((u ^ c).val - 1) ^ k) =
    ((Matrix.GeneralLinearGroup.map (algebraMap (Ol l) (Ql l)) u).val ^ c - 1) ^ k := by
  simp only [map_pow, map_sub, map_one, Units.val_pow_eq_pow_val]; rfl

theorem lift' (hτ : GeneratesProLInertia l K P τ) (hR : IsRep (loc K P) R) (hr : ∀ g ∈ loc K P, red R g = 1) {c k : ℕ}
    (h : ((gen R τ).val ^ c - 1) ^ k = 0) {g : G} (hg : g ∈ Ine P ⊓ Gal K) :
    ((gen R g).val ^ c - 1) ^ k = 0 := by
  have inj : Function.Injective (RingHom.mapMatrix (m := Fin a) (algebraMap (Ol l) (Ql l))) :=
    fun x y e => Matrix.map_injective Subtype.val_injective e
  have h0 : ((R τ ^ c).val - 1) ^ k = 0 := inj (by rw [map_zero, gm]; exact h)
  show ((Matrix.GeneralLinearGroup.map (algebraMap (Ol l) (Ql l)) (R g)).val ^ c - 1) ^ k = 0
  rw [← gm, lift_nil hτ hR hr h0 hg, map_zero]
end RankTwoModularityLifting.UnipotentMatrixRanks

namespace RankTwoModularityLifting
open UnipotentMatrixRanks

theorem nil : T.Nil := fun l a s _ n σ h1 ha =>
  ⟨jordanTypeEquations_one_of_unipotent n σ h1 ha, fun h => by simpa using pow_nil (σ := σ) (N := 1) fun α hα => by simpa using h α hα,
    fun _ _ h hl hn => root_of_unity_eq_one_of_norm_sub_one_pow_le h hl hn⟩

theorem root : T.Root := by
  intro a l _ K _ P R hP hl hR hr
  have A : Away l K P := ⟨inferInstance, hP, hl⟩
  refine ⟨fun g hg α hα => ?_, fun τ k hτ h g hg => ?_⟩
  · obtain ⟨τ, hτ⟩ := exists_inertia_generator A
    obtain ⟨φ, hφ⟩ : ∃ φ, IsFrob K P φ := by have := hP; exact WeilDeligneTheory.ex_frob K P
    obtain ⟨c, hc⟩ := unif (finite_setOfPred_isRoot (Matrix.charpoly_monic (gen R τ).val).ne_zero)
      fun x hx => rt A hτ hφ hR hr hx
    have h2 := root_pow hα (l ^ c)
    rw [charpoly_of_unipotent _ (lift' hτ hR hr (pow_nil hc) hg), IsRoot.def, eval_pow, eval_sub, eval_X, eval_one] at h2
    exact ⟨c, by_contra fun n => pow_ne_zero a (sub_ne_zero.2 n) h2⟩
  · simpa using lift' (c := 1) hτ hR hr (by simpa using h) hg

theorem uni : AutomaticUnipotence := by
  intro a l _ K _ P R l2 hP hl hR hb g hg
  have l3 : 2 < l := lt_of_le_of_ne (Fact.out : l.Prime).two_le (Ne.symm l2)
  have hr : ∀ g ∈ loc K P, red R g = 1 := fun g hg => Units.ext (by
    refine Matrix.ext fun i j => ?_
    have e : residue (Ol l) ((R g).val i j - (1 : GL (Fin a) (Ol l)).val i j) = 0 :=
      res_iff.2 ((congrArg norm (map_sub_one_apply₂ (R g) i j)).symm.le.trans_lt ((hb g hg i j).trans_lt norm_l))
    rw [map_sub, sub_eq_zero] at e
    simpa [AutomorphyLiftingStatement.red, Matrix.one_apply, apply_ite] using e)
  refine (nil l a a (fun _ => 1) _ (fun _ => rfl) (by simp)).2.1 fun α hα => ?_
  obtain ⟨m, hm⟩ := (root a l K P R hP hl hR hr).1 g hg α hα
  exact root_of_unity_eq_one_of_norm_sub_one_pow_le (a := 1) hm (by omega) (by simpa using eig_le (norm_nonneg _) (hb g (LocalLiftingRing.B.mem_loc_of_mem_inertia hg)) hα)
end RankTwoModularityLifting

end
end
