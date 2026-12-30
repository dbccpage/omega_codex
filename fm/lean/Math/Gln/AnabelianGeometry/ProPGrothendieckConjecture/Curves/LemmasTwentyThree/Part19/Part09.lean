import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyThree.Part19.Part08
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyThree.Part19.Part49
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyThree.Part19.Part39
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyThree.Part13.Part32

noncomputable section
namespace ProPGrothendieck.CurveTowers.W
open Multiplicative ProPGrothendieck.CuspidalExtension ProPGrothendieck.MeasureValuedCocycles ProPGrothendieck.OrbifoldSurfaceGroup ProPGrothendieck.CurveTowers.T.B
open scoped Classical
theorem cg_eq {p : ℕ} [Fact p.Prime] {a i j : ℕ} (h : (p : ℤ_[p]) ^ a ∣ (i : ℤ_[p]) - j) (m : i < p ^ a) (n : j < p ^ a) : i = j := Nat.ModEq.eq_of_lt_of_lt ((ZMod.natCast_eq_natCast_iff _ _ _).1 (by
  simpa [sub_eq_zero] using (PadicInt.ker_toZModPow a).ge (Ideal.mem_span_singleton.2 h))) m n
set_option maxHeartbeats 600000 in
theorem clusters_of_nodalCurveReduction (lg : UnramifiedClassesPairing) : CLg := by
  rintro p hp Y γ r S t re B τ s a j a0 j2 jp ⟨tB, -⟩ zτ tτ sτ zs ts ss nm
  have : Pf Y.Q := {}
  obtain ⟨g2, ⟨ct, tt, -⟩, tc, -⟩ := id re
  obtain ⟨γ, rfl⟩ := Nat.exists_eq_add_of_le' g2
  have cj : ∀ {G : Type} [Group G] (f : G →* Multiplicative ℤ_[p]) a b, f (a⁻¹ * b * a) = f b ∧ f (a * b * a⁻¹) = f b := fun f a b => by simp
  replace tc : ∀ i q x, t (q * S.c i (ofAdd x) * q⁻¹) = 1 := fun i q x => by simpa using part19_lemma2 S (K := t.ker) (isClosed_singleton.preimage ct) (tc i q) x
  have on : ∀ {U : Subgroup Y.Q} {s : U →* Multiplicative ℤ_[p]}, CurveTowers.T.K.ClassKillsSubgroup t.range s → Function.Surjective s → ∃ d, t d.1 = 1 ∧ s d = ofAdd 1 := fun k o => let ⟨u, e⟩ := o (ofAdd 1)
    ⟨u * (⟨_, k.1 ⟨u, rfl⟩⟩)⁻¹, by simp [tt], by rw [map_mul, map_inv, k.2.2 ⟨t u, _⟩ ⟨u, rfl⟩, e, inv_one, mul_one]⟩
  obtain ⟨s₀, σ, ⟨-, c0, k0⟩, σr, -, cp⟩ := lg p Y _ r S t re ⊤ τ le_top zτ (let ⟨d, o⟩ := on tτ sτ; ⟨d, o.1, (congrArg toAdd o.2).symm ▸ isUnit_one⟩)
  replace cp := cp B le_top s ⟨σ, tB σr⟩ rfl zs nm
  obtain ⟨d, d1, d2⟩ := on ts ss
  have lk : ∀ {U : Subgroup Y.Q} (τ : U →* Multiplicative ℤ_[p]) k (d : U), d.1 ∈ CurveTowers.T.B.CharacterLevelSubgroup₂ τ k ↔ (p : ℤ_[p]) ^ k ∣ (τ d).toAdd := fun τ k d => (mem_Lk_iff τ k d).trans ⟨fun h => h.2, fun h => ⟨d.2, h⟩⟩
  have le : ∀ k, CurveTowers.T.B.CharacterLevelSubgroup₂ s k ≤ B.toSubgroup := fun k => Subgroup.map_subtype_le _
  obtain ⟨U, hU⟩ : ∃ U : OpenNormalSubgroup Y.Q, ∀ x, x ∈ U ↔ (p : ℤ_[p]) ^ 1 ∣ (s₀ ⟨x, trivial⟩).toAdd := ⟨⟨⟨_, isOpen_Lk c0 1⟩, ⟨fun x m y => (lk s₀ 1 (⟨y, trivial⟩ * ⟨x, trivial⟩ * ⟨y, trivial⟩⁻¹)).2 (by
    rw [(cj s₀ _ _).2]; exact (lk s₀ 1 ⟨x, trivial⟩).1 m)⟩⟩, fun x => lk s₀ 1 ⟨x, trivial⟩⟩
  have tU : t.ker ≤ U.toSubgroup := fun x o => (hU x).2 (by rw [k0 _ o]; exact dvd_zero _)
  have eV : CurveTowers.T.B.CharacterLevelSubgroup₂ (s₀.comp (Subgroup.inclusion le_top)) 1 = B.toSubgroup ⊓ U.toSubgroup := Subgroup.ext fun x => (mem_Lk_iff _ _ _).trans ⟨fun o => ⟨o.1, (hU x).2 o.2⟩, fun o => ⟨o.1, (hU x).1 o.2⟩⟩
  obtain ⟨f, hf⟩ := part19_lemma4 S B 0 1
  have cs : ∀ (x : B.toSubgroup) i q y, x.1 = q * S.c i y * q⁻¹ → s x = 1 := fun x i q y e => zs.1.2.2 x (Subgroup.le_topologicalClosure _ (Subgroup.subset_closure ⟨x.2, i, q, y, by simp [CuspIsIndexedIn], by simp [e]⟩))
  obtain ⟨e, w, nc, r0, r1⟩ := k2_holds p Y _ r S t re ⟨B, Kf S B {1} 0, s, 0, 0, ⟨(gr_nm S B _ _).1, zs.1.2.1, fun x o => zs.1.2.2 x (Subgroup.topologicalClosure_mono (Subgroup.closure_mono (by exact fun _ ⟨m, i, q, y, _, e⟩ => ⟨m, i, q, y, by simp [CuspIsIndexedIn], e⟩)) o)⟩, Subgroup.isClosed_topologicalClosure _, (gr_nm S B _ _).2⟩
    _ _ 1 f _ 1 d cp le_rfl hf rfl d2 (eV.ge ⟨d.2, tU d1⟩)
  have n1 : ∀ k, IsClassKillingSubgroup (Kf S B {1} 0) (CurveTowers.T.B.CharacterLevelSubgroup₂ s k ⊓ U.toSubgroup) (e k) := fun k => by have := (nc k).1; rwa [eV, ← inf_assoc, inf_eq_left.2 (le k)] at this
  have n2 := fun k x (o : x ∈ CurveTowers.T.B.CharacterLevelSubgroup₂ s k ⊓ U.toSubgroup) => (nc k).2.2 x (eV.ge ⟨le k o.1, o.2⟩)
  have hm : ∀ {K H E}, IsClassKillingSubgroup (Y := Y) K H E → ∃ l : H →* Multiplicative ℤ_[p], CurveTowers.T.K.ClassKillsSubgroup K l ∧ ∀ x, (l x).toAdd = E x := fun {K H E} g =>
    ⟨.mk' (fun x => ofAdd (E x)) fun x y => g.2.1.2 _ x.2 _ y.2, ⟨g.1, continuousOn_iff_continuous_domRestrict.1 g.2.1.1, fun x o => g.2.2 _ o⟩, fun _ => rfl⟩
  choose l l1 l2 using fun k => hm (n1 k)
  have oO : ∀ k, IsOpen ((CurveTowers.T.B.CharacterLevelSubgroup₂ s k ⊓ U.toSubgroup : Subgroup _) : Set Y.Q) := fun k => (isOpen_Lk zs.1.2.1 k).inter U.isOpen
  obtain ⟨-, E, e1, e2, e3⟩ := nm_cu S (O := ⟨_, oO 0⟩) U.isNormal' (fun x => tU (by simpa using tc 0 1 x.toAdd)) (fun q => ⟨_, tB ⟨q, rfl⟩, tU (by simp [tt])⟩)
    (OpenSubgroup.ext fun x => and_congr_left' ⟨fun o => le 0 o, fun o => (lk s 0 ⟨x, o⟩).2 (by simp)⟩) hf (l 0) (l1 0) fun b m x o => by rw [l2, o]; exact r0 b m
  have st : ∀ k, NormCongruentModulo (l k) (l (k + 1)) p := fun k => by
    have h : CurveTowers.T.B.CharacterLevelSubgroup₂ s (k + 1) ⊓ U.toSubgroup ≤ CurveTowers.T.B.CharacterLevelSubgroup₂ s k ⊓ U.toSubgroup := fun x o => ⟨(lk s k ⟨x, le _ o.1⟩).2 ((pow_dvd_pow _ k.le_succ).trans ((lk _ _ _).1 o.1)), o.2⟩
    have : (CurveTowers.T.B.CharacterLevelSubgroup₂ s (k + 1) ⊓ U.toSubgroup).FiniteIndex := have := Subgroup.quotient_finite_of_isOpen _ (oO (k + 1)); Subgroup.finiteIndex_of_finite_quotient
    refine ⟨h, inferInstance, fun x => ?_⟩
    have m : (x ^ p).1 ∈ CurveTowers.T.B.CharacterLevelSubgroup₂ s (k + 1) := (lk s _ (⟨x, le _ x.2.1⟩ ^ p)).2 (by rw [map_pow, toAdd_pow, nsmul_eq_mul, pow_succ']; exact mul_dvd_mul_left (p : ℤ_[p]) ((lk s k ⟨x, _⟩).1 x.2.1))
    have := transferNorm_eq_prod_of_isTransversal h (t := fun i : Fin p => d.1 ^ (i * p ^ k)) ⟨fun i => ⟨(lk s k (d ^ _)).2 (by simp [d2]), U.toSubgroup.pow_mem (tU d1) _⟩, fun b o => by
      obtain ⟨c, q⟩ := (lk s k ⟨b, le _ o.1⟩).1 o.1
      have : ∀ i : Fin p, (d.1 ^ (i * p ^ k))⁻¹ * b ∈ CurveTowers.T.B.CharacterLevelSubgroup₂ s (k + 1) ⊓ U.toSubgroup ↔ (p : ℤ_[p]) ^ 1 ∣ c - i := fun i => (and_iff_left (U.toSubgroup.mul_mem (U.toSubgroup.inv_mem (U.toSubgroup.pow_mem (tU d1) _)) o.2)).trans
        ((lk s _ ((d ^ _)⁻¹ * ⟨b, le _ o.1⟩)).trans (by rw [pow_add, ← mul_dvd_mul_iff_left (pow_ne_zero k (NeZero.ne (p : ℤ_[p]))) (b := (p : ℤ_[p]) ^ 1)]; simp [q, d2, mul_sub, sub_eq_neg_add, mul_comm, mul_add]))
      have a := Ideal.mem_span_singleton.1 (PadicInt.appr_spec 1 c)
      exact ⟨⟨c.appr 1, by simpa using c.appr_lt 1⟩, (this _).2 a, fun i o => Fin.ext (cg_eq (a := 1) (by simpa using a.sub ((this i).1 o)) (by simp) (c.appr_lt 1))⟩⟩ (l (k + 1)) (x ^ p) (π := id)
      (c := fun i => ⟨_, (lk s _ ((d ^ (i * p ^ k))⁻¹ * ⟨_, le _ m⟩ * d ^ (i * p ^ k))).2 (by rw [(cj s _ _).1]; exact (lk _ _ _).1 m), U.isNormal'.conj_mem' _ (x ^ p).2.2 _⟩) fun i => by simp [mul_assoc]
    rw [show nT h _ x = l k x from (pow_left_inj hp.out.ne_zero).1 (by
      rw [← map_pow, ← map_pow, this]; exact toAdd.injective (by rw [l2, (n2 k _ (x ^ p).2).2 m, Finset.sum_range, toAdd_prod]; exact Finset.sum_congr rfl fun i _ => l2 _ _)), sub_self]
    exact dvd_zero _
  obtain ⟨L, hL⟩ : ∃ L : OpenSubgroup Y.Q, CurveTowers.T.B.CharacterLevelSubgroup₂ s a = L := ⟨⟨_, isOpen_Lk zs.1.2.1 a⟩, rfl⟩
  have nL : ∀ x ∈ CurveTowers.T.B.CharacterLevelSubgroup₂ s a, d.1⁻¹ * x * d ∈ CurveTowers.T.B.CharacterLevelSubgroup₂ s a := fun x o => (lk s a (d⁻¹ * ⟨x, le _ o⟩ * d)).2 (by rw [(cj s _ _).1]; exact (lk s a ⟨x, _⟩).1 o)
  have gW : ∀ n, IsClassKillingSubgroup (Kf S B {1} 0) (CurveTowers.T.B.CharacterLevelSubgroup₂ s a) ((clD d.1)^[n] (w a)) := Nat.rec (nc a).2.1 fun n g => by
    rw [Function.iterate_succ_apply']
    exact ⟨g.1, ⟨(g.2.1.1.comp (by fun_prop) nL).sub g.2.1.1, fun x m y o => by rw [clD, clD, clD, g.2.1.2 x m y o, show d.1⁻¹ * (x * y) * d = d.1⁻¹ * x * d * (d.1⁻¹ * y * d) by group, g.2.1.2 _ (nL x m) _ (nL y o)]; ring⟩,
      fun x o => by rw [clD, g.2.2 x o, g.2.2 (d.1⁻¹ * x * d) ((gr_nm S B _ _).2.conj_mem' ⟨x, le _ (g.1 o)⟩ o d), sub_zero]⟩
  choose W w1 w2 using fun n => hm (gW n)
  have pa : p ≤ p ^ a := Nat.le_self_pow a0 p
  have eg : cu S 0 1 ^ p ^ f = S.c 0 (ofAdd (p ^ f)) := by simp [cu, ← sh_nat]
  rw [eg] at r1
  have gL : ∀ n : ℕ, d.1 ^ n * S.c 0 (ofAdd (p ^ f)) * (d.1 ^ n)⁻¹ ∈ CurveTowers.T.B.CharacterLevelSubgroup₂ s a := fun n => (lk s a (d ^ n * ⟨_, by simpa using (hf _).2 dvd_rfl⟩ * (d ^ n)⁻¹)).2 (by rw [cs _ 0 _ _ rfl]; exact dvd_zero _)
  have rs : ∀ n, n + 2 ≤ p → ∀ i < p ^ a, (clD d.1)^[n] (w a) (d.1 ^ i * S.c 0 (ofAdd (p ^ f)) * (d.1 ^ i)⁻¹) = (-1) ^ (n + 1 + i) * (n + 1).choose i := Nat.rec (fun _ i o => (r1 a a0 i o).trans (by
      rcases i with _ | _ | i <;> simp [Nat.choose_eq_zero_of_lt])) fun n ih o i q => by
    rw [Function.iterate_succ_apply', clD, ih (by omega) i q]
    rcases i with _ | i
    · obtain ⟨m, k⟩ := Nat.exists_eq_succ_of_ne_zero q.ne'
      have y : d.1 ^ (m + 1) ∈ CurveTowers.T.B.CharacterLevelSubgroup₂ s a := (lk s a (d ^ _)).2 (by rw [← Nat.succ_eq_add_one, ← k]; simp [d2])
      have := (w2 n (⟨_, y⟩⁻¹ * ⟨_, gL m⟩ * ⟨_, y⟩)).symm.trans (by rw [(cj _ _ _).1, w2, ih (by omega) m (by omega), Nat.choose_eq_zero_of_lt (by omega)])
      rw [show ∀ y, d.1⁻¹ * (d.1 ^ 0 * y * (d.1 ^ 0)⁻¹) * d = (d.1 ^ (m + 1))⁻¹ * (d.1 ^ m * y * (d.1 ^ m)⁻¹) * d.1 ^ (m + 1) from fun y => by group]
      exact (congrArg (· - _) this).trans (by simp [pow_succ])
    rw [show ∀ y, d.1⁻¹ * (d.1 ^ (i + 1) * y * (d.1 ^ (i + 1))⁻¹) * d = d.1 ^ i * y * (d.1 ^ i)⁻¹ from fun y => by group, ih (by omega) i (by omega), Nat.succ_eq_add_one, Nat.choose_succ_succ' (n + 1)]; push_cast; ring
  let t' : CurveTowers.T.B.CharacterLevelSubgroup₂ s a →* CurveTowers.T.B.CharacterLevelSubgroup₂ s a := (t.comp (Subgroup.subtype _)).codRestrict _ fun x => (lk s a ⟨_, tB ⟨x, rfl⟩⟩).2 (by rw [ts.2.2 _ ⟨x, rfl⟩]; exact dvd_zero _)
  have c1 : Continuous (W (j - 2) / (W (j - 2)).comp t' :) := (w1 _).2.1.div' ((w1 _).2.1.comp ((ct.comp continuous_subtype_val).subtype_mk _))
  have ev : ∀ x i q y, x.1 = q * S.c i (ofAdd y) * q⁻¹ → (W (j - 2) / (W (j - 2)).comp t' :) x = W (j - 2) x := fun x i q y o => by simp [show t' x = 1 from Subtype.ext ((congrArg t o).trans (tc _ _ _))]
  have di : ∀ i < j, ∀ i' < p ^ a, ∀ u ∈ CurveTowers.T.B.CharacterLevelSubgroup₂ s a, ∀ y, d.1 ^ i' = u * d.1 ^ i * S.c 0 y → i' = i := fun i m i' m' u o y q => cg_eq (by
    have := cs ((⟨u, le _ o⟩ * d ^ i)⁻¹ * d ^ i') 0 1 y (by simp [q, mul_assoc])
    rw [map_mul, map_inv, inv_mul_eq_one] at this
    convert (lk s a ⟨u, _⟩).1 o
    simpa [d2, sub_eq_iff_eq_add] using congrArg toAdd this.symm) m' (by omega)
  have cl : ∀ E : CurveTowers.T.B.CharacterLevelSubgroup₂ s a →* Multiplicative ℤ_[p], Continuous E → IsClosed (E.ker.map (Subgroup.subtype _) : Set Y.Q) := fun E c => IsClosed.isClosedMap_subtype_val (s := (CurveTowers.T.B.CharacterLevelSubgroup₂ s a : Set Y.Q)) (hL ▸ L.isClosed) _ (isClosed_singleton.preimage c)
  have mm : ∀ (R : Subgroup (CurveTowers.T.B.CharacterLevelSubgroup₂ s a)) x, x.1 ∈ R.map (Subgroup.subtype _) ↔ x ∈ R := fun R x => Subgroup.mem_map_iff_mem Subtype.val_injective
  refine ⟨U, d, (Finset.range j).image (d.1 ^ ·), w a, e a, W (j - 2) / (W (j - 2)).comp t', l a, E, tU, d1, d2, (Finset.card_image_of_injOn fun i m i' m' q => di i' (by simpa using m') i (lt_of_lt_of_le (by simpa using m) (jp.trans pa)) 1 (one_mem _) 1
      (by simpa using q)).trans (Finset.card_range j), by
    simp only [CuspidalDiscAuxiliaryCondition, Finset.forall_mem_image, Finset.mem_range]
    rintro i m i' m' ⟨-, _, o, u, b, y, q⟩
    rw [di i m i' (by omega) u b y (Finset.mem_singleton.1 o ▸ q)], ⟨⟨hL ▸ (gr_nm S L _ _).1, c1, fun x o => (mm _ x).1 (Subgroup.topologicalClosure_minimal _ ((Subgroup.closure_le _).2 ?_) (cl _ c1) o)⟩, Finset.forall_mem_image.2 fun i m => ⟨⟨_, gL i⟩, _, rfl, ?_⟩⟩,
    ⟨fun _ ⟨x, o⟩ => o ▸ (lk s a ⟨_, tB ⟨x, rfl⟩⟩).2 (by rw [ts.2.2 _ ⟨x, rfl⟩]; exact dvd_zero _), c1, fun x ⟨y, o⟩ => by simp [show t' x = x from Subtype.ext ((congrArg t o.symm).trans ((tt y).trans o))]⟩,
    ⟨bot_le, (gW 0).2.1, fun x o => (gW 0).2.2 x ((bot_le : ⊥ ≤ Kf S B {1} 0) o)⟩, fun x => congrArg₂ (· - ·) (w2 _ x) (w2 _ (t' x)), (l1 a).2.1, fun x => ⟨l2 a x, (n2 a _ x.2).1 x.2.1⟩, e1,
    Nat.rec (motive := fun k => NormCongruentModulo E (l k) p) e2 (fun k o => Nm_trans₂ o (st k)) a, fun q x o => A.P.padicInt_isUnit_of_not_prime_dvd fun n => PadicInt.prime_p.not_dvd_one (by simpa using n.sub (e3 q x o))⟩
  · rintro x ⟨m, i, q, y, n, o⟩
    replace o : x = q * S.c i y * q⁻¹ := by simpa using o
    refine ⟨⟨x, m⟩, (ev _ i q y.toAdd o).trans ?_, rfl⟩
    by_cases k : CuspIsIndexedIn S B {1} i q
    swap
    · exact (w1 _).2.2 _ (Subgroup.le_topologicalClosure _ (Subgroup.subset_closure ⟨le _ m, i, q, y, k, by simp [o]⟩))
    obtain ⟨rfl, _, k, b, b1, z, rfl⟩ := k
    obtain rfl := Finset.mem_singleton.1 k
    obtain ⟨i, i1, i2⟩ : ∃ i < p ^ a, b * (d.1 ^ i)⁻¹ ∈ CurveTowers.T.B.CharacterLevelSubgroup₂ s a := ⟨_, PadicInt.appr_lt _ a, (lk s a (⟨b, b1⟩ * (d ^ _)⁻¹)).2 (by simpa [d2, sub_eq_add_neg] using Ideal.mem_span_singleton.1 (PadicInt.appr_spec a (s ⟨b, b1⟩).toAdd))⟩
    have ji : j ≤ i := not_lt.1 fun h => n ⟨rfl, _, Finset.mem_image_of_mem _ (Finset.mem_range.2 h), _, i2, z, by simp⟩
    rw [conj_mul_padicHom_eq_conj, mul_one] at o
    obtain ⟨c, q⟩ := (hf y.toAdd).1 (by simpa [o, mul_assoc] using mul_mem (mul_mem (inv_mem b1) (le _ m)) b1)
    obtain ⟨v, v1, v2⟩ := part19_lemma2 S (cl _ (w1 (j - 2)).2.1) ⟨⟨_, gL i⟩, toAdd.injective ((w2 _ _).trans (by rw [rs _ (by omega) i i1, Nat.choose_eq_zero_of_lt (by omega)]; simp)), rfl⟩ c
    rw [show (⟨x, m⟩ : CurveTowers.T.B.CharacterLevelSubgroup₂ s a) = ⟨_, i2⟩ * v * ⟨_, i2⟩⁻¹ from Subtype.ext (by simp [o, show v.1 = _ from v2, mul_comm c, ← q, mul_assoc]), map_mul, map_mul, map_inv, mul_inv_cancel_comm]; exact v1
  rw [Finset.mem_range] at m
  rw [ev _ 0 _ _ rfl, w2, rs _ (by omega) i (by omega)]
  refine (isUnit_one.neg.pow _).mul (A.P.padicInt_isUnit_of_not_prime_dvd fun n => ?_)
  have := hp.out.dvd_factorial.1 (Nat.choose_mul_factorial_mul_factorial (show i ≤ j - 2 + 1 by omega) ▸ ((PadicInt.norm_natCast_lt_one_iff.1 ((PadicInt.norm_lt_one_iff_dvd _).2 n)).mul_right _).mul_right _)
  omega
end ProPGrothendieck.CurveTowers.W
