import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyThree.Part13.Part33
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyThree.Part13.Part57

noncomputable section
namespace ProPGrothendieck.CurveTowers.W
open Multiplicative ProPGrothendieck.CuspidalExtension ProPGrothendieck.MeasureValuedCocycles ProPGrothendieck.OrbifoldSurfaceGroup ProPGrothendieck.CurveTowers.T.B
open ProPGrothendieck.CurveTowers.A.P (Su k1_grp padicPairSubgroup cocycle_conj_eq_translate k1_m K1e exists_closed_subgroup_mem_iff_forall_dvd padicInt_isUnit_of_not_prime_dvd k1_2)
open scoped Classical
variable {p : ℕ} [hp : Fact p.Prime] {Y : Su p}
theorem sum_range_prime_pow_shift_of_periodic (k : ℕ) (φ : ℤ_[p] → ℤ_[p]) (h : ∀ z c, φ (z + p ^ k * c) = φ z) (z) : ∑ i ∈ Finset.range (p ^ k), φ (-i - z) = ∑ i ∈ Finset.range (p ^ k), φ (-i) := by
  obtain ⟨c, e⟩ := Ideal.mem_span_singleton.1 (PadicInt.appr_spec k z)
  rw [Finset.sum_congr rfl fun (i : ℕ) _ => show φ (-i - z) = φ (-i - z.appr k) by rw [← h _ c, ← e]; ring_nf]
  induction z.appr k with
  | zero => simp
  | succ n o =>
    have := (Finset.sum_range_succ' (fun i => φ (-i - n)) (p ^ k)).symm.trans (Finset.sum_range_succ _ _)
    rw [← h (-(p ^ k : ℕ) - n) 1, o] at this
    simpa [add_comm, add_left_comm, add_assoc, sub_eq_add_neg] using this
theorem exists_hom_eq_sum_conj {r : ℕ} (S : CuspidalExtension.ProPSurfaceGroup p 1 (r + 1) Y.Q) {τ s : Y.Q →* Multiplicative ℤ_[p]} (c : Continuous τ) (c' : Continuous s) (z : ∀ i : Fin r, τ (S.c i.succ (ofAdd 1)) = 1 ∧ s (S.c i.succ (ofAdd 1)) = 1) {t} (t1 : τ t = ofAdd 1) (t2 : (p : ℤ_[p]) ^ 1 ∣ (s t).toAdd) :
    ∃ e w, k1A τ s (Set.range fun i : Fin r => S.c i.succ (ofAdd 1)) t e w ∧ (∀ g h, (p : ℤ_[p]) ∣ e 0 (g * h) - (e 0 g + e 0 h - 2 * (s g).toAdd * (τ h).toAdd)) ∧
      ∀ k, ∃ Φ : Y.Q →* Multiplicative ℤ_[p], Continuous Φ ∧ ∀ x, τ x = 1 → ∑ i ∈ Finset.range (p ^ k), w k (t ^ i * x * (t ^ i)⁻¹) = (Φ x).toAdd := by
  let ρ : Y.Q → ℤ_[p] × ℤ_[p] := fun g => (toAdd (τ g), toAdd (s g))
  have cρ : Continuous ρ := (continuous_toAdd.comp c).prodMk (continuous_toAdd.comp c')
  obtain ⟨F, f, f1, -⟩ := k1_grp S (ρ := ρ) (fun g h => by simp [ρ]) cρ fun i => by simp [ρ, z]
  choose W w1 w2 using fun k => (f k).2.2 1
  have tn : ∀ k d (n : ℕ), ρ d ∈ padicPairSubgroup p k 1 → F k ((t ^ n)⁻¹ * d * t ^ n) 0 = F k d (0 + ((n : ℤ_[p]), 0)) := fun k d n o => by
    rw [cocycle_conj_eq_translate (f k).1 o, ← (f k).1.2.2.1 d (0 + ((n : ℤ_[p]), 0)) (0, n * (s t).toAdd) (k1_m.2 ⟨dvd_zero _, t2.mul_left _⟩)]
    simp [ρ, t1]
  have ad : ∀ {F H}, K1e S ρ F H → ∀ a b, ρ a ∈ H → F (a * b) 0 = F a 0 + F b 0 := fun f a b o => by rw [f.1, sub_eq_add_neg, f.2.2.1 _ _ _ (neg_mem o)]
  have kl : ∀ {F H}, K1e S ρ F H → ∀ d ∈ Subgroup.normalClosure (Set.range fun i : Fin r => S.c i.succ (ofAdd 1)), (τ d = 1 ∧ s d = 1) ∧ F d 0 = 0 := fun {F H} f d m => by
    obtain ⟨A, -, a⟩ := exists_closed_subgroup_mem_iff_forall_dvd (n := 0) (ρ := ρ) (F := F) (fun g h x => by rw [f.1, sub_self]) f.2.1
    have : ((τ.ker ⊓ s.ker) ⊓ A).Normal := ⟨fun d m g => ⟨(inferInstance : (τ.ker ⊓ s.ker).Normal).conj_mem d m.1 g, (a _).2 fun x => by
      have := cocycle_conj_eq_translate f (d := d) (by simp only [ρ, show τ d = 1 from m.1.1, show s d = 1 from m.1.2]; exact H.zero_mem) g⁻¹ x
      rw [inv_inv] at this
      exact this ▸ (a d).1 m.2 _⟩⟩
    have := Subgroup.normalClosure_le_normal (N := (τ.ker ⊓ s.ker) ⊓ A) (Set.range_subset_iff.2 fun i => ⟨z i, (a _).2 fun x => by rw [f.2.2.2]⟩) m
    exact ⟨this.1, zero_dvd_iff.1 ((a d).1 this.2 0)⟩
  refine ⟨fun k g => F k g 0, fun k g => W k g 0, ⟨fun k => ⟨(f k).1.2.1 0, (w1 k).2.1 0, fun a b o => ⟨fun o' => ad (f k).1 a b (k1_m.2 ⟨o, o'⟩), ad (w1 k) a b (k1_m.2 ⟨o, by simp⟩)⟩,
    fun d m => ⟨(kl (w1 k) d m).1.1, (kl (w1 k) d m).1.2, (kl (f k).1 d m).2, (kl (w1 k) d m).2⟩, fun d o => ⟨fun o' => ?_, fun o' => ?_⟩⟩, fun d g o => ?_⟩, f1, fun k => ⟨.mk' (fun x => ofAdd (∑ i ∈ Finset.range (p ^ k), W k x (-i, 0))) fun x y => by
      rw [← ofAdd_add, ← sum_range_prime_pow_shift_of_periodic k (fun z => W k y (z, 0)) (fun z c => by simpa using (w1 k).2.2.1 y (z, 0) (p ^ k * c, 0) (k1_m.2 (by simp))) (ρ x).1, ← Finset.sum_add_distrib]
      exact congrArg ofAdd (Finset.sum_congr rfl fun i _ => by rw [(w1 k).1, ← (w1 k).2.2.1 y _ (0, (ρ x).2) (k1_m.2 (by simp))]; simp [ρ]), continuous_ofAdd.comp (continuous_finsetSum _ fun _ _ => (w1 k).2.1 _), fun x o => Finset.sum_congr rfl fun i _ => by
      have := cocycle_conj_eq_translate (w1 k) (d := x) (k1_m.2 (by simp [ρ, o])) (t ^ i)⁻¹ 0
      rw [inv_inv, ← (w1 k).2.2.1 x _ (0, (ρ (t ^ i)).2) (k1_m.2 (by simp))] at this
      simpa [ρ, t1] using this⟩⟩
  · have := tn k d 1 (k1_m.2 ⟨o', o⟩)
    rw [pow_one, Nat.cast_one] at this
    beta_reduce
    rw [this]
    exact w2 k d (k1_m.2 ⟨o', o⟩)
  · beta_reduce
    rw [(f k).2.1, Finset.sum_range]
    exact Finset.sum_congr rfl fun i _ => (tn _ d _ (k1_m.2 ⟨o', o⟩)).symm
  · have := f1 g (g⁻¹ * d * g)
    rw [← mul_assoc, mul_inv_cancel_left] at this
    convert dvd_sub (f1 d g) this using 1
    simp [ρ, o]
    ring
theorem exists_continuousHom_pullback_pair {N} {y : Fin (N + 2) → Y.Q} (fe : A.IsFreeProPOn₂ p y) {G : Type} [Group G] [TopologicalSpace G] [Pf G] {M} {z : Fin (M + 2) → G} (fz : A.IsFreeProPOn₂ p z) : ∃ (T : CuspidalExtension.ProPSurfaceGroup p 1 (N + 1) Y.Q) (τ₀ s₀ : Y.Q →ₜ* Multiplicative ℤ_[p]), (∀ i : Fin N, τ₀ (T.c i.succ (ofAdd 1)) = 1 ∧ s₀ (T.c i.succ (ofAdd 1)) = 1) ∧ τ₀ (y 0) = ofAdd 1 ∧ s₀ (y 0) = 1 ∧
    ∀ τ s : G →* Multiplicative ℤ_[p], Continuous τ → Continuous s → ∃ π : G →ₜ* Y.Q, (∀ x, τ₀ (π x) = τ x) ∧ (∀ x, s₀ (π x) = s x) ∧ ∀ i, τ (z i) = 1 → s (z i) = 1 → π (z i) = 1 := by
  have : Pf Y.Q := {}
  have := (padicPowersInProPGroups_holds p).1
  obtain ⟨T, h⟩ := exists_isProPSurfaceGroup_genus_one_cusps fe
  choose f hf using fun k => exists_continuous_hom_map_basis fe (padicPowersInProPGroups_holds p).2.1 (Pi.mulSingle k (ofAdd 1))
  choose X hX using fun k => ((padicPowersInProPGroups_holds p).2.2 _ fe.1 (y k)).exists
  have e : ∀ k j t, f k (X j t) = if j = k then t else 1 := fun k j t => (DFunLike.congr_fun (continuous_hom_padicInt_ext_one ((f k).comp (X j)).toMonoidHom (if j = k then .id _ else 1) ((f k).comp _).continuous (by split_ifs; exacts [continuous_id, continuous_const])
    (by by_cases o : j = k <;> simp [hX, hf, o])) t).trans (by split_ifs <;> rfl)
  refine ⟨T, f 0, f 1, fun i => by simp [h, hf, Pi.mulSingle_apply, Fin.ext_iff], by simp [hf], by simp [hf], fun τ s c c' => (exists_continuous_hom_map_basis fz fe.1 fun i => X 0 (τ (z i)) * X 1 (s (z i))).imp fun π o => ⟨?_, ?_, fun i a b => by simp [o, a, b]⟩⟩
  exacts [A.mem_closed_subgroup_of_free_generators_mem fz (((f 0).comp π).toMonoidHom.eqLocus τ) (isClosed_eq ((f 0).comp π).continuous c) fun i => show f 0 (π _) = _ by simp [o, e],
    A.mem_closed_subgroup_of_free_generators_mem fz (((f 1).comp π).toMonoidHom.eqLocus s) (isClosed_eq ((f 1).comp π).continuous c') fun i => show f 1 (π _) = _ by simp [o, e]]
omit hp in
set_option maxHeartbeats 600000 in
theorem k2_holds : K2 := by
  rintro p hp Y γ r S t ⟨g2, -⟩ l s σ o f _ u d ⟨⟨⟨-, c1, r1⟩, -⟩, ⟨⟨-, c2, r2⟩, -⟩, sσ, cp⟩ kK hf rfl t1 t2
  have : Pf Y.Q := {}
  have := profinite_of_isOpen_subgroup_torsion _ l.U.isOpen
  have := (padicPowersInProPGroups_holds p).1
  obtain ⟨γ, rfl⟩ := Nat.exists_eq_add_of_le' g2
  obtain ⟨g, n, T, i, q, ε, a, v, cs, -, -, ⟨i0, y, y1, x, rfl⟩, key⟩ := gr_cs S l.U o
  have lk : ∀ (τ : l.U.toSubgroup →* Multiplicative ℤ_[p]) k (d : l.U.toSubgroup), d.1 ∈ CurveTowers.T.B.CharacterLevelSubgroup₂ τ k ↔ (p : ℤ_[p]) ^ k ∣ (τ d).toAdd := fun τ k d => (mem_Lk_iff τ k d).trans ⟨fun h => h.2, fun h => ⟨d.2, h⟩⟩
  have le : ∀ (τ : l.U.toSubgroup →* Multiplicative ℤ_[p]) k, CurveTowers.T.B.CharacterLevelSubgroup₂ τ k ≤ l.U.toSubgroup := fun τ k => Subgroup.map_subtype_le _
  have cu0 : ∀ (d : l.U.toSubgroup) j x s, d.1 = x * S.c j s * x⁻¹ → d.1 ∈ Kf S l.U ∅ 0 := fun d j x s e => Subgroup.le_topologicalClosure _ (Subgroup.subset_closure ⟨d.2, j, x, s, by simp [CuspIsIndexedIn], by simp [e]⟩)
  have kc : ∀ {τ : l.U.toSubgroup →* Multiplicative ℤ_[p]}, (∀ d, d.1 ∈ Kf S l.U ∅ 0 → τ d = 1) → ∀ b t, τ (T.c b (ofAdd t)) = 1 := fun h b t => by simpa using h _ (cu0 _ _ _ _ (key b ((a b)⁻¹.1 * t)).symm)
  let η : Fin (n + 2 * g + 2 + 2) ≃ Fin n ⊕ Fin (g + 2) ⊕ Fin (g + 2) := Fintype.equivOfCardEq (by simp; omega)
  obtain ⟨T₁, τ₀, s₀, z0, -, -, pb⟩ := exists_continuousHom_pullback_pair (Fe_cusps_succ_and_surface_generators (N := r + 2 * γ + 2) S (Fintype.equivOfCardEq (by simp; omega))) (Fe_cusps_succ_and_surface_generators T η)
  obtain ⟨π, p1, p2, p3⟩ := pb l.τ s c1 c2
  replace p1 : ∀ x, τ₀.toMonoidHom (π x) = l.τ x := p1
  replace p2 : ∀ x, s₀.toMonoidHom (π x) = s x := p2
  replace p3 : ∀ (j : Fin n) t, π (T.c j.succ (ofAdd t)) = 1 := fun j => padicHom_mem_of_isClosed_of_one_mem _ π.toMonoidHom.ker (isClosed_singleton.preimage π.continuous) (by simpa [kc r1, kc r2] using p3 (η.symm (.inl j)))
  obtain ⟨e, w, ⟨A, -⟩, h, Φ⟩ := exists_hom_eq_sum_conj T₁ (τ := τ₀.toMonoidHom) (s := s₀.toMonoidHom) τ₀.continuous s₀.continuous z0 ((p1 d).trans t1) (p2 d ▸ (lk _ _ _).1 t2)
  have e1 := fun k => ((A k).2.2.2.1 1 (one_mem _)).2.2
  have B : ∀ x b, (p : ℤ_[p]) ^ 1 ∣ (s x).toAdd → (p : ℤ_[p]) ∣ e 0 (π (b⁻¹ * x * b)) - e 0 (π x) - 2 * (s b).toAdd * (l.τ x).toAdd := fun x b ⟨c, o⟩ => by
    have := h (π b) (π (b⁻¹ * x * b))
    rw [← map_mul π, ← mul_assoc, mul_inv_cancel_left, map_mul π] at this
    convert (dvd_sub (h (π x) (π b)) this).sub (dvd_mul_right _ (2 * c * (l.τ b).toAdd)) using 1
    simp [p1, p2, o, -map_mul, -map_inv, show l.τ (b⁻¹ * x * b) = l.τ x by simp, -ContinuousMonoidHom.coe_toMonoidHom]
    ring
  have k0 : CuspIsIndexedIn S l.U {y * q 0 * S.c 0 x} 0 (q 0) := part13_lemma2 (t := x) y1 rfl ⟨rfl, _, Finset.mem_singleton_self _, 1, one_mem _, 1, by simp⟩
  have kr : ∀ x ∈ l.K, ∃ g : l.U.toSubgroup, g ∈ π.toMonoidHom.ker ∧ g.1 = x := fun x m => Subgroup.topologicalClosure_minimal (t := π.toMonoidHom.ker.map l.U.toSubgroup.subtype) _ ((Subgroup.closure_le _).2 (by
    rintro x ⟨m, j, z, c, k, e⟩
    obtain ⟨b, w, y, rfl, h, -, e⟩ := gr_dn _ cs key ⟨x, m⟩ j z c.toAdd (by simpa using e)
    obtain ⟨b, rfl⟩ := Fin.exists_succ_eq.2 fun o : b = 0 => k (h (by rw [o, i0]; exact k0))
    exact ⟨⟨x, m⟩, by simp [e, p3], rfl⟩)) (l.U.isClosed.isClosedMap_subtype_val _ (isClosed_singleton.preimage π.continuous)) (kK m)
  have cj : ∀ t, y * q 0 * S.c 0 x * S.c 0 t * (y * q 0 * S.c 0 x)⁻¹ = y * (q 0 * S.c (i 0) t * (q 0)⁻¹) * y⁻¹ := fun t => by rw [conj_mul_padicHom_eq_conj, i0]; group
  obtain rfl : ε 0 = f := by
    have : ∀ t, (p : ℤ_[p]) ^ ε 0 ∣ t ↔ (p : ℤ_[p]) ^ f ∣ t := fun t => by rw [← hf, cj, ← cs.1, mul_mem_cancel_right (inv_mem y1), mul_mem_cancel_left y1]; rfl
    have k := fun a b => (pow_dvd_pow_iff (NeZero.ne (p : ℤ_[p])) PadicInt.prime_p.not_isUnit (n := a) (m := b)).1
    exact le_antisymm (k _ _ ((this _).2 dvd_rfl)) (k _ _ ((this _).1 dvd_rfl))
  obtain ⟨G, b₀, hG, eG⟩ : ∃ G b : l.U.toSubgroup, G = b⁻¹ * T.c 0 (ofAdd (a 0)) * b ∧ cu S 0 (y * q 0 * S.c 0 x) ^ p ^ ε 0 = G := ⟨_, (⟨y, y1⟩ * v 0)⁻¹, rfl, by
    rw [cu, conj_pow, ← sh_nat, cj, Nat.cast_pow, ← mul_one ((p : ℤ_[p]) ^ _), key]; simp [mul_assoc]⟩
  rw [eG]
  have g1 : l.τ G = 1 := by simp [hG, kc r1]
  have g3 : s G = 1 := by simp [hG, kc r2]
  have a0 : ∀ a b, (p : ℤ_[p]) ^ 1 ∣ (s a).toAdd → e 0 (π (a * b)) = e 0 (π a) + e 0 (π b) := fun a b o => map_mul π a b ▸ ((A 0).2.2.1 _ _ (by simp)).1 (p2 a ▸ o)
  obtain ⟨e', w', c, n1, n2, n3, n4⟩ := k2_up l (CurveTowers.T.B.CharacterLevelSubgroup₂ s 1) d G (e := fun k => extendFromSubgroup fun d => 1 * e k (π d)) (w := fun k => extendFromSubgroup fun d => 1 * w k (π d)) (fun k => ⟨k1_gl (f := fun d => e k (π d)) _ ((A k).1.comp π.continuous) (inf_le_left.trans (le _ _))
      (fun a b m => map_mul π a b ▸ ((A k).2.2.1 _ _ (p1 a ▸ (lk _ _ _).1 m.1)).1 (p2 a ▸ (lk _ _ _).1 m.2)) fun x m => by
        obtain ⟨x, o, rfl⟩ := kr x m
        replace o : π x = 1 := o
        exact ⟨x.2, ⟨(lk _ _ _).2 (by simp [← p1, o]), (lk _ _ _).2 (by simp [← p2, o])⟩, by simp [o, e1]⟩, k1_gl (f := fun d => w k (π d)) _ ((A k).2.1.comp π.continuous) (le _ _)
      (fun a b m => map_mul π a b ▸ ((A k).2.2.1 _ _ (p1 a ▸ (lk _ _ _).1 m)).2) fun x m => by
        obtain ⟨x, o, rfl⟩ := kr x m
        replace o : π x = 1 := o
        exact ⟨x.2, (lk _ _ _).2 (by simp [← p1, o]), by simp [o, e1]⟩, fun x m => by
      lift x to l.U.toSubgroup using le _ _ m
      simpa only [← Subgroup.coe_pow, ← Subgroup.coe_inv, ← Subgroup.coe_mul, k1_x, lk, one_mul, p1, map_mul π, map_inv π, map_pow π] using (A k).2.2.2.2 (π x) (p2 x ▸ (lk _ _ _).1 m)⟩)
    (fun x m => l.cl.2.2.conj_mem' ⟨x, l.cl.1.1 m⟩ m d) t2 (fun k => ⟨(lk _ _ (d ^ p ^ k)).2 (by simp [t1]), fun x m => (lk _ _ ⟨x, le _ _ m⟩).2 ((pow_dvd_pow _ k.le_succ).trans ((lk _ _ _).1 m)),
      fun x m => (lk _ _ (d⁻¹ * ⟨x, le _ _ m⟩ * d)).2 (by simpa using (lk _ _ ⟨x, le _ _ m⟩).1 m), fun j => ⟨(lk _ _ (d ^ j * G * (d ^ j)⁻¹)).2 (by simp [g1]), (lk _ _ (d ^ j * G * (d ^ j)⁻¹)).2 (by simp [g3])⟩, by
      obtain ⟨Φ, f1, f2⟩ := Φ k
      have := map_rel_eq_prod_of_commGroup (Φ.comp π.toMonoidHom) T.a T.b fun j => T.c j (ofAdd 1)
      rw [T.one, map_one, Fin.prod_univ_succ] at this
      have : Φ (π (T.c 0 (ofAdd (a 0)))) = 1 := padicHom_mem_of_isClosed_of_one_mem _ (Φ.comp π.toMonoidHom).ker (isClosed_singleton.preimage (f1.comp π.continuous)) (by simpa [p3] using this.symm) _
      simp only [← Subgroup.coe_pow, ← Subgroup.coe_inv, ← Subgroup.coe_mul, k1_x, one_mul, map_mul π, map_inv π, map_pow π, f2 _ ((p1 G).trans g1)]
      simp [hG, this]⟩) (fun o => cp (by
      rw [k1_x, one_mul] at o
      let V : OpenSubgroup Y.Q := ⟨_, isOpen_Lk c2 1⟩
      have := profinite_of_isOpen_subgroup_torsion _ V.isOpen
      obtain ⟨_, _, T', _, _, _, a', v', cs', -, -, -, key'⟩ := gr_cs S V 1
      let ι : V.toSubgroup →* l.U.toSubgroup := Subgroup.inclusion (le s 1)
      let E : V.toSubgroup →* Multiplicative ℤ_[p] := .mk' (fun x => ofAdd (e 0 (π (ι x)))) fun x y => congrArg ofAdd (a0 (ι x) (ι y) ((lk _ _ _).1 x.2))
      have cE : Continuous E := (A 0).1.comp (π.continuous.comp (continuous_subtype_val.subtype_mk _))
      obtain ⟨L, ⟨l1, l2, l3⟩, -⟩ := surfaceUniversalProperty_holds p _ _ _ T' _ (padicPowersInProPGroups_holds p).2.1 (E ∘ T'.a) (E ∘ T'.b) 1 (by simp [CuspidalExtension.rel, List.prod_ofFn])
      have cD : IsClosed {z : ℤ_[p] | z ∈ Ideal.span {(p : ℤ_[p])}} := by
        convert (isCompact_range (continuous_const_mul (p : ℤ_[p]))).isClosed using 1
        exact Set.ext fun _ => Ideal.mem_span_singleton.trans (exists_congr fun _ => eq_comm)
      have c0 : ∀ t, (p : ℤ_[p]) ∣ e 0 (π (T.c 0 (ofAdd t))) := fun t => by
        obtain ⟨z, m, k⟩ := padicHom_mem_closed_subgroup_of_dvd (T.c 0) (((Ideal.span {(p : ℤ_[p])}).toAddSubgroup.toSubgroup.comap E).map ι) ((cD.preimage cE).isCompact.image (continuous_subtype_val.subtype_mk _)).isClosed (s := a 0) (t := t)
          ⟨⟨T.c 0 (ofAdd (a 0)), (lk _ _ _).2 (by simp [kc r2])⟩, Ideal.mem_span_singleton.2 (show _ ∣ e 0 (π (T.c 0 (ofAdd (a 0)))) by simpa [hG, mul_assoc, kc r1] using (B G b₀⁻¹ (by simp [g3])).add o), rfl⟩ (a 0).isUnit.dvd
        exact k ▸ Ideal.mem_span_singleton.1 m
      have cg : ∀ x, (p : ℤ_[p]) ∣ (L x).toAdd - e 0 (π (ι x)) := fun x => Ideal.mem_span_singleton.1 (closure_minimal ((Subgroup.closure_le ((Ideal.span {(p : ℤ_[p])}).toAddSubgroup.toSubgroup.comap (L.toMonoidHom / E))).2 (by
        rintro _ ((⟨j, rfl⟩ | ⟨j, rfl⟩) | ⟨j, rfl⟩)
        iterate 2 exact Subgroup.ker_le_comap _ _ (by simp [l1, l2])
        obtain ⟨b, z, y, -, -, -, k⟩ := gr_dn ∅ cs key (ι (v' j * T'.c j (ofAdd (a' j * (a' j)⁻¹.1)) * (v' j)⁻¹)) _ _ _ (key' j (a' j)⁻¹.1).symm
        have : (p : ℤ_[p]) ∣ (E (v' j * T'.c j (ofAdd (a' j * (a' j)⁻¹.1)) * (v' j)⁻¹)).toAdd := by
          change _ ∣ e 0 (π (ι _))
          rw [k]
          exact Fin.cases (by simpa [kc r1] using (B (T.c 0 (ofAdd (a 0 * y))) z⁻¹ (by simp [kc r2])).add (c0 (a 0 * y))) (fun b => by simp [p3, e1]) b
        exact Ideal.mem_span_singleton.2 (show _ ∣ (L _ / E _).toAdd by simpa [l3] using this))) (cD.preimage (L.continuous.div' cE)) (T'.dense x))
      obtain ⟨c, hc⟩ := (padicInt_isUnit_of_not_prime_dvd (x := (2 : ℤ_[p])) fun o => PadicInt.prime_p.not_dvd_one (k1_2 Y (by simpa using o))).exists_left_inv
      refine ⟨_, k1_gl (U := V.toSubgroup) (f := fun x => (L x).toAdd) c L.continuous le_rfl (fun a b _ => map_mul L a b) fun x m => ?_, fun x m => ?_⟩
      · obtain ⟨x, o, rfl⟩ := Subgroup.topologicalClosure_minimal (t := L.toMonoidHom.ker.map V.toSubgroup.subtype) _ ((Subgroup.closure_le _).2 (by
          rintro x ⟨m, j, z, c, -, e⟩
          have k : x ∈ V := (lk _ _ ⟨x, m⟩).2 (by simp [r2 _ (cu0 ⟨x, m⟩ j z c (by simpa using e))])
          obtain ⟨b, w, y, -, -, -, e⟩ := gr_dn ∅ cs' key' ⟨x, k⟩ j z c.toAdd (by simpa using e)
          exact ⟨⟨x, k⟩, by simp [e, show L (T'.c b _) = 1 from padicHom_mem_of_isClosed_of_one_mem _ L.toMonoidHom.ker (isClosed_singleton.preimage L.continuous) (l3 b) _], rfl⟩)) (V.isClosed.isClosedMap_subtype_val _ (isClosed_singleton.preimage L.continuous)) m
        exact ⟨x.2, x.2, o⟩
      have m' := (lk s 1 (σ⁻¹ * x * σ)).2 (by simpa using (lk _ _ _).1 m)
      rw [k1_x _ (⟨x, m⟩ : V.toSubgroup), show extendFromSubgroup _ (σ.1⁻¹ * x.1 * σ.1) = _ from k1_x _ (⟨_, m'⟩ : V.toSubgroup)]
      convert (((cg ⟨_, m'⟩).sub (cg ⟨_, m⟩)).add (B x σ ((lk _ _ _).1 m))).mul_left c using 1
      change _ = c * (_ - e 0 (π (σ⁻¹ * x * σ)) - (_ - e 0 (π x)) + _)
      rw [sσ, toAdd_ofAdd]
      linear_combination (l.τ x).toAdd * hc)) u
  refine ⟨e', w', n1, fun b m => ?_, n4⟩
  lift b to l.U.toSubgroup using m
  rw [n3 (b.1 * G.1 * b.1⁻¹) ⟨(lk _ _ (b * G * b⁻¹)).2 (by simp), (lk _ _ (b * G * b⁻¹)).2 (by simp [g3])⟩, ← n2, ← mul_sub, k1_x, show extendFromSubgroup _ (b.1 * G.1 * b.1⁻¹) = _ from k1_x _ (b * G * b⁻¹)]
  exact Dvd.dvd.mul_left (by simpa [g1] using B G b⁻¹ (by simp [g3])) _
end ProPGrothendieck.CurveTowers.W
