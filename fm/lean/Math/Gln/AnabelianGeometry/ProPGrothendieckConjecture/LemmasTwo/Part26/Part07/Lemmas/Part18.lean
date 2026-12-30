import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part07.Lemmas.Part21

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.G
open Filter Topology
theorem tw_of (tg : InertiaProPTameLayersGood) (za : VanishingCycleExists) (zb : Z.ZB') : CellTowerStatement := by
  intro p hp X N θ c U l n md th wl lp hl pn kU hq
  have pq : HasOrderPrimeToP p c := primeToP_order_of_tower_action th.1
  have oU : IsOpen (U.toSubgroup : Set X.P) := U.isOpen
  have nU : U.toSubgroup.Normal := U.isNormal'
  have h : ∀ y, c y ∈ U.toSubgroup ↔ y ∈ U.toSubgroup := cm_iff pq U.toOpenSubgroup fun d m => (kU d m).1
  have lp' : l ≠ p := fun e => hl (e ▸ (dvd_mul_left p 2).mul_right n)
  have l2 : l ≠ 2 := fun e => hl (e ▸ (dvd_mul_right 2 p).mul_right n)
  have ln : ¬ l ∣ n := fun d => hl (d.mul_left _)
  have n0 : n ≠ 0 := fun e => pn (e ▸ dvd_zero p)
  obtain ⟨z, zD, zt, zV, zF⟩ := za p X U l wl lp lp'
  obtain ⟨zf, O0, lO0, zO0, cO0⟩ := zF _ rfl
  have key : ∀ q, ∃ Q : Subgroup U.toSubgroup, IsOpenNormalOfPrimePowerIndex q Q ∧ (∀ κ ∈ tw_K c U.toSubgroup, ∀ d ∈ Q, κ d ∈ Q) ∧ (q = l → Q ≤ O0 ∧ ∀ u, u * z * u⁻¹ * z⁻¹ ∈ Q) ∧
      (q.Prime → q ∣ n → ∀ (i : ℕ) (r : U.toSubgroup), (∀ u, r * (tw_k c U.toSubgroup h ^ i) u * r⁻¹ * u⁻¹ ∈ Q) → ∀ j, q ^ j ∣ n → q ^ j ∣ i) := fun q => by
    by_cases ql : q = l
    · obtain ⟨Q, lQ, sQ, le, st⟩ := tw_core (c := c) (S := {x | ∃ y ∈ {y : U.toSubgroup | ∀ f : U.toSubgroup →* Multiplicative (ZMod l), Continuous f → f y = 1}, ∃ u, x = y * u * y⁻¹ * u⁻¹}) (T := (O0 : Set U.toSubgroup)) lp pq oU lO0.1 O0.one_mem (by
        rintro κ k _ ⟨y, m, u, rfl⟩
        exact ⟨κ y, fun f cf => m (f.comp κ) (cf.comp k.1), κ u, by simp⟩)
      exact ⟨Q, ql ▸ lQ, st, fun _ => ⟨le O0 lO0 subset_rfl (by rintro _ ⟨y, m, u, rfl⟩; exact cO0 y m u), fun u => by simpa [mul_assoc] using Q.inv_mem (sQ ⟨z, zf, u, rfl⟩)⟩, fun _ d => (ln (ql ▸ d)).elim⟩
    · by_cases qn : q.Prime ∧ q ∣ n
      · obtain ⟨Q, lQ, st, hQ⟩ := exists_stable_quotient_prime_pow_dvd_outer_order qn.1 pq oU h (m := n / q) (zb p X N θ c U q md th wl h qn.1 (fun e => pn (e ▸ qn.2)) (n / q) (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero n0) qn.2) qn.1.pos).ne') (hq q qn.1 qn.2)
        exact ⟨Q, lQ, st, fun e => (ql e).elim, fun _ _ i r hr j dj => hQ i r hr j (by rwa [Nat.mul_div_cancel' qn.2])⟩
      · exact ⟨⊤, ⟨isOpen_univ, inferInstance, 0, by simp⟩, fun _ _ _ _ => Subgroup.mem_top _, fun e => (ql e).elim, fun a b => (qn ⟨a, b⟩).elim⟩
  choose Q lQ st Ql Qn using key
  obtain ⟨I, hI⟩ : ∃ I : Subgroup U.toSubgroup, I = ⨅ q ∈ (l * n).primeFactors, Q q := ⟨_, rfl⟩
  have oI : IsOpen (I : Set U.toSubgroup) := by rw [hI]; simp only [Subgroup.coe_iInf]; exact isOpen_biInter_finset fun q _ => (lQ q).1
  have mI : ∀ x, x ∈ I ↔ ∀ q ∈ (l * n).primeFactors, x ∈ Q q := fun x => by rw [hI]; simp only [Subgroup.mem_iInf]
  have ne0 : l * n ≠ 0 := mul_ne_zero lp.ne_zero n0
  have pf : ∀ q ∈ (l * n).primeFactors, q.Prime ∧ q ≠ p := fun q m => by
    obtain ⟨a, b, -⟩ := Nat.mem_primeFactors.1 m
    refine ⟨a, fun e => ?_⟩
    rcases a.dvd_mul.1 b with d | d
    · exact lp' (((Nat.prime_dvd_prime_iff_eq a lp).1 d).symm.trans e)
    · exact pn (e ▸ d)
  have zq : ∀ q ∈ (l * n).primeFactors, q ≠ l → z ∈ Q q := fun q m ne => tw_pro (pf q m).1 lp ne (lQ q) zt
  have kK : (tw_k c U.toSubgroup h).toMonoidHom ∈ tw_K c U.toSubgroup := ⟨(pq.1.comp continuous_subtype_val).subtype_mk _, .inl fun _ => rfl⟩
  let cj : X.P → (U.toSubgroup →* U.toSubgroup) := fun s => ((MulAut.conj s).toMonoidHom.comp U.toSubgroup.subtype).codRestrict U.toSubgroup fun d => nU.conj_mem d d.2 s
  have cK : ∀ s, cj s ∈ tw_K c U.toSubgroup := fun s => ⟨Continuous.subtype_mk (by show Continuous fun d : U.toSubgroup => s * d.1 * s⁻¹; fun_prop) _, .inr ⟨s, fun _ => rfl⟩⟩
  refine ⟨⟨I.map U.toSubgroup.subtype, oU.isOpenMap_subtype_val _ oI⟩, z.1, ⟨Subgroup.map_subtype_le I, ?_, z.2, ?_, ?_, ?_, ?_⟩, zD, tendsto_subtype_rng.1 zt, zV, Q, lQ,
    hI ▸ Subgroup.comap_map_eq_self_of_injective U.toSubgroup.subtype_injective I⟩
  · rintro _ ⟨d, m, rfl⟩
    exact ⟨⟨tw_k c U.toSubgroup h d, (mI _).2 fun q a => st q _ kK d ((mI d).1 m q a), rfl⟩, fun s _ => ⟨cj s d, (mI _).2 fun q a => st q _ (cK s) d ((mI d).1 m q a), rfl⟩⟩
  · rintro ⟨d, m, e⟩
    obtain ⟨-, nl, el, il⟩ := lQ l
    have d2 : d = z ^ 2 := Subtype.ext e
    exact zO0 ((Ql l rfl).1 (tw_cop (Nat.Coprime.pow_right el ((Nat.coprime_primes Nat.prime_two lp).2 l2.symm)) (d2 ▸ (mI d).1 m l (Nat.mem_primeFactors.2 ⟨lp, dvd_mul_right l n, ne0⟩)) (il ▸ (Q l).pow_index_mem z)))
  · exact ⟨tw_k c U.toSubgroup h z * z⁻¹, (mI _).2 fun q a => tw_pro (pf q a).1 hp.out (pf q a).2 (lQ q) (tendsto_subtype_rng.2 ((tg p X).1 _ (tw_in th zD))), rfl⟩
  · refine fun u m => ⟨⟨u, m⟩ * z * ⟨u, m⟩⁻¹ * z⁻¹, (mI _).2 fun q a => ?_, rfl⟩
    by_cases ql : q = l
    · exact (Ql q ql).2 _
    · exact (Q q).mul_mem ((lQ q).2.1.conj_mem z (zq q a ql) _) ((Q q).inv_mem (zq q a ql))
  · refine fun i r mr hr => (Nat.dvd_iff_prime_pow_dvd_dvd i n).2 fun q j qp dj => ?_
    by_cases j0 : j = 0
    · simp [j0]
    have qn : q ∣ n := (dvd_pow_self q j0).trans dj
    refine Qn q qp qn i ⟨r, mr⟩ (fun u => ?_) j dj
    obtain ⟨d, m, e⟩ := hr u u.2
    have : d = ⟨r, mr⟩ * (tw_k c U.toSubgroup h ^ i) u * ⟨r, mr⟩⁻¹ * u⁻¹ := Subtype.ext (e.trans (by simp [coe_restrict_aut_pow_apply]))
    exact this ▸ (mI d).1 m q (Nat.mem_primeFactors.2 ⟨qp, qn.mul_left l, ne0⟩)
end ProPGrothendieck.MotivicMarkedExtensions.T1.G
