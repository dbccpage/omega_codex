import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part07.Lemmas.Part08
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part24.SecondLemmas.Part16

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.G
open Filter Topology Multiplicative Subgroup ProPGrothendieck.CurveTowers.X.E ProPGrothendieck.MotivicMarkedExtensions.T1.B
open scoped Classical
theorem exists_cell_of_lattice (ga : IsotropicLatticesFromFreeQuotients) {p : ℕ} [hp : Fact p.Prime] {X : Fr p} {c τ σ} {I O : Subgroup X.P} [O.Normal] {z n k m S} (C : HfC O τ σ) (k0 : k ≠ 0) (q : HasOrderPrimeToP p c) (K : c ∈ HfK O z τ) (cI : IsClosed (I : Set X.P)) (sI : ∀ y, σ y ∈ I) (n2 : 1 < n)
    (sq : ∀ H : Subgroup X.P, IsOpen (H : Set X.P) → ∃ (h : ℕ) (a b : Fin h → H), IsProPSurfaceGroup p a b ∧ HfO p a b) (np : ¬ p ∣ (O ⊓ LevelSubgroupAt τ (k + 1)).relIndex (LevelSubgroupAt τ (k + 1))) (z1 : τ z = 1) (m0 : ¬ p ∣ m) (zc : ∀ u ∈ O, u * z * u⁻¹ * z⁻¹ ∈ O)
    (st : ∀ E ∈ HfL O z τ m S k, (E ∘ c ∈ HfL O z τ m S k ∧ ∀ s ∈ LevelSubgroupAt τ (k + 1), E ∘ MulAut.conj s ∈ HfL O z τ m S k) ∧ ((∀ x ∈ O ⊓ τ.ker, x ∈ I → (p : ℤ_[p]) ∣ E x) → ∀ x ∈ O ⊓ τ.ker, (p : ℤ_[p]) ∣ E x))
    {b} (b1 : b ∈ O ⊓ τ.ker) (b2 : ∀ i : ℕ, ∀ r ∈ τ.ker, (∀ E ∈ HfL O z τ m S k, (p : ℤ_[p]) ∣ E (r * (c ^ i) b * r⁻¹) - E b) → n ∣ i) : ∃ N, IsCellAtLevel c τ I z n (k + 1) (O ⊓ LevelSubgroupAt τ (k + 1)) N := by
  have nM : (O ⊓ τ.ker).Normal := inferInstance
  have oA (j) : IsOpen ((O ⊓ LevelSubgroupAt τ j :) : Set X.P) := C.2.2.2.2.inter (isOpen_level_of_continuous C.1)
  have p0 : (p : ℤ_[p]) ^ (k + 1) ≠ 0 := pow_ne_zero _ (NeZero.ne _)
  obtain ⟨_, _, _, -, o⟩ := sq _ (oA k)
  obtain ⟨h, α, β, sf, o'⟩ := sq _ (oA (k + 1))
  obtain ⟨t, t1, t2, t3, t4⟩ := exists_normalised_character_on_level C (k + 1)
  have s1 := section_mem_inf_level_of_pow_dvd C k.succ_ne_zero dvd_rfl
  have tL : t ∈ HfL O z τ m S k := hf_sa C o' p0 ⟨hf_T C.1 _, ((o'.2 _ (hf_T C.1 _)).2 _ (hf_T C.1 _)).2 (by simp [surfaceSymplecticPairing_apply, mul_comm]), fun x v => by simp [show τ x = 1 from v.2]⟩ t1 t2
  have ts : IsTameStep p c (LevelSubgroupAt τ (k + 1)) (O ⊓ LevelSubgroupAt τ (k + 1)) := ⟨q, fun d v => ⟨mem_level_iff_pow_dvd.2 (K.2.1 d ▸ mem_level_iff_pow_dvd.1 v), fun s _ => Normal.conj_mem inferInstance d v s⟩, fun d v => ⟨hf_kl K _ d v, fun s _ => Normal.conj_mem inferInstance d v s⟩, inf_le_right, np⟩
  let ρ := LinearMap.funLeft ℤ_[p] ℤ_[p] (Subtype.val : ↥(O ⊓ LevelSubgroupAt τ (k + 1)) → X.P)
  have la : IsStableClassLattice c (LevelSubgroupAt τ (k + 1)) ((HfL O z τ m S k).map ρ) := by
    rintro _ ⟨E, e, rfl⟩
    refine ⟨e.1.1.domRestrict, fun a b => e.1.2 a a.2 b b.2, fun κ u => ?_⟩
    obtain u | ⟨s, v, u⟩ := u
    exacts [⟨_, (st E e).1.1, funext fun y => congrArg E (u y).symm⟩, ⟨_, (st E e).1.2 s v, funext fun y => congrArg E (u y).symm⟩]
  obtain ⟨N, fq, kp, tN, g1, g2⟩ := ga p X c ⟨_, isOpen_level_of_continuous C.1⟩ ⟨_, oA _⟩ ts ((HfL O z τ m S k).map ρ) h α β 1 (ρ t) ⟨t, tL, rfl⟩ sf la (by
      rintro _ ⟨E, e, rfl⟩ u
      obtain ⟨G, a, b⟩ := exists_div_continuousHomOn_of_dvd E (NeZero.ne (p : ℤ_[p]))
      exact ⟨_, ⟨G, hf_sa C o' (NeZero.ne _) e (b _ e.1 fun x v => u ⟨x, v⟩ trivial) fun x v => a x (u ⟨x, v⟩ trivial), rfl⟩, funext fun y => (a y (u y trivial)).trans (nsmul_eq_mul p (G y)).symm⟩) (by
      have : Module.Finite ℤ_[p] ((HfL O z τ m S k).map ρ) := .of_injective ((LinearMap.funLeft _ _ (Sum.elim α β)).comp (Submodule.subtype _)) ((injective_iff_map_eq_zero _).2 (by
        rintro ⟨_, E, e, rfl⟩ u; exact Subtype.ext (funext fun y => (o'.2 E e.1).1 (congrFun u) y y.2)))
      obtain ⟨E, e, u⟩ := not_forall₂.1 (mt (b2 1 1 (one_mem _)) (by simpa using n2.ne'))
      have v := mul_mem (nM.conj_mem _ (aut_apply_mem_inf_ker (pow_mem K 1) b b1) 1) (inv_mem b1)
      rw [← hf_div (continuousHomOn_mono e.1 (hf_l0 _)) (nM.conj_mem _ (aut_apply_mem_inf_ker (pow_mem K 1) b b1) 1) b1] at u
      refine LinearIndependent.fintype_card_le_finrank (b := ![⟨_, t, tL, rfl⟩, ⟨_, E, e, rfl⟩]) (LinearIndependent.pair_iff.2 fun x y w => ?_)
      replace w (d) (a) : x * t d + y * E d = 0 := congrFun (congrArg Subtype.val w) ⟨d, a⟩
      obtain rfl : y = 0 := (mul_eq_zero.1 (by simpa only [t4 _ v, mul_zero, zero_add] using w _ (hf_l0 _ v))).resolve_right fun a => u ((dvd_zero _).trans (Eq.symm a).dvd)
      simpa [t3] using w _ s1) (fun E e => have a := la E ((Submodule.span_singleton_le_iff_mem _ ((HfL O z τ m S k).map ρ)).2 ⟨t, tL, rfl⟩ e); ⟨a.1, a.2.1, fun κ u => by
      obtain ⟨x, rfl⟩ := Submodule.mem_span_singleton.1 e
      convert e using 1
      refine funext fun y => congrArg (x * ·) (mul_left_cancel₀ p0 ((t2 _ (κ y).2).symm.trans (.trans ?_ (t2 _ y.2))))
      obtain u | ⟨s, -, u⟩ := u <;> simp [u, K.2.1]⟩) one_ne_zero (by
      rintro _ ⟨E, e, rfl⟩ _ ⟨G, g, rfl⟩; rw [pow_one]; exact prime_dvd_pairing_of_mem_lattice C k0 o o' e g)
  have nm : N ≤ O ⊓ τ.ker := fun d v => have a := fq.2.2.1 v; ⟨a.1, toAdd.injective ((t2 d a).trans (by rw [show t d = 0 from tN ⟨d, a⟩ v]; simp))⟩
  have lf (f : ↥(O ⊓ LevelSubgroupAt τ (k + 1)) →* Multiplicative (ZMod p)) (a : Continuous f) (b : ∀ d, d.1 ∈ N → f d = 1) : ∃ E ∈ HfL O z τ m S k, ∀ d v, (E d).toZMod = (f ⟨d, v⟩).toAdd := by
    obtain ⟨e, e1, e2⟩ := fq.2.2.2.2.2 _ le_rfl f (oA _) fq.2.2.1 a b
    obtain ⟨_, ⟨E, u, rfl⟩, v⟩ := g2 e e1
    exact ⟨E, u, fun d w => (sub_eq_zero.1 ((map_sub _ _ _).symm.trans ((r1_z _).2 (v ⟨d, w⟩)))).symm.trans (e2 _)⟩
  refine ⟨N, ts, kp, fq, nm.trans inf_le_right, ?_⟩
  rw [show O ⊓ LevelSubgroupAt τ (k + 1) ⊓ τ.ker = O ⊓ τ.ker from le_antisymm (inf_le_inf_right _ inf_le_left) (le_inf (hf_l0 _) inf_le_right)]
  refine ⟨⟨nm, fun u v => hf_fr (oA _) cI fq (fun f a b => ?_) u (hf_l0 _ v)⟩, z1, fun f a b => eq_zero_on_ker_of_stable_of_level_extension_zero C k.succ_ne_zero {f ∈ HfA _ (O ⊓ τ.ker) | ∀ a ∈ O ⊓ τ.ker, (a ∈ N → f a = 0) ∧ f (z * a * z⁻¹) = f a}
    (fun g u => ⟨u.1, sub_mem (hf_co u.1 _ (hf_cc _) fun d v => nM.conj_mem d v _) u.1, fun x v => ⟨fun w => ?_, congrArg₂ (· - ·) ?_ (u.2 x v).2⟩⟩) (fun g u F F1 F2 x v => ?_) f ⟨⟨a, fun x v => (b x v).2.2⟩, fun x v => ⟨(b x v).1, (b x v).2.1⟩⟩,
    b, b1, fun i r u v => b2 i r u fun E e => ?_⟩
  · obtain ⟨E, e, w⟩ := lf f a fun d v => b d (.inl v)
    have y (d v) (i : d ∈ I) := (r1_z _).1 ((w d v).trans (b _ (.inr i)))
    exact MonoidHom.ext fun d => (w d d.2).symm.trans ((r1_z _).2 (hf_z C k.succ_ne_zero e.1 ((st E e).2 fun x v => y x (hf_l0 _ v)) (y _ s1 (sI _)) d d.2))
  · exact sub_eq_zero.2 (((u.2 _ (nM.conj_mem x v _)).1 ((kp x w).2 _ s1.2)).trans ((u.2 x v).1 w).symm)
  · generalize σ _ = s at s1
    simpa [mul_assoc] using (hf_c2 u.1 (a := s * z) (b := z * s) ⟨by simpa [mul_assoc] using zc s s1.1, by simp [z1]⟩ v).trans (.trans (by simp [mul_assoc]) (u.2 _ (nM.conj_mem x v s)).2)
  · obtain ⟨E, e, w⟩ := lf (hf_hom F1) (hf_hc F1) fun d v => (F2 _ (nm v)).trans ((u.2 _ (nm v)).1 v)
    have y (i : ℕ) : g (z ^ i * x * (z ^ i)⁻¹) = g x := i.rec (by simp) fun i y => (congrArg g (by simp [pow_succ', mul_assoc])).trans ((u.2 _ (nM.conj_mem x v (z ^ i))).2.trans y)
    have := congrArg PadicInt.toZMod (e.2.2 x v).2.1
    rw [map_sum, Finset.sum_congr rfl fun i _ => (w _ (hf_l0 _ (nM.conj_mem x v _))).trans ((F2 _ (nM.conj_mem x v _)).trans (y i)), map_zero, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at this
    exact (mul_eq_zero.1 this).resolve_left (mt (ZMod.natCast_eq_zero_iff _ _).1 m0)
  obtain ⟨l, l1, l2⟩ := g1 _ ⟨E, e, rfl⟩
  have w := nM.conj_mem _ (aut_apply_mem_inf_ker (pow_mem K i) b b1) r
  rw [← hf_div (continuousHomOn_mono e.1 (hf_l0 _)) w b1]
  exact (dvd_sub_right (v l l1 ⟨_, hf_l0 _ (mul_mem w (inv_mem b1))⟩ rfl)).1 (pow_one (p : ℤ_[p]) ▸ l2 _)
theorem hf_of (_st : B.ST) (ga : IsotropicLatticesFromFreeQuotients) : CellsExist := by
  rintro p hp X c τ I n q cτ τc cI - pI ⟨t, tI, t1⟩ - n2 ⟨O, oO⟩ z ⟨ou, ko, zU, z2, cz, zc, tw⟩ z1 np fin
  dsimp only at *
  have N : O.Normal := ⟨fun d v g => (ko d v).2 g trivial⟩
  have nM : (O ⊓ τ.ker).Normal := inferInstance
  obtain ⟨σ, cσ, hσ⟩ := hf_sec cτ cI pI tI t1
  have pm (d) (v : d ∈ LevelSubgroupAt τ 1) : d ^ O.relIndex (LevelSubgroupAt τ 1) ∈ O := (O.subgroupOf _).pow_index_mem ⟨d, v⟩
  have C : HfC O τ σ := ⟨cτ, cσ, fun y => (hσ y).2, fun y v => by
    obtain ⟨e, k⟩ := pI ⟨O.subgroupOf I, oO.preimage continuous_subtype_val⟩
    have : σ (ofAdd y) ^ p ^ e ∈ O := by rw [← k]; exact (O.subgroupOf I).pow_index_mem ⟨_, (hσ _).1⟩
    exact (QuotientGroup.eq_one_iff _).1 ((pow_eq_one_iff_of_coprime ((hp.out.coprime_iff_not_dvd.2 np).pow_left e)).1 ⟨(QuotientGroup.eq_one_iff _).2 this, (QuotientGroup.eq_one_iff _).2 (pm _ (mem_level_iff_pow_dvd.2 (by simpa [hσ])))⟩), oO⟩
  have sq (H : Subgroup X.P) (o : IsOpen (H : Set X.P)) : ∃ a b : Fin (H.index * (X.g - 1) + 1) → H, IsProPSurfaceGroup p a b ∧ HfO p a b := (X.sq.2 ⟨H, o⟩ p hp.out).imp fun _ u => u.imp fun _ v => ⟨v, pairing_property_of_isProPSurfaceGroup GoodReductionTowerFrames.classesAndPairing_holds o X.odd v⟩
  have K : c ∈ HfK O z τ := ⟨q.1, τc, fun d v => (ko d v).1, cz⟩
  have cK (r) (v : r ∈ LevelSubgroupAt τ 1) : MulAut.conj r ∈ HfK O z τ := ⟨hf_cc r, by simp, fun d u => N.conj_mem d u r, zc r v⟩
  have l1 {r} (v : r ∈ τ.ker) : r ∈ LevelSubgroupAt τ 1 := (hf_l0 (O := ⊤) 1 ⟨trivial, v⟩).2
  obtain ⟨m, m0, hm⟩ := hf_or C q K (GoodReductionTowerFrames.relIndex_Lw_eq_pow_and_exists_order ⟨O ⊓ LevelSubgroupAt τ 1, oO.inter (isOpen_level_of_continuous cτ)⟩ hp.out.ne_zero (GoodReductionTowerFrames.layer_property_of_primes (X.sq.2 _) p hp.out.ne_zero)).1
  let Γ : Submonoid (MulAut X.P) := ⟨⟨{γ | ∃ r ∈ τ.ker, ∃ i : ℕ, γ = MulAut.conj r * c ^ i}, by
    rintro _ _ ⟨r, u, i, rfl⟩ ⟨s, v, j, rfl⟩
    exact ⟨r * (c ^ i) s, mul_mem u (((pow_mem K i).2.1 s).trans v), i + j, MulEquiv.ext fun x => by simp [pow_add, mul_assoc]⟩⟩, 1, one_mem _, 0, by simp⟩
  have gK : Γ ≤ HfK O z τ := by rintro _ ⟨r, u, i, rfl⟩; exact mul_mem (cK r (l1 u)) (pow_mem K i)
  have gr {r} (v : r ∈ τ.ker) : MulAut.conj r ∈ Γ := ⟨r, v, 0, by simp⟩
  obtain ⟨ι, _, ρ, R, -⟩ := exists_isCosetRepresentatives_card_eq O τ.ker (relIndex_ne_zero_of_isOpen₂ oO _)
  obtain ⟨δ, δ1, δ2⟩ : ∃ δ : ι × Fin m → MulAut X.P, (∀ j, δ j ∈ Γ) ∧ ∀ γ ∈ Γ, ∃ j, ∀ E ∈ HfA ℤ_[p] (O ⊓ τ.ker), ∀ x ∈ O ⊓ τ.ker, E (γ x) = E (δ j x) := ⟨fun j => MulAut.conj (ρ j.1) * c ^ j.2.1, fun j => ⟨_, R.1 _, _, rfl⟩, by
    rintro _ ⟨r, u, i, rfl⟩
    obtain ⟨j, v⟩ := R.2.1 r u
    refine ⟨(j, ⟨i % m, Nat.mod_lt _ m0.bot_lt⟩), fun E e x w => (hf_c2 e (b := ρ j) ⟨N.mem_comm v, τ.ker.mul_mem u (inv_mem (R.1 j))⟩ (aut_apply_mem_inf_ker (pow_mem K i) x w)).trans ?_⟩
    have y (l : ℕ) : (E ∘ MulAut.conj (ρ j)) ((c ^ (m * l + i % m)) x) = (E ∘ MulAut.conj (ρ j)) ((c ^ (i % m)) x) := l.rec (by simp) fun l y => by
      rw [← y, Nat.mul_succ, add_right_comm, add_comm, pow_add]; exact hm _ (hf_co e _ (hf_cc _) fun d v => nM.conj_mem d v _) _ (aut_apply_mem_inf_ker (pow_mem K _) x w)
    exact (Nat.div_add_mod i m ▸ y (i / m) :)⟩
  choose χ hχ using fun f : ↥(O ⊓ τ.ker) →* Multiplicative (ZMod p) => show ∃ x, f x = 1 → f = 1 from by_contra fun u => (not_exists.1 u 1) fun _ => MonoidHom.ext fun x => (Classical.not_imp.1 (not_exists.1 u x)).1
  let B := {f : ↥(O ⊓ τ.ker) →* Multiplicative (ZMod p) | Continuous f ∧ ∀ d, d.1 ∈ I → f d = 1}
  let S := {x | ∃ γ ∈ Γ, ∃ f ∈ B, γ (χ f) = x}
  have gS {γ} (u : γ ∈ Γ) : ∀ x ∈ S, γ x ∈ S := by rintro _ ⟨γ', v, f, w, rfl⟩; exact ⟨_, mul_mem u v, f, w, rfl⟩
  let L := HfL O z τ (O.relIndex (LevelSubgroupAt τ 1)) S
  have gL {γ} (u : γ ∈ Γ) {k E} (e : E ∈ L k) : E ∘ γ ∈ L k := hf_st (gK u) (fun x v => ⟨1, one_mem _, by simpa only [inv_one, one_mul, mul_one] using gS u x v⟩) e
  have lM {k E} (e : E ∈ L k) := continuousHomOn_mono e.1 (hf_l0 _)
  obtain ⟨b, b1, b2⟩ := exists_finite_set_determining_dvd_sub (C := {E | ∃ k ≠ 0, E ∈ L k}) (fun E ⟨_, _, e⟩ => lM e) δ fun j => ⟨(gK (δ1 j)).1, aut_apply_mem_inf_ker (gK (δ1 j))⟩
  obtain ⟨k, k0, k1⟩ := ((eventually_ne_atTop 0).and (eventually_all.2 fun j => show ∀ᶠ k in atTop, (∀ E ∈ L k, (p : ℤ_[p]) ∣ E (δ j b) - E b) → ∀ E ∈ {E | ∃ k ≠ 0, E ∈ L k}, (p : ℤ_[p]) ∣ E (δ j b) - E b from by
    by_cases u : ∀ E ∈ {E | ∃ k ≠ 0, E ∈ L k}, (p : ℤ_[p]) ∣ E (δ j b) - E b
    · exact .of_forall fun _ _ => u
    obtain ⟨E, ⟨k, -, e⟩, v⟩ := not_forall₂.1 u
    exact (eventually_ge_atTop k).mono fun _ l w => (v (w E (hf_up l e))).elim)).exists
  have lk : LevelSubgroupAt τ (k + 1) ≤ LevelSubgroupAt τ 1 := fun d v => (hf_lm (O := ⊤) (by omega) ⟨trivial, v⟩).2
  refine ⟨k + 1, k.succ_ne_zero, exists_cell_of_lattice ga C k0 q K cI (fun y => (hσ y).1) n2 (fun H o => ⟨_, sq H o⟩) (not_dvd_relIndex_inf_of_not_dvd np ou lk le_rfl) z1 np (fun u v => zc u (ou v)) (S := S) (fun E e => ⟨⟨gL ⟨1, one_mem _, 1, by simp⟩ e, fun s v =>
    hf_st (cK s (lk v)) (fun x w => ⟨σ (τ s), hf_lm k.le_succ (section_mem_inf_level_of_pow_dvd C k.succ_ne_zero (mem_level_iff_pow_dvd.1 v)), by simpa [mul_assoc] using gS (gr (r := (σ (τ s))⁻¹ * s) (by simp [hσ])) x w⟩) e⟩, fun u x v => ?_⟩) b1 fun i r u v => ?_⟩
  · have a := hf_rd (lM e)
    exact (r1_z _).1 (DFunLike.congr_fun (hχ (hf_hom a) ((r1_z _).2 (((e.2.2 _ (χ _).2).2.2 ⟨1, one_mem _, _, ⟨hf_hc a, fun d w => (r1_z _).2 (u _ d.2 w)⟩, rfl⟩).symm ▸ dvd_zero _))) ⟨x, v⟩)
  obtain ⟨γ, hγ⟩ : ∃ γ, γ = MulAut.conj r * c ^ i := ⟨_, rfl⟩
  have g1 : γ ∈ Γ := ⟨r, u, i, hγ⟩
  have g2 (x) : r * (c ^ i) x * r⁻¹ = γ x := by rw [hγ]; rfl
  obtain ⟨j, w⟩ := δ2 γ g1
  obtain ⟨Y, fY, hY⟩ := b2 j (k1 j fun E e => w E (lM e) b b1 ▸ g2 b ▸ v E e)
  have g3 (x) (a : γ x ∈ O ⊓ τ.ker) : x ∈ O ⊓ τ.ker := ⟨by
    obtain ⟨_ | l, l0, y⟩ := exists_coprime_pow_apply_mul_inv_mem_openSubgroup q ⟨O, oO⟩
    · simp at l0
    have : (c ^ i) x ∈ O := by simpa [← g2, mul_assoc] using N.conj_mem _ a.1 r⁻¹
    simpa [add_mul, pow_add] using O.mul_mem (O.inv_mem (y i x)) ((pow_mem K (l * i)).2.2.1 _ this), ((gK g1).2.1 x).symm.trans a.2⟩
  have g4 (d) (a : d ∈ τ.ker) : γ d * d⁻¹ ∈ O := mem_of_conj_acts_trivially_up_to_finite_set C (fun e => by obtain ⟨_, _, s, -⟩ := sq ⊤ isOpen_univ; simpa [e] using s.1) (fun H o => (sq H o).imp fun _ u => u.imp fun _ v => v.2) ou np z1 z2 (pm z zU) (gS (gr z1))
    ((Set.finite_univ.prod fin).image fun y => δ y.1 (χ y.2)) (by
      rintro E e u _ ⟨γ, v, f, w, rfl⟩
      obtain ⟨j, y⟩ := δ2 γ v
      exact (y E e _ (χ f).2).trans (u _ ⟨(j, f), ⟨trivial, w⟩, rfl⟩)) (by simp [(gK g1).2.1]) (fY.union (fY.image (MulAut.conj d))) fun l l0 E e y x s => by
      obtain ⟨x, rfl⟩ := (MulAut.conj d * γ).surjective x
      have s1 : x ∈ O ⊓ τ.ker := g3 x (by simpa [mul_assoc] using nM.conj_mem _ s d⁻¹)
      have s2 := nM.conj_mem x s1 d
      have e' := gL (gr a) e
      have := (hY E ⟨l, l0, e⟩ (fun t v => y t (.inl v)) _ s2).sub (hY _ ⟨l, l0, e'⟩ (fun t v => y _ (.inr ⟨t, v, rfl⟩)) x s1)
      rw [← w E (lM e) _ s2, ← w _ (lM e') x s1] at this
      simpa [mul_assoc] using this
  refine tw i r (l1 u) fun d a => ?_
  have s := (section_mem_inf_level_of_pow_dvd C one_ne_zero (mem_level_iff_pow_dvd.1 a)).1
  simpa [g2, mul_assoc] using O.mul_mem (g4 (d * (σ (τ d))⁻¹) (by simp [hσ])) (N.conj_mem _ (O.mul_mem ((gK g1).2.2.1 _ s) (O.inv_mem s)) (d * (σ (τ d))⁻¹))
end ProPGrothendieck.MotivicMarkedExtensions.T1.G
