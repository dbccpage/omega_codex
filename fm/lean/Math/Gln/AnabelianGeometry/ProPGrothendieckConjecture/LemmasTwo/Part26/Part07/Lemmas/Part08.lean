import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part07.Lemmas.Part06
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part07.Lemmas.Part07

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.G
open Filter Topology Multiplicative Subgroup ProPGrothendieck.CurveTowers.X.E ProPGrothendieck.MotivicMarkedExtensions.T1.B
open scoped Classical Pointwise
variable {p : ℕ} [hp : Fact p.Prime] {P : Type} [Group P] [TopologicalSpace P] {O : Subgroup P} {z w : P} {τ : P →* Multiplicative ℤ_[p]} {σ : Multiplicative ℤ_[p] →* P} {m : ℕ} {X : Set P} {k h h' : ℕ} {κ : MulAut P} {E G : P → ℤ_[p]}
variable (O z τ m X k) in
def HfL : Submodule ℤ_[p] (P → ℤ_[p]) where
  carrier := {E | E ∈ HfA _ (O ⊓ LevelSubgroupAt τ (k + 1)) ∧ E ∈ HfP (O ⊓ LevelSubgroupAt τ (k + 1)) (toAdd ∘ τ) ∧ ∀ x ∈ O ⊓ τ.ker, (∀ u ∈ O ⊓ LevelSubgroupAt τ k, E (u * x * u⁻¹) = E x) ∧ ∑ i ∈ Finset.range m, E (z ^ i * x * (z ^ i)⁻¹) = 0 ∧ (x ∈ X → E x = 0)}
  add_mem' a b := ⟨add_mem a.1 b.1, add_mem a.2.1 b.2.1, fun x v => ⟨fun u s => congrArg₂ (· + ·) ((a.2.2 x v).1 u s) ((b.2.2 x v).1 u s),
    by simp only [Pi.add_apply, Finset.sum_add_distrib, (a.2.2 x v).2.1, (b.2.2 x v).2.1, add_zero], fun s => by simp [(a.2.2 x v).2.2 s, (b.2.2 x v).2.2 s]⟩⟩
  zero_mem' := ⟨zero_mem _, zero_mem _, by simp⟩
  smul_mem' c _ a := ⟨Submodule.smul_mem _ c a.1, Submodule.smul_mem _ c a.2.1, fun x v => ⟨fun u s => congrArg (c * ·) ((a.2.2 x v).1 u s),
    by simp only [Pi.smul_apply, ← Finset.smul_sum, (a.2.2 x v).2.1, smul_zero], fun s => by simp [(a.2.2 x v).2.2 s]⟩⟩
theorem hf_up {j} (l : k ≤ j) (e : E ∈ HfL O z τ m X k) : E ∈ HfL O z τ m X j :=
  ⟨continuousHomOn_mono e.1 (hf_lm (by omega)), hf_pm e.2.1 (hf_lm (by omega)), fun x v => ⟨fun u s => (e.2.2 x v).1 u (hf_lm l s), (e.2.2 x v).2⟩⟩
theorem comp_aut_mem_level_classes (K : κ ∈ HfK O z τ) (e : E ∈ HfP (O ⊓ LevelSubgroupAt τ k) (toAdd ∘ τ)) : E ∘ κ ∈ HfP (O ⊓ LevelSubgroupAt τ k) (toAdd ∘ τ) := e.elim fun f u =>
  ⟨f ∘ κ, u.1.comp K.1.continuousOn (hf_kl K k), fun a m b n => by simp [u.2 _ (hf_kl K k a m) _ (hf_kl K k b n), K.2.1]⟩
theorem hf_T (c : Continuous τ) (H : Subgroup P) : toAdd ∘ τ ∈ HfA ℤ_[p] H := ⟨(continuous_toAdd.comp c).continuousOn, by simp⟩
omit [TopologicalSpace P] hp in
theorem not_dvd_relIndex_inf_of_not_dvd [O.Normal] {U B L : Subgroup P} (n : ¬ p ∣ O.relIndex U) (o : O ≤ U) (a : B ≤ U) (b : B ≤ L) : ¬ p ∣ (O ⊓ L).relIndex B := fun d => n (by
  rw [← inf_relIndex_right, inf_assoc, inf_eq_right.2 b, inf_relIndex_right, ← relIndex_sup_left] at d
  exact d.trans (Dvd.intro _ (relIndex_mul_relIndex _ _ _ le_sup_left (sup_le o a))))
theorem exists_finite_set_determining_dvd_sub {M : Subgroup P} {C : Set (P → ℤ_[p])} (c : ∀ E ∈ C, E ∈ HfA _ M) {ι : Type} [Fintype ι] (γ : ι → MulAut P) (g : ∀ i, Continuous (γ i) ∧ ∀ d ∈ M, γ i d ∈ M) : ∃ b ∈ M, ∀ i, (∀ E ∈ C, (p : ℤ_[p]) ∣ E (γ i b) - E b) →
    ∃ Y : Set P, Y.Finite ∧ ∀ E ∈ C, (∀ y ∈ Y, (p : ℤ_[p]) ∣ E y) → ∀ x ∈ M, (p : ℤ_[p]) ∣ E (γ i x) - E x := by
  let φ (i) (E : C) := hf_hom (hf_rd (sub_mem (hf_co (c _ E.2) _ (g i).1 (g i).2) (c _ E.2)))
  let F (i) : Subgroup M := ⨅ E, (φ i E).ker
  obtain ⟨b, u⟩ := not_forall.1 (mt (fun u => exists_finiteIndex_of_leftCoset_cover (H := F) (g := 1) (s := Finset.univ.filter fun i => ¬ (F i).FiniteIndex) (Set.eq_univ_of_forall u)) (by simp))
  refine ⟨b, b.2, fun i v => ?_⟩
  have : (F i).FiniteIndex := by_contra fun n => u (Set.mem_iUnion₂.2 ⟨i, by simpa, by simpa using show b ∈ F i from mem_iInf.2 fun E => (r1_z _).2 (v E E.2)⟩)
  refine ⟨_, (Set.finite_range fun q : M ⧸ F i => q.out.1).union (Set.finite_range fun q : M ⧸ F i => γ i q.out), fun E e y x n => (r1_z _).1 (show φ i ⟨E, e⟩ ⟨x, n⟩ = 1 from ?_)⟩
  obtain ⟨d, s⟩ := QuotientGroup.mk_out_eq_mul (F i) ⟨x, n⟩
  have : φ i ⟨E, e⟩ (QuotientGroup.mk (s := F i) ⟨x, n⟩).out = 1 := (r1_z _).2 ((y _ (.inr ⟨_, rfl⟩)).sub (y _ (.inl ⟨_, rfl⟩)))
  rwa [s, map_mul, show φ _ _ d = 1 from mem_iInf.1 d.2 _, mul_one] at this
variable [N : O.Normal]
theorem hf_st (K : κ ∈ HfK O z τ) (s : ∀ x ∈ X, ∃ u ∈ O ⊓ LevelSubgroupAt τ k, u⁻¹ * κ x * u⁻¹⁻¹ ∈ X) (e : E ∈ HfL O z τ m X k) : E ∘ κ ∈ HfL O z τ m X k :=
  ⟨hf_co e.1 _ K.1 (hf_kl K _), comp_aut_mem_level_classes K e.2.1, fun x v => have b := e.2.2 _ (aut_apply_mem_inf_ker K x v); ⟨fun u s => by simpa using b.1 _ (hf_kl K k u s), (Finset.sum_congr rfl fun i _ => by
    rw [Function.comp, map_mul, map_mul, map_inv]
    refine hf_c2 (continuousHomOn_mono e.1 (hf_l0 _)) (aut_apply_mul_inv_mem_inf_ker K ?_) (aut_apply_mem_inf_ker K x v)
    rw [← div_eq_mul_inv, ← QuotientGroup.eq_iff_div_mem, map_pow, QuotientGroup.mk_pow, QuotientGroup.mk_pow, QuotientGroup.eq_iff_div_mem.2 (div_eq_mul_inv _ z ▸ K.2.2.2)]).trans b.2.1,
    fun n => (s x n).elim fun u t => (b.1 _ (inv_mem t.1)).symm.trans ((e.2.2 _ (Normal.conj_mem inferInstance _ (aut_apply_mem_inf_ker K x v) _)).2.2 t.2)⟩⟩
variable (C : HfC O τ σ)
include C
theorem hf_sa {a b : Fin h → ↥(O ⊓ LevelSubgroupAt τ (k + 1))} (o : HfO p a b) {q : ℤ_[p]} (q0 : q ≠ 0) (e : E ∈ HfL O z τ m X k) (g : G ∈ HfA _ (O ⊓ LevelSubgroupAt τ (k + 1))) (d : ∀ x ∈ O ⊓ LevelSubgroupAt τ (k + 1), E x = q * G x) : G ∈ HfL O z τ m X k := by
  have n : (O ⊓ τ.ker).Normal := inferInstance
  have T := (o.2 _ (hf_T C.1 _)).2
  refine ⟨g, (T G g).2 ?_, fun x v => ⟨fun u s => mul_left_cancel₀ q0 ?_, (mul_eq_zero.1 ?_).resolve_left q0, fun s => (mul_eq_zero.1 ((d x (hf_l0 _ v)).symm.trans ((e.2.2 x v).2.2 s))).resolve_left q0⟩⟩
  · simpa [(T E e.1).1 e.2.1, q0] using dvd_surfaceSymplecticPairing (a := a) (b := b) (G := E - q • G) (toAdd ∘ τ) (q := 0) fun x v => by simp [d x v]
  · rw [← d x (hf_l0 _ v), ← d _ (hf_l0 _ (n.conj_mem x v u)), (e.2.2 x v).1 u s]
  rw [← (e.2.2 x v).2.1, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => (d _ (hf_l0 _ (n.conj_mem x v _))).symm
omit N in
theorem exists_normalised_character_on_level (k) : ∃ t ∈ HfA ℤ_[p] (O ⊓ LevelSubgroupAt τ k), (∀ x ∈ O ⊓ LevelSubgroupAt τ k, (τ x).toAdd = p ^ k * t x) ∧ t (σ (ofAdd (p ^ k))) = 1 ∧ ∀ x ∈ O ⊓ τ.ker, t x = 0 := by
  have p0 : (p : ℤ_[p]) ^ k ≠ 0 := pow_ne_zero _ (NeZero.ne _)
  obtain ⟨t, a, b⟩ := exists_div_continuousHomOn_of_dvd (toAdd ∘ τ) p0
  exact ⟨t, b _ (hf_T C.1 _) fun x v => mem_level_iff_pow_dvd.1 v.2, fun x v => a x (mem_level_iff_pow_dvd.1 v.2), mul_left_cancel₀ p0 ((a _ (by simp [C.2.2.1])).symm.trans (by simp [C.2.2.1])), fun x v => by simpa [show τ x = 1 from v.2, p0] using a x⟩
variable [IsTopologicalGroup P]
theorem prime_dvd_pairing_of_mem_lattice (k0 : k ≠ 0) {a b : Fin h → ↥(O ⊓ LevelSubgroupAt τ k)} (o : HfO p a b) {a' b' : Fin h' → ↥(O ⊓ LevelSubgroupAt τ (k + 1))} (o' : HfO p a' b') (e : E ∈ HfL O z τ m X k) (g : G ∈ HfL O z τ m X k) : (p : ℤ_[p]) ∣ surfaceSymplecticPairing a' b' E G := by
  obtain ⟨s, s1, s2, s3, -⟩ := exists_normalised_character_on_level C k
  obtain ⟨t, t1, t2, t3, t4⟩ := exists_normalised_character_on_level C (k + 1)
  have l : O ⊓ LevelSubgroupAt τ (k + 1) ≤ O ⊓ LevelSubgroupAt τ k := hf_lm k.le_succ
  have p0 (j) : (p : ℤ_[p]) ^ j ≠ 0 := pow_ne_zero _ (NeZero.ne _)
  have x {E} (e : E ∈ HfL O z τ m X k) : surfaceSymplecticPairing a' b' E t = 0 ∧ ∃ F ∈ HfA ℤ_[p] (O ⊓ LevelSubgroupAt τ k), ∃ r : ℤ_[p], ∀ d ∈ O ⊓ LevelSubgroupAt τ (k + 1), (p : ℤ_[p]) ∣ (E - F - r • t) d := by
    obtain ⟨F, F1, F2⟩ := exists_extension_to_level_of_conj_invariant C k0 (continuousHomOn_mono e.1 (hf_l0 _)) fun x v => (e.2.2 x v).1 _ (section_mem_inf_level_of_pow_dvd C k0 dvd_rfl)
    refine ⟨?_, F, F1, (E - F) (σ (ofAdd (p ^ (k + 1)))), hf_z C k.succ_ne_zero (sub_mem (sub_mem e.1 (continuousHomOn_mono F1 l)) (Submodule.smul_mem _ _ t1)) (fun x v => by simp [F2 x v, t4 x v]) (by simp [t3])⟩
    simpa [surfaceSymplecticPairing_swap E (toAdd ∘ τ), ((o'.2 _ (hf_T C.1 _)).2 E e.1).1 e.2.1, p0] using dvd_surfaceSymplecticPairing (a := a') (b := b') (G := toAdd ∘ τ - (p : ℤ_[p]) ^ (k + 1) • t) E (q := 0) fun x v => by simp [t2 x v]
  obtain ⟨e0, F, F1, r, F2⟩ := x e
  obtain ⟨g0, H, H1, u, H2⟩ := x g
  have := ((hf_is o o' l s1 (fun v => PadicInt.prime_p.not_dvd_one (s3 ▸ v _ (section_mem_inf_level_of_pow_dvd C k0 dvd_rfl))) (fun d v => ⟨t d, mul_left_cancel₀ (p0 k) (by rw [← s2 d (l v), t2 d v]; ring)⟩) F1 H1).add (dvd_surfaceSymplecticPairing (a := a') (b := b') F H2)).sub
    (dvd_surfaceSymplecticPairing (a := a') (b := b') (G - u • t) F2)
  convert this using 1
  have : surfaceSymplecticPairing a' b' t t = 0 := by simp [surfaceSymplecticPairing_apply, mul_comm]
  simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, surfaceSymplecticPairing_swap G E, surfaceSymplecticPairing_swap G F, surfaceSymplecticPairing_swap t F, surfaceSymplecticPairing_swap t E, e0, g0, this]
  ring
theorem mem_of_conj_acts_trivially_up_to_finite_set [CompactSpace P] {g : ℕ} (g0 : g ≠ 0) (sq : ∀ H : Subgroup P, IsOpen (H : Set P) → ∃ a b : Fin (H.index * g + 1) → H, HfO p a b) (ou : O ≤ LevelSubgroupAt τ 1) (np : ¬ p ∣ O.relIndex (LevelSubgroupAt τ 1)) (z1 : z ∈ τ.ker) (z2 : z ^ 2 ∉ O) (zm : z ^ m ∈ O)
    (zX : ∀ x ∈ X, z * x * z⁻¹ ∈ X) {Z : Set P} (fZ : Z.Finite) (hZ : ∀ E ∈ HfA ℤ_[p] (O ⊓ τ.ker), (∀ y ∈ Z, E y = 0) → ∀ x ∈ X, E x = 0) (w1 : w ∈ τ.ker) {Y : Set P} (fY : Y.Finite)
    (hY : ∀ k ≠ 0, ∀ E ∈ HfL O z τ m X k, (∀ y ∈ Y, (p : ℤ_[p]) ∣ E y) → ∀ x ∈ O ⊓ τ.ker, (p : ℤ_[p]) ∣ E (w * x * w⁻¹) - E x) : w ∈ O := by
  have n : (O ⊓ τ.ker).Normal := inferInstance
  obtain ⟨s, hs⟩ := (fZ.union (fY.union (fY.image (MulAut.conj z)))).exists_finset
  obtain ⟨j, hj⟩ : ∃ j, j = 3 * s.card + 13 := ⟨_, rfl⟩
  have j0 : j ≠ 0 := by omega
  have oA : IsOpen ((O ⊓ LevelSubgroupAt τ j :) : Set P) := C.2.2.2.2.inter (isOpen_level_of_continuous C.1)
  have key {w} (w1 : w ∈ τ.ker) : ∃ i a, a * i = (O ⊓ LevelSubgroupAt τ j).index ∧ w ^ a ∈ O ∧ ∃ φ : (P → ℤ_[p]) →ₗ[ℤ_[p]] Fin (i * g + 1) ⊕ Fin (i * g + 1) → ℤ_[p], ∀ E ∈ HfA _ (O ⊓ LevelSubgroupAt τ j), φ E = 0 →
      (∀ x ∈ O ⊓ τ.ker, (p : ℤ_[p]) ∣ E (w * x * w⁻¹) - E x) → ∀ x ∈ O ⊓ τ.ker, (p : ℤ_[p]) ∣ E x := by
    have l : O ⊓ LevelSubgroupAt τ j ≤ O ⊓ LevelSubgroupAt τ j ⊔ zpowers w := le_sup_left
    obtain ⟨a, b, o⟩ := sq _ (isOpen_mono l oA)
    have u (i) : w ∈ LevelSubgroupAt τ i := (hf_l0 (O := ⊤) i ⟨trivial, w1⟩).2
    obtain ⟨φ, f⟩ := hf_tr o oA l (not_dvd_relIndex_inf_of_not_dvd np ou (sup_le (inf_le_left.trans ou) (zpowers_le.2 (u 1))) (sup_le inf_le_right (zpowers_le.2 (u j))))
    refine ⟨_, _, relIndex_mul_index l, (((O ⊓ LevelSubgroupAt τ j).subgroupOf _).pow_index_mem ⟨w, mem_sup_right (mem_zpowers w)⟩).1, φ, fun E e v i x y => f E e v x (hf_l0 j y) fun d r => ?_⟩
    let S : Subgroup P := ⟨⟨⟨{d | ∀ x ∈ O ⊓ τ.ker, (p : ℤ_[p]) ∣ E (d * x * d⁻¹) - E x}, fun {c d} a b x y => by simpa [mul_assoc] using (a _ (n.conj_mem x y d)).add (b x y)⟩, by simp⟩,
      fun {d} a x y => by simpa [mul_assoc] using (a _ (n.conj_mem x y d⁻¹)).neg_right⟩
    exact sup_le (c := S) (fun d r x y => by simp [continuousHomOn_conj e r (hf_l0 j y)]) (zpowers_le.2 i) r x y
  obtain ⟨i, a, i1, a1, φ, f⟩ := key z1
  obtain ⟨i', a', i2, a2, ψ, f'⟩ := key w1
  obtain ⟨α, β, ⟨ι, hι⟩, o⟩ := sq _ oA
  have K : MulAut.conj z ∈ HfK O z τ := ⟨hf_cc z, by simp, fun d v => N.conj_mem d v z, by simp⟩
  let Φ := ((LinearMap.funLeft ℤ_[p] ℤ_[p] (Subtype.val : s → P)).prod ((surfaceSymplecticPairing α β (toAdd ∘ τ)).prod ((LinearMap.proj (σ (ofAdd (p ^ j)))).prod (φ.prod (ψ.comp (LinearMap.funLeft _ _ (MulAut.conj z) - .id)))))).comp ι
  have d (v) (u : Φ v = 0) (i) : (p : ℤ_[p]) ∣ v i := by
    obtain ⟨u1, u2, u3, u4, u5⟩ : (∀ y ∈ s, ι v y = 0) ∧ surfaceSymplecticPairing α β (toAdd ∘ τ) (ι v) = 0 ∧ ι v (σ (ofAdd (p ^ j))) = 0 ∧ φ (ι v) = 0 ∧ ψ (ι v ∘ MulAut.conj z - ι v) = 0 :=
      ⟨fun y r => congrFun (congrArg (·.1) u) ⟨y, r⟩, congrArg (·.2.1) u, congrArg (·.2.2.1) u, congrArg (·.2.2.2.1) u, congrArg (·.2.2.2.2) u⟩
    have e := (hι v).1
    have e0 := continuousHomOn_mono e (hf_l0 j)
    have e' := sub_mem (hf_co e _ K.1 (hf_kl K j)) e
    have r := ((o _ (hf_T C.1 _)).2 _ e).2 u2
    have t := hZ _ e0 fun y r => u1 y ((hs y).2 (.inl r))
    rw [← (hι v).2]
    refine hf_z C j0 e (f _ e u4 (f' _ e' u5 (hY j j0 _ ⟨continuousHomOn_mono e' (hf_lm j.le_succ), hf_pm (sub_mem (comp_aut_mem_level_classes K r) r) (hf_lm j.le_succ), fun x y => ⟨fun u c => continuousHomOn_conj e' c (hf_l0 j y), ?_, fun c => ?_⟩⟩ fun y c => ?_))) (u3 ▸ dvd_zero _) _ (Sum.elim α β i).2
    · refine (Finset.sum_congr rfl fun i _ => by simp [pow_succ', mul_assoc]).trans ((Finset.sum_range_sub (fun i => ι v (z ^ i * x * (z ^ i)⁻¹)) m).trans ?_)
      simp [continuousHomOn_conj e0 ⟨zm, pow_mem z1 m⟩ y]
    · simp [t x c, t _ (zX x c)]
    rw [u1 y ((hs y).2 (.inr (.inl c))), u1 (z * y * z⁻¹) ((hs _).2 (.inr (.inr ⟨y, c, rfl⟩))), sub_zero]; exact dvd_zero _
  have := LinearMap.finrank_le_finrank_of_injective (f := Φ) ((injective_iff_map_eq_zero Φ).2 fun v u => funext fun i => padicInt_eq_zero_of_forall_pow_dvd₆ fun l => by
    induction l generalizing v with
    | zero => simp
    | succ l b =>
      choose v' e using d v u
      obtain rfl : v = (p : ℤ_[p]) • v' := funext e
      rw [map_smul, smul_eq_zero] at u
      exact (pow_succ' (p : ℤ_[p]) l).dvd.trans (mul_dvd_mul_left _ (b v' (u.resolve_left (NeZero.ne _)))))
  simp only [Module.finrank_prod, Module.finrank_fintype_fun_eq_card, Fintype.card_sum, Fintype.card_fin, Fintype.card_coe, Module.finrank_self] at this
  have i0 := relIndex_ne_zero_of_isOpen₂ oA ⊤
  rw [relIndex_top_right] at i0
  have b : p ^ j ∣ (O ⊓ LevelSubgroupAt τ j).index := Int.natCast_dvd_natCast.1 (by
    simpa using (PadicInt.pow_p_dvd_int_iff j ((O ⊓ LevelSubgroupAt τ j).index : ℤ)).1 (by simpa [C.2.2.1] using mem_level_iff_pow_dvd.1 ((O ⊓ LevelSubgroupAt τ j).pow_index_mem (σ (ofAdd 1))).2))
  have b1 := (Nat.lt_pow_self hp.out.one_lt).trans_le ((Nat.le_of_dvd (Nat.pos_of_ne_zero i0) b).trans (Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero g0)))
  by_contra w2
  have a3 : 3 ≤ a := by
    obtain _ | _ | _ | a := a
    exacts [(i0 (by simp [← i1])).elim, (z2 (pow_mem (by simpa using a1) 2)).elim, (z2 a1).elim, by omega]
  have a4 : 2 ≤ a' := by
    obtain _ | _ | a := a'
    exacts [(i0 (by simp [← i2])).elim, (w2 (by simpa using a2)).elim, by omega]
  have := Nat.mul_le_mul_right (i * g) a3
  have := Nat.mul_le_mul_right (i' * g) a4
  rw [← mul_assoc a, i1, ← mul_assoc a', i2] at *
  omega
end ProPGrothendieck.MotivicMarkedExtensions.T1.G
