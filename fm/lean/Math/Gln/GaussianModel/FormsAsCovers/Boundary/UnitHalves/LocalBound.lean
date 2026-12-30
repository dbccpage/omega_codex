import Gln.GaussianModel.FormsAsCovers.Boundary.UnitHalves.ProductDegree

noncomputable section
namespace FormsAsCovers.Boundary.Half
open Grand Grand.Limit Grand.𝔸 Support Set Filter Topology
open Grand.Chain (box)
open Function (update)
variable {n D M : ℕ} {P ι : Type} [Divisors P] [Fintype ι] {E : Type*} [Values E] {S : Support P n} (I : Degree S E) {c : P → Chain n} {w r : ℝ}
  {l : Multiset (P → ℝ)} {v : ι → Fin n → 𝔸}

variable (S c w) in
def domain (l : Multiset (P → ℝ)) : Set (ι → Fin n → 𝔸) :=
  {v | ∃ g : ι → Test (Fin n) ℝ, (∀ i, (∀ y, 0 ≤ g i y) ∧ g i 0 = 0 ∧ 0 < g i (v i)) ∧ S.Proper (factors c w .univ g + l)}

theorem isOpen_domain : IsOpen (domain (ι := ι) S c w l) := isOpen_iff_eventually.2 fun v ⟨g, b, V⟩ =>
  (eventually_all.2 fun i => (((g i).continuous.comp (continuous_apply i)).tendsto v).eventually (lt_mem_nhds (b i).2.2)).mono
    fun _ p => ⟨g, fun i => ⟨(b i).1, (b i).2.1, p i⟩, V⟩

theorem ne_zero_of_mem_domain (i) : v ∈ domain S c w l → v i ≠ 0 | ⟨_, b, _⟩, z => (b i).2.2.ne' (z ▸ (b i).2.1)

theorem AtomFamily.exists_sub (C : AtomFamily c w r D M) {x y z χ ψ φ} (a : IsPlateau r D x χ) (b : IsPlateau r D y ψ) (d : IsPlateau r D z φ) (da : χ.level ∣ M)
    (db : ψ.level ∣ M) (dd : φ.level ∣ M) : ∃ Z, Tiny c Z ∧ ∀ p, 0 ≤ Z p ∧ (Z p < min (half (c p) w χ) (half (c p) w ψ) →
    χ (C.label x p) ≠ 0 ∧ ψ (C.label y p) ≠ 0 ∧ (φ (C.label x p - C.label y p) = 1 →
      C.label z p - (C.label x p - C.label y p) ∈ box 0 M ∧ min (half (c p) w χ) (half (c p) w ψ) ≤ half (c p) w φ + Z p)) := by
  refine ⟨_, (((C.tiny_plateau a da).abs.add (C.tiny_plateau b db).abs).add (C.tiny_plateau d dd).abs).add C.tiny, fun p => ?_⟩
  have := C.nonneg p
  refine ⟨by positivity, fun lt => ?_⟩
  have e (χ : Test (Fin n) ℝ) (x : Euc (Fin n)) := abs_le.1 (le_refl |half (c p) w χ - χ (C.label x p) * C.life x p|)
  have := e χ x
  have := e ψ y
  have := e φ z
  have := le_min_iff.1 (le_refl (min (half (c p) w χ) (half (c p) w ψ)))
  have := mul_le_of_le_one_left (C.duration_nonneg x p) (a.mem (C.label x p)).2
  have := mul_le_of_le_one_left (C.duration_nonneg y p) (b.mem (C.label y p)).2
  refine ⟨left_ne_zero_of_mul (b := C.life x p) (by linarith), left_ne_zero_of_mul (b := C.life y p) (by linarith), fun one =>
    (C.label_sub d dd (lt_min (by linarith) (by linarith)) one).imp_right fun le => ?_⟩
  rcases min_le_iff.1 le with le | le <;> linarith

variable [HasField n] (h : Leg S c w)
include h

theorem exists_nhds_proper : v ∈ domain S c w l → ∃ U : ι → Set (Fin n → 𝔸), (∀ i, U i ∈ 𝓝 (v i)) ∧
    ∀ χ : ι → Test (Fin n) ℝ, (∀ i y, χ i y ≠ 0 → y ∈ U i) → S.Proper (factors c w .univ χ + l)
  | ⟨g, b, V⟩ => ⟨_, fun i => (g i).continuous.tendsto _ (Ici_mem_nhds (half_lt_self (b i).2.2)), fun χ m =>
    ⟨by simpa [factors, or_imp, forall_and, h.isDiv] using V.div, isLower_vertical V.vertical (.add (Multiset.forall_mem_map_iff.2 fun i e =>
      ⟨_, Multiset.mem_map_of_mem _ e, _, fun p => (abs_half_le _ (b i).2.1 (abs_le_mul_of_subset (b i).1 (half_pos (b i).2.2) (m i))).trans_eq
        (congrArg _ (abs_of_nonneg (half_nonneg _ (b i).1 (b i).2.1)).symm)⟩) .rfl)⟩⟩

variable (c w) in
structure Tame (l : Multiset (P → ℝ)) (U : Set (ι → Fin n → 𝔸)) : Prop where
  proper {g : ι → Test (Fin n) ℝ} : (∀ v, tensor g v ≠ 0 → v ∈ U) → S.Proper (factors c w .univ g + l)
  le {H : P → ℝ} : S.Convex H → ∃ B, ∀ m : Multiset (P → ℝ), m.card ≤ 1 → (∀ u ∈ m, S.Dom H u) →
    ∀ z ∈ tensors I c w (m + l) U, ∀ ε : ℝ, 0 < ε → (∀ v, |z.1 v| ≤ ε) → |z.2| ≤ ε • B

theorem exists_tame [Nonempty ι] (m : v ∈ domain S c w l) : ∃ U ∈ 𝓝 v, Tame I c w l U := by
  classical
  obtain ⟨U, o, V⟩ := exists_nhds_proper h m
  obtain ⟨r, hr, D, _, den, cl⟩ := h.exists_clouds (finite_range v).isCompact
  choose χ pl one sub using fun i => exists_isPlateau hr (ne_zero_of_mem_domain i m) (den _ ⟨i, rfl⟩) (o i)
  obtain ⟨e, Q, H⟩ := exists_isProduct I h pl Finset.univ_nonempty
  have W := proper_of_forall_le (V χ sub) H.div H.nonneg (Multiset.forall_mem_map_iff.2 H.le)
  refine ⟨_, eventually_all.2 fun i => ((continuous_apply i).tendsto v).eventually (one i), fun {g} s => ?_, fun k =>
    (H.exists_bound h cl W k 1).imp fun B b m card d z mem ε hε le => by simpa using b m card d z mem 0 0 (by simp) ε hε (by simpa)⟩
  obtain ⟨i, z⟩ | all := tensor_cases g
  · exact (deg_of_zero (I := I) h (Multiset.forall_mem_cons.1 W.div).2 z).1
  · exact V g fun i y z => (all i y z).elim fun v e => e.2 ▸ sub i _ ((s v e.1 i).trans_ne one_ne_zero)

def Removes (C : AtomFamily c w r D M) (x : Euc (Fin n)) (χ : Test (Fin n) ℝ) (U : Set (Fin n → 𝔸)) : Prop :=
  ∀ ⦃F u : P → ℝ⦄ ⦃l⦄ (B : ℝ), 0 ≤ B → S.Proper (F ::ₘ l) → S.IsDiv u → (∀ p, |F p| ≤ B * half (c p) w χ) → (∀ p, F p ≠ 0 → C.label x p ∈ U) →
    I.deg (F ::ₘ (u ⊔ halves c w χ) ::ₘ l) = I.deg (F ::ₘ (u + (fun p => cutTime (c p) w) - u ⊓ halves c w χ) ::ₘ l)

theorem exists_nhds_flat [NeZero D] {x χ} {v : Fin n → 𝔸} (cl : ∀ M ≠ 0, Nonempty (AtomFamily c w r D M)) (pl : IsPlateau r D x χ) (one : ∀ᶠ y in 𝓝 v, χ y = 1) :
    ∃ U ∈ 𝓝 v, (∀ y ∈ U, χ y = 1) ∧ ∀ᶠ M in divisible, ∀ C : AtomFamily c w r D M, Removes I C x χ U := by
  obtain ⟨f, pos, zero, e, flat⟩ := h.exists_flatOn cl pl one
  have ne := one.self_of_nhds.trans_ne one_ne_zero
  obtain ⟨ψ, pl', one', sub⟩ := exists_isPlateau (cl 1 one_ne_zero).some.radius_pos (fun z => ne (by rw [z, pl.zero])) (pl.den ne)
    (one.and (f.continuous.tendsto' _ _ e (le_mem_nhds one_half_lt_one)))
  refine ⟨_, one', fun y m => (sub y (ne_of_eq_of_ne m one_ne_zero)).1, ?_⟩
  filter_upwards [χ.hasLevel.eventually, ψ.hasLevel.eventually] with M dχ dψ C F u l B hB V d le mem
  have d' := h.isDiv_cutTime.sub (h.isDiv χ)
  have := I.add (proper_cons V (d.sup (h.isDiv χ))) (proper_cons V d')
  rw [flat.deg_eq I V d' (Multiset.mem_cons_self ..) (h.small ((C.tiny_mul pl dχ.dvd dψ.dvd fun y z => (sub y z).1).abs.mul B))
    (B * (ψ.seminorm 0 / (1 / 2))) fun p => ?_, add_zero] at this
  · rw [Multiset.cons_swap, ← this, Multiset.cons_swap]
    congr 3; linear_combination inf_add_sup u (halves c w χ)
  grw [halves_apply, abs_of_nonneg (half_nonneg _ pos zero), mul_assoc,
    ← abs_half_le _ zero (abs_le_mul_of_subset pos one_half_pos fun y z => (sub y z).2), ← mul_add, ← abs_sub, sub_sub_cancel]
  by_cases z : F p = 0
  · rw [z, abs_zero]; positivity
  · grw [show ψ _ = 1 from mem p z, one_mul, le, ← le_abs_self]

theorem deg_swap (C : AtomFamily c w r D M) {x y z χ φ ψ} {g : Test (Fin n) ℝ} {u ω : P → ℝ} {G : ℝ} {W W' : Set (Fin n → 𝔸)} (a : IsPlateau r D x χ)
    (b : IsPlateau r D y φ) (d : IsPlateau r D z ψ) (da : χ.level ∣ M) (db : φ.level ∣ M) (dd : ψ.level ∣ M) (dg : g.level ∣ M) (du : S.IsDiv u)
    (o : 0 ≤ u) (le : u ≤ halves c w χ) (hG : ∀ p, |ω p| ≤ G) (V : S.Proper (((fun p => ω p * g (C.label x p - C.label y p)) * (u ⊓ halves c w φ)) ::ₘ l))
    (hψ : ∀ v, g v ≠ 0 → v ∈ W' ∧ ψ v = 1) (hφ : ∀ p, ω p ≠ 0 → ∀ v, g v ≠ 0 → C.label x p - v ∈ W ∧ φ (C.label x p - v) = 1)
    (flat : Removes I C y φ W) (flat' : Removes I C z ψ W') :
    I.deg (((fun p => ω p * g (C.label z p)) * (u ⊓ halves c w ψ)) ::ₘ (u ⊔ halves c w ψ) ::ₘ l) =
    I.deg (((fun p => ω p * g (C.label x p - C.label y p)) * (u ⊓ halves c w φ)) ::ₘ (u ⊔ halves c w φ) ::ₘ l) := by
  have oG := (abs_nonneg _).trans (hG (Divisors.nonempty P).some)
  have og := g.seminorm_nonneg 0
  have bg (v : Fin n → 𝔸) : |g v| ≤ _ := g.norm_le_seminorm 0 v
  have oφ := le_inf o (b.nonneg (c := c) (w := w))
  have oψ := le_inf o (d.nonneg (c := c) (w := w))
  obtain ⟨Z, t, key⟩ : ∃ Z, Tiny c Z ∧ ∀ p, 0 ≤ Z p ∧ (ω p = 0 ∨ g (C.label z p) = g (C.label x p - C.label y p) ∧
      |(u ⊓ halves c w ψ) p - (u ⊓ halves c w φ) p| ≤ Z p ∨
      (g (C.label z p) = 0 ∨ (u ⊓ halves c w ψ) p ≤ Z p) ∧ (g (C.label x p - C.label y p) = 0 ∨ (u ⊓ halves c w φ) p ≤ Z p)) := by
    obtain ⟨Y, s, hY⟩ := C.exists_sub a b d da db dd
    obtain ⟨Z, t, hZ⟩ := C.exists_sub a d b da dd db
    refine ⟨_, s.add t, fun p => ⟨add_nonneg (hY p).1 (hZ p).1, or_iff_not_imp_left.2 fun ne => ?_⟩⟩
    have h₁ := fun lt e => (((hY p).2 lt).2.2 (hψ _ e).2).imp_left (C.periodic dg)
    have h₂ := fun lt e => (((hZ p).2 lt).2.2 (hφ p ne _ e).2).imp_left fun m =>
      C.periodic (v := C.label z p) (v' := C.label x p - C.label y p) dg (by convert m using 1; abel)
    have h₃ : u p ≤ half (c p) w χ := le p
    have h₄ := And.intro (hY p).1 (hZ p).1
    simp only [Pi.inf_apply, halves_apply, abs_le]
    generalize g (C.label z p) = s, g (C.label x p - C.label y p) = t, half (c p) w χ = i, half (c p) w φ = j, half (c p) w ψ = k at h₁ h₂ h₃
    clear * - h₁ h₂ h₃ h₄; grind (splits := 30)
  have small {v} {e : ℝ} (p : P) (o : 0 ≤ e) (h : g v = 0 ∨ e ≤ Z p) : |ω p * g v * e| ≤ G * g.seminorm 0 * Z p := by
    obtain h | h := h
    · have := (key p).1; rw [h, mul_zero, zero_mul, abs_zero]; positivity
    · grw [abs_mul, abs_mul, hG, bg, abs_of_nonneg o, h]
  have near : Small S.chain ((fun p => ω p * g (C.label z p)) * (u ⊓ halves c w ψ) - (fun p => ω p * g (C.label x p - C.label y p)) * (u ⊓ halves c w φ)) := by
    refine h.small (((t.mul (G * g.seminorm 0)).add (t.mul (G * g.seminorm 0))).of_le fun p => ?_)
    simp only [Pi.sub_apply, Pi.mul_apply]
    obtain ⟨_, e | ⟨e, l⟩ | ⟨i, j⟩⟩ := key p
    · simp only [e, zero_mul, sub_self, abs_zero]; positivity
    · grw [e, ← mul_sub, abs_mul, abs_mul, hG, bg, l]; exact le_add_of_nonneg_left (by positivity)
    · exact (abs_sub ..).trans (add_le_add (small p (oψ p) i) (small p (oφ p) j))
  have div := (IsDiv.of_small near).add (V.div _ (Multiset.mem_cons_self ..))
  rw [sub_add_cancel] at div
  have V' : S.Proper (((fun p => ω p * g (C.label z p)) * (u ⊓ halves c w ψ)) ::ₘ l) :=
    ⟨Multiset.forall_mem_cons.2 ⟨div, (Multiset.forall_mem_cons.1 V.div).2⟩, vertical_of_le V.vertical near (Multiset.forall_mem_cons.2
      ⟨fun p => ⟨_, Multiset.mem_cons_self .., norm_le_norm_add_norm_sub' (E := ℝ) ..⟩, fun u x p => ⟨u, Multiset.mem_cons_of_mem x, by simp⟩⟩)⟩
  have bound {φ} (o : 0 ≤ u ⊓ halves c w φ) (v : P → Fin n → 𝔸) (p : P) :
      |((fun p => ω p * g (v p)) * (u ⊓ halves c w φ)) p| ≤ G * g.seminorm 0 * half (c p) w φ := by
    grw [Pi.mul_apply, abs_mul, abs_mul, hG, bg, abs_of_nonneg (o p), Pi.inf_apply, min_le_right]; rfl
  have rest (φ : Test (Fin n) ℝ) := (du.add h.isDiv_cutTime).sub (du.inf (h.isDiv φ))
  rw [flat' _ (by positivity) V' du (bound oψ _) fun p z => (hψ _ (right_ne_zero_of_mul (left_ne_zero_of_mul z))).1,
    flat _ (by positivity) V du (bound oφ _) fun p z => by
      simpa using (hφ p (left_ne_zero_of_mul (left_ne_zero_of_mul z)) _ (right_ne_zero_of_mul (left_ne_zero_of_mul z))).1,
    ← deg_congr I (proper_swap (proper_cons V (rest φ))) div (null_of_small near (Multiset.mem_cons_self ..)), Multiset.cons_swap (_ * _),
    Multiset.cons_swap (_ * _)]
  refine deg_congr I (proper_cons V' (rest φ)) (rest ψ) ⟨_, S.nonempty.some_mem, _, h.small (t.add (t.mul (G * g.seminorm 0))), fun p => .inr ?_⟩
  simp only [Multiset.mem_cons, exists_eq_or_imp]
  obtain ⟨o, e | ⟨-, l⟩ | ⟨i, -⟩⟩ := key p
  · exact .inr (.inl (by simp only [Pi.mul_apply, e, zero_mul, abs_zero]; positivity))
  · exact .inl (le_add_of_le_of_nonneg (by rwa [sub_sub_sub_cancel_left, Pi.sub_apply, abs_sub_comm]) (by positivity))
  · exact .inr (.inl (le_add_of_nonneg_of_le o (small p (oψ p) i)))

def swap [DecidableEq ι] {G : Type*} [Sub G] (i k : ι) (v : ι → G) : ι → G := update v i (v k - v i)

theorem exists_swap [DecidableEq ι] {i k : ι} (ne : k ≠ i) (m : v ∈ domain S c w l) (z : v k ≠ v i) : swap i k v ∈ domain S c w l ∧
    ∃ U ∈ 𝓝 v, ∃ U' ∈ 𝓝 (swap i k v), ∃ B, ∀ g, (∀ v, tensor g v ≠ 0 → v ∈ U') → ∀ z ∈ tensors I c w l U, ∀ ε : ℝ, 0 < ε →
      (∀ v, |tensor g (swap i k v) - z.1 v| ≤ ε) → |I.deg (factors c w .univ g + l) - z.2| ≤ ε • B := by
  classical
  obtain ⟨U, o, V⟩ := exists_nhds_proper h m
  obtain ⟨r, hr, D, _, den, cl⟩ := h.exists_clouds ((finite_range v).insert (v k - v i)).isCompact
  have ex (j : ι) {U} := exists_isPlateau (U := U) hr (ne_zero_of_mem_domain j m) (den _ (.inr ⟨j, rfl⟩))
  obtain ⟨φ, plφ, oneφ, subφ⟩ := ex i (o i)
  obtain ⟨W, oW, subW, flat⟩ := exists_nhds_flat I h cl plφ oneφ
  obtain ⟨A, oA, A', oA', hA⟩ := mem_nhds_prod_iff.1 (continuous_sub.tendsto' (v k, v k - v i) _ (sub_sub_cancel ..) oW)
  obtain ⟨χ, rfl, hχ, subA⟩ : ∃ χ : ι → Test (Fin n) ℝ, χ i = φ ∧ (∀ j, IsPlateau r D (real (v j)) (χ j) ∧ (∀ᶠ y in 𝓝 (v j), χ j y = 1) ∧
      ∀ y, χ j y ≠ 0 → y ∈ U j) ∧ ∀ y, χ k y ≠ 0 → y ∈ A := by
    choose χ hχ using fun j => ex j (o j)
    obtain ⟨ψ, a, b, d⟩ := ex k (inter_mem (o k) oA)
    refine ⟨update (update χ k ψ) i φ, by simp, fun j => ?_, by simpa [ne] using fun y z => (d y z).2⟩
    simp only [Function.update_apply]
    split_ifs with e e
    exacts [e ▸ ⟨plφ, oneφ, subφ⟩, e ▸ ⟨a, b, fun y z => (d y z).1⟩, hχ j]
  choose pl one sub using hχ
  obtain ⟨ψ, plψ, oneψ, subψ⟩ := exists_isPlateau hr (sub_ne_zero.2 z) (den _ (.inl rfl)) oA'
  obtain ⟨W', oW', subW', flat'⟩ := exists_nhds_flat I h cl plψ oneψ
  replace hA {a b} (x : χ k a ≠ 0) (y : ψ b ≠ 0) : a - b ∈ W := hA (a := (a, b)) ⟨subA a x, subψ b y⟩
  replace V := V χ sub
  have dl : ∀ u ∈ l, S.IsDiv u := fun u x => V.div u (by simp [x])
  have mk : k ∈ Finset.univ.erase i := by simpa
  have split (g : ι → Test (Fin n) ℝ) : factors c w .univ g + l = halves c w (g i) ::ₘ (factors c w (Finset.univ.erase i) g + l) := by
    rw [← Multiset.cons_add, factors, factors, ← Multiset.map_cons fun i => halves c w (g i), Finset.erase_val, Multiset.cons_erase (by simp)]
  have V' : S.Proper (halves c w ψ ::ₘ (factors c w (Finset.univ.erase i) χ + l)) := by
    obtain ⟨M, z, d, d'⟩ := (divisible_ne_zero.and ((eventually_level .univ χ).and ψ.hasLevel.eventually)).exists
    obtain ⟨Z, t, hZ⟩ := (cl M z).some.exists_sub (pl k) plψ (pl i) (d k (by simp)) d'.dvd (d i (by simp))
    rw [split] at V
    refine ⟨Multiset.forall_mem_cons.2 ⟨h.isDiv _, (Multiset.forall_mem_cons.1 V.div).2⟩,
      vertical_of_le V.vertical (h.small t) (Multiset.forall_mem_cons.2 ⟨fun p => ?_, fun u x p => ⟨u, Multiset.mem_cons_of_mem x, by simp⟩⟩)⟩
    have : min (halves c w (χ k) p) (halves c w ψ p) ≤ halves c w (χ i) p + Z p := (le_or_gt _ (Z p)).elim (le_add_of_nonneg_of_le ((pl i).nonneg p))
      fun lt => have ⟨a, b, d⟩ := (hZ p).2 lt; (d (subW _ (hA a b))).2
    obtain le | le := min_le_iff.1 (this.trans (add_le_add (le_abs_self _) (le_abs_self _)))
    · exact ⟨_, Multiset.mem_cons_of_mem (Multiset.mem_add.2 (.inl (Multiset.mem_map_of_mem _ mk))), (abs_of_nonneg ((pl k).nonneg p)).trans_le le⟩
    · exact ⟨_, Multiset.mem_cons_self .., (abs_of_nonneg (plψ.nonneg p)).trans_le le⟩
  refine ⟨⟨update χ i ψ, fun j => ?_, ?_⟩, ?_⟩
  · simp only [swap, Function.update_apply]
    split_ifs
    exacts [⟨(plψ.mem · |>.1), plψ.zero, oneψ.self_of_nhds ▸ one_pos⟩, ⟨((pl j).mem · |>.1), (pl j).zero, (one j).self_of_nhds ▸ one_pos⟩]
  · rwa [split, Function.update_self, factors, Multiset.map_congr rfl fun j m => congrArg _ (Function.update_of_ne (Finset.ne_of_mem_erase m) ..)]
  obtain ⟨u, Q, H⟩ := exists_isProduct I h pl ⟨k, mk⟩
  have prop {x φ} (pl : IsPlateau r D x φ) (V : S.Proper (halves c w φ ::ₘ (factors c w (Finset.univ.erase i) χ + l))) : S.Proper ((u ⊓ halves c w φ) ::ₘ l) :=
    proper_of_forall_le (Multiset.cons_add .. ▸ V) (H.div.inf (h.isDiv _)) (le_inf H.nonneg pl.nonneg)
      (Multiset.forall_mem_cons.2 ⟨inf_le_right, Multiset.forall_mem_map_iff.2 fun j m => inf_le_left.trans (H.le j m)⟩)
  replace V := prop (pl i) (split χ ▸ V)
  replace V' := prop plψ V'
  have H' := H.cons h (Finset.notMem_erase i _)
  rw [Finset.cons_eq_insert, Finset.insert_erase (by simp)] at H'
  obtain ⟨B, hB⟩ := H'.exists_bound h cl V (.of_convex .zero) 0
  refine ⟨_, eventually_all.2 fun i => ((continuous_apply i).tendsto v).eventually (one i), {y | y i ∈ W' ∧ ∀ j ∈ Finset.univ.erase i, χ j (y j) = 1},
    inter_mem ((continuous_apply i).tendsto' _ _ (by simp [swap]) oW') ((eventually_all_finset _).2 fun j m =>
      ((continuous_apply j).tendsto' (swap i k v) (v j) (by simp [swap, Finset.ne_of_mem_erase m])).eventually (one j)), B, fun g s z mem => ?_⟩
  refine hB 0 le_rfl (by simp) z (by simpa using mem) (tensor g ∘ swap i k) _ ((tensor_cases g).imp (fun z => ?_) fun all => ?_)
  · obtain ⟨j, z⟩ := z
    obtain ⟨a, b⟩ := Prod.mk_eq_zero.1 (deg_of_zero (I := I) h dl z).2
    exact ⟨by rw [a]; rfl, b⟩
  have hg : ∀ j ∈ Finset.univ.erase i, ∀ y, g j y ≠ 0 → χ j y = 1 := fun j m y z => (all j y z).elim fun v e => e.2 ▸ (s v e.1).2 j m
  have hg' (y : Fin n → 𝔸) (z : g i y ≠ 0) : y ∈ W' := (all i y z).elim fun v e => e.2 ▸ (s v e.1).1
  filter_upwards [H.step h plψ (fun y z => subW' y (hg' y z)) hg V', flat, flat', eventually_level .univ g, eventually_level .univ χ,
    ψ.hasLevel.eventually, divisible_dvd (NeZero.ne D)] with M eq flat flat' dg dχ dψ dD C
  simp only [Finset.mem_univ, forall_const] at dg dχ
  have R := C.isWeights (.image (fun j => real (v j)) .univ)
  have mω := C.prod_mem (s := Finset.univ.erase i) (x := fun j => real (v j)) (t := .image (fun j => real (v j)) .univ) (fun j _ => dg j) (by simp)
  have mb : (fun p => g i (C.label (real (v k)) p - C.label (real (v i)) p)) ∈ C.weights (.image (fun j => real (v j)) .univ) :=
    C.test_mem (dg i) 2 fun p q d m => by
      have a := m (real (v k)) (by simp)
      have b := m (real (v i)) (by simp)
      rw [sub_sub_sub_comm]
      exact ⟨by grw [map_sub, norm_sub_le, a.1, b.1, two_mul], by rw [map_sub]; exact sub_mem a.2 b.2⟩
  have e (y : ι → Fin n → 𝔸) : (tensor g ∘ swap i k) y = (∏ j ∈ Finset.univ.erase i, g j (y j)) * g i (y k - y i) := by
    rw [Function.comp, tensor, ← Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
    congr! 2 with j m <;> simp_all only [swap, Function.update_self, Finset.mem_erase, ne_eq, not_false_eq_true, Function.update_of_ne]
  simp only [e, zero_add, split g, eq C]
  refine ⟨R.mul mω mb, ?_⟩
  have V₁ := (C.weighs h dD (Finset.forall_mem_image.2 fun j m => ⟨_, pl j, dχ j, H'.le j m⟩)).proper R H'.nonneg (R.mul mω mb) (proper_insert V H.rest)
  obtain ⟨G, hG⟩ := mω.1
  have zk (p : P) (z : ∏ j ∈ Finset.univ.erase i, g j (C.label (real (v j)) p) ≠ 0) := (hg k mk _ (Finset.prod_ne_zero_iff.1 z k mk)).trans_ne one_ne_zero
  obtain ⟨ω, hω⟩ : ∃ ω : P → ℝ, ∀ p, ∏ j ∈ Finset.univ.erase i, g j (C.label (real (v j)) p) = ω p := ⟨_, fun _ => rfl⟩
  simp only [hω, Multiset.cons_add] at V₁ hG zk ⊢
  exact deg_swap I h C (pl k) (pl i) plψ (dχ k) (dχ i) dψ.dvd (dg i) H.div H.nonneg (H.le k mk) hG V₁
    (fun y z => ⟨hg' y z, subW' y (hg' y z)⟩) (fun p z y z' => have m := hA (zk p z) ((subW' y (hg' y z')).trans_ne one_ne_zero); ⟨m, subW _ m⟩)
    (flat C) (flat' C)

end FormsAsCovers.Boundary.Half
