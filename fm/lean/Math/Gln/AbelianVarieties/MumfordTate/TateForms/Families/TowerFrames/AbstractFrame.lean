import Gln.AbelianVarieties.MumfordTate.TateForms.Families.TowerFrames.Defs

noncomputable section
namespace MumfordTateTateForms.LG

open Classical Polynomial

section LGCAlAux
variable {S I : Type} [CommRing S] {G : Subgroup (S ≃+* S)} [Fintype G]

def FrameStabilizer (G : Subgroup (S ≃+* S)) [Fintype G] (v : ℕ → I → S) (k : ℕ) : Finset G :=
  Finset.univ.filter (fun σ : G => ∀ j < k, ∀ x, σ.1 (v j x) = v j x)

def FrameOrbit (G : Subgroup (S ≃+* S)) [Fintype G] (v : ℕ → I → S) (k : ℕ) : Finset (I → S) :=
  (FrameStabilizer G v k).image (fun σ : G => fun x => σ.1 (v k x))

lemma mem_frameStabilizer_iff {v : ℕ → I → S} {k : ℕ} {σ : G} :
    σ ∈ FrameStabilizer G v k ↔ ∀ j < k, ∀ x, σ.1 (v j x) = v j x := by
  simp [FrameStabilizer]

lemma one_mem_frameStabilizer (v : ℕ → I → S) (k : ℕ) : (1 : G) ∈ FrameStabilizer G v k :=
  mem_frameStabilizer_iff.2 fun _ _ _ => rfl

lemma setOf_eq_frameOrbit (v : ℕ → I → S) (k : ℕ) :
    {w : I → S | ∃ σ : G, (∀ j < k, ∀ x, σ.1 (v j x) = v j x) ∧ w = fun x => σ.1 (v k x)} =
      ↑(FrameOrbit G v k) := by
  ext w
  simp only [Set.mem_setOf_eq, FrameOrbit, Finset.coe_image, Set.mem_image, Finset.mem_coe, mem_frameStabilizer_iff]
  constructor
  · rintro ⟨σ, h1, rfl⟩; exact ⟨σ, h1, rfl⟩
  · rintro ⟨σ, h1, rfl⟩; exact ⟨σ, h1, rfl⟩

lemma filter_frameStabilizer_eq_image_succ (v : ℕ → I → S) (k : ℕ) (τ : G) (hτ : τ ∈ FrameStabilizer G v k) :
    (FrameStabilizer G v k).filter (fun σ : G => (fun x => σ.1 (v k x)) = fun x => τ.1 (v k x)) =
      (FrameStabilizer G v (k + 1)).image (τ * ·) := by
  have hτ' := mem_frameStabilizer_iff.1 hτ
  ext σ
  simp only [Finset.mem_filter, Finset.mem_image, mem_frameStabilizer_iff]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨τ⁻¹ * σ, fun j hj x => ?_, mul_inv_cancel_left τ σ⟩
    show τ.1.symm (σ.1 (v j x)) = v j x
    rw [RingEquiv.symm_apply_eq]
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hj | rfl
    · rw [h1 j hj x, hτ' j hj x]
    · exact congrFun h2 x
  · rintro ⟨ρ, hρ, rfl⟩
    refine ⟨fun j hj x => ?_, funext fun x => ?_⟩
    · show τ.1 (ρ.1 (v j x)) = v j x
      rw [hρ j (by omega) x, hτ' j hj x]
    · show τ.1 (ρ.1 (v k x)) = τ.1 (v k x)
      rw [hρ k (by omega) x]

lemma card_frameStabilizer_eq_card_orbit_mul_succ (v : ℕ → I → S) (k : ℕ) :
    (FrameStabilizer G v k).card = (FrameOrbit G v k).card * (FrameStabilizer G v (k + 1)).card := by
  rw [Finset.card_eq_sum_card_image (fun σ : G => fun x => σ.1 (v k x)) (FrameStabilizer G v k)]
  apply Finset.sum_const_nat
  intro w hw
  obtain ⟨τ, hτ, rfl⟩ := Finset.mem_image.1 hw
  rw [filter_frameStabilizer_eq_image_succ v k τ hτ, Finset.card_image_of_injective _ (mul_right_injective τ)]

lemma frameStabilizer_zero (v : ℕ → I → S) : FrameStabilizer G v 0 = Finset.univ := by
  ext σ; simp [mem_frameStabilizer_iff]

lemma card_eq_prod_card_frameOrbit (v : ℕ → I → S) (L : ℕ)
    (fa : ∀ σ : G, (∀ j < L, ∀ x, σ.1 (v j x) = v j x) → σ = 1) :
    Fintype.card G = ∏ i ∈ Finset.range L, (FrameOrbit G v i).card := by
  have hL : (FrameStabilizer G v L).card = 1 := by
    rw [Finset.card_eq_one]
    exact ⟨1, Finset.eq_singleton_iff_unique_mem.2
      ⟨one_mem_frameStabilizer v L, fun σ hσ => fa σ (mem_frameStabilizer_iff.1 hσ)⟩⟩
  have key : ∀ n k, k + n = L →
      (FrameStabilizer G v k).card = ∏ i ∈ Finset.range n, (FrameOrbit G v (k + i)).card := by
    intro n
    induction n with
    | zero => intro k hk; simp only [add_zero] at hk; subst hk; simpa using hL
    | succ n ih =>
      intro k hk
      rw [Finset.prod_range_succ', card_frameStabilizer_eq_card_orbit_mul_succ, ih (k + 1) (by omega), add_zero,
        mul_comm ((FrameOrbit G v k).card)]
      congr 1
      exact Finset.prod_congr rfl fun i _ => by rw [show k + 1 + i = k + (i + 1) by omega]
  rw [← Finset.card_univ, ← frameStabilizer_zero v, key L 0 (by omega)]
  simp

lemma size_multiset_prod {Q : ℕ → S → Prop} (hQ : WSz Q) (B : ℕ) (m : Multiset S)
    (h : ∀ x ∈ m, Q B x) : Q (Multiset.card m * (B + 1)) m.prod := by
  induction m using Multiset.induction_on with
  | empty => simpa using hQ.one
  | cons a m ih =>
    rw [Multiset.prod_cons, Multiset.card_cons]
    have := hQ.mul (h a (Multiset.mem_cons_self a m))
      (ih fun x hx => h x (Multiset.mem_cons_of_mem hx))
    exact hQ.mono this (le_of_eq (by ring))

lemma size_finset_prod {Q : ℕ → S → Prop} (hQ : WSz Q) {β : Type} (B : ℕ) (s : Finset β)
    (f : β → S) (h : ∀ x ∈ s, Q B (f x)) : Q (s.card * (B + 1)) (∏ x ∈ s, f x) := by
  have := size_multiset_prod hQ B (s.val.map f) fun y hy => by
    obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.1 hy
    exact h x hx
  rwa [Multiset.card_map, Finset.card_val, ← Finset.prod_eq_multiset_prod] at this

lemma size_coeff_prod_X_sub_C {Q : ℕ → S → Prop} (hQ : WSz Q) {β : Type} (s : Finset β) (c : β → S)
    (hc : ∀ w ∈ s, Q 1 (c w)) : ∀ i, Q (3 * s.card) ((∏ w ∈ s, (X - C (c w))).coeff i) := by
  induction s using Finset.induction_on with
  | empty =>
    intro i
    simp only [Finset.prod_empty, Finset.card_empty, Polynomial.coeff_one, mul_zero]
    split_ifs
    exacts [hQ.one, hQ.zero]
  | insert a s ha ih =>
    intro i
    have hs := ih (fun w hw => hc w (Finset.mem_insert_of_mem hw))
    have hx : Q (3 * s.card + 2) ((X * ∏ w ∈ s, (X - C (c w))).coeff i) := by
      rcases i with _ | i
      · rw [Polynomial.coeff_X_mul_zero]; exact hQ.mono hQ.zero (Nat.zero_le _)
      · rw [Polynomial.coeff_X_mul]; exact hQ.mono (hs i) (by omega)
    have hm : Q (3 * s.card + 2) (c a * (∏ w ∈ s, (X - C (c w))).coeff i) :=
      hQ.mono (hQ.mul (hc a (Finset.mem_insert_self a s)) (hs i)) (by omega)
    rw [Finset.prod_insert ha, sub_mul, Polynomial.coeff_sub, Polynomial.coeff_C_mul,
      Finset.card_insert_of_notMem ha]
    exact hQ.mono (hQ.sub hx hm) (by omega)

lemma natDegree_prod_X_sub_C_le_card {β : Type} (s : Finset β) (c : β → S) :
    (∏ w ∈ s, (X - C (c w))).natDegree ≤ s.card := by
  refine (Polynomial.natDegree_prod_le (s := s) (f := fun w => X - C (c w))).trans ?_
  simpa using Finset.sum_le_sum (fun w (_ : w ∈ s) => Polynomial.natDegree_X_sub_C_le (c w))

lemma sum_coeff_prod_X_sub_C_mul_pow {β : Type} (s : Finset β) (c : β → S) (x : S) (n : ℕ) (hn : s.card < n) :
    ∑ i : Fin n, (∏ w ∈ s, (X - C (c w))).coeff i * x ^ (i : ℕ) = ∏ w ∈ s, (x - c w) := by
  have := Polynomial.eval_eq_sum_range' (p := ∏ w ∈ s, (X - C (c w))) ((natDegree_prod_X_sub_C_le_card s c).trans_lt hn) x
  rw [← Fin.sum_univ_eq_sum_range] at this
  rw [← this]
  simp [Polynomial.eval_prod]

def SingletonFrameVector (g : ℕ → S) : ℕ → Unit → S := fun j _ => g j

def AutomorphismFrameFinset (G : Subgroup (S ≃+* S)) [Fintype G] (g : ℕ → S) (k : ℕ) : Finset (Unit → S) :=
  (FrameOrbit G (SingletonFrameVector g) k).erase (fun _ => g k)

def FramePolynomial (G : Subgroup (S ≃+* S)) [Fintype G] (g : ℕ → S) (φ : S →+* S) (k : ℕ) : S[X] :=
  ∏ w ∈ AutomorphismFrameFinset G g k, (X - C (φ (w ())))

lemma mem_frameOrbit_singleton_iff {g : ℕ → S} {k : ℕ} {w : Unit → S} :
    w ∈ FrameOrbit G (SingletonFrameVector g) k ↔
      ∃ σ : G, (∀ j < k, σ.1 (g j) = g j) ∧ w = fun _ => σ.1 (g k) := by
  simp only [FrameOrbit, Finset.mem_image, mem_frameStabilizer_iff, SingletonFrameVector]
  constructor
  · rintro ⟨σ, h1, rfl⟩; exact ⟨σ, fun j hj => h1 j hj (), rfl⟩
  · rintro ⟨σ, h1, rfl⟩; exact ⟨σ, fun j hj _ => h1 j hj, rfl⟩

lemma map_coeff_framePolynomial (g : ℕ → S) (φ : S →+* S) (k i : ℕ) :
    φ ((FramePolynomial G g (RingHom.id S) k).coeff i) = (FramePolynomial G g φ k).coeff i := by
  have : FramePolynomial G g φ k = (FramePolynomial G g (RingHom.id S) k).map φ := by
    simp [FramePolynomial, Polynomial.map_prod]
  rw [this, Polynomial.coeff_map]

lemma sum_coeff_framePolynomial_mul_prod_pow (g : ℕ → S) (L : ℕ) (m : ℕ → ℕ) (hlt : ∀ k, (AutomorphismFrameFinset G g k).card < m k)
    (e : G ≃ ((k : Fin L) → Fin (m k))) (φ : S →+* S) :
    ∑ a, φ (∏ k : Fin L, (FramePolynomial G g (RingHom.id S) k).coeff (e a k)) *
        ∏ k : Fin L, g k ^ (e a k : ℕ) =
      ∏ k : Fin L, ∏ w ∈ AutomorphismFrameFinset G g k, (g k - φ (w ())) := by
  calc _ = ∑ t : (k : Fin L) → Fin (m k),
        ∏ k : Fin L, (FramePolynomial G g φ k).coeff (t k) * g k ^ (t k : ℕ) :=
        Fintype.sum_equiv e _ _ (fun a => by
          rw [map_prod, ← Finset.prod_mul_distrib]
          exact Finset.prod_congr rfl fun k _ => by rw [map_coeff_framePolynomial])
    _ = ∏ k : Fin L, ∑ j : Fin (m k), (FramePolynomial G g φ k).coeff j * g k ^ (j : ℕ) :=
        (Fintype.prod_sum (fun (k : Fin L) (j : Fin (m k)) => (FramePolynomial G g φ k).coeff j * g k ^ (j : ℕ))).symm
    _ = _ := Finset.prod_congr rfl fun k _ =>
        sum_coeff_prod_X_sub_C_mul_pow (AutomorphismFrameFinset G g k) (fun w => φ (w ())) (g k) (m k) (hlt k)

end LGCAlAux

theorem chainCard {S I : Type} [CommRing S] (G : Subgroup (S ≃+* S)) [Fintype G] (L κ : ℕ) (v : ℕ → I → S)
    (orb : ∀ k < L, Set.ncard {w : I → S | ∃ σ : G, (∀ j < k, ∀ x, σ.1 (v j x) = v j x) ∧ w = fun x => σ.1 (v k x)} ≤ κ)
    (fa : ∀ σ : G, (∀ j < L, ∀ x, σ.1 (v j x) = v j x) → σ = 1) : Fintype.card G ≤ κ ^ L := by
  rw [card_eq_prod_card_frameOrbit v L fa]
  calc ∏ i ∈ Finset.range L, (FrameOrbit G v i).card ≤ ∏ _i ∈ Finset.range L, κ :=
        Finset.prod_le_prod' fun i hi => by
          have := orb i (Finset.mem_range.1 hi)
          rwa [setOf_eq_frameOrbit, Set.ncard_coe_finset] at this
    _ = κ ^ L := by simp

theorem frameAbs {S : Type} [CommRing S] (G : Subgroup (S ≃+* S)) [Fintype G] (L κ : ℕ) (g : ℕ → S)
    (orb : ∀ k < L, Set.ncard {w | ∃ σ : G, (∀ j < k, σ.1 (g j) = g j) ∧ w = σ.1 (g k)} ≤ κ)
    (fa : ∀ σ : G, (∀ j < L, σ.1 (g j) = g j) → σ = 1) : ∃ (b d : G → S) (h : Multiset S),
    ∑ a, d a * b a = h.prod ∧ (∀ σ : G, σ ≠ 1 → ∑ a, σ.1 (d a) * b a = 0) ∧ h.card ≤ L * κ ∧
    (∀ x ∈ h, ∃ k < L, ∃ σ : G, (∀ j < k, σ.1 (g j) = g j) ∧ σ.1 (g k) ≠ g k ∧ x = g k - σ.1 (g k)) ∧
    ∀ Q, WSz Q → (∀ k < L, ∀ σ : G, Q 1 (σ.1 (g k))) →
      Q (L * (3 * κ + 1)) h.prod ∧ ∀ a, Q (L * (3 * κ + 1)) (b a) ∧ Q (L * (3 * κ + 1)) (d a) := by
  obtain ⟨m, hm⟩ : ∃ m : ℕ → ℕ, ∀ k, m k = (FrameOrbit G (SingletonFrameVector g) k).card := ⟨_, fun _ => rfl⟩
  have fa' : ∀ σ : G, (∀ j < L, ∀ x, σ.1 (SingletonFrameVector g j x) = SingletonFrameVector g j x) → σ = 1 :=
    fun σ h => fa σ fun j hj => h j hj ()
  have hcard : Fintype.card G = Fintype.card ((k : Fin L) → Fin (m k)) := by
    rw [card_eq_prod_card_frameOrbit _ L fa', Fintype.card_pi]
    simp only [Fintype.card_fin, hm]
    exact (Fin.prod_univ_eq_prod_range (fun i => (FrameOrbit G (SingletonFrameVector g) i).card) L).symm
  have hmemO : ∀ k, (fun _ : Unit => g k) ∈ FrameOrbit G (SingletonFrameVector g) k :=
    fun k => mem_frameOrbit_singleton_iff.2 ⟨1, fun _ _ => rfl, rfl⟩
  have hlt : ∀ k, (AutomorphismFrameFinset G g k).card < m k := fun k => by
    rw [hm]; exact Finset.card_erase_lt_of_mem (hmemO k)
  have hOk : ∀ k < L, (FrameOrbit G (SingletonFrameVector g) k).card ≤ κ := by
    intro k hk
    have inj : Function.Injective (fun w : Unit → S => w ()) := fun w w' h => funext fun _ => h
    rw [← Finset.card_image_of_injective _ inj, ← Set.ncard_coe_finset]
    convert orb k hk using 2
    ext y
    simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe, mem_frameOrbit_singleton_iff, Set.mem_setOf_eq]
    constructor
    · rintro ⟨w, ⟨σ, h1, rfl⟩, rfl⟩; exact ⟨σ, h1, rfl⟩
    · rintro ⟨σ, h1, rfl⟩; exact ⟨_, ⟨σ, h1, rfl⟩, rfl⟩
  let e := Fintype.equivOfCardEq hcard
  have hsum := sum_coeff_framePolynomial_mul_prod_pow g L m hlt e
  have hprod : (((Finset.univ : Finset (Fin L)).sigma (fun k => AutomorphismFrameFinset G g k)).val.map
      (fun p => g p.1 - p.2 ())).prod = ∏ k : Fin L, ∏ w ∈ AutomorphismFrameFinset G g k, (g k - w ()) := by
    rw [← Finset.prod_eq_multiset_prod, Finset.prod_sigma]
  have hmemh : ∀ x ∈ ((Finset.univ : Finset (Fin L)).sigma (fun k => AutomorphismFrameFinset G g k)).val.map
      (fun p => g p.1 - p.2 ()), ∃ k < L, ∃ σ : G, (∀ j < k, σ.1 (g j) = g j) ∧
        σ.1 (g k) ≠ g k ∧ x = g k - σ.1 (g k) := by
    intro x hx
    obtain ⟨⟨k, w⟩, hp, rfl⟩ := Multiset.mem_map.1 hx
    rw [Finset.mem_val, Finset.mem_sigma] at hp
    dsimp only at hp
    rw [AutomorphismFrameFinset, Finset.mem_erase] at hp
    obtain ⟨-, hne, hw⟩ := hp
    obtain ⟨σ, h1, rfl⟩ := mem_frameOrbit_singleton_iff.1 hw
    exact ⟨k, k.2, σ, h1, fun h => hne (funext fun _ => h), rfl⟩
  refine ⟨fun a => ∏ k : Fin L, g k ^ (e a k : ℕ),
    fun a => ∏ k : Fin L, (FramePolynomial G g (RingHom.id S) k).coeff (e a k),
    ((Finset.univ : Finset (Fin L)).sigma (fun k => AutomorphismFrameFinset G g k)).val.map
      (fun p => g p.1 - p.2 ()), ?_, ?_, ?_, hmemh, ?_⟩
  · have := hsum (RingHom.id S)
    simp only [RingHom.id_apply] at this
    rw [hprod]; exact this
  · intro σ hσ
    have hs := hsum (σ.1 : S →+* S)
    simp only [RingEquiv.coe_toRingHom] at hs
    rw [hs]
    have hex : ∃ j, j < L ∧ σ.1 (g j) ≠ g j := by
      by_contra hne; push_neg at hne; exact hσ (fa σ hne)
    obtain ⟨hk0L, hk0⟩ := Nat.find_spec hex
    have hfix : ∀ j < Nat.find hex, σ.1 (g j) = g j := fun j hj => by
      have := Nat.find_min hex hj; push_neg at this; exact this (by omega)
    refine Finset.prod_eq_zero (Finset.mem_univ (⟨Nat.find hex, hk0L⟩ : Fin L))
      (Finset.prod_eq_zero (i := fun _ => σ.1.symm (g (Nat.find hex))) ?_ ?_)
    · rw [AutomorphismFrameFinset, Finset.mem_erase, mem_frameOrbit_singleton_iff]
      refine ⟨fun h => hk0 ?_, σ⁻¹, fun j hj => ?_, rfl⟩
      · have h' : σ.1.symm (g (Nat.find hex)) = g (Nat.find hex) := congrFun h ()
        have := congrArg σ.1 h'
        rw [RingEquiv.apply_symm_apply] at this
        exact this.symm
      · have := σ.1.symm_apply_apply (g j)
        rw [hfix j hj] at this
        exact this
    · show g (Nat.find hex) - σ.1 (σ.1.symm (g (Nat.find hex))) = 0
      rw [RingEquiv.apply_symm_apply, sub_self]
  · rw [Multiset.card_map, Finset.card_val, Finset.card_sigma]
    calc ∑ k : Fin L, (AutomorphismFrameFinset G g k).card ≤ ∑ _k : Fin L, κ :=
          Finset.sum_le_sum fun k _ => Finset.card_erase_le.trans (hOk k k.2)
      _ = L * κ := by simp
  · intro Q hQ hQg
    have hQ1 : ∀ k < L, Q 1 (g k) := fun k hk => hQg k hk 1
    have hpow : ∀ x, Q 1 x → ∀ t, Q (2 * t) (x ^ t) := by
      intro x hx t
      induction t with
      | zero => simpa using hQ.one
      | succ t ih => rw [pow_succ]; exact hQ.mono (hQ.mul ih hx) (by omega)
    have hEsz : ∀ k : Fin L, ∀ w ∈ AutomorphismFrameFinset G g k, Q 1 (RingHom.id S (w ())) := by
      intro k w hw
      rw [AutomorphismFrameFinset, Finset.mem_erase, mem_frameOrbit_singleton_iff] at hw
      obtain ⟨-, σ, -, rfl⟩ := hw
      exact hQg k k.2 σ
    have hcardh : Multiset.card (((Finset.univ : Finset (Fin L)).sigma
        (fun k => AutomorphismFrameFinset G g k)).val.map (fun p => g p.1 - p.2 ())) ≤ L * κ := by
      rw [Multiset.card_map, Finset.card_val, Finset.card_sigma]
      calc ∑ k : Fin L, (AutomorphismFrameFinset G g k).card ≤ ∑ _k : Fin L, κ :=
            Finset.sum_le_sum fun k _ => Finset.card_erase_le.trans (hOk k k.2)
        _ = L * κ := by simp
    refine ⟨?_, fun a => ⟨?_, ?_⟩⟩
    · refine hQ.mono (size_multiset_prod hQ 2 _ fun x hx => ?_) (by nlinarith [hcardh])
      obtain ⟨k, hk, σ, -, -, rfl⟩ := hmemh x hx
      exact hQ.sub (hQ1 k hk) (hQg k hk σ)
    · have := size_finset_prod hQ (3 * κ) Finset.univ (fun k : Fin L => g k ^ (e a k : ℕ))
        fun k _ => hQ.mono (hpow _ (hQ1 k k.2) _) (by
          have h1 := (e a k).2; have h2 := hOk k k.2; rw [← hm] at h2; omega)
      rwa [Finset.card_univ, Fintype.card_fin] at this
    · have := size_finset_prod hQ (3 * κ) Finset.univ
        (fun k : Fin L => (FramePolynomial G g (RingHom.id S) k).coeff (e a k))
        fun k _ => hQ.mono (size_coeff_prod_X_sub_C hQ (AutomorphismFrameFinset G g k) (fun w => RingHom.id S (w ()))
          (hEsz k) _) (by
            have h2 := (Finset.card_erase_le (s := FrameOrbit G (SingletonFrameVector g) k) (a := fun _ => g k)).trans (hOk k k.2)
            unfold AutomorphismFrameFinset; omega)
      rwa [Finset.card_univ, Fintype.card_fin] at this

end MumfordTateTateForms.LG
