import Gln.ArtinConjecture.AllFieldsProofs.BlockStep.BlockDescent.KoszulComplex
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.KoszulConeDescent
open CategoryTheory ArtinAllFields.CyclicPatchedModules

variable {A : Type} [CommRing A] {r : ℕ} (ϖ : A) (j : ℕ)

theorem mem_prod_iff {P Q : Type} [AddCommGroup P] [Module A P] [AddCommGroup Q] [Module A Q] (x : P × Q) :
    x ∈ (Ideal.span {ϖ} ^ j) • (⊤ : Submodule A (P × Q)) ↔
      x.1 ∈ (Ideal.span {ϖ} ^ j) • (⊤ : Submodule A P) ∧ x.2 ∈ (Ideal.span {ϖ} ^ j) • (⊤ : Submodule A Q) := by
  simp only [mem_pow_iff]
  constructor
  · rintro ⟨m, rfl⟩; exact ⟨⟨m.1, rfl⟩, ⟨m.2, rfl⟩⟩
  · rintro ⟨⟨m₁, h₁⟩, ⟨m₂, h₂⟩⟩; exact ⟨(m₁, m₂), Prod.ext h₁ h₂⟩

theorem mem_pi_iff {ι : Type} {P : ι → Type} [∀ i, AddCommGroup (P i)] [∀ i, Module A (P i)] (x : ∀ i, P i) :
    x ∈ (Ideal.span {ϖ} ^ j) • (⊤ : Submodule A (∀ i, P i)) ↔ ∀ i, x i ∈ (Ideal.span {ϖ} ^ j) • (⊤ : Submodule A (P i)) := by
  simp only [mem_pow_iff]
  constructor
  · rintro ⟨m, rfl⟩ i; exact ⟨m i, rfl⟩
  · intro h; choose m hm using h; exact ⟨m, funext hm⟩

def sx {B : Cx A} {n : ℤ} (y : B.X (n + 1)) : ShiftedTerm B n := fun m => m.2.symm ▸ y
@[simp] theorem toShiftedTerm_apply {B : Cx A} {n : ℤ} (y : B.X (n + 1)) : sx y ⟨n + 1, rfl⟩ = y := rfl

theorem eq_sx_apply {B : Cx A} {n : ℤ} (c : ShiftedTerm B n) : c = sx (c ⟨n + 1, rfl⟩) := by
  funext ⟨m, hm⟩; subst hm; rfl

theorem shiftedTerm_mem_pow_smul_top_iff {B : Cx A} {n : ℤ} (c : ShiftedTerm B n) :
    c ∈ (Ideal.span {ϖ} ^ j) • (⊤ : Submodule A (ShiftedTerm B n)) ↔ c ⟨n + 1, rfl⟩ ∈ (Ideal.span {ϖ} ^ j) • (⊤ : Submodule A (B.X (n + 1))) := by
  rw [mem_pi_iff]
  constructor
  · intro h; exact h ⟨n + 1, rfl⟩
  · rintro h ⟨m, hm⟩; subst hm; exact h

section Cone
variable {B W : Cx A} (i : B ⟶ W)

theorem cone_dif (n : ℤ) : dif (cone i) n (n + 1) = mappingConeDifferential i n (n + 1) rfl := by unfold dif; rw [cone_d']; rfl

theorem cone_cyc {n : ℤ} (c : ConeTerm₂ B W n) : c ∈ cyc (cone i) (Ideal.span {ϖ} ^ j) n ↔
    (B.d (n + 1) (n + 1 + 1)).hom (c.1 ⟨n + 1, rfl⟩) ∈ (Ideal.span {ϖ} ^ j) • (⊤ : Submodule A (B.X (n + 1 + 1))) ∧
    (W.d n (n + 1)).hom c.2 + (i.f (n + 1)).hom (c.1 ⟨n + 1, rfl⟩) ∈ (Ideal.span {ϖ} ^ j) • (⊤ : Submodule A (W.X (n + 1))) := by
  show dif (cone i) n (n + 1) c ∈ (Ideal.span {ϖ} ^ j) • (⊤ : Submodule A ((cone i).X (n + 1))) ↔ _
  rw [cone_dif]
  change mappingConeDifferential i n (n + 1) rfl c ∈ (Ideal.span {ϖ} ^ j) • (⊤ : Submodule A (ConeTerm₂ B W (n + 1))) ↔ _
  rw [mappingConeDifferential_apply, mem_prod_iff, shiftedTerm_mem_pow_smul_top_iff]
  simp only [neg_mem_iff]

theorem exists_sub_mem_smul_top_cone_boundaries {k : ℤ} (c : ConeTerm₂ B W (k + 1)) : c ∈ boundary₂ (cone i) (Ideal.span {ϖ} ^ j) (k + 1) ↔
    ∃ (b' : B.X (k + 1)) (w' : W.X k), c.1 ⟨k + 1 + 1, rfl⟩ + (B.d (k + 1) (k + 1 + 1)).hom b' ∈ (Ideal.span {ϖ} ^ j) • (⊤ : Submodule A (B.X (k + 1 + 1))) ∧
      c.2 - (W.d k (k + 1)).hom w' - (i.f (k + 1)).hom b' ∈ (Ideal.span {ϖ} ^ j) • (⊤ : Submodule A (W.X (k + 1))) := by
  refine (mem_boundaries_iff_exists_sub_differential (cone i) (Ideal.span {ϖ} ^ j) (k := k) rfl c).trans ?_
  rw [cone_dif]
  change (∃ c' : ConeTerm₂ B W k, c - mappingConeDifferential i k (k + 1) rfl c' ∈ (Ideal.span {ϖ} ^ j) • (⊤ : Submodule A (ConeTerm₂ B W (k + 1)))) ↔ _
  constructor
  · rintro ⟨c', hc'⟩
    rw [mappingConeDifferential_apply, mem_prod_iff, shiftedTerm_mem_pow_smul_top_iff] at hc'
    refine ⟨c'.1 ⟨k + 1, rfl⟩, c'.2, ?_, ?_⟩
    · simpa using hc'.1
    · have := hc'.2; simp only [Prod.snd_sub] at this; convert this using 1; abel
  · rintro ⟨b', w', h₁, h₂⟩
    refine ⟨(sx b', w'), ?_⟩
    rw [mappingConeDifferential_apply, mem_prod_iff, shiftedTerm_mem_pow_smul_top_iff]
    refine ⟨by simpa using h₁, ?_⟩
    simp only [Prod.snd_sub, toShiftedTerm_apply]; convert h₂ using 1; abel
end Cone

theorem cyc_iff_of (M : Cx A) (𝔟 : Ideal A) {i m : ℤ} (h : i + 1 = m) (x : M.X i) :
    x ∈ cyc M 𝔟 i ↔ dif M i m x ∈ 𝔟 • (⊤ : Submodule A (M.X m)) := by subst h; rfl

section KosMod
variable {E : Cx A} {g : ℤ} {t : Fin r → A}

theorem koszulCoeff_mem_span_pow_one (small : ∀ a, ϖ ∣ t a) (J : Finset (Fin r)) (a : Fin r) : kc t J a ∈ Ideal.span {ϖ} ^ 1 := by
  rw [pow_one, kc, neg_mem_iff]
  exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton.2 (small a))

theorem kos_sum_mem (small : ∀ a, ϖ ∣ t a) {n n' : ℤ} (h : n' = n + 1) (v : KX r E g n) (J : Finset (Fin r))
    (m : {m : ℤ // m = n' + 1 + g + J.card}) :
    ∑ a, kc t J a • (if ha : a ∈ J then 0 else v (insert a J) ⟨m.1, degree_insert_eq g h ha m.2⟩) ∈ (Ideal.span {ϖ} ^ 1) • (⊤ : Submodule A (E.X m)) :=
  Submodule.sum_mem _ fun a _ => Submodule.smul_mem_smul (koszulCoeff_mem_span_pow_one ϖ small J a) trivial

theorem kos_dif' (n : ℤ) (v : KX r E g n) : dif (kos E g t) n (n + 1) v = koszulTensorDifferential E g t n (n + 1) rfl v := by rw [kos_dif]; rfl

theorem koszulTensorDifferential_mem_iff (small : ∀ a, ϖ ∣ t a) {n : ℤ} (v : KX r E g n) (J : Finset (Fin r)) (m : {m : ℤ // m = n + 1 + 1 + g + J.card}) :
    koszulTensorDifferential E g t n (n + 1) rfl v J m ∈ (Ideal.span {ϖ} ^ 1) • (⊤ : Submodule A (E.X m)) ↔
      (E.d (n + 1 + g + J.card) m.1).hom (v J ⟨_, rfl⟩) ∈ (Ideal.span {ϖ} ^ 1) • (⊤ : Submodule A (E.X m)) := by
  rw [koszulTensorDifferential_apply, Submodule.add_mem_iff_left _ (kos_sum_mem ϖ small rfl v J m), Units.smul_def]
  constructor
  · intro h; simpa [← mul_smul] using Submodule.smul_of_tower_mem _ ((koszulSign₃ g J : ℤ)) h
  · intro h; exact Submodule.smul_of_tower_mem _ _ h

theorem kos_cyc (small : ∀ a, ϖ ∣ t a) {n : ℤ} (v : KX r E g n) :
    v ∈ cyc (kos E g t) (Ideal.span {ϖ} ^ 1) n ↔ ∀ J (m : ℤ) (hm : m = n + 1 + g + J.card), v J ⟨m, hm⟩ ∈ cyc E (Ideal.span {ϖ} ^ 1) m := by
  show dif (kos E g t) n (n + 1) v ∈ (Ideal.span {ϖ} ^ 1) • (⊤ : Submodule A ((kos E g t).X (n + 1))) ↔ _
  rw [kos_dif']
  change koszulTensorDifferential E g t n (n + 1) rfl v ∈ (Ideal.span {ϖ} ^ 1) • (⊤ : Submodule A (KX r E g (n + 1))) ↔ _
  rw [mem_pi_iff]
  simp only [mem_pi_iff]
  constructor
  · intro h J m hm
    subst hm
    rw [cyc_iff_of E _ (m := n + 1 + 1 + g + J.card) (by ring)]
    exact (koszulTensorDifferential_mem_iff ϖ small v J ⟨_, rfl⟩).1 (h J ⟨_, rfl⟩)
  · intro h J m
    refine (koszulTensorDifferential_mem_iff ϖ small v J m).2 ?_
    exact (cyc_iff_of E _ (by rw [m.2]; ring) _).1 (h J _ rfl)
theorem mem_boundaries_koszul_iff (small : ∀ a, ϖ ∣ t a) {k : ℤ} (v : KX r E g (k + 1)) :
    v ∈ boundary₂ (kos E g t) (Ideal.span {ϖ} ^ 1) (k + 1) ↔
      ∀ J (m : ℤ) (hm : m = k + 1 + 1 + g + J.card), v J ⟨m, hm⟩ ∈ boundary₂ E (Ideal.span {ϖ} ^ 1) m := by
  refine (mem_boundaries_iff_exists_sub_differential (kos E g t) _ (k := k) rfl v).trans ?_
  rw [kos_dif]
  change (∃ u : KX r E g k, v - koszulTensorDifferential E g t k (k + 1) rfl u ∈ (Ideal.span {ϖ} ^ 1) • (⊤ : Submodule A (KX r E g (k + 1)))) ↔ _
  simp only [mem_pi_iff]
  constructor
  · rintro ⟨u, hu⟩ J m hm
    subst hm
    have h := hu J ⟨_, rfl⟩
    rw [Pi.sub_apply, Pi.sub_apply, koszulTensorDifferential_apply] at h
    refine (mem_boundaries_iff_exists_sub_differential E _ (k := k + 1 + g + J.card) (by ring) _).2 ⟨koszulSign₃ g J • u J ⟨_, rfl⟩, ?_⟩
    have := Submodule.add_mem _ h (kos_sum_mem ϖ small rfl u J ⟨_, rfl⟩)
    convert this using 1
    simp only [dif, Units.smul_def, map_zsmul]; abel
  · intro h
    choose w hw using fun J => (mem_boundaries_iff_exists_sub_differential E (Ideal.span {ϖ} ^ 1) (k := k + 1 + g + J.card) (by ring) _).1 (h J _ rfl)
    refine ⟨fun J m => m.2.symm ▸ (koszulSign₃ g J • w J), ?_⟩
    intro J m
    obtain ⟨m, hm⟩ := m
    subst hm
    rw [Pi.sub_apply, Pi.sub_apply, koszulTensorDifferential_apply]
    have := Submodule.sub_mem _ (hw J) (kos_sum_mem ϖ small rfl (fun J (m : {m : ℤ // m = k + 1 + g + J.card}) => m.2.symm ▸ (koszulSign₃ g J • w J)) J ⟨_, rfl⟩)
    convert this using 1
    simp only [dif, Units.smul_def, map_zsmul, smul_smul, ← Units.val_mul, Int.units_mul_self, Units.val_one, one_smul]
    abel

end KosMod

def Good {M T : Cx A} {𝔟 : Ideal A} (z : AdditiveChainMapModIdeal M M 𝔟 𝔟) (ε : AdditiveChainMapModIdeal T T 𝔟 𝔟) (Θ : AdditiveChainMapModIdeal M T 𝔟 𝔟) (n : ℤ) : Prop :=
  Nil (z.eH n) ∧ Nil (ε.eH n) ∧ Surj (z.eH n) (ε.eH n) (Θ.H n) ∧ Inj (z.eH n) (ε.eH n) (Θ.H n)

section Abstract
variable {G : Type*} [AddCommGroup G]

theorem isKilledByPower_of_apply_eq_zero {e : AddMonoid.End G} {x : G} (h : e x = 0) : IsKilledByPower e x := ⟨1, by rw [(pow_one e : e ^ 1 = e)]; exact h⟩

theorem idem_of_nil {e : AddMonoid.End G} (h : ∀ x, (e * (e - 1)) x = 0) (x : G) : e (e x) = e x := by
  have := h x
  rw [end_mul_apply, end_sub_apply, end_one_apply, map_sub, sub_eq_zero] at this
  exact this

theorem N0_idem {e : AddMonoid.End G} (h : ∀ x, (e * (e - 1)) x = 0) {x : G} (hx : N0 e x) : e x = 0 := by
  obtain ⟨K, hK⟩ := hx
  have key : ∀ K : ℕ, (e ^ (K + 1)) x = e x := by
    intro K
    induction K with
    | zero => simp
    | succ K ih => rw [pow_succ', end_mul_apply, ih, idem_of_nil h]
  cases K with
  | zero => simp at hK; rw [hK, map_zero]
  | succ K => rw [← key K, hK]

theorem sub_one_pow_of_kill {z : AddMonoid.End G} {s : G} (h : z s = 0) (K : ℕ) : ((z - 1) ^ K) s = ((-1 : ℤ) ^ K) • s := by
  induction K with
  | zero => simp
  | succ K ih => rw [pow_succ', end_mul_apply, ih, map_zsmul, end_sub_apply, h, end_one_apply, zero_sub, pow_succ', smul_neg,
      neg_one_mul, neg_smul, ← smul_neg]

theorem nil_of_kill {z : AddMonoid.End G} {x : G} {a b : ℕ} (h : (z ^ a * (z - 1) ^ b) x = 0) : IsKilledByPower (z * (z - 1)) x := by
  refine ⟨a + b, ?_⟩
  have key : ((Polynomial.X : Polynomial ℤ) * (Polynomial.X - 1)) ^ (a + b) =
      (Polynomial.X ^ b * (Polynomial.X - 1) ^ a) * (Polynomial.X ^ a * (Polynomial.X - 1) ^ b) := by
    rw [mul_pow, pow_add, pow_add]; ring
  have : (z * (z - 1)) ^ (a + b) = (z ^ b * (z - 1) ^ a) * (z ^ a * (z - 1) ^ b) := by
    simpa using congrArg (Polynomial.aeval z) key
  rw [this, end_mul_apply, h, map_zero]
end Abstract

section One
variable {B W X E : Cx A} (i : B ⟶ W) (p : W ⟶ X)

theorem split_ap (split : IsSplit i p) (n : ℤ) : ∃ (ρ : W.X n →ₗ[A] B.X n) (σ : X.X n →ₗ[A] W.X n),
    (∀ b, ρ ((i.f n).hom b) = b) ∧ (∀ x, (p.f n).hom (σ x) = x) ∧ ∀ w, (i.f n).hom (ρ w) + σ ((p.f n).hom w) = w := by
  obtain ⟨ρ, σ, h₁, h₂, h₃⟩ := split.2 n
  refine ⟨ρ.hom, σ.hom, fun b => ?_, fun x => ?_, fun w => ?_⟩
  · simpa using congr(($h₁).hom b)
  · simpa using congr(($h₂).hom x)
  · simpa using congr(($h₃).hom w)

theorem proj_incl_eq_zero_of_isSplit (split : IsSplit i p) (n : ℤ) (b : B.X n) : (p.f n).hom ((i.f n).hom b) = 0 := by
  simpa using congr((($(split.1)).f n).hom b)

variable {ϖ}

theorem kill_cone (split : IsSplit i p) (zW : W ⟶ W) (zX : X ⟶ X) (hzp : zW ≫ p = p ≫ zX)
    (kill : ∀ n, ∀ w ∈ cyc W (Ideal.span {ϖ} ^ 1) n, (zX.f n).hom ((p.f n).hom w) ∈ boundary₂ X (Ideal.span {ϖ} ^ 1) n)
    {k : ℤ} (w : W.X (k + 1)) (hw : w ∈ cyc W (Ideal.span {ϖ} ^ 1) (k + 1)) :
    ((0 : ShiftedTerm B (k + 1)), (zW.f (k + 1)).hom w) ∈ boundary₂ (cone i) (Ideal.span {ϖ} ^ 1) (k + 1) := by
  obtain ⟨x, hx⟩ := (mem_boundaries_iff_exists_sub_differential X _ (k := k) rfl _).1 (kill _ w hw)
  obtain ⟨ρ₀, σ₀, -, hσ₀, -⟩ := split_ap i p split k
  obtain ⟨ρ, σ, -, -, h₃⟩ := split_ap i p split (k + 1)
  obtain ⟨ρ₂, -, hρ₂, -, -⟩ := split_ap i p split (k + 1 + 1)
  set y := (zW.f (k + 1)).hom w - (W.d k (k + 1)).hom (σ₀ x)
  have hpy : (p.f (k + 1)).hom y ∈ (Ideal.span {ϖ} ^ 1) • (⊤ : Submodule A (X.X (k + 1))) := by
    have e : (p.f (k + 1)).hom y = (zX.f (k + 1)).hom ((p.f (k + 1)).hom w) - dif X k (k + 1) x := by
      simp only [y, map_sub, dif]
      rw [← comm_ap, hσ₀]
      congr 1
      simpa using congr((($hzp).f (k + 1)).hom w)
    rw [e]; exact hx
  have hsy : σ ((p.f (k + 1)).hom y) ∈ (Ideal.span {ϖ} ^ 1) • (⊤ : Submodule A (W.X (k + 1))) := lin_mem _ hpy
  rw [exists_sub_mem_smul_top_cone_boundaries]
  refine ⟨ρ y, σ₀ x, ?_, ?_⟩
  · simp only [Pi.zero_apply, zero_add]
    rw [← hρ₂ ((B.d (k + 1) (k + 1 + 1)).hom (ρ y)), ← comm_ap]
    apply lin_mem
    have e : (W.d (k + 1) (k + 1 + 1)).hom ((i.f (k + 1)).hom (ρ y)) =
        (zW.f (k + 1 + 1)).hom (dif W (k + 1) (k + 1 + 1) w) - (W.d (k + 1) (k + 1 + 1)).hom (σ ((p.f (k + 1)).hom y)) := by
      have h4 : (i.f (k + 1)).hom (ρ y) = y - σ ((p.f (k + 1)).hom y) := eq_sub_of_add_eq (h₃ y)
      rw [h4, map_sub]
      congr 1
      simp only [y, map_sub, d_d_apply_eq_zero, sub_zero, dif]
      rw [comm_ap]
    rw [e]
    exact Submodule.sub_mem _ ((AdditiveChainMapModIdeal.ofHom zW _).sm _ _ hw) (d_mem W hsy)
  · have e : y - (i.f (k + 1)).hom (ρ y) = σ ((p.f (k + 1)).hom y) := by
      rw [sub_eq_iff_eq_add]; exact (h₃ y).symm.trans (add_comm _ _)
    show y - (i.f (k + 1)).hom (ρ y) ∈ _
    rw [e]; exact hsy
end One

section Facts
variable {B W X E : Cx A} (i : B ⟶ W) (p : W ⟶ X) {ϖ : A}

theorem cone_to_W {k : ℤ} (c : ConeTerm₂ B W (k + 1)) (hc : c ∈ cyc (cone i) (Ideal.span {ϖ} ^ 1) (k + 1))
    (hb : c.1 ⟨k + 1 + 1, rfl⟩ ∈ boundary₂ B (Ideal.span {ϖ} ^ 1) (k + 1 + 1)) :
    ∃ w, ∃ _ : w ∈ cyc W (Ideal.span {ϖ} ^ 1) (k + 1), c - ((0 : ShiftedTerm B (k + 1)), w) ∈ boundary₂ (cone i) (Ideal.span {ϖ} ^ 1) (k + 1) := by
  obtain ⟨b', hb'⟩ := (mem_boundaries_iff_exists_sub_differential B _ (k := k + 1) rfl _).1 hb
  rw [cone_cyc] at hc
  refine ⟨c.2 + (i.f (k + 1)).hom b', ?_, ?_⟩
  · rw [mem_cyc_iff]
    have e : dif W (k + 1) (k + 1 + 1) (c.2 + (i.f (k + 1)).hom b') = ((W.d (k + 1) (k + 1 + 1)).hom c.2 + (i.f (k + 1 + 1)).hom (c.1 ⟨k + 1 + 1, rfl⟩))
        - (i.f (k + 1 + 1)).hom (c.1 ⟨k + 1 + 1, rfl⟩ - dif B (k + 1) (k + 1 + 1) b') := by
      simp only [dif, map_add, map_sub, comm_ap]; abel
    rw [e]; exact Submodule.sub_mem _ hc.2 (lin_mem _ hb')
  · rw [exists_sub_mem_smul_top_cone_boundaries]
    refine ⟨-b', 0, ?_, ?_⟩
    · simp only [Prod.fst_sub, Pi.sub_apply, Pi.zero_apply, sub_zero, map_neg, ← sub_eq_add_neg]; exact hb'
    · simp only [Prod.snd_sub, map_zero, sub_zero, map_neg, sub_neg_eq_add, sub_add_cancel_left]
      simp

theorem fst_mem_dead_of_mem_cycles_cone {k : ℤ} (c : ConeTerm₂ B W (k + 1)) (hc : c ∈ cyc (cone i) (Ideal.span {ϖ} ^ 1) (k + 1)) :
    c.1 ⟨k + 1 + 1, rfl⟩ ∈ ArtinAllFields.EF.BlockStep₂.BoundarySequence.dead ⟨E, B, W, X, i, p⟩ (Ideal.span {ϖ} ^ 1) (k + 1 + 1) := by
  rw [cone_cyc] at hc
  refine ⟨hc.1, ?_⟩
  show (i.f (k + 1 + 1)).hom (c.1 ⟨k + 1 + 1, rfl⟩) ∈ boundary₂ W _ _
  refine (mem_boundaries_iff_exists_sub_differential W _ (k := k + 1) rfl _).2 ⟨-c.2, ?_⟩
  rw [map_neg, sub_neg_eq_add]
  convert hc.2 using 1
  exact add_comm _ _

theorem fst_mem_boundaries_of_mem_boundaries_cone {k : ℤ} (c : ConeTerm₂ B W (k + 1)) (hc : c ∈ boundary₂ (cone i) (Ideal.span {ϖ} ^ 1) (k + 1)) :
    c.1 ⟨k + 1 + 1, rfl⟩ ∈ boundary₂ B (Ideal.span {ϖ} ^ 1) (k + 1 + 1) := by
  obtain ⟨b', -, h, -⟩ := (exists_sub_mem_smul_top_cone_boundaries _ _ i c).1 hc
  exact (mem_boundaries_iff_exists_sub_differential B _ (k := k + 1) rfl _).2 ⟨-b', by rw [map_neg, sub_neg_eq_add]; exact h⟩
end Facts

section Comp
variable {B W : Cx A} {i : B ⟶ W}

def Comp (f : End (cone i)) (fb : End B) (fw : End W) : Prop :=
  ∀ n (c : ConeTerm₂ B W n), (f.f n).hom c = (fun m => (fb.f m.1).hom (c.1 m), (fw.f n).hom c.2)

theorem Comp.map (zB : End B) (zW : End W) (h : i ≫ zW = zB ≫ i) : Comp (coneMap zB zW h : End (cone i)) zB zW := fun _ _ => rfl
theorem Comp.one : Comp (1 : End (cone i)) 1 1 := fun _ _ => rfl
theorem Comp.mul {f f' : End (cone i)} {fb fb' : End B} {fw fw' : End W} (h : Comp f fb fw) (h' : Comp f' fb' fw') :
    Comp (f * f') (fb * fb') (fw * fw') := fun n c => by
  show (f.f n).hom ((f'.f n).hom c) = _
  rw [h', h]; rfl
theorem Comp.sub {f f' : End (cone i)} {fb fb' : End B} {fw fw' : End W} (h : Comp f fb fw) (h' : Comp f' fb' fw') :
    Comp (f - f') (fb - fb') (fw - fw') := fun n c => by
  show (f.f n).hom c - (f'.f n).hom c = _
  rw [h', h]; rfl
theorem Comp.pow {f : End (cone i)} {fb : End B} {fw : End W} (h : Comp f fb fw) : ∀ K : ℕ, Comp (f ^ K) (fb ^ K) (fw ^ K)
  | 0 => by simpa using Comp.one
  | K + 1 => by rw [pow_succ, pow_succ, pow_succ]; exact (Comp.pow h K).mul h
theorem Comp.fst {f : End (cone i)} {fb : End B} {fw : End W} (h : Comp f fb fw) (n : ℤ) (c : ConeTerm₂ B W n) :
    ((f.f n).hom c).1 ⟨n + 1, rfl⟩ = (fb.f (n + 1)).hom (c.1 ⟨n + 1, rfl⟩) := by rw [h]
end Comp

theorem koszulTensorEnd_pow_apply {E : Cx A} {g : ℤ} {t : Fin r → A} {ϖ : A} (ε : Finset (Fin r) → ArtinAllFields.EF.BlockStep₂.DegreewiseAddEnd E) (hch) (hlin) (hkos) (j : ℕ) (n : ℤ)
    (K : ℕ) (v : KX r E g n) :
    (((koszulTensorEnd (g := g) (t := t) ε hch ϖ hlin hkos j).e n) ^ K) v = fun J m => ((ε J m.1) ^ K) (v J m) := by
  induction K with
  | zero => rfl
  | succ K ih =>
    rw [pow_succ']
    show (koszulTensorEnd (g := g) (t := t) ε hch ϖ hlin hkos j).e n ((((koszulTensorEnd (g := g) (t := t) ε hch ϖ hlin hkos j).e n) ^ K) v) = _
    rw [ih]
    funext J m
    show ε J m.1 ((ε J m.1 ^ K) (v J m)) = _
    rw [pow_succ', end_mul_apply]

structure BlockDescentData (A : Type) [CommRing A] (r : ℕ) where
  (E B W X : Cx A)
  i : B ⟶ W
  p : W ⟶ X
  zB : End B
  zW : End W
  zX : End X
  ϖ : A
  g : ℤ
  t : Fin r → A
  φ : Finset (Fin r) → Mat B E
  ε : Finset (Fin r) → ArtinAllFields.EF.BlockStep₂.DegreewiseAddEnd E

structure BlockDescentData.Ok (D : BlockDescentData A r) : Prop where
  hzi : D.i ≫ D.zW = D.zB ≫ D.i
  hzp : D.zW ≫ D.p = D.p ≫ D.zX
  small : ∀ a, D.ϖ ∣ D.t a
  kos : ArtinAllFields.EF.BlockStep₂.IsKos D.g D.t D.φ
  ch : ∀ J, (D.ε J).IsChainEndomorphism
  lin : ∀ J, (D.ε J).Lin D.ϖ
  ek : ∀ J a i v, D.ε J i (D.t a • v) = D.t a • D.ε (insert a J) i v

namespace BlockDescentData
variable (D : BlockDescentData A r) (h : D.Ok)

abbrev C : Cx A := cone D.i
abbrev T : Cx A := kos D.E D.g D.t
def zF : End D.C := coneMap D.zB D.zW h.hzi
def zA (j : ℕ) : AdditiveChainMapModIdeal D.C D.C (Ideal.span {D.ϖ} ^ j) (Ideal.span {D.ϖ} ^ j) := AdditiveChainMapModIdeal.ofHom (D.zF h) _
def εA (j : ℕ) : AdditiveChainMapModIdeal D.T D.T (Ideal.span {D.ϖ} ^ j) (Ideal.span {D.ϖ} ^ j) := koszulTensorEnd D.ε h.ch D.ϖ h.lin h.ek j
def ΘF : D.C ⟶ D.T := pr D.i ≫ Ψ D.φ h.kos
def ΘA (j : ℕ) : AdditiveChainMapModIdeal D.C D.T (Ideal.span {D.ϖ} ^ j) (Ideal.span {D.ϖ} ^ j) := AdditiveChainMapModIdeal.ofHom (D.ΘF h) _
def ιA (j : ℕ) : AdditiveChainMapModIdeal D.W D.C (Ideal.span {D.ϖ} ^ j) (Ideal.span {D.ϖ} ^ j) := AdditiveChainMapModIdeal.ofHom (ι D.i) _

abbrev Cut : Prop := ArtinAllFields.EF.BlockStep₂.BoundarySequence.Cut ⟨D.E, D.B, D.W, D.X, D.i, D.p⟩ (Ideal.span {D.ϖ}) D.g D.zB D.zX D.φ D.ε

theorem zA_eH_eq_Hr (j : ℕ) (n : ℤ) : (D.zA h j).eH n = CohomologyRingHom (M := D.C) (Ideal.span {D.ϖ} ^ j) n (D.zF h) := rfl

theorem operator_kills_included_class (split : IsSplit D.i D.p) (cut : D.Cut) {k : ℤ} (w : D.W.X (k + 1)) (hw : w ∈ cyc D.W (Ideal.span {D.ϖ} ^ 1) (k + 1)) :
    (D.zA h 1).eH (k + 1) ((D.ιA 1).H (k + 1) (cls w hw)) = 0 := by
  have kill : ∀ n, ∀ w ∈ cyc D.W (Ideal.span {D.ϖ} ^ 1) n, (D.zX.f n).hom ((D.p.f n).hom w) ∈ boundary₂ D.X (Ideal.span {D.ϖ} ^ 1) n := by
    rw [pow_one]; exact cut.kill
  show (D.zA h 1).H (k + 1) ((D.ιA 1).H (k + 1) (cls w hw)) = 0
  rw [AdditiveChainMapModIdeal.H_cls, AdditiveChainMapModIdeal.H_cls, cls_eq_zero]
  have := kill_cone D.i D.p split D.zW D.zX h.hzp kill w hw
  show ((fun m => (D.zB.f m.1).hom ((0 : ShiftedTerm D.B (k + 1)) m), (D.zW.f (k + 1)).hom w) : ConeTerm₂ D.B D.W (k + 1)) ∈ _
  have e : (fun m => (D.zB.f m.1).hom ((0 : ShiftedTerm D.B (k + 1)) m)) = (0 : ShiftedTerm D.B (k + 1)) := funext fun m => map_zero _
  rw [e]; exact this

theorem SΘ {k : ℤ} (w : D.W.X (k + 1)) (hw : w ∈ cyc D.W (Ideal.span {D.ϖ} ^ 1) (k + 1)) :
    (D.ΘA h 1).H (k + 1) ((D.ιA 1).H (k + 1) (cls w hw)) = 0 := by
  rw [AdditiveChainMapModIdeal.H_cls, AdditiveChainMapModIdeal.H_cls, cls_eq_zero]
  convert Submodule.zero_mem _ using 1
  funext J m
  show D.φ J (k + 1 + 1) m.1 0 = 0
  exact map_zero _

theorem exists_cycle_of_boundary_component {k : ℤ} (c : ConeTerm₂ D.B D.W (k + 1)) (hc : c ∈ cyc D.C (Ideal.span {D.ϖ} ^ 1) (k + 1))
    (hb : c.1 ⟨k + 1 + 1, rfl⟩ ∈ boundary₂ D.B (Ideal.span {D.ϖ} ^ 1) (k + 1 + 1)) :
    ∃ w, ∃ hw : w ∈ cyc D.W (Ideal.span {D.ϖ} ^ 1) (k + 1), cls (M := D.C) c hc = (D.ιA 1).H (k + 1) (cls w hw) := by
  obtain ⟨w, hw, hb'⟩ := cone_to_W D.i c hc hb
  exact ⟨w, hw, (cls_eq _ _).2 hb'⟩
end BlockDescentData

namespace BlockDescentData
variable (D : BlockDescentData A r) (h : D.Ok)

theorem cut_span_pow_one (cut : D.Cut) : ArtinAllFields.EF.BlockStep₂.BoundarySequence.Cut ⟨D.E, D.B, D.W, D.X, D.i, D.p⟩ (Ideal.span {D.ϖ} ^ 1) D.g D.zB D.zX D.φ D.ε := by
  rw [pow_one]; exact cut

theorem nil_z (split : IsSplit D.i D.p) (cut : D.Cut) (n : ℤ) : Nil ((D.zA h 1).eH n) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by ring⟩
  intro x
  obtain ⟨c, hc, rfl⟩ := cls_surj x
  obtain ⟨K, hK⟩ := (D.cut_span_pow_one cut).nil (k + 1 + 1) _ (fst_mem_dead_of_mem_cycles_cone D.i D.p c hc)
  have hP : Comp (D.zF h * (D.zF h - 1) ^ K) (D.zB * (D.zB - 1) ^ K) (D.zW * (D.zW - 1) ^ K) :=
    (Comp.map _ _ _).mul (((Comp.map _ _ _).sub Comp.one).pow K)
  have hPc := AdditiveChainMapModIdeal.cyc (AdditiveChainMapModIdeal.ofHom (D.zF h * (D.zF h - 1) ^ K) (Ideal.span {D.ϖ} ^ 1)) hc
  obtain ⟨w, hw, e⟩ := D.exists_cycle_of_boundary_component (((D.zF h * (D.zF h - 1) ^ K).f (k + 1)).hom c) hPc
    ((congrArg (· ∈ boundary₂ D.B (Ideal.span {D.ϖ} ^ 1) (k + 1 + 1)) (Comp.fst hP (k + 1) c)).mpr hK)
  apply nil_of_kill (a := 2) (b := K)
  have e2 : ((D.zA h 1).eH (k + 1)) ^ 2 * ((D.zA h 1).eH (k + 1) - 1) ^ K =
      CohomologyRingHom (M := D.C) _ _ (D.zF h) * CohomologyRingHom (M := D.C) _ _ (D.zF h * (D.zF h - 1) ^ K) := by
    rw [zA_eH_eq_Hr, ← map_mul, map_mul, map_mul, map_pow, map_sub, map_one, pow_two, mul_assoc]
  rw [e2, end_mul_apply, Hr_apply_class, e, ← zA_eH_eq_Hr]
  exact D.operator_kills_included_class h split cut w hw

theorem idem_ε (cut : D.Cut) (n : ℤ) (x : H D.T (Ideal.span {D.ϖ} ^ 1) n) : ((D.εA h 1).eH n * ((D.εA h 1).eH n - 1)) x = 0 := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by ring⟩
  obtain ⟨v, hv, rfl⟩ := cls_surj x
  rw [end_mul_apply, end_sub_apply, end_one_apply, map_sub]
  show (D.εA h 1).H _ ((D.εA h 1).H _ (cls v hv)) - (D.εA h 1).H _ (cls v hv) = 0
  rw [AdditiveChainMapModIdeal.H_cls, AdditiveChainMapModIdeal.H_cls, ← cls_sub]
  refine (cls_eq_zero _).2 ((mem_boundaries_koszul_iff _ h.small _).2 ?_)
  intro J m hm
  exact (D.cut_span_pow_one cut).idem J m _ ((kos_cyc _ h.small v).1 hv J m hm)

theorem nil_ε (cut : D.Cut) (n : ℤ) : Nil ((D.εA h 1).eH n) := fun x => isKilledByPower_of_apply_eq_zero (D.idem_ε h cut n x)

theorem inj (split : IsSplit D.i D.p) (cut : D.Cut) (n : ℤ) : Inj ((D.zA h 1).eH n) ((D.εA h 1).eH n) ((D.ΘA h 1).H n) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by ring⟩
  intro x h1 h0
  obtain ⟨c, hc, rfl⟩ := cls_surj x
  have hz : (D.zA h 1).eH (k + 1) (cls c hc) = 0 := by
    obtain ⟨K, hK⟩ := h1
    have hQ : Comp ((D.zF h - 1) ^ K) ((D.zB - 1) ^ K) ((D.zW - 1) ^ K) := ((Comp.map _ _ _).sub Comp.one).pow K
    have e1 : ((D.zA h 1).eH (k + 1) - 1) ^ K = CohomologyRingHom (M := D.C) _ _ ((D.zF h - 1) ^ K) := by
      rw [zA_eH_eq_Hr, map_pow, map_sub, map_one]
    rw [e1, Hr_apply_class] at hK
    have hbK := (congrArg (· ∈ boundary₂ D.B (Ideal.span {D.ϖ} ^ 1) (k + 1 + 1)) (Comp.fst hQ (k + 1) c)).mp
      (fst_mem_boundaries_of_mem_boundaries_cone D.i _ ((cls_eq_zero _).1 hK))
    have hε := N0_idem (D.idem_ε h cut (k + 1)) h0
    change (D.εA h 1).H _ ((D.ΘA h 1).H _ (cls c hc)) = 0 at hε
    rw [AdditiveChainMapModIdeal.H_cls, AdditiveChainMapModIdeal.H_cls] at hε
    have hε := (mem_boundaries_koszul_iff _ h.small _).1 ((cls_eq_zero _).1 hε)
    have hbb := (D.cut_span_pow_one cut).inj (k + 1 + 1) (c.1 ⟨k + 1 + 1, rfl⟩) (fst_mem_dead_of_mem_cycles_cone D.i D.p c hc) ⟨K, hbK⟩
      (fun J => hε J _ (by ring))
    obtain ⟨w, hw, e⟩ := D.exists_cycle_of_boundary_component c hc hbb
    rw [e]; exact D.operator_kills_included_class h split cut w hw
  exact unique (isKilledByPower_of_apply_eq_zero hz) h1

theorem surj (split : IsSplit D.i D.p) (cut : D.Cut) (n : ℤ) : Surj ((D.zA h 1).eH n) ((D.εA h 1).eH n) ((D.ΘA h 1).H n) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by ring⟩
  intro y
  obtain ⟨v, hv, rfl⟩ := cls_surj y
  have hvc := (kos_cyc _ h.small v).1 hv
  obtain ⟨yb, hyd, ⟨K, hK⟩, hyv⟩ := (D.cut_span_pow_one cut).surj (k + 1 + 1)
    (fun J => ⟨v J ⟨k + 1 + 1 + (D.g + J.card), by ring⟩, hvc J _ _⟩)
  obtain ⟨w₀, hw₀⟩ := (mem_boundaries_iff_exists_sub_differential D.W _ (k := k + 1) rfl _).1 hyd.2
  let c : D.C.X (k + 1) := ((sx yb, -w₀) : ConeTerm₂ D.B D.W (k + 1))
  have hc : c ∈ cyc D.C (Ideal.span {D.ϖ} ^ 1) (k + 1) := by
    refine (cone_cyc D.ϖ 1 D.i (c : ConeTerm₂ D.B D.W (k + 1))).2 ⟨hyd.1, ?_⟩
    show (D.W.d (k + 1) (k + 1 + 1)).hom (-w₀) + (D.i.f (k + 1 + 1)).hom yb ∈ _
    rw [map_neg, neg_add_eq_sub]; exact hw₀
  have hQ : Comp ((D.zF h - 1) ^ K) ((D.zB - 1) ^ K) ((D.zW - 1) ^ K) := ((Comp.map _ _ _).sub Comp.one).pow K
  have hQc := AdditiveChainMapModIdeal.cyc (AdditiveChainMapModIdeal.ofHom ((D.zF h - 1) ^ K) (Ideal.span {D.ϖ} ^ 1)) hc
  obtain ⟨w, hw, e⟩ := D.exists_cycle_of_boundary_component ((((D.zF h - 1) ^ K).f (k + 1)).hom c) hQc
    ((congrArg (· ∈ boundary₂ D.B (Ideal.span {D.ϖ} ^ 1) (k + 1 + 1)) (Comp.fst hQ (k + 1) c)).mpr hK)
  have hs : (((D.zA h 1).eH (k + 1) - 1) ^ K) (cls c hc) = (D.ιA 1).H (k + 1) (cls w hw) := by
    rw [zA_eH_eq_Hr, ← map_one (CohomologyRingHom (M := D.C) (Ideal.span {D.ϖ} ^ 1) (k + 1)), ← map_sub, ← map_pow]
    exact (Hr_apply_class _ _ _ hc).trans e
  refine ⟨cls c hc - ((-1 : ℤ) ^ K) • (((D.zA h 1).eH (k + 1) - 1) ^ K) (cls c hc), ⟨K, ?_⟩, ⟨1, ?_⟩⟩
  · rw [map_sub, map_zsmul, hs, sub_one_pow_of_kill (D.operator_kills_included_class h split cut w hw), smul_smul, ← mul_pow, neg_one_mul, neg_neg,
      one_pow, one_smul, sub_self]
  · have hΘ : (D.ΘA h 1).H (k + 1) (cls c hc - ((-1 : ℤ) ^ K) • (((D.zA h 1).eH (k + 1) - 1) ^ K) (cls c hc)) =
        (D.ΘA h 1).H (k + 1) (cls c hc) := by
      rw [map_sub, map_zsmul, hs, D.SΘ h w hw, smul_zero, sub_zero]
    rw [(pow_one _ : (D.εA h 1).eH (k + 1) ^ 1 = _), hΘ]
    show (D.εA h 1).H _ ((D.ΘA h 1).H _ (cls c hc) - cls v hv) = 0
    rw [AdditiveChainMapModIdeal.H_cls, ← cls_sub, AdditiveChainMapModIdeal.H_cls]
    refine (cls_eq_zero _).2 ((mem_boundaries_koszul_iff _ h.small _).2 ?_)
    intro J m hm
    obtain rfl : m = k + 1 + 1 + (D.g + J.card) := hm.trans (by ring)
    exact hyv J

theorem good_basic (split : IsSplit D.i D.p) (cut : D.Cut) (n : ℤ) : Good (D.zA h 1) (D.εA h 1) (D.ΘA h 1) n :=
  ⟨D.nil_z h split cut n, D.nil_ε h cut n, D.surj h split cut n, D.inj h split cut n⟩
end BlockDescentData

end ArtinAllFieldsProofs.KoszulConeDescent
