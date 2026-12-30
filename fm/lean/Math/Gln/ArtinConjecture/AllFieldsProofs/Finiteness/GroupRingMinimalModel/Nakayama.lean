import Gln.ArtinConjecture.AllFieldsProofs.PatchedComplexes.ChartFiniteness.BlockDefs
set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
open scoped Classical

namespace ArtinAllFieldsProofs.GroupRingMinimalModel
open IsLocalRing

set_option linter.unusedSectionVars false
variable {A : Type} [CommRing A] {M : Type} [AddCommGroup M] [Module A M] {P : Type} [Group P]

def augmentationSubmodule (ρ : P → M →ₗ[A] M) (X : Submodule A M) : Submodule A M := ⨆ q, X.map (ρ q - LinearMap.id)

def radicalSubmodule [IsLocalRing A] (ρ : P → M →ₗ[A] M) (X : Submodule A M) : Submodule A M :=
  maximalIdeal A • X ⊔ augmentationSubmodule ρ X

def IsRAct (ρ : P → M →ₗ[A] M) : Prop := ρ 1 = LinearMap.id ∧ ∀ q q', ρ (q * q') = ρ q' ∘ₗ ρ q

def Stab (ρ : P → M →ₗ[A] M) (X : Submodule A M) : Prop := ∀ q, X.map (ρ q) ≤ X


theorem radicalSubmodule_mono [IsLocalRing A] (ρ : P → M →ₗ[A] M) {X Y : Submodule A M} (h : X ≤ Y) : radicalSubmodule ρ X ≤ radicalSubmodule ρ Y :=
  sup_le_sup (Submodule.smul_mono le_rfl h) (iSup_mono fun _ => Submodule.map_mono h)

theorem augmentationSubmodule_mono (ρ : P → M →ₗ[A] M) {X Y : Submodule A M} (h : X ≤ Y) : augmentationSubmodule ρ X ≤ augmentationSubmodule ρ Y :=
  iSup_mono fun _ => Submodule.map_mono h

theorem augmentationSubmodule_le_of_stable {ρ : P → M →ₗ[A] M} {X : Submodule A M} (h : Stab ρ X) : augmentationSubmodule ρ X ≤ X := by
  refine iSup_le fun q => ?_
  rintro _ ⟨y, hy, rfl⟩
  simp only [LinearMap.sub_apply, LinearMap.id_apply]
  exact X.sub_mem (h q ⟨y, hy, rfl⟩) hy

theorem stab_smul {ρ : P → M →ₗ[A] M} {X : Submodule A M} (h : Stab ρ X) (I : Ideal A) : Stab ρ (I • X) := by
  intro q
  rw [Submodule.map_smul'']
  exact Submodule.smul_mono le_rfl (h q)

theorem augmentationSubmodule_smul_le {ρ : P → M →ₗ[A] M} {X : Submodule A M} (h : Stab ρ X) (I : Ideal A) : augmentationSubmodule ρ (I • X) ≤ I • X := by
  refine iSup_le fun q => ?_
  rw [Submodule.map_smul'']
  exact Submodule.smul_mono le_rfl (le_trans (le_iSup (fun q => X.map (ρ q - LinearMap.id)) q) (augmentationSubmodule_le_of_stable h))

theorem stable_augmentationSubmodule {ρ : P → M →ₗ[A] M} {X : Submodule A M} (h : Stab ρ X) : Stab ρ (augmentationSubmodule ρ X) := by
  intro q
  rintro _ ⟨w, hw, rfl⟩
  have hwX : w ∈ X := augmentationSubmodule_le_of_stable h hw
  have e : ρ q w = (ρ q - LinearMap.id : M →ₗ[A] M) w + w := by simp
  rw [e]
  exact Submodule.add_mem _ (le_iSup (fun q => X.map (ρ q - LinearMap.id)) q ⟨w, hwX, rfl⟩) hw

theorem stable_radicalSubmodule [IsLocalRing A] {ρ : P → M →ₗ[A] M} {X : Submodule A M} (h : Stab ρ X) : Stab ρ (radicalSubmodule ρ X) := by
  intro q
  rw [radicalSubmodule, Submodule.map_sup]
  exact sup_le_sup (stab_smul h _ q) (stable_augmentationSubmodule h q)

theorem radicalSubmodule_le_of_stable [IsLocalRing A] {ρ : P → M →ₗ[A] M} {X : Submodule A M} (h : Stab ρ X) : radicalSubmodule ρ X ≤ X :=
  sup_le (Submodule.smul_le_right) (augmentationSubmodule_le_of_stable h)

theorem map_radicalSubmodule_le [IsLocalRing A] {N : Type} [AddCommGroup N] [Module A N] (ρ : P → M →ₗ[A] M) (σ : P → N →ₗ[A] N)
    (f : M →ₗ[A] N) (hf : ∀ q, f ∘ₗ ρ q = σ q ∘ₗ f) (X : Submodule A M) : (radicalSubmodule ρ X).map f ≤ radicalSubmodule σ (X.map f) := by
  rw [radicalSubmodule, radicalSubmodule, Submodule.map_sup, Submodule.map_smul'']
  refine sup_le_sup le_rfl ?_
  rw [augmentationSubmodule, Submodule.map_iSup]
  refine iSup_mono fun q => ?_
  rw [← Submodule.map_comp, ← Submodule.map_comp]
  apply le_of_eq
  congr 1
  ext y
  simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply, map_sub]
  rw [← LinearMap.comp_apply f (ρ q), hf q, LinearMap.comp_apply]

section grp

def tf {R : Type} [Ring R] (g : P) (w : P → R) : P → R := fun x => w (x * g) - w x

def tl {R : Type} [Ring R] : List P → (P → R) → (P → R)
  | [], w => w
  | g :: l, w => tf g (tl l w)

theorem cast_iteratedDifference (p : ℕ) (l : List P) (w : P → ℤ) :
    (fun x => ((tl l w x : ℤ) : ZMod p)) = tl l (fun x => (w x : ZMod p)) := by
  induction l with
  | nil => rfl
  | cons g l ih =>
    funext x
    simp only [tl, tf, Int.cast_sub]
    rw [← ih]

def trL {p : ℕ} (g : P) : (P → ZMod p) →ₗ[ZMod p] (P → ZMod p) := LinearMap.funLeft (ZMod p) (ZMod p) (· * g)

theorem translate_sub_eq_difference {p : ℕ} (g : P) (w : P → ZMod p) : trL g w - w = tf g w := rfl

def RegularSocleFiltration (P : Type) [Group P] (p : ℕ) : ℕ → Submodule (ZMod p) (P → ZMod p)
  | 0 => ⊥
  | k + 1 => ⨅ g : P, (RegularSocleFiltration P p k).comap (trL g - LinearMap.id)

theorem mem_differenceFiltration_succ₂ {p : ℕ} {k : ℕ} {w : P → ZMod p} : w ∈ RegularSocleFiltration P p (k + 1) ↔ ∀ g, tf g w ∈ RegularSocleFiltration P p k := by
  simp only [RegularSocleFiltration, Submodule.mem_iInf, Submodule.mem_comap, LinearMap.sub_apply, LinearMap.id_apply, translate_sub_eq_difference]

theorem Wc_le_succ {p : ℕ} (k : ℕ) : RegularSocleFiltration P p k ≤ RegularSocleFiltration P p (k + 1) := by
  induction k with
  | zero => exact bot_le
  | succ k ih =>
    intro w hw
    rw [mem_differenceFiltration_succ₂] at hw ⊢
    exact fun g => ih (hw g)

theorem Wc_le_comap_trL {p : ℕ} (k : ℕ) (g : P) : RegularSocleFiltration P p k ≤ (RegularSocleFiltration P p k).comap (trL g) := by
  cases k with
  | zero =>
    intro w hw
    have hw0 : w = 0 := by simpa [RegularSocleFiltration] using hw
    simp [hw0, RegularSocleFiltration]
  | succ k =>
    intro w hw
    rw [Submodule.mem_comap, mem_differenceFiltration_succ₂]
    rw [mem_differenceFiltration_succ₂] at hw
    intro h
    have e : tf h (trL g w) = tf (h * g) w - tf g w := by
      funext x; simp [tf, trL, mul_assoc]
    rw [e]
    exact Submodule.sub_mem _ (hw _) (hw _)

variable {p : ℕ} [hpp : Fact p.Prime]

theorem exists_new [Finite P] (pg : IsPGroup p P) (k : ℕ) (hk : RegularSocleFiltration P p k ≠ ⊤) :
    ∃ w ∈ RegularSocleFiltration P p (k + 1), w ∉ RegularSocleFiltration P p k := by
  have : NeZero p := ⟨hpp.out.ne_zero⟩
  set W := RegularSocleFiltration P p k
  let act : MulAction P ((P → ZMod p) ⧸ W) :=
    { smul := fun g => W.mapQ W (trL g) (Wc_le_comap_trL k g)
      one_smul := fun b => by
        induction b using Submodule.Quotient.induction_on with | H w => ?_
        show W.mapQ W (trL 1) _ (Submodule.Quotient.mk w) = _
        rw [Submodule.mapQ_apply]
        congr 1
        funext x
        simp [trL]
      mul_smul := fun g h b => by
        induction b using Submodule.Quotient.induction_on with | H w => ?_
        show W.mapQ W (trL (g * h)) _ (Submodule.Quotient.mk w) =
          W.mapQ W (trL g) _ (W.mapQ W (trL h) _ (Submodule.Quotient.mk w))
        simp only [Submodule.mapQ_apply]
        congr 1
        funext x
        simp [trL, mul_assoc] }
  have hsmul : ∀ g (w : P → ZMod p), g • (Submodule.Quotient.mk w : (P → ZMod p) ⧸ W) =
      Submodule.Quotient.mk (trL g w) := fun g w => rfl
  have : Nontrivial ((P → ZMod p) ⧸ W) := Submodule.Quotient.nontrivial_iff.2 hk
  have := Fintype.ofFinite P
  have := Fintype.ofFinite ((P → ZMod p) ⧸ W)
  have hcard : p ∣ Nat.card ((P → ZMod p) ⧸ W) := by
    rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := ZMod p), ZMod.card]
    exact dvd_pow_self p (Module.finrank_pos).ne'
  have h0 : (0 : (P → ZMod p) ⧸ W) ∈ MulAction.fixedPoints P ((P → ZMod p) ⧸ W) := by
    intro g
    show W.mapQ W (trL g) _ 0 = 0
    exact map_zero _
  obtain ⟨b, hb, hne⟩ := pg.exists_fixed_point_of_prime_dvd_card_of_fixed_point _ hcard h0
  induction b using Submodule.Quotient.induction_on with | H w => ?_
  refine ⟨w, ?_, fun hw => hne ((Submodule.Quotient.mk_eq_zero W).2 hw).symm⟩
  rw [mem_differenceFiltration_succ₂]
  intro g
  have := hb g
  rw [hsmul, Submodule.Quotient.eq] at this
  exact this

theorem Wc_eq_top_of_isPGroup [Finite P] (pg : IsPGroup p P) :
    RegularSocleFiltration P p (Module.finrank (ZMod p) (P → ZMod p) + 1) = ⊤ := by
  have : NeZero p := ⟨hpp.out.ne_zero⟩
  have key : ∀ k, RegularSocleFiltration P p k = ⊤ ∨ k ≤ Module.finrank (ZMod p) (RegularSocleFiltration P p k) := by
    intro k
    induction k with
    | zero => right; simp
    | succ k ih =>
      by_cases hk : RegularSocleFiltration P p k = ⊤
      · left
        exact eq_top_iff.2 (hk ▸ Wc_le_succ k)
      · right
        obtain ⟨w, hw1, hw0⟩ := exists_new pg k hk
        have hlt : RegularSocleFiltration P p k < RegularSocleFiltration P p (k + 1) := lt_of_le_of_ne (Wc_le_succ k) (fun e => hw0 (e ▸ hw1))
        have := Submodule.finrank_lt_finrank_of_lt hlt
        rcases ih with h | h
        · exact absurd h hk
        · omega
  rcases key (Module.finrank (ZMod p) (P → ZMod p) + 1) with h | h
  · exact h
  · have := Submodule.finrank_le (RegularSocleFiltration P p (Module.finrank (ZMod p) (P → ZMod p) + 1))
    omega

theorem iteratedDifference_mem_differenceFiltration (l : List P) : ∀ (k : ℕ) (w : P → ZMod p), w ∈ RegularSocleFiltration P p (k + l.length) → tl l w ∈ RegularSocleFiltration P p k := by
  induction l with
  | nil => intro k w hw; simpa [tl] using hw
  | cons g l ih =>
    intro k w hw
    have h1 : tl l w ∈ RegularSocleFiltration P p (k + 1) := ih (k + 1) w (by simpa [Nat.add_assoc, Nat.add_comm 1] using hw)
    exact mem_differenceFiltration_succ₂.1 h1 g

theorem prime_dvd_iteratedDifference [Finite P] (pg : IsPGroup p P) (l : List P) (hl : l.length = Module.finrank (ZMod p) (P → ZMod p) + 1)
    (w : P → ℤ) (x : P) : (p : ℤ) ∣ tl l w x := by
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  have hm : tl l (fun x => (w x : ZMod p)) ∈ RegularSocleFiltration P p 0 :=
    iteratedDifference_mem_differenceFiltration l 0 _ (by rw [zero_add, hl, Wc_eq_top_of_isPGroup pg]; exact Submodule.mem_top)
  have : tl l (fun x => (w x : ZMod p)) = 0 := by simpa [RegularSocleFiltration] using hm
  have e := congrFun (cast_iteratedDifference p l w) x
  rw [e, this]; rfl

end grp

section transfer
variable {p : ℕ} [hpp : Fact p.Prime]

def evF [Fintype P] (ρ : P → M →ₗ[A] M) (t : M) (w : P → ℤ) : M := ∑ x, w x • ρ x t

theorem evalGroupFunction_difference [Fintype P] {ρ : P → M →ₗ[A] M} (hρ : IsRAct ρ) (t : M) (g : P) (w : P → ℤ) :
    evF ρ t (tf g w) = (ρ g⁻¹ - LinearMap.id : M →ₗ[A] M) (evF ρ t w) := by
  have h1 : ∑ x, w (x * g) • ρ x t = ρ g⁻¹ (∑ x, w x • ρ x t) := by
    rw [map_sum]
    apply Fintype.sum_equiv (Equiv.mulRight g)
    intro x
    simp only [Equiv.coe_mulRight, map_zsmul]
    rw [← LinearMap.comp_apply (ρ g⁻¹), ← hρ.2, mul_inv_cancel_right]
  simp only [evF, tf, sub_smul, Finset.sum_sub_distrib, LinearMap.sub_apply, LinearMap.id_apply, h1]

def dl : P → ℤ := fun x => if x = 1 then 1 else 0

theorem evalGroupFunction_delta [Fintype P] {ρ : P → M →ₗ[A] M} (hρ : IsRAct ρ) (t : M) : evF ρ t dl = t := by
  simp [evF, dl, hρ.1]

theorem iterate_augmentationSubmodule_le_span [Fintype P] {ρ : P → M →ₗ[A] M} (hρ : IsRAct ρ) (X : Submodule A M) (k : ℕ) :
    (augmentationSubmodule ρ)^[k] X ≤ Submodule.span A {y | ∃ t ∈ X, ∃ l : List P, l.length = k ∧ y = evF ρ t (tl l dl)} := by
  induction k with
  | zero =>
    intro t ht
    exact Submodule.subset_span ⟨t, ht, [], rfl, (evalGroupFunction_delta hρ t).symm⟩
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    refine (augmentationSubmodule_mono ρ ih).trans (iSup_le fun q => ?_)
    rw [Submodule.map_span]
    refine Submodule.span_mono ?_
    rintro _ ⟨_, ⟨t, ht, l, hl, rfl⟩, rfl⟩
    refine ⟨t, ht, q⁻¹ :: l, by simp [hl], ?_⟩
    rw [show tl (q⁻¹ :: l) dl = tf q⁻¹ (tl l dl) from rfl, evalGroupFunction_difference hρ, inv_inv]

theorem iterate_augmentationSubmodule_le_prime_smul [Finite P] (pg : IsPGroup p P) {ρ : P → M →ₗ[A] M} (hρ : IsRAct ρ) (X : Submodule A M)
    (hX : Stab ρ X) : (augmentationSubmodule ρ)^[Module.finrank (ZMod p) (P → ZMod p) + 1] X ≤ Ideal.span {(p : A)} • X := by
  have := Fintype.ofFinite P
  refine (iterate_augmentationSubmodule_le_span hρ X _).trans (Submodule.span_le.2 ?_)
  rintro _ ⟨t, ht, l, hl, rfl⟩
  simp only [SetLike.mem_coe, evF]
  refine Submodule.sum_mem _ fun x _ => ?_
  obtain ⟨m, hm⟩ := prime_dvd_iteratedDifference pg l hl dl x
  rw [hm, ← Int.cast_smul_eq_zsmul A, Int.cast_mul, Int.cast_natCast, mul_smul]
  exact Submodule.smul_mem_smul (Ideal.mem_span_singleton_self _) (X.smul_mem _ (hX x ⟨t, ht, rfl⟩))

end transfer

theorem iterate_radicalSubmodule_le [IsLocalRing A] {ρ : P → M →ₗ[A] M} {X : Submodule A M} (hX : Stab ρ X) (k : ℕ) :
    (radicalSubmodule ρ)^[k] X ≤ maximalIdeal A • X ⊔ (augmentationSubmodule ρ)^[k] X := by
  induction k with
  | zero => exact le_sup_right
  | succ k ih =>
    have hstab : ∀ j, Stab ρ ((augmentationSubmodule ρ)^[j] X) := by
      intro j; induction j with
      | zero => exact hX
      | succ j ihj => rw [Function.iterate_succ_apply']; exact stable_augmentationSubmodule ihj
    have hle : ∀ j, (augmentationSubmodule ρ)^[j] X ≤ X := by
      intro j; induction j with
      | zero => exact le_rfl
      | succ j ihj => rw [Function.iterate_succ_apply']; exact (augmentationSubmodule_le_of_stable (hstab j)).trans ihj
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    refine (radicalSubmodule_mono ρ ih).trans (sup_le ?_ ?_)
    · exact le_sup_of_le_left (Submodule.smul_mono le_rfl (sup_le Submodule.smul_le_right (hle k)))
    · rw [augmentationSubmodule]
      refine iSup_le fun q => ?_
      rw [Submodule.map_sup]
      refine sup_le ?_ (le_sup_of_le_right (le_iSup (fun q => ((augmentationSubmodule ρ)^[k] X).map (ρ q - LinearMap.id)) q))
      exact le_sup_of_le_left ((le_iSup (fun q => (maximalIdeal A • X).map (ρ q - LinearMap.id)) q).trans
        (augmentationSubmodule_smul_le hX _))

theorem exists_iterate_radicalSubmodule_eq_bot [IsLocalRing A] [IsArtinianRing A] {p : ℕ} [Fact p.Prime] (hp : IsNilpotent (p : A)) [Finite P]
    (pg : IsPGroup p P) (ρ : P → M →ₗ[A] M) (hρ : IsRAct ρ) :
    ∃ n : ℕ, ∀ X : Submodule A M, Stab ρ X → (radicalSubmodule ρ)^[n] X = ⊥ := by
  set c := Module.finrank (ZMod p) (P → ZMod p) + 1
  obtain ⟨a, ha⟩ : IsNilpotent (maximalIdeal A) := by
    have := IsArtinianRing.isNilpotent_jacobson_bot (R := A)
    rwa [IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top] at this
  have hpm : Ideal.span {(p : A)} ≤ maximalIdeal A := by
    rw [Ideal.span_le, Set.singleton_subset_iff]
    exact IsLocalRing.mem_maximalIdeal _ |>.2 fun hu => by
      obtain ⟨k, hk⟩ := hp
      exact not_isUnit_zero (hk ▸ hu.pow k)
  have step : ∀ X : Submodule A M, Stab ρ X → (radicalSubmodule ρ)^[c] X ≤ maximalIdeal A • X := fun X hX =>
    (iterate_radicalSubmodule_le hX c).trans (sup_le le_rfl ((iterate_augmentationSubmodule_le_prime_smul pg hρ X hX).trans (Submodule.smul_mono hpm le_rfl)))
  have mono : Monotone (radicalSubmodule ρ) := fun X Y h => radicalSubmodule_mono ρ h
  have iter : ∀ k (X : Submodule A M), Stab ρ X → (radicalSubmodule ρ)^[c * k] X ≤ maximalIdeal A ^ k • X := by
    intro k
    induction k with
    | zero => intro X _; simp
    | succ k ih =>
      intro X hX
      rw [show c * (k + 1) = c + c * k by ring, Function.iterate_add_apply]
      refine (mono.iterate c (ih X hX)).trans ?_
      refine (step _ (stab_smul hX _)).trans ?_
      rw [← Submodule.mul_smul, ← pow_succ']
  refine ⟨c * a, fun X hX => eq_bot_iff.2 ((iter a X hX).trans ?_)⟩
  rw [ha, Submodule.zero_eq_bot, Submodule.bot_smul]

theorem eq_bot_of_le_radicalSubmodule [IsLocalRing A] [IsArtinianRing A] {p : ℕ} [Fact p.Prime] (hp : IsNilpotent (p : A)) [Finite P]
    (pg : IsPGroup p P) (ρ : P → M →ₗ[A] M) (hρ : IsRAct ρ) {K : Submodule A M} (hK : Stab ρ K) (le : K ≤ radicalSubmodule ρ K) :
    K = ⊥ := by
  obtain ⟨n, hn⟩ := exists_iterate_radicalSubmodule_eq_bot hp pg ρ hρ
  have mono : Monotone (radicalSubmodule ρ) := fun X Y h => radicalSubmodule_mono ρ h
  have : ∀ k, K ≤ (radicalSubmodule ρ)^[k] K := by
    intro k
    induction k with
    | zero => exact le_rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply]
      exact ih.trans (mono.iterate k le)
  exact eq_bot_iff.2 ((this n).trans (hn K hK).le)

theorem eq_top_of_le_sup [IsLocalRing A] [IsArtinianRing A] {p : ℕ} [Fact p.Prime] (hp : IsNilpotent (p : A)) [Finite P]
    (pg : IsPGroup p P) (ρ : P → M →ₗ[A] M) (hρ : IsRAct ρ) {S : Submodule A M} (hS : Stab ρ S)
    (le : ⊤ ≤ S ⊔ radicalSubmodule ρ ⊤) : S = ⊤ := by
  obtain ⟨n, hn⟩ := exists_iterate_radicalSubmodule_eq_bot hp pg ρ hρ
  have mono : Monotone (radicalSubmodule ρ) := fun X Y h => radicalSubmodule_mono ρ h
  have one : ∀ X : Submodule A M, radicalSubmodule ρ (S ⊔ X) ≤ S ⊔ radicalSubmodule ρ X := by
    intro X
    rw [radicalSubmodule, radicalSubmodule, Submodule.smul_sup, augmentationSubmodule]
    refine sup_le (sup_le (le_sup_of_le_left Submodule.smul_le_right) (le_sup_of_le_right le_sup_left)) ?_
    refine iSup_le fun q => ?_
    rw [Submodule.map_sup]
    refine sup_le (le_sup_of_le_left ((le_iSup (fun q => S.map (ρ q - LinearMap.id)) q).trans
      (augmentationSubmodule_le_of_stable hS))) (le_sup_of_le_right (le_sup_of_le_right
      (le_iSup (fun q => X.map (ρ q - LinearMap.id)) q)))
  have iter : ∀ k (X : Submodule A M), (radicalSubmodule ρ)^[k] (S ⊔ X) ≤ S ⊔ (radicalSubmodule ρ)^[k] X := by
    intro k
    induction k with
    | zero => intro X; exact le_rfl
    | succ k ih =>
      intro X
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
      exact (mono.iterate k (one X)).trans (ih _)
  have main : ∀ k, ⊤ ≤ S ⊔ (radicalSubmodule ρ)^[k] ⊤ := by
    intro k
    induction k with
    | zero => exact le_sup_right
    | succ k ih =>
      rw [Function.iterate_succ_apply]
      calc ⊤ ≤ S ⊔ (radicalSubmodule ρ)^[k] ⊤ := ih
        _ ≤ S ⊔ (radicalSubmodule ρ)^[k] (S ⊔ radicalSubmodule ρ ⊤) := sup_le_sup le_rfl (mono.iterate k le)
        _ ≤ S ⊔ (S ⊔ (radicalSubmodule ρ)^[k] (radicalSubmodule ρ ⊤)) := sup_le_sup le_rfl (iter k _)
        _ = S ⊔ (radicalSubmodule ρ)^[k] (radicalSubmodule ρ ⊤) := by rw [← sup_assoc, sup_idem]
  have := main n
  rw [hn ⊤ (fun _ => le_top), sup_bot_eq] at this
  exact eq_top_iff.2 this

end ArtinAllFieldsProofs.GroupRingMinimalModel
