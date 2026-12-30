import Gln.ArtinConjecture.GaloisFields.Families.Statements.IntermediateStatements
import Gln.ArtinConjecture.SolubleLayers.Algebra.IwasawaAlgebra.Main
import Gln.Functoriality.SmallRank.ClassFieldTheory.ArtinMap.Completions
set_option autoImplicit false
open IsDedekindDomain NumberField
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.F8R_S

structure IsCompactPadicRing (p : ℕ) (A : Type) [CommRing A] [TopologicalSpace A] : Prop where
  reg : ∀ a : A, (p : A) * a = 0 → a = 0
  opn : ∀ j : ℕ, IsOpen {a : A | (p : A) ^ j ∣ a}
  sep : ∀ a : A, (∀ j : ℕ, (p : A) ^ j ∣ a) → a = 0
  unit : ∀ a : A, IsUnit (1 + (p : A) * a)

variable {p : ℕ} {A : Type} [CommRing A]

theorem binom3 (y : A) (n : ℕ) : ∃ s, (1 + y) ^ n = 1 + n * y + n.choose 2 * y ^ 2 + y ^ 3 * s := by
  induction n with
  | zero => exact ⟨0, by simp⟩
  | succ n ih =>
    obtain ⟨s, hs⟩ := ih
    refine ⟨s + n.choose 2 + y * s, ?_⟩
    rw [pow_succ, hs, Nat.choose_succ_succ' n 1, Nat.choose_one_right]
    push_cast
    ring

theorem pow_step (hp : p.Prime) (h2 : 3 ≤ p) {k : ℕ} (hk : 1 ≤ k) (a : A) :
    ∃ s, (1 + (p : A) ^ k * a) ^ p = 1 + (p : A) ^ (k + 1) * a + (p : A) ^ (k + 2) * s := by
  obtain ⟨s, hs⟩ := binom3 ((p : A) ^ k * a) p
  obtain ⟨c, hc⟩ := hp.dvd_choose_self (k := 2) (by norm_num) (by omega)
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' hk
  exact ⟨(p : A) ^ i * c * a ^ 2 + (p : A) ^ (2 * i) * a ^ 3 * s, by rw [hs, hc]; push_cast; ring⟩

theorem pow_iter (hp : p.Prime) (h2 : 3 ≤ p) (j : ℕ) (a : A) :
    ∃ s, (1 + (p : A) * a) ^ p ^ j = 1 + (p : A) ^ (j + 1) * a + (p : A) ^ (j + 2) * s := by
  induction j with
  | zero => exact ⟨0, by simp⟩
  | succ j ih =>
    obtain ⟨s, hs⟩ := ih
    obtain ⟨t, ht⟩ := pow_step hp h2 (k := j + 1) (by omega) (a + (p : A) * s)
    refine ⟨s + t, ?_⟩
    rw [pow_succ, pow_mul, hs]
    refine (congrArg (· ^ p) (by ring)).trans (ht.trans (by ring))

variable (p A) in
def UnitsCongruentOne (j : ℕ) : Subgroup Aˣ where
  carrier := {u | (p : A) ^ j ∣ ((u : A) - 1)}
  one_mem' := by simp
  mul_mem' {u v} hu hv := by
    have := (hu.mul_right (v : A)).add hv
    rw [Set.mem_ofPred_eq, Units.val_mul]
    convert this using 1
    ring
  inv_mem' {u} hu := by
    have := (dvd_neg.2 hu).mul_left ((u⁻¹ : Aˣ) : A)
    rw [Set.mem_ofPred_eq]
    convert this using 1
    linear_combination Units.inv_mul u

theorem mem_unitsCongruentOne {j : ℕ} {u : Aˣ} : u ∈ UnitsCongruentOne p A j ↔ (p : A) ^ j ∣ ((u : A) - 1) := Iff.rfl

variable [TopologicalSpace A]

theorem IsCompactPadicRing.torsionFree (h : IsCompactPadicRing p A) (hp : p.Prime) (h2 : 3 ≤ p) {x : A} (hx : (p : A) ∣ x - 1) {n : ℕ}
    (hn : n ≠ 0) (he : x ^ n = 1) : x = 1 := by
  have regk : ∀ (j : ℕ) (a : A), (p : A) ^ j * a = 0 → a = 0 := by
    intro j
    induction j with
    | zero => simp
    | succ j ih => exact fun a ha => h.reg a (ih _ (by rw [← mul_assoc, ← pow_succ]; exact ha))
  have up : ∀ z : A, (∀ j, 1 ≤ j → ∀ c, z = 1 + (p : A) ^ j * c → (p : A) ∣ c) → (p : A) ∣ z - 1 → z = 1 := by
    intro z hz h1
    refine sub_eq_zero.1 (h.sep _ fun j => ?_)
    induction j with
    | zero => simp
    | succ j ih =>
      rcases Nat.eq_zero_or_pos j with rfl | hj
      · simpa using h1
      obtain ⟨c, hc⟩ := ih
      obtain ⟨d, rfl⟩ := hz j hj c (by linear_combination hc)
      exact ⟨d, by linear_combination hc⟩
  have cop : ∀ (m : ℕ) (y : A), ¬ p ∣ m → (p : A) ∣ y - 1 → y ^ m = 1 → y = 1 := by
    intro m y hm hy hym
    refine up y (fun j hj c hc => ?_) hy
    obtain ⟨s, hs⟩ := binom3 ((p : A) ^ j * c) m
    obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' hj
    rw [hc, hs] at hym
    have h0 := regk (i + 1) ((m : A) * c + m.choose 2 * ((p : A) ^ (i + 1)) * c ^ 2 + ((p : A) ^ (i + 1)) ^ 2 * c ^ 3 * s)
      (by linear_combination hym)
    have hd : (p : A) ∣ (m : A) * c := ⟨-(m.choose 2 * (p : A) ^ i * c ^ 2 + ((p : A) ^ i) ^ 2 * (p : A) * c ^ 3 * s),
      by linear_combination h0⟩
    obtain ⟨a, b, hab⟩ := Nat.Coprime.isCoprime ((Nat.Prime.coprime_iff_not_dvd hp).2 hm)
    have hab' : (a : A) * (p : A) + (b : A) * (m : A) = 1 := by
      have := congrArg (Int.cast : ℤ → A) hab
      push_cast at this
      exact this
    obtain ⟨d, hd⟩ := hd
    exact ⟨a * c + b * d, by linear_combination (b : A) * hd - c * hab'⟩
  have prim : ∀ y : A, (p : A) ∣ y - 1 → y ^ p = 1 → y = 1 := by
    intro y hy hyp
    refine up y (fun j hj c hc => ?_) hy
    obtain ⟨s, hs⟩ := pow_step hp h2 hj c
    rw [hc, hs] at hyp
    have h0 := regk (j + 1) (c + (p : A) * s) (by linear_combination hyp)
    exact ⟨-s, by linear_combination h0⟩
  obtain ⟨a, m, hm, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn p hp.ne_one
  have hd : ∀ k : ℕ, (p : A) ∣ x ^ k - 1 := fun k => hx.trans (sub_one_dvd_pow_sub_one x k)
  have h1 : x ^ p ^ a = 1 := cop m _ hm (hd _) (by rw [← pow_mul]; exact he)
  clear he hn
  induction a with
  | zero => simpa using h1
  | succ a ih => exact ih (prim _ (hd _) (by rw [← pow_mul, ← pow_succ]; exact h1))

variable [IsTopologicalRing A] [CompactSpace A] [T2Space A]

theorem IsCompactPadicRing.isOpen_unitsCongruentOne (h : IsCompactPadicRing p A) (j : ℕ) : IsOpen (UnitsCongruentOne p A j : Set Aˣ) :=
  (h.opn j).preimage (Units.continuous_val.sub continuous_const)

theorem IsCompactPadicRing.exists_unitsCongruentOne_subset (h : IsCompactPadicRing p A) {V : Set Aˣ} (hV : IsOpen V) (h1 : (1 : Aˣ) ∈ V) :
    ∃ j, ∀ u, u ∈ UnitsCongruentOne p A j → u ∈ V := by
  by_contra hne
  push Not at hne
  have hcl : ∀ j, IsClosed ((UnitsCongruentOne p A j : Set Aˣ) ∩ Vᶜ) := fun j =>
    ((UnitsCongruentOne p A j).isClosed_of_isOpen (h.isOpen_unitsCongruentOne j)).inter hV.isClosed_compl
  obtain ⟨u, hu⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    (fun j => (UnitsCongruentOne p A j : Set Aˣ) ∩ Vᶜ)
    (fun j u hu => ⟨mem_unitsCongruentOne.2 ((pow_dvd_pow _ (Nat.le_succ j)).trans (mem_unitsCongruentOne.1 hu.1)), hu.2⟩)
    (fun j => (hne j).imp fun u hu => hu) (hcl 0).isCompact hcl
  simp only [Set.mem_iInter, Set.mem_inter_iff] at hu
  have : (u : A) = 1 := sub_eq_zero.1 (h.sep _ fun j => mem_unitsCongruentOne.1 (hu j).1)
  exact (hu 0).2 (by rw [show u = 1 from Units.ext this]; exact h1)

theorem IsCompactPadicRing.zpFinite (h : IsCompactPadicRing p A) (hp : p.Prime) (h2 : 3 ≤ p) : ArtinSoluble.IsFiniteZpModule p (UnitsCongruentOne p A 1) := by
  have hcpt : CompactSpace (UnitsCongruentOne p A 1) :=
    isCompact_iff_compactSpace.1 ((UnitsCongruentOne p A 1).isClosed_of_isOpen (h.isOpen_unitsCongruentOne 1)).isCompact
  have hclo : ∀ (j : ℕ), IsClopen (((↑) : UnitsCongruentOne p A 1 → Aˣ) ⁻¹' (UnitsCongruentOne p A j : Set Aˣ)) := fun j =>
    ⟨((UnitsCongruentOne p A j).isClosed_of_isOpen (h.isOpen_unitsCongruentOne j)).preimage continuous_subtype_val,
      (h.isOpen_unitsCongruentOne j).preimage continuous_subtype_val⟩
  refine ⟨hp, inferInstance, hcpt, ?_, fun V g => ?_, ?_⟩
  · have : TotallySeparatedSpace (UnitsCongruentOne p A 1) := by
      refine totallySeparatedSpace_iff_exists_isClopen.2 fun x y hxy => ?_
      obtain ⟨j, hj⟩ : ∃ j, x⁻¹ * y ∉ (Subgroup.comap (UnitsCongruentOne p A 1).subtype (UnitsCongruentOne p A j)) := by
        by_contra hne
        push Not at hne
        refine hxy (inv_mul_eq_one.1 (Subtype.ext (Units.ext (sub_eq_zero.1 (h.sep _ fun j => mem_unitsCongruentOne.1 (hne j))))))
      refine ⟨(x⁻¹ * ·) ⁻¹' (((↑) : UnitsCongruentOne p A 1 → Aˣ) ⁻¹' (UnitsCongruentOne p A j : Set Aˣ)), (hclo j).preimage (continuous_const_mul _),
        ?_, hj⟩
      simp
    infer_instance
  · obtain ⟨W, hW, hWe⟩ := isOpen_induced_iff.1 V.isOpen
    obtain ⟨j, hj⟩ := h.exists_unitsCongruentOne_subset hW ((Set.ext_iff.1 hWe 1).2 (one_mem V))
    obtain ⟨a, ha⟩ := mem_unitsCongruentOne.1 g.2
    obtain ⟨s, hs⟩ := pow_iter hp h2 j a
    refine ⟨j, ?_⟩
    have : ((g ^ p ^ j : UnitsCongruentOne p A 1) : Aˣ) ∈ W := hj _ (mem_unitsCongruentOne.2 ⟨(p : A) * a + (p : A) ^ 2 * s, by
      simp only [SubgroupClass.coe_pow, Units.val_pow_eq_pow_val]
      rw [show (g.1 : A) = 1 + (p : A) * a by linear_combination ha, hs]; ring⟩)
    rwa [← Set.mem_preimage, hWe] at this
  · let I : AddSubgroup A := (Ideal.span {(p : A)}).toAddSubgroup
    have hI : IsOpen (I : Set A) := by
      convert h.opn 1 using 1
      ext a; simp [I, Ideal.mem_span_singleton]
    have : Finite (A ⧸ I) := AddSubgroup.quotient_finite_of_isOpen I hI
    have := Fintype.ofFinite (A ⧸ I)
    let r : A ⧸ I → UnitsCongruentOne p A 1 := fun x =>
      ⟨(h.unit x.out).unit, mem_unitsCongruentOne.2 ⟨x.out, by simp⟩⟩
    refine ⟨Finset.univ.image r, dense_iff_inter_open.2 fun V hV ⟨x, hx⟩ => ?_⟩
    obtain ⟨W, hW, rfl⟩ := isOpen_induced_iff.1 hV
    obtain ⟨j, hj⟩ := h.exists_unitsCongruentOne_subset (hW.preimage (continuous_const_mul (x : Aˣ))) (by simpa using hx)
    suffices key : ∀ j, ∃ g ∈ Subgroup.closure ((Finset.univ.image r : Finset _) : Set (UnitsCongruentOne p A 1)),
        ((x⁻¹ * g : UnitsCongruentOne p A 1) : Aˣ) ∈ UnitsCongruentOne p A (j + 1) by
      obtain ⟨g, hg, hgj⟩ := key j
      refine ⟨g, ?_, hg⟩
      simpa using hj _ (mem_unitsCongruentOne.2 ((pow_dvd_pow _ (Nat.le_succ j)).trans (mem_unitsCongruentOne.1 hgj)))
    intro j
    induction j with
    | zero => exact ⟨1, one_mem _, (x⁻¹ * 1 : UnitsCongruentOne p A 1).2⟩
    | succ j ih =>
      obtain ⟨g, hg, hgj⟩ := ih
      obtain ⟨a, ha⟩ := mem_unitsCongruentOne.1 hgj
      obtain ⟨b, hb⟩ : (p : A) ∣ (QuotientAddGroup.mk (-a) : A ⧸ I).out + a := by
        have e := QuotientAddGroup.eq_iff_sub_mem.1 (Quotient.out_eq' (QuotientAddGroup.mk (-a) : A ⧸ I))
        simpa [I, Ideal.mem_span_singleton] using e
      let q := r (QuotientAddGroup.mk (-a))
      refine ⟨g * q ^ p ^ j, mul_mem hg (pow_mem (Subgroup.subset_closure (by simp [q])) _), mem_unitsCongruentOne.2 ?_⟩
      obtain ⟨s, hs⟩ := pow_iter hp h2 j (QuotientAddGroup.mk (-a) : A ⧸ I).out
      have hq : ((q : Aˣ) : A) = 1 + (p : A) * (QuotientAddGroup.mk (-a) : A ⧸ I).out := (h.unit _).unit_spec
      rw [← mul_assoc, Subgroup.coe_mul, Units.val_mul, SubgroupClass.coe_pow, Units.val_pow_eq_pow_val, hq, hs]
      refine ⟨b + s + (p : A) ^ j * a * (QuotientAddGroup.mk (-a) : A ⧸ I).out + (p : A) ^ (j + 1) * a * s, ?_⟩
      linear_combination (1 + (p : A) ^ (j + 1) * (QuotientAddGroup.mk (-a) : A ⧸ I).out + (p : A) ^ (j + 2) * s) * ha
        + (p : A) ^ (j + 1) * hb

end ArtinGaloisProofs.F8R_S
