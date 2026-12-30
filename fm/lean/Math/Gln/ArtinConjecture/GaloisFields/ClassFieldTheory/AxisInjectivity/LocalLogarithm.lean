import Gln.ArtinConjecture.GaloisFields.ClassFieldTheory.AxisInjectivity.Statements
import Gln.ArtinConjecture.GaloisFields.Families.IwasawaAlgebra.WeightGroup
set_option autoImplicit false
open IsDedekindDomain NumberField
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.InfiniteOrderUnitCharacters
open ArtinGaloisProofs.F8R_S (IsCompactPadicRing UnitsCongruentOne mem_unitsCongruentOne binom3)
variable {p : ℕ} {A : Type} [CommRing A]

theorem pow_step2 {k : ℕ} (hk : 2 ≤ k) (a : A) :
    ∃ s, (1 + (p : A) ^ k * a) ^ p = 1 + (p : A) ^ (k + 1) * a + (p : A) ^ (k + 2) * s := by
  obtain ⟨s, hs⟩ := binom3 ((p : A) ^ k * a) p
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' hk
  refine ⟨(p : A) ^ i * (p.choose 2 : A) * a ^ 2 + (p : A) ^ (2 * i + 2) * a ^ 3 * s, ?_⟩
  rw [hs]; ring

theorem pow_iter2 (j : ℕ) (a : A) :
    ∃ s, (1 + (p : A) ^ 2 * a) ^ p ^ j = 1 + (p : A) ^ (j + 2) * a + (p : A) ^ (j + 3) * s := by
  induction j with
  | zero => exact ⟨0, by simp⟩
  | succ j ih =>
    obtain ⟨s, hs⟩ := ih
    obtain ⟨t, ht⟩ := pow_step2 (p := p) (k := j + 2) (by omega) (a + (p : A) * s)
    refine ⟨s + t, ?_⟩
    rw [show p ^ (j + 1) = p ^ j * p from pow_succ p j, pow_mul, hs]
    refine (congrArg (· ^ p) (by ring)).trans (ht.trans (by ring))

variable [TopologicalSpace A] [IsTopologicalRing A] [CompactSpace A] [T2Space A]

theorem zpFinite_unitFiltration_two (h : IsCompactPadicRing p A) (hp : p.Prime) : ArtinSoluble.IsFiniteZpModule p (UnitsCongruentOne p A 2) := by
  have hcpt : CompactSpace (UnitsCongruentOne p A 2) :=
    isCompact_iff_compactSpace.1 ((UnitsCongruentOne p A 2).isClosed_of_isOpen (h.isOpen_unitsCongruentOne 2)).isCompact
  have hclo : ∀ (j : ℕ), IsClopen (((↑) : UnitsCongruentOne p A 2 → Aˣ) ⁻¹' (UnitsCongruentOne p A j : Set Aˣ)) := fun j =>
    ⟨((UnitsCongruentOne p A j).isClosed_of_isOpen (h.isOpen_unitsCongruentOne j)).preimage continuous_subtype_val,
      (h.isOpen_unitsCongruentOne j).preimage continuous_subtype_val⟩
  refine ⟨hp, inferInstance, hcpt, ?_, fun V g => ?_, ?_⟩
  · have : TotallySeparatedSpace (UnitsCongruentOne p A 2) := by
      refine totallySeparatedSpace_iff_exists_isClopen.2 fun x y hxy => ?_
      obtain ⟨j, hj⟩ : ∃ j, x⁻¹ * y ∉ (Subgroup.comap (UnitsCongruentOne p A 2).subtype (UnitsCongruentOne p A j)) := by
        by_contra hne
        push Not at hne
        refine hxy (inv_mul_eq_one.1 (Subtype.ext (Units.ext (sub_eq_zero.1 (h.sep _ fun j => mem_unitsCongruentOne.1 (hne j))))))
      refine ⟨(x⁻¹ * ·) ⁻¹' (((↑) : UnitsCongruentOne p A 2 → Aˣ) ⁻¹' (UnitsCongruentOne p A j : Set Aˣ)), (hclo j).preimage (continuous_const_mul _),
        ?_, hj⟩
      simp
    infer_instance
  · obtain ⟨W, hW, hWe⟩ := isOpen_induced_iff.1 V.isOpen
    obtain ⟨j, hj⟩ := h.exists_unitsCongruentOne_subset hW ((Set.ext_iff.1 hWe 1).2 (one_mem V))
    obtain ⟨a, ha⟩ := mem_unitsCongruentOne.1 g.2
    obtain ⟨s, hs⟩ := pow_iter2 (p := p) j a
    refine ⟨j, ?_⟩
    have : ((g ^ p ^ j : UnitsCongruentOne p A 2) : Aˣ) ∈ W := hj _ (mem_unitsCongruentOne.2 ⟨(p : A) ^ 2 * a + (p : A) ^ 3 * s, by
      simp only [SubgroupClass.coe_pow, Units.val_pow_eq_pow_val]
      rw [show (g.1 : A) = 1 + (p : A) ^ 2 * a by linear_combination ha, hs]; ring⟩)
    rwa [← Set.mem_preimage, hWe] at this
  · let I : AddSubgroup A := (Ideal.span {(p : A)}).toAddSubgroup
    have hI : IsOpen (I : Set A) := by
      convert h.opn 1 using 1
      ext a; simp [I, Ideal.mem_span_singleton]
    have : Finite (A ⧸ I) := AddSubgroup.quotient_finite_of_isOpen I hI
    have := Fintype.ofFinite (A ⧸ I)
    have hu : ∀ a : A, IsUnit (1 + (p : A) ^ 2 * a) := fun a => by
      rw [pow_two, mul_assoc]; exact h.unit _
    let r : A ⧸ I → UnitsCongruentOne p A 2 := fun x =>
      ⟨(hu x.out).unit, mem_unitsCongruentOne.2 ⟨x.out, by simp⟩⟩
    refine ⟨Finset.univ.image r, dense_iff_inter_open.2 fun V hV ⟨x, hx⟩ => ?_⟩
    obtain ⟨W, hW, rfl⟩ := isOpen_induced_iff.1 hV
    obtain ⟨j, hj⟩ := h.exists_unitsCongruentOne_subset (hW.preimage (continuous_const_mul (x : Aˣ))) (by simpa using hx)
    suffices key : ∀ j, ∃ g ∈ Subgroup.closure ((Finset.univ.image r : Finset _) : Set (UnitsCongruentOne p A 2)),
        ((x⁻¹ * g : UnitsCongruentOne p A 2) : Aˣ) ∈ UnitsCongruentOne p A (j + 2) by
      obtain ⟨g, hg, hgj⟩ := key j
      refine ⟨g, ?_, hg⟩
      simpa using hj _ (mem_unitsCongruentOne.2 ((pow_dvd_pow _ (Nat.le_add_right j 2)).trans (mem_unitsCongruentOne.1 hgj)))
    intro j
    induction j with
    | zero => exact ⟨1, one_mem _, (x⁻¹ * 1 : UnitsCongruentOne p A 2).2⟩
    | succ j ih =>
      obtain ⟨g, hg, hgj⟩ := ih
      obtain ⟨a, ha⟩ := mem_unitsCongruentOne.1 hgj
      obtain ⟨b, hb⟩ : (p : A) ∣ (QuotientAddGroup.mk (-a) : A ⧸ I).out + a := by
        have e := QuotientAddGroup.eq_iff_sub_mem.1 (Quotient.out_eq' (QuotientAddGroup.mk (-a) : A ⧸ I))
        simpa [I, Ideal.mem_span_singleton] using e
      let q := r (QuotientAddGroup.mk (-a))
      refine ⟨g * q ^ p ^ j, mul_mem hg (pow_mem (Subgroup.subset_closure (by simp [q])) _), mem_unitsCongruentOne.2 ?_⟩
      obtain ⟨s, hs⟩ := pow_iter2 (p := p) j (QuotientAddGroup.mk (-a) : A ⧸ I).out
      have hq : ((q : Aˣ) : A) = 1 + (p : A) ^ 2 * (QuotientAddGroup.mk (-a) : A ⧸ I).out := (hu _).unit_spec
      rw [← mul_assoc, Subgroup.coe_mul, Units.val_mul, SubgroupClass.coe_pow, Units.val_pow_eq_pow_val, hq, hs]
      refine ⟨b + s + (p : A) ^ (j + 1) * a * (QuotientAddGroup.mk (-a) : A ⧸ I).out + (p : A) ^ (j + 2) * a * s, ?_⟩
      linear_combination (1 + (p : A) ^ (j + 2) * (QuotientAddGroup.mk (-a) : A ⧸ I).out + (p : A) ^ (j + 3) * s) * ha
        + (p : A) ^ (j + 2) * hb

theorem exists_log [Fact p.Prime] (h : IsCompactPadicRing p A) (x : Aˣ) (hx : ¬ IsOfFinOrder x) :
    ∃ l : Aˣ →* Multiplicative ℤ_[p], Continuous l ∧ l x ≠ 1 := by
  have hZ := zpFinite_unitFiltration_two h Fact.out
  have hq : Finite (Aˣ ⧸ UnitsCongruentOne p A 2) := (UnitsCongruentOne p A 2).quotient_finite_of_isOpen (h.isOpen_unitsCongruentOne 2)
  set N := (UnitsCongruentOne p A 2).index with hNdef
  have hN : N ≠ 0 := Subgroup.index_ne_zero_of_finite
  let ψ : Aˣ →* UnitsCongruentOne p A 2 := (powMonoidHom N).codRestrict _ fun g => (UnitsCongruentOne p A 2).pow_index_mem g
  have hψ : Continuous ψ := (continuous_pow N).subtype_mk _
  obtain ⟨n, e, -⟩ := ArtinSoluble.IsFiniteZpModule.exists_equiv (p := p) (UnitsCongruentOne p A 2)
  have hne : (e (ψ x)).2 ≠ 1 := fun he => hx (by
    have hfin : IsOfFinOrder (e (ψ x)) := by
      obtain ⟨k, hk, hk1⟩ := isOfFinOrder_iff_pow_eq_one.1 ((CommGroup.mem_torsion _).1 (e (ψ x)).1.2)
      exact isOfFinOrder_iff_pow_eq_one.2 ⟨k, hk, Prod.ext (Subtype.ext (by simpa using hk1)) (by simp [he])⟩
    obtain ⟨k, hk, hk1⟩ := isOfFinOrder_iff_pow_eq_one.1 hfin
    refine isOfFinOrder_iff_pow_eq_one.2 ⟨N * k, Nat.mul_pos (Nat.pos_of_ne_zero hN) hk, ?_⟩
    rw [← map_pow] at hk1
    have h2 : ψ x ^ k = 1 := e.injective (hk1.trans (map_one e).symm)
    rw [pow_mul]
    exact congrArg (fun u : UnitsCongruentOne p A 2 => (u : Aˣ)) h2)
  obtain ⟨i, hi⟩ : ∃ i, Multiplicative.toAdd (e (ψ x)).2 i ≠ 0 := by
    by_contra hne'
    push Not at hne'
    exact hne (Multiplicative.toAdd.injective (funext hne'))
  let π : Multiplicative (Fin n → ℤ_[p]) →* Multiplicative ℤ_[p] :=
    (Pi.evalAddMonoidHom (fun _ : Fin n => ℤ_[p]) i).toMultiplicative
  let φ : Aˣ →* Multiplicative (Fin n → ℤ_[p]) := (MonoidHom.snd _ _).comp ((e.toMulEquiv.toMonoidHom).comp ψ)
  refine ⟨π.comp φ, ?_, fun h1 => hi (congrArg Multiplicative.toAdd h1)⟩
  exact (continuous_ofAdd.comp ((continuous_apply i).comp continuous_toAdd)).comp
    (continuous_snd.comp (e.continuous.comp hψ))

end ArtinGaloisProofs.InfiniteOrderUnitCharacters

theorem ArtinGalois.Fam.LocalUnitInjectivity.locLog_holds : ArtinGalois.Fam.LocalUnitInjectivity.LocLog := by
  unfold ArtinGalois.Fam.LocalUnitInjectivity.LocLog
  intro p hp F _ _ v hv x hx
  have := ArtinGaloisProofs.F8R_S.compactSpace_O v
  exact ArtinGaloisProofs.InfiniteOrderUnitCharacters.exists_log (ArtinGaloisProofs.F8R_S.pRing_adicCompletionIntegers v hp.out hv) x hx
