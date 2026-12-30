import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Families.CoverFamilies.UnitValues
import Gln.AbelianVarieties.PadicPeriodBound.JetModuleSystems.ModuleSystems.Main

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace TranscendenceDegreeOne.E
open AbcFoundations HCone HeightLimitLattices HeightLimitLattices.Gr HeightLimitLattices.WF FiniteLengthSystem PeriodBoundConeSystems JetModuleSystems Classical Multiplicative
variable {b : Base} {R G : ℕ → Type} [∀ j, CommRing (R j)] [∀ j, Group (G j)] {S : UltrafilterModuleSystem b R G} {ι : ExponentialSizeIndexSets b} {σ : Type} [Fintype σ]
  {u : ∀ j, Multiplicative (σ → ℤ) →* (Matrix (ι.ι j) (ι.ι j) (R j))ˣ} {z : S.X ι} {D : ℕ → ℕ}
theorem quasiInvertible_of_units (t : ∀ j, (Matrix (ι.ι j) (ι.ι j) (R j))ˣ) : S.AsymptoticMatrixCondition fun j => (t j).1 := .left (.refl _) (.of_forall fun j => ⟨_, (t j).inv_mul⟩)
def spn {R M σ : Type} [CommRing R] [Ring M] [Algebra R M] (u : Multiplicative (σ → ℤ) →* Mˣ) (n : ℕ) : Submodule R M :=
  .span R {t | ∃ a : σ → ℤ, (∀ s, |a s| ≤ n) ∧ t = (u (ofAdd a)).1}
variable (u z) in
def fixG : AddSubgroup (ℕ → σ → ℤ) where
  carrier := {a | S.op (fun j => (u j (ofAdd (a j))).1) z = z}
  zero_mem' := by simpa using (moduleSystemLawsStatement_holds _ _ _ S).op_one z
  add_mem' {a a'} h h' := by
    have := (moduleSystemLawsStatement_holds _ _ _ S).op_mul _ _ (quasiInvertible_of_units fun j => u j (ofAdd (a j))) (quasiInvertible_of_units fun j => u j (ofAdd (a' j))) z
    rw [h', h] at this; simpa using this
  neg_mem' {a} h := by
    have := (moduleSystemLawsStatement_holds _ _ _ S).op_mul _ _ (quasiInvertible_of_units fun j => (u j (ofAdd (a j)))⁻¹) (quasiInvertible_of_units fun j => u j (ofAdd (a j))) z
    rw [h] at this; simpa [(moduleSystemLawsStatement_holds _ _ _ S).op_one z] using this.symm
theorem box_fix (h : ∀ s (n : ℕ → ℕ), (∀ j, n j ≤ D j) → (fun j => Pi.single s (n j : ℤ)) ∈ fixG u z) (C : ℕ) {θ : Mat R ι ι} (q : S.AsymptoticMatrixCondition θ)
    (m : ∀ᶠ j in (b.U : Filter ℕ), θ j ∈ spn (R := R j) (u j) (C * D j)) : S.op θ z = z := by
  have L := moduleSystemLawsStatement_holds _ _ _ S
  have I := mapsIntoStatement_holds _ _ _ S
  have h1 : ∀ a : ℕ → σ → ℤ, (∀ j s, |a j s| ≤ D j) → a ∈ fixG u z := fun a l => by
    have := sum_mem (t := Finset.univ) fun s _ => sub_mem (h s (fun j => (a j s).toNat) fun j => by have := abs_le.1 (l j s); omega)
      (h s (fun j => (-a j s).toNat) fun j => by have := abs_le.1 (l j s); omega)
    convert this; ext j s
    simp only [Finset.sum_apply, Pi.sub_apply, Pi.single_apply, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true]; omega
  have h2 : ∀ (k : ℕ) (a : ℕ → σ → ℤ), (∀ j s, |a j s| ≤ (k * D j : ℕ)) → a ∈ fixG u z := fun k => by
    induction k with
    | zero => exact fun a l => h1 a fun j s => (l j s).trans (by simp)
    | succ k i =>
      intro a l
      have := add_mem (i (fun j s => a j s - max (-(D j : ℤ)) (min (a j s) (D j))) fun j s => ?_) (h1 (fun j s => max (-(D j : ℤ)) (min (a j s) (D j))) fun j s => ?_)
      · convert this; ext; simp
      · have := abs_le.1 (l j s); rw [Nat.succ_mul] at this; rw [abs_le]; omega
      · rw [abs_le]; omega
  haveI : ∀ k j, Nonempty {a : σ → ℤ // ∀ s, |a s| ≤ (k * D j : ℕ)} := fun _ _ => ⟨⟨0, fun _ => by simp; positivity⟩⟩
  obtain ⟨k, k₁, k₂⟩ := ((I.sat (fun k j => {a : σ → ℤ // ∀ s, |a s| ≤ (k * D j : ℕ)}) (fun _ j a => (u j (ofAdd a.1)).1) (fun _ _ _ => 1) (fun _ _ _ => 1)
    (fun _ _ _ _ => 0) (fun _ _ _ _ => 1) z z (fun _ a => (fun j => (a j).1) ∈ fixG u z) (fun _ _ _ _ _ _ => rfl) (fun k a => by
      rw [L.op_one, show S.gr (fun _ _ => 0) (fun _ _ => 1) z = z from L.gr_zero z]
      exact ⟨fun e => ⟨quasiInvertible_of_units _, .one, .one, e⟩, fun e => e.2.2.2⟩) fun k a => h2 k _ fun j => (a j).2).and slow_top).exists
  have r := L.rename_one₂ (ι := ι) 1 (.of_forall fun _ => rfl) z
  have f := into_self_of_fixed_by_units (S := S) (x := z) (n := fun j => k j * D j) (n' := fun j => C * D j) (fun j => .prod 1 (u j)) (squeeze_zero' (.of_forall fun _ => by positivity)
    ((k₂.eventually_gt_atTop 0).mono fun j p => show ((C * D j : ℕ) : ℝ) / ((k j * D j : ℕ) + 1) ≤ C / k j by
      rw [div_le_div_iff₀ (by positivity) (Nat.cast_pos.2 p)]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) C])
    ((tendsto_natCast_atTop_atTop.comp k₂).const_div_atTop (C : ℝ))) fun a l => (congrArg _ r).trans (k₁ fun j => ⟨a j, l j⟩)
  exact (congrArg _ r).symm.trans (I.eq _ z z 1 θ (I.mono _ (fun j => {(1, θ j)}) z z f (m.mono fun j p => Set.singleton_subset_iff.2
    (Submodule.span_mono (by rintro _ ⟨a, l, rfl⟩; exact ⟨a, l, rfl⟩) p))) (.of_forall fun _ => rfl) q le_rfl)
theorem nr_of {g θ θ' : Mat R ι ι} (n : S.AreNearMatrices (fun _ => 1) g) (e : ∀ᶠ j in (b.U : Filter ℕ), θ j * g j = θ' j * g j) : S.AreNearMatrices θ θ' :=
  have a := fun t : Mat R ι ι => UltrafilterModuleSystem.AreNearMatrices.mul (.refl _) (.of_eq (θ := t) (.of_forall fun _ => rfl)) n
  by simpa only [mul_one] using (a θ).trans ((UltrafilterModuleSystem.AreNearMatrices.of_eq e).trans (a θ').symm)
theorem fix_iff {g H H₀ t : Mat R ι ι} (n : S.AreNearMatrices (fun _ => 1) g) (q : S.AsymptoticMatrixCondition H) (e : ∀ᶠ j in (b.U : Filter ℕ), H j * g j = H₀ j * t j * g j) :
    S.AsymptoticMatrixCondition t ∧ (S.op H z = S.op H₀ z ↔ S.op t z = z) := by
  have L := moduleSystemLawsStatement_holds _ _ _ S
  obtain ⟨a, c⟩ := (q.nr (nr_of n e)).of_mul (.refl _)
  rw [← L.op_nr _ _ q (nr_of n e), L.op_mul _ _ a c]
  exact ⟨c, (L.op_iso _ a).1.1.injective.eq_iff⟩
structure AdditionLawLevelData {R M κ Γ : Type} [CommRing R] [Ring M] [Algebra R M] (H : Option Bool → (κ → ℕ) → M) (sc : Set M) (C D : ℕ)
    (u : Multiplicative (Bool × κ ⊕ Γ → ℤ) →* Mˣ) (g : M) : Prop where
  gen : ∀ (i : Bool) k, ∀ n ≤ D, H i (Pi.single k n) * g = H i 0 * (u (ofAdd (Pi.single (.inl (i, k)) (n : ℤ)))).1 * g
  sc : ∀ c (n : ℕ), (u (ofAdd (Pi.single (.inr c) (n : ℤ)))).1 ∈ sc
  add : ∀ a, (∀ k, a k ≤ D) → ∃ p q, p ∈ spn (R := R) u (C * D) ∧ q ∈ spn (R := R) u (C * D) ∧ H none a * q * g = H none 0 * p * g ∧ ∃ r, q * r = g
theorem addition_law_monomial_span {κ Γ : Type} [Fintype κ] [Fintype Γ] {H : ∀ j, Option Bool → (κ → ℕ) → Matrix (ι.ι j) (ι.ι j) (R j)} {sc C}
    {u : ∀ j, Multiplicative (Bool × κ ⊕ Γ → ℤ) →* _} {g : Mat R ι ι} (d : ∀ᶠ j in (b.U : Filter ℕ), AdditionLawLevelData (R := R j) (H j) (sc j) C (D j) (u j) (g j))
    (n : S.AreNearMatrices (fun _ => 1) g) (q : ∀ i (a : ℕ → κ → ℕ), (∀ j k, a j k ≤ D j) → S.AsymptoticMatrixCondition fun j => H j i (a j)) (s : S.Into (RenamingMatrixPairSets.of sc) z z)
    (f : ∀ (i : Bool) (a : ℕ → κ → ℕ), (∀ j k, a j k ≤ D j) → S.op (fun j => H j i (a j)) z = S.op (fun j => H j i 0) z)
    (a : ℕ → κ → ℕ) (l : ∀ j k, a j k ≤ D j) : S.op (fun j => H j none (a j)) z = S.op (fun j => H j none 0) z := by
  have L := moduleSystemLawsStatement_holds _ _ _ S
  have B := fun θ => box_fix (u := u) (z := z) (D := D) (θ := θ) (fun s' m p => by
    rcases s' with ⟨i, k⟩ | c
    · have w : ∀ j k', (Pi.single k (m j) : κ → ℕ) k' ≤ D j := fun j k' => by rw [Pi.single_apply]; split_ifs; exacts [p j, Nat.zero_le _]
      exact (fix_iff n (q i _ w) (d.mono fun j d => by convert d.gen i k _ (p j))).2.1 (f i _ w)
    · exact (congrArg _ (L.rename_one₂ (ι := ι) 1 (.of_forall fun _ => rfl) z)).symm.trans
        ((mapsIntoStatement_holds _ _ _ S).eq _ z z 1 _ s (d.mono fun j d => ⟨rfl, by convert d.sc c (m j)⟩) (quasiInvertible_of_units _) le_rfl)) C
  choose! p t h₁ h₂ h₃ r h₄ using fun j (d : AdditionLawLevelData (R := R j) (H j) (sc j) C (D j) (u j) (g j)) => d.add _ (l j)
  have c := ((UltrafilterModuleSystem.AsymptoticMatrixCondition.one.nr (n.trans (.of_eq (d.mono fun j d => (h₄ j d).symm)))).of_mul (.refl _)).1
  obtain ⟨e, k⟩ := fix_iff (z := z) n ((q none a l).mul c) (d.mono h₃)
  rw [← k.2 (B p e (d.mono h₁)), L.op_mul _ _ (q none a l) c, B t c (d.mono h₂)]

end TranscendenceDegreeOne.E
