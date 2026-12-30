import Gln.AnabelianGeometry.Foundations.RepresentationTheory.NilpotentMonomial.IdempotentFamily
import Gln.AnabelianGeometry.Foundations.RepresentationTheory.NilpotentMonomial.Reindexing
noncomputable section
open Classical Polynomial Kronecker
namespace PadicSections.G.FunctionFieldLanglands.ProductFormulaTraceTheory
open CentralElement₂
theorem nilpotentMonomial_algClosed_holds : PadicSections.G.FunctionFieldLanglands.ProductFormulaTraceTheory.M1 := by
  intro l _ G _ _ hG
  have := Fintype.ofFinite G
  obtain ⟨n, H, φ, s, m, ho, hs⟩ := IdempotentFamily.fam (k := PadicAlgClosure₃ l) (G := G)
  have hi : ∀ i g, ∃ c : PadicAlgClosureIntegers₅ l, g ∈ H i → (c : PadicAlgClosure₃ l) = φ i g := fun i g => by
    by_cases hg : g ∈ H i
    · have h1 : ∀ j : ℕ, φ i (g ^ j) = φ i g ^ j := fun j => by
        induction j with
        | zero => simpa using (m i).1
        | succ j ih => rw [pow_succ, (m i).2.1 _ ((H i).pow_mem hg j) _ hg, ih, pow_succ]
      refine ⟨⟨φ i g, IsIntegral.of_pow (Nat.card_pos (α := G)) ?_⟩, fun _ => rfl⟩
      rw [← h1, pow_card_eq_one', (m i).1]; exact isIntegral_one
    · exact ⟨0, fun h => absurd h hg⟩
  choose χ hχ using hi
  let ι := MonoidAlgebra.mapRingHom G (algebraMap (PadicAlgClosureIntegers₅ l) (PadicAlgClosure₃ l))
  have hι : Function.Injective ι := MonoidAlgebra.map_injective _ Subtype.val_injective
  have hu : ∀ g, ι (u (PadicAlgClosureIntegers₅ l) g) = u (PadicAlgClosure₃ l) g := fun g => by simp [ι]
  have hsm : ∀ (c : PadicAlgClosureIntegers₅ l) x, ι (c • x) = (c : PadicAlgClosure₃ l) • ι x := fun c x => by ext; simp [ι]
  let p : Fin n → MonoidAlgebra (PadicAlgClosureIntegers₅ l) G := fun i =>
    MonoidAlgebra.ofCoeff (Finsupp.equivFunOnFinite.symm fun g => if g ∈ H i then ((H i).index : PadicAlgClosureIntegers₅ l) * χ i g⁻¹ else 0)
  have hp : ∀ i, ι (p i) = (Nat.card G : PadicAlgClosure₃ l) • s i := fun i => by
    ext g
    rw [MonoidAlgebra.coeff_mapRingHom, MonoidAlgebra.coeff_smul_apply, (m i).2.2]
    show algebraMap (PadicAlgClosureIntegers₅ l) (PadicAlgClosure₃ l) (if g ∈ H i then ((H i).index : PadicAlgClosureIntegers₅ l) * χ i g⁻¹ else 0) = _
    split_ifs with hg
    · have : (Nat.card (H i) : PadicAlgClosure₃ l) ≠ 0 := Nat.cast_ne_zero.2 Nat.card_pos.ne'
      rw [map_mul, map_natCast, ← (H i).index_mul_card, ← hχ i _ ((H i).inv_mem hg), smul_eq_mul, Nat.cast_mul, mul_assoc, mul_inv_cancel_left₀ this]; rfl
    · simp
  let q : ((i : Fin n) × (G ⧸ H i)) → MonoidAlgebra (PadicAlgClosureIntegers₅ l) G := fun x => u _ x.2.out * p x.1 * u _ x.2.out⁻¹
  have hq : ∀ x, ι (q x) = (Nat.card G : PadicAlgClosure₃ l) • cj x.2.out (s x.1) := fun x => by
    simp only [q, map_mul, hu, hp, cj, smul_mul_assoc, mul_smul_comm]
  have q1 : ∀ x y, x ≠ y → q x * q y = 0 := fun x y h => hι (by
    rw [map_mul, hq, hq, smul_mul_smul_comm, ho x y h, smul_zero, map_zero])
  have q2 : ∑ x, q x = Nat.card G := hι (by
    rw [map_sum, map_natCast]; simp only [hq]; rw [← Finset.smul_sum, hs, Nat.cast_smul_eq_nsmul, nsmul_one])
  have q3 : ∀ i, ∀ h ∈ H i, u _ h * p i = χ i h • p i := fun i h hh => hι (by
    rw [map_mul, hsm, hu, hp, mul_smul_comm, (m i).left hh, hχ i h hh, smul_comm])
  refine ⟨n, H, χ, fun i g => (p i).coeff g, 1, fun i => ⟨?_, fun g hg h hh => ?_⟩, fun R V _ _ _ _ ρ c hc => ?_⟩
  · have : χ i 1 = 1 := Subtype.ext ((hχ i 1 (H i).one_mem).trans (m i).1)
    ext a b : 1; fin_cases a; fin_cases b; simp [o1, this]
  · have : χ i (g * h) = χ i g * χ i h := Subtype.ext (by
      rw [hχ i _ ((H i).mul_mem hg hh), (m i).2.1 g hg h hh, ← hχ i g hg, ← hχ i h hh]; rfl)
    ext a b : 1; fin_cases a; fin_cases b; simp [o1, this]
  let Φ : MonoidAlgebra (PadicAlgClosureIntegers₅ l) G →+* Module.End R V :=
    (MonoidAlgebra.lift R (Module.End R V) G ρ).toRingHom.comp (MonoidAlgebra.mapRingHom G (algebraMap (PadicAlgClosureIntegers₅ l) R))
  have f1 : ∀ g, Φ (u _ g) = ρ g := fun g => by simp [Φ]
  have f2 : ∀ (a : PadicAlgClosureIntegers₅ l) x, Φ (a • x) = algebraMap _ R a • Φ x := fun a x => by
    have : MonoidAlgebra.mapRingHom G (algebraMap (PadicAlgClosureIntegers₅ l) R) (a • x) = algebraMap _ R a • MonoidAlgebra.mapRingHom G (algebraMap (PadicAlgClosureIntegers₅ l) R) x := by
      ext g; rw [MonoidAlgebra.coeff_smul_apply, MonoidAlgebra.coeff_mapRingHom, MonoidAlgebra.coeff_mapRingHom, MonoidAlgebra.coeff_smul_apply, smul_eq_mul, map_mul, smul_eq_mul]
    exact (congrArg (MonoidAlgebra.lift R (Module.End R V) G ρ) this).trans (map_smul _ _ _)
  have f3 : ∀ i, ∑ᶠ g, algebraMap _ R ((p i).coeff g) • ρ g = Φ (p i) := fun i => by
    conv_rhs => rw [exp (p i), map_sum]
    simp only [finsum_eq_sum_of_fintype, f1, f2]
  have f4 : ∀ i, ∀ h ∈ H i, ρ h * Φ (p i) = algebraMap _ R (χ i h) • Φ (p i) := fun i h hh => by rw [← f1, ← map_mul, q3 i h hh, f2]
  simp only [f3]
  refine ⟨⟨fun i g hg => ?_, ?_⟩, f4⟩
  · rintro _ ⟨_, ⟨v, rfl⟩, rfl⟩
    rw [← Module.End.mul_apply, f4 i g hg]
    exact Submodule.smul_mem _ _ ⟨v, rfl⟩
  · refine Reindexing.reidx (Reindexing.idem (fun x => Φ (q x)) c (fun x y h => by rw [← map_mul, q1 x y h, map_zero]) ?_) id Function.bijective_id fun x => ?_
    · rw [← map_sum, q2, map_natCast, ← nsmul_one, ← Nat.cast_smul_eq_nsmul R, smul_smul, ← pow_one (Nat.card G : R), hc, one_smul]
    · simp only [q, map_mul, f1, id, Module.End.mul_eq_comp]
      rw [LinearMap.range_comp_of_range_eq_top, LinearMap.range_comp]
      exact LinearMap.range_eq_top.2 ((Module.End.isUnit_iff _).1 ((Group.isUnit _).map ρ)).2
theorem nilpotentMonomial_algClosed_implication_holds : PadicSections.G.FunctionFieldLanglands.ProductFormulaTraceTheory.ImprimitivityImplication := fun _ => nilpotentMonomial_algClosed_holds
end PadicSections.G.FunctionFieldLanglands.ProductFormulaTraceTheory
