import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SurfaceQuotient.FloorActionStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SurfaceGroupDuality.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DeterminantFactorization.AssociativityTheorem

namespace AbsoluteGrothendieck.SurfaceGroupFreeCover
open AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.IwasawaAlgebraModules
open scoped MvPowerSeries.WithPiTopology
noncomputable section
variable {p : ℕ} [Fact p.Prime]

instance ac_cptS (h : ℕ) : CompactSpace (padicIntMvPowerSeries p h) :=
  inferInstanceAs (CompactSpace ((Fin h →₀ ℕ) → ℤ_[p]))

instance ac_t2S (h : ℕ) : T2Space (padicIntMvPowerSeries p h) :=
  inferInstanceAs (T2Space ((Fin h →₀ ℕ) → ℤ_[p]))

theorem proP_of_isOpen_subgroup₃ {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F]
    (hF : ProP p F) {V : Subgroup F} (hV : IsOpen (V : Set F)) : ProP p V := by
  intro N hN _
  have h1 : IsOpen ((N.map V.subtype : Subgroup F) : Set F) := hV.isOpenMap_subtype_val _ hN
  have : (N.map V.subtype).FiniteIndex := by
    have := Subgroup.quotient_finite_of_isOpen _ h1
    exact Subgroup.finiteIndex_of_finite_quotient
  have h2 : IsOpen (((N.map V.subtype).normalCore : Subgroup F) : Set F) :=
    Subgroup.isOpen_of_isClosed_of_finiteIndex _
      (Subgroup.normalCore_isClosed _ (Subgroup.isClosed_of_isOpen _ h1))
  obtain ⟨n, hn⟩ := hF _ h2 inferInstance
  have h3 : N.index ∣ p ^ n := by
    rw [← hn]
    refine Dvd.dvd.trans ?_ (Subgroup.index_dvd_of_le (Subgroup.normalCore_le _))
    rw [Subgroup.index_map_subtype]
    exact Dvd.intro _ rfl
  obtain ⟨k, -, hk⟩ := (Nat.dvd_prime_pow Fact.out).mp h3
  exact ⟨k, hk⟩

theorem ac_cpt {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F]
    {V : Subgroup F} (hV : IsOpen (V : Set F)) : CompactSpace V :=
  isCompact_iff_compactSpace.mp (Subgroup.isClosed_of_isOpen V hV).isCompact

theorem ac_cont_of {X A Y B : Type} [TopologicalSpace X] [TopologicalSpace A] [CompactSpace A]
    [TopologicalSpace Y] [T2Space Y] [TopologicalSpace B] (q : A → Y) (hq : Continuous q)
    (E : X → Y) (hE : Continuous E) (g : A → B) (hg : Continuous g) (f : X → B)
    (hex : ∀ x, ∃ a, q a = E x) (hf : ∀ x a, q a = E x → f x = g a) : Continuous f := by
  rw [continuous_iff_isClosed]
  intro C hC
  have e : f ⁻¹' C = E ⁻¹' (q '' (g ⁻¹' C)) := by
    ext x
    constructor
    · intro hx
      obtain ⟨a, ha⟩ := hex x
      refine ⟨a, ?_, ha⟩
      show g a ∈ C
      rw [← hf x a ha]; exact hx
    · rintro ⟨a, ha, e⟩
      show f x ∈ C
      rw [hf x a e]; exact ha
  rw [e]
  exact ((hC.preimage hg).isCompact.image hq).isClosed.preimage hE

section Pres
variable {V : Type} [Group V] [TopologicalSpace V] [IsTopologicalGroup V] [CompactSpace V] [T2Space V]
  [TotallyDisconnectedSpace V] {g n : ℕ} {s : ProPSurfaceGroupDuality.Gen g n → V}

theorem ac_top (hP : ProP p V) (hs : ProPSurfaceGroupDuality.Pres p s) (H : Subgroup V) (hH : IsClosed (H : Set V))
    (hsH : ∀ j, s j ∈ H) (v : V) : v ∈ H := by
  have hd := ProPSurfaceGroupDuality.surfaceDuality_generators_dense p V g n s hP hs
  have h1 : Subgroup.closure (Set.range s) ≤ H :=
    (Subgroup.closure_le H).2 (by rintro _ ⟨j, rfl⟩; exact hsH j)
  exact closure_minimal h1 hH (hd v)

theorem crossedHom_ext_of_eq_on_generators (hP : ProP p V) (hs : ProPSurfaceGroupDuality.Pres p s) {R M : Type} [CommRing R] [AddCommGroup M] [Module R M]
    [TopologicalSpace M] [T2Space M] (ψ : V →* Rˣ) (f1 f2 : V → M) (h1 : Continuous f1) (h2 : Continuous f2)
    (c1 : ∀ v w, f1 (v * w) = f1 v + (ψ v : R) • f1 w) (c2 : ∀ v w, f2 (v * w) = f2 v + (ψ v : R) • f2 w)
    (hsf : ∀ j, f1 (s j) = f2 (s j)) : f1 = f2 := by
  have z1 : f1 1 = 0 := by have := c1 1 1; simpa using this
  have z2 : f2 1 = 0 := by have := c2 1 1; simpa using this
  have i1 : ∀ v, f1 v⁻¹ = ((ψ v)⁻¹ : Rˣ) • (-f1 v) := fun v => by
    have e := c1 v v⁻¹
    rw [mul_inv_cancel, z1] at e
    have e' : (ψ v : R) • f1 v⁻¹ = -f1 v := by rw [eq_neg_iff_add_eq_zero, add_comm]; exact e.symm
    rw [← e', ← Units.smul_def, inv_smul_smul]
  have i2 : ∀ v, f2 v⁻¹ = ((ψ v)⁻¹ : Rˣ) • (-f2 v) := fun v => by
    have e := c2 v v⁻¹
    rw [mul_inv_cancel, z2] at e
    have e' : (ψ v : R) • f2 v⁻¹ = -f2 v := by rw [eq_neg_iff_add_eq_zero, add_comm]; exact e.symm
    rw [← e', ← Units.smul_def, inv_smul_smul]
  let H : Subgroup V :=
    { carrier := {v | f1 v = f2 v}
      one_mem' := by show f1 1 = f2 1; rw [z1, z2]
      mul_mem' := fun {a b} ha hb => by
        show f1 (a * b) = f2 (a * b)
        rw [c1, c2, show f1 a = f2 a from ha, show f1 b = f2 b from hb]
      inv_mem' := fun {a} ha => by
        show f1 a⁻¹ = f2 a⁻¹
        rw [i1, i2, show f1 a = f2 a from ha] }
  funext v
  exact ac_top hP hs H (isClosed_eq h1 h2) hsf v
end Pres

end
end AbsoluteGrothendieck.SurfaceGroupFreeCover
