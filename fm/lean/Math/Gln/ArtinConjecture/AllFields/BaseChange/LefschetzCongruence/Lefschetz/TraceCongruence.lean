import Gln.ArtinConjecture.AllFields.BaseChange.LefschetzCongruence.Koszul.Main
import Gln.ArtinConjecture.AllFields.BaseChange.LefschetzCongruence.Lefschetz.FiniteTower
import Gln.ArtinConjecture.AllFields.BaseChange.LefschetzCongruence.Lefschetz.IteratedCones
namespace ArtinAllFields.Tr.Tower

open CategoryTheory AlgebraicTopology.DoldKan in
theorem _root_.ArtinAllFields.Tr.FinDim.exists_subsingleton_homology_of_finDim {A R : Type} [CommGroup A] [CommRing R] {X : Space A} (hX : FinDim X) (χ : A →* R) :
    ∃ d, ∀ i, d ≤ i → Subsingleton ((Hmg χ i).obj X) := by
  obtain ⟨d, _⟩ := hX
  refine ⟨d + 1, fun i hi => ?_⟩
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (n := i) (by omega)
  have h : (PInfty (X := (linearize χ).obj X)).f (i + 1) = 0 := ModuleCat.hom_ext (TwistedCoefficientModule.hom_ext χ fun x => by
    have : x ∈ X.V.degenerate (i + 1) := by rw [X.V.degenerate_eq_univ_of_hasDimensionLT d (i + 1)]; trivial
    rw [SSet.degenerate_eq_iUnion_range_σ] at this
    obtain ⟨k, y, rfl⟩ := Set.mem_iUnion.1 this
    exact (congrArg _ (TwistedCoefficientModule.map_of χ _ (face_smul (X := X) (SimplexCategory.σ k).op) y).symm).trans
      (congrArg (fun u => u.hom (TwistedCoefficientModule.of χ y)) (σ_comp_PInfty ((linearize χ).obj X) k)))
  have h' := (homotopyPInftyToId ((linearize χ).obj X)).homologyMap_eq (i + 1)
  rw [HomologicalComplex.homologyMap_id] at h'
  have : HomologicalComplex.cyclesMap (PInfty (X := (linearize χ).obj X)) (i + 1) = 0 := by
    rw [← cancel_mono (HomologicalComplex.iCycles _ _), HomologicalComplex.cyclesMap_i, h, Limits.comp_zero, Limits.zero_comp]
  have : HomologicalComplex.homologyMap (PInfty (X := (linearize χ).obj X)) (i + 1) = 0 := by
    rw [← cancel_epi (HomologicalComplex.homologyπ _ _), HomologicalComplex.homologyπ_naturality, this, Limits.comp_zero, Limits.zero_comp]
  exact ModuleCat.subsingleton_of_isZero ((Limits.IsZero.iff_id_eq_zero _).2 (h'.symm.trans this))

variable {p n j : ℕ} [Fact p.Prime] {κ Λ R : Type} [Field κ] [CharP κ p] [PerfectRing κ p] [CommGroup Λ] {σ : MulAut Λ} [CommRing R]
  {φ : WittVector p κ →+* R}

theorem mem_monomials (hφ : IsTrunc φ p j) (f : MonoidAlgebra R Λ) :
    f ∈ AddSubmonoid.closure (Set.range fun x : κˣ × Λ => MonoidAlgebra.single x.2 (φ (teich p κ x.1))) := by
  induction f using MonoidAlgebra.induction_linear with
  | zero => exact zero_mem _
  | add a b ha hb => exact add_mem ha hb
  | single t c =>
    obtain ⟨c, rfl⟩ := hφ.surjective c
    have := (pow_dvd_pow _ j.le_succ).trans (WittVector.dvd_sub_sum_teichmuller_iterateFrobeniusEquiv_coeff c j)
    rw [← Ideal.mem_span_singleton, ← hφ.ker, RingHom.sub_mem_ker_iff] at this
    show MonoidAlgebra.singleAddHom t (φ c) ∈ _
    rw [this, map_sum, map_sum]
    refine sum_mem fun i _ => ?_
    rw [← Nat.cast_pow, ← nsmul_eq_mul', map_nsmul, map_nsmul]
    generalize ((frobeniusEquiv κ p).symm ^ i) (c.coeff i) = b
    by_cases hb : b = 0
    · simp [hb]
    · exact nsmul_mem (AddSubmonoid.subset_closure (Set.mem_range.2 ⟨(Units.mk0 b hb, t), rfl⟩)) _

theorem exists_cuts (hp : p ≠ 2) (T : Tower p κ n σ) (hφ : IsTrunc φ p j) (f : List (MonoidAlgebra R Λ)) :
    ∃ T' : Tower p κ n σ, ∀ k ≤ n, IsKoszul (f.flatMap fun y => (List.range (p ^ k)).map fun i =>
      MonoidAlgebra.mapDomainRingHom _ (σ ^ i).toMonoidHom y) (T.H φ k) (T'.H φ k) := by
  induction f generalizing T with
  | nil => exact ⟨T, fun _ _ _ => ⟨.refl _⟩⟩
  | cons y f ih =>
    obtain ⟨T₁, h₁⟩ := T.exists_cut hp φ y (mem_monomials hφ y)
    exact (ih T₁).imp fun T' h k hk => (h₁ k hk).append (h k hk)

theorem finite_of_artinian {S M : Type} [CommRing S] [Algebra R S] [IsArtinianRing R] [AddCommGroup M] [Module S M] [Module R M]
    [IsScalarTower R S M] (hM : IsArtinian S M) (I : Ideal S) [Module.Finite R (S ⧸ I)] (h : Module.IsTorsionBySet S M I) :
    Module.Finite R M := by
  let _ := h.module
  have : IsArtinianRing (S ⧸ I) := .of_finite R _
  have : IsArtinian (S ⧸ I) M := isArtinian_of_tower S hM
  have : IsNoetherian (S ⧸ I) M := IsSemiprimaryRing.isNoetherian_iff_isArtinian.2 this
  exact .trans (S ⧸ I) M

theorem trace_asModule {V N : Type} [AddCommGroup V] [Module R V] (ρ : Representation R Λ V) [AddCommGroup N] [Module (MonoidAlgebra R Λ) N]
    [Module R N] [IsScalarTower R (MonoidAlgebra R Λ) N] (e : ρ.asModule ≃ₗ[MonoidAlgebra R Λ] N) (h : MonoidAlgebra R Λ) :
    LinearMap.trace R _ (ρ.asAlgebraHom h) = LinearMap.trace R N (DistribSMul.toLinearMap R N h) := by
  rw [← LinearMap.trace_conj' _ (ρ.asModuleEquiv.symm.trans (e.restrictScalars R))]
  exact congrArg _ (LinearMap.ext fun x => show e (h • e.symm x) = h • x by rw [map_smul, e.apply_symm_apply])

theorem cut_congr (H : TraceCongruence p κ) (hp : p ≠ 2) [Group.FG Λ] (T : Tower p κ (n + 1) σ) (hφ : IsTrunc φ p j)
    (f : List (MonoidAlgebra R Λ)) (hj : n / 2 * (p * 2 ^ (f.length * p)) ≤ j) {J J₁ : ℕ → Ideal (MonoidAlgebra R Λ)} (hJ : Antitone J)
    (hJ₁ : Antitone J₁) (art : ∀ i, IsArtinian (MonoidAlgebra R Λ) (T.H φ (n + 1) i)) (top : ∀ i, Kills J (T.H φ (n + 1) i))
    {𝔞 : Ideal (MonoidAlgebra R Λ)} (fin : ∀ e : ℕ, Module.Finite R (MonoidAlgebra R Λ ⧸ 𝔞 ^ e))
    (cut : ∀ m, 𝔞 ≤ J m ⊔ Ideal.span {x | ∃ i : ℕ, ∃ y ∈ f, x = MonoidAlgebra.mapDomainRingHom R (σ ^ i).toMonoidHom y})
    (one : ∀ i, Kills J₁ (T.H φ 1 i)) {d : ℕ} (zero : ∀ i, i ≠ d → Subsingleton (T.H φ 0 i))
    {N : Type} [AddCommGroup N] [Module (MonoidAlgebra R Λ) N] [Module R N] [IsScalarTower R (MonoidAlgebra R Λ) N]
    (reg : Coregular f (T.H φ 0 d) (.of _ N)) :
    ∃ m, ∀ h ∈ J₁ m, (p : R) ^ (n / 2) ∣ LinearMap.trace R N (DistribSMul.toLinearMap R N h) := by
  have : IsArtinianRing (WittVector p κ ⧸ RingHom.ker φ) := by
    rw [hφ.ker]
    exact isArtinian_of_tower (WittVector p κ) (isFiniteLength_iff_isNoetherian_isArtinian.1
      (isFiniteLength_quotient_span_singleton _ (mem_nonZeroDivisors_of_ne_zero (pow_ne_zero j hφ.irreducible.ne_zero)))).2
  have : IsArtinianRing R := (RingHom.quotientKerEquivOfSurjective hφ.surjective).isArtinianRing
  have : Monoid.FG Λ := Group.fg_iff_monoid_fg.1 ‹_›
  have : IsNoetherianRing (MonoidAlgebra R Λ) := Algebra.FiniteType.isNoetherianRing R _
  obtain ⟨T', hT⟩ := T.exists_cuts hp hφ f
  have hf := T'.finiteCoh hφ fun i => by
    have h₁ := (hT _ le_rfl).kills hJ top i
    generalize 2 ^ List.length _ = e at h₁
    refine finite_of_artinian ((hT _ le_rfl).artinian art i) (𝔞 ^ e) fun x a => ?_
    obtain ⟨m, hm⟩ := h₁ x
    refine hm a (Ideal.pow_right_mono ((cut m).trans (sup_le_sup_left (Ideal.span_mono ?_) _)) e a.2)
    rintro _ ⟨i, y, hy, rfl⟩
    exact List.mem_flatMap.2 ⟨y, hy, List.mem_map.2 ⟨i % p ^ (n + 1), List.mem_range.2 (Nat.mod_lt _ (NeZero.pos _)),
      by rw [← pow_eq_pow_mod i T.σ_pow]⟩⟩
  obtain ⟨d', hd, ⟨e⟩⟩ := (hT 0 (by omega)).single zero (N := .of _ N) (by
    simpa [-MulEquiv.toMonoidHom_eq_coe, -MonoidAlgebra.mapDomainRingHom_apply, show (1 : MulAut Λ).toMonoidHom = .id Λ from rfl] using reg)
  have h₁ : ∀ i, ∃ m, ∀ h ∈ J₁ m, ∀ x : T'.H φ 1 i, h ^ 2 ^ (f.length * p) • x = 0 := fun i => by
    have : Module.Finite R (T'.rep φ 1 i).asModule :=
      (hφ.finite_iff (faithful_teichRoot _) (T'.finDim.fix _)).1 (T'.finiteCoh_layer hf 1 (n + 1 - 1)) i
    have : Module.Finite (MonoidAlgebra R Λ) (T'.H φ 1 i) := .of_restrictScalars_finite R _ (T'.rep φ 1 i).asModule
    have h₂ := ((hT 1 (by omega)).kills hJ₁ one i).mono (J' := fun m => J₁ m ^ 2 ^ (f.length * p)) fun m =>
      le_trans (by simp) (Ideal.pow_right_mono le_sup_left _)
    exact (h₂.uniform fun a b h => Ideal.pow_right_mono (hJ₁ h) _).imp fun m hm h hh => hm _ (Ideal.pow_mem_pow hh _)
  choose m hm using h₁
  obtain ⟨b, hb⟩ := (T'.finDim.fix (T'.g ^ p ^ 1)).exists_subsingleton_homology_of_finDim ((φ : WittVector p κ →* R).comp (teichRoot p κ (n + 1 - 1)))
  refine ⟨(Finset.range b).sup m, fun h hh => ?_⟩
  rw [← trace_asModule _ e]
  refine T'.finite_congr H hφ hf hj (fun i x => ?_) hd
  rcases le_or_gt b i with hi | hi
  exacts [(hb i hi).elim _ _, hm i h (hJ₁ (Finset.le_sup (Finset.mem_range.2 hi)) hh) x]

end ArtinAllFields.Tr.Tower
