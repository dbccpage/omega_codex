import Gln.ForMathlib.Valuation.Place.Conjugate

open IsLocalRing

namespace ValuationSubring

variable {K Ω L : Type*} [Field K] [Field Ω] [Field L] [Algebra K Ω] {q : ℕ}

variable (K) in
theorem valuation_sub_pow_lt_one_of_isIntegral [Algebra.IsAlgebraic K Ω] (O : ValuationSubring L)
    (φ ψ : Ω →+* L) (integers : ∀ b, IsIntegral ((O.comap ψ).comap (algebraMap K Ω)) b →
      O.valuation (φ b - ψ b ^ q) < 1) (x : Ω) (hx : ψ x ∈ O) :
    O.valuation (φ x - ψ x ^ q) < 1 := by
  obtain ⟨b, unit, hb, hxb⟩ := (O.comap ψ).exists_isIntegral_mul_of_isAlgebraic (K := K) hx
  replace unit : O.valuation (ψ b) = 1 := (O.isEquiv_valuation_comap ψ).eq_one_iff_eq_one.1 unit
  exact O.valuation.map_sub_lt_one_of_map_mul_sub_mul_lt_one (O.valuation_le_one ⟨_, pow_mem hx q⟩)
    (by simp [unit]) (integers b hb) (by simpa [mul_pow] using integers _ hxb)

theorem exists_valuation_smul_sub_pow_lt_one {G : Type*} [Group G] [MulSemiringAction G Ω]
    [SMulCommClass G K Ω] [Algebra.IsInvariant K Ω G] [Algebra.IsAlgebraic K Ω]
    [TopologicalSpace G] [CompactSpace G] (O : ValuationSubring L)
    (locallyConstant : ∀ b : Ω, IsLocallyConstant fun g : G ↦ g • b)
    (additive : ∀ a b : ResidueField O, (a + b) ^ q = a ^ q + b ^ q) (φ ψ : Ω →+* L)
    (congruent : ∀ a : K, ψ (algebraMap K Ω a) ∈ O →
      O.valuation (φ (algebraMap K Ω a) - ψ (algebraMap K Ω a) ^ q) < 1) :
    ∃ σ : G, ∀ x, ψ x ∈ O → O.valuation (φ (σ • x) - ψ x ^ q) < 1 := by
  let A := (O.comap ψ).comap (algebraMap K Ω)
  let value (χ : Ω →+* L) (mem : ∀ a : A, χ (algebraMap K Ω a) ∈ O) : integralClosure A Ω →+* O :=
    (χ.comp (algebraMap _ Ω)).codRestrict O fun b ↦ O.map_mem_of_isIntegral χ mem b.2
  have φ_mem (a : A) : φ (algebraMap K Ω a) ∈ O := by
    simpa using O.add_mem _ _ (O.mem_of_valuation_le_one _ (congruent a a.2).le)
      (pow_mem (S := O) a.2 q)
  let f := (residue O).comp (value φ φ_mem)
  let frobenius : ResidueField O →+* ResidueField O := .mk' (powMonoidHom q) additive
  let g := frobenius.comp ((residue O).comp (value ψ fun a ↦ a.2))
  have eq_iff (b c) : g c = f b ↔ O.valuation (φ b - ψ c ^ q) < 1 :=
    eq_comm.trans (O.residue_eq_iff_valuation_sub_lt_one (b := value ψ (fun a ↦ a.2) c ^ q))
  obtain ⟨σ, conjugate⟩ : ∃ σ : G, ∀ b, g b = f (σ • b) := by
    refine RingHom.exists_eq_comp_smul_of_eqOn_invariants
      ((O.comap ψ).isLocallyConstant_smul locallyConstant) fun b fixed ↦ ?_
    obtain ⟨a, rfl⟩ := Algebra.IsInvariant.isInvariant (A := A) b fixed
    exact (eq_iff ..).2 (congruent a a.2)
  exact ⟨σ, O.valuation_sub_pow_lt_one_of_isIntegral K
    (φ.comp (MulSemiringAction.toRingHom G Ω σ)) ψ
    fun b hb ↦ (eq_iff ..).1 (conjugate ⟨b, hb⟩)⟩

theorem exists_mem_inertia_extension {F : Type*} [Field F] [Algebra F K] [Algebra F Ω]
    [IsScalarTower F K Ω] [IsGalois F Ω] (O : ValuationSubring Ω) (g : K →ₐ[F] Ω)
    (congruent : ∀ x, algebraMap K Ω x ∈ O → O.valuation (g x - algebraMap K Ω x) < 1) :
    ∃ τ ∈ O.inertia Gal(Ω/F), ∀ x, τ (algebraMap K Ω x) = g x := by
  have : IsGalois K Ω := .tower_top_of_isGalois F K Ω
  let θ : Gal(Ω/F) := .ofBijective (g.liftNormal Ω) (AlgHom.normal_bijective F Ω Ω _)
  have θ_apply (x : K) : θ (algebraMap K Ω x) = g x := g.liftNormal_commutes Ω x
  obtain ⟨σ, inertial⟩ : ∃ σ : Gal(Ω/K), ∀ x ∈ O, O.valuation (θ (σ x) - x) < 1 := by
    simpa using O.exists_valuation_smul_sub_pow_lt_one (K := K) (q := 1)
      (AlgEquiv.isLocallyConstant_smul K) (by simp) (θ : Ω →+* Ω) (.id Ω)
      (by simpa [θ_apply] using congruent)
  exact ⟨θ * σ.restrictScalars F, inertial, fun x ↦ by simp [θ_apply]⟩

end ValuationSubring
