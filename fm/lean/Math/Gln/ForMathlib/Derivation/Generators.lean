import Gln.ForMathlib.CommutativeAlgebra.Etale.TranscendenceDegree
import Gln.ForMathlib.CommutativeAlgebra.Etale.UnramifiedNormal
import Gln.ForMathlib.Field.Transcendence.Derivation

namespace KaehlerDifferential

open Algebra Set

variable {R S F ι : Type*} [CommRing R] [CommRing S] [Algebra R S] {u : ι → S}
  [Field F] [Algebra R F] [Algebra S F] [IsScalarTower R S F]

theorem exists_smul_mem_span_range_D [EssFiniteType R S]
    (eq_zero : ∀ δ : Derivation R S F, δ ∘ u = 0 → δ = 0) :
    ∃ s, algebraMap S F s ≠ 0 ∧ ∀ ω, s • ω ∈ Submodule.span S (range fun i ↦ D R S (u i)) := by
  refine Submodule.exists_smul_mem_of_linearMap_eq_zero _ fun f le ↦ ?_
  have kills (i) : f (D R S (u i)) = 0 := le (Submodule.subset_span ⟨i, rfl⟩)
  exact Derivation.liftKaehlerDifferential_unique f 0 (eq_zero (f.compDer (D R S)) (funext kills))

theorem span_range_D_eq_top_of_separates_tangents [EssFiniteType R S] [IsLocalHom (algebraMap S F)]
    (eq_zero : ∀ δ : Derivation R S F, δ ∘ u = 0 → δ = 0) :
    Submodule.span S (range fun i ↦ D R S (u i)) = ⊤ :=
  have ⟨s, ne, smul_mem⟩ := exists_smul_mem_span_range_D eq_zero
  top_unique fun ω _ ↦ (Submodule.smul_mem_iff_of_isUnit _ (.of_map _ s ne.isUnit)).1 (smul_mem ω)

theorem span_range_D_eq_top_of_forall_isPrime [EssFiniteType R S]
    (eq_zero : ∀ (𝔮 : Ideal S) [𝔮.IsPrime] (δ : Derivation R S 𝔮.ResidueField), δ ∘ u = 0 → δ = 0) :
    Submodule.span S (range fun i ↦ D R S (u i)) = ⊤ := by
  let I := (Submodule.span S (range fun i ↦ D R S (u i))).colon univ
  suffices one : 1 ∈ I from top_unique fun ω _ ↦ by simpa using Submodule.mem_colon.1 one ω trivial
  by_contra notMem
  obtain ⟨𝔪, _, le⟩ := I.exists_le_maximal ((Ideal.ne_top_iff_one I).2 notMem)
  obtain ⟨s, ne, smul_mem⟩ := exists_smul_mem_span_range_D (eq_zero 𝔪)
  have mem : s ∈ I := Submodule.mem_colon.2 fun ω _ ↦ smul_mem ω
  exact ne (Ideal.algebraMap_residueField_eq_zero.2 (le mem))

theorem eq_top_of_forall_D_mem {N : Submodule S Ω[S⁄R]} (mem : ∀ a, D R S a ∈ N) :
    N = ⊤ :=
  eq_top_mono (Submodule.span_le.2 (range_subset_iff.2 mem)) (span_range_derivation R S)

theorem span_empty_eq_top [FormallyUnramified R S] :
    Submodule.span S (range fun i : Empty ↦ D R S i.elim) = ⊤ := Subsingleton.elim ..

section Modulo

variable {L M σ : Type*} [CommRing L] [AddCommGroup M] [Module L M] [SetLike σ M]
  [AddSubgroupClass σ M]

theorem apply_mem_of_leibniz (span : Submodule.span S (range fun i ↦ D R S (u i)) = ⊤)
    (φ : S →+* L) {N : σ} (stable : ∀ b, ∀ m ∈ N, φ b • m ∈ N) {δ : S → M}
    (add : ∀ a b, δ (a + b) - (δ a + δ b) ∈ N)
    (leibniz : ∀ a b, δ (a * b) - (φ a • δ b + φ b • δ a) ∈ N)
    (const_mem : ∀ a, δ (algebraMap R S a) ∈ N) (coord_mem : ∀ i, δ (u i) ∈ N) (b : S) :
    δ b ∈ N := by
  let : Module S M := .compHom M φ
  let : Module R M := .compHom M (algebraMap R S)
  have : IsScalarTower R S M := .of_compHom ..
  let N' : Submodule S M := { AddSubmonoid.ofClass N with smul_mem' := stable }
  let d₀ : S →+ M ⧸ N' := .mk' (N'.mkQ ∘ δ) fun a b ↦ (Submodule.Quotient.eq N').2 (add a b)
  let d : Derivation ℤ S (M ⧸ N') :=
    .mk' d₀.toIntLinearMap fun a b ↦ (Submodule.Quotient.eq N').2 (leibniz a b)
  let f := (d.extendScalars R fun c ↦
    (Submodule.Quotient.mk_eq_zero N').2 (const_mem c)).liftKaehlerDifferential
  have kills_iff (b : S) : D R S b ∈ f.ker ↔ δ b ∈ N := by
    rw [LinearMap.mem_ker, Derivation.liftKaehlerDifferential_comp_D]
    exact Submodule.Quotient.mk_eq_zero N'
  have kills : Submodule.span S (range fun i ↦ D R S (u i)) ≤ f.ker := Submodule.span_le.2 <|
    range_subset_iff.2 fun i ↦ (kills_iff (u i)).2 (coord_mem i)
  exact (kills_iff b).1 (kills (span.ge trivial))

theorem _root_.Derivation.map_mem_of_span_eq_top {k : Type*} [CommRing k] [Algebra k L] [Module k M]
    (δ : Derivation k L M) (span : Submodule.span S (range fun i ↦ D R S (u i)) = ⊤) (φ : S →+* L)
    {N : σ} (stable : ∀ b, ∀ m ∈ N, φ b • m ∈ N) (const_mem : ∀ a, δ (φ (algebraMap R S a)) ∈ N)
    (coord_mem : ∀ i, δ (φ (u i)) ∈ N) (b : S) : δ (φ b) ∈ N :=
  apply_mem_of_leibniz (δ := δ ∘ φ) span φ stable (add := by simp) (leibniz := by simp) const_mem
    coord_mem b

end Modulo

variable (span : Submodule.span S (range fun i ↦ D R S (u i)) = ⊤)
include span

theorem _root_.Derivation.eq_zero_of_span_eq_top {M : Type*} [AddCommGroup M] [Module R M]
    [Module S M] {δ : Derivation R S M} (kills : ∀ i, δ (u i) = 0) : δ = 0 :=
  Derivation.ext <| δ.map_mem_of_span_eq_top span (.id S) (N := (⊥ : Submodule S M))
    (fun b _ ↦ Submodule.smul_mem _ b) δ.map_algebraMap kills

theorem exists_chain_rule [Fintype ι] (x : S) :
    ∃ b : ι → S, ∀ {k B : Type} [CommRing k] [CommRing B] [Algebra k B] (π : S →+* B)
      (δ : Derivation k B B), (∀ c, δ (π (algebraMap R S c)) = 0) →
        δ (π x) = ∑ i, π (b i) * δ (π (u i)) := by
  obtain ⟨b, relation⟩ : ∃ b : ι → S, ∑ i, b i • D R S (u i) = D R S x :=
    (Submodule.mem_span_range_iff_exists_fun S).1 (span.ge trivial)
  refine ⟨b, ?_⟩
  intro k B _ _ _ π δ const
  algebraize [π, π.comp (algebraMap R S)]
  let δ' : Derivation R S B := ((δ.restrictScalars ℤ).compAlgebraMap S).extendScalars R const
  simpa using! congr(δ'.liftKaehlerDifferential $relation).symm

theorem formallyUnramified_of_span_eq_top (P : Type*) [CommRing P] [Algebra R P] [Algebra P S]
    [IsScalarTower R P S]
    (mem : ∀ i, u i ∈ range (algebraMap P S)) : FormallyUnramified P S :=
  have kills : (D P S).restrictScalars R = 0 := Derivation.eq_zero_of_span_eq_top span
    fun i ↦ (mem i).elim fun a eq ↦ eq ▸ (D P S).map_algebraMap a
  .of_derivation_eq_zero (Derivation.ext (congr($kills ·)))

variable [IsDomain S] [EssFiniteType R S]

theorem isAlgebraic_of_span_eq_top : Algebra.IsAlgebraic (adjoin R (range u)) S :=
  let P := adjoin R (range u)
  have : EssFiniteType P S := .of_comp R P S
  have : FormallyUnramified P S :=
    formallyUnramified_of_span_eq_top span P fun i ↦ ⟨⟨u i, subset_adjoin ⟨i, rfl⟩⟩, rfl⟩
  isAlgebraic_of_formallyUnramified P S

theorem formallyEtale_and_isIntegrallyClosed [IsDomain R] [IsIntegrallyClosed (MvPolynomial ι R)]
    (independent : AlgebraicIndependent R u) :
    (MvPolynomial.aeval u : MvPolynomial ι R →ₐ[R] S).toRingHom.FormallyEtale ∧
      IsIntegrallyClosed S := by
  let P := MvPolynomial ι R
  algebraize [(MvPolynomial.aeval (R := R) u).toRingHom]
  have : FaithfulSMul P S := (faithfulSMul_iff_algebraMap_injective _ _).2 independent
  have : EssFiniteType P S := .of_comp R _ _
  have : FormallyUnramified P S :=
    formallyUnramified_of_span_eq_top span P fun i ↦ ⟨.X i, MvPolynomial.aeval_X u i⟩
  exact FormallyUnramified.formallyEtale_and_isIntegrallyClosed P S

end KaehlerDifferential
