import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.LocalProperties
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.IntermediateStatements
import Gln.Functoriality.SmallRank.AutomorphicForms.Definitions.SmoothRepresentationTheorems
import Gln.Functoriality.SmallRank.Algebra.CentralSimpleAlgebras.CyclicAlgebraNorms
import Gln.Functoriality.SmallRank.Algebra.CentralSimpleAlgebras.ReducedNormAbsoluteValue
import Gln.Functoriality.SmallRank.Lattices.ClassNumberFiniteness.AdelicLatticeFiniteness
section

open scoped NumberField TensorProduct Matrix
open IsDedekindDomain NumberField AutomorphyLiftingStatement CharactersWithLocalConditions
open AutomorphicComparison (Rp)

namespace DefiniteUnitaryGroup

def HasseNorm : Prop := ∀ (K M : Type) [Field K] [NumberField K] [Field M] [Algebra K M]
  [FiniteDimensional K M] [IsGalois K M], IsCyclic (M ≃ₐ[K] M) → ∀ a : K, a ≠ 0 →
  (∀ w : Pl K, ∃ y : Ew K w ⊗[K] M, Algebra.norm (Ew K w) y = algebraMap K _ a) →
  (∀ φ : K →+* ℝ, letI := φ.toAlgebra; ∃ y : ℝ ⊗[K] M, Algebra.norm ℝ y = φ a) →
  ∃ y : M, Algebra.norm K y = a

section
variable (n : ℕ) (E : Type) [Field E] [NumberField E] [IsCMField E]
  (B : Type) [DivisionRing B] [Algebra E B] [StarRing B] [StarModule E B] [FiniteDimensional E B]
def ReducedNormSurjectiveNormOne : Prop := ∀ z : E, z * star z = 1 → ∃ x : B, x * star x = 1 ∧ reducedNorm₂ n E x = z
def LandAt : Prop := ∀ s : B, star s = s → (∃ f : E, star f = f ∧ reducedNorm₂ n E s = f ^ 2) →
  (∀ (φ : E →+* ℂ) (ψ : B →+* Matrix (Fin n) (Fin n) ℂ), (∀ a, ψ (algebraMap E B a) = Matrix.scalar _ (φ a)) →
    (∀ x, ψ (star x) = (ψ x)ᴴ) → ∀ v ≠ 0, 0 < (star v ⬝ᵥ ψ s *ᵥ v).re) → ∃ g : B, s = star g * g
end

def TLand : Prop := ∀ (n : ℕ) (E : Type) [Field E] [NumberField E] [IsCMField E]
  (B : Type) [DivisionRing B] [Algebra E B] [StarRing B] [StarModule E B] [FiniteDimensional E B]
  (C : AdConj E) (S : Finset (Pl E)), n.Prime → n ≠ 2 → Datum B n C S → LandAt n E B

def TKn : Prop := ∀ (n : ℕ) (E : Type) [Field E] [NumberField E] [IsCMField E] (C : AdConj E)
  (S : Finset (Pl E)) (L : Type) [Field L] [Algebra E L] [FiniteDimensional E L] (σ : L ≃ₐ[E] L)
  (cL : L ≃+* L) (a : E), n.Prime → n ≠ 2 → S.Nonempty → (∀ w ∈ S, conjPlace E w ≠ w ∧ conjPlace E w ∈ S) →
  (∀ w : Pl E, conjPlace E w = w → IsUnramifiedOverRat w) → Cyc n E S L σ cL a →
  ∃ (B : Type) (_ : DivisionRing B) (_ : Algebra E B) (_ : StarRing B) (_ : StarModule E B)
    (_ : FiniteDimensional E B), Datum B n C S ∧ ReducedNormSurjectiveNormOne n E B

section
variable {n : ℕ} {E : Type} [Field E] [NumberField E] [IsCMField E]
  {B : Type} [DivisionRing B] [Algebra E B] [StarRing B] [StarModule E B] [FiniteDimensional E B]
  {C : AdConj E} {S : Finset (Pl E)} (Z : Setup n B C S)
noncomputable def Setup.G1 (T : Set (Pl E)) : Subgroup (FiniteAdelicUnitaryGroup₄ B C) := TrivialComponentsSubgroup B C Tᶜ ⊓ Z.Nrd.ker
def OpenAt : Prop := ∀ (T : Finset (Pl E)) (H Δ : Subgroup (FiniteAdelicUnitaryGroup₄ B C)), (∀ w ∈ T, w ∉ S ∧ conjPlace E w ∈ T) →
  H ≤ Z.G1 T → IsClosed (H : Set (FiniteAdelicUnitaryGroup₄ B C)) → (TrivialComponentsSubgroup B C (T : Set (Pl E))ᶜ : Set (FiniteAdelicUnitaryGroup₄ B C)) ⊆ closure Δ →
  (∀ δ ∈ Δ, ∃ N : ℕ, 0 < N ∧ ∀ h ∈ H, δ * h ^ N * δ⁻¹ ∈ H) →
  (∀ w ∈ T, (prG (B := B) C w '' {h | h ∈ H ∧ h ∈ Z.F.K}).Infinite) →
  (∃ X : Finset (FiniteAdelicUnitaryGroup₄ B C), ∀ x ∈ Z.G1 T, ∃ h ∈ H, ∃ a ∈ X, ∃ k ∈ Z.F.K, x = h * a * k) → Z.G1 T ≤ H
def StrongApproximationAway : Prop := ∀ w ∉ S, conjPlace E w ≠ w → ∀ x : FiniteAdelicUnitaryGroup₄ B C, Z.Nrd x = 1 → x ∈ closure {y : FiniteAdelicUnitaryGroup₄ B C |
  ∃ γ ∈ RationalPoints B C, ∃ s ∈ LocalUnitarySubgroup₂ B C w, ∃ t ∈ Z.G1 S, Z.Nrd γ = 1 ∧ Z.Nrd s = 1 ∧ y = γ * s * t}
end

def OpenSubgroupProperties : Prop := ∀ (n : ℕ) (E : Type) [Field E] [NumberField E] [IsCMField E]
  (B : Type) [DivisionRing B] [Algebra E B] [StarRing B] [StarModule E B] [FiniteDimensional E B]
  (C : AdConj E) (S : Finset (Pl E)) (Z : Setup n B C S), n.Prime → n ≠ 2 → OpenAt Z
def StrongApproximationStatement : Prop := ∀ (n : ℕ) (E : Type) [Field E] [NumberField E] [IsCMField E]
  (B : Type) [DivisionRing B] [Algebra E B] [StarRing B] [StarModule E B] [FiniteDimensional E B]
  (C : AdConj E) (S : Finset (Pl E)) (Z : Setup n B C S), n.Prime → n ≠ 2 → StrongApproximationAway Z

def JacquetLanglandsTrivialIsSteinberg : Prop := ∀ (n l : ℕ) [Fact l.Prime] (k : Fld) [NumberField k] [IsCMField k]
  (B : Type) [DivisionRing B] [Algebra k B] [StarRing B] [StarModule k B] [FiniteDimensional k B]
  (C : AdConj k) (S : Finset (Pl k)) (_ : Setup n B C S), n.Prime → n ≠ 2 → n < l → HasSplitImaginaryQuadratic k l →
  (∀ w ∈ S, (l : 𝓞 k) ∉ w.asIdeal) → Loc k n → Loc k 1 → ∀ w ∈ S,
  ∃ σ' : Rp (AutomorphicComparison.GLv (Fin n) w), IsJacquetLanglandsTransfer₂ (D := LocalAlgebraAt B w) (fun _ => 1) σ' ∧
    ∀ σ : Rp (AutomorphicComparison.GLv (Fin n) w), σ.Good → (IsUnramifiedTwist σ σ' ↔ AutomorphicRepresentationsGL.IsSt σ)

end DefiniteUnitaryGroup
end
section

open scoped NumberField TensorProduct Matrix Topology Classical Pointwise
open IsDedekindDomain NumberField AutomorphyLiftingStatement CharactersWithLocalConditions
open CellEstimates.HeckeCongruences (forms Place IsHecke cyc)

set_option linter.unusedSectionVars false
namespace DefiniteUnitaryGroup

theorem coarse {Γ : Type} [Group Γ] [t : TopologicalSpace Γ] [IsTopologicalGroup Γ] (N K : Subgroup Γ)
    [N.Normal] (hK : IsOpen (K : Set Γ)) (h : N ≤ K) : ∃ τ : TopologicalSpace Γ, @IsTopologicalGroup Γ τ _ ∧
      IsOpen[τ] (K : Set Γ) ∧ ∀ A A' : Set Γ, (∀ y ∈ A', ∃ a ∈ A, ∃ s ∈ N, y = a * s) →
        closure[t] A' ⊆ closure[τ] A := by
  refine ⟨.induced (QuotientGroup.mk' N) inferInstance, topologicalGroup_induced _,
    ⟨_, QuotientGroup.isOpenMap_coe _ hK, ?_⟩, fun A A' hA x hx => ?_⟩
  · ext x
    refine ⟨fun ⟨y, hy, e⟩ => ?_, fun hx => ⟨x, hx, rfl⟩⟩
    simpa using mul_mem hy (h (QuotientGroup.eq.1 e))
  · rw [@closure_induced]
    refine closure_mono ?_ (image_closure_subset_closure_image QuotientGroup.continuous_mk ⟨x, hx, rfl⟩)
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨a, ha, s, hs, rfl⟩ := hA y hy
    exact ⟨a, ha, QuotientGroup.eq.2 (by simpa using hs)⟩

variable {n : ℕ} {E : Type} [Field E] [NumberField E] [IsCMField E]
  {B : Type} [DivisionRing B] [Algebra E B] [StarRing B] [StarModule E B] [FiniteDimensional E B]
  {C : AdConj E} {S : Finset (Pl E)} (Z : Setup n B C S)

set_option maxHeartbeats 1600000 in
theorem Setup.adelic' (hK : ReducedNormSurjectiveNormOne n E B) (hS : StrongApproximationAway Z) {t₁ t₂ : ℕ} {ζ : ℂ} (θ : Z.F.K →* cyc ζ)
    (hθ : ∀ k : Z.F.K, (∀ w ∈ S, prG C w k.1 = 1) → θ k = 1) (hp : ∀ k, θ k ^ (t₁ * t₂) = 1)
    (V : Finset (Pl E)) (hV : ∀ w ∈ V, w ∉ S ∧ conjPlace E w ≠ w)
    (comm : ∀ i i', Z.T θ hθ i * Z.T θ hθ i' = Z.T θ hθ i' * Z.T θ hθ i) :
    ∃ (τ : TopologicalSpace (FiniteAdelicUnitaryGroup₄ B C)) (A : @Adelic n t₁ t₂ ζ E _ _ _ C V B _ _ _ (FiniteAdelicUnitaryGroup₄ B C) _ τ),
      Nonempty (@Adelic.alg n t₁ t₂ ζ E _ _ _ C V B _ _ _ (FiniteAdelicUnitaryGroup₄ B C) _ τ A ≃ₐ[cyc ζ]
      Algebra.adjoin (cyc ζ) (Set.range (Z.T θ hθ))) := by
  choose ι h1 h3 using Z.ex_iota
  have hm : ∀ i x, ι i x ∈ LocalUnitarySubgroup₂ B C i.1.1 := fun i x => h1 i ▸ ⟨x, rfl⟩
  have := Z.H.top
  have nm : (Z.G1 S).Normal := by
    have : (TrivialComponentsSubgroup B C (S : Set (Pl E))ᶜ).Normal := ⟨fun x hx g => mem_trivialComponentsSubgroup_iff.2 fun u hu => by simp [mem_trivialComponentsSubgroup_iff.1 hx u hu]⟩
    exact Subgroup.normal_inf_normal _ _
  obtain ⟨τ, t1, t2, t3⟩ := coarse (Z.G1 S) Z.F.K Z.H.K_open fun g hg => (Z.H.mem_K _).2 fun u => by
    by_cases hu : u ∈ S
    · rw [Z.F.O_div u hu, ← Z.Nrd_at, MonoidHom.mem_ker.1 hg.2]; exact (map_one _).le
    · rw [mem_trivialComponentsSubgroup_iff.1 hg.1 u hu]; exact one_mem _
  refine ⟨τ, ?_⟩
  let _ := τ
  refine ⟨{
    central := Z.D.central, dim := Z.D.dim
    second_kind := fun a => by
      rw [Algebra.algebraMap_eq_smul_one, star_smul, star_one, ← Algebra.algebraMap_eq_smul_one]; rfl
    top := t1, j := jG B C
    j_inj := fun a b h => Subtype.ext (incl_inj (E := E) (congrArg (fun g : FiniteAdelicUnitaryGroup₄ B C => g.1.1) h))
    K := Z.F.K, K_open := t2, θ := θ, θ_pow := hp
    finite_cosets := range_jG_eq_rationalPoints (B := B) (C := C) ▸ Z.fc
    finite_stab := range_jG_eq_rationalPoints (B := B) (C := C) ▸ Z.fs
    I := HeckeOperatorIndex₃ Z.F, p := Z.place θ hθ, g := Z.Q.g, J := Z.Q.J, T := Z.T θ hθ
    hecke := fun i => ⟨Z.Q.mem i, (Z.Q.reps i).1, (Z.Q.reps i).2, fun _ _ => rfl⟩
    comm := comm
    inv_mem := fun i => by
      obtain ⟨i', a, b⟩ := Z.Q.inv i
      have r := Z.Q.reps i'
      rw [a, localUnitarySubgroup_conjPlace, b] at r
      exact ⟨Z.Q.J i', Z.T θ hθ i', ⟨inv_mem (Z.Q.mem i), r.1, r.2, fun _ _ => rfl⟩,
        Algebra.subset_adjoin ⟨_, rfl⟩⟩
    ι := fun w hw => ι (Z.idx w (hV w hw).1 (hV w hw).2)
    ι_inj := fun w hw => Function.LeftInverse.injective (g := splitPlaceProjection C (Z.F.ψ w (hV w hw).1))
      (h3 (Z.idx w (hV w hw).1 (hV w hw).2))
    idx := fun w hw => Z.idx w (hV w hw).1 (hV w hw).2
    loc_eq := fun w hw => (h1 _).symm
    K_loc := fun w hw x => (Z.Q.KL (Z.idx w (hV w hw).1 (hV w hw).2) _ (hm _ x)).trans 
      ((iff_of_eq (congrArg (· ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin n)) (h3 (Z.idx w (hV w hw).1 (hV w hw).2) x))).trans
        (integralGLSubgroup_range x))
    g_eq := fun w hw => ⟨_, _, (Z.idx w (hV w hw).1 (hV w hw).2).2.2.2.2,
      Z.Q.inj _ (Z.Q.mem _) (hm _ _) (h3 _ _).symm, Z.Q.eq _⟩
    Nrd := Z.Nrd, Nrd_mem := Z.Nrd_mem, reducedNorm₂ := Z.unitaryReducedNorm₂, Nrd_j := Z.Nrd_j
    Nrd_ι := fun w hw x y hy => Z.Nrd_loc (hV w hw).2 (hm (Z.idx w (hV w hw).1 (hV w hw).2) x) (by
      have := (Z.reducedNorm_apply_eq_det_splitMatrixComponent _ _).trans (congrArg (fun z : GL (Fin n) (Ew E w) => z.val.det)
        (h3 (Z.idx w (hV w hw).1 (hV w hw).2) x))
      exact (congrArg (fun z => IsIdeleSupportedAt w z y) this).mpr hy)
    Nrd_K := fun y hy hu =>
      let ⟨g, a, b⟩ := (Z.ns y (congrArg Units.val (mem_U1.1 hy))).2 hu; ⟨g, a, Units.ext b⟩
    hasse := fun a ha _ => let ⟨x, h1, h2⟩ := hK a ha; ⟨⟨x, mul_eq_one_comm.1 h1, h1⟩, Units.ext h2⟩
    approx := fun w hw x hx => ?_ }, ⟨(AlgEquiv.refl : Algebra.adjoin (cyc ζ) (Set.range (Z.T θ hθ)) ≃ₐ[cyc ζ]
      Algebra.adjoin (cyc ζ) (Set.range (Z.T θ hθ)))⟩⟩
  refine t3 _ _ ?_ (hS w (hV w hw).1 (hV w hw).2 x hx)
  rintro _ ⟨γ, hγ, s, hs, t, ht, a, b, rfl⟩
  refine ⟨_, ?_, t, ht, rfl⟩
  have a := congrArg Units.val a
  have b := congrArg Units.val b
  rw [Z.Nrd_val] at a b
  obtain ⟨γ, rfl⟩ := (range_jG_eq_rationalPoints (B := B) (C := C)).ge hγ
  obtain ⟨s, rfl⟩ := (h1 (Z.idx w (hV w hw).1 (hV w hw).2)).ge hs
  refine ⟨γ, s, Units.ext ((algebraMap E (Ew E w)).injective ?_), ?_, rfl⟩
  · have := congrArg (fun z : (Ad E)ˣ => z.val w) (Z.Nrd_j γ)
    simp only [Z.Nrd_val, a] at this
    exact this.symm.trans (map_one _).symm
  · have := Z.reducedNorm_apply_eq_det_splitMatrixComponent (Z.idx w (hV w hw).1 (hV w hw).2).1.2.1 (ι _ s)
    rw [h3, Z.Nrd_val, b] at this
    exact this.symm

end DefiniteUnitaryGroup
end
section

open scoped TensorProduct NumberField
open Polynomial IsDedekindDomain NumberField AutomorphyLiftingStatement Matrix

namespace DefiniteUnitaryGroup.HasseNormPrinciple
open CyclicAlgebraConstruction

theorem ex_phi (E : Type) {K : Type} [Field E] [NumberField E] [Field K] [NumberField K] [Algebra E K]
    (u : Pl K) : ∃ w : Pl E, Nonempty (Ew E w →ₐ[E] Ew K u) := by
  let w : Pl E := u.under (𝓞 E)
  have : u.asIdeal.LiesOver w.asIdeal := ⟨rfl⟩
  let ψ := UniformSpace.Completion.mapRingHom _
    (HeightOneSpectrum.uniformContinuous_algebraMap_liesOver E K w u).continuous
  let φ : Ew E w →+* Ew K u := (HeightOneSpectrum.adicCompletion.equiv K u).symm.toRingHom.comp
    (ψ.comp (HeightOneSpectrum.adicCompletion.equiv E w).toRingHom)
  refine ⟨w, ⟨{ φ with commutes' := fun e => ?_ }⟩⟩
  apply HeightOneSpectrum.adicCompletion.ext
  exact UniformSpace.Completion.map_coe
    (HeightOneSpectrum.uniformContinuous_algebraMap_liesOver E K w u) ((WithVal.equiv _).symm e)

section
variable {E L K : Type} [Field E] [NumberField E] [IsCMField E] [Field L] [Algebra E L]
  [FiniteDimensional E L] [IsGalois E L] [Field K] [NumberField K] [Algebra E K]

theorem no_real (E : Type) [Field E] [NumberField E] [IsCMField E] {K : Type} [Field K] [Algebra E K]
    (φ : K →+* ℝ) : False := by
  refine IsCMField.complexConj_ne_one E (AlgEquiv.ext fun e => ?_)
  let χ : E →+* ℂ := Complex.ofRealHom.comp (φ.comp (algebraMap E K))
  apply χ.injective
  rw [IsCMField.complexEmbedding_complexConj]
  exact Complex.conj_ofReal _

theorem hasse_aux (H : HasseNorm) (hp : (Module.finrank E L).Prime) (M : Type) [Field M] [Algebra K M]
    (e : K ⊗[E] L ≃ₐ[K] M) (a : E) (ha : a ≠ 0)
    (h : ∀ u : Pl K, ∃ y : Ew K u ⊗[E] L, Algebra.norm (Ew K u) y = algebraMap E _ a) :
    ∃ y : K ⊗[E] L, Algebra.norm K y = algebraMap E K a := by
  have : FiniteDimensional K M := e.toLinearEquiv.finiteDimensional
  have hd : Module.finrank K M = Module.finrank E L := by
    rw [← e.toLinearEquiv.finrank_eq, Module.finrank_baseChange]
  let t : (L ≃ₐ[E] L) → (M ≃ₐ[K] M) := fun g =>
    (e.symm.trans (Algebra.TensorProduct.congr AlgEquiv.refl g)).trans e
  have ht : Function.Injective t := fun g g' hg => AlgEquiv.ext fun x => one_tmul_inj (K := K) (by
    simpa [t] using DFunLike.congr_fun hg (e (1 ⊗ₜ x)))
  have hc : Nat.card (M ≃ₐ[K] M) = Module.finrank K M := le_antisymm
    (by rw [Nat.card_eq_fintype_card]; exact AlgEquiv.card_le)
    (by rw [hd, ← IsGalois.card_aut_eq_finrank]; exact Nat.card_le_card_of_injective t ht)
  have := IsGalois.of_card_aut_eq_finrank K M hc
  have : Fact (Module.finrank E L).Prime := ⟨hp⟩
  obtain ⟨y, hy⟩ := H K M (isCyclic_of_prime_card (hc.trans hd)) (algebraMap E K a)
    ((_root_.map_ne_zero _).2 ha) (fun u => by
      obtain ⟨y, hy⟩ := h u
      let ε := (Algebra.TensorProduct.cancelBaseChange E K (Ew K u) (Ew K u) L).symm.trans
        (Algebra.TensorProduct.congr AlgEquiv.refl e)
      exact ⟨ε y, by rw [Algebra.norm_eq_of_algEquiv, hy, ← IsScalarTower.algebraMap_apply]⟩)
    fun φ => (no_real E φ).elim
  exact ⟨e.symm y, by rw [Algebra.norm_eq_of_algEquiv, hy]⟩

theorem hasse (H : HasseNorm) (hp : (Module.finrank E L).Prime) (a : E) (ha : a ≠ 0)
    (h : ∀ u : Pl K, ∃ y : Ew K u ⊗[E] L, Algebra.norm (Ew K u) y = algebraMap E _ a) :
    ∃ y : K ⊗[E] L, Algebra.norm K y = algebraMap E K a := by
  refine (isField_tensor_or_norm_surjective hp).elim (fun hF => ?_) fun h => h _
  let _ := hF.toField
  exact hasse_aux H hp (K ⊗[E] L) AlgEquiv.refl a ha h
end

section
variable {E B : Type} [Field E] [DivisionRing B] [Algebra E B] [FiniteDimensional E B] {n : ℕ}

theorem embed {K : Type} [Field K] [Algebra E K] [FiniteDimensional E K] (hn : 0 < n)
    (hd : Module.finrank E B = n ^ 2) (hK : Module.finrank E K = n)
    (ψ : K ⊗[E] B ≃ₐ[K] Matrix (Fin n) (Fin n) K) (θ : K) :
    ∃ y : B, ∀ f : E[X], aeval θ f = 0 → aeval y f = 0 := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let F : B →ₐ[E] Matrix (Fin n) (Fin n) K :=
    (ψ.toAlgHom.restrictScalars E).comp Algebra.TensorProduct.includeRight
  let v : Fin n → K := 1
  let g : B →ₗ[E] (Fin n → K) :=
    { toFun := fun r => F r *ᵥ v
      map_add' := fun r s => by simp [add_mulVec]
      map_smul' := fun c r => by simp only [map_smul, smul_mulVec, RingHom.id_apply] }
  have hg : ∀ r, g r = F r *ᵥ v := fun r => rfl
  have hi : Function.Injective g := (injective_iff_map_eq_zero g).2 fun r hr => by
    by_contra h0
    apply (one_ne_zero : v ≠ 0)
    rw [← one_mulVec (1 : Fin n → K), ← map_one F, ← inv_mul_cancel₀ h0, map_mul,
      ← mulVec_mulVec, ← hg, hr, mulVec_zero]
  obtain ⟨y, e⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by
    simp [hd, hK, Module.finrank_pi_fintype, sq])).1 hi (θ • v)
  have key : ∀ k : ℕ, g (y ^ k) = θ ^ k • v := fun k => by
    induction k with
    | zero => simp [hg]
    | succ k ih =>
      rw [pow_succ, hg, map_mul, ← mulVec_mulVec, ← hg, e, mulVec_smul, ← hg, ih, smul_smul, pow_succ']
  have key' : ∀ f : E[X], g (aeval y f) = aeval θ f • v := fun f => by
    induction f using Polynomial.induction_on' with
    | add p q hp hq => simp only [map_add, hp, hq, add_smul]
    | monomial k c => simp only [aeval_monomial, ← Algebra.smul_def, map_smul, key, smul_assoc]
  exact ⟨y, fun f hf => hi (by rw [key', hf, zero_smul, map_zero])⟩

variable [NumberField E] [IsCMField E] [StarRing B] [StarModule E B] (N : ReducedNormProperties n E B)
include N

theorem reducedNorm_of_root_irreducible (hn : 0 < n) (hd : Module.finrank E B = n ^ 2) {y : B} {f : E[X]} (hm : f.Monic)
    (hi : Irreducible f) (hf : f.natDegree = n) (h0 : aeval y f = 0) :
    reducedNorm₂ n E y = (-1) ^ n * f.coeff 0 := by
  obtain ⟨q, hq⟩ := N.ex E (1 ⊗ₜ y)
  have h1 : aeval y q = 0 := Algebra.TensorProduct.includeRight_injective (A := E)
    (algebraMap E E).injective (by rw [← aeval_algHom_apply, map_zero]; exact N.root E _ q hq)
  have h2 := congrArg natDegree hq.2
  rw [hq.1.natDegree_pow, LinearMap.charpoly_natDegree, Module.finrank_baseChange, hd, sq] at h2
  obtain rfl : q = f := eq_of_monic_of_dvd_of_natDegree_le hm hq.1
    (by rw [minpoly.eq_of_irreducible_of_monic hi h0 hm]; exact minpoly.dvd E y h1)
    (by rw [hf, Nat.eq_of_mul_eq_mul_left hn h2])
  exact (N.rat E y).symm.trans (reducedNorm_eq_neg_one_pow_mul_coeff_zero₃ (unit_n E E hn) hq)

theorem nmul (x y : B) : reducedNorm₂ n E (x * y) = reducedNorm₂ n E x * reducedNorm₂ n E y := by
  simpa [N.rat] using N.mul E (1 ⊗ₜ x) (1 ⊗ₜ y)

theorem reducedNorm_star₂ (x : B) : reducedNorm₂ n E (star x) = star (reducedNorm₂ n E x) := by
  simpa [N.rat, dagger_tmul₂] using N.dag E ⟨starRingAut, star_star, fun _ => rfl⟩ (1 ⊗ₜ x)

theorem reducedNorm_algebraMap_eq_pow (c : E) : reducedNorm₂ n E (algebraMap E B c) = c ^ n := by
  rw [← N.scal E c, Algebra.TensorProduct.algebraMap_apply']
  exact (N.rat E _).symm

theorem nne {x : B} (hx : x ≠ 0) : reducedNorm₂ n E x ≠ 0 :=
  left_ne_zero_of_mul_eq_one (b := reducedNorm₂ n E x⁻¹) (by
    rw [← nmul N, mul_inv_cancel₀ hx, ← map_one (algebraMap E B), reducedNorm_algebraMap_eq_pow N, one_pow])

theorem reducedNormSurjectiveNormOne_of_odd (ho : Odd n) (h : ∀ b : E, b ≠ 0 → ∃ y : B, reducedNorm₂ n E y = b) : ReducedNormSurjectiveNormOne n E B := by
  intro z hz
  have hm : reducedNorm₂ n E (-1 : B) = -1 := by simpa [ho.neg_one_pow] using reducedNorm_algebraMap_eq_pow N (-1)
  by_cases h1 : 1 + z = 0
  · exact ⟨-1, by simp, by rw [hm]; linear_combination -h1⟩
  obtain ⟨y, hy⟩ := h _ h1
  have hb : z * star (1 + z) = 1 + z := by rw [star_add, star_one, mul_add, hz, mul_one, add_comm]
  have hb' : star (1 + z) ≠ 0 := star_ne_zero.2 h1
  let Φ : B →ₗ[E] B := LinearMap.mulRight E y + LinearMap.mulLeft E (star y)
  have hΦ : ∀ s, Φ s = s * y + star y * s := fun s => rfl
  have hi : Function.Injective Φ := (injective_iff_map_eq_zero Φ).2 fun s hs => by
    by_contra h0
    have e : s * y = -1 * (star y * s) := by rw [neg_one_mul]; exact eq_neg_of_add_eq_zero_left hs
    have := congrArg (reducedNorm₂ n E) e
    rw [nmul N, nmul N, nmul N, reducedNorm_star₂ N, hy, hm] at this
    refine mul_ne_zero (mul_ne_zero h1 hb') (nne N h0) ?_
    linear_combination this + reducedNorm₂ n E s * hb
  obtain ⟨s, hs⟩ := LinearMap.injective_iff_surjective.1 hi 1
  have hs' : star s = s := hi (by
    have := congrArg star hs
    rw [hΦ, star_add, star_mul, star_mul, star_star, star_one, add_comm] at this
    rw [hs, hΦ, this])
  have e : star (s * y) = 1 - s * y := by rw [star_mul, hs', ← hs, hΦ, add_sub_cancel_left]
  have y0 : y ≠ 0 := by rintro rfl; simp [hΦ] at hs
  have s0 : s ≠ 0 := by rintro rfl; simp at hs
  have t0 : s * y ≠ 0 := mul_ne_zero s0 y0
  have t1 := star_ne_zero.2 t0
  have hc : Commute (s * y) (star (s * y)) := by
    rw [e]; exact (Commute.one_right _).sub_right (Commute.refl _)
  refine ⟨s * y * (star (s * y))⁻¹, ?_, mul_right_cancel₀ (nne N t1) ?_⟩
  · generalize s * y = t at *
    rw [star_mul, star_inv₀, star_star, mul_assoc, ← mul_assoc _ t⁻¹, ← hc.inv_left₀.inv_right₀.eq,
      mul_assoc, inv_mul_cancel₀ t1, mul_one, mul_inv_cancel₀ t0]
  · rw [← nmul N, inv_mul_cancel_right₀ t1, star_mul, hs', nmul N, nmul N, reducedNorm_star₂ N, hy, ← mul_assoc, hb,
      mul_comm]
end
end DefiniteUnitaryGroup.HasseNormPrinciple
end
section

open scoped NumberField TensorProduct Matrix Topology Classical
open IsDedekindDomain NumberField AutomorphyLiftingStatement CharactersWithLocalConditions Filter

set_option linter.unusedSectionVars false
namespace DefiniteUnitaryGroup
namespace StrongApproximationClosure

theorem cls_ker {G A : Type} [Group G] [CommGroup A] (ν : G →* A) (Γ K : Subgroup G) (X : Finset G)
    (h : ∀ x, ∃ γ ∈ Γ, ∃ a ∈ X, ∃ k ∈ K, x = γ * a * k)
    (hU : {y | (∃ γ ∈ Γ, ν γ = y) ∧ ∃ k ∈ K, ν k = y}.Finite) :
    ∃ X' : Finset G, ∀ x, ν x = 1 → ∃ γ ∈ Γ, ν γ = 1 ∧ ∃ a ∈ X', ∃ k ∈ K, x = γ * a * k := by
  have f : ∀ a : G, {y | ∃ γ ∈ Γ, ν γ = y ∧ ∃ k ∈ K, ν (γ * a * k) = 1}.Finite := fun a => by
    rcases Set.eq_empty_or_nonempty {y | ∃ γ ∈ Γ, ν γ = y ∧ ∃ k ∈ K, ν (γ * a * k) = 1} with
      e | ⟨_, γ₀, h0, rfl, k₀, hk0, e0⟩
    · rw [e]; exact Set.finite_empty
    refine (hU.image (ν γ₀ * ·)).subset ?_
    rintro _ ⟨γ, hγ, rfl, k, hk, e⟩
    refine ⟨ν (γ₀⁻¹ * γ), ⟨⟨_, mul_mem (inv_mem h0) hγ, rfl⟩, k₀ * k⁻¹, mul_mem hk0 (inv_mem hk), ?_⟩,
      by simp⟩
    have := e.trans e0.symm
    simp only [map_mul, map_inv] at this ⊢
    rw [mul_right_comm, mul_right_comm (ν γ₀), mul_left_inj] at this
    rw [mul_inv_eq_iff_eq_mul, mul_assoc, this, inv_mul_cancel_left]
  have c : ∀ y : A, ∃ γ' ∈ Γ, (∃ γ ∈ Γ, ν γ = y) → ν γ' = y := fun y => by
    by_cases e : ∃ γ ∈ Γ, ν γ = y
    · obtain ⟨γ, a, b⟩ := e; exact ⟨γ, a, fun _ => b⟩
    · exact ⟨1, one_mem _, fun h => (e h).elim⟩
  choose r hr hr' using c
  refine ⟨X.biUnion fun a => (f a).toFinset.image fun y => r y * a, fun x hx => ?_⟩
  obtain ⟨γ, hγ, a, ha, k, hk, rfl⟩ := h x
  refine ⟨γ * (r (ν γ))⁻¹, mul_mem hγ (inv_mem (hr _)), by simp [hr' _ ⟨γ, hγ, rfl⟩], r (ν γ) * a,
    Finset.mem_biUnion.2 ⟨a, ha, Finset.mem_image_of_mem _
      ((Set.Finite.mem_toFinset _).2 ⟨γ, hγ, rfl, k, hk, hx⟩)⟩, k, hk, by simp [mul_assoc]⟩

theorem pow_conj {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (K : Subgroup G)
    (ho : IsOpen (K : Set G)) (hc : IsCompact (K : Set G)) (d : G) :
    ∃ N : ℕ, 0 < N ∧ ∀ k ∈ K, d * k ^ N * d⁻¹ ∈ K := by
  have : CompactSpace K := isCompact_iff_compactSpace.1 hc
  let L : Subgroup K := K.comap ((MulAut.conj d).toMonoidHom.comp K.subtype)
  have hL : IsOpen (L : Set K) := ho.preimage (f := fun k : K => d * k.1 * d⁻¹) (by fun_prop)
  have := L.quotient_finite_of_isOpen hL
  have : L.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  exact ⟨L.index.factorial, Nat.factorial_pos _, fun k hk =>
    Subgroup.pow_mem_of_index_ne_zero_of_dvd (H := L) this.index_ne_zero ⟨k, hk⟩
      fun m a b => Nat.dvd_factorial a b⟩

variable {n : ℕ} {E : Type} [Field E] [NumberField E] [IsCMField E]
  {B : Type} [DivisionRing B] [Algebra E B] [StarRing B] [StarModule E B] [FiniteDimensional E B]
  {C : AdConj E} {S : Finset (Pl E)} (Z : Setup n B C S)

def IsConjugationStablePlaceSet (T : Set (Pl E)) : Prop := ∀ w ∈ T, conjPlace E w ∈ T
theorem IsConjugationStablePlaceSet.compl {T : Set (Pl E)} (h : IsConjugationStablePlaceSet T) : IsConjugationStablePlaceSet Tᶜ := fun w hw e => hw (cPl_cPl w ▸ h _ e)
theorem IsConjugationStablePlaceSet.union {T T' : Set (Pl E)} (h : IsConjugationStablePlaceSet T) (h' : IsConjugationStablePlaceSet T') : IsConjugationStablePlaceSet (T ∪ T') :=
  fun w hw => hw.imp (h w) (h' w)
theorem IsConjugationStablePlaceSet.pair (w : Pl E) : IsConjugationStablePlaceSet {w, conjPlace E w} := by rintro u (rfl | rfl) <;> simp [cPl_cPl]

variable {T : Set (Pl E)}
include Z in
theorem exists_componentProjection (h : IsConjugationStablePlaceSet T) : ∃ p : FiniteAdelicUnitaryGroup₄ B C →* FiniteAdelicUnitaryGroup₄ B C, ∀ g w,
    prG C w (p g) = if w ∈ T then prG C w g else 1 := by
  choose p h1 h2 using Z.H.dec T h
  have e : ∀ g w, prG C w (p g) = if w ∈ T then prG C w g else 1 := fun g w => by
    split_ifs with a; exacts [h1 g w a, h2 g w a]
  exact ⟨MonoidHom.mk' p fun a b => Z.H.ext_unitaryComponent fun w => by
    rw [map_mul, e, e, e]; split_ifs <;> simp, e⟩

noncomputable def pj (h : IsConjugationStablePlaceSet T) : FiniteAdelicUnitaryGroup₄ B C →* FiniteAdelicUnitaryGroup₄ B C := (exists_componentProjection Z h).choose
theorem unitaryComponent_componentProjection (h : IsConjugationStablePlaceSet T) (g w) : prG C w (pj Z h g) = if w ∈ T then prG C w g else 1 :=
  (exists_componentProjection Z h).choose_spec g w
theorem unitaryComponent_componentProjection_of_mem (h : IsConjugationStablePlaceSet T) (g) {w} (hw : w ∈ T) : prG C w (pj Z h g) = prG C w g := by
  rw [unitaryComponent_componentProjection, if_pos hw]
theorem unitaryComponent_componentProjection_of_notMem (h : IsConjugationStablePlaceSet T) (g) {w} (hw : w ∉ T) : prG C w (pj Z h g) = 1 := by
  rw [unitaryComponent_componentProjection, if_neg hw]
theorem componentProjection_mem_trivialComponents (h : IsConjugationStablePlaceSet T) (g) : pj Z h g ∈ TrivialComponentsSubgroup B C Tᶜ := mem_trivialComponentsSubgroup_iff.2 fun _ hw => unitaryComponent_componentProjection_of_notMem Z h g hw
theorem componentProjection_eq_self (h : IsConjugationStablePlaceSet T) {g} (hg : g ∈ TrivialComponentsSubgroup B C Tᶜ) : pj Z h g = g := Z.H.ext_unitaryComponent fun w => by
  rw [unitaryComponent_componentProjection]; split_ifs with a; exacts [rfl, (mem_trivialComponentsSubgroup_iff.1 hg w a).symm]
theorem reducedNorm_componentProjection_eq_one (h : IsConjugationStablePlaceSet T) {g} (hg : Z.Nrd g = 1) : Z.Nrd (pj Z h g) = 1 :=
  Units.ext (FiniteAdeleRing.ext _ fun w => by
    rw [Z.Nrd_at, unitaryComponent_componentProjection]
    split_ifs
    · rw [← Z.Nrd_at, hg]
    · exact Z.N.one _)
theorem componentProjection_mem_normOne (h : IsConjugationStablePlaceSet T) {g} (hg : Z.Nrd g = 1) : pj Z h g ∈ Z.G1 T := ⟨componentProjection_mem_trivialComponents Z h g, reducedNorm_componentProjection_eq_one Z h hg⟩
theorem componentProjection_mem_level_iff (h : IsConjugationStablePlaceSet T) {g} : pj Z h g ∈ Z.F.K ↔ ∀ w ∈ T, (prG C w g : LocalAlgebraAt B w) ∈ Z.F.O w := by
  rw [Z.H.mem_K]
  refine ⟨fun a w hw => unitaryComponent_componentProjection_of_mem Z h g hw ▸ a w, fun a w => ?_⟩
  rw [unitaryComponent_componentProjection]; split_ifs with b; exacts [a w b, one_mem _]
theorem componentProjection_mem_level (h : IsConjugationStablePlaceSet T) {g} (hg : g ∈ Z.F.K) : pj Z h g ∈ Z.F.K :=
  (componentProjection_mem_level_iff Z h).2 fun w _ => (Z.H.mem_K _).1 hg w

theorem localComponent_one_add_sum_single (T : Finset (Pl E)) (y : ∀ u, LocalAlgebraAt B u) (w : Pl E) :
    pr B w (1 + ∑ u ∈ T, singleAdelicAlgebra u (y u - 1)) = if w ∈ T then y w else 1 := by
  rw [map_add, map_one, map_sum]
  split_ifs with a
  · rw [Finset.sum_eq_single w (fun u _ h => pr_singleAdelicAlgebra_ne h.symm _) (fun h => (h a).elim), pr_singleAdelicAlgebra]; simp
  · rw [Finset.sum_eq_zero fun u hu => pr_singleAdelicAlgebra_ne (fun e : w = u => a (e ▸ hu)) _, add_zero]

theorem coe_componentProjection {T : Finset (Pl E)} (h : IsConjugationStablePlaceSet (T : Set (Pl E))) (g) :
    (pj Z h g).1.1 = 1 + ∑ u ∈ T, singleAdelicAlgebra u (pr B u g.1.1 - 1) := ext_localComponent₂ fun w => by
  rw [localComponent_one_add_sum_single T fun u => pr B u g.1.1, ← coe_unitaryComponent, unitaryComponent_componentProjection]
  by_cases a : w ∈ T <;> simp [a, coe_unitaryComponent]

theorem continuous_componentProjection {T : Finset (Pl E)} (h : IsConjugationStablePlaceSet (T : Set (Pl E))) : Continuous (pj Z h) := by
  rw [(emb_G (B := B) C).isInducing.continuous_iff]
  have : (fun g : FiniteAdelicUnitaryGroup₄ B C => (g.1.1 : Ad E ⊗[E] B)) ∘ pj Z h = _ := funext (coe_componentProjection Z h)
  rw [this]
  exact continuous_const.add (continuous_finsetSum _ fun u _ => (cont_singleAdelicAlgebra u).comp
    (((continuous_auxiliary u).comp (emb_G C).continuous).sub continuous_const))

theorem isClosed_normOneSubgroup₄ (T : Set (Pl E)) : IsClosed (Z.G1 T : Set (FiniteAdelicUnitaryGroup₄ B C)) := by
  refine IsClosed.inter (s₁ := (TrivialComponentsSubgroup B C Tᶜ : Set (FiniteAdelicUnitaryGroup₄ B C))) (s₂ := (Z.Nrd.ker : Set (FiniteAdelicUnitaryGroup₄ B C))) ?_ ?_
  · simp only [TrivialComponentsSubgroup, Subgroup.coe_iInf]
    exact isClosed_iInter fun u => isClosed_iInter fun _ => Z.H.closed_ker u
  · convert isClosed_eq ((Z.N.cont (Ad E)).comp (emb_G C).continuous) (continuous_const (y := 1)) using 1
    ext g
    exact Units.ext_iff

theorem exists_finset_trivial_components_mem_nhds_one {V : Set (FiniteAdelicUnitaryGroup₄ B C)} (hV : V ∈ 𝓝 1) : ∃ T : Finset (Pl E),
    ∀ g ∈ Z.F.K, (∀ w ∈ T, prG C w g = 1) → g ∈ V := by
  obtain ⟨T, hT⟩ := exists_subset_nhds_of_isCompact (U := V)
    (V := fun T : Finset (Pl E) => ((Z.F.K ⊓ TrivialComponentsSubgroup B C T : Subgroup (FiniteAdelicUnitaryGroup₄ B C)) : Set (FiniteAdelicUnitaryGroup₄ B C)))
    (fun T T' => ⟨T ∪ T', fun g hg => ⟨hg.1, mem_trivialComponentsSubgroup_iff.2 fun w hw => mem_trivialComponentsSubgroup_iff.1 hg.2 w (by simp_all)⟩,
      fun g hg => ⟨hg.1, mem_trivialComponentsSubgroup_iff.2 fun w hw => mem_trivialComponentsSubgroup_iff.1 hg.2 w (by simp_all)⟩⟩)
    (fun T => Z.H.cptA T) (mem_nhdsSet_iff_forall.2 fun g hg => by
      have : g = 1 := Z.H.ext_unitaryComponent fun u => by
        rw [map_one]; exact mem_trivialComponentsSubgroup_iff.1 (Set.mem_iInter.1 hg {u}).2 u (by simp)
      exact this ▸ hV)
  exact ⟨T, fun g hg h => hT ⟨hg, mem_trivialComponentsSubgroup_iff.2 h⟩⟩

theorem valuation_reducedNorm_le_one₂ {u : Pl E} {x : LocalAlgebraAt B u} (hx : x ∈ Z.F.O u) : Valued.v (reducedNorm₂ n (Ew E u) x) ≤ 1 := by
  by_cases hu : u ∈ S
  · exact (Z.F.O_div u hu x).1 hx
  have h : x ∈ ordOf B (Z.F.ψ u hu) := Z.F.O_spl u hu ▸ hx
  rw [(Z.N.cp _ (Z.F.ψ u hu) x).2, Matrix.det_apply]
  exact sum_mem (S := (Valued.v : Valuation (Ew E u) _).integer) fun σ _ =>
    zsmul_mem (prod_mem fun i _ => h _ _) _

theorem valuation_reducedNorm_eq_one {k} (hk : k ∈ Z.F.K) (u : Pl E) : Valued.v ((Z.Nrd k : Ad E) u) = 1 := by
  have a := valuation_reducedNorm_le_one₂ Z ((Z.H.mem_K _).1 hk u)
  have b := valuation_reducedNorm_le_one₂ Z ((Z.H.mem_K _).1 (inv_mem hk) u)
  rw [← Z.Nrd_at] at a b
  have c : Valued.v ((Z.Nrd k : Ad E) u) * Valued.v ((Z.Nrd k⁻¹ : Ad E) u) = 1 := by
    rw [← map_mul, ← ad_mul, ← Units.val_mul, ← map_mul, mul_inv_cancel, map_one]; exact map_one _
  exact le_antisymm a (by
    by_contra! h
    exact (mul_lt_one_of_lt_of_le h b).ne c)

theorem exists_finset_normOne_doubleCoset_reps : ∃ X : Finset (FiniteAdelicUnitaryGroup₄ B C), ∀ x, Z.Nrd x = 1 → ∃ γ ∈ RationalPoints B C, Z.Nrd γ = 1 ∧
    ∃ a ∈ X, ∃ k ∈ Z.F.K, x = γ * a * k := by
  obtain ⟨X, hX⟩ := Z.fc
  refine cls_ker _ _ _ X hX ((unit_fin.image fun b : unitary E =>
    FiniteAdeleRing.unitEmbedding (𝓞 E) E (Unitary.toUnits b)).subset ?_)
  rintro _ ⟨⟨γ, hγ, rfl⟩, k, hk, e⟩
  obtain ⟨b, rfl⟩ := (range_jG_eq_rationalPoints (B := B) (C := C)).ge hγ
  have h1 : (Z.unitaryReducedNorm₂ b : E) * star (Z.unitaryReducedNorm₂ b : E) = 1 := by
    have := congrArg Units.val (mem_U1.1 (Z.Nrd_mem (jG B C b)))
    rw [Z.Nrd_j] at this
    change algebraMap E (Ad E) _ * C.c (algebraMap E (Ad E) _) = 1 at this
    rw [C.ext, ← map_mul] at this
    have := congrArg (fun z : Ad E => z (Classical.arbitrary _)) this
    exact (algebraMap E (Ew E _)).injective (this.trans (map_one _).symm)
  refine ⟨⟨Z.unitaryReducedNorm₂ b, by rwa [mul_comm] at h1, h1⟩, fun v => ?_, Units.ext ?_⟩
  · have := valuation_reducedNorm_eq_one Z hk v
    rw [e, Z.Nrd_j] at this
    exact (v_alg v _).symm.trans this
  · rw [Z.Nrd_j]; rfl

noncomputable def NormOneArithmeticSubgroup (h : IsConjugationStablePlaceSet T) : Subgroup (FiniteAdelicUnitaryGroup₄ B C) :=
  RationalPoints B C ⊓ Z.Nrd.ker ⊓ Z.F.K.comap (pj Z h.compl)
theorem mem_Gm (h : IsConjugationStablePlaceSet T) {g} : g ∈ NormOneArithmeticSubgroup Z h ↔ (g ∈ RationalPoints B C ∧ Z.Nrd g = 1) ∧
    ∀ w ∉ T, (prG C w g : LocalAlgebraAt B w) ∈ Z.F.O w := and_congr Iff.rfl (componentProjection_mem_level_iff Z h.compl)
theorem Gm_mono {T'} (h : IsConjugationStablePlaceSet T) (h' : IsConjugationStablePlaceSet T') (e : T ⊆ T') : NormOneArithmeticSubgroup Z h ≤ NormOneArithmeticSubgroup Z h' := fun _ hg =>
  (mem_Gm Z h').2 ⟨hg.1, fun w hw => ((mem_Gm Z h).1 hg).2 w fun a => hw (e a)⟩

theorem cocpt (h : IsConjugationStablePlaceSet T) : ∃ X : Finset (FiniteAdelicUnitaryGroup₄ B C), ∀ x ∈ Z.G1 T, ∃ γ ∈ NormOneArithmeticSubgroup Z h,
    ∃ a ∈ X, ∃ k ∈ Z.F.K, x = γ * a * k := by
  obtain ⟨X, hX⟩ := exists_finset_normOne_doubleCoset_reps Z
  have c : ∀ a : FiniteAdelicUnitaryGroup₄ B C, ∃ γ₀ ∈ RationalPoints B C ⊓ Z.Nrd.ker, ∀ γ ∈ RationalPoints B C ⊓ Z.Nrd.ker, ∀ k ∈ Z.F.K,
      γ * a * k ∈ TrivialComponentsSubgroup B C Tᶜ → γ * γ₀⁻¹ ∈ NormOneArithmeticSubgroup Z h := fun a => by
    by_cases e : ∃ γ ∈ RationalPoints B C ⊓ Z.Nrd.ker, ∃ k ∈ Z.F.K, γ * a * k ∈ TrivialComponentsSubgroup B C Tᶜ
    · obtain ⟨γ₀, h0, k₀, hk0, e0⟩ := e
      refine ⟨γ₀, h0, fun γ hγ k hk e => (mem_Gm Z h).2 ⟨mul_mem hγ (inv_mem h0), fun w hw => ?_⟩⟩
      have : γ * γ₀⁻¹ = (γ * a * k) * (k⁻¹ * k₀) * (γ₀ * a * k₀)⁻¹ := by group
      rw [this, map_mul, map_mul, map_inv, mem_trivialComponentsSubgroup_iff.1 e w hw, mem_trivialComponentsSubgroup_iff.1 e0 w hw, one_mul, inv_one, mul_one]
      exact (Z.H.mem_K _).1 (mul_mem (inv_mem hk) hk0) w
    · exact ⟨1, one_mem _, fun γ a k b c => (e ⟨γ, a, k, b, c⟩).elim⟩
  choose r hr hr' using c
  refine ⟨X.image fun a => r a * a, fun x hx => ?_⟩
  obtain ⟨γ, h1, h2, a, ha, k, hk, rfl⟩ := hX x hx.2
  exact ⟨_, hr' a γ ⟨h1, h2⟩ k hk hx.1, _, Finset.mem_image_of_mem _ ha, k, hk, by group⟩

theorem Gm_inf {w : Pl E} (hw : w ∉ S) (hc : conjPlace E w ≠ w) :
    (NormOneArithmeticSubgroup Z (IsConjugationStablePlaceSet.pair w) : Set (FiniteAdelicUnitaryGroup₄ B C)).Infinite := fun hf => by
  obtain ⟨X, hX⟩ := cocpt Z (IsConjugationStablePlaceSet.pair w)
  have e : {s : FiniteAdelicUnitaryGroup₄ B C | s ∈ LocalUnitarySubgroup₂ B C w ∧ reducedNorm₂ n (Ad E) (s.1 : Ad E ⊗[E] B) = 1} = Z.G1 {w, conjPlace E w} := by
    ext s
    refine and_congr ?_ (Units.ext_iff (u := Z.Nrd s) (v := 1)).symm
    simp [mem_trivialComponentsSubgroup_iff, mem_Gv']
  refine Z.nc w hw hc (e ▸ (hf.isCompact_biUnion fun γ _ => X.finite_toSet.isCompact_biUnion fun a _ =>
    Z.H.K_cpt.image (continuous_const_mul (γ * a))).of_isClosed_subset (isClosed_normOneSubgroup₄ Z _) fun x hx => ?_)
  obtain ⟨γ, h1, a, h2, k, h3, rfl⟩ := hX x hx
  exact Set.mem_biUnion h1 (Set.mem_biUnion h2 ⟨k, h3, rfl⟩)

theorem one_of_pr' {w : Pl E} {γ : FiniteAdelicUnitaryGroup₄ B C} (h : γ ∈ RationalPoints B C) (e : prG C w γ = 1) : γ = 1 := by
  obtain ⟨b, rfl⟩ := (range_jG_eq_rationalPoints (B := B) (C := C)).ge h
  have : Nontrivial (Ew E w ⊗[E] B) := Algebra.TensorProduct.nontrivial_of_algebraMap_injective_of_flat_left
    E (Ew E w) B (algebraMap E B).injective
  have : (b : B) = 1 := RingHom.injective
    (Algebra.TensorProduct.includeRight (R := E) (A := Ew E w) (B := B)).toRingHom
    ((congrArg Units.val e).trans (map_one _).symm)
  rw [show b = 1 from Subtype.ext this, map_one]

end StrongApproximationClosure
end DefiniteUnitaryGroup
end
section

open scoped NumberField TensorProduct Matrix Topology Classical
open IsDedekindDomain NumberField AutomorphyLiftingStatement CharactersWithLocalConditions Filter

set_option linter.unusedSectionVars false
namespace DefiniteUnitaryGroup
namespace StrongApproximationClosure

theorem rinv {R : Type} [Ring R] {a b : R} (h : a * b = 1) (h' : b * a = 1) : Ring.inverse a = b :=
  Ring.inverse_unit ⟨a, b, h, h'⟩

theorem cay {B : Type} [DivisionRing B] [StarRing B] [CharZero B] (b : B) :
    1 + (b - star b) ≠ 0 ∧ 2 * (1 + (b - star b))⁻¹ - 1 ∈ unitary B := by
  have hs : star (b - star b) = -(b - star b) := by simp
  generalize b - star b = y at hs
  have h1 : 1 + y ≠ 0 := fun e => by
    have e' : y = -1 := (neg_eq_of_add_eq_zero_right e).symm
    rw [e'] at hs
    simp only [star_neg, star_one, neg_neg] at hs
    exact two_ne_zero (α := B) (by rw [← one_add_one_eq_two]; nth_rewrite 1 [← hs]; simp)
  have h2 : 1 - y ≠ 0 := fun e => h1 (by
    have := congrArg star e
    rwa [star_sub, hs, star_one, star_zero, sub_neg_eq_add] at this)
  have k : (1 - y)⁻¹ * 2 * (1 + y)⁻¹ = (1 + y)⁻¹ + (1 - y)⁻¹ := by
    rw [show (2 : B) = (1 - y) + (1 + y) by rw [← one_add_one_eq_two]; abel, mul_add, add_mul,
      inv_mul_cancel₀ h2, mul_assoc (1 - y)⁻¹, mul_inv_cancel₀ h1, one_mul, mul_one]
  have : star (2 * (1 + y)⁻¹ - 1) * (2 * (1 + y)⁻¹ - 1) = 1 := by
    rw [star_sub, star_mul, star_inv₀, star_add, hs, star_one, star_ofNat, ← sub_eq_add_neg]
    generalize (1 + y)⁻¹ = a at k
    generalize (1 - y)⁻¹ = a' at k
    have k' : a' * a + a' * a = a + a' := by rw [← k]; noncomm_ring
    have : (a' * 2 - 1) * (2 * a - 1) = (a' * a + a' * a) + (a' * a + a' * a) - a - a - a' - a' + 1 := by
      noncomm_ring
    rw [this, k']; abel
  exact ⟨h1, this, mul_eq_one_comm.1 this⟩

variable {n : ℕ} {E : Type} [Field E] [NumberField E] [IsCMField E]
  {B : Type} [DivisionRing B] [Algebra E B] [StarRing B] [StarModule E B] [FiniteDimensional E B]
  {C : AdConj E} {S : Finset (Pl E)} (Z : Setup n B C S)

theorem inv_cont {u : Pl E} (ψ : LocalAlgebraAt B u ≃ₐ[Ew E u] Matrix (Fin n) (Fin n) (Ew E u)) {x : LocalAlgebraAt B u}
    (hx : IsUnit x) : ContinuousAt Ring.inverse x := by
  have e : (Ring.inverse : LocalAlgebraAt B u → _) = fun y => ψ.symm (ψ y)⁻¹ := funext fun y => by
    rw [Matrix.nonsing_inv_eq_ringInverse]
    by_cases h : IsUnit y
    · obtain ⟨y, rfl⟩ := h
      rw [rinv (a := ψ y) (b := ψ (y⁻¹).1) (by rw [← map_mul]; simp) (by rw [← map_mul]; simp)]; simp
    · rw [Ring.inverse_non_unit _ h, Ring.inverse_non_unit _ (by simpa using h), map_zero]
  have : IsModuleTopology (Ew E u) (Matrix (Fin n) (Fin n) (Ew E u)) :=
    inferInstanceAs (IsModuleTopology (Ew E u) (Fin n → Fin n → Ew E u))
  let φ := linHomeo ψ.toLinearEquiv
  rw [e]
  refine φ.symm.continuous.continuousAt.comp (ContinuousAt.comp (f := ψ)
    (continuousAt_matrix_inv _ ?_) φ.continuous.continuousAt)
  rw [Ring.inverse_eq_inv']
  exact continuousAt_inv₀ ((Matrix.isUnit_iff_isUnit_det _).1 (hx.map ψ)).ne_zero

theorem u1_inf : {t : E | star t * t = 1}.Infinite := by
  obtain ⟨e, he⟩ : ∃ e : E, star e ≠ e := by
    by_contra! h
    exact IsCMField.complexConj_ne_one E (AlgEquiv.ext h)
  obtain ⟨δ, d0, hd⟩ : ∃ δ : E, δ ≠ 0 ∧ star δ = -δ := ⟨e - star e, sub_ne_zero.2 he.symm, by simp⟩
  have h1 : ∀ a : ℕ, (a : E) - δ ≠ 0 := fun a h => by
    have h' := congrArg star h
    rw [star_sub, hd, star_natCast, star_zero] at h'
    exact d0 (by linear_combination (h' - h) / 2)
  have h2 : ∀ a : ℕ, (a : E) + δ ≠ 0 := fun a h => h1 a (by
    simpa [hd, sub_eq_add_neg] using congrArg star h)
  refine Set.infinite_of_injective_forall_mem (f := fun a : ℕ => ((a : E) + δ) / (a - δ))
    (fun a b h => ?_) fun a => ?_
  · rw [div_eq_div_iff (h1 a) (h1 b)] at h
    have : (a : E) = b := mul_left_cancel₀ d0 (by linear_combination -h / 2)
    exact_mod_cast this
  · have := h1 a
    have := h2 a
    simp only [Set.mem_ofPred_eq, star_div₀, star_add, star_sub, hd, star_natCast, sub_neg_eq_add,
      ← sub_eq_add_neg]
    field_simp

variable {T : Finset (Pl E)}
theorem dense_unit (hS : ∀ w ∈ T, w ∉ S) (h : IsConjugationStablePlaceSet (T : Set (Pl E))) {g : FiniteAdelicUnitaryGroup₄ B C}
    (hg : g ∈ TrivialComponentsSubgroup B C (T : Set (Pl E))ᶜ) (hu : ∀ u ∈ T, IsUnit (1 + pr B u g.1.1)) :
    g ∈ closure ((RationalPoints B C).map (pj Z h) : Set (FiniteAdelicUnitaryGroup₄ B C)) := by
  have : CharZero B := (RingHom.charZero_iff (algebraMap E B).injective).1 inferInstance
  let i2 : Ad E ⊗[E] B := algebraMap E _ ((2 : ℕ) : E)⁻¹
  have hi : (2 : Ad E ⊗[E] B) * i2 = 1 := by
    have := N_mul_inv (A := Ad E ⊗[E] B) (E := E) (N := 2) two_pos
    rwa [Nat.cast_ofNat] at this
  have hi' : i2 * 2 = 1 := by rw [Algebra.commutes, hi]
  obtain ⟨X, hX⟩ := Z.H.glue (fun u => if u ∈ T then Ring.inverse (1 + pr B u g.1.1) else pr B u i2)
    (((Z.H.ae i2).union T.finite_toSet).subset fun u hu => by
      by_cases a : u ∈ T
      · exact .inr a
      · exact .inl (by simpa [a] using hu))
  have x12 : X * (1 + g.1.1) = 1 ∧ (1 + g.1.1) * X = 1 := by
    refine ⟨ext_localComponent₂ fun u => ?_, ext_localComponent₂ fun u => ?_⟩ <;> rw [map_mul, hX, map_add, map_one] <;>
      split_ifs with a
    · exact Ring.inverse_mul_cancel _ (hu u a)
    · rw [← coe_unitaryComponent, mem_trivialComponentsSubgroup_iff.1 hg u a, Units.val_one, one_add_one_eq_two, ← map_ofNat (pr B u), ← map_mul,
        hi', map_one]
    · exact Ring.mul_inverse_cancel _ (hu u a)
    · rw [← coe_unitaryComponent, mem_trivialComponentsSubgroup_iff.1 hg u a, Units.val_one, one_add_one_eq_two, ← map_ofNat (pr B u), ← map_mul,
        hi, map_one]
  have dX : dag B (adc C) X = 1 - X := by
    have a := congrArg (dag B (adc C)) x12.1
    rw [adjointInvolution_mul, map_add, dagger_one, dagger_eq_inv_of_unitary] at a
    have b : (1 - X) * (1 + (g⁻¹).1.1) = 1 := by
      have : 1 - X = X * g.1.1 := by rw [sub_eq_iff_eq_add', ← x12.1]; noncomm_ring
      rw [this, mul_assoc, mul_add, mul_one, show g.1.1 * (g⁻¹).1.1 = 1 from g.1.mul_inv, add_comm, x12.1]
    exact (left_inv_eq_right_inv b a).symm
  let Φ : Ad E ⊗[E] B → Ad E ⊗[E] B := fun x =>
    1 + ∑ u ∈ T, singleAdelicAlgebra u ((2 * Ring.inverse (pr B u (1 + (x - dag B (adc C) x))) - 1) - 1)
  have e2 : 1 + (X - dag B (adc C) X) = 2 * X := by rw [dX]; noncomm_ring
  have i1 : 2 * X * ((1 + g.1.1) * i2) = 1 := by
    rw [mul_assoc, ← mul_assoc X, x12.1, one_mul, hi]
  have i2' : ((1 + g.1.1) * i2) * (2 * X) = 1 := by
    rw [mul_assoc, ← mul_assoc i2, hi', one_mul, x12.2]
  have j1 : ∀ u, pr B u (2 * X) * pr B u ((1 + g.1.1) * i2) = 1 := fun u => by
    rw [← map_mul, i1, map_one]
  have j2 : ∀ u, pr B u ((1 + g.1.1) * i2) * pr B u (2 * X) = 1 := fun u => by
    rw [← map_mul, i2', map_one]
  have hΦ : Φ X = g.1.1 := by
    rw [← componentProjection_eq_self Z h hg, coe_componentProjection]
    refine congrArg (1 + ·) (Finset.sum_congr rfl fun u _ => ?_)
    rw [e2, rinv (j1 u) (j2 u), ← map_ofNat (pr B u), ← map_mul, ← Algebra.commutes, ← mul_assoc, hi,
      one_mul, map_add, map_one, add_sub_cancel_left]
  have c : ContinuousAt Φ X := by
    refine continuousAt_const.add (tendsto_finsetSum _ fun u hu => (cont_singleAdelicAlgebra u).continuousAt.comp
      (((continuousAt_const.mul (ContinuousAt.comp (inv_cont (Z.F.ψ u (hS u hu)) ?_)
        ((continuous_auxiliary u).comp (continuous_const.add (continuous_id.sub (cont_groupAlgebraAdjoint C)))).continuousAt)).sub
        continuousAt_const).sub continuousAt_const))
    change IsUnit (pr B u (1 + (X - dag B (adc C) X)))
    rw [e2]
    exact ⟨⟨_, _, j1 u, j2 u⟩, rfl⟩
  rw [(emb_G (B := B) C).isInducing.closure_eq_preimage_closure_image, Set.mem_preimage, ← hΦ]
  refine closure_mono ?_ (c.continuousWithinAt.mem_closure_image (dense_B (E := E) (B := B) X))
  rintro _ ⟨_, ⟨b, rfl⟩, rfl⟩
  obtain ⟨b1, b2⟩ := cay b
  refine ⟨_, ⟨jG B C ⟨_, b2⟩, (range_jG_eq_rationalPoints (B := B) (C := C)).le ⟨_, rfl⟩, rfl⟩, ?_⟩
  refine (coe_componentProjection Z h _).trans (congrArg (1 + ·) (Finset.sum_congr rfl fun u _ => ?_))
  beta_reduce
  let f := (pr B u).comp (Algebra.TensorProduct.includeRight (R := E) (A := Ad E) (B := B))
  have : pr B u (1 + ((1 : Ad E) ⊗ₜ[E] b - dag B (adc C) (1 ⊗ₜ b))) = f (1 + (b - star b)) := by
    simp [f, dagger_tmul₂, TensorProduct.tmul_sub, TensorProduct.tmul_add, Algebra.TensorProduct.one_def]
  rw [this, rinv (b := f (1 + (b - star b))⁻¹) (by rw [← map_mul, mul_inv_cancel₀ b1, map_one])
    (by rw [← map_mul, inv_mul_cancel₀ b1, map_one])]
  change singleAdelicAlgebra u (f (2 * (1 + (b - star b))⁻¹ - 1) - 1) = _
  rw [map_sub f, map_mul, map_one, map_ofNat]

theorem dense_G (hS : ∀ w ∈ T, w ∉ S) (h : IsConjugationStablePlaceSet (T : Set (Pl E))) :
    (TrivialComponentsSubgroup B C (T : Set (Pl E))ᶜ : Set (FiniteAdelicUnitaryGroup₄ B C)) ⊆ closure ((RationalPoints B C).map (pj Z h) : Set (FiniteAdelicUnitaryGroup₄ B C)) := by
  intro g hg
  have f : {t : E | ∃ u ∈ T, algebraMap E (Ew E u) t ∈ spectrum (Ew E u) (pr B u g.1.1)}.Finite := by
    refine (T.finite_toSet.biUnion (t := fun u => algebraMap E (Ew E u) ⁻¹'
      spectrum (Ew E u) (pr B u g.1.1)) fun u hu => ?_).subset fun t ⟨u, a, b⟩ => Set.mem_biUnion a b
    refine Set.Finite.preimage (algebraMap E _).injective.injOn ?_
    rw [← AlgEquiv.spectrum_eq (Z.F.ψ u (hS u hu))]
    exact Matrix.finite_spectrum _
  obtain ⟨t, ht, ht'⟩ := u1_inf.exists_notMem_finite f
  have st : ∀ a : E, star (algebraMap E B a) = algebraMap E B (star a) := fun a => by
    rw [Algebra.algebraMap_eq_smul_one, star_smul, star_one, ← Algebra.algebraMap_eq_smul_one]
  have hz : star (algebraMap E B (-star t)) * algebraMap E B (-star t) = 1 := by
    rw [st, ← map_mul, star_neg, star_star, neg_mul_neg, mul_comm, ht, map_one]
  let z := pj Z h (jG B C ⟨_, hz, mul_eq_one_comm.1 hz⟩)
  have zm : z ∈ (RationalPoints B C).map (pj Z h) := ⟨_, (range_jG_eq_rationalPoints (B := B) (C := C)).le ⟨_, rfl⟩, rfl⟩
  have := dense_unit Z hS h (g := z * g) (mul_mem (componentProjection_mem_trivialComponents Z h _) hg) fun u hu => by
    have a : IsUnit (algebraMap (Ew E u) (LocalAlgebraAt B u) (algebraMap E _ t) - pr B u g.1.1) := by
      by_contra a; exact ht' ⟨u, hu, a⟩
    have b : pr B u z.1.1 = algebraMap E _ (-star t) := by
      rw [← coe_unitaryComponent, unitaryComponent_componentProjection_of_mem Z h _ hu]
      exact ((pr B u).comp (Algebra.TensorProduct.includeRight (R := E) (A := Ad E) (B := B))).commutes _
    have t0 : star t ≠ 0 := left_ne_zero_of_mul_eq_one ht
    convert ((Ne.isUnit t0).map (algebraMap E (LocalAlgebraAt B u))).mul a using 1
    rw [← IsScalarTower.algebraMap_apply, mul_sub, ← map_mul, ht, map_one]
    change 1 + pr B u (z.1.1 * g.1.1) = _
    rw [map_mul, b, map_neg, neg_mul, sub_eq_add_neg]
  have k := ((RationalPoints B C).map (pj Z h)).topologicalClosure.mul_mem
    (Subgroup.le_topologicalClosure _ (inv_mem zm)) this
  rwa [inv_mul_cancel_left] at k

end StrongApproximationClosure
end DefiniteUnitaryGroup
end
section

open scoped NumberField TensorProduct Matrix Topology Classical
open IsDedekindDomain NumberField AutomorphyLiftingStatement CharactersWithLocalConditions Filter

set_option linter.unusedSectionVars false
namespace DefiniteUnitaryGroup
namespace StrongApproximationClosure
variable {n : ℕ} {E : Type} [Field E] [NumberField E] [IsCMField E]
  {B : Type} [DivisionRing B] [Algebra E B] [StarRing B] [StarModule E B] [FiniteDimensional E B]
  {C : AdConj E} {S : Finset (Pl E)} (Z : Setup n B C S)

theorem normOne_le_closure_map_arithmeticSubgroup (hO : OpenAt Z) {w : Pl E} (hw : w ∉ S) (hc : conjPlace E w ≠ w) {T : Finset (Pl E)}
    (hS : ∀ u ∈ T, u ∉ S) (h : IsConjugationStablePlaceSet (T : Set (Pl E))) (hW : ∀ u ∈ T, u ∉ ({w, conjPlace E w} : Set (Pl E))) :
    Z.G1 T ≤ ((NormOneArithmeticSubgroup Z (h.union (IsConjugationStablePlaceSet.pair w))).map (pj Z h)).topologicalClosure := by
  refine hO T _ ((RationalPoints B C).map (pj Z h)) (fun u hu => ⟨hS u hu, h u hu⟩)
    (Subgroup.topologicalClosure_minimal _ ?_ (isClosed_normOneSubgroup₄ Z _)) (Subgroup.isClosed_topologicalClosure _)
    (dense_G Z hS h) ?_ (fun u hu => ?_) ?_
  · rintro _ ⟨γ, hγ, rfl⟩
    exact componentProjection_mem_normOne Z h hγ.1.2
  · rintro _ ⟨δ, hδ, rfl⟩
    obtain ⟨N, N0, hN⟩ := pow_conj _ Z.H.K_open Z.H.K_cpt (pj Z (h.union (IsConjugationStablePlaceSet.pair w)).compl δ)
    refine ⟨N, N0, fun x hx => map_mem_closure (f := fun x => pj Z h δ * x ^ N * (pj Z h δ)⁻¹)
      (by fun_prop) hx ?_⟩
    rintro _ ⟨γ, hγ, rfl⟩
    refine ⟨δ * γ ^ N * δ⁻¹, ⟨⟨(RationalPoints B C).mul_mem ((RationalPoints B C).mul_mem hδ
      ((RationalPoints B C).pow_mem hγ.1.1 N)) ((RationalPoints B C).inv_mem hδ),
      (MonoidHom.normal_ker _).conj_mem _ (pow_mem hγ.1.2 N) δ⟩, ?_⟩, by simp⟩
    simpa using hN _ hγ.2
  · refine ((Gm_inf Z hw hc).image (f := prG C u) fun a ha b hb e => ?_).mono ?_
    · exact inv_mul_eq_one.1 (one_of_pr' (w := u) ((RationalPoints B C).mul_mem ((RationalPoints B C).inv_mem ha.1.1) hb.1.1) (by simp [e]))
    · rintro _ ⟨γ, hγ, rfl⟩
      exact ⟨pj Z h γ, ⟨Subgroup.le_topologicalClosure _
        ⟨γ, Gm_mono Z _ _ Set.subset_union_right hγ, rfl⟩,
        (componentProjection_mem_level_iff Z h).2 fun v hv => ((mem_Gm Z _).1 hγ).2 v (hW v hv)⟩, unitaryComponent_componentProjection_of_mem Z h γ hu⟩
  · obtain ⟨X, hX⟩ := cocpt Z h
    refine ⟨X.image (pj Z h), fun x hx => ?_⟩
    obtain ⟨γ, h1, a, h2, k, h3, e⟩ := hX x hx
    exact ⟨pj Z h γ, Subgroup.le_topologicalClosure _ ⟨γ, Gm_mono Z _ _ Set.subset_union_left h1, rfl⟩,
      _, Finset.mem_image_of_mem _ h2, _, componentProjection_mem_level Z h h3, by
        rw [← map_mul, ← map_mul, ← e, componentProjection_eq_self Z h hx.1]⟩

theorem sa (hO : OpenAt Z) : StrongApproximationAway Z := by
  intro w hw hc x hx
  rw [mem_closure_iff_nhds]
  intro V hV
  have c : Continuous fun p : FiniteAdelicUnitaryGroup₄ B C × FiniteAdelicUnitaryGroup₄ B C => x * (p.1 * p.2)⁻¹ := by fun_prop
  obtain ⟨U₁, h1, U₂, h2, hU⟩ := mem_nhds_prod_iff.1
    (c.continuousAt (x := (1, 1)) (by simpa using hV))
  obtain ⟨T', hT'⟩ := exists_finset_trivial_components_mem_nhds_one Z h2
  let T₀ : Finset (Pl E) := T' ∪ (Z.H.ae x.1.1).toFinset
  let T : Finset (Pl E) := (T₀ ∪ T₀.image (conjPlace E)).filter fun u => u ∉ S ∧ u ∉ ({w, conjPlace E w} : Set (Pl E))
  have hSt : IsConjugationStablePlaceSet (S : Set (Pl E)) := fun u hu => (Z.D.spl u hu).2
  have hW := IsConjugationStablePlaceSet.pair w
  have h : IsConjugationStablePlaceSet (T : Set (Pl E)) := fun u hu => by
    obtain ⟨a, b, c⟩ := Finset.mem_filter.1 hu
    refine Finset.mem_filter.2 ⟨?_, hSt.compl u b, hW.compl u c⟩
    rcases Finset.mem_union.1 a with a | a
    · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ a)
    · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 a
      rw [cPl_cPl]; exact Finset.mem_union_left _ hv
  have k := normOne_le_closure_map_arithmeticSubgroup Z hO hw hc (fun u hu => (Finset.mem_filter.1 hu).2.1) h
    (fun u hu => (Finset.mem_filter.1 hu).2.2) (componentProjection_mem_normOne Z h hx)
  have c' : Continuous fun y : FiniteAdelicUnitaryGroup₄ B C => y⁻¹ * pj Z h x := by fun_prop
  obtain ⟨_, e, γ, hγ, rfl⟩ := mem_closure_iff_nhds.1 k _
    (c'.continuousAt (x := pj Z h x) (by simpa using h1))
  obtain ⟨⟨g1, g2⟩, g3⟩ := (mem_Gm Z _).1 hγ
  have n1 : Z.Nrd (γ⁻¹ * x) = 1 := by simp [g2, hx]
  have hg : ∀ u, u ∉ T → u ∉ S → u ∉ ({w, conjPlace E w} : Set (Pl E)) →
      (prG C u (γ⁻¹ * x) : LocalAlgebraAt B u) ∈ Z.F.O u := fun u a b c => by
    rw [map_mul, Units.val_mul]
    refine mul_mem (((mem_Gm Z _).1 (inv_mem hγ)).2 u fun e => e.elim a c) ?_
    by_contra e
    exact a (Finset.mem_filter.2 ⟨Finset.mem_union_left _ (Finset.mem_union_right _
      ((Set.Finite.mem_toFinset _).2 e)), b, c⟩)
  rw [Set.mem_preimage, ← map_inv, ← map_mul] at e
  have ex : x = γ * (γ⁻¹ * x) := by simp
  generalize γ⁻¹ * x = g at *
  have SW : ∀ u ∈ ({w, conjPlace E w} : Set (Pl E)), u ∉ S := by
    rintro u (rfl | rfl); exacts [hw, Z.cS hw]
  let r := (pj Z h g)⁻¹ * ((pj Z hSt g)⁻¹ * (pj Z hW g)⁻¹ * g)
  have hr : ∀ u, prG C u r = if u ∈ T ∨ u ∈ S ∨ u ∈ ({w, conjPlace E w} : Set (Pl E)) then 1 else prG C u g :=
    fun u => by
      simp only [r, map_mul, map_inv, unitaryComponent_componentProjection, Finset.mem_coe]
      by_cases a : u ∈ T
      · simp only [a, (Finset.mem_filter.1 a).2.1, (Finset.mem_filter.1 a).2.2]; simp
      by_cases c : u ∈ ({w, conjPlace E w} : Set (Pl E))
      · simp only [a, c, SW u c]; simp
      by_cases b : u ∈ S <;> simp only [a, b, c] <;> simp
  have hr' : r ∈ U₂ := hT' r ((Z.H.mem_K _).2 fun u => by
      rw [hr]; split_ifs with a
      · exact one_mem _
      · push Not at a; exact hg u a.1 a.2.1 a.2.2) fun u hu => by
    rw [hr, if_pos]
    by_contra! a
    exact a.1 (Finset.mem_filter.2 ⟨Finset.mem_union_left _ (Finset.mem_union_left _ hu), a.2⟩)
  refine ⟨_, hU (Set.mk_mem_prod e hr'), γ, g1, pj Z hW g, mem_Gv'.2 fun u a b => unitaryComponent_componentProjection_of_notMem Z _ _ (by
    simp [a, b]), pj Z hSt g, componentProjection_mem_normOne Z hSt n1, g2, reducedNorm_componentProjection_eq_one Z hW n1, ?_⟩
  simp only [r]
  rw [ex]
  group

end StrongApproximationClosure

theorem tSA (h : OpenSubgroupProperties) : StrongApproximationStatement := fun n E _ _ _ B _ _ _ _ _ C S Z a b => StrongApproximationClosure.sa Z (h n E B C S Z a b)

end DefiniteUnitaryGroup
end
