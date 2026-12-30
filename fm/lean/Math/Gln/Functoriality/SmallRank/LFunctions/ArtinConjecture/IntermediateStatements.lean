import Gln.Functoriality.SmallRank.Statements.ArtinConjecture.Statement
import Gln.ForMathlib.Compatibility.Statements
section
open NumberField IsDedekindDomain
open scoped Pointwise
noncomputable section
namespace ArtinSatoTate
abbrev Pl (F : Type) [Field F] : Type := HeightOneSpectrum (𝓞 F)
section
variable {F L : Type} [Field F] [NumberField F] [Field L] [Algebra F L] {N : ℕ}
def FrobAt.eulerR {v : Pl F} (Φ : FrobAt L v) {V : Type} [AddCommGroup V] [Module ℂ V]
    (τ : Representation ℂ Gal(L/F) V) (x : ℂ) : ℂ :=
  LinearMap.det (1 - x • Representation.toInvariants
    (τ.comp (MulAction.stabilizer Gal(L/F) Φ.P).subtype)
    (Φ.P.inertia (MulAction.stabilizer Gal(L/F) Φ.P)) Φ.σ)
theorem FrobAt.euler_eq {v : Pl F} (Φ : FrobAt L v) (ρ : Gal(L/F) →* GL (Fin N) ℂ) (x : ℂ) :
    Φ.euler ρ x = Φ.eulerR (rep ρ) x := rfl
def IsArtinR {V : Type} [AddCommGroup V] [Module ℂ V] (τ : Representation ℂ Gal(L/F) V) (Λ : ℂ → ℂ) : Prop :=
  ∀ (Φ : ∀ v : Pl F, FrobAt L v) (s : ℂ), 1 < s.re →
    HasProd (fun v => ((Φ v).eulerR τ ((Ideal.absNorm v.asIdeal : ℂ) ^ (-s)))⁻¹) (Λ s)
def FinLev (ρ : Gal(L/F) →* GL (Fin N) ℂ) : Prop :=
  ∃ M : IntermediateField F L, FiniteDimensional F M ∧ ∀ σ ∈ M.fixingSubgroup, ρ σ = 1
def ComplexConjActsByScalars (ρ : Gal(L/F) →* GL (Fin N) ℂ) : Prop :=
  ∀ (φ : L →+* ℂ) (c : Gal(L/F)), ComplexEmbedding.IsConj φ c → ∃ a : ℂ, rep ρ c = a • 1
variable (F L) in
def ArtinFor : Prop := ∀ (N : ℕ) (ρ : Gal(L/F) →* GL (Fin N) ℂ), Continuous ρ → (rep ρ).IsIrreducible → ρ ≠ 1 →
  ComplexConjActsByScalars ρ → ∃ Λ : ℂ → ℂ, Differentiable ℂ Λ ∧ IsArtinLFunction ρ Λ
variable (F L) in
def ComplexConjCentral : Prop := ∀ (φ : L →+* ℂ) (c : Gal(L/F)), ComplexEmbedding.IsConj φ c → c ∈ Subgroup.center Gal(L/F)
end
def ProfiniteHilbertTheory : Prop := ∀ (K M : Type) [Field K] [Field M] [Algebra K M] [IsGalois K M] (P : Ideal (𝓞 M)), P.IsPrime →
  (∀ Q : Ideal (𝓞 M), Q.IsPrime → P.under (𝓞 K) = Q.under (𝓞 K) → ∃ σ : Gal(M/K), Q = σ • P) ∧
  ∀ θ : (𝓞 M ⧸ P) ≃+* (𝓞 M ⧸ P), (∀ a : 𝓞 K, θ (Ideal.Quotient.mk P (algebraMap _ _ a)) =
      Ideal.Quotient.mk P (algebraMap _ _ a)) →
    ∃ σ : Gal(M/K), σ • P = P ∧ ∀ x : 𝓞 M, Ideal.Quotient.mk P (σ • x) = θ (Ideal.Quotient.mk P x)
def OpenKer : Prop := ∀ (F L : Type) [Field F] [NumberField F] [Field L] [Algebra F L] [IsGalois F L] (N : ℕ)
  (ρ : Gal(L/F) →* GL (Fin N) ℂ), (Continuous ρ ↔ FinLev ρ) ∧ (FinLev ρ → Finite ρ.range)
def Indep : Prop := ∀ (F L : Type) [Field F] [NumberField F] [Field L] [Algebra F L] [IsGalois F L]
  (V : Type) [AddCommGroup V] [Module ℂ V] (τ : Representation ℂ Gal(L/F) V) (v : Pl F) (Φ Ψ : FrobAt L v) (x : ℂ),
  Φ.eulerR τ x = Ψ.eulerR τ x
def Infl : Prop := ∀ (F L M : Type) [Field F] [NumberField F] [Field L] [Field M] [Algebra F L] [Algebra F M]
  [Algebra L M] [IsScalarTower F L M] [IsGalois F L] [IsGalois F M] (N : ℕ) (ρ : Gal(L/F) →* GL (Fin N) ℂ)
  (v : Pl F) (Φ : FrobAt M v), ∃ Ψ : FrobAt L v, ∀ x,
    Ψ.euler ρ x = Φ.euler (ρ.comp (AlgEquiv.restrictNormalHom L)) x
def Roots : Prop := ∀ (F L : Type) [Field F] [NumberField F] [Field L] [Algebra F L] (N : ℕ)
  (ρ : Gal(L/F) →* GL (Fin N) ℂ), Finite ρ.range → ∀ (v : Pl F) (Φ : FrobAt L v), ∃ A : Multiset ℂ,
    A.card ≤ N ∧ (∀ a ∈ A, ‖a‖ = 1) ∧ ∀ x, Φ.euler ρ x = (A.map fun a => 1 - a * x).prod
def Hol : Prop := ∀ (F : Type) [Field F] [NumberField F] (N : ℕ) (A : Pl F → Multiset ℂ) (f : ℂ → ℂ) (x₀ : ℝ),
  (∀ v, (A v).card ≤ N ∧ ∀ a ∈ A v, ‖a‖ ≤ 1) → Differentiable ℂ f →
  (∀ s : ℂ, x₀ < s.re → HasProd
    (fun v => ((A v).map fun a => 1 - a * (Ideal.absNorm v.asIdeal : ℂ) ^ (-s)).prod⁻¹) (f s)) →
  ∀ s : ℂ, 1 < s.re → HasProd
    (fun v => ((A v).map fun a => 1 - a * (Ideal.absNorm v.asIdeal : ℂ) ^ (-s)).prod⁻¹) (f s)
def Transp : Prop := ∀ (F L F' L' : Type) [Field F] [NumberField F] [Field L] [Algebra F L] [Field F']
  [NumberField F'] [Field L'] [Algebra F' L'] [IsGalois F L] [IsGalois F' L'] (e : F ≃+* F') (E : L ≃+* L'),
  (∀ a, E (algebraMap F L a) = algebraMap F' L' (e a)) → ArtinFor F' L' → ArtinFor F L
def Up : Prop := ∀ (F L : Type) [Field F] [NumberField F] [Field L] [Algebra F L] [IsGalois F L],
  ArtinFor F (AlgebraicClosure F) → ArtinFor F L
def EulerZ : Prop := ∀ (K : Type) [Field K] [NumberField K] (s : ℂ), 1 < s.re →
  HasProd (fun v : Pl K => (1 - (Ideal.absNorm v.asIdeal : ℂ) ^ (-s))⁻¹) (dedekindZeta K s)
def GaloisClosureStatement : Prop := ∀ (F K : Type) [Field F] [NumberField F] [IsTotallyReal F] [Field K] [NumberField K] [Algebra F K],
  IsTotallyReal K ∨ IsCMField K → ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : Algebra F L) (_ : Algebra K L)
    (_ : IsScalarTower F K L) (_ : IsGalois F L), ComplexConjCentral F L
def Form : Prop := ∀ (F L : Type) [Field F] [NumberField F] [Field L] [Algebra F L] (v : Pl F) (Φ : FrobAt L v)
  (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] (τ : Representation ℂ Gal(L/F) V) (x : ℂ),
  (∀ (V' : Type) [AddCommGroup V'] [Module ℂ V'] (τ' : Representation ℂ Gal(L/F) V') (e : V ≃ₗ[ℂ] V'),
    (∀ g y, e (τ g y) = τ' g (e y)) → Φ.eulerR τ x = Φ.eulerR τ' x) ∧
  (∀ W W' : Subrepresentation τ, IsCompl W.toSubmodule W'.toSubmodule →
    Φ.eulerR τ x = Φ.eulerR W.toRepresentation x * Φ.eulerR W'.toRepresentation x) ∧
  (Module.finrank ℂ V = 1 → (∀ g, τ g = 1) → Φ.eulerR τ x = 1 - x) ∧
  (Module.finrank ℂ V = 0 → Φ.eulerR τ x = 1)
def NoInv : Prop := ∀ (F L : Type) [Field F] [NumberField F] [IsTotallyReal F] [Field L] [NumberField L] [Algebra F L]
  [IsGalois F L], ComplexConjCentral F L → ∀ (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  (τ : Representation ℂ Gal(L/F) V), τ.invariants = ⊥ → ∃ Λ : ℂ → ℂ, Differentiable ℂ Λ ∧ IsArtinR τ Λ
def perm (G X : Type) [Group G] [MulAction G X] : Representation ℂ G (X → ℂ) where
  toFun g := LinearMap.funLeft ℂ ℂ fun x => g⁻¹ • x
  map_one' := by ext; simp
  map_mul' a b := by ext; simp [mul_smul]
def PermDet : Prop := ∀ (D X W : Type) [Group D] [MulAction D X] [Finite X] [Fintype W] (I : Subgroup D) [I.Normal]
  (σ : D) (π : X → W) (f : W → ℕ), Function.Surjective π →
  (∀ x y, π x = π y ↔ ∃ (m : ℕ) (i : I), y = (σ ^ m * i) • x) →
  (∀ x (m : ℕ), (∃ i : I, (σ ^ m * i) • x = x) ↔ f (π x) ∣ m) → ∀ z : ℂ,
  LinearMap.det (1 - z • Representation.toInvariants (perm D X) I σ) = ∏ w, (1 - z ^ f w)
instance embAct (F K L : Type) [Field F] [Field K] [Field L] [Algebra F K] [Algebra F L] :
    MulAction Gal(L/F) (K →ₐ[F] L) where
  smul g j := g.toAlgHom.comp j
  one_smul _ := rfl
  mul_smul _ _ _ := rfl
def pb {F K L : Type} [Field F] [Field K] [Field L] [Algebra F K] [Algebra F L] (j : K →ₐ[F] L) (P : Ideal (𝓞 L)) :
    Ideal (𝓞 K) := P.comap (RingOfIntegers.mapRingHom j.toRingHom)
def PermutationFrobeniusArithmetic : Prop := ∀ (F K L : Type) [Field F] [NumberField F] [Field K] [NumberField K] [Field L] [NumberField L]
  [Algebra F K] [Algebra F L] [Algebra K L] [IsScalarTower F K L] [IsGalois F L] (v : Pl F) (Φ : FrobAt L v),
  (∀ w : Pl K, w.asIdeal.under (𝓞 F) = v.asIdeal ↔ ∃ j : K →ₐ[F] L, pb j Φ.P = w.asIdeal) ∧
  (∀ j : K →ₐ[F] L, ∃ w : Pl K, pb j Φ.P = w.asIdeal) ∧
  (∀ j j' : K →ₐ[F] L, pb j Φ.P = pb j' Φ.P ↔
    ∃ (m : ℕ) (i : Gal(L/F)), i ∈ Φ.P.inertia Gal(L/F) ∧ j' = ((Φ.σ : Gal(L/F)) ^ m * i) • j) ∧
  ∀ (j : K →ₐ[F] L) (f : ℕ), Ideal.absNorm (pb j Φ.P) = Ideal.absNorm v.asIdeal ^ f → ∀ m : ℕ,
    ((∃ i ∈ Φ.P.inertia Gal(L/F), ((Φ.σ : Gal(L/F)) ^ m * i) • j = j) ↔ f ∣ m)
def DedekindZetaEqInducedL : Prop := ∀ (F K L : Type) [Field F] [NumberField F] [Field K] [NumberField K] [Field L] [NumberField L]
  [Algebra F K] [Algebra F L] [Algebra K L] [IsScalarTower F K L] [IsGalois F L],
  IsArtinR (perm Gal(L/F) (K →ₐ[F] L)) (dedekindZeta K) ∧
    Module.finrank ℂ (perm Gal(L/F) (K →ₐ[F] L)).invariants = 1
end ArtinSatoTate
end
end
section
open NumberField IsDedekindDomain
open scoped Pointwise
noncomputable section
namespace ArtinSatoTate
namespace ArtinFormalism₃

theorem det_of_intertw {M N : Type} [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]
    (e : M ≃ₗ[ℂ] N) (f : M →ₗ[ℂ] M) (g : N →ₗ[ℂ] N) (h : ∀ y, e (f y) = g (e y)) :
    LinearMap.det f = LinearMap.det g := by
  rw [← LinearMap.det_conj f e]
  congr 1
  ext y
  simp [h]

variable {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V] (S : Subgroup G) [S.Normal]

def invEquiv {V' : Type} [AddCommGroup V'] [Module ℂ V'] (ρ : Representation ℂ G V)
    (ρ' : Representation ℂ G V') (e : V ≃ₗ[ℂ] V') (h : ∀ g y, e (ρ g y) = ρ' g (e y)) :
    Representation.invariants (ρ.comp S.subtype) ≃ₗ[ℂ] Representation.invariants (ρ'.comp S.subtype) where
  toFun y := ⟨e y.1, fun s => by
    have := y.2 s
    change ρ' (s : G) (e y.1) = e y.1
    rw [← h]
    exact congrArg e this⟩
  map_add' a b := by ext; simp
  map_smul' c a := by ext; simp
  invFun y := ⟨e.symm y.1, fun s => by
    have := y.2 s
    change ρ (s : G) (e.symm y.1) = e.symm y.1
    apply e.injective
    rw [h]
    simpa using this⟩
  left_inv a := by ext; simp
  right_inv a := by ext; simp

theorem det_iso {V' : Type} [AddCommGroup V'] [Module ℂ V'] (ρ : Representation ℂ G V)
    (ρ' : Representation ℂ G V') (e : V ≃ₗ[ℂ] V') (h : ∀ g y, e (ρ g y) = ρ' g (e y)) (σ : G) (x : ℂ) :
    LinearMap.det (1 - x • Representation.toInvariants ρ S σ) =
      LinearMap.det (1 - x • Representation.toInvariants ρ' S σ) := by
  refine det_of_intertw (invEquiv S ρ ρ' e h) _ _ fun y => ?_
  apply Subtype.ext
  change e (y.1 - x • ρ σ y.1) = (e y.1) - x • ρ' σ (e y.1)
  rw [map_sub, map_smul, h]

omit [S.Normal] in
theorem inv_coe {ρ : Representation ℂ G V} {A : Submodule ℂ V} {ρA : Representation ℂ G A}
    (hA : ∀ g y, ((ρA g y : A) : V) = ρ g y) (a : Representation.invariants (ρA.comp S.subtype))
    (s : S) : ρ (s : G) (a.1 : V) = a.1 := by
  rw [← hA]
  exact congrArg Subtype.val (a.2 s)

theorem det_sum [FiniteDimensional ℂ V] (ρ : Representation ℂ G V) (A B : Submodule ℂ V)
    (hAB : IsCompl A B) (ρA : Representation ℂ G A) (ρB : Representation ℂ G B)
    (hA : ∀ g y, ((ρA g y : A) : V) = ρ g y) (hB : ∀ g y, ((ρB g y : B) : V) = ρ g y)
    (σ : G) (x : ℂ) :
    LinearMap.det (1 - x • Representation.toInvariants ρ S σ) =
      LinearMap.det (1 - x • Representation.toInvariants ρA S σ) *
        LinearMap.det (1 - x • Representation.toInvariants ρB S σ) := by
  let m : (Representation.invariants (ρA.comp S.subtype) ×
      Representation.invariants (ρB.comp S.subtype)) →ₗ[ℂ]
      Representation.invariants (ρ.comp S.subtype) :=
    { toFun := fun p => ⟨(p.1.1 : V) + (p.2.1 : V), fun s => by
        change ρ (s : G) ((p.1.1 : V) + (p.2.1 : V)) = _
        rw [map_add, inv_coe S hA, inv_coe S hB]⟩
      map_add' := fun a b => by
        apply Subtype.ext
        simp only [Prod.fst_add, Prod.snd_add, Submodule.coe_add]
        abel
      map_smul' := fun c a => by
        apply Subtype.ext
        simp [smul_add] }
  have hm : ∀ p, ((m p).1 : V) = (p.1.1 : V) + (p.2.1 : V) := fun _ => rfl
  have bij : Function.Bijective m := by
    constructor
    · rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      intro p hp
      have h0 : (p.1.1 : V) + (p.2.1 : V) = 0 := by rw [← hm, hp]; rfl
      have h1 : (p.1.1 : V) ∈ B := by
        rw [eq_neg_of_add_eq_zero_left h0]
        exact B.neg_mem p.2.1.2
      have h2 : (p.1.1 : V) = 0 := by
        have := hAB.disjoint.le_bot (Submodule.mem_inf.mpr ⟨p.1.1.2, h1⟩)
        simpa using this
      have h3 : (p.2.1 : V) = 0 := by rw [h2, zero_add] at h0; exact h0
      exact Prod.ext (Subtype.ext (Subtype.ext h2)) (Subtype.ext (Subtype.ext h3))
    · intro y
      have hy : y.1 ∈ A ⊔ B := by rw [hAB.sup_eq_top]; trivial
      obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp hy
      have key : ∀ s : S, ρ (s : G) a = a ∧ ρ (s : G) b = b := by
        intro s
        have hy' : ρ (s : G) y.1 = y.1 := y.2 s
        rw [← hab, map_add] at hy'
        have hsa : ρ (s : G) a ∈ A := by
          rw [← hA (s : G) ⟨a, ha⟩]; exact Subtype.coe_prop _
        have hsb : ρ (s : G) b ∈ B := by
          rw [← hB (s : G) ⟨b, hb⟩]; exact Subtype.coe_prop _
        have e1 : ρ (s : G) a - a = b - ρ (s : G) b := by
          rw [sub_eq_sub_iff_add_eq_add, hy', add_comm]
        have h4 : ρ (s : G) a - a ∈ A ⊓ B :=
          Submodule.mem_inf.mpr ⟨A.sub_mem hsa ha, e1 ▸ B.sub_mem hb hsb⟩
        have h5 : ρ (s : G) a - a = 0 := by
          have := hAB.disjoint.le_bot h4
          simpa using this
        have h6 : b - ρ (s : G) b = 0 := by rw [← e1]; exact h5
        exact ⟨sub_eq_zero.mp h5, (sub_eq_zero.mp h6).symm⟩
      refine ⟨(⟨⟨a, ha⟩, fun s => Subtype.ext ?_⟩, ⟨⟨b, hb⟩, fun s => Subtype.ext ?_⟩), Subtype.ext hab⟩
      · exact (hA (s : G) ⟨a, ha⟩).trans (key s).1
      · exact (hB (s : G) ⟨b, hb⟩).trans (key s).2
  rw [← LinearMap.det_prodMap]
  symm
  refine det_of_intertw (LinearEquiv.ofBijective m bij) _ _ fun p => ?_
  apply Subtype.ext
  change ((m _).1 : V) = (p.1.1 : V) + (p.2.1 : V) - x • ρ σ ((p.1.1 : V) + (p.2.1 : V))
  rw [hm, map_add, smul_add]
  change ((p.1.1 : V) - x • ((ρA σ p.1.1 : A) : V)) + ((p.2.1 : V) - x • ((ρB σ p.2.1 : B) : V)) = _
  rw [hA, hB]
  abel

theorem det_triv [FiniteDimensional ℂ V] (ρ : Representation ℂ G V) (hV : Module.finrank ℂ V = 1)
    (h : ∀ g, ρ g = 1) (σ : G) (x : ℂ) :
    LinearMap.det (1 - x • Representation.toInvariants ρ S σ) = 1 - x := by
  have htop : Representation.invariants (ρ.comp S.subtype) = ⊤ := by
    ext y
    simp only [Submodule.mem_top, iff_true]
    intro s
    change ρ (s : G) y = y
    rw [h]; rfl
  have hf : Module.finrank ℂ (Representation.invariants (ρ.comp S.subtype)) = 1 := by
    rw [htop, finrank_top, hV]
  have e : (1 - x • Representation.toInvariants ρ S σ) =
      (1 - x) • (1 : Module.End ℂ (Representation.invariants (ρ.comp S.subtype))) := by
    ext y
    change (y.1 : V) - x • ρ σ y.1 = (1 - x) • (y.1 : V)
    rw [h, sub_smul, one_smul]; rfl
  rw [e, LinearMap.det_smul, hf, pow_one, map_one, mul_one]

end ArtinFormalism₃

theorem form : Form := by
  intro F L _ _ _ _ v Φ V _ _ _ τ x
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro V' _ _ τ' e h
    exact ArtinFormalism₃.det_iso (Φ.P.inertia (MulAction.stabilizer Gal(L/F) Φ.P))
      (τ.comp (MulAction.stabilizer Gal(L/F) Φ.P).subtype)
      (τ'.comp (MulAction.stabilizer Gal(L/F) Φ.P).subtype) e (fun g y => h g y) Φ.σ x
  · intro W W' hW
    exact ArtinFormalism₃.det_sum _ _ _ _ hW _ _ (fun _ _ => rfl) (fun _ _ => rfl) _ _
  · intro h1 h2
    exact ArtinFormalism₃.det_triv (Φ.P.inertia (MulAction.stabilizer Gal(L/F) Φ.P))
      (τ.comp (MulAction.stabilizer Gal(L/F) Φ.P).subtype) h1 (fun g => h2 g) Φ.σ x
  · intro h0
    exact LinearMap.det_eq_one_of_finrank_eq_zero
      (by
        have : Subsingleton V := Module.finrank_zero_iff.mp h0
        exact Module.finrank_zero_of_subsingleton) _

end ArtinSatoTate
end
end
section
open NumberField IntermediateField
noncomputable section
namespace ArtinSatoTate
namespace Cl

theorem conj_comm {F K L : Type} [Field F] [Field K] [Field L] [Algebra F K] [Algebra F L]
    (κ : K → K) (hκ : ∀ (ψ : K →+* ℂ) (x : K), star (ψ x) = ψ (κ x)) (φ : L →+* ℂ) (c : Gal(L/F))
    (h : ComplexEmbedding.IsConj φ c) (j : K →ₐ[F] L) (x : K) : c (j x) = j (κ x) := by
  apply φ.injective
  rw [h.eq]
  exact hκ (φ.comp (j : K →+* L)) x

theorem complexConjCentral_of_generated {F K L : Type} [Field F] [NumberField F] [Field K] [Field L] [Algebra F K] [Algebra F L]
    (κ : K → K) (hκ : ∀ (ψ : K →+* ℂ) (x : K), star (ψ x) = ψ (κ x))
    (hgen : ∀ M : IntermediateField F L, (∀ (j : K →ₐ[F] L) (x : K), j x ∈ M) → M = ⊤) : ComplexConjCentral F L := by
  intro φ c h
  rw [Subgroup.mem_center_iff]
  intro τ
  let a : L →ₐ[F] L := ((τ * c : Gal(L/F)) : L →ₐ[F] L)
  let b : L →ₐ[F] L := ((c * τ : Gal(L/F)) : L →ₐ[F] L)
  let M : IntermediateField F L := (AlgHom.equalizer a b).toIntermediateField (fun x hx => by
    have hx' : a x = b x := hx
    show a x⁻¹ = b x⁻¹
    rw [map_inv₀, map_inv₀, hx'])
  have hM : M = ⊤ := hgen M (fun j x => by
    show τ (c (j x)) = c (τ (j x))
    rw [conj_comm κ hκ φ c h j x]
    exact (conj_comm κ hκ φ c h (τ.toAlgHom.comp j) x).symm)
  ext y
  have hy : y ∈ M := hM ▸ IntermediateField.mem_top
  exact hy

theorem gen (F K A : Type) [Field F] [Field K] [Field A] [Algebra F K] [Algebra F A]
    (M : IntermediateField F (normalClosure F K A))
    (h : ∀ (j : K →ₐ[F] normalClosure F K A) (x : K), j x ∈ M) : M = ⊤ := by
  have hle : normalClosure F K A ≤ M.map (normalClosure F K A).val := by
    refine (normalClosure_def F K A).le.trans (iSup_le fun f => ?_)
    rintro _ ⟨x, rfl⟩
    let j : K →ₐ[F] normalClosure F K A :=
      f.codRestrict (normalClosure F K A).toSubalgebra
        (fun x => f.fieldRange_le_normalClosure ⟨x, rfl⟩)
    exact ⟨j x, h j x, rfl⟩
  rw [eq_top_iff]
  intro y _
  obtain ⟨z, hz, e⟩ := hle y.2
  have hzy : z = y := Subtype.ext e
  exact hzy ▸ hz

theorem exists_conj (K : Type) [Field K] [NumberField K] (hK : IsTotallyReal K ∨ IsCMField K) :
    ∃ κ : K → K, ∀ (ψ : K →+* ℂ) (x : K), star (ψ x) = ψ (κ x) := by
  rcases hK with hK | hK
  · exact ⟨id, fun ψ x => RingHom.congr_fun
      (ComplexEmbedding.isReal_iff.mp (IsTotallyReal.complexEmbedding_isReal ψ)) x⟩
  · exact ⟨IsCMField.complexConj K, fun ψ x => (IsCMField.complexEmbedding_complexConj K ψ x).symm⟩

end Cl

theorem galoisClosureStatement_holds : GaloisClosureStatement := by
  intro F K _ _ _ _ _ _ hK
  obtain ⟨κ, hκ⟩ := Cl.exists_conj K hK
  have hfin : FiniteDimensional F K := Module.Finite.of_restrictScalars_finite ℚ F K
  have halg : Algebra.IsAlgebraic F (AlgebraicClosure K) := Algebra.IsAlgebraic.trans F K _
  have hcl : IsAlgClosure F (AlgebraicClosure K) := ⟨inferInstance, halg⟩
  have hnorm : Normal F (AlgebraicClosure K) := IsAlgClosure.normal F _
  have hfinL : FiniteDimensional F (normalClosure F K (AlgebraicClosure K)) := inferInstance
  have hfinQ : FiniteDimensional ℚ (normalClosure F K (AlgebraicClosure K)) := Module.Finite.trans F _
  let iK : K →+* normalClosure F K (AlgebraicClosure K) :=
    ((IsScalarTower.toAlgHom F K (AlgebraicClosure K)).codRestrict
      (normalClosure F K (AlgebraicClosure K)).toSubalgebra
      (fun x => (IsScalarTower.toAlgHom F K (AlgebraicClosure K)).fieldRange_le_normalClosure
        ⟨x, rfl⟩)).toRingHom
  let aK : Algebra K (normalClosure F K (AlgebraicClosure K)) := iK.toAlgebra
  have hnf : NumberField (normalClosure F K (AlgebraicClosure K)) := ⟨⟩
  have htow : IsScalarTower F K (normalClosure F K (AlgebraicClosure K)) :=
    IsScalarTower.of_algebraMap_eq fun x => Subtype.ext (IsScalarTower.algebraMap_apply F K _ x)
  have hgal : IsGalois F (normalClosure F K (AlgebraicClosure K)) := IsGalois.mk
  exact ⟨normalClosure F K (AlgebraicClosure K), inferInstance, hnf, inferInstance, aK, htow, hgal,
    Cl.complexConjCentral_of_generated κ hκ (Cl.gen F K _)⟩

end ArtinSatoTate

end
end
section
open NumberField IsDedekindDomain
open scoped Pointwise
noncomputable section
namespace ArtinSatoTate
namespace FrobeniusIndependence

section Rep
variable {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V]

theorem det_eq (τ : Representation ℂ G V) (A B : Subgroup G) (IA : Subgroup A) (IB : Subgroup B)
    [IA.Normal] [IB.Normal] (a : A) (b : B) (g : G)
    (h1 : ∀ i : B, i ∈ IB → ∃ i' : A, i' ∈ IA ∧ (i : G) * g = g * i')
    (h2 : ∀ i : A, i ∈ IA → ∃ i' : B, i' ∈ IB ∧ (i : G) * g⁻¹ = g⁻¹ * i')
    (h3 : ∃ j : A, j ∈ IA ∧ (b : G) * g = g * a * j) (x : ℂ) :
    LinearMap.det (1 - x • Representation.toInvariants (τ.comp A.subtype) IA a) =
      LinearMap.det (1 - x • Representation.toInvariants (τ.comp B.subtype) IB b) := by
  have fixA : ∀ (w : Representation.invariants ((τ.comp A.subtype).comp IA.subtype)) (i : A),
      i ∈ IA → τ (i : G) (w : V) = w := fun w i hi => w.2 ⟨i, hi⟩
  have fixB : ∀ (w : Representation.invariants ((τ.comp B.subtype).comp IB.subtype)) (i : B),
      i ∈ IB → τ (i : G) (w : V) = w := fun w i hi => w.2 ⟨i, hi⟩
  have m1 : ∀ w : Representation.invariants ((τ.comp A.subtype).comp IA.subtype),
      τ g (w : V) ∈ Representation.invariants ((τ.comp B.subtype).comp IB.subtype) := by
    rintro w ⟨i, hi⟩
    obtain ⟨i', hi', e⟩ := h1 i hi
    show τ (i : G) (τ g (w : V)) = τ g (w : V)
    rw [← Module.End.mul_apply, ← map_mul, e, map_mul, Module.End.mul_apply, fixA w i' hi']
  have m2 : ∀ w : Representation.invariants ((τ.comp B.subtype).comp IB.subtype),
      τ g⁻¹ (w : V) ∈ Representation.invariants ((τ.comp A.subtype).comp IA.subtype) := by
    rintro w ⟨i, hi⟩
    obtain ⟨i', hi', e⟩ := h2 i hi
    show τ (i : G) (τ g⁻¹ (w : V)) = τ g⁻¹ (w : V)
    rw [← Module.End.mul_apply, ← map_mul, e, map_mul, Module.End.mul_apply, fixB w i' hi']
  have gg : ∀ y : V, τ g (τ g⁻¹ y) = y := fun y => by
    rw [← Module.End.mul_apply, ← map_mul]; simp
  have gg' : ∀ y : V, τ g⁻¹ (τ g y) = y := fun y => by
    rw [← Module.End.mul_apply, ← map_mul]; simp
  let e : Representation.invariants ((τ.comp A.subtype).comp IA.subtype) ≃ₗ[ℂ]
      Representation.invariants ((τ.comp B.subtype).comp IB.subtype) :=
    { toFun := fun w => ⟨τ g w, m1 w⟩
      map_add' := fun u w => Subtype.ext (by simp)
      map_smul' := fun c w => Subtype.ext (by simp)
      invFun := fun w => ⟨τ g⁻¹ w, m2 w⟩
      left_inv := fun w => Subtype.ext (gg' _)
      right_inv := fun w => Subtype.ext (gg _) }
  rw [← LinearMap.det_conj (1 - x • Representation.toInvariants (τ.comp A.subtype) IA a) e]
  congr 1
  apply LinearMap.ext
  intro w
  apply Subtype.ext
  obtain ⟨j, hj, ej⟩ := h3
  have hb : τ (b : G) (w : V) = τ g (τ (a : G) (τ g⁻¹ (w : V))) := by
    have eb : (b : G) = g * a * j * g⁻¹ := eq_mul_inv_of_mul_eq ej
    have hjw : τ (j : G) (τ g⁻¹ (w : V)) = τ g⁻¹ (w : V) := fixA ⟨_, m2 w⟩ j hj
    rw [eb]
    simp only [map_mul, Module.End.mul_apply]
    rw [hjw]
  show τ g (τ g⁻¹ (w : V) - x • τ (a : G) (τ g⁻¹ (w : V))) = (w : V) - x • τ (b : G) (w : V)
  rw [hb, map_sub, map_smul, gg]

end Rep

section Act
variable {G R : Type} [Group G] [CommRing R] [MulSemiringAction G R]

theorem conj_stab {P Q : Ideal R} {g s : G} (hQ : Q = g • P) (hs : s • Q = Q) :
    (g⁻¹ * s * g) • P = P := by
  rw [mul_smul, mul_smul, ← hQ, hs, hQ, inv_smul_smul]

theorem conj_inert {P Q : Ideal R} {g s : G} (hQ : Q = g • P) (hs : ∀ x : R, s • x - x ∈ Q) (x : R) :
    (g⁻¹ * s * g) • x - x ∈ P := by
  have h := hs (g • x)
  rw [hQ, Ideal.mem_pointwise_smul_iff_inv_smul_mem, smul_sub, inv_smul_smul] at h
  simpa [mul_smul] using h

theorem frobenius_conj_mem_inertia {P Q : Ideal R} {g a b : G} (q : ℕ) (hQ : Q = g • P) (ha : a • P = P)
    (hA : ∀ x : R, a • x - x ^ q ∈ P) (hB : ∀ y : R, b • y - y ^ q ∈ Q) (x : R) :
    (a⁻¹ * (g⁻¹ * b * g)) • x - x ∈ P := by
  have h := hB (g • x)
  rw [hQ, Ideal.mem_pointwise_smul_iff_inv_smul_mem, smul_sub, smul_pow', inv_smul_smul] at h
  have h2 : g⁻¹ • b • g • x - a • x ∈ P := by
    have := sub_mem h (hA x)
    simpa using this
  have h3 : g⁻¹ • b • g • x - a • x ∈ a • P := by rw [ha]; exact h2
  rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem, smul_sub, inv_smul_smul] at h3
  simpa [mul_smul] using h3

end Act
end FrobeniusIndependence

theorem indep (h : ProfiniteHilbertTheory) : Indep := by
  intro F L _ _ _ _ _ V _ _ τ v Φ Ψ x
  obtain ⟨g, hg⟩ := (h F L Φ.P Φ.prime).1 Ψ.P Ψ.prime
    (by rw [← Φ.lies.over, ← Ψ.lies.over])
  have hg' : Φ.P = g⁻¹ • Ψ.P := by rw [hg, inv_smul_smul]
  refine FrobeniusIndependence.det_eq τ _ _ _ _ Φ.σ Ψ.σ g ?_ ?_ ?_ x
  · intro i hi
    refine ⟨⟨g⁻¹ * i * g, FrobeniusIndependence.conj_stab hg i.2⟩, ?_, by simp [mul_assoc]⟩
    exact fun y => FrobeniusIndependence.conj_inert hg (fun z => hi z) y
  · intro i hi
    refine ⟨⟨g * i * g⁻¹, ?_⟩, ?_, by simp [mul_assoc]⟩
    · simpa using FrobeniusIndependence.conj_stab (g := g⁻¹) hg' i.2
    · intro y
      simpa using FrobeniusIndependence.conj_inert (g := g⁻¹) hg' (fun z => hi z) y
  · refine ⟨Φ.σ⁻¹ * ⟨g⁻¹ * Ψ.σ * g, FrobeniusIndependence.conj_stab hg Ψ.σ.2⟩, ?_, by simp [mul_assoc]⟩
    exact fun y => FrobeniusIndependence.frobenius_conj_mem_inertia (Ideal.absNorm v.asIdeal) hg Φ.σ.2 Φ.frob Ψ.frob y

end ArtinSatoTate
end
end
section
open NumberField IsDedekindDomain
open scoped Pointwise
noncomputable section
namespace ArtinSatoTate
namespace Inflation₂
variable {F L M : Type} [Field F] [NumberField F] [Field L] [Field M] [Algebra F L] [Algebra F M]
  [Algebra L M] [IsScalarTower F L M] [IsGalois F L] [IsGalois F M]

variable (F L M) in
abbrev res : Gal(M/F) →* Gal(L/F) := AlgEquiv.restrictNormalHom L

theorem res_smul (g : Gal(M/F)) (x : 𝓞 L) :
    algebraMap (𝓞 L) (𝓞 M) (res F L M g • x) = g • algebraMap (𝓞 L) (𝓞 M) x := by
  apply RingOfIntegers.ext
  exact AlgEquiv.restrictNormal_commutes g L (x : L)

theorem under_smul (g : Gal(M/F)) (P : Ideal (𝓞 M)) :
    (g • P).under (𝓞 L) = res F L M g • P.under (𝓞 L) := by
  ext x
  rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem, Ideal.under_def, Ideal.mem_comap, Ideal.mem_comap,
    Ideal.mem_pointwise_smul_iff_inv_smul_mem, ← map_inv, res_smul]

theorem res_scalar (t : Gal(M/L)) : res F L M (t.restrictScalars F) = 1 := by
  ext y
  apply (algebraMap L M).injective
  have h := AlgEquiv.restrictNormal_commutes (t.restrictScalars F) L y
  exact h.trans (t.commutes y)

theorem exists_decomposition_lift₂ (hP : ProfiniteHilbertTheory) (P : Ideal (𝓞 M)) [hp : P.IsPrime] (h : Gal(L/F))
    (hh : h • P.under (𝓞 L) = P.under (𝓞 L)) :
    ∃ g : Gal(M/F), g • P = P ∧ res F L M g = h := by
  haveI := IsGalois.tower_top_of_isGalois F L M
  obtain ⟨g0, rfl⟩ := AlgEquiv.restrictNormalHom_surjective (F := F) (K₁ := L) (E := M) h
  obtain ⟨t, ht⟩ := (hP L M P hp).1 (g0 • P) inferInstance (by rw [under_smul, hh])
  refine ⟨(t.restrictScalars F)⁻¹ * g0, ?_, ?_⟩
  · rw [mul_smul, ht]
    exact inv_smul_smul (t.restrictScalars F) P
  · rw [map_mul, map_inv, res_scalar]; simp

theorem exists_inertia_lift_inv (hP : ProfiniteHilbertTheory) (P : Ideal (𝓞 M)) [hp : P.IsPrime] (u : Gal(M/F)) (hu : u • P = P)
    (hi : ∀ a : 𝓞 L, res F L M u • a - a ∈ P.under (𝓞 L)) :
    ∃ g : Gal(M/F), (∀ x : 𝓞 M, g • x - x ∈ P) ∧ res F L M g = (res F L M u)⁻¹ := by
  haveI := IsGalois.tower_top_of_isGalois F L M
  let θ : (𝓞 M ⧸ P) ≃+* (𝓞 M ⧸ P) :=
    Ideal.quotientEquiv P P (MulSemiringAction.toRingEquiv Gal(M/F) (𝓞 M) u) hu.symm
  have hθ : ∀ x, θ (Ideal.Quotient.mk P x) = Ideal.Quotient.mk P (u • x) := fun x => rfl
  obtain ⟨t, -, ht⟩ := (hP L M P hp).2 θ (fun a => by
    rw [hθ, ← res_smul (F := F), Ideal.Quotient.eq, ← map_sub]
    exact hi a)
  refine ⟨t.restrictScalars F * u⁻¹, fun x => ?_, ?_⟩
  · have h := ht (u⁻¹ • x)
    rw [hθ, smul_inv_smul] at h
    exact Ideal.Quotient.eq.mp h
  · rw [map_mul, map_inv, res_scalar, one_mul]

def resFrob {v : Pl F} (Φ : FrobAt M v) : FrobAt L v where
  P := Φ.P.under (𝓞 L)
  prime := haveI := Φ.prime; Ideal.IsPrime.under _ _
  lies := ⟨by rw [Ideal.under_under]; exact Φ.lies.over⟩
  σ := ⟨res F L M Φ.σ, by
    have h : (Φ.σ : Gal(M/F)) • Φ.P = Φ.P := Φ.σ.2
    show res F L M Φ.σ • Φ.P.under (𝓞 L) = _
    rw [← under_smul, h]⟩
  frob x := by
    show algebraMap (𝓞 L) (𝓞 M) (res F L M Φ.σ • x - x ^ Ideal.absNorm v.asIdeal) ∈ Φ.P
    rw [map_sub, map_pow, res_smul]
    exact Φ.frob _

theorem lift_inertia (hP : ProfiniteHilbertTheory) (P : Ideal (𝓞 M)) [hp : P.IsPrime] (h : Gal(L/F))
    (hh : ∀ a : 𝓞 L, h • a - a ∈ P.under (𝓞 L)) (hs : h • P.under (𝓞 L) = P.under (𝓞 L)) :
    ∃ g : Gal(M/F), (∀ x : 𝓞 M, g • x - x ∈ P) ∧ res F L M g = h := by
  have hs' : h⁻¹ • P.under (𝓞 L) = P.under (𝓞 L) := by
    conv_lhs => rw [← hs]
    exact inv_smul_smul _ _
  obtain ⟨u, hu, rfl'⟩ := exists_decomposition_lift₂ (M := M) hP P h⁻¹ hs'
  obtain ⟨g, hg, hg'⟩ := exists_inertia_lift_inv hP P u hu (fun a => by
    rw [rfl']
    have h1 := hh (h⁻¹ • a)
    rw [smul_inv_smul] at h1
    have h2 := (P.under (𝓞 L)).neg_mem h1
    rwa [neg_sub] at h2)
  exact ⟨g, hg, by rw [hg', rfl', inv_inv]⟩

theorem det_eq {V : Type} [AddCommGroup V] [Module ℂ V] (W W' : Submodule ℂ V) (e : W = W')
    (f : W →ₗ[ℂ] W) (g : W' →ₗ[ℂ] W')
    (h : ∀ y (a : y ∈ W) (b : y ∈ W'), (f ⟨y, a⟩ : V) = g ⟨y, b⟩) :
    LinearMap.det f = LinearMap.det g := by
  subst e
  have : f = g := LinearMap.ext fun y => Subtype.ext (h y y.2 y.2)
  rw [this]

theorem euler_res (hP : ProfiniteHilbertTheory) {N : ℕ} {v : Pl F} (Φ : FrobAt M v) (ρ : Gal(L/F) →* GL (Fin N) ℂ)
    (x : ℂ) : (resFrob (L := L) Φ).euler ρ x = Φ.euler (ρ.comp (AlgEquiv.restrictNormalHom L)) x := by
  haveI := Φ.prime
  unfold FrobAt.euler
  refine det_eq _ _ ?_ _ _ ?_
  · ext y
    simp only [Representation.mem_invariants]
    constructor
    · intro hy i
      have hs : res F L M i.1.1 • Φ.P.under (𝓞 L) = Φ.P.under (𝓞 L) := by
        have h : (i.1.1 : Gal(M/F)) • Φ.P = Φ.P := i.1.2
        rw [← under_smul, h]
      refine hy ⟨⟨res F L M i.1.1, hs⟩, fun a => ?_⟩
      show algebraMap (𝓞 L) (𝓞 M) (res F L M i.1.1 • a - a) ∈ Φ.P
      rw [map_sub, res_smul]
      exact i.2 _
    · intro hy i
      obtain ⟨g, hg, hg'⟩ := lift_inertia hP Φ.P i.1.1 i.2 i.1.2
      have h1 := hy ⟨⟨g, Ideal.inertia_le_stabilizer Φ.P hg⟩, hg⟩
      show rep ρ i.1.1 y = y
      rw [← hg']
      exact h1
  · intro y a b
    rfl
end Inflation₂

theorem infl (h : ProfiniteHilbertTheory) : Infl := by
  intro F L M _ _ _ _ _ _ _ _ _ _ N ρ v Φ
  exact ⟨Inflation₂.resFrob Φ, fun x => Inflation₂.euler_res h Φ ρ x⟩
end ArtinSatoTate
end
end
section
open NumberField IsDedekindDomain
open scoped Pointwise
noncomputable section
namespace ArtinSatoTate
namespace ProfiniteGaloisAction
variable (K M : Type) [Field K] [Field M] [Algebra K M]

theorem smulComm : SMulCommClass Gal(M/K) (𝓞 K) (𝓞 M) := ⟨fun g a b => by
  apply RingOfIntegers.ext
  change g ((algebraMap (𝓞 K) (𝓞 M) a : M) * (b : M)) = (algebraMap (𝓞 K) (𝓞 M) a : M) * g (b : M)
  rw [map_mul]
  congr 1
  exact g.commutes (a : K)⟩

theorem inv [IsGalois K M] : Algebra.IsInvariant (𝓞 K) (𝓞 M) Gal(M/K) := ⟨fun b hb => by
  have h : (b : M) ∈ (⊥ : IntermediateField K M) :=
    (InfiniteGalois.mem_bot_iff_fixed _).2 fun f => congrArg (fun y : 𝓞 M => (y : M)) (hb f)
  obtain ⟨a, ha⟩ := IntermediateField.mem_bot.1 h
  have ai : IsIntegral ℤ a :=
    (CompatibilityTheory.isIntegral_algebraMap_iff (algebraMap K M).injective).1 (ha ▸ b.2)
  exact ⟨(⟨a, ai⟩ : integralClosure ℤ K), RingOfIntegers.ext ha⟩⟩

theorem stabOpen [IsGalois K M] (x : 𝓞 M) : IsOpen (MulAction.stabilizer Gal(M/K) x : Set Gal(M/K)) := by
  have h : (MulAction.stabilizer Gal(M/K) x : Set Gal(M/K)) =
      MulAction.stabilizer Gal(M/K) (x : M) := by
    ext g
    exact ⟨fun h => congrArg (fun y : 𝓞 M => (y : M)) h, fun h => RingOfIntegers.ext h⟩
  rw [h]
  exact stabilizer_isOpen_of_isIntegral _

end ProfiniteGaloisAction

theorem profiniteHilbertTheory_holds : ProfiniteHilbertTheory := by
  intro K M _ _ _ _ P hP
  let _ : TopologicalSpace (𝓞 M) := ⊥
  have : DiscreteTopology (𝓞 M) := ⟨rfl⟩
  have := ProfiniteGaloisAction.smulComm K M
  have := ProfiniteGaloisAction.inv K M
  have : ContinuousSMul Gal(M/K) (𝓞 M) :=
    continuousSMul_iff_stabilizer_isOpen.2 (ProfiniteGaloisAction.stabOpen K M)
  refine ⟨fun Q hQ h => ?_, fun θ hθ => ?_⟩
  · exact Algebra.IsInvariant.exists_smul_of_under_eq_of_profinite (A := 𝓞 K) (G := Gal(M/K)) P Q h
  · let p := P.under (𝓞 K)
    have : P.LiesOver p := ⟨rfl⟩
    let σ : (𝓞 M ⧸ P) ≃ₐ[𝓞 K ⧸ p] (𝓞 M ⧸ P) := AlgEquiv.ofRingEquiv (f := θ) (fun x => by
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
      exact hθ a)
    obtain ⟨⟨g, hg⟩, hgσ⟩ :=
      Ideal.Quotient.stabilizerHom_surjective_of_profinite (G := Gal(M/K)) p P σ
    refine ⟨g, hg, fun x => ?_⟩
    exact DFunLike.congr_fun hgσ (Ideal.Quotient.mk P x)

theorem sanFrob : FrobeniusExistsAtEveryPlace := by
  intro F L _ _ _ _ _ v
  have hv : v.asIdeal.IsMaximal := v.isMaximal
  have hinj : FaithfulSMul (𝓞 F) (𝓞 L) := (faithfulSMul_iff_algebraMap_injective _ _).2 (by
    intro a b h
    apply RingOfIntegers.ext
    exact (algebraMap F L).injective (congrArg (fun y : 𝓞 L => (y : L)) h))
  obtain ⟨P, hPm, hlies⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 L) v.asIdeal
  let _ := Ideal.Quotient.field v.asIdeal
  let _ := Ideal.Quotient.field P
  have hfin : Finite (𝓞 F ⧸ v.asIdeal) := Ideal.finiteQuotientOfFreeOfNeBot _ v.ne_bot
  let _ : Fintype (𝓞 F ⧸ v.asIdeal) := Fintype.ofFinite _
  have hint : Algebra.IsIntegral (𝓞 F ⧸ v.asIdeal) (𝓞 L ⧸ P) := inferInstance
  let Θ := FiniteField.frobeniusAlgEquivOfAlgebraic (𝓞 F ⧸ v.asIdeal) (𝓞 L ⧸ P)
  obtain ⟨σ, hσ, hx⟩ := (profiniteHilbertTheory_holds F L P hPm.isPrime).2 Θ.toRingEquiv (fun a => by
    have h := Θ.commutes (Ideal.Quotient.mk v.asIdeal a)
    exact h)
  refine ⟨⟨P, hPm.isPrime, hlies, ⟨σ, hσ⟩, fun x => ?_⟩⟩
  rw [← Ideal.Quotient.eq, hx x, map_pow]
  have hq : Ideal.absNorm v.asIdeal = Fintype.card (𝓞 F ⧸ v.asIdeal) := by
    rw [Ideal.absNorm_apply, Submodule.cardQuot_apply, Nat.card_eq_fintype_card]
  rw [hq]
  rfl

end ArtinSatoTate

end
end
section
open NumberField IsDedekindDomain
open scoped Pointwise Topology
noncomputable section
namespace ArtinSatoTate.Tr
variable {F L F' L' : Type} [Field F] [Field L] [Algebra F L] [Field F'] [Field L'] [Algebra F' L']

theorem symm_algebraMap_of_compatible (e : F ≃+* F') (E : L ≃+* L')
    (h : ∀ a, E (algebraMap F L a) = algebraMap F' L' (e a)) (a : F') :
    E.symm (algebraMap F' L' a) = algebraMap F L (e.symm a) := by
  apply E.injective; simp [h]

def cj (e : F ≃+* F') (E : L ≃+* L')
    (h : ∀ a, E (algebraMap F L a) = algebraMap F' L' (e a)) (g : Gal(L/F)) : Gal(L'/F') :=
  AlgEquiv.ofRingEquiv (f := (E.symm.trans g.toRingEquiv).trans E) (fun a => by
    have h1 := symm_algebraMap_of_compatible e E h a
    have h2 := h (e.symm a)
    simp only [RingEquiv.apply_symm_apply] at h2
    simp only [RingEquiv.trans_apply, h1]
    simp [h2])

theorem galConj_apply (e : F ≃+* F') (E : L ≃+* L')
    (h : ∀ a, E (algebraMap F L a) = algebraMap F' L' (e a)) (g : Gal(L/F)) (x : L') :
    cj e E h g x = E (g (E.symm x)) := rfl

def cjM (e : F ≃+* F') (E : L ≃+* L')
    (h : ∀ a, E (algebraMap F L a) = algebraMap F' L' (e a)) : Gal(L/F) ≃* Gal(L'/F') where
  toFun := cj e E h
  invFun := cj e.symm E.symm (symm_algebraMap_of_compatible e E h)
  left_inv g := by ext x; simp [galConj_apply]
  right_inv g := by ext x; simp [galConj_apply]
  map_mul' a b := by ext x; simp [galConj_apply]

theorem galConjHom_apply (e : F ≃+* F') (E : L ≃+* L')
    (h : ∀ a, E (algebraMap F L a) = algebraMap F' L' (e a)) (g : Gal(L/F)) (x : L') :
    cjM e E h g x = E (g (E.symm x)) := rfl

theorem continuous_galConjHom [Algebra.IsIntegral F L] (e : F ≃+* F') (E : L ≃+* L')
    (h : ∀ a, E (algebraMap F L a) = algebraMap F' L' (e a)) : Continuous (cjM e E h) := by
  refine continuous_of_continuousAt_one (cjM e E h).toMonoidHom ?_
  intro U hU
  have hU' : U ∈ 𝓝 (1 : Gal(L'/F')) := by simpa [ContinuousAt] using hU
  obtain ⟨M, fin, hM⟩ := (krullTopology_mem_nhds_one_iff _ _ _).1 hU'
  obtain ⟨S, hS⟩ := (Module.Finite.fg_top : (⊤ : Submodule F' M).FG)
  have hO : (⋂ y ∈ S, (MulAction.stabilizer Gal(L/F) (E.symm (y : L')) : Set Gal(L/F))) ∈ 𝓝 1 :=
    (Filter.biInter_finset_mem S).2 fun y _ =>
      (stabilizer_isOpen_of_isIntegral _).mem_nhds (one_mem _)
  refine Filter.mem_map.2 (Filter.mem_of_superset hO ?_)
  intro g hg
  show cjM e E h g ∈ U
  apply hM
  rw [SetLike.mem_coe, IntermediateField.mem_fixingSubgroup_iff]
  have hg' : ∀ y ∈ S, g (E.symm (y : L')) = E.symm (y : L') := by
    intro y hy
    have := Set.mem_iInter₂.1 hg y hy
    simpa using this
  have key : ((cjM e E h g).toLinearMap ∘ₗ M.val.toLinearMap) = M.val.toLinearMap := by
    refine LinearMap.ext_on hS ?_
    intro y hy
    simp [galConjHom_apply, hg' y hy]
  intro x hx
  exact congrArg (fun f => f (⟨x, hx⟩ : M)) key

def subIso {G G' V : Type} [Group G] [Group G'] [AddCommGroup V] [Module ℂ V]
    (τ : Representation ℂ G V) (φ : G' ≃* G) :
    Subrepresentation τ ≃o Subrepresentation (τ.comp φ.toMonoidHom) where
  toFun W := ⟨W.toSubmodule, fun g _ hv => W.apply_mem_toSubmodule (φ g) hv⟩
  invFun W := ⟨W.toSubmodule, fun g v hv => by
    have := W.apply_mem_toSubmodule (φ.symm g) hv
    simpa using this⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

theorem det_eq {D D' V : Type} [Group D] [Group D'] [AddCommGroup V] [Module ℂ V]
    (τ : Representation ℂ D V) (τ' : Representation ℂ D' V) (I : Subgroup D) [I.Normal]
    (I' : Subgroup D') [I'.Normal] (σ : D) (σ' : D')
    (hI : Representation.invariants (τ.comp I.subtype) = Representation.invariants (τ'.comp I'.subtype))
    (hσ : τ σ = τ' σ') (x : ℂ) :
    LinearMap.det (1 - x • Representation.toInvariants τ I σ) =
      LinearMap.det (1 - x • Representation.toInvariants τ' I' σ') := by
  rw [← LinearMap.det_conj (1 - x • Representation.toInvariants τ I σ) (LinearEquiv.ofEq _ _ hI)]
  congr 1
  ext y
  simp [hσ]

def plE {R S : Type} [CommRing R] [IsDedekindDomain R] [CommRing S] [IsDedekindDomain S]
    (f : R ≃+* S) : HeightOneSpectrum R ≃ HeightOneSpectrum S where
  toFun v := ⟨v.asIdeal.comap f.symm, Ideal.comap_isPrime _ _, fun hb => v.ne_bot (by
    rw [eq_bot_iff]; intro x hx
    have : f x ∈ v.asIdeal.comap f.symm := by
      show f.symm (f x) ∈ v.asIdeal
      rw [f.symm_apply_apply]; exact hx
    rw [hb] at this
    simpa using this)⟩
  invFun v := ⟨v.asIdeal.comap f, Ideal.comap_isPrime _ _, fun hb => v.ne_bot (by
    rw [eq_bot_iff]; intro x hx
    have : f.symm x ∈ v.asIdeal.comap f := by
      show f (f.symm x) ∈ v.asIdeal
      rw [f.apply_symm_apply]; exact hx
    rw [hb] at this
    simpa using this)⟩
  left_inv v := by
    apply HeightOneSpectrum.ext; apply Ideal.ext; intro x
    show f.symm (f x) ∈ v.asIdeal ↔ _
    rw [f.symm_apply_apply]
  right_inv v := by
    apply HeightOneSpectrum.ext; apply Ideal.ext; intro x
    show f (f.symm x) ∈ v.asIdeal ↔ _
    rw [f.apply_symm_apply]

theorem absNorm_comap {R S : Type} [CommRing R] [IsDedekindDomain R] [Module.Free ℤ R]
    [CommRing S] [IsDedekindDomain S] [Module.Free ℤ S] (f : R ≃+* S) (I : Ideal R) :
    Ideal.absNorm (I.comap f.symm) = Ideal.absNorm I := by
  have hJ : I.comap f.symm = I.map f := (Ideal.map_comap_of_equiv (f := f)).symm
  simp only [Ideal.absNorm_apply, Submodule.cardQuot_apply]
  exact (Nat.card_congr (Ideal.quotientEquiv I _ f hJ).toEquiv).symm

end ArtinSatoTate.Tr
end
end
section
open NumberField IsDedekindDomain
open scoped Pointwise
noncomputable section
namespace ArtinSatoTate.Tr

section generic
variable {G G' R R' : Type} [Group G] [Group G'] [CommRing R] [CommRing R']
  [MulSemiringAction G R] [MulSemiringAction G' R'] (c : G ≃* G') (f : R ≃+* R')
  (hf : ∀ (g : G) (x : R), f (g • x) = c g • f x)
include hf

theorem symm_smul (g : G) (x : R') : f.symm (c g • x) = g • f.symm x := by
  apply f.injective; rw [hf]; simp

theorem smul_comap (P : Ideal R) (g : G) :
    (c g) • P.comap f.symm = (g • P).comap f.symm := by
  ext x
  rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem, Ideal.mem_comap, Ideal.mem_comap,
    Ideal.mem_pointwise_smul_iff_inv_smul_mem, ← map_inv, symm_smul c f hf]

theorem stab_iff (P : Ideal R) (g : G) :
    c g ∈ MulAction.stabilizer G' (P.comap f.symm) ↔ g ∈ MulAction.stabilizer G P := by
  rw [MulAction.mem_stabilizer_iff, MulAction.mem_stabilizer_iff, smul_comap c f hf]
  exact (Ideal.comap_injective_of_surjective _ f.symm.surjective).eq_iff

theorem inert_iff (P : Ideal R) (g : G) :
    c g ∈ (P.comap f.symm).inertia G' ↔ g ∈ P.inertia G := by
  constructor
  · intro hh x
    have := hh (f x)
    rw [Submodule.mem_toAddSubgroup, Ideal.mem_comap, map_sub, symm_smul c f hf,
      f.symm_apply_apply] at this
    exact this
  · intro hh x
    rw [Submodule.mem_toAddSubgroup, Ideal.mem_comap, map_sub, symm_smul c f hf]
    exact hh _
end generic

theorem inv_iff {G R V : Type} [Group G] [CommRing R] [MulSemiringAction G R] [AddCommGroup V]
    [Module ℂ V] (τ : Representation ℂ G V) (P : Ideal R) (y : V) :
    y ∈ Representation.invariants
      ((τ.comp (MulAction.stabilizer G P).subtype).comp
        (P.inertia (MulAction.stabilizer G P)).subtype) ↔
      ∀ g, g ∈ MulAction.stabilizer G P → g ∈ P.inertia G → τ g y = y := by
  constructor
  · intro H g hs hi
    exact H ⟨⟨g, hs⟩, AddSubgroup.coe_mem_inertia.1 hi⟩
  · rintro H ⟨⟨g, hs⟩, hi⟩
    exact H g hs (AddSubgroup.coe_mem_inertia.2 hi)

variable {F L F' L' : Type} [Field F] [NumberField F] [Field L] [Algebra F L] [Field F']
  [NumberField F'] [Field L'] [Algebra F' L']

theorem mapRingEquiv_smul_galConjHom (e : F ≃+* F') (E : L ≃+* L')
    (h : ∀ a, E (algebraMap F L a) = algebraMap F' L' (e a)) (g : Gal(L/F)) (x : 𝓞 L) :
    RingOfIntegers.mapRingEquiv E (g • x) = cjM e E h g • RingOfIntegers.mapRingEquiv E x := by
  apply RingOfIntegers.ext
  show E (g (x : L)) = cjM e E h g (E (x : L))
  simp [galConjHom_apply]

theorem mapRingEquiv_symm_algebraMap (e : F ≃+* F') (E : L ≃+* L')
    (h : ∀ a, E (algebraMap F L a) = algebraMap F' L' (e a)) (a : 𝓞 F') :
    (RingOfIntegers.mapRingEquiv E).symm (algebraMap (𝓞 F') (𝓞 L') a) =
      algebraMap (𝓞 F) (𝓞 L) ((RingOfIntegers.mapRingEquiv e).symm a) := by
  apply RingOfIntegers.ext
  show E.symm (algebraMap F' L' (a : F')) = algebraMap F L (e.symm (a : F'))
  exact symm_algebraMap_of_compatible e E h _

theorem norm_tr (e : F ≃+* F') {v : ArtinSatoTate.Pl F} {v' : ArtinSatoTate.Pl F'}
    (hv : v' = plE (RingOfIntegers.mapRingEquiv e) v) :
    Ideal.absNorm v'.asIdeal = Ideal.absNorm v.asIdeal := by
  subst hv
  exact absNorm_comap _ _

def trFrob (e : F ≃+* F') (E : L ≃+* L')
    (h : ∀ a, E (algebraMap F L a) = algebraMap F' L' (e a)) {v : ArtinSatoTate.Pl F} (Φ : FrobAt L v)
    (v' : ArtinSatoTate.Pl F') (hv : v' = plE (RingOfIntegers.mapRingEquiv e) v) : FrobAt L' v' where
  P := Φ.P.comap (RingOfIntegers.mapRingEquiv E).symm
  prime := haveI := Φ.prime; Ideal.comap_isPrime _ _
  lies := ⟨by
    subst hv
    apply Ideal.ext
    intro a
    show (RingOfIntegers.mapRingEquiv e).symm a ∈ v.asIdeal ↔
      (RingOfIntegers.mapRingEquiv E).symm (algebraMap (𝓞 F') (𝓞 L') a) ∈ Φ.P
    rw [mapRingEquiv_symm_algebraMap e E h, Φ.lies.over]
    rfl⟩
  σ := ⟨cjM e E h Φ.σ, (stab_iff (cjM e E h) _ (mapRingEquiv_smul_galConjHom e E h) _ _).2 Φ.σ.2⟩
  frob x := by
    have := Φ.frob ((RingOfIntegers.mapRingEquiv E).symm x)
    rw [Ideal.mem_comap, map_sub, map_pow, norm_tr e hv,
      symm_smul (cjM e E h) _ (mapRingEquiv_smul_galConjHom e E h)]
    exact this

theorem euler_tr [IsGalois F L] (e : F ≃+* F') (E : L ≃+* L')
    (h : ∀ a, E (algebraMap F L a) = algebraMap F' L' (e a)) {v : ArtinSatoTate.Pl F} (Φ : FrobAt L v)
    (v' : ArtinSatoTate.Pl F') (hv : v' = plE (RingOfIntegers.mapRingEquiv e) v) {N : ℕ}
    (ρ : Gal(L/F) →* GL (Fin N) ℂ) (x : ℂ) :
    (trFrob e E h Φ v' hv).euler (ρ.comp (cjM e E h).symm.toMonoidHom) x = Φ.euler ρ x := by
  symm
  refine det_eq _ _ _ _ _ _ ?_ ?_ x
  · ext y
    have hs := mapRingEquiv_smul_galConjHom e E h
    rw [inv_iff, inv_iff]
    constructor
    · intro H g' h1 h2
      have h1' : (cjM e E h).symm g' ∈ MulAction.stabilizer Gal(L/F) Φ.P := by
        rw [← stab_iff (cjM e E h) _ hs]; simpa [trFrob] using h1
      have h2' : (cjM e E h).symm g' ∈ Φ.P.inertia Gal(L/F) := by
        rw [← inert_iff (cjM e E h) _ hs]; simpa [trFrob] using h2
      exact H _ h1' h2'
    · intro H g h1 h2
      have := H (cjM e E h g) ((stab_iff (cjM e E h) _ hs _ _).2 h1)
        ((inert_iff (cjM e E h) _ hs _ _).2 h2)
      have e1 : (cjM e E h).symm (cjM e E h g) = g := by simp
      have e2 : rep (ρ.comp (cjM e E h).symm.toMonoidHom) (cjM e E h g) = rep ρ g := by
        show rep ρ ((cjM e E h).symm (cjM e E h g)) = rep ρ g
        rw [e1]
      rw [e2] at this
      exact this
  · show rep ρ (Φ.σ : Gal(L/F)) = rep ρ ((cjM e E h).symm (cjM e E h Φ.σ))
    simp

end ArtinSatoTate.Tr
end
end
section
open NumberField IsDedekindDomain
noncomputable section
namespace ArtinSatoTate

theorem transp : Transp := by
  intro F L F' L' _ _ _ _ _ _ _ _ _ _ e E h HA N ρ hc hirr hne hS
  have hsym := Tr.symm_algebraMap_of_compatible e E h
  obtain ⟨Λ, hΛ, hL⟩ := HA N (ρ.comp (Tr.cjM e E h).symm.toMonoidHom)
    (hc.comp (Tr.continuous_galConjHom e.symm E.symm hsym))
    ((OrderIso.isSimpleOrder_iff (Tr.subIso (rep ρ) (Tr.cjM e E h).symm)).1 hirr)
    (fun H => hne (MonoidHom.ext fun g => by
      have := DFunLike.congr_fun H (Tr.cjM e E h g)
      simpa using this))
    (fun φ c hφ => hS (φ.comp (E : L →+* L')) ((Tr.cjM e E h).symm c) (by
      ext x
      have := RingHom.congr_fun hφ (E x)
      have e2 : E (((Tr.cjM e E h).symm c) x) = c (E x) := by
        show E (E.symm (c (E.symm.symm x))) = c (E x)
        simp
      simpa [ComplexEmbedding.IsConj, e2] using congrArg (fun z => z) this))
  refine ⟨Λ, hΛ, fun Φ s hs => ?_⟩
  let ev := Tr.plE (RingOfIntegers.mapRingEquiv e)
  have hv : ∀ v', v' = ev (ev.symm v') := fun v' => (ev.apply_symm_apply v').symm
  have key := hL (fun v' => Tr.trFrob e E h (Φ (ev.symm v')) v' (hv v')) s hs
  refine (Equiv.hasProd_iff ev.symm).1 ?_
  convert key using 2 with v'
  simp only [Function.comp]
  rw [Tr.euler_tr, Tr.norm_tr e (hv v')]

end ArtinSatoTate
end
end
section
open NumberField IsDedekindDomain
open scoped Pointwise
noncomputable section
namespace ArtinSatoTate
namespace Up

theorem irred_of_surj {G H V : Type} [Group G] [Group H] [AddCommGroup V] [Module ℂ V] (f : G →* H)
    (hf : Function.Surjective f) (τ : Representation ℂ H V) (τ' : Representation ℂ G V)
    (h : ∀ g, τ' g = τ (f g)) (hτ : τ.IsIrreducible) : τ'.IsIrreducible := by
  let e : Subrepresentation τ ≃o Subrepresentation τ' :=
    { toFun := fun W => ⟨W.toSubmodule, fun g v hv => by
        rw [h]; exact W.apply_mem_toSubmodule (f g) hv⟩
      invFun := fun W => ⟨W.toSubmodule, fun k v hv => by
        obtain ⟨g, rfl⟩ := hf k
        rw [← h]; exact W.apply_mem_toSubmodule g hv⟩
      left_inv := fun W => rfl
      right_inv := fun W => rfl
      map_rel_iff' := Iff.rfl }
  have := hτ
  exact e.symm.isSimpleOrder

theorem cont_restrict (F L M : Type) [Field F] [Field L] [Field M] [Algebra F L] [Algebra F M]
    [Algebra L M] [IsScalarTower F L M] [Normal F L] :
    Continuous (AlgEquiv.restrictNormalHom (F := F) (K₁ := M) L) := by
  apply continuous_of_continuousAt_one _ (continuousAt_def.mpr _)
  intro A hA
  rw [map_one, krullTopology_mem_nhds_one_iff] at hA
  obtain ⟨E, hfd, hO⟩ := hA
  let E' := E.map (IsScalarTower.toAlgHom F L M)
  have hE' : FiniteDimensional F E' := 
    Module.Finite.equiv (IntermediateField.equivMap E (IsScalarTower.toAlgHom F L M)).toLinearEquiv
  refine mem_nhds_iff.mpr ⟨E'.fixingSubgroup, ?_, IntermediateField.fixingSubgroup_isOpen E', congrFun rfl⟩
  intro x hx
  apply hO
  simp only [SetLike.mem_coe, IntermediateField.mem_fixingSubgroup_iff] at hx ⊢
  intro y hy
  have h1 := AlgEquiv.restrictNormal_commutes x L y
  have h2 := hx (algebraMap L M y) ⟨y, hy, rfl⟩
  exact (algebraMap L M).injective (h1.trans h2)

theorem up_tower (h1 : Indep) (h2 : Infl) (h3 : FrobeniusExistsAtEveryPlace) (F L M : Type) [Field F] [NumberField F]
    [Field L] [Field M] [Algebra F L] [Algebra F M] [Algebra L M] [IsScalarTower F L M]
    [IsGalois F L] [IsGalois F M] (hA : ArtinFor F M) : ArtinFor F L := by
  intro N ρ hc hirr hne hsc
  let r : Gal(M/F) →* Gal(L/F) := AlgEquiv.restrictNormalHom L
  have hs : Function.Surjective r := AlgEquiv.restrictNormalHom_surjective M
  have hc' : Continuous (ρ.comp r) := hc.comp (cont_restrict F L M)
  have hirr' : (rep (ρ.comp r)).IsIrreducible :=
    irred_of_surj r hs (rep ρ) _ (fun g => rfl) hirr
  have hne' : ρ.comp r ≠ 1 := fun h => hne (MonoidHom.ext fun k => by
    obtain ⟨g, rfl⟩ := hs k
    exact DFunLike.congr_fun h g)
  have hsc' : ComplexConjActsByScalars (ρ.comp r) := by
    intro φ c hcj
    have hconj : ComplexEmbedding.IsConj (φ.comp (algebraMap L M)) (r c) := by
      refine RingHom.ext fun x => ?_
      have e1 := RingHom.congr_fun hcj (algebraMap L M x)
      have e2 : algebraMap L M ((r c) x) = c (algebraMap L M x) :=
        AlgEquiv.restrictNormal_commutes c L x
      calc _ = (ComplexEmbedding.conjugate φ) (algebraMap L M x) := rfl
        _ = φ (c (algebraMap L M x)) := e1
        _ = φ (algebraMap L M ((r c) x)) := by rw [e2]
    obtain ⟨a, ha⟩ := hsc _ _ hconj
    exact ⟨a, ha⟩
  obtain ⟨Λ, hd, hL⟩ := hA N (ρ.comp r) hc' hirr' hne' hsc'
  refine ⟨Λ, hd, fun Φ s hs1 => ?_⟩
  let Φ' : ∀ v : Pl F, FrobAt M v := fun v => (h3 F M v).some
  have hp := hL Φ' s hs1
  have e : (fun v : Pl F => ((Φ v).euler ρ ((Ideal.absNorm v.asIdeal : ℂ) ^ (-s)))⁻¹) =
      fun v : Pl F => ((Φ' v).euler (ρ.comp r) ((Ideal.absNorm v.asIdeal : ℂ) ^ (-s)))⁻¹ := by
    funext v
    obtain ⟨Ψ, hΨ⟩ := h2 F L M N ρ v (Φ' v)
    rw [FrobAt.euler_eq, h1 F L _ (rep ρ) v (Φ v) Ψ, ← FrobAt.euler_eq]
    exact congrArg _ (hΨ _)
  rw [e]
  exact hp

end Up

theorem up (h1 : Indep) (h2 : Infl) (h3 : FrobeniusExistsAtEveryPlace) : Up := by
  intro F L _ _ _ _ _ hA
  let i : L →ₐ[F] AlgebraicClosure F := IsAlgClosed.lift
  let _ : Algebra L (AlgebraicClosure F) := i.toRingHom.toAlgebra
  have : IsScalarTower F L (AlgebraicClosure F) :=
    .of_algebraMap_eq fun a => (i.commutes a).symm
  exact Up.up_tower h1 h2 h3 F L (AlgebraicClosure F) hA

theorem artin_of (h1 : Transp) (h2 : Up)
    (h3 : ∀ (k : IntermediateField ℚ (AlgebraicClosure ℚ)) [NumberField k] [IsTotallyReal k],
      ArtinFor k (AlgebraicClosure ℚ)) : Artin := by
  intro F L _ _ _ _ _ _ N ρ
  have hF : ArtinFor F L := by
    apply h2 F L
    let j : F →ₐ[ℚ] AlgebraicClosure ℚ := IsAlgClosed.lift
    let e : F ≃+* j.fieldRange := (AlgEquiv.ofInjectiveField j).toRingEquiv
    have : NumberField j.fieldRange := NumberField.of_ringEquiv F _ e
    have : IsTotallyReal j.fieldRange := IsTotallyReal.ofRingEquiv e
    have hq : Algebra.IsAlgebraic ℚ (AlgebraicClosure ℚ) := by
      have h0 : (DivisionRing.toRatAlgebra : Algebra ℚ (AlgebraicClosure ℚ)) =
          AlgebraicClosure.instAlgebra ℚ := Subsingleton.elim _ _
      rw [h0]
      exact AlgebraicClosure.isAlgebraic ℚ
    have : IsAlgClosure j.fieldRange (AlgebraicClosure ℚ) :=
      ⟨inferInstance, Algebra.IsAlgebraic.tower_top (K := ℚ) j.fieldRange⟩
    exact h1 F (AlgebraicClosure F) j.fieldRange (AlgebraicClosure ℚ) e
      (IsAlgClosure.equivOfEquiv (AlgebraicClosure F) (AlgebraicClosure ℚ) e)
      (IsAlgClosure.equivOfEquiv_algebraMap _ _ e) (h3 j.fieldRange)
  exact hF N ρ

end ArtinSatoTate
end
end
section
open NumberField IsDedekindDomain
open scoped Pointwise
noncomputable section
namespace ArtinSatoTate.RootsOfUnityResidue

theorem eq_of_sub_mem {S : Type} [CommRing S] [IsDomain S] (P : Ideal S) {m : ℕ} {ξ η : S}
    (hξ : ξ ^ m = 1) (hη : η ^ m = 1) (h : ξ - η ∈ P) (hm : (m : S) ∉ P) : ξ = η := by
  have hm0 : m ≠ 0 := by rintro rfl; simp at hm
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm0
  have hηn : η ^ n * η = 1 := by rw [← pow_succ]; exact hη
  have h1 : (ξ * η ^ n) ^ (n + 1) = 1 := by
    rw [mul_pow, hξ, one_mul, ← pow_mul, mul_comm, pow_mul, hη, one_pow]
  have h2 : ξ * η ^ n - 1 ∈ P := by
    have : ξ * η ^ n - 1 = (ξ - η) * η ^ n := by rw [sub_mul, mul_comm η, hηn]
    rw [this]; exact P.mul_mem_right _ h
  by_contra hne
  have h3 : ξ * η ^ n ≠ 1 := fun e => hne (by
    calc ξ = ξ * (η ^ n * η) := by rw [hηn, mul_one]
      _ = (ξ * η ^ n) * η := by ring
      _ = η := by rw [e, one_mul])
  have h4 : ∑ i ∈ Finset.range (n + 1), (ξ * η ^ n) ^ i = 0 := by
    have := geom_sum_mul (ξ * η ^ n) (n + 1)
    rw [h1, sub_self] at this
    exact (mul_eq_zero.1 this).resolve_right (sub_ne_zero.2 h3)
  apply hm
  rw [← Ideal.Quotient.eq_zero_iff_mem]
  have h5 : Ideal.Quotient.mk P (ξ * η ^ n) = 1 := by
    rw [← map_one (Ideal.Quotient.mk P)]; exact Ideal.Quotient.eq.2 h2
  have := congrArg (Ideal.Quotient.mk P) h4
  rw [map_sum, map_zero] at this
  simp only [map_pow, h5, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at this
  rw [map_natCast]; exact this

theorem pow_one_of_char {k : Type} [CommRing k] [IsDomain k] (p : ℕ) [Fact p.Prime] [CharP k p]
    {z : k} {e n : ℕ} (h : z ^ (p ^ e * n) = 1) : z ^ n = 1 := by
  have h1 : (z ^ n - 1) ^ p ^ e = 0 := by
    rw [sub_pow_char_pow, one_pow, ← pow_mul, mul_comm, h, sub_self]
  exact sub_eq_zero.1 (pow_eq_zero_iff (pow_ne_zero _ (Fact.out : p.Prime).ne_zero) |>.1 h1)

theorem exists_unit {m p : ℕ} [NeZero m] (hp : p.Prime) (hpm : p ∣ m) (χ : DirichletCharacter ℂ m)
    (hχ : χ.IsPrimitive) : ∃ (a e m' : ℕ), a.Coprime m ∧ χ a ≠ 1 ∧ m = p ^ e * m' ∧ a % m' = 1 % m' := by
  obtain ⟨e, m', hpm', hm⟩ := Nat.exists_eq_pow_mul_and_not_dvd (NeZero.ne m) p hp.ne_one
  have hd : m' ∣ m := ⟨p ^ e, by rw [hm, mul_comm]⟩
  have he : e ≠ 0 := by
    rintro rfl
    apply hpm'
    simpa [hm] using hpm
  have hm'0 : 0 < m' := Nat.pos_of_ne_zero (by rintro rfl; simp at hm; exact NeZero.ne m hm)
  have hlt : m' < m := by
    rw [hm]
    have : 1 < p ^ e := Nat.one_lt_pow he hp.one_lt
    nlinarith
  have hnf : ¬ χ.FactorsThrough m' := by
    intro hf
    have h1 : m' ∈ χ.conductorSet := hf
    have h2 : χ.conductor ≤ m' := Nat.sInf_le h1
    rw [(DirichletCharacter.isPrimitive_def χ).1 hχ] at h2
    omega
  rw [DirichletCharacter.factorsThrough_iff_ker_unitsMap hd, SetLike.not_le_iff_exists] at hnf
  obtain ⟨u, hu, hu2⟩ := hnf
  have hval : (((u : ZMod m).val : ℕ) : ZMod m) = u := ZMod.natCast_zmod_val _
  refine ⟨(u : ZMod m).val, e, m', ZMod.val_coe_unit_coprime u, ?_, hm, ?_⟩
  · rw [hval]
    intro h
    apply hu2
    rw [MonoidHom.mem_ker]
    ext
    simpa [MulChar.coe_toUnitHom] using h
  · have h1 := congrArg Units.val (MonoidHom.mem_ker.1 hu)
    rw [ZMod.unitsMap_val, ← hval, ZMod.cast_natCast hd] at h1
    have h2 : (((u : ZMod m).val : ℕ) : ZMod m') = ((1 : ℕ) : ZMod m') := by simpa using h1
    exact (ZMod.natCast_eq_natCast_iff' _ _ _).1 h2

end ArtinSatoTate.RootsOfUnityResidue
end
end
section
open NumberField IsDedekindDomain
open scoped Pointwise
noncomputable section
namespace ArtinSatoTate.RootsOfUnityResidue
variable {L : Type} [Field L] [Algebra ℚ L]

abbrev AdjoinRootField (ζ : L) : IntermediateField ℚ L := IntermediateField.adjoin ℚ {ζ}

abbrev res {K : IntermediateField ℚ L} (g : Gal(L/K)) : Gal(L/ℚ) := g.restrictScalars ℚ

theorem res_smul {K : IntermediateField ℚ L} (g : Gal(L/K)) (x : 𝓞 L) : res g • x = g • x := rfl

theorem res_smul_ideal {K : IntermediateField ℚ L} (g : Gal(L/K)) (P : Ideal (𝓞 L)) :
    res g • P = g • P := rfl

theorem res_fix {ζ : L} (g : Gal(L/AdjoinRootField ζ)) : res g ζ = ζ :=
  g.commutes ⟨ζ, IntermediateField.mem_adjoin_simple_self ℚ ζ⟩

theorem minpoly_rat {K : Type} [Field K] [CharZero K] (A : Algebra ℚ K) (x : K) :
    @minpoly ℚ K _ _ A x = @minpoly ℚ K _ _ DivisionRing.toRatAlgebra x := by
  rw [Subsingleton.elim A DivisionRing.toRatAlgebra]

variable [IsGalois ℚ L]

theorem fix_int {m : ℕ} [NeZero m] {ζ : L} (hζ : IsPrimitiveRoot ζ m) (z : 𝓞 L) (hz : (z : L) = ζ)
    (P : Ideal (𝓞 L)) (σ : Gal(L/ℚ)) (a : ℕ) (hσ : σ ζ = ζ ^ a) (hP : z ^ a - z ∈ P) (x : 𝓞 (AdjoinRootField ζ)) :
    σ • (algebraMap (𝓞 (AdjoinRootField ζ)) (𝓞 L) x) - algebraMap (𝓞 (AdjoinRootField ζ)) (𝓞 L) x ∈ P := by
  have hK : IsCyclotomicExtension {m} ℚ (AdjoinRootField ζ) := by
    have h0 := hζ.intermediateField_adjoin_isCyclotomicExtension ℚ
    have e : @Eq (Algebra ℚ (AdjoinRootField ζ)) (IntermediateField.algebra' (AdjoinRootField ζ)) DivisionRing.toRatAlgebra :=
      Subsingleton.elim _ _
    rw [← e]; exact h0
  let ζK : AdjoinRootField ζ := ⟨ζ, IntermediateField.mem_adjoin_simple_self ℚ ζ⟩
  have hζK : IsPrimitiveRoot ζK m := IsPrimitiveRoot.coe_submonoidClass_iff.1 hζ
  have hx : x ∈ Algebra.adjoin ℤ {hζK.toInteger} := by
    rw [IsCyclotomicExtension.Rat.adjoin_singleton_eq_top hζK]; trivial
  induction hx using Algebra.adjoin_induction with
  | mem y hy =>
    obtain rfl : y = hζK.toInteger := hy
    have h1 : algebraMap (𝓞 (AdjoinRootField ζ)) (𝓞 L) hζK.toInteger = z := Subtype.ext hz.symm
    have h2 : σ • z = z ^ a := Subtype.ext (by
      change σ (z : L) = ((z : L)) ^ a
      rw [hz, hσ])
    rw [h1, h2]; exact hP
  | algebraMap r =>
    have h1 : algebraMap (𝓞 (AdjoinRootField ζ)) (𝓞 L) (algebraMap ℤ _ r) = (r : 𝓞 L) := by simp
    have h2 : σ • (r : 𝓞 L) = r := map_intCast (MulSemiringAction.toRingHom Gal(L/ℚ) (𝓞 L) σ) r
    rw [h1, h2, sub_self]; exact P.zero_mem
  | add y w _ _ hy hw =>
    rw [map_add, smul_add, add_sub_add_comm]; exact P.add_mem hy hw
  | mul y w _ _ hy hw =>
    rw [map_mul, smul_mul']; exact Ideal.mul_sub_mul_mem P hy hw

theorem exists_inertia (h : ProfiniteHilbertTheory) {m : ℕ} [NeZero m] {ζ : L} (hζ : IsPrimitiveRoot ζ m) (z : 𝓞 L)
    (hz : (z : L) = ζ) (P : Ideal (𝓞 L)) (hPp : P.IsPrime) (a : ℕ) (ha : a.Coprime m)
    (hP : z ^ a - z ∈ P) :
    ∃ τ : Gal(L/ℚ), τ • P = P ∧ (∀ x : 𝓞 L, τ • x - x ∈ P) ∧ τ ζ = ζ ^ a := by
  have : CharZero L := algebraRat.charZero L
  obtain ⟨σ₁, hσ₁⟩ : ∃ σ : Gal(L/ℚ), σ ζ = ζ ^ a := by
    have hc : IsConjRoot ℚ (ζ ^ a) ζ := by
      unfold IsConjRoot
      rw [minpoly_rat _ ζ, minpoly_rat _ (ζ ^ a), ← Polynomial.cyclotomic_eq_minpoly_rat hζ (NeZero.pos m),
        ← Polynomial.cyclotomic_eq_minpoly_rat (hζ.pow_of_coprime a ha) (NeZero.pos m)]
    exact isConjRoot_iff_exists_algEquiv.1 hc
  obtain ⟨h1, h2⟩ := h (AdjoinRootField ζ) L P hPp
  have hQ : (σ₁⁻¹ • P).IsPrime := Ideal.map_isPrime_of_equiv (MulSemiringAction.toRingEquiv _ _ σ₁⁻¹)
  have hund : P.under (𝓞 (AdjoinRootField ζ)) = (σ₁⁻¹ • P).under (𝓞 (AdjoinRootField ζ)) := by
    ext x
    rw [Ideal.under_def, Ideal.mem_comap, Ideal.mem_comap, Ideal.mem_inv_pointwise_smul_iff]
    have h3 := fix_int hζ z hz P σ₁ a hσ₁ hP x
    constructor
    · intro hx; simpa using P.add_mem h3 hx
    · intro hx; simpa using P.sub_mem hx h3
  obtain ⟨g, hg⟩ := h1 _ hQ hund
  have hσ₂ : (σ₁ * res g) ζ = ζ ^ a := by rw [AlgEquiv.mul_apply, res_fix, hσ₁]
  have hstab : ∀ y, (σ₁ * res g) • y ∈ P ↔ y ∈ P := by
    intro y
    rw [mul_smul, ← Ideal.mem_inv_pointwise_smul_iff, hg, res_smul,
      Ideal.smul_mem_pointwise_smul_iff]
  generalize σ₁ * res g = σ₂ at hσ₂ hstab
  have hσ₂P : σ₂ • P = P := by
    ext x
    rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem, ← hstab, smul_inv_smul]
  let θ : (𝓞 L ⧸ P) ≃+* (𝓞 L ⧸ P) :=
    Ideal.quotientEquiv P P (MulSemiringAction.toRingEquiv Gal(L/ℚ) (𝓞 L) σ₂) hσ₂P.symm
  have hθ : ∀ x, θ (Ideal.Quotient.mk P x) = Ideal.Quotient.mk P (σ₂ • x) := fun x =>
    Ideal.quotientEquiv_mk ..
  obtain ⟨g', hg'P, hg'⟩ := h2 θ (fun b => by
    rw [hθ]; exact Ideal.Quotient.eq.2 (fix_int hζ z hz P σ₂ a hσ₂ hP b))
  refine ⟨(res g')⁻¹ * σ₂, ?_, ?_, ?_⟩
  · rw [mul_smul, hσ₂P, inv_smul_eq_iff, res_smul_ideal, hg'P]
  · intro x
    have h3 := hg' (((res g')⁻¹ * σ₂) • x)
    have h4 : res g' • (((res g')⁻¹ * σ₂) • x) = σ₂ • x := by rw [mul_smul, smul_inv_smul]
    rw [← res_smul, h4, ← hθ] at h3
    have h5 := θ.injective h3
    exact Ideal.Quotient.eq.1 h5.symm
  · rw [AlgEquiv.mul_apply, hσ₂, map_pow]
    congr 1
    have h3 : (res g')⁻¹ (res g' ζ) = ζ := by
      rw [← AlgEquiv.mul_apply, inv_mul_cancel]; rfl
    rwa [res_fix] at h3
end ArtinSatoTate.RootsOfUnityResidue
end
end
section
open NumberField IsDedekindDomain
open scoped Pointwise
noncomputable section
namespace ArtinSatoTate.RootsOfUnityResidue
variable {L : Type} [Field L] [Algebra ℚ L]

theorem rep_apply (ρ : Gal(L/ℚ) →* GL (Fin 1) ℂ) (g : Gal(L/ℚ)) (w : Fin 1 → ℂ) :
    rep ρ g w = (ρ g).val 0 0 • w := by
  funext i
  obtain rfl : i = 0 := Subsingleton.elim _ _
  simp [rep, Matrix.toLinAlgEquiv'_apply, Matrix.mulVec, dotProduct]

abbrev Inv {v : Pl ℚ} (Φ : FrobAt L v) (ρ : Gal(L/ℚ) →* GL (Fin 1) ℂ) : Submodule ℂ (Fin 1 → ℂ) :=
  Representation.invariants (((rep ρ).comp (MulAction.stabilizer Gal(L/ℚ) Φ.P).subtype).comp
    (Φ.P.inertia (MulAction.stabilizer Gal(L/ℚ) Φ.P)).subtype)

theorem euler_pow {v : Pl ℚ} (Φ : FrobAt L v) (ρ : Gal(L/ℚ) →* GL (Fin 1) ℂ) (x : ℂ) :
    Φ.euler ρ x = (1 - x * (ρ (Φ.σ : Gal(L/ℚ))).val 0 0) ^ Module.finrank ℂ (Inv Φ ρ) := by
  have h : ((1 : Module.End ℂ (Inv Φ ρ)) - x • Representation.toInvariants
      ((rep ρ).comp (MulAction.stabilizer Gal(L/ℚ) Φ.P).subtype)
      (Φ.P.inertia (MulAction.stabilizer Gal(L/ℚ) Φ.P)) Φ.σ) =
      (1 - x * (ρ (Φ.σ : Gal(L/ℚ))).val 0 0) • (LinearMap.id : Inv Φ ρ →ₗ[ℂ] Inv Φ ρ) := by
    refine LinearMap.ext fun w => Subtype.ext ?_
    change (w : Fin 1 → ℂ) - x • rep ρ (Φ.σ : Gal(L/ℚ)) w = _ • (w : Fin 1 → ℂ)
    rw [rep_apply, sub_smul, one_smul, mul_smul]
  unfold FrobAt.euler
  rw [h, LinearMap.det_smul, LinearMap.det_id, mul_one]

theorem finrank_inv_one {v : Pl ℚ} (Φ : FrobAt L v) (ρ : Gal(L/ℚ) →* GL (Fin 1) ℂ)
    (hI : ∀ i ∈ Φ.P.inertia Gal(L/ℚ), (ρ i).val 0 0 = 1) : Module.finrank ℂ (Inv Φ ρ) = 1 := by
  have h : Inv Φ ρ = ⊤ := by
    rw [eq_top_iff]
    intro w _
    rw [Representation.mem_invariants]
    intro i
    change rep ρ ((i : MulAction.stabilizer Gal(L/ℚ) Φ.P) : Gal(L/ℚ)) w = w
    rw [rep_apply, hI _ (Ideal.coe_mem_inertia.2 i.2), one_smul]
  rw [h, finrank_top]; simp

theorem finrank_inv_zero {v : Pl ℚ} (Φ : FrobAt L v) (ρ : Gal(L/ℚ) →* GL (Fin 1) ℂ)
    (τ : Gal(L/ℚ)) (h1 : τ • Φ.P = Φ.P) (h2 : ∀ x : 𝓞 L, τ • x - x ∈ Φ.P)
    (hτ : (ρ τ).val 0 0 ≠ 1) : Module.finrank ℂ (Inv Φ ρ) = 0 := by
  have h : Inv Φ ρ = ⊥ := by
    rw [eq_bot_iff]
    intro w hw
    have h3 : τ ∈ Φ.P.inertia Gal(L/ℚ) := h2
    let t : MulAction.stabilizer Gal(L/ℚ) Φ.P := ⟨τ, h1⟩
    have h4 : rep ρ τ w = w :=
      (Representation.mem_invariants _ _).1 hw ⟨t, Ideal.coe_mem_inertia.1 h3⟩
    rw [rep_apply] at h4
    have h5 : ((ρ τ).val 0 0 - 1) • w = 0 := by rw [sub_smul, one_smul, h4, sub_self]
    exact (smul_eq_zero.1 h5).resolve_left (sub_ne_zero.2 hτ)
  rw [h, finrank_bot]

theorem absNorm_eq (v : Pl ℚ) :
    Ideal.absNorm v.asIdeal = (Rat.HeightOneSpectrum.primesEquiv v : Nat.Primes) := by
  change _ = Rat.HeightOneSpectrum.natGenerator v
  set p := Rat.HeightOneSpectrum.natGenerator v
  let e := Rat.IsIntegralClosure.intEquiv (𝓞 ℚ)
  have h1 : Ideal.span {(p : ℤ)} = v.asIdeal.map e := Rat.HeightOneSpectrum.span_natGenerator v
  have h2 : v.asIdeal = Ideal.span {(p : 𝓞 ℚ)} := by
    have h3 : v.asIdeal = (v.asIdeal.map e).map e.symm := by
      rw [Ideal.map_symm, Ideal.comap_map_of_bijective _ e.bijective]
    rw [h3, ← h1, Ideal.map_span, Set.image_singleton]
    simp
  rw [h2, Ideal.absNorm_span_singleton]
  have h4 : (p : 𝓞 ℚ) = algebraMap ℤ (𝓞 ℚ) (p : ℤ) := by simp
  rw [h4, Algebra.norm_algebraMap, RingOfIntegers.rank]
  simp

theorem absNorm_prime (v : Pl ℚ) : (Ideal.absNorm v.asIdeal).Prime := by
  rw [absNorm_eq]; exact (Rat.HeightOneSpectrum.primesEquiv v).2

theorem absNorm_mem_P {v : Pl ℚ} (Φ : FrobAt L v) : ((Ideal.absNorm v.asIdeal : ℕ) : 𝓞 L) ∈ Φ.P := by
  have h1 : ((Ideal.absNorm v.asIdeal : ℕ) : 𝓞 ℚ) ∈ v.asIdeal := Ideal.absNorm_mem _
  have := Φ.lies
  have h0 : v.asIdeal = Φ.P.under (𝓞 ℚ) := Ideal.LiesOver.over
  have h2 : ∀ n : 𝓞 ℚ, n ∈ v.asIdeal → algebraMap (𝓞 ℚ) (𝓞 L) n ∈ Φ.P := fun n hn => by
    rw [h0] at hn; exact hn
  simpa using h2 _ h1

theorem factor [IsGalois ℚ L] (h : ProfiniteHilbertTheory) {m : ℕ} [NeZero m] {ζ : L} {χ : DirichletCharacter ℂ m}
    {ρ : Gal(L/ℚ) →* GL (Fin 1) ℂ} (hζ : IsPrimitiveRoot ζ m) (hχ : χ.IsPrimitive)
    (hρ : ∀ (σ : Gal(L/ℚ)) (a : ℕ), σ ζ = ζ ^ a → (ρ σ).val 0 0 = χ a)
    {v : Pl ℚ} (Φ : FrobAt L v) (x : ℂ) :
    Φ.euler ρ x = 1 - χ (Ideal.absNorm v.asIdeal : ℕ) * x := by
  have hp := absNorm_prime v
  have hpP := absNorm_mem_P Φ
  have hfr := Φ.frob
  have hPp := Φ.prime
  generalize Ideal.absNorm v.asIdeal = p at *
  have : Fact p.Prime := ⟨hp⟩
  have : CharP (𝓞 L ⧸ Φ.P) p := by
    have : Nontrivial (𝓞 L ⧸ Φ.P) := Ideal.Quotient.nontrivial_iff.2 hPp.ne_top
    refine (CharP.charP_iff_prime_eq_zero hp).2 ?_
    rw [← map_natCast (Ideal.Quotient.mk Φ.P)]
    exact Ideal.Quotient.eq_zero_iff_mem.2 hpP
  obtain ⟨z, hz⟩ : ∃ z : 𝓞 L, (z : L) = ζ := ⟨⟨ζ, hζ.isIntegral (NeZero.pos m)⟩, rfl⟩
  have hzm : z ^ m = 1 := Subtype.ext (by
    change (z : L) ^ m = 1
    rw [hz, hζ.pow_eq_one])
  by_cases hpm : p ∣ m
  · obtain ⟨a, e, m', ha, hχa, hm, hmod⟩ := exists_unit hp hpm χ hχ
    have h1 : (Ideal.Quotient.mk Φ.P z) ^ (p ^ e * m') = 1 := by
      rw [← hm, ← map_pow, hzm, map_one]
    have h2 := pow_one_of_char p h1
    have h3 : z ^ a - z ∈ Φ.P := by
      refine Ideal.Quotient.eq.1 ?_
      rw [map_pow, pow_eq_pow_mod a h2, hmod, ← pow_eq_pow_mod 1 h2, pow_one]
    obtain ⟨τ, hτ1, hτ2, hτ3⟩ := exists_inertia h hζ z hz Φ.P hPp a ha h3
    have h4 : (ρ τ).val 0 0 ≠ 1 := by rw [hρ τ a hτ3]; exact hχa
    have h5 : χ (p : ZMod m) = 0 := by
      refine MulChar.map_nonunit χ ?_
      rw [ZMod.isUnit_iff_coprime]
      exact fun hc => hp.one_lt.ne' (Nat.eq_one_of_dvd_coprimes hc dvd_rfl hpm)
    rw [euler_pow, finrank_inv_zero Φ ρ τ hτ1 hτ2 h4, h5]
    simp
  · have hmP : (m : 𝓞 L) ∉ Φ.P := fun hc => hpm ((CharP.cast_eq_zero_iff (𝓞 L ⧸ Φ.P) p m).1 (by
      rw [← map_natCast (Ideal.Quotient.mk Φ.P)]
      exact Ideal.Quotient.eq_zero_iff_mem.2 hc))
    have hI : ∀ i ∈ Φ.P.inertia Gal(L/ℚ), (ρ i).val 0 0 = 1 := by
      intro i hi
      have h1 : i • z = z := eq_of_sub_mem Φ.P (by rw [← smul_pow', hzm, smul_one]) hzm (hi z) hmP
      have h2 : i ζ = ζ ^ 1 := by
        rw [pow_one, ← hz]; exact congrArg (fun y : 𝓞 L => (y : L)) h1
      rw [hρ i 1 h2]; simp
    have h1 : (Φ.σ : Gal(L/ℚ)) • z = z ^ p := eq_of_sub_mem Φ.P (by rw [← smul_pow', hzm, smul_one])
      (by rw [← pow_mul, mul_comm, pow_mul, hzm, one_pow]) (hfr z) hmP
    have h2 : (Φ.σ : Gal(L/ℚ)) ζ = ζ ^ p := by
      rw [← hz]; exact congrArg (fun y : 𝓞 L => (y : L)) h1
    rw [euler_pow, finrank_inv_one Φ ρ hI, pow_one, hρ _ p h2, mul_comm]
end ArtinSatoTate.RootsOfUnityResidue
end
end
section
open NumberField IsDedekindDomain
noncomputable section
namespace ArtinSatoTate

theorem sanDir (h : ProfiniteHilbertTheory) : ArtinLIsDirichletL := by
  intro L _ _ _ m _ ζ χ ρ hζ hχ hρ Φ s hs
  have h1 := DirichletCharacter.LSeries_eulerProduct_hasProd χ hs
  rw [← DirichletCharacter.LFunction_eq_LSeries χ hs] at h1
  have key : ∀ w : Pl ℚ, ((Φ w).euler ρ ((Ideal.absNorm w.asIdeal : ℂ) ^ (-s)))⁻¹ =
      (1 - χ ((Rat.HeightOneSpectrum.primesEquiv w : Nat.Primes) : ℕ) *
        (((Rat.HeightOneSpectrum.primesEquiv w : Nat.Primes) : ℕ) : ℂ) ^ (-s))⁻¹ := by
    intro w
    rw [RootsOfUnityResidue.factor h hζ hχ hρ (Φ w), RootsOfUnityResidue.absNorm_eq w]
  refine ((Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm.hasProd_iff).1 ?_
  convert h1 using 1
  funext p
  simp only [Function.comp_apply]
  rw [key, Equiv.apply_symm_apply]
end ArtinSatoTate
end
end
section
open NumberField IsDedekindDomain
open scoped Pointwise
noncomputable section
namespace ArtinSatoTate
namespace InvariantComplement₂
variable {F L : Type} [Field F] [NumberField F] [Field L] [Algebra F L]
variable {V : Type} [AddCommGroup V] [Module ℂ V]

theorem exists_rep [FiniteDimensional ℂ V] (τ : Representation ℂ Gal(L/F) V) :
    ∃ (N : ℕ) (ρ : Gal(L/F) →* GL (Fin N) ℂ) (e : V ≃ₗ[ℂ] (Fin N → ℂ)),
      ∀ g y, e (τ g y) = rep ρ g (e y) := by
  let e := (Module.finBasis ℂ V).equivFun
  let f : Gal(L/F) →* Matrix (Fin (Module.finrank ℂ V)) (Fin (Module.finrank ℂ V)) ℂ :=
    { toFun := fun g => LinearMap.toMatrix' (e.toLinearMap ∘ₗ τ g ∘ₗ e.symm.toLinearMap)
      map_one' := by
        rw [map_one]
        have : e.toLinearMap ∘ₗ (1 : V →ₗ[ℂ] V) ∘ₗ e.symm.toLinearMap = LinearMap.id := by
          ext; simp
        rw [this, LinearMap.toMatrix'_id]
      map_mul' := fun a b => by
        rw [← LinearMap.toMatrix'_comp, map_mul]
        congr 1
        ext; simp }
  refine ⟨_, f.toHomUnits, e, fun g y => ?_⟩
  simp [rep, f]

theorem artin_split (hF : Form) {τ : Representation ℂ Gal(L/F) V} [FiniteDimensional ℂ V]
    (W W' : Subrepresentation τ) (hc : IsCompl W.toSubmodule W'.toSubmodule) {Λ₁ Λ₂ : ℂ → ℂ}
    (h₁ : IsArtinR W.toRepresentation Λ₁) (h₂ : IsArtinR W'.toRepresentation Λ₂) :
    IsArtinR τ (fun s => Λ₁ s * Λ₂ s) := by
  intro Φ s hs
  have h := (h₁ Φ s hs).mul (h₂ Φ s hs)
  have e : (fun v => ((Φ v).eulerR τ ((Ideal.absNorm v.asIdeal : ℂ) ^ (-s)))⁻¹) = fun v =>
      ((Φ v).eulerR W.toRepresentation ((Ideal.absNorm v.asIdeal : ℂ) ^ (-s)))⁻¹ *
      ((Φ v).eulerR W'.toRepresentation ((Ideal.absNorm v.asIdeal : ℂ) ^ (-s)))⁻¹ := by
    funext v
    rw [(hF F L v (Φ v) V τ _).2.1 W W' hc, mul_inv]
  rw [e]
  exact h

theorem compl_sub {τ : Representation ℂ Gal(L/F) V} {W W' : Subrepresentation τ}
    (hc : IsCompl W W') : IsCompl W.toSubmodule W'.toSubmodule :=
  ⟨disjoint_iff.2 (congrArg Subrepresentation.toSubmodule hc.inf_eq_bot),
    codisjoint_iff.2 (congrArg Subrepresentation.toSubmodule hc.sup_eq_top)⟩

theorem inv_sub {τ : Representation ℂ Gal(L/F) V} (h : τ.invariants = ⊥)
    (W : Subrepresentation τ) : W.toRepresentation.invariants = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro y hy
  have : (y : V) ∈ τ.invariants := fun g => congrArg Subtype.val (hy g)
  rw [h] at this
  exact Subtype.ext ((Submodule.mem_bot ℂ).1 this)

theorem finiteDimensional_of_numberField [NumberField L] : FiniteDimensional F L :=
  Module.Finite.of_restrictScalars_finite ℚ F L

theorem irr_scal {N : ℕ} {ρ : Gal(L/F) →* GL (Fin N) ℂ} (hI : (rep ρ).IsIrreducible)
    (c : Gal(L/F)) (hc : c ∈ Subgroup.center Gal(L/F)) : ∃ a : ℂ, rep ρ c = a • 1 := by
  have hnt : Nontrivial (Fin N → ℂ) := by
    by_contra h
    rw [not_nontrivial_iff_subsingleton] at h
    have : (⊥ : Subrepresentation (rep ρ)) = ⊤ := by
      apply Subrepresentation.toSubmodule_injective
      exact Subsingleton.elim _ _
    exact bot_ne_top this
  obtain ⟨a, ha⟩ := Module.End.exists_eigenvalue (rep ρ c)
  let U : Subrepresentation (rep ρ) :=
    ⟨Module.End.eigenspace (rep ρ c) a, fun g v hv => by
      rw [Module.End.mem_eigenspace_iff] at hv ⊢
      have hcg : c * g = g * c := (Subgroup.mem_center_iff.1 hc g).symm
      have h1 : rep ρ c (rep ρ g v) = rep ρ g (rep ρ c v) := by
        rw [← Module.End.mul_apply, ← map_mul, hcg, map_mul, Module.End.mul_apply]
      rw [h1, hv, map_smul]⟩
  rcases hI.eq_bot_or_eq_top U with h | h
  · exact (ha (congrArg Subrepresentation.toSubmodule h)).elim
  · refine ⟨a, LinearMap.ext fun v => ?_⟩
    have hv : v ∈ U.toSubmodule := by
      rw [congrArg Subrepresentation.toSubmodule h]; trivial
    simpa using Module.End.mem_eigenspace_iff.1 hv

theorem irr_transport [FiniteDimensional ℂ V] {τ : Representation ℂ Gal(L/F) V} {N : ℕ}
    {ρ : Gal(L/F) →* GL (Fin N) ℂ} (e : V ≃ₗ[ℂ] (Fin N → ℂ))
    (he : ∀ g y, e (τ g y) = rep ρ g (e y)) (hI : τ.IsIrreducible) : (rep ρ).IsIrreducible := by
  have hnt : Nontrivial (Subrepresentation (rep ρ)) := by
    refine ⟨⊥, ⊤, fun h => ?_⟩
    have h0 : (⊥ : Subrepresentation τ) = ⊤ := by
      apply Subrepresentation.toSubmodule_injective
      have : Subsingleton (Fin N → ℂ) := by
        have h1 : (⊥ : Submodule ℂ (Fin N → ℂ)) = ⊤ := congrArg Subrepresentation.toSubmodule h
        exact (Submodule.subsingleton_iff ℂ).1 (subsingleton_of_bot_eq_top h1)
      have : Subsingleton V := e.toEquiv.subsingleton
      exact Subsingleton.elim _ _
    exact bot_ne_top h0
  refine { eq_bot_or_eq_top := fun U => ?_ }
  let U' : Subrepresentation τ := ⟨U.toSubmodule.comap e.toLinearMap, fun g v hv => by
    simp only [Submodule.mem_comap, LinearEquiv.coe_coe] at hv ⊢
    rw [he]; exact U.apply_mem_toSubmodule g hv⟩
  rcases hI.eq_bot_or_eq_top U' with h | h
  · left
    apply Subrepresentation.toSubmodule_injective
    change U.toSubmodule = ⊥
    rw [Submodule.eq_bot_iff]
    intro x hx
    have hx' : e.symm x ∈ U'.toSubmodule := by simpa [U'] using hx
    rw [congrArg Subrepresentation.toSubmodule h] at hx'
    simpa using (Submodule.mem_bot ℂ).1 hx'
  · right
    apply Subrepresentation.toSubmodule_injective
    change U.toSubmodule = ⊤
    rw [Submodule.eq_top_iff']
    intro x
    have hx' : e.symm x ∈ U'.toSubmodule := by
      rw [congrArg Subrepresentation.toSubmodule h]; trivial
    simpa [U'] using hx'

theorem artin_irr [NumberField L] [IsGalois F L] [IsTotallyReal F] (hA : Artin) (hF : Form)
    (hK : OpenKer) (hC : ComplexConjCentral F L) [FiniteDimensional ℂ V] (τ : Representation ℂ Gal(L/F) V)
    (hinv : τ.invariants = ⊥) (hI : τ.IsIrreducible) :
    ∃ Λ : ℂ → ℂ, Differentiable ℂ Λ ∧ IsArtinR τ Λ := by
  obtain ⟨N, ρ, e, he⟩ := exists_rep τ
  have hI' := irr_transport e he hI
  have hfin := finiteDimensional_of_numberField (F := F) (L := L)
  have hcont : Continuous ρ := ((hK F L N ρ).1).2 ⟨⊤, inferInstance, fun σ hσ => by
    rw [IntermediateField.fixingSubgroup_top] at hσ
    rw [(Subgroup.mem_bot.1 hσ), map_one]⟩
  have hne : ρ ≠ 1 := by
    rintro rfl
    have htop : ∀ y : V, y ∈ τ.invariants := fun y g => by
      apply e.injective
      rw [he]
      simp [rep]
    have hs : Subsingleton V := ⟨fun a b => by
      have ha := htop a; have hb := htop b
      rw [hinv] at ha hb
      rw [(Submodule.mem_bot ℂ).1 ha, (Submodule.mem_bot ℂ).1 hb]⟩
    have h0 : (⊥ : Subrepresentation τ) = ⊤ := by
      apply Subrepresentation.toSubmodule_injective
      exact Subsingleton.elim _ _
    exact bot_ne_top h0
  obtain ⟨Λ, hd, hΛ⟩ := hA F L N ρ hcont hI' hne
    (fun φ c hc => irr_scal hI' c (hC φ c hc))
  refine ⟨Λ, hd, fun Φ s hs => ?_⟩
  have h := hΛ Φ s hs
  have e' : (fun v => ((Φ v).eulerR τ ((Ideal.absNorm v.asIdeal : ℂ) ^ (-s)))⁻¹) =
      fun v => ((Φ v).euler ρ ((Ideal.absNorm v.asIdeal : ℂ) ^ (-s)))⁻¹ := by
    funext v
    rw [FrobAt.euler_eq, (hF F L v (Φ v) V τ _).1 _ (rep ρ) e he]
  rw [e']
  exact h

theorem artin_zero [FiniteDimensional ℂ V] (hF : Form) (τ : Representation ℂ Gal(L/F) V)
    (h0 : Module.finrank ℂ V = 0) : IsArtinR τ (fun _ => 1) := by
  intro Φ s _
  have e' : (fun v => ((Φ v).eulerR τ ((Ideal.absNorm v.asIdeal : ℂ) ^ (-s)))⁻¹) = fun _ => 1 := by
    funext v
    rw [(hF F L v (Φ v) V τ _).2.2.2 h0, inv_one]
  rw [e']
  exact hasProd_one

theorem noInv_aux [NumberField L] [IsGalois F L] [IsTotallyReal F] (hA : Artin) (hF : Form)
    (hK : OpenKer) (hC : ComplexConjCentral F L) (n : ℕ) : ∀ (V : Type) [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (τ : Representation ℂ Gal(L/F) V), Module.finrank ℂ V = n →
    τ.invariants = ⊥ → ∃ Λ : ℂ → ℂ, Differentiable ℂ Λ ∧ IsArtinR τ Λ := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro V _ _ _ τ hn hinv
  by_cases h0 : n = 0
  · exact ⟨fun _ => 1, differentiable_const _, artin_zero hF τ (hn.trans h0)⟩
  by_cases hI : τ.IsIrreducible
  · exact artin_irr hA hF hK hC τ hinv hI
  have hfin := finiteDimensional_of_numberField (F := F) (L := L)
  have hnt : Nontrivial V := by
    apply Module.nontrivial_of_finrank_pos (R := ℂ)
    omega
  have hnt' : (⊥ : Subrepresentation τ) ≠ ⊤ := fun h => by
    have h1 : (⊥ : Submodule ℂ V) = ⊤ := congrArg Subrepresentation.toSubmodule h
    exact bot_ne_top h1
  have hex : ∃ U : Subrepresentation τ, U ≠ ⊥ ∧ U ≠ ⊤ := by
    by_contra hcon
    push Not at hcon
    have hs : ∀ U : Subrepresentation τ, U = ⊥ ∨ U = ⊤ := fun U =>
      (em (U = ⊥)).imp_right (hcon U)
    exact hI { exists_pair_ne := ⟨⊥, ⊤, hnt'⟩, eq_bot_or_eq_top := hs }
  obtain ⟨U, hU0, hU1⟩ := hex
  obtain ⟨U', hc⟩ := exists_isCompl U
  have hU'1 : U' ≠ ⊤ := fun h => hU0 (by simpa [h] using hc.inf_eq_bot)
  have lt : ∀ W : Subrepresentation τ, W ≠ ⊤ → Module.finrank ℂ W.toSubmodule < n := fun W hW => by
    rw [← hn]
    apply Submodule.finrank_lt
    intro h
    exact hW (Subrepresentation.toSubmodule_injective h)
  obtain ⟨Λ₁, d₁, h₁⟩ := ih _ (lt U hU1) U.toSubmodule U.toRepresentation rfl (inv_sub hinv U)
  obtain ⟨Λ₂, d₂, h₂⟩ := ih _ (lt U' hU'1) U'.toSubmodule U'.toRepresentation rfl (inv_sub hinv U')
  exact ⟨_, d₁.mul d₂, artin_split hF U U' (compl_sub hc) h₁ h₂⟩
end InvariantComplement₂

theorem noInv (hA : Artin) (hF : Form) (hK : OpenKer) : NoInv := by
  intro F L _ _ _ _ _ _ _ hC V _ _ _ τ hinv
  exact InvariantComplement₂.noInv_aux hA hF hK hC _ V τ rfl hinv

theorem dedekind_of (hN : NoInv) (hC : GaloisClosureStatement) (hP : DedekindZetaEqInducedL) (hF : Form) (hZ : EulerZ)
    (hS : FrobeniusExistsAtEveryPlace) : Dedekind := by
  intro F K _ _ _ _ _ _ hKc
  obtain ⟨L, _, _, _, _, _, _, hCen⟩ := hC F K hKc
  have hfinL := InvariantComplement₂.finiteDimensional_of_numberField (F := F) (L := L)
  have hfinK := InvariantComplement₂.finiteDimensional_of_numberField (F := F) (L := K)
  have hX : Finite (K →ₐ[F] L) := inferInstance
  let τ := perm Gal(L/F) (K →ₐ[F] L)
  obtain ⟨hz, h1⟩ := hP F K L
  let I : Subrepresentation τ := ⟨τ.invariants, fun g v hv h => by
    rw [hv g, hv h]⟩
  obtain ⟨W, hc⟩ := exists_isCompl I
  have hinv : W.toRepresentation.invariants = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro y hy
    have hyI : (y : (K →ₐ[F] L) → ℂ) ∈ I.toSubmodule := fun g => congrArg Subtype.val (hy g)
    have hyW : (y : (K →ₐ[F] L) → ℂ) ∈ W.toSubmodule := y.2
    have hd := (InvariantComplement₂.compl_sub hc).disjoint
    exact Subtype.ext ((Submodule.disjoint_def.1 hd) _ hyI hyW)
  obtain ⟨Λ, hd, hΛ⟩ := hN F L hCen _ W.toRepresentation hinv
  refine ⟨Λ, hd, fun s hs => ?_⟩
  let Φ : ∀ v, FrobAt L v := fun v => (hS F L v).some
  have hprod := (hΛ Φ s hs).mul (hZ F s hs)
  have e' : (fun v : Pl F => ((Φ v).eulerR τ ((Ideal.absNorm v.asIdeal : ℂ) ^ (-s)))⁻¹) = fun v =>
      ((Φ v).eulerR W.toRepresentation ((Ideal.absNorm v.asIdeal : ℂ) ^ (-s)))⁻¹ *
      (1 - (Ideal.absNorm v.asIdeal : ℂ) ^ (-s))⁻¹ := by
    funext v
    have hf := hF F L v (Φ v) _ τ ((Ideal.absNorm v.asIdeal : ℂ) ^ (-s))
    rw [hf.2.1 I W (InvariantComplement₂.compl_sub hc)]
    have hI1 := (hF F L v (Φ v) _ I.toRepresentation ((Ideal.absNorm v.asIdeal : ℂ) ^ (-s))).2.2.1
      h1 (fun g => LinearMap.ext fun y => Subtype.ext (y.2 g))
    rw [hI1, mul_inv, mul_comm]
  have hzs := hz Φ s hs
  rw [show (fun v => ((Φ v).eulerR (perm Gal(L/F) (K →ₐ[F] L)) ((Ideal.absNorm v.asIdeal : ℂ) ^ (-s)))⁻¹)
    = _ from e'] at hzs
  exact hzs.unique hprod
end ArtinSatoTate
end
end
section
open NumberField IsDedekindDomain
open scoped Pointwise
noncomputable section
namespace ArtinSatoTate.EmbeddingsAndPrimes
set_option linter.all false

variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L] {v : Pl F}

theorem coe_smul (g : Gal(L/F)) (x : 𝓞 L) : ((g • x : 𝓞 L) : L) = g (x : L) := rfl

theorem smulComm : SMulCommClass Gal(L/F) (𝓞 F) (𝓞 L) := ⟨fun g a x => by
  apply RingOfIntegers.ext
  rw [coe_smul, Algebra.smul_def, Algebra.smul_def]
  simp only [coe_smul, map_mul, mul_eq_mul_right_iff, map_eq_zero]
  left
  exact g.commutes (a : F)⟩

theorem P_ne_bot (Φ : FrobAt L v) : Φ.P ≠ ⊥ := by
  haveI := Φ.lies
  exact Ideal.ne_bot_of_liesOver_of_ne_bot v.ne_bot Φ.P

theorem P_max (Φ : FrobAt L v) : Φ.P.IsMaximal :=
  Φ.prime.isMaximal (P_ne_bot Φ)

theorem frob_mk (Φ : FrobAt L v) (x : 𝓞 L) :
    Ideal.Quotient.mk Φ.P ((Φ.σ : Gal(L/F)) • x) =
      Ideal.Quotient.mk Φ.P x ^ Ideal.absNorm v.asIdeal := by
  rw [← map_pow]
  exact Ideal.Quotient.eq.2 (Φ.frob x)

theorem frob_pow_mk (Φ : FrobAt L v) (m : ℕ) (x : 𝓞 L) :
    Ideal.Quotient.mk Φ.P (((Φ.σ : Gal(L/F)) ^ m) • x) =
      Ideal.Quotient.mk Φ.P x ^ (Ideal.absNorm v.asIdeal ^ m) := by
  induction m with
  | zero => simp
  | succ m ih => rw [pow_succ', mul_smul, frob_mk, ih, ← pow_mul, pow_succ]

theorem pow_mem_stab (Φ : FrobAt L v) (m : ℕ) :
    ((Φ.σ : Gal(L/F)) ^ m) ∈ MulAction.stabilizer Gal(L/F) Φ.P :=
  Subgroup.pow_mem _ Φ.σ.2 m

theorem inv_mul_mem_inertia {P : Ideal (𝓞 L)} {g h : Gal(L/F)}
    (hh : h ∈ MulAction.stabilizer Gal(L/F) P)
    (e : ∀ x : 𝓞 L, Ideal.Quotient.mk P (g • x) = Ideal.Quotient.mk P (h • x)) :
    h⁻¹ * g ∈ P.inertia Gal(L/F) := by
  intro x
  have h1 : g • x - h • x ∈ P := Ideal.Quotient.eq.1 (e x)
  have h2 : (h⁻¹ * g) • x - x = h⁻¹ • (g • x - h • x) := by
    rw [smul_sub, mul_smul, inv_smul_smul]
  rw [h2]
  have h3 : h⁻¹ • (g • x - h • x) ∈ h⁻¹ • P := Ideal.smul_mem_pointwise_smul _ _ _ h1
  rwa [(MulAction.mem_stabilizer_iff.1 (inv_mem hh))] at h3

theorem exists_pow (Φ : FrobAt L v) {d : Gal(L/F)} (hd : d ∈ MulAction.stabilizer Gal(L/F) Φ.P) :
    ∃ (m : ℕ) (i : Gal(L/F)), i ∈ Φ.P.inertia Gal(L/F) ∧ d = (Φ.σ : Gal(L/F)) ^ m * i := by
  haveI := smulComm (F := F) (L := L)
  haveI := Φ.lies
  haveI := Φ.prime
  haveI := P_max Φ
  haveI : v.asIdeal.IsMaximal := v.isMaximal
  letI := Ideal.Quotient.field Φ.P
  letI := Ideal.Quotient.field v.asIdeal
  haveI : Finite (𝓞 L ⧸ Φ.P) := Ideal.finiteQuotientOfFreeOfNeBot _ (P_ne_bot Φ)
  haveI : Finite (𝓞 F ⧸ v.asIdeal) := Ideal.finiteQuotientOfFreeOfNeBot _ v.ne_bot
  letI := Fintype.ofFinite (𝓞 F ⧸ v.asIdeal)
  have hq : Fintype.card (𝓞 F ⧸ v.asIdeal) = Ideal.absNorm v.asIdeal := by
    rw [Ideal.absNorm_apply, Submodule.cardQuot_apply, Nat.card_eq_fintype_card]
  obtain ⟨n, hn⟩ := (FiniteField.bijective_frobeniusAlgEquivOfAlgebraic_pow (𝓞 F ⧸ v.asIdeal)
    (𝓞 L ⧸ Φ.P)).2 (Ideal.Quotient.stabilizerHom Φ.P v.asIdeal Gal(L/F) ⟨d, hd⟩)
  refine ⟨n.1, _, inv_mul_mem_inertia (pow_mem_stab Φ n.1) (fun x => ?_), (mul_inv_cancel_left _ _).symm⟩
  have h1 := DFunLike.congr_fun hn (Ideal.Quotient.mk Φ.P x)
  rw [frob_pow_mk, ← hq]
  simp only [AlgEquiv.coe_pow, FiniteField.coe_frobeniusAlgEquivOfAlgebraic_iterate] at h1
  exact (h1.trans (Ideal.Quotient.stabilizerHom_apply Φ.P v.asIdeal Gal(L/F) ⟨d, hd⟩ x)).symm
end ArtinSatoTate.EmbeddingsAndPrimes
end
end
