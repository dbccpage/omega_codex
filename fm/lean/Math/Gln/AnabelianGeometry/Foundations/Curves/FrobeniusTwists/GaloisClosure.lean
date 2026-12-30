import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.FrobeniusTwists.Statements
import Gln.AnabelianGeometry.Foundations.Curves.FrobeniusTwists.AutomorphismExtension
import Gln.AnabelianGeometry.Foundations.Curves.FrobeniusTwists.NormalClosure
import Gln.AnabelianGeometry.Foundations.Curves.FrobeniusTwists.FiniteOrbits
import Gln.AnabelianGeometry.Foundations.Curves.FrobeniusTwists.FiniteExtension
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.CharacteristicTwo.OrdinaryGenus

namespace PadicSections
namespace G
namespace GaloisClosureFrobenius

open B WeilBoundSetting FixedPlaceAsymptotics IntermediateField

variable {k L : Type} [Field k] [Field L] [Algebra k L]

theorem constantAut_pow_apply_eq_iterate (s : ConstantPreservingAut₃ k L) (n : ℕ) (x : L) : (constantAutPow s n).σ x = (⇑s.σ)^[n] x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', ← ih]
    rfl

theorem iter_const {p g d : ℕ} {s : ConstantPreservingAut₃ k L} (hs : Frob p k L g d s) (n : ℕ) (c : k) :
    (⇑s.σ)^[n] (algebraMap k L c) = algebraMap k L (c ^ (p ^ (d * n))) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, hs.const, ← pow_mul, ← pow_add, mul_add, mul_one]

theorem adj_stab (ρ : L ≃+* L) (hk : ∀ c : k, ∃ c' : k, ρ (algebraMap k L c) = algebraMap k L c')
    (t : L) (ht : ρ t = t) : ∀ x ∈ adjoin k {t}, ρ x ∈ adjoin k {t} := by
  let K' : IntermediateField k L :=
    { (adjoin k {t}).toSubfield.comap ρ.toRingHom with
      algebraMap_mem' := fun c => by
        obtain ⟨c', h⟩ := hk c
        change ρ (algebraMap k L c) ∈ adjoin k {t}
        rw [h]; exact (adjoin k {t}).algebraMap_mem c' }
  have hle : adjoin k {t} ≤ K' := by
    rw [adjoin_le_iff, Set.singleton_subset_iff]
    change ρ t ∈ adjoin k {t}
    rw [ht]; exact mem_adjoin_simple_self k t
  exact fun x hx => hle hx

end GaloisClosureFrobenius
end G
end PadicSections

namespace PadicSections
namespace G
namespace GaloisClosureFrobenius

open B WeilBoundSetting FixedPlaceAsymptotics IntermediateField

theorem pack {p : ℕ} {k L M : Type} [Field k] [Field L] [Algebra k L] [Field M] [Algebra L M]
    {g d b : ℕ} {s : ConstantPreservingAut₃ k L} (hs : Frob p k L g d s) (hb : 1 ≤ b) (t : L)
    (ht : Transcendental k t)
    (hfd0 : FiniteDimensional (adjoin k {t}) M) (hgal0 : IsGalois (adjoin k {t}) M) (φ0 : M ≃+* M)
    (hφ : ∀ y, φ0 (algebraMap L M y) = algebraMap L M ((⇑s.σ)^[b] y))
    (horb : ∀ x : M, {z | ∃ m : ℕ, (⇑φ0)^[m] x = z}.Finite) :
    ∃ (_ : Algebra k M) (_ : IsScalarTower k L M)
      (_ : FiniteDimensional L M) (_ : IsGalois L M)
      (_ : FiniteDimensional (IntermediateField.adjoin k {algebraMap L M t}) M)
      (_ : IsGalois (IntermediateField.adjoin k {algebraMap L M t}) M)
      (c g' : ℕ) (φ : ConstantPreservingAut₃ k M), 1 ≤ c ∧ Frob p k M g' (d * (b * c)) φ ∧
      ∀ x : L, φ.σ (algebraMap L M x) = algebraMap L M ((⇑s.σ)^[b * c] x) := by
  have := hfd0
  have := hgal0
  let ak : Algebra k M := ((algebraMap L M).comp (algebraMap k L)).toAlgebra
  have hst : IsScalarTower k L M := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have fdL : FiniteDimensional L M := Module.Finite.of_restrictScalars_finite (adjoin k {t}) L M
  have galL : IsGalois L M := IsGalois.tower_top_of_isGalois (adjoin k {t}) L M
  let f : L →ₐ[k] M := IsScalarTower.toAlgHom k L M
  have hmap : (adjoin k {t}).map f = adjoin k {algebraMap L M t} := by
    rw [adjoin_map, Set.image_singleton]; rfl
  let e : adjoin k {t} ≃+* adjoin k {algebraMap L M t} :=
    ((adjoin k {t}).equivMap f).toRingEquiv.trans (IntermediateField.equivOfEq hmap).toRingEquiv
  have he : (algebraMap (adjoin k {algebraMap L M t}) M).comp (e : _ →+* _) =
      ((RingEquiv.refl M : M ≃+* M) : M →+* M).comp (algebraMap (adjoin k {t}) M) := by
    ext a
    change ((e a : adjoin k {algebraMap L M t}) : M) = algebraMap (adjoin k {t}) M a
    rw [IsScalarTower.algebraMap_apply (adjoin k {t}) L M]
    rfl
  have fd' : FiniteDimensional (adjoin k {algebraMap L M t}) M :=
    Module.Finite.of_equiv_equiv e (RingEquiv.refl M) he
  have gal' : IsGalois (adjoin k {algebraMap L M t}) M := IsGalois.of_equiv_equiv he
  have hq : 0 < p ^ (d * b) := pow_pos hs.prime.pos _
  have hconst : ∀ c : k, φ0 (algebraMap k M c) = algebraMap k M (c ^ (p ^ (d * b))) := by
    intro c
    change φ0 (algebraMap L M (algebraMap k L c)) = algebraMap L M (algebraMap k L _)
    rw [hφ, iter_const hs]
  have hclosed := hs.closed
  let φ : ConstantPreservingAut₃ k M :=
    { σ := φ0
      keep := fun c => ⟨_, hconst c⟩
      keep_symm := fun c => by
        obtain ⟨x, hx⟩ := IsAlgClosed.exists_pow_nat_eq c hq
        refine ⟨x, ?_⟩
        rw [RingEquiv.symm_apply_eq, hconst, hx] }
  have hfun : IsFunField k M := FunctionFieldOfFiniteExtension.funField_of_finite hs.closed hs.fun_field t ht fd'
  obtain ⟨g', hg'⟩ := funFieldHasGenus_holds k M hs.closed hfun
  refine ⟨ak, hst, fdL, galL, fd', gal', 1, g', φ, le_rfl, ?_, ?_⟩
  · refine ⟨hs.prime, hs.closed, hs.char, hs.existsPowPrimePowEqSelf, hfun, hg', ?_, ?_, horb⟩
    · rw [mul_one]; exact Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by have := hs.d_pos; omega)
        (by omega))
    · intro c; rw [mul_one]; exact hconst c
  · intro x; rw [mul_one]; exact hφ x

end GaloisClosureFrobenius
end G
end PadicSections

namespace PadicSections
namespace G

open B WeilBoundSetting FixedPlaceAsymptotics IntermediateField

theorem exists_galois_closure_frobenius : FixedPlaceAsymptotics.ExistsGaloisClosureFrobenius := by
  intro p k L _ _ _ g d s hs b t hb hbt ht hfd hsep
  let K0 : IntermediateField k L := adjoin k {t}
  let σ : L ≃+* L := (constantAutPow s b).σ
  have hσ : ∀ x, σ x = (⇑s.σ)^[b] x := GaloisClosureFrobenius.constantAut_pow_apply_eq_iterate s b
  have hσt : σ t = t := by rw [hσ]; exact hbt
  have h1 : ∀ x ∈ K0, σ x ∈ K0 := GaloisClosureFrobenius.adj_stab σ (constantAutPow s b).keep t hσt
  have h2 : ∀ x ∈ K0, σ.symm x ∈ K0 :=
    GaloisClosureFrobenius.adj_stab σ.symm (constantAutPow s b).keep_symm t (by rw [RingEquiv.symm_apply_eq, hσt])
  have := hfd
  have := hsep
  let ρ := AlgebraicClosureAutExtension.extEquiv σ
  have hρ : ∀ y, ρ (algebraMap L (AlgebraicClosure L) y) = algebraMap L (AlgebraicClosure L) (σ y) :=
    AlgebraicClosureAutExtension.extEquiv_alg σ
  let φ0 := NormalClosureRestriction.normalClosureRestrict K0 ρ σ hρ h1 h2
  have hfdN := NormalClosureRestriction.normalClosure_finiteDimensional K0
  have hgalN := NormalClosureRestriction.isGalois_NC K0
  have hφ : ∀ y, φ0 (algebraMap L (NormalClosureRestriction.NormalClosureInAlgClosure K0) y) =
      algebraMap L (NormalClosureRestriction.NormalClosureInAlgClosure K0) ((⇑s.σ)^[b] y) := by
    intro y
    rw [NormalClosureRestriction.normalClosureRestrict_alg, hσ]
  have hσf : (⇑σ) = (⇑s.σ)^[b] := funext hσ
  have horbL : ∀ y : L, {z | ∃ m : ℕ, (⇑(σ : L →+* L))^[m] y = z}.Finite := by
    intro y
    refine (hs.orb y).subset ?_
    rintro _ ⟨m, rfl⟩
    refine ⟨b * m, ?_⟩
    rw [Function.iterate_mul, RingEquiv.coe_toRingHom, hσf]
  have hcoe : ∀ (m : ℕ) (x : NormalClosureRestriction.NormalClosureInAlgClosure K0),
      (((⇑φ0)^[m] x : NormalClosureRestriction.NormalClosureInAlgClosure K0) : AlgebraicClosure L) = (⇑ρ)^[m] (x : AlgebraicClosure L) := by
    intro m
    induction m with
    | zero => intro x; rfl
    | succ m ih =>
      intro x
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih]
      rfl
  have horb : ∀ x : NormalClosureRestriction.NormalClosureInAlgClosure K0, {z | ∃ m : ℕ, (⇑φ0)^[m] x = z}.Finite := by
    intro x
    have hΩ := FiniteOrbitIntegral.orb_int (σ : L →+* L) (ρ : AlgebraicClosure L →+* AlgebraicClosure L)
      (fun y => hρ y) horbL (x : AlgebraicClosure L) (Algebra.IsIntegral.isIntegral _)
    refine (hΩ.preimage Subtype.val_injective.injOn).subset ?_
    rintro _ ⟨m, rfl⟩
    exact ⟨m, (hcoe m x).symm⟩
  obtain ⟨ak, hst, fdL, galL, fd', gal', c, g', φ, h⟩ := GaloisClosureFrobenius.pack hs hb t ht
    (Module.Finite.of_equiv_equiv (RingEquiv.refl _) (RingEquiv.refl _) (by ext a; rfl))
    (IsGalois.of_equiv_equiv (f := RingEquiv.refl _) (g := RingEquiv.refl _) (by ext a; rfl))
    φ0 hφ horb
  exact ⟨NormalClosureRestriction.NormalClosureInAlgClosure K0, inferInstance, ak, inferInstance, hst, fdL, galL, fd', gal', c, g', φ, h⟩

end G
end PadicSections
