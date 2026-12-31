import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.CuspidalCohomology.Defs
import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.Spherical.HarmonicVectors
noncomputable section
namespace ArtinSoluble.X.CuspidalCohomology
open NumberField Filter
open AdelicSymplecticBasics (Pl)
open AutomorphicComparison (Rp GLv)
open ArithmeticGroupCohomology (Level LocalisationVanishes GLa GLq rationalToAdelicGL₅ localToAdelicGL)
open LocallySymmetricDeRham (IsIsotypicVector OpenLev latticeImage)
variable {G 𝒢 T : Type} [Group G] [Group 𝒢] [CommRing T] [Algebra ℂ T] {M : Rp G}

open LocallySymmetricDeRham.LevelFixedVectors in
theorem op_pow {L : Level ℂ G} {a : L.Act T} {y t} {r : ℂ} (I : IsIsotypicVector L M y) (e : M.π.asAlgebraHom (a.op t) y = r • y) (c : ℂ) (m : ℕ) :
    M.π.asAlgebraHom (a.op ((t - algebraMap ℂ T c) ^ m)) y = (r - c) ^ m • y := by
  have al (c) : M.π.asAlgebraHom (a.op (algebraMap ℂ T c)) y = c • y := by rw [iso_congr I (a.alg c), AlgHom.commutes]; rfl
  have : M.π.asAlgebraHom (a.op (t - algebraMap ℂ T c)) y = (r - c) • y := by
    rw [sub_eq_add_neg, ← map_neg, iso_congr I (a.add _ _), map_add, LinearMap.add_apply, al, e]; module
  induction m with
  | zero => simpa using al 1
  | succ m ih => rw [pow_succ, iso_congr I (a.mul _ _), map_mul, Module.End.mul_apply, this, map_smul, ih]; module

section
variable {E : CharactersWithLocalConditions.Fld} [NumberField E] {N : ℕ} {P : AutomorphicRepresentationsGL.Cusp E (Fin N)} {s : Pl E → ℕ → T}

theorem IsEig.map {X Y : Type} [AddCommGroup X] [Module T X] [AddCommGroup Y] [Module T Y] {x : X} (h : IsEig P s x) (f : X →ₗ[T] Y) :
    IsEig P s (f x) := h.mono fun _ h j m => (h j m).imp fun _ e => by rw [← map_smul, e, map_zero]

theorem circle (X W : ℕ → ModuleCat.{0} T) (e0 : X 0 ≃ₗ[T] W 0) (e : ∀ k, X (k + 1) ≃ₗ[T] W (k + 1) × W k) {q : ℕ}
    (z : ∀ k < q, ∀ x : X k, IsEig P s x → x = 0) :
    (∀ k < q, ∀ x : W k, IsEig P s x → x = 0) ∧ ∃ φ : X q →ₗ[T] W q, Set.BijOn φ {x | IsEig P s x} {x | IsEig P s x} := by
  have low (k) (l : k < q) (x : W k) (h : IsEig P s x) : x = 0 := by
    obtain _ | k := k
    · simpa using z _ l _ (h.map e0.symm.toLinearMap)
    · simpa using z _ l _ ((h.map (.inl ..)).map (e k).symm.toLinearMap)
  use low
  obtain _ | q := q
  · exact ⟨e0, fun _ h => IsEig.map h _, e0.injective.injOn, fun x h => ⟨_, IsEig.map h e0.symm.toLinearMap, by simp⟩⟩
  have {x} (h : IsEig P s x) : (e q x).2 = 0 := low q q.lt_succ_self _ ((h.map (e q).toLinearMap).map (.snd ..))
  exact ⟨.fst .. ∘ₗ (e q).toLinearMap, fun _ h => IsEig.map h _, fun x a y b c => (e q).injective (Prod.ext c ((this a).trans (this b).symm)),
    fun x h => ⟨_, (IsEig.map h (.inl ..)).map (e q).symm.toLinearMap, by simp⟩⟩
end

variable [TopologicalSpace G] [TopologicalSpace 𝒢] {N : Submodule ℂ M.Y} (irr : UnitaryBaseChange.IsIrreducibleSubrepresentation M N) (e : G ≃ₜ* 𝒢) (ν : 𝒢 →* ℂˣ)

def twRep : Representation ℂ 𝒢 N where
  toFun a := (ν a).val • UnitaryBaseChange.LocA.invariantSubrepresentation₂ M N irr.2.1 (e.symm a)
  map_one' := by simp
  map_mul' _ _ := by simp [smul_smul, mul_comm]

theorem twRep_val (a y) : (twRep irr e ν a y).1 = (ν a).val • M.π (e.symm a) y := rfl

theorem twRep_alg {t t'} (h : MonoidAlgebra.mapDomain e t' = AutomorphicCohomology.CharacterTwistCohomology.twist ν t) (y) : ((twRep irr e ν).asAlgebraHom t y).1 = M.π.asAlgebraHom t' y := by
  have (t : MonoidAlgebra ℂ G) : MonoidAlgebra.mapDomain e.symm (.mapDomain e t) = t :=
    t.induction_linear (by simp) (by simp +contextual [MonoidAlgebra.mapDomain_add]) (by simp)
  rw [← this t', h]; clear h
  induction t using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a b x y => simp only [MonoidAlgebra.mapDomain_add, map_add, LinearMap.add_apply, Submodule.coe_add, x, y]
  | single g r => simp [AutomorphicCohomology.CharacterTwistCohomology.twist_single, twRep_val, smul_smul]

theorem twRep_irr : (twRep irr e ν).IsIrreducible := by
  have := Submodule.nontrivial_iff_ne_bot.2 irr.1
  have inj := (Submodule.map_injective_of_injective N.injective_subtype).comp (Subrepresentation.toSubmodule_injective (ρ := twRep irr e ν))
  refine @IsSimpleOrder.mk _ _ _ ⟨⊥, ⊤, fun h => bot_ne_top (α := Submodule ℂ N) (congrArg Subrepresentation.toSubmodule h)⟩ fun W =>
    (irr.2.2 _ (N.map_subtype_le W.toSubmodule) ?_).imp (fun h => inj (h.trans (Submodule.map_bot _).symm)) fun h => inj (h.trans N.map_subtype_top.symm)
  rintro g _ ⟨y, m, rfl⟩
  exact ⟨_, W.toSubmodule.smul_mem (ν (e g)).val⁻¹ (W.apply_mem_toSubmodule (e g) m), by simp [twRep_val]⟩

theorem twRep_iso {L : Level ℂ 𝒢} (one : ∀ u ∈ L.K, ν u = 1) (y : N) :
    IsIsotypicVector L ⟨N, twRep irr e ν⟩ y ↔ IsIsotypicVector (LocallySymmetricDeRham.pullLev e.toMulEquiv.toMonoidHom L) M y := by
  refine Subtype.forall.trans (e.surjective.forall.trans (Iff.trans (forall₂_congr fun g m => Subtype.ext_iff.trans ?_) Subtype.forall.symm))
  change (ν (e g)).val • M.π (e.symm (e g)) y = _ ↔ _
  rw [one (e g) m, e.symm_apply_apply, Units.val_one, one_smul]; rfl

theorem twRep_loc {H : Type} [Group H] {X Y : Rp H} {j : X.Y →ₗ[ℂ] M.Y} {f : X.Y ≃ₗ[ℂ] Y.Y} {a : H → G} {b : H → 𝒢} (j0 : j ≠ 0) (m : ∀ y, j y ∈ N)
    (hj : ∀ g y, j (X.π g y) = M.π (a g) (j y)) (hf : ∀ g y, Y.π g (f y) = (ν (b g)).val • f (X.π g y)) (ab : ∀ g, e (a g) = b g) :
    ∃ j : Y.Y →ₗ[ℂ] N, j ≠ 0 ∧ ∀ g y, j (Y.π g y) = twRep irr e ν (b g) (j y) :=
  ⟨j.codRestrict N m ∘ₗ f.symm.toLinearMap, fun h => j0 (LinearMap.ext fun y => by simpa using congr(($h (f y)).1)),
    fun g => f.surjective.forall.2 fun y => Subtype.ext (by simp [twRep_val, hf, hj, ← ab])⟩

variable [IsTopologicalGroup 𝒢] (hm : UnitaryBaseChange.IsSmoothAdmissibleUnitarisable M) (o : IsOpen (ν.ker : Set 𝒢))
include hm o

theorem twRep_smooth (y) : IsOpen {a | twRep irr e ν a y = y} := isOpen_iff_forall_mem_open.2 fun a h =>
  ⟨{b | ν (a⁻¹ * b) = 1 ∧ M.π (e.symm (a⁻¹ * b)) y = y}, fun b ⟨(x : ν (a⁻¹ * b) = 1), (z : M.π (e.symm (a⁻¹ * b)) y = y)⟩ => by
    have : twRep irr e ν (a⁻¹ * b) y = y := Subtype.ext (by rw [twRep_val, x, z]; simp)
    simpa using (congrArg (twRep irr e ν a) this).trans h,
  (o.inter ((hm.1 y).preimage (map_continuous e.symm))).preimage (continuous_const_mul a⁻¹), by simp⟩

theorem twRep_adm (U : Subgroup 𝒢) (oU : IsOpen (U : Set 𝒢)) : FiniteDimensional ℂ (Representation.invariants ((twRep irr e ν).comp U.subtype)) := by
  obtain ⟨W, _, m⟩ := hm.2.1.2 ((U ⊓ ν.ker).comap e.toMulEquiv.toMonoidHom) ((oU.inter o).preimage (map_continuous e))
  refine .of_injective ((N.subtype ∘ₗ Submodule.subtype _).codRestrict W fun y => m _ fun j h => ?_) fun x y h =>
    Subtype.ext (Subtype.ext (Subtype.ext_iff.1 h :))
  simpa [twRep_val, show ν (e j) = 1 from h.2] using congrArg Subtype.val (y.2 ⟨e j, h.1⟩)

end ArtinSoluble.X.CuspidalCohomology
