import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.FiniteGeneration.NeatGroups
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.Basic
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.Epsilon
noncomputable section
open scoped Classical Pointwise
open Filter Function
namespace ArtinAllFields.EF.Sh.HomologyFiniteGeneration
open ArtinAllFields.Ch ArtinAllFields.Ch.PD
open _root_.ArtinAllFields.Cx
variable {p N : ℕ} [Fact p.Prime] {K R W : Type} [Field K] [NumberField K] [CommRing R] [IsNoetherianRing R] [AddCommGroup W] [Module R W] (X : Side p K)
  {B : Set (Pos K)} {J : Subgroup (GA K N)} {𝒮 : Submodule R (GA K N → W)}

def reg : Representation R (GeneralLinearOver K N) (GA K N → W) := ⟨⟨fun γ => .funLeft R W ((X.emb γ)⁻¹ * ·), by ext; simp⟩, fun _ _ => by ext; simp [mul_assoc]⟩

theorem exists_boundaryQuotientChoice (h : B = ∅ ∨ B = .univ) : ∃ _ : BoundaryQuotientChoice, ∀ (s : List (SubspaceFlagVertex K N)) a, a ∈ X.alive B s ↔ ¬ boundary₂ s := by
  obtain rfl | rfl := h
  · refine ⟨⟨True⟩, fun s a => ?_⟩
    simp only [boundary₂, true_and, Side.alive, Side.Allows, tits, Set.mem_setOf_eq, Set.mem_empty_iff_false, not_exists]; exact forall_congr' fun _ => by tauto
  · exact ⟨⟨False⟩, fun _ _ => iff_of_true (fun _ _ => .inr (.inr trivial)) And.left⟩

theorem sys_eq [BoundaryQuotientChoice] (this : ∀ (s : List (SubspaceFlagVertex K N)) a, a ∈ X.alive B s ↔ ¬ boundary₂ s) : X.sys 𝒮 B = sys (reg X) 𝒮 := by
  refine congrArg (Sys.mk _ _ _) (funext fun s => Submodule.ext fun f => Iff.trans ?_ (mem_null (ρ := reg X) (S := 𝒮)).symm)
  by_cases h : boundary₂ s <;> simp only [mem_vanish, this, h] <;> simp [funext_iff]

variable (op : IsOpen (J : Set (GA K N))) (cpt : IsCompact (J : Set (GA K N))) (left : ∀ f ∈ 𝒮, ∀ g, (fun a => f (g * a)) ∈ 𝒮)
  (cut : ∀ f ∈ 𝒮, (J : Set (GA K N)).indicator f ∈ 𝒮) (fg : (𝒮.map (LinearMap.funLeft R W (Subtype.val : J → _))).FG)
include op cpt left cut fg

theorem few_sys_of_compact_cosets (hB : B = ∅ ∨ B = .univ) (fin : ∀ f ∈ 𝒮, ∃ C, IsCompact C ∧ ∀ a, f a ≠ 0 → ∃ x ∈ C, x⁻¹ * a ∈ J) (n : ℤ) : HasFiniteHomology₂ (X.sys 𝒮 B) n := by
  have := X.totallyComplex
  obtain ⟨U, oU, le, nt⟩ : ∃ U : Subgroup (GA K N), IsOpen (U : Set (GA K N)) ∧ U ≤ J ∧ U ≤ cong p K N := ⟨J ⊓ cong p K N, op.inter isLv_congruence_group.isOpen, inf_le_left, inf_le_right⟩
  let act (J : Subgroup (GA K N)) : MulAction (GeneralLinearOver K N) (GA K N ⧸ J) := .compHom _ X.emb
  have sm {J : Subgroup (GA K N)} (γ : GeneralLinearOver K N) (a : GA K N) : γ • (a : GA K N ⧸ J) = ↑(X.emb γ * a) := rfl
  have := QuotientGroup.discreteTopology op
  have := QuotientGroup.discreteTopology oU
  obtain ⟨P, hP⟩ : ∃ P : GA K N ⧸ J → (GA K N → W) →ₗ[R] GA K N → W, ∀ y f a, P y f a = if y = a then f a else 0 :=
    ⟨fun y => .pi fun a => if y = a then .proj a else 0, fun y f a => by rw [LinearMap.pi_apply]; split_ifs <;> rfl⟩
  obtain ⟨_, rim⟩ := exists_boundaryQuotientChoice (N := N) X hB
  rw [sys_eq X rim]
  refine hasFiniteHomology_of_cover (π := Subgroup.quotientMapOfLE le) (P := P) (by rintro γ ⟨a⟩; rfl) (QuotientGroup.forall_mk.2 fun a => ?_) (QuotientGroup.forall_mk.2 fun a => ⟨a, rfl⟩)
    (fun A _ _ ρ S P h => ?_) ⟨fun γ f m => left f m _, QuotientGroup.forall_mk.2 fun a f m => ?_, fun γ => QuotientGroup.forall_mk.2 fun a f => ?_, fun y z f => ?_,
      fun f m => ?_, QuotientGroup.forall_mk.2 fun a => ?_⟩ n
  · exact ((cpt.smul a).image (QuotientGroup.continuous_mk (N := U))).finite_of_discrete.subset
      (QuotientGroup.forall_mk.2 fun b e => ⟨b, (mem_leftCoset_iff _).2 (QuotientGroup.eq.1 (Eq.symm e)), rfl⟩)
  · obtain ⟨T, hT⟩ := X.finite_classes oU
    have : Finite (MulAction.orbitRel.Quotient (GeneralLinearOver K N) (GA K N ⧸ U)) := .of_surjective (fun a : T => ⟦(a.1 : GA K N ⧸ U)⟧) <| Quotient.ind <| QuotientGroup.forall_mk.2 fun a =>
      let ⟨γ, u, m, t⟩ := hT a; ⟨⟨_, t⟩, Quotient.sound ⟨γ, (QuotientGroup.mk_mul_of_mem _ m).symm⟩⟩
    refine few_sys_of_isNeat_stabilizer h (QuotientGroup.forall_mk.2 fun a => ?_)
    have g := X.coset_good oU nt a
    refine (congrArg IsNeat (Subgroup.ext fun γ => (EpsilonCharacter.mem_stab_coset X).trans ?_)).mp g
    rw [MulAction.mem_stabilizer_iff, sm, eq_comm, QuotientGroup.eq]; simp [mul_assoc]
  · convert left _ (cut _ (left f m a)) a⁻¹ using 1
    ext b; simp [hP, Set.indicator, QuotientGroup.eq]
  · ext b; simp [hP, sm, reg, QuotientGroup.eq, mul_assoc]
  · ext b; simp only [hP, ite_apply, Pi.zero_apply]; grind
  · obtain ⟨C, c, h⟩ := fin f m
    refine ⟨(c.image (QuotientGroup.continuous_mk (N := J))).finite_of_discrete.toFinset, funext fun a => ?_⟩
    simp only [Finset.sum_apply, hP, Finset.sum_ite_eq', ite_eq_left_iff, Set.Finite.mem_toFinset, Set.mem_image, QuotientGroup.eq]
    exact fun k => (not_imp_comm.1 (h a) k).symm
  · have : P a = (.pi fun b => if m : a⁻¹ * b ∈ J then .proj (⟨_, m⟩ : J) else 0) ∘ₗ LinearMap.funLeft R W (Subtype.val : J → _) ∘ₗ .funLeft R W (a * ·) := by
      ext f b; by_cases m : a⁻¹ * b ∈ J <;> simp [hP, QuotientGroup.eq, m]
    rw [this, Submodule.map_comp]; refine .map _ (fg.of_le ?_)
    rintro _ ⟨f, m, e⟩; exact ⟨_, left f m a, e⟩

theorem finite_arith (supp : ∀ f ∈ 𝒮, HasCompactSupport f) (n : ℤ) : ∃ L : Submodule R (X.sys 𝒮 ∅).Ch, L.FG ∧ ∀ z ∈ DifferentialGrading.X n, d z = 0 → ∃ y, z - d y ∈ L :=
  few_sys_of_compact_cosets X op cpt left cut fg (.inl rfl) (fun f m => ⟨_, supp f m, fun a ne => ⟨a, subset_tsupport f ne, by simp⟩⟩) n

end ArtinAllFields.EF.Sh.HomologyFiniteGeneration
