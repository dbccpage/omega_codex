import Gln.ArtinConjecture.AllFieldsProofs.DeformationComponents.Statements.ComponentDimension
import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.DomainFamilies
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.CrystallinePath
open ArtinAllFields.EF ArtinAllFields.EF.EveryFieldAutomorphy ArtinSoluble ArtinSoluble.L ArtinAllFields.Gal IsLocalRing
variable {p : ℕ} [Fact p.Prime]

namespace LocalAlgebraPadicPointNorms

open Polynomial in
theorem norm_lt {E : PField p} [FiniteDimensional ℚ_[p] E] {B : Type} [CommRing B] [IsLocalRing B] [Algebra (IntegerSubring₂ E) B]
    (f : B →ₐ[IntegerSubring₂ E] PadicAlgCl p) {a : B} (h : ¬ IsUnit a) : ‖f a‖ < 1 := lt_of_not_ge fun l => by
  obtain ⟨q, m, z⟩ := DomainFamilyAlgebra.integral E (x := (f a)⁻¹) (by simpa using inv_le_one_of_one_le₀ l)
  have := invertibleOfNonzero (inv_ne_zero (norm_pos_iff.1 (one_pos.trans_le l)))
  rw [← eval₂_reverse_eq_zero_iff, invOf_eq_inv, inv_inv, ← aeval_def, aeval_algHom_apply] at z
  refine (IsUnit.map f ?_).ne_zero z
  rw [← X_mul_divX_add q.reverse]
  simpa [m.leadingCoeff, add_comm] using
    IsLocalRing.isUnit_one_sub_self_of_mem_nonunits (a * -aeval a q.reverse.divX) (mul_mem_nonunits_left h)

theorem exists_pow {R : Type} [CommRing R] [IsLocalRing R] [IsNoetherianRing R] (g : R →+* PadicAlgCl p)
    (hle : ∀ a, ‖g a‖ ≤ 1) (hlt : ∀ a, ¬ IsUnit a → ‖g a‖ < 1) {ε : ℝ} (pos : 0 < ε) :
    ∃ j : ℕ, ∀ a ∈ maximalIdeal R ^ j, ‖g a‖ < ε := by
  let I : Ideal R := ⟨⟨⟨{a | ‖g a‖ < ε}, fun x y => by
      simpa using (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt x.out y.out)⟩, by simpa⟩,
    fun c a m => by simpa using (mul_le_of_le_one_left (norm_nonneg (g a)) (hle c)).trans_lt m⟩
  obtain ⟨j, le⟩ := Ideal.exists_pow_le_of_le_radical_of_fg (I := maximalIdeal R) (J := I)
    (fun a m => (exists_pow_lt_of_lt_one pos (hlt a m)).imp fun j h => show ‖_‖ < ε by simpa) (IsNoetherian.noetherian _)
  exact ⟨j, fun a m => le m⟩

theorem ext_dense {E : PField p} {R : Type} [CommRing R] [IsLocalRing R] [IsNoetherianRing R] [Algebra (IntegerSubring₂ E) R]
    (D : Subalgebra (IntegerSubring₂ E) R) (hD : ∀ (a : R) (k : ℕ), ∃ q ∈ D, a - q ∈ maximalIdeal R ^ k)
    (g₁ g₂ : R →+* PadicAlgCl p) (h₁ : ∀ a, ‖g₁ a‖ ≤ 1) (h₁' : ∀ a, ¬ IsUnit a → ‖g₁ a‖ < 1)
    (h₂ : ∀ a, ‖g₂ a‖ ≤ 1) (h₂' : ∀ a, ¬ IsUnit a → ‖g₂ a‖ < 1) (hq : ∀ q ∈ D, g₁ q = g₂ q) : g₁ = g₂ := by
  ext a
  refine eq_of_forall_dist_le fun ε pos => ?_
  obtain ⟨j₁, l₁⟩ := exists_pow g₁ h₁ h₁' pos
  obtain ⟨j₂, l₂⟩ := exists_pow g₂ h₂ h₂' pos
  obtain ⟨q, hq', m⟩ := hD a (max j₁ j₂)
  have m₁ := Ideal.pow_le_pow_right (le_max_left j₁ j₂) m
  have m₂ := Ideal.pow_le_pow_right (le_max_right j₁ j₂) m
  have e : g₁ a - g₂ a = g₁ (a - q) - g₂ (a - q) := by rw [map_sub, map_sub, hq q hq']; ring
  rw [dist_eq_norm, e]
  have u := IsUltrametricDist.norm_add_le_max (g₁ (a - q)) (-g₂ (a - q))
  rw [norm_neg, ← sub_eq_add_neg] at u
  exact (u.trans_lt (max_lt (l₁ _ m₁) (l₂ _ m₂))).le

end LocalAlgebraPadicPointNorms

open LocalAlgebraPadicPointNorms in
theorem componentKisinQuotient : ST.componentKisinQuotient (p := p) := by
  intro 𝒦 _ n m E hE kr X ρ hX
  have := hE
  obtain ⟨f, hf1, hf2⟩ := kr.univ E le_rfl X ρ hX.lift hX.crys
  have hfa : ∀ c : IntegerSubring₂ E, f (algebraMap (IntegerSubring₂ E) kr.R c) = algebraMap (IntegerSubring₂ E) X c := fun c => hf1 c c rfl
  let fA : kr.R →ₐ[IntegerSubring₂ E] X := { f with commutes' := hfa }
  have hent : ∀ s i j, f (kr.ρ s i j) = ρ s i j := fun s i j => by rw [← hf2 s]; rfl
  have hadj : Algebra.adjoin (IntegerSubring₂ E) {c : X | ∃ s i j, c = ρ s i j} ≤ fA.range := Algebra.adjoin_le (by
    rintro _ ⟨s, i, j, rfl⟩; exact ⟨kr.ρ s i j, hent s i j⟩)
  obtain ⟨x₀⟩ : Nonempty X.Pt := by
    by_contra h
    exact one_ne_zero (X.dense 1 fun b _ => (h ⟨b⟩).elim)
  have hloc : IsLocalHom f := ⟨fun a ha => by
    by_contra na
    have l := norm_lt (B := kr.R) ((ptAlg x₀).comp fA) na
    change ‖x₀.f (f a)‖ < 1 at l
    obtain ⟨u, hu⟩ := ha
    have e : x₀.f (f a) * x₀.f (↑u⁻¹ : X) = 1 := by rw [← hu, ← map_mul, Units.mul_inv, map_one]
    have h1 := x₀.le (↑u⁻¹ : X)
    have h2 : ‖x₀.f (f a)‖ * ‖x₀.f (↑u⁻¹ : X)‖ = 1 := by rw [← norm_mul, e, norm_one]
    nlinarith [norm_nonneg (x₀.f (f a)), norm_nonneg (x₀.f (↑u⁻¹ : X))]⟩
  have hmax : (maximalIdeal kr.R).map f = maximalIdeal X := by
    apply le_antisymm
    · rw [Ideal.map_le_iff_le_comap]
      intro a ha
      exact (mem_maximalIdeal _).2 fun u => ha (isUnit_of_map_unit f a u)
    · refine Submodule.le_of_le_smul_of_le_jacobson_bot (IsNoetherian.noetherian _) (I := maximalIdeal X) ?_ ?_
      · rw [IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top]
      · intro x hx
        obtain ⟨q, hq, mq⟩ := hX.gen x 2
        obtain ⟨q', rfl⟩ := (AlgHom.mem_range _).1 (hadj hq)
        have hq'm : fA q' ∈ maximalIdeal X := by
          simpa using Ideal.sub_mem _ hx (Ideal.pow_le_self two_ne_zero mq)
        have hq'R : q' ∈ maximalIdeal kr.R := fun u => hq'm (u.map fA)
        rw [show x = f q' + (x - fA q') by simp [fA]]
        refine Submodule.add_mem_sup (Ideal.mem_map_of_mem f hq'R) ?_
        rwa [Ideal.smul_eq_mul, ← pow_two]
  have hsurj : Function.Surjective f := by
    have : IsHausdorff ((maximalIdeal kr.R).map f) X := by rw [hmax]; infer_instance
    refine surjective_of_mk_map_comp_surjective (I := maximalIdeal kr.R) f ?_
    intro y
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨q, hq, mq⟩ := hX.gen y 1
    obtain ⟨q', rfl⟩ := (AlgHom.mem_range _).1 (hadj hq)
    refine ⟨q', ?_⟩
    rw [RingHom.comp_apply, Ideal.Quotient.eq, hmax, ← neg_sub]
    rw [pow_one] at mq
    exact (Ideal.neg_mem_iff _).2 mq
  have : (RingHom.ker f).IsPrime := RingHom.ker_isPrime f
  obtain ⟨𝔮, h𝔮, le⟩ := Ideal.exists_minimalPrimes_le (I := (⊥ : Ideal kr.R)) (J := RingHom.ker f) bot_le
  refine ⟨𝔮, h𝔮, ?_⟩
  have : 𝔮.IsPrime := Ideal.IsMinimalPrime.isPrime h𝔮
  have s := Ideal.Quotient.mk_surjective (I := 𝔮)
  let fb : kr.R ⧸ 𝔮 →+* X := Ideal.Quotient.lift 𝔮 f fun a ha => RingHom.mem_ker.1 (le ha)
  have : CA.IsCNL (kr.R ⧸ 𝔮) := CA.isCNL_of_surjective_of_nontrivial _ s
  have : IsLocalHom (Ideal.Quotient.mk 𝔮) := IsLocalHom.of_surjective _ s
  have : Finite (ResidueField (kr.R ⧸ 𝔮)) := DomainFamilyAlgebra.finite_res _ (.of_surjective _ s)
  have : IsLocalHom (algebraMap (IntegerSubring₂ E) (kr.R ⧸ 𝔮)) :=
    RingHom.isLocalHom_comp (Ideal.Quotient.mk 𝔮) (algebraMap (IntegerSubring₂ E) kr.R)
  have : CharZero (kr.R ⧸ 𝔮) := RingHom.charZero fb
  let B : Dom E := { R := kr.R ⧸ 𝔮 }
  let ρ' : 𝒦.fixingSubgroup → Mat n B := fun s => (kr.ρ s).map (Ideal.Quotient.mk 𝔮)
  have liftB : IsLift ρ' := kr.lift.map (Ideal.Quotient.mk 𝔮) inferInstance
  have crysB : ∀ b : B.Pt, IsCrys 𝒦 m (toL (pt ρ' b)) := fun b =>
    kr.crys { b.f.comp (Ideal.Quotient.mk 𝔮) with commutes' := fun c => b.lin c }
  have hg₀ : ∀ c : IntegerSubring₂ E, x₀.f (fb (algebraMap (IntegerSubring₂ E) (kr.R ⧸ 𝔮) c)) = algebraMap (IntegerSubring₂ E) (PadicAlgCl p) c := by
    intro c
    show x₀.f (fb (Ideal.Quotient.mk 𝔮 (algebraMap (IntegerSubring₂ E) kr.R c))) = _
    rw [Ideal.Quotient.lift_mk, hfa, x₀.lin]; rfl
  let g₀ : B →ₐ[IntegerSubring₂ E] PadicAlgCl p := { x₀.f.comp fb with commutes' := hg₀ }
  have meet : pt ρ' (B.ptOf g₀) = pt ρ x₀ := funext fun s => Matrix.ext fun i j => by
    show x₀.f (fb (Ideal.Quotient.mk 𝔮 (kr.ρ s i j))) = x₀.f (ρ s i j)
    rw [Ideal.Quotient.lift_mk, hent]
  have hmaxB := hX.max E le_rfl B ρ' liftB crysB ⟨B.ptOf g₀, x₀, meet⟩
  have key : ∀ (b : B.Pt) (x : X.Pt), pt ρ' b = pt ρ x →
      b.f.comp (Ideal.Quotient.mk 𝔮) = x.f.comp f := fun b x hx => by
    let g₁ : kr.R →ₐ[IntegerSubring₂ E] PadicAlgCl p := { b.f.comp (Ideal.Quotient.mk 𝔮) with commutes' := fun c => b.lin c }
    let g₂ : kr.R →ₐ[IntegerSubring₂ E] PadicAlgCl p := (ptAlg x).comp fA
    refine ext_dense (Algebra.adjoin (IntegerSubring₂ E) {c : kr.R | ∃ s i j, c = kr.ρ s i j}) kr.gen _ _
      (fun a => b.le _) (fun a h => b.lt _ fun u => h (isUnit_of_map_unit (Ideal.Quotient.mk 𝔮) a u))
      (fun a => x.le _) (fun a h => x.lt _ fun u => h (isUnit_of_map_unit f a u)) ?_
    have : Algebra.adjoin (IntegerSubring₂ E) {c : kr.R | ∃ s i j, c = kr.ρ s i j} ≤ AlgHom.equalizer g₁ g₂ :=
      Algebra.adjoin_le (by
        rintro _ ⟨s, i, j, rfl⟩
        show b.f (Ideal.Quotient.mk 𝔮 (kr.ρ s i j)) = x.f (f (kr.ρ s i j))
        rw [hent]; exact congrArg (· i j) (congrFun hx s))
    exact fun q hq => this hq
  have le2 : RingHom.ker f ≤ 𝔮 := fun a ha => by
    have z : (Ideal.Quotient.mk 𝔮 a : B) = 0 := B.dense (Ideal.Quotient.mk 𝔮 a) fun b _ => by
      obtain ⟨x, hx⟩ := hmaxB b
      have e := congrArg (fun g => g a) (key b x hx)
      simp only [RingHom.comp_apply] at e
      rw [e, RingHom.mem_ker.1 ha, map_zero]
    exact Ideal.Quotient.eq_zero_iff_mem.1 z
  rw [le_antisymm le le2]
  exact (ringKrullDim_eq_of_ringEquiv (RingHom.quotientKerEquivOfSurjective hsurj)).le

end ArtinAllFieldsProofs.CrystallinePath
