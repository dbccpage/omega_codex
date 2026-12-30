import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.Lifting.Normalisation
import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.ParallelSolutions.JetLifting
noncomputable section
namespace ArtinAllFields.EF.LocalAtP.TrivialZeros₂.OrdinaryZero
open ArtinSoluble ArtinSoluble.CA IsLocalRing Polynomial LocalRingUniversalProperty
open scoped TensorProduct
variable {O Λ G R U T H : Type} [CommRing O] [CommRing Λ] [CommRing G] [CommRing R] [CommRing U] [CommRing T] [CommRing H]

theorem germ_lift {J 𝔭 : Ideal U} {φ : U →+* G} (g : IsGerm J 𝔭 φ) (f : U →+* R) (l : J ≤ RingHom.ker f) (u : ∀ a ∉ 𝔭, IsUnit (f a)) : ∃ r : G →+* R, ∀ a, r (φ a) = f a := by
  have := g.prime
  obtain ⟨φ', e⟩ : ∃ r : Localization.AtPrime 𝔭 →+* G, ∀ a, r (algebraMap U _ a) = φ a := ⟨_, IsLocalization.lift_eq (M := 𝔭.primeCompl) fun a => g.unit.2 a.2⟩
  obtain ⟨f', e'⟩ : ∃ r : Localization.AtPrime 𝔭 →+* R, ∀ a, r (algebraMap U _ a) = f a := ⟨_, IsLocalization.lift_eq (M := 𝔭.primeCompl) fun a => u _ a.2⟩
  have su : Function.Surjective φ' := fun x => by
    obtain ⟨a, b, n, q⟩ := g.surj x
    obtain ⟨y, h⟩ := (IsLocalization.map_units (M := 𝔭.primeCompl) (Localization.AtPrime 𝔭) ⟨b, n⟩).dvd (a := algebraMap U _ a)
    exact ⟨y, (g.unit.2 n).mul_left_cancel (by rw [q, ← e a, h, map_mul, e])⟩
  refine ⟨φ'.liftOfSurjective su ⟨f', fun y (z : φ' y = 0) => ?_⟩, fun a => by rw [← e, RingHom.liftOfSurjective_comp_apply]; exact e' a⟩
  obtain ⟨⟨a, b⟩, q⟩ := IsLocalization.surj 𝔭.primeCompl y
  obtain ⟨c, n, m⟩ := (sat_iff this).1 (g.ker.1 (show φ a = 0 by rw [← e, ← q, map_mul, z, zero_mul]))
  rw [RingHom.mem_ker, ← (u _ b.2).mul_left_eq_zero, ← e', ← map_mul, q, e', ← (u c n).mul_right_eq_zero, ← map_mul]; exact l m

section
variable [IsDomain G] [IsIntegrallyClosed G] [IsLocalRing R] (φ : G →+* R)

theorem exists_factor {α : R} {F : G[X]} (m : F.Monic) (s : F.Separable) (z : F.eval₂ φ α = 0) : ∃ P, Prime P ∧ P ∣ F ∧ P.eval₂ φ α = 0 := by
  induction h : F.natDegree using Nat.strong_induction_on generalizing F with | _ n ih
  by_cases i : Irreducible F
  · have := ((m.irreducible_iff_irreducible_map_fraction_map (K := FractionRing G)).1 i).prime
    refine ⟨F, ⟨m.ne_zero, i.1, fun a b => ?_⟩, dvd_rfl, z⟩
    simp only [← map_dvd_map _ (IsFractionRing.injective G (FractionRing G)) m, Polynomial.map_mul]; exact this.2.2 _ _
  rw [m.irreducible_iff_natDegree] at i
  push Not at i
  obtain ⟨a, b, ma, mb, rfl, da, db⟩ := i (by rintro rfl; simp at z)
  rw [ma.natDegree_mul mb] at h
  rw [eval₂_mul] at z
  obtain ⟨x, y, e⟩ := s.isCoprime.map (eval₂RingHom φ α)
  rcases isUnit_or_isUnit_of_add_one e with u | u
  · exact (ih _ (by omega) mb s.of_mul_right ((isUnit_of_mul_isUnit_right u).mul_right_eq_zero.1 z) rfl).imp fun _ h => ⟨h.1, h.2.1.mul_left _, h.2.2⟩
  · exact (ih _ (by omega) ma s.of_mul_left ((isUnit_of_mul_isUnit_right u).mul_left_eq_zero.1 z) rfl).imp fun _ h => ⟨h.1, h.2.1.mul_right _, h.2.2⟩

theorem exists_join {K L : Type} [Field K] [CharZero K] [Field L] [Algebra K L] [FiniteDimensional K L] (c : K →+* G) (ψ : L →+* R) (e : ψ.comp (algebraMap K L) = φ.comp c) :
    ∃ (B : Type) (_ : CommRing B) (_ : IsDomain B) (i : G →+* B) (j : L →+* B) (r : B →+* R), (∀ a, j (algebraMap K L a) = i (c a)) ∧ (∀ a, r (i a) = φ a) ∧ ∀ a, r (j a) = ψ a := by
  let _ := c.toAlgebra
  let _ := (φ.comp c).toAlgebra
  have b := Field.powerBasisOfFiniteOfSeparable K L
  obtain ⟨P, q, d, z⟩ := exists_factor φ (α := ψ b.gen) ((minpoly.monic b.isIntegral_gen).map c) (Separable.map (Algebra.IsSeparable.isSeparable K b.gen))
    (by rw [eval₂_map, ← e, ← hom_eval₂, ← aeval_def, minpoly.aeval, map_zero])
  obtain ⟨j, hj⟩ : ∃ j : L →ₐ[K] AdjoinRoot P, j b.gen = .root P := ⟨_, b.lift_gen _ (by rw [← aeval_map_algebraMap G, AdjoinRoot.aeval_eq]; exact AdjoinRoot.mk_eq_zero.2 d)⟩
  have := b.algHom_ext (f := .comp ⟨AdjoinRoot.lift φ _ z, fun _ => AdjoinRoot.lift_of z⟩ j) (g := ⟨ψ, RingHom.congr_fun e⟩) ((congrArg (AdjoinRoot.lift φ _ z) hj).trans (AdjoinRoot.lift_root z))
  exact ⟨_, _, AdjoinRoot.isDomain_of_prime q, AdjoinRoot.of P, j, AdjoinRoot.lift φ _ z, j.commutes, fun _ => AdjoinRoot.lift_of z, AlgHom.congr_fun this⟩

attribute [local instance] FractionRing.liftAlgebra in
theorem exists_prime [IsDomain O] [CharZero O] [IsDomain Λ] [Algebra O Λ] [Module.Finite O Λ] [FaithfulSMul O Λ] [Algebra O H] [Algebra O R] (k : H →+* G) (h : H →ₐ[O] R)
    (e : ∀ a, φ (k a) = h a) (ψ : Λ →ₐ[O] R) (u : ∀ a ≠ 0, IsUnit (k (algebraMap O H a))) (v : ∀ a ≠ 0, IsUnit (ψ a)) :
    ∃ 𝔯 : Ideal (H ⊗[O] Λ), 𝔯.IsPrime ∧ 𝔯 ≤ RingHom.ker (Algebra.TensorProduct.productMap h ψ) ∧ ∀ a, k a = 0 → algebraMap H _ a ∈ 𝔯 := by
  obtain ⟨c, hc⟩ : ∃ c : FractionRing O →+* G, ∀ a, c (algebraMap O _ a) = k.comp (algebraMap O H) a :=
    ⟨_, IsLocalization.lift_eq (M := nonZeroDivisors O) fun a => u _ (nonZeroDivisors.coe_ne_zero a)⟩
  obtain ⟨ψ', hψ⟩ : ∃ c : FractionRing Λ →+* R, ∀ a, c (algebraMap Λ _ a) = ψ.toRingHom a :=
    ⟨_, IsLocalization.lift_eq (M := nonZeroDivisors Λ) fun a => v _ (nonZeroDivisors.coe_ne_zero a)⟩
  have sq a := (IsScalarTower.algebraMap_apply O (FractionRing O) (FractionRing Λ) a).symm.trans (IsScalarTower.algebraMap_apply O Λ _ a)
  obtain ⟨B, _, _, i, j, r, q, ri, rj⟩ := exists_join φ c ψ' (IsLocalization.ringHom_ext (nonZeroDivisors O) (by ext; simp [sq, hψ, hc, e]))
  let _ := ((i.comp k).comp (algebraMap O H)).toAlgebra
  let F : H ⊗[O] Λ →ₐ[O] B := Algebra.TensorProduct.productMap ⟨i.comp k, fun _ => rfl⟩
    ⟨j.comp (algebraMap Λ _), fun a => ((congrArg j (sq a)).symm.trans (q _)).trans (congrArg i (hc a))⟩
  have hF y : Algebra.TensorProduct.productMap h ψ y = r (F y) := by
    induction y with
    | zero => simp
    | tmul a b => simp [F, ri, rj, e, hψ]
    | add _ _ a b => simp only [map_add, a, b]
  exact ⟨_, RingHom.ker_isPrime F, fun y (z : F y = 0) => by simp [hF, z], fun a z => by simp [F, z]⟩
end

variable [Algebra O U] [Algebra O H] [Algebra T H] {E : Scal O} {Q : ArtinLocalAlgebra E.κ} (x : Tay E U Q)

theorem unit_iff {a} : IsUnit (x.f a) ↔ a ∉ x.prime := by simp [Lat.unit_iff_r, x.res]

theorem unit_of_reg {a : Q} (h : IsRegular a) : IsUnit a := have := IsArtinianRing.of_finite E.κ Q; IsArtinianRing.isUnit_of_mem_nonZeroDivisors h.mem_nonZeroDivisors

variable (d : T →+* U) {J : Ideal U} (q : J.IsPrime) (frac : ∀ θ : H, ∃ s t : T, d t ∉ J ∧ t • θ = algebraMap _ _ s) (h : Tay E H Q)
  (ab : ∀ θ, ∃ a b, IsRegular (x.f b) ∧ x.f b * h.f θ = x.f a ∧ ∀ s t : T, t • θ = algebraMap _ _ s → d t * a - d s * b ∈ J)
include q frac ab

theorem pt_eq {k : H →ₐ[O] E.Λ} (l : J ≤ x.prime)
    (ab' : ∀ θ, ∃ a b, IsRegular (x.pt b) ∧ x.pt b * k θ = x.pt a ∧ ∀ s t : T, t • θ = algebraMap _ _ s → d t * a - d s * b ∈ J) : k = h.pt := AlgHom.ext fun θ => by
  obtain ⟨s, t, n, f⟩ := frac θ
  obtain ⟨a, b, r, e, m⟩ := ab θ
  obtain ⟨a', b', r', e', m'⟩ := ab' θ
  have z : x.pt (a * b' - a' * b) = 0 := l ((q.mem_or_mem (of_eq (sub_mem (J.mul_mem_left b' (m s t f)) (J.mul_mem_left b (m' s t f))))).resolve_left n)
  have e : x.pt b * h.pt θ = x.pt a := FaithfulSMul.algebraMap_injective _ E.κ (by simpa only [map_mul, Tay.res] using congrArg Q.r e)
  refine mul_left_cancel₀ (mul_ne_zero r'.ne_zero (b := x.pt b) ((unit_iff x).1 (unit_of_reg r))) ?_
  simp only [map_sub, map_mul] at z
  linear_combination x.pt b * e' - x.pt b' * e - z

theorem exists_branch [IsDomain O] [CharZero O] [Module.Finite O E.Λ] [FaithfulSMul O E.Λ]
    (norm : ∀ (A : Type) [CommRing A] [IsDomain A] [IsIntegrallyClosed A] [Algebra T A], (∀ a, algebraMap T A a = 0 ↔ d a ∈ J) → Nonempty (H →ₐ[T] A))
    (r : RegAt J x.prime) {I} (r' : RegAt I x.prime) (le : J ≤ I) (l : I ≤ x.ker) :
    ∃ 𝔯 : Ideal (H ⊗[O] E.Λ), 𝔯.IsPrime ∧ 𝔯 ≤ RingHom.ker (Algebra.TensorProduct.productMap h.f (IsScalarTower.toAlgHom O E.Λ Q)) ∧
      ∀ a, d a ∈ I → algebraMap H _ (algebraMap T H a) ∈ 𝔯 := by
  obtain ⟨A, _, _, _, α, ga⟩ := exists_germ r
  obtain ⟨G, _, _, _, β, gb⟩ := exists_germ r'
  have := RegularLocalRings.ufd A
  have := RegularLocalRings.ufd G
  have ker a : α a = 0 ↔ a ∈ J := ⟨fun z => ((sat_iff ga.prime).1 (ga.ker.1 z)).elim fun _ h => (q.mem_or_mem h.2).resolve_left fun m => h.1 (ga.le m), ga.zero⟩
  let _ := (α.comp d).toAlgebra
  obtain ⟨k⟩ := norm A fun _ => ker _
  have hk a : k (algebraMap T H a) = α (d a) := k.commutes a
  obtain ⟨π, hπ⟩ := germ_lift ga β (fun _ m => gb.zero (le m)) fun _ => gb.unit.2
  obtain ⟨φ, hφ⟩ := germ_lift gb x.f.toRingHom l fun _ => (unit_iff x).2
  have e θ : φ (π (k θ)) = h.f θ := by
    obtain ⟨s, t, n, f⟩ := frac θ
    obtain ⟨a, b, r, e, m⟩ := ab θ
    have z := ga.zero (m s t f)
    have f := congrArg k f
    simp only [Algebra.smul_def, map_mul, map_sub, hk] at z f
    have : α b * k θ = α a := mul_left_cancel₀ (mt (ker _).1 n) (by linear_combination α b * f - z)
    exact r.1 (by simpa [hπ, hφ, e] using congrArg (φ.comp π) this)
  have un (a : E.Λ) (n : a ≠ 0) : IsUnit (algebraMap _ Q a) := by simpa [Lat.unit_iff_r, Lat.r_const] using n
  refine (exists_prime φ (π.comp k.toRingHom) h.f e (IsScalarTower.toAlgHom O E.Λ Q) (fun c n => ?_) un).imp fun _ h =>
    ⟨h.1, h.2.1, fun a m => h.2.2 _ ((congrArg π (hk a)).trans ((hπ _).trans (gb.zero m)))⟩
  obtain ⟨a, b, nb, f⟩ := gb.surj (π (k (algebraMap O H c)))
  have f' := congrArg φ f
  rw [map_mul, hφ, hφ, e, h.f.commutes] at f'
  have u : IsUnit (x.f.toRingHom a) := f' ▸ ((unit_iff x).2 nb).mul (un (algebraMap O _ c) (by simpa using n))
  exact isUnit_of_mul_isUnit_right (f ▸ gb.unit.2 ((unit_iff x).1 u))

end ArtinAllFields.EF.LocalAtP.TrivialZeros₂.OrdinaryZero
