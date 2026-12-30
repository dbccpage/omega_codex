import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Crystalline.BlockDefs
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Crystalline.TwistWeights
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.Galois
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.UniversalCharacter
open Filter Topology
noncomputable section
set_option linter.unusedSectionVars false
namespace ArtinSoluble.L.Crys.CrystallineBlocks
open Blk Chars

section One
variable {p : ℕ} [Fact p.Prime] {K : PField p} [FiniteDimensional ℚ_[p] K] {R R' : Type} [NormedCommRing R] [Algebra (Unr p) R] [Coef p R]
  [NormedCommRing R'] [Algebra (Unr p) R'] [Coef p R'] {δ : Kˣ →ₜ* Rˣ} {ψ z : K.fixingSubgroup → R} {o : K.fixingSubgroup}

variable (δ ψ) in
def IsGal : Prop := ∃ r : K.fixingSubgroup →ₜ* Rˣ, (∀ g, (r g : R) = ψ g) ∧ onUnits r = δ

namespace IsGal
variable (h : IsGal δ ψ)
include h

theorem mat : ∃ r : K.fixingSubgroup →ₜ* Matrix Unit Unit R, (∀ w, r (weilToGalois w) = ofChar δ w) ∧ (∀ g v, (r g).mulVec v = ψ g • v) ∧
    ∀ {o z}, z ∈ coc o ψ → (fun g _ => z g) ∈ cocycles r := by
  obtain ⟨r, e, rfl⟩ := h
  let m : K.fixingSubgroup →ₜ* Matrix Unit Unit R := ⟨⟨⟨fun g => .of fun _ _ => r g, by ext; simp⟩, fun _ _ => by ext; simp [Matrix.mul_apply]⟩,
    continuous_matrix fun _ _ => Units.continuous_val.comp r.continuous⟩
  have a g i j : m g i j = r g := rfl
  have k g v : (m g).mulVec v = ψ g • v := by ext; simp [Matrix.mulVec, dotProduct, a, e]
  exact ⟨m, fun w => by ext; simp [a, onUnits_recip], k, fun c => ⟨continuous_pi fun _ => c.1, fun _ _ => by ext; simp [k, c.2.2]⟩⟩

variable (o) in
def cls : coc o ψ →ₗ[R] H δ where
  toFun z := ofGal _ fun g _ => z.1 g
  map_add' x y := let ⟨_, a, _, c⟩ := h.mat; ofGal_add a (c x.2) (c y.2)
  map_smul' t x := let ⟨_, a, _, c⟩ := h.mat; ofGal_smul a (c x.2) t

theorem map_cls {f : R →+* R'} {η} (s : Spec f δ η) (z : coc o ψ) : s.map (h.cls o z) = ofGal _ fun g _ => f (z.1 g) :=
  let ⟨_, a, _, c⟩ := h.mat; map_ofGal a s.over (c z.2)

theorem injective (u : IsUnit (ψ o - 1)) : Function.Injective (h.cls o) := (injective_iff_map_eq_zero _).2 fun z e => by
  obtain ⟨r, a, k, c⟩ := h.mat
  obtain ⟨v, e⟩ := (ofGal_eq_zero a (c z.2)).1 e
  replace e g : z.1 g = (ψ g - 1) * v () := by simpa [k, sub_mul] using congrFun (e g) ()
  ext g; rw [e, u.mul_right_eq_zero.1 ((e o).symm.trans z.2.2.1)]; simp

variable (o) in
theorem exists_cls (x : H δ) : ∃ z, h.cls o z = (ψ o - 1) • x := by
  obtain ⟨r, a, k, c⟩ := h.mat
  obtain ⟨z, hz, rfl⟩ := exists_ofGal a x
  have m : (fun g => (ψ o - 1) * z g () - (ψ g - 1) * z o ()) ∈ coc o ψ := by
    obtain ⟨t, e, -⟩ := h
    have := hz.1
    have : Continuous ψ := (Units.continuous_val.comp t.continuous).congr e
    refine ⟨by fun_prop, sub_self _, fun g g' => ?_⟩
    simp [hz.2, k, ← e]; ring
  have n := sub_mem (c m) (Submodule.smul_mem _ (ψ o - 1) hz)
  have := ofGal_add a n (Submodule.smul_mem _ (ψ o - 1) hz)
  rw [sub_add_cancel, ofGal_smul a hz, (ofGal_eq_zero a n).2 ⟨-z o, fun g => by ext; simp [k]; ring⟩, zero_add] at this
  exact ⟨⟨_, m⟩, this⟩
end IsGal
end One

section Jet
variable (C : Type) {A : Type} [NormedField C] [NormedCommRing A] [NormedAlgebra C A] [IsJet C A]

theorem isUnit_iff {a : A} : IsUnit a ↔ IsJet.r (C := C) a ≠ 0 := ⟨fun h => (h.map _).ne_zero, fun h => by
  simpa using (IsJet.nil (C := C) (a - algebraMap C A (IsJet.r a)) (by simp)).isUnit_add_right_of_commute (h.isUnit.map (algebraMap C A)) (.all _ _)⟩

include C in
variable (A) in
theorem isLocalRing : IsLocalRing A :=
  have : IsLocalHom (IsJet.r (C := C) (A := A)).toRingHom := ⟨fun _ h => (isUnit_iff C).2 h.ne_zero⟩
  (IsJet.r (C := C) (A := A)).toRingHom.domain_isLocalRing

variable (A) in
theorem exists_nil : ∃ N : ℕ, ∀ a : A, IsJet.r (C := C) a = 0 → a ^ N = 0 :=
  have := IsNoetherianRing.of_finite C A
  (IsNoetherianRing.isNilpotent_nilradical A).imp fun N h a e => h.le (Ideal.pow_mem_pow (IsJet.nil a e) N)
end Jet

variable {p : ℕ} [Fact p.Prime] {C A ν : Type} [NormedField C] [NormedAlgebra ℚ_[p] C] [NormedAlgebra (PadicAlgCl p) C]
  [IsUltrametricDist C] [CompleteSpace C] [IsAlgClosed C] [NormedCommRing A] [NormedAlgebra C A] [IsJet C A]
  [Fintype ν] [DecidableEq ν] {S : Site p C A ν}
  [NormedAlgebra (PadicAlgCl p) A] [IsScalarTower (PadicAlgCl p) C A] [NormOneClass A] [IsUltrametricDist A] [CompleteSpace A]
  (F : S.Frames) {χ χ₀ : S.X} {b : S.β} {P : BallNeighbourhood χ₀} {U : Set S.X}

theorem exists_adj (hU : Affinoid U) {u : S.X → A} (h : Approx U u) : ∃ (f : S.X → C) (v : S.X → A), Approx U f ∧ Approx U v ∧
    (∀ χ, IsUnit (u χ) → f χ ≠ 0) ∧ ∀ χ, v χ * u χ = algebraMap C A (f χ) := by
  obtain ⟨N, nil⟩ := exists_nil C A
  have c := h.unif.map ⟨_, S.continuous_linear (IsJet.r (C := C)).toLinearMap⟩
  have d : UnifLim (monomials S.G C) U fun χ => algebraMap C A (IsJet.r (u χ)) := c.map (algebraMapCLM C A)
  refine ⟨_, _, (c.pow hU.unif N).approx, (UnifLim.sum (.range N) fun i _ => (d.pow hU.unif i).mul hU.unif ((d.sub h.unif).pow hU.unif (N - 1 - i))).approx,
    fun χ k => pow_ne_zero _ ((isUnit_iff C).1 k), fun χ => ?_⟩
  have := geom_sum₂_mul (algebraMap C A (IsJet.r (u χ))) (algebraMap C A (IsJet.r (u χ)) - u χ) N
  rwa [sub_sub_cancel, nil (_ - _) (by simp), sub_zero, ← map_pow] at this

theorem eventually_mem (P : BallNeighbourhood χ₀) : ∀ᶠ χ in P.ballZariskiNhds, χ ∈ P.U := ⟨_, .const 1, one_ne_zero, fun _ h _ => h⟩

theorem reg_of_mul {u f : S.X → A} (h : Approx P.U u) (n : IsUnit (u χ₀)) (k : P.Reg fun χ => u χ * f χ) : P.Reg f := by
  obtain ⟨c, v, hc, hv, ne, e⟩ := exists_adj P.aff h
  refine (((BallNeighbourhood.Reg.of_approx hc).inv (ne _ n)).smul ((BallNeighbourhood.Reg.of_approx hv).mul k)).congr (((BallNeighbourhood.Reg.of_approx hc).ne (ne _ n)).mono fun χ z => ?_)
  rw [← mul_assoc, e, ← Algebra.smul_def, inv_smul_smul₀ z]

def loc (u : S.ι) (χ : S.X) : S.H u →ₜ* Aˣ :=
  .comp ⟨Units.map (algebraMap C A).toMonoidHom, Continuous.units_map _ (continuous_algebraMap C A)⟩ (χ.comp (S.π u))

@[simp] theorem loc_apply (u g) : (loc u χ g : A) = algebraMap C A (χ (S.π u g)) := rfl

theorem isGal (b : S.β) (χ : S.X) : IsGal (S.gal b χ) fun g => (χ (S.π b.1 g) : C) • (S.ψ b g : A) :=
  ⟨S.ψ b * loc b.1 χ, fun _ => (mul_comm _ _).trans (Algebra.smul_def _ _).symm, rfl⟩

def cohomologyClassLinearMap (b : S.β) (χ : S.X) : S.Z b χ →ₗ[A] H (S.gal b χ) := (isGal b χ).cls (S.base b.1)

theorem cls_smul {w} (h : w ∈ S.Z b χ) (a : A) : S.cls b χ (a • w) = a • S.cls b χ w := (cohomologyClassLinearMap b χ).map_smul a ⟨w, h⟩

def den (b : S.β) (χ : S.X) : A := (χ (S.π b.1 (S.base b.1)) : C) • (S.ψ b (S.base b.1) : A) - 1

theorem hol_den (b : S.β) : Hol (den b) := ((Hol.apply _).smul (.const _)).sub (.const _)

theorem isUnit_den (h : χ ∈ S.clean) (b) : IsUnit (den b χ) := (isUnit_iff C).2 fun e => S.base_ne χ h b (by
  simp only [den, map_sub, map_smul, map_one, sub_eq_zero, smul_eq_mul] at e; rw [e]; exact .one)

theorem bijective (h : χ ∈ S.clean) (b) : Function.Bijective (cohomologyClassLinearMap b χ) :=
  ⟨(isGal b χ).injective (isUnit_den h b), (isUnit_den h b).smul_bijective.2.forall.2 ((isGal b χ).exists_cls _)⟩

theorem exists_rep (b : S.β) (χ : S.X) : ∃ r : H (S.gal b χ) →ₗ[A] S.H b.1 → A, ∀ x, r x ∈ S.Z b χ ∧ (χ ∈ S.clean → S.cls b χ (r x) = x) := by
  by_cases h : χ ∈ S.clean
  · let e := LinearEquiv.ofBijective _ (bijective h b)
    exact ⟨(S.Z b χ).subtype ∘ₗ e.symm.toLinearMap, fun x => ⟨(e.symm x).2, fun _ => e.apply_symm_apply x⟩⟩
  · exact ⟨0, fun _ => ⟨zero_mem _, h.elim⟩⟩

def rep (b : S.β) (χ : S.X) : H (S.gal b χ) →ₗ[A] S.H b.1 → A := (exists_rep b χ).choose

theorem rep_mem (x) : rep b χ x ∈ S.Z b χ := ((exists_rep b χ).choose_spec x).1
theorem cls_rep (h : χ ∈ S.clean) (x) : S.cls b χ (rep b χ x) = x := ((exists_rep b χ).choose_spec x).2 h
theorem rep_cls (h : χ ∈ S.clean) {w} (k : w ∈ S.Z b χ) : rep b χ (S.cls b χ w) = w :=
  congrArg Subtype.val (@(bijective h b).1 ⟨_, rep_mem _⟩ ⟨w, k⟩ (cls_rep h _))
theorem rep_injective (h : χ ∈ S.clean) : Function.Injective (rep b χ) := Function.LeftInverse.injective (cls_rep h)

theorem span_eq (h : χ ∈ S.clean) (N : Submodule A (H (S.gal b χ))) : .span A {w | w ∈ S.Z b χ ∧ S.cls b χ w ∈ N} = N.map (rep b χ) :=
  le_antisymm (Submodule.span_le.2 fun _ k => ⟨_, k.2, rep_cls h k.1⟩) (by
    rintro _ ⟨x, k, rfl⟩; exact Submodule.subset_span ⟨rep_mem x, by rwa [cls_rep h]⟩)

theorem hi_eq (h : χ ∈ S.clean) : F.blocks.hi b χ = (LinearMap.range ((F.F b.1).shift (S.shift b χ))).map (rep b χ) := by
  rw [← span_eq h]; rfl

theorem half_eq (h : χ ∈ S.clean) (s) :
    F.blocks.half s b χ = (Submodule.span A ((F.B b.1).h (S.gal b χ) '' cmType (S.K b.1) s)).map (rep b χ) := span_eq h _

theorem exists_univ (R : Fn p A (monomials S.G C) U) (hU : Affinoid U) (b : S.β) : ∃ r : S.H b.1 →ₜ* R.Rˣ,
    (∀ g, ∀ χ ∈ U, R.ev χ (r g) = (χ (S.π b.1 g) : C) • (S.ψ b g : A)) ∧ R.IsUniversalCharacter₂ (onUnits r) (S.gal b) := by
  obtain ⟨x, hx⟩ := R.exists_char (fun _ => S.ψ b) (fun _ => .const _) fun ε h =>
    (((Units.continuous_val.comp (map_continuous (S.ψ b))).tendsto' 1 1 (by simp)).eventually (eventually_norm_sub_lt 1 h)).mono fun _ k _ _ => k.le
  obtain ⟨y, hy⟩ := R.exists_char (loc b.1) (fun g => (Approx.apply (S.π b.1 g)).unif.map (algebraMapCLM C A)) fun ε h =>
    (((map_continuous (S.π b.1)).tendsto' 1 1 (map_one _)).eventually (hU.equi ε h)).mono fun g k χ m => by
      rw [loc_apply, ← map_one (algebraMap C A), ← map_sub, norm_algebraMap']; exact k χ m
  have e g χ m : R.ev χ ((x * y) g) = _ := ((R.ev χ).map_mul (x g).1 (y g).1).trans (congrArg₂ _ (hx g χ m) (hy g χ m))
  exact ⟨x * y, fun g χ m => by rw [e g χ m, mul_comm, Algebra.smul_def]; rfl, fun χ m => ⟨R.isHom χ, fun u => e _ χ m⟩⟩

theorem approx_rep {s : ∀ χ, H (S.gal b χ)} (h : IsSec (monomials S.G C) P.U s) (g) :
    ∃ z : S.X → A, Approx P.U z ∧ ∀ χ ∈ P.U, χ ∈ S.clean → z χ = den b χ * rep b χ (s χ) g := by
  obtain ⟨R⟩ := Fn.nonempty p A P.aff.unif ⟨_, P.mem⟩
  obtain ⟨r, e, u⟩ := exists_univ R P.aff b
  obtain ⟨c, hc⟩ := u.exists_cls h
  have i : IsGal (onUnits r) (r ·) := ⟨r, fun _ => rfl, rfl⟩
  obtain ⟨z, hz⟩ := i.exists_cls (S.base b.1) c
  refine ⟨_, (R.hol (z.1 g)).approx, fun χ m k => ?_⟩
  have a : S.cls b χ (fun g => R.ev χ (z.1 g)) = den b χ • s χ := (i.map_cls (u χ m) z).symm.trans (by
    rw [hz, LinearMap.map_smulₛₗ, hc χ m, map_sub, map_one, e _ χ m]; rfl)
  have := rep_cls k (b := b) (w := fun g => R.ev χ (z.1 g)) ⟨(R.continuous χ).comp z.2.1, by simp only [z.2.2.1, map_zero],
    fun _ _ => by simp only [z.2.2.2, map_add, map_mul, e _ χ m]⟩
  rw [a, LinearMap.map_smul] at this
  exact (congrFun this g).symm

theorem sec_rep (k : χ₀ ∈ S.clean) {s : ∀ χ, H (S.gal b χ)} (h : IsSec (monomials S.G C) P.U s) : P.Sec (S.Z b) fun χ => rep b χ (s χ) :=
  ⟨fun g => let ⟨_, a, e⟩ := approx_rep h g; reg_of_mul (hol_den b _ P.aff) (isUnit_den k b) ((BallNeighbourhood.Reg.of_approx a).congr
    (((eventually_mem P).and (Site.eventually_clean k P)).mono fun χ m => e χ m.1 m.2)), .of_forall fun _ => rep_mem _⟩

end ArtinSoluble.L.Crys.CrystallineBlocks
