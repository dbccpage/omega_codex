import Gln.Functoriality.SmallRank.EtaleCohomology.DworkFamily.ProjectiveHypersurfaces
import Gln.Functoriality.SmallRank.EtaleCohomology.DworkFamily.DiagonalHypersurfaceVanishing
import Gln.Functoriality.SmallRank.EtaleCohomology.WeilCohomology.ModuleBaseChange
import Gln.Functoriality.SmallRank.EtaleCohomology.Lefschetz.TraceExtension
import Gln.Functoriality.SmallRank.EtaleCohomology.WeilCohomology.Theorems
section
open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory
noncomputable section
namespace DworkFamily.G.DworkGenericSpecialisation
variable {l : ℕ} [Fact l.Prime]

theorem pull_bij {X Y : SmallScheme₂} (g : X ⟶ Y) (i : ℕ)
    (h : ∀ n, Function.Bijective (puL (ZMod (l ^ (n + 1))) g (i : ℤ))) (n : ℕ) :
    Function.Bijective (ConstantSheafCohomology.pull g (Zn l n) i) := by
  cases n with
  | zero =>
    have := TorsionEtaleCohomology.sub_zero (l := l) (X := X) i
    have := TorsionEtaleCohomology.sub_zero (l := l) (X := Y) i
    exact ⟨fun _ _ _ => Subsingleton.elim _ _, fun y => ⟨0, Subsingleton.elim _ _⟩⟩
  | succ n =>
    have e : ∀ y, levelCohomologyEquiv X (n + 1) i (ConstantSheafCohomology.pull g (Zn l (n + 1)) i y) = puL _ g i (levelCohomologyEquiv Y (n + 1) i y) :=
      fun y => levelCohomologyEquiv_pull g (n + 1) i y
    constructor
    · intro a b hab
      apply (levelCohomologyEquiv Y (n + 1) i).injective
      apply (h n).1
      rw [← e, ← e, hab]
    · intro y
      obtain ⟨z, hz⟩ := (h n).2 (levelCohomologyEquiv X (n + 1) i y)
      obtain ⟨a, rfl⟩ := (levelCohomologyEquiv Y (n + 1) i).surjective z
      exact ⟨a, (levelCohomologyEquiv X (n + 1) i).injective (by rw [e, hz])⟩

theorem bijective_adicPullback_of_levelwise {X Y : SmallScheme₂} (g : X ⟶ Y) (i : ℕ) (h : ∀ n, Function.Bijective (ConstantSheafCohomology.pull g (Zn l n) i)) :
    Function.Bijective (adicPullback (l := l) g i) := by
  constructor
  · intro a b hab
    refine Subtype.ext (funext fun n => (h n).1 ?_)
    have := congrArg (fun x => x.1 n) hab
    simpa only [adicPullback, IntegralAdicCohomology.pull_apply] using this
  · intro y
    choose x hx using fun n => (h n).2 (y.1 n)
    have hc : x ∈ IntegralAdicCohomology l Y i := fun n m e => (h m).1 (by
      rw [hx m, ← y.2 n m e, ← hx n]
      exact (ConstantSheafCohomology.pull_map g (Zn.r e) i (x n)))
    refine ⟨⟨x, hc⟩, Subtype.ext (funext fun n => ?_)⟩
    change ((IntegralAdicCohomology.map fun n => ConstantSheafCohomology.pull g (Zn l n) i) ⟨x, hc⟩).1 n = _
    rw [IntegralAdicCohomology.pull_apply]
    exact hx n

theorem iso_lev {X Y : SmallScheme₂} (g : X ⟶ Y) [IsIso g] (n i : ℕ) : Function.Bijective (ConstantSheafCohomology.pull g (Zn l n) i) := by
  have e1 := ConstantSheafCohomology.pull_comp g (inv g) (M := Zn l n) i
  have e2 := ConstantSheafCohomology.pull_comp (inv g) g (M := Zn l n) i
  rw [IsIso.hom_inv_id, ConstantSheafCohomology.pull_id] at e1
  rw [IsIso.inv_hom_id, ConstantSheafCohomology.pull_id] at e2
  exact ⟨fun a b hab => by
      have := congrArg (ConstantSheafCohomology.pull (inv g) (Zn l n) i) hab
      simpa only [← LinearMap.comp_apply, ← e2, LinearMap.id_apply] using this,
    fun y => ⟨ConstantSheafCohomology.pull (inv g) (Zn l n) i y, by
      rw [← LinearMap.comp_apply, ← e1, LinearMap.id_apply]⟩⟩

theorem iso_bij {X Y : SmallScheme₂} (g : X ⟶ Y) [IsIso g] (i : ℕ) : Function.Bijective (adicPullback (l := l) g i) := by
  have e1 := adicPullback_comp (l := l) g (inv g) i
  have e2 := adicPullback_comp (l := l) (inv g) g i
  rw [IsIso.hom_inv_id, adicPullback_id] at e1
  rw [IsIso.inv_hom_id, adicPullback_id] at e2
  exact ⟨fun a b hab => by
      have := congrArg (adicPullback (l := l) (inv g) i) hab
      simpa only [← LinearMap.comp_apply, ← e2, LinearMap.id_apply] using this,
    fun y => ⟨adicPullback (l := l) (inv g) i y, by
      rw [← LinearMap.comp_apply, ← e1, LinearMap.id_apply]⟩⟩

section trait
variable {O K : Type} [CommRing O] [Field K] [Algebra O K] [hO : Trait O K] (hl : IsUnit (l : O))
  {d : ℕ} {X : SmallScheme₂} {f : X ⟶ UnitarySimilitudeShimura.Sp O} (hf : UnitarySimilitudeShimura.SP d f)
include hO hl hf
theorem lev_gen {X' : SmallScheme₂} {f' : X' ⟶ Sp K} {g : X' ⟶ X} (sq : IsPullback g f' f (specMapOfRingHom₂ (algebraMap O K))) (n i : ℕ) :
    Function.Bijective (ConstantSheafCohomology.pull g (Zn l n) i) :=
  pull_bij g i (fun n =>
    (isPush_u_genericFibre (Λ := ZMod (l ^ (n + 1))) (K := K) hl (good_of_smoothProper hl hf n) sq).acyc i i (zero_add _)) n

theorem bijective_pull_specialFibre {X' : SmallScheme₂} {f' : X' ⟶ Sp (IsLocalRing.ResidueField O)} {g : X' ⟶ X}
    (sq : IsPullback g f' f (specMapOfRingHom₂ (IsLocalRing.residue O))) (n i : ℕ) :
    Function.Bijective (ConstantSheafCohomology.pull g (Zn l n) i) :=
  pull_bij g i (fun n =>
    (acycMap_specialFibre (Λ := ZMod (l ^ (n + 1))) (K := K) hl (good_of_smoothProper hl hf n) sq).acyc (DerivedArrowOver.cst_isCartesianOfDegree _) (bounded_single₂ _) i i
      (zero_add _)) n
end trait
end DworkFamily.G.DworkGenericSpecialisation
end
end
section
open CategoryTheory Limits AlgebraicGeometry MvPolynomial EtaleCohomologyTheory.CoefficientVectorLinearForm CharactersWithLocalConditions AutomorphyLiftingStatement
noncomputable section
namespace DworkFamily.G.DworkGenericSpecialisation
attribute [local instance] MvPolynomial.gradedAlgebra
open DworkFibreRepresentation
variable {R : Type} [CommRing R] {M : ℕ}

theorem eval_dworkForm_ite {B : Type} [CommRing B] (φ : R →+* B) (c τ : R) (a : Fin (M + 1) → B) :
    eval₂Hom φ a (dwF M c τ) =
      ∑ k : Fin (M + 1), (if k = 0 then φ c else 1) * a k ^ (M + 1) - ((M + 1 : ℕ) : B) * φ τ * ∏ k, a k := by
  simp only [dwF, map_sub, map_sum, map_mul, map_pow, map_prod, eval₂Hom_C, eval₂Hom_X', map_natCast]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  split_ifs <;> simp

theorem mulPerm_zero (b : ZMod (M + 1)) : pm M b 0 = 0 := by
  unfold pm
  split_ifs with h
  · exact mul_zero _
  · rfl

theorem eval_sub {B : Type} [CommRing B] (φ : R →+* B) (c τ : R) (a : Fin (M + 1) → B) (ξ : Fin (M + 1) → B)
    (p : Equiv.Perm (Fin (M + 1))) (h1 : ∀ k, ξ k ^ (M + 1) = 1) (h2 : ∏ k, ξ k = 1) (h3 : p 0 = 0) :
    eval₂Hom φ (fun k => ξ k * a (p k)) (dwF M c τ) = eval₂Hom φ a (dwF M c τ) := by
  rw [eval_dworkForm_ite, eval_dworkForm_ite]
  have e1 : ∏ k, (ξ k * a (p k)) = ∏ k, a k := by
    rw [Finset.prod_mul_distrib, h2, one_mul, Equiv.prod_comp p a]
  have e2 : ∀ k, (if k = 0 then φ c else 1) * (ξ k * a (p k)) ^ (M + 1) =
      (if p k = 0 then φ c else 1) * a (p k) ^ (M + 1) := fun k => by
    have : p k = 0 ↔ k = 0 := ⟨fun e => p.injective (e.trans h3.symm), fun e => e ▸ h3⟩
    rw [mul_pow, h1, one_mul]
    simp only [this]
  rw [e1, Finset.sum_congr rfl fun k _ => e2 k,
    Equiv.sum_comp p fun k => (if k = 0 then φ c else 1) * a k ^ (M + 1)]

theorem isSub_substitution_of_prod_eq_one {X : Scheme.{0}} {i : X ⟶ Proj (HomogeneousGrading₂ R M)} {c τ : R} (h : Hyp M (dwF M c τ) i)
    (ξ : Fin (M + 1) → Rˣ) (p : Equiv.Perm (Fin (M + 1))) (h1 : ∀ k, ξ k ^ (M + 1) = 1) (h2 : ∏ k, ξ k = 1)
    (h3 : p 0 = 0) : IsSub i (fun k => (ξ k : R)) p (sm i (fun k => (ξ k : R)) p) := by
  have hx : ∃ α, IsSub i (fun k => (ξ k : R)) p α := by
    obtain ⟨α, a1, a2, a3⟩ := aut R M _ X i ξ p 1 h (fun B _ φ a => by
      rw [Units.val_one, map_one, one_mul]
      refine eval_sub φ c τ a _ p (fun k => ?_) ?_ h3
      · rw [← map_pow, ← Units.val_pow_eq_pow_val, h1, Units.val_one, map_one]
      · rw [← map_prod, ← Units.coe_prod, h2, Units.val_one, map_one])
    exact ⟨α, a1, a2, a3⟩
  unfold sm
  rw [dif_pos hx]
  exact hx.choose_spec

def uH (θ : Qb →+* R) (ξ : Fin (M + 1) → Qb) (hξ : ξ ∈ DiagonalProductOneGroup M) (k : Fin (M + 1)) : Rˣ :=
  Units.map θ.toMonoidHom (IsUnit.unit (M := Qb) (Ne.isUnit (a := ξ k) fun e => by
    have h1 : ξ k ^ (M + 1) = 1 := hξ.1 k
    rw [e, zero_pow (Nat.succ_ne_zero M)] at h1
    exact zero_ne_one h1))

theorem isSub_diagonal_action_ring {X : Scheme.{0}} {i : X ⟶ Proj (HomogeneousGrading₂ R M)} {c τ : R} (h : Hyp M (dwF M c τ) i) (θ : Qb →+* R)
    (ξ : Fin (M + 1) → Qb) (hξ : ξ ∈ DiagonalProductOneGroup M) : IsSub i (fun k => θ (ξ k)) 1 ((hAct i θ).h ξ) := by
  have e : ∀ k, ((uH θ ξ hξ k : Rˣ) : R) = θ (ξ k) := fun k => by simp [uH]
  have := isSub_substitution_of_prod_eq_one h (uH θ ξ hξ) 1 (fun k => Units.ext (by
    rw [Units.val_pow_eq_pow_val, e, ← map_pow, hξ.1 k, map_one, Units.val_one]))
    (Units.ext (by
      rw [Units.coe_prod, Finset.prod_congr rfl fun k _ => e k, ← map_prod, hξ.2, map_one, Units.val_one])) rfl
  simp only [e] at this
  exact this

theorem isSub_perm_action_ring {X : Scheme.{0}} {i : X ⟶ Proj (HomogeneousGrading₂ R M)} {c τ : R} (h : Hyp M (dwF M c τ) i) (θ : Qb →+* R)
    (b : ZMod (M + 1)) : IsSub i (fun _ => 1) (pm M b) ((hAct i θ).p b) := by
  have := isSub_substitution_of_prod_eq_one h (fun _ => 1) (pm M b) (fun k => one_pow _) (by simp) (mulPerm_zero b)
  simp only [Units.val_one] at this
  exact this

theorem IsSub.eff {X : Scheme.{0}} {i : X ⟶ Proj (HomogeneousGrading₂ R M)} {ξ : Fin (M + 1) → R} {p : Equiv.Perm (Fin (M + 1))}
    {α : X ⟶ X} (h : IsSub i ξ p α) : Eff i i ξ p α := h.2.2
theorem IsSub.ovr {X : Scheme.{0}} {i : X ⟶ Proj (HomogeneousGrading₂ R M)} {ξ : Fin (M + 1) → R} {p : Equiv.Perm (Fin (M + 1))}
    {α : X ⟶ X} (h : IsSub i ξ p α) : LiesOverSpecMap i i (RingHom.id R) α := by
  rw [LiesOverSpecMap, h.2.1]
  simp

end DworkFamily.G.DworkGenericSpecialisation
end
end
section
open CategoryTheory Limits AlgebraicGeometry MvPolynomial EtaleCohomologyTheory.CoefficientVectorLinearForm CharactersWithLocalConditions AutomorphyLiftingStatement
noncomputable section
namespace DworkFamily.G.DworkGenericSpecialisation
attribute [local instance] MvPolynomial.gradedAlgebra
open DworkFibreRepresentation
variable {R R' : Type} [CommRing R] [CommRing R'] {M : ℕ}

theorem exists_substitution_map_perm_scaling {X X' : Scheme.{0}} {i : X ⟶ Proj (HomogeneousGrading₂ R M)} {i' : X' ⟶ Proj (HomogeneousGrading₂ R' M)}
    {F : MvPolynomial (Fin (M + 1)) R} {F' : MvPolynomial (Fin (M + 1)) R'} (θ : R →+* R')
    (h : Hyp M F i) (h' : Hyp M F' i') (ξ : Fin (M + 1) → R'ˣ) (p : Equiv.Perm (Fin (M + 1)))
    (hz : ∀ (B : Type) [CommRing B] (φ : R' →+* B) (a : Fin (M + 1) → B), eval₂Hom φ a F' = 0 →
      eval₂Hom (φ.comp θ) (fun k => φ (ξ k) * a (p k)) F = 0) :
    ∃ α : X' ⟶ X, ScalesAndPermutesCoordinates i' i θ (fun k => (ξ k : R')) p α := by
  obtain ⟨α, h1, h2⟩ := smap θ h h' ξ p hz
  exact ⟨α, h1, h2⟩

def up (w : R) : Fin (M + 1) → R := Function.update (fun _ => 1) 0 w
theorem up_zero (w : R) : up (M := M) w 0 = w := Function.update_self ..
theorem up_ne (w : R) {k : Fin (M + 1)} (h : k ≠ 0) : up (M := M) w k = 1 := Function.update_of_ne h ..
theorem map_up {B : Type} [CommRing B] (φ : R →+* B) (w : R) (k : Fin (M + 1)) : φ (up w k) = up (φ w) k := by
  by_cases h : k = 0
  · subst h; simp [up_zero]
  · simp [up_ne _ h]
theorem prod_up (w : R) : ∏ k : Fin (M + 1), up (M := M) w k = w := by
  rw [up, Finset.prod_update_of_mem (Finset.mem_univ _)]
  simp
def upU (w : Rˣ) : Fin (M + 1) → Rˣ := Function.update (fun _ => 1) 0 w
theorem upU_val (w : Rˣ) (k : Fin (M + 1)) : ((upU w k : Rˣ) : R) = up (w : R) k := by
  by_cases h : k = 0
  · subst h; simp [upU, up]
  · simp [upU, up, Function.update_of_ne h]

theorem eval_up {B : Type} [CommRing B] (φ : R →+* B) (ψ : R' →+* B) (c τ : R) (c' τ' : R') (w : B)
    (a : Fin (M + 1) → B) (h1 : ψ c' = φ c * w ^ (M + 1)) (h2 : ψ τ' = φ τ * w) :
    eval₂Hom φ (fun k => up w k * a k) (dwF M c τ) = eval₂Hom ψ a (dwF M c' τ') := by
  rw [eval_dworkForm_ite, eval_dworkForm_ite, Finset.prod_mul_distrib, prod_up, h2]
  have e : ∀ k : Fin (M + 1), (if k = 0 then φ c else 1) * (up w k * a k) ^ (M + 1) =
      (if k = 0 then ψ c' else 1) * a k ^ (M + 1) := fun k => by
    by_cases h : k = 0
    · subst h; simp only [if_true, up_zero, h1, mul_pow]; ring
    · simp [h, up_ne _ h]
  rw [Finset.sum_congr rfl fun k _ => e k]
  ring

theorem sq_comm {R₁ R₂ : Type} [CommRing R₁] [CommRing R₂] {X₁ X₂ : Scheme.{0}} {i₁ : X₁ ⟶ Proj (HomogeneousGrading₂ R₁ M)}
    {i₂ : X₂ ⟶ Proj (HomogeneousGrading₂ R₂ M)} [Mono i₁] {ρ : R₁ →+* R₂} {ψ₁ : R₁ →+* R₁} {ψ₂ : R₂ →+* R₂}
    {x y₂ : Fin (M + 1) → R₂} {y₁ : Fin (M + 1) → R₁} {p q₁ q₂ : Equiv.Perm (Fin (M + 1))}
    {ι : X₂ ⟶ X₁} {A₁ : X₁ ⟶ X₁} {A₂ : X₂ ⟶ X₂} (E : ScalesAndPermutesCoordinates i₂ i₁ ρ x p ι) (E₁ : ScalesAndPermutesCoordinates i₁ i₁ ψ₁ y₁ q₁ A₁)
    (E₂ : ScalesAndPermutesCoordinates i₂ i₂ ψ₂ y₂ q₂ A₂) (h₁ : ρ.comp ψ₁ = ψ₂.comp ρ)
    (h₂ : ∀ k, x (q₁ k) * ρ (y₁ k) = y₂ (p k) * ψ₂ (x k)) (h₃ : p * q₁ = q₂ * p) :
    ι ≫ A₁ = A₂ ≫ ι := by
  have c₁ := E.comp E₁
  have c₂ := E₂.comp E
  rw [h₁, funext h₂, h₃] at c₁
  exact c₁.uniq c₂

theorem exists_substitution_map_coord_scaling {X X' : Scheme.{0}} {i : X ⟶ Proj (HomogeneousGrading₂ R M)} {i' : X' ⟶ Proj (HomogeneousGrading₂ R' M)}
    {F : MvPolynomial (Fin (M + 1)) R} {F' : MvPolynomial (Fin (M + 1)) R'} (θ : R →+* R')
    (h : Hyp M F i) (h' : Hyp M F' i') (w : R'ˣ)
    (hz : ∀ (B : Type) [CommRing B] (φ : R' →+* B) (a : Fin (M + 1) → B), eval₂Hom φ a F' = 0 →
      eval₂Hom (φ.comp θ) (fun k => up (φ w) k * a k) F = 0) :
    ∃ α : X' ⟶ X, ScalesAndPermutesCoordinates i' i θ (up (w : R')) 1 α := by
  obtain ⟨α, hα⟩ := exists_substitution_map_perm_scaling θ h h' (upU w) 1 (fun B _ φ a e => by
    have e' : (fun k => φ (upU w k) * a ((1 : Equiv.Perm (Fin (M + 1))) k)) = fun k => up (φ w) k * a k := by
      funext k
      rw [upU_val, map_up]
      rfl
    rw [e']
    exact hz B φ a e)
  rw [funext (upU_val w)] at hα
  exact ⟨α, hα⟩

section lvl
variable {O L L₂ : Type} [CommRing O] [CommRing L] [CommRing L₂] {Xo Y : Scheme.{0}} {io : Xo ⟶ Proj (HomogeneousGrading₂ O M)}
  {iY : Y ⟶ Proj (HomogeneousGrading₂ L₂ M)} {tO : O} {c τ : L₂}

theorem lvl (ho : Hyp M (dwF M 1 tO) io) (θ : O →+* L) (e : L ≃+* L₂) (hY : Hyp M (dwF M c τ) iY) (w : L₂ˣ)
    (h1 : c = (w : L₂) ^ (M + 1)) (h2 : τ = e (θ tO) * w) :
    ∃ a : Y ⟶ UnitarySimilitudeShimura.bc (io ≫ ProjSpace.π O M) θ, IsIso a ∧
      ScalesAndPermutesCoordinates iY io ((e : L →+* L₂).comp θ) (up (w : L₂)) 1 (a ≫ pullback.fst _ _) ∧
      a ≫ pullback.snd _ _ = iY ≫ ProjSpace.π L₂ M ≫ UnitarySimilitudeShimura.spectrumMap₂ (e : L →+* L₂) := by
  obtain ⟨B, hB⟩ := FermatDiagonalActionJacobiCount.exists_hypersurfaceBaseChange ho θ
  rw [map_dworkForm, map_one] at hB
  have := hY.1
  obtain ⟨α, hα⟩ := exists_substitution_map_coord_scaling (e : L →+* L₂) hB hY w (fun B _ φ a hz => by
    have := eval_up (φ.comp (e : L →+* L₂)) φ 1 (θ tO) c τ (φ w) a (by simp [h1]) (by simp [h2])
    rw [← hz, ← this])
  obtain ⟨α', hα'⟩ := exists_substitution_map_coord_scaling (e.symm : L₂ →+* L) hY hB (Units.map (e.symm : L₂ →* L) w⁻¹) (fun B _ φ a hz => by
    have hx : e.symm (w : L₂) * (Units.map (e.symm : L₂ →* L) w⁻¹ : Lˣ) = 1 := by
      change e.symm (w : L₂) * e.symm ((w⁻¹ : L₂ˣ) : L₂) = 1
      rw [← map_mul]; simp
    have := eval_up (φ.comp (e.symm : L₂ →+* L)) φ c τ 1 (θ tO) (φ (Units.map (e.symm : L₂ →* L) w⁻¹ : Lˣ)) a (by
      change φ 1 = φ (e.symm c) * _
      rw [h1, map_pow e.symm, ← map_pow φ, ← map_mul, ← mul_pow, hx, one_pow]) (by
      change φ (θ tO) = φ (e.symm τ) * _
      rw [h2, map_mul e.symm, ← map_mul φ, mul_assoc, hx, mul_one, RingEquiv.symm_apply_apply])
    rw [← hz, ← this])
  have c1 := hα.comp hα'
  have c2 := hα'.comp hα
  have s1 : ((e : L →+* L₂)).comp (e.symm : L₂ →+* L) = RingHom.id _ := by ext x; simp
  have s2 : ((e.symm : L₂ →+* L)).comp (e : L →+* L₂) = RingHom.id _ := by ext x; simp
  have v1 : (fun k : Fin (M + 1) => (up (w : L₂) ((1 : Equiv.Perm (Fin (M + 1))) k)) *
      (e : L →+* L₂) (up ((Units.map (e.symm : L₂ →* L) w⁻¹ : Lˣ) : L) k)) = fun _ => 1 := by
    funext k
    rw [map_up]
    by_cases h : k = 0
    · subst h; simp [up_zero]
    · simp [up_ne _ h]
  have v2 : (fun k : Fin (M + 1) => (up ((Units.map (e.symm : L₂ →* L) w⁻¹ : Lˣ) : L) ((1 : Equiv.Perm (Fin (M + 1))) k)) *
      (e.symm : L₂ →+* L) (up (w : L₂) k)) = fun _ => 1 := by
    funext k
    rw [map_up]
    by_cases h : k = 0
    · subst h
      simp only [Equiv.Perm.one_apply, up_zero, Units.coe_map, MonoidHom.coe_coe, RingHom.coe_coe, ← map_mul]
      simp
    · simp [up_ne _ h]
  rw [s1, v1, mul_one] at c1
  rw [s2, v2, mul_one] at c2
  have i1 : α ≫ α' = 𝟙 Y := c1.uniq ScalesAndPermutesCoordinates.id'
  have i2 : α' ≫ α = 𝟙 _ := c2.uniq ScalesAndPermutesCoordinates.id'
  have c3 := hα.comp (ScalesAndPermutesCoordinates.of_eff B.fst)
  have v3 : (fun k : Fin (M + 1) => (up (w : L₂) ((1 : Equiv.Perm (Fin (M + 1))) k)) * (e : L →+* L₂) 1) = up (w : L₂) := by
    funext k
    simp
  rw [v3, mul_one] at c3
  refine ⟨α, ⟨α', i1, i2⟩, c3, ?_⟩
  rw [← B.snd]
  exact hα.1
end lvl
end DworkFamily.G.DworkGenericSpecialisation
end
end
section
open CharactersWithLocalConditions AutomorphyLiftingStatement
open scoped Classical
noncomputable section
namespace DworkFamily.G
namespace DworkEigenspaceBasics
open DworkFibreRepresentation
section grp
variable {M n u : ℕ}

theorem memPowersMod_pow₂ (p : DworkFamily.Par (M + 1) n u) (i : ℕ) : DworkFamily.MemPowersMod (M + 1) n u ((u : ZMod (M + 1)) ^ i) :=
  ⟨i % n, Nat.mod_lt _ p.np.pos, by rw [← p.ord, pow_mod_orderOf]⟩
theorem mul_memPowersMod (p : DworkFamily.Par (M + 1) n u) {b b' : ZMod (M + 1)} (hb : DworkFamily.MemPowersMod (M + 1) n u b)
    (hb' : DworkFamily.MemPowersMod (M + 1) n u b') : DworkFamily.MemPowersMod (M + 1) n u (b * b') := by
  obtain ⟨i, -, rfl⟩ := hb
  obtain ⟨i', -, rfl⟩ := hb'
  rw [← pow_add]
  exact memPowersMod_pow₂ p _
theorem memPowersMod_of_mul_eq_one (p : DworkFamily.Par (M + 1) n u) {s s' : ZMod (M + 1)} (hs : DworkFamily.MemPowersMod (M + 1) n u s) (h : s * s' = 1) :
    DworkFamily.MemPowersMod (M + 1) n u s' := by
  obtain ⟨i, hi, rfl⟩ := hs
  have h1 : (u : ZMod (M + 1)) ^ (n - i) * (u : ZMod (M + 1)) ^ i = 1 := by
    rw [← pow_add, Nat.sub_add_cancel hi.le, ← p.ord, pow_orderOf_eq_one]
  have h2 : s' = (u : ZMod (M + 1)) ^ (n - i) := by
    calc s' = ((u : ZMod (M + 1)) ^ (n - i) * (u : ZMod (M + 1)) ^ i) * s' := by rw [h1, one_mul]
      _ = _ := by rw [mul_assoc, h, mul_one]
  rw [h2]
  exact memPowersMod_pow₂ p _

theorem mul_label_eq_label_mul (p : DworkFamily.Par (M + 1) n u) {s s' : ZMod (M + 1)} (hs : DworkFamily.MemPowersMod (M + 1) n u s)
    (hs' : DworkFamily.MemPowersMod (M + 1) n u s') (h : s * s' = 1) (k : ZMod (M + 1)) :
    s' * DworkFamily.lab (M + 1) n u k = DworkFamily.lab (M + 1) n u (s' * k) := by
  have hk1 : k = s * (s' * k) := by rw [← mul_assoc, h, one_mul]
  unfold DworkFamily.lab
  by_cases hk : k = 0 ∨ DworkFamily.MemPowersMod (M + 1) n u k
  · have hk' : s' * k = 0 ∨ DworkFamily.MemPowersMod (M + 1) n u (s' * k) :=
      hk.imp (fun h0 => by rw [h0, mul_zero]) (mul_memPowersMod p hs')
    rw [if_pos hk, if_pos hk', mul_zero]
  · have hk' : ¬ (s' * k = 0 ∨ DworkFamily.MemPowersMod (M + 1) n u (s' * k)) := fun h' =>
      hk (h'.imp (fun h0 => by rw [hk1, h0, mul_zero]) (fun h0 => by rw [hk1]; exact mul_memPowersMod p hs h0))
    rw [if_neg hk, if_neg hk']

abbrev zc (k : Fin (M + 1)) : ZMod (M + 1) := (k.val : ZMod (M + 1))

theorem labelNat_cast_eq_label_zc (k : Fin (M + 1)) : ((DworkFamily.labelNat (M + 1) n u k : ℕ) : ZMod (M + 1)) =
    DworkFamily.lab (M + 1) n u (zc k) := by
  unfold DworkFamily.labelNat
  rw [ZMod.natCast_zmod_val]

theorem zc_mulPerm {b : ZMod (M + 1)} (h : IsUnit b) (k : Fin (M + 1)) :
    zc (pm M b k) = b * zc k := mulPerm_val_cast₂ h k

theorem pow_congr' {R : Type} [Monoid R] {N : ℕ} [NeZero N] {z : R} (hz : z ^ N = 1) {x y : ℕ}
    (h : (x : ZMod N) = y) : z ^ x = z ^ y := by
  have h1 := (ZMod.natCast_eq_natCast_iff' x y N).1 h
  rw [← Nat.div_add_mod x N, ← Nat.div_add_mod y N, pow_add, pow_add, pow_mul, pow_mul, hz, one_pow, one_pow, h1]

theorem hg_finite : (DiagonalProductOneGroup M).Finite := by
  have h : {z : Qb | z ^ (M + 1) = 1}.Finite := by
    refine (Polynomial.nthRootsFinset (M + 1) (1 : Qb)).finite_toSet.subset fun z hz => ?_
    simpa [Polynomial.mem_nthRootsFinset (Nat.succ_pos M)] using hz
  exact (Set.Finite.pi' fun _ => h).subset fun ξ hξ k => hξ.1 k

theorem hg_one : (fun _ => 1 : Fin (M + 1) → Qb) ∈ DiagonalProductOneGroup M := ⟨fun _ => one_pow _, by simp⟩

theorem hg_perm {ξ : Fin (M + 1) → Qb} (h : ξ ∈ DiagonalProductOneGroup M) (e : Equiv.Perm (Fin (M + 1))) :
    (fun k => ξ (e k)) ∈ DiagonalProductOneGroup M :=
  ⟨fun k => h.1 _, by rw [Equiv.prod_comp e ξ]; exact h.2⟩
theorem hg_pow {ξ : Fin (M + 1) → Qb} (h : ξ ∈ DiagonalProductOneGroup M) (c : ℕ) : (fun k => ξ k ^ c) ∈ DiagonalProductOneGroup M :=
  ⟨fun k => by rw [← pow_mul, mul_comm, pow_mul, h.1, one_pow], by rw [Finset.prod_pow, h.2, one_pow]⟩

theorem sum_shift {A : Type} [AddCommGroup A] (f : ℕ → A) (hf : ∀ m, f (m + n) = f m) (i : ℕ) :
    ∑ m ∈ Finset.range n, f (m + i) = ∑ m ∈ Finset.range n, f m := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [← ih]
    have h1 : ∑ m ∈ Finset.range (n + 1), f (m + i) = ∑ m ∈ Finset.range n, f (m + i) + f (n + i) :=
      Finset.sum_range_succ _ n
    have h2 : ∑ m ∈ Finset.range (n + 1), f (m + i) = ∑ m ∈ Finset.range n, f (m + 1 + i) + f (0 + i) :=
      Finset.sum_range_succ' _ n
    have h3 : f (n + i) = f (0 + i) := by rw [add_comm n i, hf, zero_add]
    rw [h1, h3] at h2
    have h4 := add_right_cancel h2
    rw [h4]
    exact Finset.sum_congr rfl fun m _ => by congr 1; ring
end grp

section chi
variable (l : ℕ) [Fact l.Prime] {M n u : ℕ} (j : Qb →+* Ql l)

theorem character_labelNat_perm_pow_invariant (p : DworkFamily.Par (M + 1) n u) {s s' : ZMod (M + 1)} (hs : DworkFamily.MemPowersMod (M + 1) n u s)
    (hs' : DworkFamily.MemPowersMod (M + 1) n u s') (h : s * s' = 1) {ξ : Fin (M + 1) → Qb} (hξ : ξ ∈ DiagonalProductOneGroup M) :
    diagonalCharacterValue l j (DworkFamily.labelNat (M + 1) n u) (fun k => ξ (pm M s' k) ^ s'.val) = diagonalCharacterValue l j (DworkFamily.labelNat (M + 1) n u) ξ := by
  have hu : IsUnit s' := IsUnit.of_mul_eq_one _ (by rw [mul_comm]; exact h)
  unfold diagonalCharacterValue
  rw [← Equiv.prod_comp (pm M s') (fun k => j (ξ k) ^ DworkFamily.labelNat (M + 1) n u k)]
  refine Finset.prod_congr rfl fun k _ => ?_
  rw [map_pow, ← pow_mul]
  refine pow_congr' (N := M + 1) (by rw [← map_pow, hξ.1, map_one]) ?_
  rw [Nat.cast_mul, ZMod.natCast_zmod_val, labelNat_cast_eq_label_zc, labelNat_cast_eq_label_zc, mul_label_eq_label_mul p hs hs' h, zc_mulPerm hu]

theorem character_value_ne_zero (a : Fin (M + 1) → ℕ) {ξ : Fin (M + 1) → Qb} (hξ : ξ ∈ DiagonalProductOneGroup M) : diagonalCharacterValue l j a ξ ≠ 0 := by
  unfold diagonalCharacterValue
  refine Finset.prod_ne_zero_iff.2 fun k _ => pow_ne_zero _ fun h0 => ?_
  have h1 : ξ k = 0 := by simpa using h0
  have h2 := hξ.1 k
  rw [h1, zero_pow (Nat.succ_ne_zero M)] at h2
  exact zero_ne_one h2

variable {W : Type} [AddCommGroup W] [Module (Ql l) W]

theorem E_fix (a : Fin (M + 1) → ℕ) (D : (Fin (M + 1) → Qb) → (W →ₗ[Ql l] W)) {v : W}
    (hv : ∀ ξ ∈ DiagonalProductOneGroup M, D ξ v = (diagonalCharacterValue l j a ξ)⁻¹ • v) : CharacterProjector l j a D v = v := by
  unfold CharacterProjector
  rw [finsum_mem_eq_finite_toFinset_sum _ hg_finite, LinearMap.smul_apply, LinearMap.sum_apply]
  have h1 : ∀ ξ ∈ (hg_finite (M := M)).toFinset, (diagonalCharacterValue l j a ξ • D ξ) v = v := fun ξ hξ => by
    have hξ' : ξ ∈ DiagonalProductOneGroup M := by simpa using hξ
    rw [LinearMap.smul_apply, hv ξ hξ', smul_smul, mul_inv_cancel₀ (character_value_ne_zero l j a hξ'), one_smul]
  rw [Finset.sum_congr rfl h1, Finset.sum_const, ← Nat.cast_smul_eq_nsmul (Ql l), smul_smul,
    Nat.card_coe_set_eq, Set.ncard_eq_toFinset_card _ hg_finite]
  have h2 : (((hg_finite (M := M)).toFinset.card : ℕ) : Ql l) ≠ 0 := by
    refine Nat.cast_ne_zero.2 (Finset.card_ne_zero.2 ⟨fun _ => 1, ?_⟩)
    exact (Set.Finite.mem_toFinset _).2 hg_one
  rw [inv_mul_cancel₀ h2, one_smul]
end chi
end DworkEigenspaceBasics
end DworkFamily.G
end
end
section
open CharactersWithLocalConditions AutomorphyLiftingStatement
open scoped Classical
noncomputable section
namespace DworkFamily.G
namespace DworkEigenspaceBasics
open DworkFibreRepresentation
section tr
variable {K W : Type} [Field K] [AddCommGroup W] [Module K W] [FiniteDimensional K W] {m : ℕ}

theorem trace_abs (E S T : W →ₗ[K] W) (b : Fin m → W) (c : Matrix (Fin m) (Fin m) K)
    (hEE : ∀ v, E (E v) = E v) (hES : ∀ v, E v = v → E (S v) = v)
    (hli : LinearIndependent K b) (hsp : Submodule.span K (Set.range b) = LinearMap.range (S ∘ₗ E))
    (hT : ∀ i, T (E (b i)) = ∑ k, c k i • E (b k)) (hSw : ∀ i, S (E (b i)) = b i) :
    c.trace = LinearMap.trace K W (T ∘ₗ E) := by
  let A : (Fin m → K) →ₗ[K] W := Fintype.linearCombination K fun i => E (b i)
  have hA : ∀ x, A x = ∑ i, x i • E (b i) := fun x => Fintype.linearCombination_apply K _ x
  let Bs := Module.Basis.span hli
  let φ : W →ₗ[K] Submodule.span K (Set.range b) :=
    (S ∘ₗ E).codRestrict _ fun v => by rw [hsp]; exact ⟨v, rfl⟩
  have hφ : ∀ v, (φ v : W) = S (E v) := fun v => rfl
  let B : W →ₗ[K] (Fin m → K) := Bs.equivFun.toLinearMap ∘ₗ φ
  have hBv : ∀ v, S (E v) = ∑ i, B v i • b i := fun v => by
    have h1 := congrArg Subtype.val (Bs.sum_equivFun (φ v))
    rw [Submodule.coe_sum] at h1
    rw [← hφ, ← h1]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Submodule.coe_smul, Module.Basis.span_apply]
    rfl
  have hEA : ∀ v, E v = A (B v) := fun v => by
    have h1 := congrArg E (hBv v)
    rw [hES _ (hEE v), map_sum] at h1
    rw [h1, hA]
    exact Finset.sum_congr rfl fun i _ => map_smul _ _ _
  have hBA : B ∘ₗ A = LinearMap.id := by
    refine LinearMap.ext fun x => ?_
    have h1 : φ (A x) = Bs.equivFun.symm x := by
      refine Subtype.ext ?_
      rw [hφ, hA, Module.Basis.equivFun_symm_apply, map_sum, map_sum, Submodule.coe_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul, map_smul, hEE, hSw, Submodule.coe_smul, Module.Basis.span_apply]
    show Bs.equivFun (φ (A x)) = x
    rw [h1, LinearEquiv.apply_symm_apply]
  have hTE : T ∘ₗ E = A ∘ₗ (c.toLin' ∘ₗ B) := by
    refine LinearMap.ext fun v => ?_
    have hC : ∀ (y : Fin m → K) k, (c.toLin' y) k = ∑ i, c k i * y i := fun y k => rfl
    show T (E v) = A (c.toLin' (B v))
    rw [hEA v, hA, hA, map_sum]
    simp only [map_smul, hT, hC, Finset.smul_sum, Finset.sum_smul, smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => ?_
    rw [mul_comm]
  rw [hTE, LinearMap.trace_comp_comm', LinearMap.comp_assoc, hBA, LinearMap.comp_id, Matrix.trace_toLin'_eq]
end tr

section main
variable (l : ℕ) [Fact l.Prime] {M n u : ℕ} {W : Type} [AddCommGroup W] [Module (Ql l) W]
  {L : Submodule (Ol l) W} {D : (Fin (M + 1) → Qb) → (W →ₗ[Ql l] W)} {P : ZMod (M + 1) → (W →ₗ[Ql l] W)}
  (j : Qb →+* Ql l)

theorem T_eig (hS : Sys l n u L D P)
    (hE3 : ∀ ξ ∈ DiagonalProductOneGroup M, D ξ ∘ₗ CharacterProjector l j (DworkFamily.labelNat (M + 1) n u) D =
      (diagonalCharacterValue l j (DworkFamily.labelNat (M + 1) n u) ξ)⁻¹ • CharacterProjector l j (DworkFamily.labelNat (M + 1) n u) D)
    {s s' : ZMod (M + 1)} (hs : DworkFamily.MemPowersMod (M + 1) n u s) (hss : s * s' = 1) {G : W →ₗ[Ql l] W}
    (hN : Nrm l n u D P s G) {w : W} (hw : CharacterProjector l j (DworkFamily.labelNat (M + 1) n u) D w = w) :
    CharacterProjector l j (DworkFamily.labelNat (M + 1) n u) D (P s' (G w)) = P s' (G w) := by
  have p := hS.par
  have hs' := memPowersMod_of_mul_eq_one p hs hss
  refine E_fix l j _ D fun ξ hξ => ?_
  have hξ' : (fun k => ξ (pm M s' k)) ∈ DiagonalProductOneGroup M := hg_perm hξ (pm M s')
  have hζ : (fun k => ξ (pm M s' k) ^ s'.val) ∈ DiagonalProductOneGroup M := hg_pow hξ' _
  have h1 : D ξ (P s' (G w)) = P s' (D (fun k => ξ (pm M s' k)) (G w)) :=
    LinearMap.congr_fun (hS.PD s' hs' ξ hξ) (G w)
  have h2 : (fun k => (ξ (pm M s' k) ^ s'.val) ^ s.val) = fun k => ξ (pm M s' k) := by
    funext k
    rw [← pow_mul]
    conv_rhs => rw [← pow_one (ξ (pm M s' k))]
    refine pow_congr' (N := M + 1) (hξ.1 _) ?_
    rw [Nat.cast_mul, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, mul_comm, hss, Nat.cast_one]
  have h3 : G (D (fun k => ξ (pm M s' k) ^ s'.val) w) = D (fun k => ξ (pm M s' k)) (G w) := by
    have := LinearMap.congr_fun (hN.2 _ hζ) w
    simp only [LinearMap.comp_apply] at this
    rw [h2] at this
    exact this
  have h4 : D (fun k => ξ (pm M s' k) ^ s'.val) w =
      (diagonalCharacterValue l j (DworkFamily.labelNat (M + 1) n u) (fun k => ξ (pm M s' k) ^ s'.val))⁻¹ • w := by
    have := LinearMap.congr_fun (hE3 _ hζ) w
    rw [LinearMap.comp_apply, hw, LinearMap.smul_apply, hw] at this
    exact this
  rw [h1, ← h3, h4, map_smul, map_smul, character_labelNat_perm_pow_invariant l j p hs hs' hss hξ]

theorem S_P (hS : Sys l n u L D P) {b : ZMod (M + 1)} (hb : DworkFamily.MemPowersMod (M + 1) n u b) (x : W) :
    SumOverPowers l n u P (P b x) = SumOverPowers l n u P x := by
  obtain ⟨i, -, rfl⟩ := hb
  have p := hS.par
  unfold SumOverPowers
  rw [LinearMap.sum_apply, LinearMap.sum_apply]
  have h1 : ∀ m, P ((u : ZMod (M + 1)) ^ m) (P ((u : ZMod (M + 1)) ^ i) x) = P ((u : ZMod (M + 1)) ^ (m + i)) x :=
    fun m => by
      rw [pow_add, hS.Pm _ _ (memPowersMod_pow₂ p m) (memPowersMod_pow₂ p i)]
      rfl
  simp only [h1]
  refine sum_shift (fun m => P ((u : ZMod (M + 1)) ^ m) x) (fun m => ?_) i
  have h2 : (u : ZMod (M + 1)) ^ n = 1 := by rw [← p.ord, pow_orderOf_eq_one]
  simp only [pow_add, h2, mul_one]

theorem G_S (hS : Sys l n u L D P) {s : ZMod (M + 1)} {G : W →ₗ[Ql l] W} (hN : Nrm l n u D P s G) (x : W) :
    G (SumOverPowers l n u P x) = SumOverPowers l n u P (G x) := by
  unfold SumOverPowers
  rw [LinearMap.sum_apply, LinearMap.sum_apply, map_sum]
  exact Finset.sum_congr rfl fun m _ => LinearMap.congr_fun (hN.1 _ (memPowersMod_pow₂ hS.par m)) x

theorem symmetrised_lattice_map_mem (hS : Sys l n u L D P)
    (hE3 : ∀ ξ ∈ DiagonalProductOneGroup M, D ξ ∘ₗ CharacterProjector l j (DworkFamily.labelNat (M + 1) n u) D =
      (diagonalCharacterValue l j (DworkFamily.labelNat (M + 1) n u) ξ)⁻¹ • CharacterProjector l j (DworkFamily.labelNat (M + 1) n u) D)
    (hE5 : ∀ v, v ∈ SymmetrisedEigenlattice l j n u L D P ↔ ∃ w ∈ L, CharacterProjector l j (DworkFamily.labelNat (M + 1) n u) D w = w ∧ SumOverPowers l n u P w = v)
    {s s' : ZMod (M + 1)} (hs : DworkFamily.MemPowersMod (M + 1) n u s) (hss : s * s' = 1) {G : W →ₗ[Ql l] W}
    (hN : Nrm l n u D P s G) (hGL : ∀ v ∈ L, G v ∈ L) {v : W} (hv : v ∈ SymmetrisedEigenlattice l j n u L D P) :
    G v ∈ SymmetrisedEigenlattice l j n u L D P := by
  obtain ⟨w, hwL, hw, rfl⟩ := (hE5 v).1 hv
  have hs' := memPowersMod_of_mul_eq_one hS.par hs hss
  exact (hE5 _).2 ⟨P s' (G w), hS.PermMem s' hs' _ (hGL w hwL), T_eig l j hS hE3 hs hss hN hw,
    by rw [S_P l hS hs', G_S l hS hN]⟩
end main
end DworkEigenspaceBasics

open DworkFibreRepresentation DworkEigenspaceBasics in
theorem symmetrisedLatticeAutTrace_holds (h1 : T.EigenProjectorBasicFacts) (h2 : T.SymmetrisedLatticeFree) : T.SymmetrisedLatticeAutTrace := by
  intro l _ M n u W _ _ L D P j s s' G G' hS hs hss hN hN' hGG' hG'G hGL hG'L
  obtain ⟨i1, i2, i3, i4, i5⟩ := h1 l j hS
  have p := hS.par
  have hs' := memPowersMod_of_mul_eq_one p hs hss
  have hss' : s' * s = 1 := by rw [mul_comm]; exact hss
  have hc : ∀ v, G (G' v) = v := fun v => LinearMap.congr_fun hGG' v
  have hc' : ∀ v, G' (G v) = v := fun v => LinearMap.congr_fun hG'G v
  have hst : Stab l (SymmetrisedEigenlattice l j n u L D P) G :=
    ⟨⟨fun x y h => by rw [← hc' x, ← hc' y, h], fun y => ⟨G' y, hc y⟩⟩, fun v =>
      ⟨fun h => by
        have := symmetrised_lattice_map_mem l j hS i3 i5 hs' hss' hN' hG'L h
        rwa [hc'] at this, symmetrised_lattice_map_mem l j hS i3 i5 hs hss hN hGL⟩⟩
  refine ⟨hst, fun {m} b => ?_⟩
  obtain ⟨hli, hsp⟩ := (h2 l j hS).2 b
  have := hS.fd
  have hEE : ∀ v, CharacterProjector l j (DworkFamily.labelNat (M + 1) n u) D (CharacterProjector l j (DworkFamily.labelNat (M + 1) n u) D v) =
      CharacterProjector l j (DworkFamily.labelNat (M + 1) n u) D v := fun v => LinearMap.congr_fun i1 v
  have hw : ∀ i, ∃ w ∈ L, CharacterProjector l j (DworkFamily.labelNat (M + 1) n u) D w = w ∧ SumOverPowers l n u P w = (b i : W) :=
    fun i => (i5 _).1 (b i).2
  have hEb : ∀ i, SumOverPowers l n u P (CharacterProjector l j (DworkFamily.labelNat (M + 1) n u) D (b i : W)) = (b i : W) := fun i => by
    obtain ⟨w, -, hw1, hw2⟩ := hw i
    rw [← hw2, i4 w hw1]
  have hfix : ∀ i, CharacterProjector l j (DworkFamily.labelNat (M + 1) n u) D (P s' (G (CharacterProjector l j (DworkFamily.labelNat (M + 1) n u) D (b i : W)))) =
      P s' (G (CharacterProjector l j (DworkFamily.labelNat (M + 1) n u) D (b i : W))) :=
    fun i => T_eig l j hS i3 hs hss hN (hEE _)
  refine trace_abs _ (SumOverPowers l n u P) (P s' ∘ₗ G) (fun i => (b i : W)) _ hEE i4 hli hsp (fun i => ?_) hEb
  have h3 : P s' (G (CharacterProjector l j (DworkFamily.labelNat (M + 1) n u) D (b i : W))) =
      CharacterProjector l j (DworkFamily.labelNat (M + 1) n u) D (G (b i : W)) := by
    conv_rhs => rw [← hEb i, G_S l hS hN, ← S_P l hS hs', i4 _ (hfix i)]
  rw [LinearMap.comp_apply, h3, apply_basis_eq_sum_latticeMatrix l b hst i, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_smul]
  rfl
end DworkFamily.G
end
end
section
open CategoryTheory Limits AlgebraicGeometry MvPolynomial EtaleCohomologyTheory.CoefficientVectorLinearForm CharactersWithLocalConditions
noncomputable section
namespace DworkFamily.G
attribute [local instance] MvPolynomial.gradedAlgebra

theorem diagonal_aut_trivial_off_middle : T.DiagonalAutTrivialOffMiddle := by
  intro l _ k _ w v M m a X i α j₀ ζ hM hm hmu hau hl hH hζ hc hα r hr
  have hM1 : 1 ≤ M := by omega
  have hFr := (dworkFormJacobianCriterion_holds _ M hM1).2 m a hm
  have hSP : UnitarySimilitudeShimura.SP (M - 1) (i ≫ ProjSpace.π (UnitarySimilitudeShimura.LocalizedIntegers w) M) := hypersurfaceSmoothProjective_holds _ M m _ X i hM1 hm hFr.1 hH (hFr.2 hmu hau)
  have hy := EtaleCohomologyTheory.sp_pullback_snd_spm hSP (UnitarySimilitudeShimura.LocalizedIntegers.toQ w)
  have hW := EtaleCohomologyTheory.weilCoh l
  have : Mono i := by
    have := hH.1
    infer_instance
  let ξ : Fin (M + 1) → UnitarySimilitudeShimura.LocalizedIntegers w := fun k => (Function.update (fun _ => (1 : (UnitarySimilitudeShimura.LocalizedIntegers w)ˣ)) j₀ ζ k : UnitarySimilitudeShimura.LocalizedIntegers w)
  have hS : DiagonalHypersurfaceVanishing.ScalesCoordinates i α ξ := hc
  have h1 : ∀ k, k ≠ j₀ → ξ k = 1 := fun k hk => by simp [ξ, Function.update_of_ne hk]
  have hξ : ∀ k, ξ k ^ m = 1 := fun k => by
    by_cases hk : k = j₀
    · subst hk
      simp only [ξ, Function.update_self]
      rw [← Units.val_pow_eq_pow_val, hζ, Units.val_one]
    · rw [h1 k hk, one_pow]
  have : IsIso α := DiagonalHypersurfaceVanishing.isIso_of hS hα hm hξ
  have : IsIso (UnitarySimilitudeShimura.bcMap (UnitarySimilitudeShimura.LocalizedIntegers.toQ w) α hα) := by
    unfold UnitarySimilitudeShimura.bcMap
    infer_instance
  obtain ⟨g, hg1, hg2, -⟩ := HypersurfaceSmoothness.chart (fermatDiagonalForm M m a) hH j₀
  have hU : IsAffine (UnitarySimilitudeShimura.bc (g.opensRange.ι ≫ i ≫ ProjSpace.π (UnitarySimilitudeShimura.LocalizedIntegers w) M) v.toRes) := by
    have : IsAffine g.opensRange := isAffineOpen_opensRange g
    exact isAffine_of_isAffineHom (pullback.snd (g.opensRange.ι ≫ i ≫ ProjSpace.π (UnitarySimilitudeShimura.LocalizedIntegers w) M) (UnitarySimilitudeShimura.spectrumMap₂ v.toRes))
  have hlow : ∀ r, r < M - 1 → (EtaleCohomologyTheory.W l).pull (UnitarySimilitudeShimura.bcMap (UnitarySimilitudeShimura.LocalizedIntegers.toQ w) α hα) r = LinearMap.id := fun r hr =>
    DiagonalHypersurfaceVanishing.pull_baseChange_eq_id_of_lt_middle_degree hW v (M - 1) hSP hy hl g.opensRange hU α hα (fun x z hz hn => by
      obtain ⟨b, hb⟩ := co_field (z.1 ≫ i)
      have hfix := DiagonalHypersurfaceVanishing.fix hS j₀ h1 z.1 b hb (CommRingCat.ofHom v.toRes) z.2 hα
        (DiagonalHypersurfaceVanishing.co_zero j₀ g hg2 z.1 b hb hn)
      obtain ⟨y, e1, e2⟩ := hz
      refine ⟨y.map α hα, ?_, ?_⟩
      · change _ ≫ y.1 ≫ α = x.1 ≫ α
        rw [← Category.assoc, e1]
      · change _ ≫ y.1 ≫ α = z.1
        rw [← Category.assoc, e2, hfix]) r hr
  have hcc : UnitarySimilitudeShimura.bcMap (UnitarySimilitudeShimura.LocalizedIntegers.toQ w) α hα ≫ pullback.snd (i ≫ ProjSpace.π (UnitarySimilitudeShimura.LocalizedIntegers w) M) (UnitarySimilitudeShimura.spectrumMap₂ (UnitarySimilitudeShimura.LocalizedIntegers.toQ w)) =
      pullback.snd _ _ := by
    unfold UnitarySimilitudeShimura.bcMap
    exact (pullback.lift_snd _ _ _).trans (Category.comp_id _)
  rcases lt_or_gt_of_ne hr with h | h
  · exact hlow r h
  · by_cases h2 : r ≤ 2 * (M - 1)
    · exact DiagonalHypersurfaceVanishing.pull_eq_id_of_dual_degree hW _ _ hcc (M - 1) hy r (2 * (M - 1) - r) (by omega) (hlow _ (by omega))
    · have := (hW.fin _ _ hy).2 r (by omega)
      exact LinearMap.ext fun x => Subsingleton.elim _ _
end DworkFamily.G
end
end
