import Gln.AnabelianGeometry.ProPGrothendieckConjecture.NumberFieldCase.CoreData
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.PadicLogarithm.IntegersOfSmallNorm
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.KummerCharacters.RayCharacters.ReductionCardinalityBound
import Mathlib.NumberTheory.Multiplicity
import Mathlib.GroupTheory.FiniteAbelian.Duality

noncomputable section
namespace ProPGrothendieck.NumberFieldCase₂
open ProPGrothendieck.MeasureValuedCocycles Module Filter
variable {p : ℕ} [hp : Fact p.Prime]
theorem ex_dvd (r : ℕ) (u : ℤ_[p]) : PadicInt.toZModPow r u = 1 ↔ (p : ℤ_[p]) ^ r ∣ u - 1 := by
  rw [← Ideal.mem_span_singleton, ← PadicInt.ker_toZModPow, RingHom.mem_ker, map_sub, map_one, sub_eq_zero]
theorem unit_reduction_eq_one_iff_dvd (r : ℕ) (u : ℤ_[p]ˣ) : ru p r u = 1 ↔ (p : ℤ_[p]) ^ (r + 1) ∣ u - 1 := Units.ext_iff.trans (ex_dvd _ _)
theorem unit_reduction_mem_unitsReductionKernel_iff (r : ℕ) (u : ℤ_[p]ˣ) : ru p r u ∈ UnitsReductionKernel p r ↔ (p : ℤ_[p]) ^ r ∣ u - 1 := by
  rw [← ex_dvd, ← PadicInt.cast_toZModPow r (r + 1) r.le_succ]
  exact Units.ext_iff
theorem padicInt_unit_eq_one_of_isOfFinOrder (h2 : p ≠ 2) {u : ℤ_[p]ˣ} (o : IsOfFinOrder u) (h : (p : ℤ_[p]) ∣ u - 1) : u = 1 := by
  obtain ⟨n, n0, e⟩ := isOfFinOrder_iff_pow_eq_one.1 o
  obtain ⟨a, m, nm, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd n0.ne' p hp.out.ne_one
  have P := PadicInt.prime_p (p := p)
  have nu : ∀ v : ℤ_[p]ˣ, ¬ (p : ℤ_[p]) ∣ v := fun v d => P.not_isUnit (isUnit_of_dvd_unit d v.isUnit)
  have e1 := emultiplicity_pow_prime_pow_sub_pow_prime_pow P (hp.out.odd_of_ne_two h2) h (nu u) a
  have e2 := emultiplicity_pow_sub_pow_of_prime P (h.trans (sub_dvd_pow_sub_pow _ _ (p ^ a))) (nu (u ^ p ^ a)) (n := m) fun d =>
    nm (PadicInt.norm_natCast_lt_one_iff.1 ((PadicInt.norm_lt_one_iff_dvd _).2 d))
  rw [e1, ← pow_mul, ← Units.val_pow_eq_pow_val, e, one_pow, one_pow, Units.val_one, sub_self, emultiplicity_zero] at e2
  by_contra n
  rw [(FiniteMultiplicity.of_prime_left P (sub_ne_zero.2 (mt Units.val_eq_one.1 n))).emultiplicity_eq_multiplicity] at e2
  exact (ENat.natCast_ne_top _) (by exact_mod_cast e2.symm)
variable (p) in
def ex_in : ℤ_[p]ˣ →* ℂ_[p]ˣ := Units.map ((algebraMap ℚ_[p] ℂ_[p]).comp PadicInt.Coe.ringHom).toMonoidHom
theorem ex_ext {A G : Type} [Group A] [CommGroup G] [Finite G] (f : A →* G) (i : Function.Injective f) (χ : A →* ℂ_[p]ˣ) {d : G} (n : ∀ u, f u ≠ d) : ∃ ψ : G →* ℂ_[p]ˣ, ψ d ≠ 1 ∧ ∀ u, ψ (f u) = χ u := by
  have : NeZero (Monoid.exponent G) := ⟨Monoid.exponent_ne_zero_of_finite⟩
  obtain ⟨ψ, e⟩ := MonoidHom.domRestrict_surjective ℂ_[p] f.range (χ.comp (MonoidHom.ofInjective i).symm.toMonoidHom)
  have h : ∀ u, ψ (f u) = χ u := fun u => (DFunLike.congr_fun e (MonoidHom.ofInjective i u)).trans (by simp)
  obtain ⟨η, a⟩ := not_forall.1 (mt (CommGroup.forall_monoidHom_apply_eq_one_iff ℂ_[p] f.range d).1 fun ⟨u, e⟩ => n u e)
  obtain ⟨a, b⟩ := Classical.not_imp.1 a
  by_cases z : ψ d = 1
  · exact ⟨ψ * η, by simpa [z] using b, fun u => by rw [MonoidHom.mul_apply, h u, a _ ⟨u, rfl⟩, mul_one]⟩
  · exact ⟨ψ, z, h⟩
theorem ex_chr (h2 : p ≠ 2) {r : ℕ} (r0 : r ≠ 0) {d : UnitsModPrimePow p r} (m : d ∈ UnitsReductionKernel p r) (n : d ≠ 1) : ∃ ψ : UnitsModPrimePow p r →* ℂ_[p]ˣ, ψ d ≠ 1 ∧ ∀ u, IsOfFinOrder u → ψ (ru p r u) = ex_in p u := by
  have t : ∀ u : CommGroup.torsion ℤ_[p]ˣ, ru p r u.1 ∈ UnitsReductionKernel p r → u = 1 := fun u e => Subtype.ext (padicInt_unit_eq_one_of_isOfFinOrder h2 u.2 ((dvd_pow_self _ r0).trans ((unit_reduction_mem_unitsReductionKernel_iff r u.1).1 e)))
  obtain ⟨ψ, a, b⟩ := ex_ext ((ru p r).comp (CommGroup.torsion ℤ_[p]ˣ).subtype) ((injective_iff_map_eq_one _).2 fun u e => t u (by
    rw [MonoidHom.comp_apply, Subgroup.subtype_apply] at e
    rw [e]; exact one_mem _)) ((ex_in p).comp (Subgroup.subtype _)) (d := d) fun u e => n (by
      rw [← e, t u (by rwa [← e, MonoidHom.comp_apply, Subgroup.subtype_apply] at m), map_one])
  refine ⟨ψ, a, fun u o => ?_⟩
  simpa only [MonoidHom.comp_apply, Subgroup.subtype_apply] using b ⟨u, o⟩
theorem ex_lc (r : ℕ) : IsLocallyConstant (ru p r) :=
  IsLocallyConstant.desc _ Units.val ((IsLocallyConstant.iff_continuous _).2 ((KummerCharacters₂.E.continuous_toZModPow₂ (r + 1)).comp Units.continuous_val)) Units.val_injective
theorem ex_of (ck : CharacterClosedLeCyclotomicKer) (_ln : AnnihilatorLinearAlgebra) (_hs : HS) (_gm : OpenKernelAndEquivariantMaps) (yi : UnitCharacterStatement) (ks : KummerCharacterStatement) (ds : DescentToFiniteLevel) (_dg : NewPartSubmoduleStatement) : CharacterFamilyRankBound := by
  intro p _ Ω _ _ _ h2 Φ X _ ρ op T st
  have c : Continuous (cy p ℚ Ω) := cyclotomicCharacter.continuous p ℚ Ω
  let U : OpenNormalSubgroup (RatGaloisGroup Ω) := ⟨⟨ρ.ker ⊓ (cr p 0).ker, op.inter (((ex_lc 0).comp_continuous c).isOpen_fiber 1)⟩, inferInstance⟩
  have st' : IsStableUnderSet ρ Φ.D T := fun g _ => st g trivial
  obtain ⟨N, h⟩ := eventually_atTop.1 ((ck p Ω h2).2.2 U.toSubgroup ⊤ Φ.w U.isOpen (isMaximal_and_prime_mem_of_embedding Φ.hw).1 (isMaximal_and_prime_mem_of_embedding Φ.hw).2 (by simp))
  choose d m z o using fun n => h (N + n + 1) (by omega)
  have l := fun n => (z n).le (Subgroup.mem_zpowers _)
  choose ψ a b using fun n => ex_chr h2 (N + n).succ_ne_zero (l n) fun e => (Fact.out : p.Prime).ne_one (by rw [← o n, e, orderOf_one])
  let θ : ℕ → ℤ_[p]ˣ →* ℂ_[p] := fun n => (Units.coeHom _).comp (ex_in p / (ψ n).comp (ru p _))
  have e : ∀ n u, θ n u = ex_in p u / ψ n (ru p _ u) := fun n u => Units.val_div_eq_div_val _ _
  have i : Function.Injective θ := Function.Injective.of_lt_imp_ne fun s n lt q => a n (by
    have k := div_right_injective (Units.ext (DFunLike.congr_fun q (cy p ℚ Ω (d n))))
    refine k.symm.trans ((congrArg (ψ s) ((unit_reduction_eq_one_iff_dvd _ _).2 ((pow_dvd_pow _ (by omega)).trans ((unit_reduction_mem_unitsReductionKernel_iff _ _).1 (l n))))).trans (map_one _)))
  have k := (yi p Ω h2 Φ X ρ op U T T le_rfl st st' 1 (Set.range θ) (finrank ℚ T - fx ρ {Φ.c} T) continuous_const (fun _ => isAlgebraic_one) (Set.infinite_range_of_injective i) (by
    rintro _ ⟨n, rfl⟩
    refine ⟨?_, fun u f => by rw [e, b n u f, div_self (Units.ne_zero _)]; rfl, (ks p Ω h2 Φ X ρ op U T T le_rfl st st' _ (ψ n) _ fun u => ?_).2 ?_ ⟨d n, (m n).1.1, a n⟩⟩
    · exact ((((continuous_algebraMap ℚ_[p] ℂ_[p]).comp continuous_subtype_val).comp (Units.continuous_val (M := ℤ_[p]))).div ((ex_lc _).comp fun x => (ψ n x : ℂ_[p])).continuous
        fun _ => Units.ne_zero _).congr fun u => (e n u).symm
    · rw [e, div_mul_cancel₀ _ (Units.ne_zero _)]; rfl
    · convert b n (-1) (isOfFinOrder_iff_pow_eq_one.2 ⟨2, two_pos, by simp⟩) <;> ext <;> simp [ru, ex_in])).trans (ds p Ω h2 Φ X ρ op U T T le_rfl st st').1
  exact tsub_le_iff_right.1 (by exact_mod_cast k)
end ProPGrothendieck.NumberFieldCase₂
