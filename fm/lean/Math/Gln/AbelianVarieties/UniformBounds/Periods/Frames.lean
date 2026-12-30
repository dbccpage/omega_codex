import Gln.AbelianVarieties.UniformBounds.VarietiesToLattices
import Gln.AbelianVarieties.EffectiveTheta.Forms.PeriodFrames

set_option autoImplicit false
noncomputable section
namespace AbelianUniformBounds.P.PeriodFrameExistence
open Matrix ThetaBound AbelianVarietyPoints

variable {K : Fld} {A : AbVar K} {e : Qb →+* ℂ} {g : ℕ} (F : PeriodFrame A e g)

theorem eqv (N : ℕ+) (m m' : Rank g → ℤ) : F.torsion (fun i => m i / N) = F.torsion (fun i => m' i / N) ↔
    (fun i => (m i : ZMod N)) = fun i => (m' i : ZMod N) := by
  have := F.smul_torsion 1 N m m'
  rwa [one_smul, map_one, Matrix.map_one _ rfl rfl, one_mulVec] at this

def tau (N : ℕ+) : (Rank g → ZMod N) →+ AbelianVarietyPoints.Geo A := .mk' (fun p => F.torsion fun i => ((p i).cast : ℤ) / N) fun a b =>
  ((eqv F N _ fun i => (a i).cast + (b i).cast).2 (funext fun i => by simp)).trans
    ((congrArg F.torsion (funext fun i => by rw [Int.cast_add, add_div]; rfl)).trans (F.torsion.map_add _ _))

theorem tau_cast (N : ℕ+) (m : Rank g → ℤ) : tau F N (fun i => m i) = F.torsion fun i => m i / N :=
  (eqv F N _ m).2 (funext fun i => by simp)

theorem tau_inj (N : ℕ+) : Function.Injective (tau F N) := fun a b h => by simpa using (eqv F N _ _).1 h

theorem tau_law (s : AbelianVarietyPoints.Gal K) (N : ℕ+) (p : Rank g → ZMod N) : s • tau F N p = tau F N ((F.law s).map (· N) *ᵥ p) :=
  (F.smul_torsion s N _ _).2 (by simp)

theorem tau_onto (N : ℕ+) (R : AbelianVarietyPoints.Geo A) (o : (N : ℕ) • R = 0) : ∃ p, tau F N p = R := by
  have inj : Function.Injective (AdditivePoints₂.map A (i := algebraMap K Qb) e rfl) := ThetaGeometricPoints.ptMap_injective (ThetaUniformization.UniformizationLemmas.cv A) e rfl
  obtain ⟨z, hz⟩ := F.isExp.surj (AdditivePoints₂.map A e rfl R)
  obtain ⟨m, q⟩ := (F.kernel ((N : ℕ) • z)).1 (by rw [map_nsmul, hz, ← map_nsmul, o, map_zero])
  refine ⟨fun i => m i, inj ?_⟩
  rw [tau_cast, F.map_torsion, ← hz]
  refine congrArg F.exp (nsmul_right_injective N.ne_zero ?_)
  beta_reduce
  rw [q, ← mulVec_smul]
  exact congrArg _ (funext fun i => by simp [mul_div_cancel₀])

theorem coh (s : AbelianVarietyPoints.Gal K) (i j : Rank g) : F.law s i j ∈ ProfiniteIntegerRing := by
  simp only [ProfiniteIntegerRing, Subring.mem_iInf]
  rintro N N' ⟨c, h⟩
  have c0 : (c : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (right_ne_zero_of_mul (h ▸ N'.ne_zero))
  have d : ∀ m : Rank g → ℤ, F.torsion (fun i => m i / N) = c • F.torsion fun i => m i / N' := fun m => by
    rw [← map_nsmul]
    exact congrArg _ (funext fun i => by rw [Pi.smul_apply, nsmul_eq_mul, h, Nat.cast_mul]; field_simp)
  have u : ∀ n : ℕ+, (fun i => ((Pi.single j 1 : Rank g → ℤ) i : ZMod n)) = Pi.single j 1 := fun n => funext fun i => by
    simp [Pi.single_apply]
  have a := (F.smul_torsion s N' (Pi.single j 1) fun i => (F.law s i j N').cast).2 (by rw [u, mulVec_single_one]; exact funext fun i => by simp)
  have b := (F.smul_torsion s N (Pi.single j 1) fun i => (F.law s i j N').cast).1 (by rw [d, d, smul_comm, a])
  rw [u, mulVec_single_one] at b
  exact ((congrFun b i).trans (ZMod.intCast_cast _)).symm

end AbelianUniformBounds.P.PeriodFrameExistence

open AbelianUniformBounds.P.PeriodFrameExistence CategoryTheory MonObj Multiplicative in
theorem AbelianUniformBounds.P.frm (_ : AbelianUniformBounds.CoherentResidueProperties) : AbelianUniformBounds.TorsionFrameExistence := by
  intro K _ A _ e
  obtain ⟨F⟩ := ((ThetaBound.periodFrames K).2 (av A) e).1
  let h : Multiplicative (AbelianVarietyPoints.Geo (av A)) →* Geo A := .mk' (fun P => P.toAdd.hom) fun _ _ => rfl
  have hi : Function.Injective h := fun _ _ p => p
  let r : Gal K → Matrix (SiegelZilberPink.SymplecticIndex A.dimension) (SiegelZilberPink.SymplecticIndex A.dimension) ProfiniteIntegerRing := fun s => .of fun i j => ⟨F.law (gal s) i j, coh F _ i j⟩
  have ri := Matrix.map_injective (m := SiegelZilberPink.SymplecticIndex A.dimension) (n := SiegelZilberPink.SymplecticIndex A.dimension) (f := ProfiniteIntegerRing.subtype) Subtype.val_injective
  refine ⟨⟨⟨F.complex, ⟨⟨r, ri (F.law.map_one.trans (Matrix.map_one _ rfl rfl).symm)⟩, fun s t =>
    ri ((F.law.map_mul (gal s) (gal t)).trans (Matrix.map_mul (f := ProfiniteIntegerRing.subtype) (L := r s) (M := r t)).symm)⟩⟩,
    fun n => h.comp (AddMonoidHom.toMultiplicative (tau F n)), fun n => ⟨hi.comp (tau_inj F n), fun P => ⟨?_, fun o => ?_⟩⟩,
    fun s n p => .trans (Over.OverMorphism.ext rfl) (congrArg AbelianVarietyPoints.AdditivePoints₂.hom (tau_law F (gal s) n p))⟩,
    F, rfl, fun _ => rfl, fun n m => congrArg AbelianVarietyPoints.AdditivePoints₂.hom (tau_cast F n m)⟩
  · rintro ⟨p, rfl⟩
    rw [← map_pow, show p ^ (n : ℕ) = 1 from funext fun i => show (n : ℕ) • p.toAdd i = 0 by simp, map_one]
  · obtain ⟨p, q⟩ := tau_onto F n (Additive.ofMul P) (hi ((h.map_pow (ofAdd (Additive.ofMul P)) n).trans (o.trans h.map_one.symm)))
    exact ⟨ofAdd p, congrArg AbelianVarietyPoints.AdditivePoints₂.hom q⟩
