import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SurfaceQuotient.IntegralClasses.LevelStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SurfaceQuotient.IntegralClasses.CrossedHoms
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SurfaceQuotient.RelatorObstruction.ExtensionCriterion
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SecondMomentCircles.LatticeCellBound.UniformLevel

namespace AbsoluteGrothendieck.SurfaceGroupFreeCover
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.UniformWeights
noncomputable section
variable (p : ℕ) [Fact p.Prime]

section
variable {Φ : Type} [Group Φ]

def lm_M (V : Subgroup Φ) (n : ℕ) : Type := Φ ⧸ V → ZMod (p ^ n)

instance lm_M_add (V : Subgroup Φ) (n : ℕ) : AddCommGroup (lm_M p V n) :=
  inferInstanceAs (AddCommGroup (Φ ⧸ V → ZMod (p ^ n)))

instance lm_M_act (V : Subgroup Φ) (n : ℕ) : DistribMulAction Φ (lm_M p V n) where
  smul y f := fun t : Φ ⧸ V => f (y⁻¹ • t)
  one_smul f := by
    funext t
    show f ((1 : Φ)⁻¹ • t) = f t
    rw [inv_one, one_smul]
  mul_smul y z f := by
    funext t
    show f ((y * z)⁻¹ • t) = f (z⁻¹ • y⁻¹ • t)
    rw [mul_inv_rev, mul_smul]
  smul_zero _ := rfl
  smul_add _ _ _ := rfl

theorem lm_M_smul {V : Subgroup Φ} {n : ℕ} (y q : Φ) (f : lm_M p V n) :
    (y • f) (q : Φ ⧸ V) = f ((y⁻¹ * q : Φ) : Φ ⧸ V) := rfl

theorem lm_M_ext {V : Subgroup Φ} {n : ℕ} {f f' : lm_M p V n} (h : ∀ q : Φ, f (q : Φ ⧸ V) = f' (q : Φ ⧸ V)) :
    f = f' := by
  funext t
  induction t using QuotientGroup.induction_on with
  | H q => exact h q

theorem lm_M_fin (V : Subgroup Φ) (n : ℕ) [Finite (Φ ⧸ V)] : Finite (lm_M p V n) := by
  have : NeZero (p ^ n) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  exact inferInstanceAs (Finite (Φ ⧸ V → ZMod (p ^ n)))

theorem lm_M_kill (V : Subgroup Φ) (n : ℕ) (f : lm_M p V n) : p ^ n • f = 0 := by
  funext t
  show p ^ n • f t = 0
  rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]

theorem lm_M_triv (V : Subgroup Φ) [hV : V.Normal] (n : ℕ) (v : Φ) (hv : v ∈ V) (f : lm_M p V n) : v • f = f := by
  refine lm_M_ext p fun q => ?_
  rw [lm_M_smul]
  congr 1
  refine QuotientGroup.eq.2 ?_
  simpa [mul_assoc] using hV.conj_mem v hv q⁻¹

theorem lm_M_open [TopologicalSpace Φ] [IsTopologicalGroup Φ] (V : Subgroup Φ) [V.Normal]
    (hV : IsOpen (V : Set Φ)) (n : ℕ) : IsOpen {y : Φ | ∀ a : lm_M p V n, y • a = a} :=
  Subgroup.isOpen_mono (H₁ := V) (H₂ := actionKernel Φ (lm_M p V n)) (fun v hv a => lm_M_triv p V n v hv a) hV

def lm_red (V : Subgroup Φ) (n : ℕ) (f : Φ → ℤ_[p]) : lm_M p V n :=
  fun t : Φ ⧸ V => PadicInt.toZModPow n (f t.out)

theorem lm_red_mk {V : Subgroup Φ} (n : ℕ) {f : Φ → ℤ_[p]} (hf : ∀ q : Φ, ∀ v ∈ V, f (q * v) = f q) (q : Φ) :
    lm_red p V n f (q : Φ ⧸ V) = PadicInt.toZModPow n (f q) := by
  obtain ⟨w, hw⟩ := QuotientGroup.mk_out_eq_mul V q
  unfold lm_red
  rw [hw, hf q w w.2]

variable [TopologicalSpace Φ] [IsTopologicalGroup Φ] [CompactSpace Φ]

theorem lm_gen (hP : ProP p Φ) {g d : ℕ} (x : ProPSurfaceGroupDuality.Gen g 0 → Φ) (e : Fin d ≃ ProPSurfaceGroupDuality.Gen g 0)
    (hF : FreeSys p ⊤ d fun i => ⟨x (e i), Subgroup.mem_top _⟩) (V : Subgroup Φ) [V.Normal]
    (hV : IsOpen (V : Set Φ)) (n : ℕ) (y : Φ) (m : lm_M p V n) :
    ∃ ψ : Φ → lm_M p V n, IsLocallyConstant ψ ∧ (∀ y z : Φ, ψ (y * z) = ψ y + y • ψ z) ∧
      ψ (ProPSurfaceGroupDuality.surfaceRelator₄ x) = y • m - m := by
  classical
  have : Finite (Φ ⧸ V) := Subgroup.quotient_finite_of_isOpen V hV
  have := lm_M_fin p V n
  let I : AddSubgroup (lm_M p V n) :=
    { carrier := {a | ∃ ψ : Φ → lm_M p V n, IsLocallyConstant ψ ∧ (∀ y z : Φ, ψ (y * z) = ψ y + y • ψ z) ∧
        ψ (ProPSurfaceGroupDuality.surfaceRelator₄ x) = a}
      zero_mem' := ⟨fun _ => 0, IsLocallyConstant.const _, fun _ _ => by simp, rfl⟩
      add_mem' := by
        rintro _ _ ⟨ψ, h1, h2, rfl⟩ ⟨ψ', h1', h2', rfl⟩
        exact ⟨fun y => ψ y + ψ' y, h1.comp₂ h1' (· + ·), fun y z => by simp only [h2, h2', smul_add]; abel, rfl⟩
      neg_mem' := by
        rintro _ ⟨ψ, h1, h2, rfl⟩
        exact ⟨fun y => -ψ y, h1.comp (fun a => -a), fun y z => by simp only [h2, smul_neg]; abel, rfl⟩ }
  have h1 := d2_aug (QuotientAddGroup.mk' I) x fun j a => by
    obtain ⟨c, c1, c2, c3⟩ := exists_crossedHom_of_free p hP hF ⟨n, lm_M_kill p V n⟩ (lm_M_open p V hV n)
      (fun i => if e i = j then a else 0)
    refine ⟨c, c2, ?_, fun i hi => ?_, (QuotientAddGroup.eq_zero_iff _).2 ⟨c, c1, c2, rfl⟩⟩
    · simpa using c3 (e.symm j)
    · simpa [hi] using c3 (e.symm i)
  have h2 := d2_top p hP hF V (d2_fix Φ (QuotientAddGroup.mk' I)) hV
    (fun v hv a => by rw [lm_M_triv p V n v hv]) (fun i => h1 (e i))
  have h3 : y ∈ d2_fix Φ (QuotientAddGroup.mk' I) := h2 ▸ Subgroup.mem_top y
  have h4 : QuotientAddGroup.mk' I (y • m - m) = 0 := by rw [map_sub, h3 m, sub_self]
  exact (QuotientAddGroup.eq_zero_iff _).1 h4
end

end
end AbsoluteGrothendieck.SurfaceGroupFreeCover
