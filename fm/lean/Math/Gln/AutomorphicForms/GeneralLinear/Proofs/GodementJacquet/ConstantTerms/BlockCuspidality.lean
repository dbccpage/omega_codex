import Gln.AutomorphicForms.GeneralLinear.Proofs.GodementJacquet.ConstantTerms.SatakeSubspace

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory

noncomputable section
namespace GeneralLinearForms.GodementJacquet.ConstantTermTranslateSpan
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.GodementJacquet

section
variable {k : Type} [Field k] [NumberField k] {i l : ℕ}

def ppS : Submodule ℂ (G k (i + l) → ℂ) where
  carrier := {x | (∀ (y : Blk (i + l) i → Ad k) g, x (uni y * g) = x g) ∧ ∀ γ γ' g, x (bl (rat γ) (rat γ') * g) = x g}
  zero_mem' := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩
  add_mem' := fun {x y} hx hy => ⟨fun u g => by simp [hx.1 u g, hy.1 u g], fun γ γ' g => by simp [hx.2 γ γ' g, hy.2 γ γ' g]⟩
  smul_mem' := fun c x hx => ⟨fun u g => by simp [hx.1 u g], fun γ γ' g => by simp [hx.2 γ γ' g]⟩

theorem conj (hb : BlockMatrixIdentities (Ad k) i l) (z : (Ad k)ˣ) (y : Blk (i + l) i → Ad k) :
    ∃ y' : Blk (i + l) i → Ad k, (blockScalarDiagonal i z : G k (i + l)) * uni y = uni y' * blockScalarDiagonal i z := by
  obtain ⟨γ, hγ⟩ := (hb.val (blockScalarDiagonal i z) 1).2.2.2
  have := hγ (Ad k) (RingHom.id _) y
  rw [GeneralLinearGroup.map_id, MonoidHom.id_apply] at this
  rw [hb.diagonalEqBlock z]; exact ⟨_, this⟩

theorem comm (hb : BlockMatrixIdentities (Ad k) i l) (z : (Ad k)ˣ) (a : G k i) (d : G k l) :
    (blockScalarDiagonal i z : G k (i + l)) * bl a d = bl a d * blockScalarDiagonal i z := by
  rw [hb.diagonalEqBlock z, ← hb.mul.2, ← hb.mul.2, GeneralLinearForms.Proofs₂.TwistCentralCharacter.scalarMatrix_comm₃, one_mul, mul_one]

theorem dia_mul_bl (hb : BlockMatrixIdentities (Ad k) i l) (z : (Ad k)ˣ) (a : G k i) (d : G k l) :
    (blockScalarDiagonal i z : G k (i + l)) * bl a d = bl (blockScalarDiagonal i z * a) d := by
  rw [hb.diagonalEqBlock z, ← hb.mul.2, one_mul]

theorem lT_dia_mem_ppS (hb : BlockMatrixIdentities (Ad k) i l) (z : (Ad k)ˣ) {x : G k (i + l) → ℂ} (hx : x ∈ ppS) :
    lT (blockScalarDiagonal i z : G k (i + l)) x ∈ ppS := by
  refine ⟨fun y g => ?_, fun γ γ' g => ?_⟩
  · obtain ⟨y', hy'⟩ := conj hb z y
    simp only [lT_apply]; rw [← mul_assoc, hy', mul_assoc, hx.1]
  · simp only [lT_apply]; rw [← mul_assoc, comm hb, mul_assoc, hx.2]

theorem continuous_bl_left (d : G k l) : Continuous fun a : G k i => (bl a d : G k (i + l)) := by
  rw [Units.continuous_iff]
  refine ⟨?_, ?_⟩
  · show Continuous fun a : G k i => reindex finSumFinEquiv finSumFinEquiv (fromBlocks a.val 0 0 d.val)
    exact (Units.continuous_val.matrix_fromBlocks continuous_const continuous_const continuous_const).matrix_reindex _ _
  · show Continuous fun a : G k i => reindex finSumFinEquiv finSumFinEquiv (fromBlocks a.inv 0 0 d.inv)
    exact (Units.continuous_coe_inv.matrix_fromBlocks continuous_const continuous_const continuous_const).matrix_reindex _ _

variable [AdeleTopologyProperties k]

theorem avg_add {ι : Type} [Fintype ι] (hA : AdelicAverageProperties k ι) {F F' : (ι → Ad k) → ℂ} (hF : Continuous F) (hF' : Continuous F') :
    avg (fun x => F x + F' x) = avg F + avg F' := by
  unfold avg; exact integral_add (hA.int F hF) (hA.int F' hF')

theorem avg_mul {ι : Type} [Fintype ι] (c : ℂ) (F : (ι → Ad k) → ℂ) : avg (fun x => c * F x) = c * avg F := by
  unfold avg; exact integral_const_mul c F

theorem cont_slice {x : G k (i + l) → ℂ} (hx : Continuous x) (d : G k l) (i' : ℕ) (g : G k i) :
    Continuous fun y : Blk i i' → Ad k => x (bl (uni y * g) d) :=
  hx.comp ((continuous_bl_left d).comp (GeneralLinearForms.Proofs₂.SmoothVectorInvariantSpace.cont_uni.mul continuous_const))

def cuS (hA : St_avg) : Submodule ℂ (G k (i + l) → ℂ) where
  carrier := {x | Continuous x ∧ ∀ d : G k l, IsCuspidalFunction₂ fun a : G k i => x (bl a d)}
  zero_mem' := ⟨continuous_const, fun d => ⟨fun _ _ _ => rfl, fun i' _ _ g => by simp [avg]⟩⟩
  add_mem' := fun {x y} hx hy => ⟨hx.1.add hy.1, fun d => ⟨fun γ g hγ => by
      simp only [Pi.add_apply, (hx.2 d).1 γ g hγ, (hy.2 d).1 γ g hγ], fun i' h1 h2 g => by
      simp only [Pi.add_apply]
      rw [avg_add (hA k _) (cont_slice hx.1 d i' g) (cont_slice hy.1 d i' g), (hx.2 d).2 i' h1 h2 g, (hy.2 d).2 i' h1 h2 g,
        add_zero]⟩⟩
  smul_mem' := fun c x hx => ⟨hx.1.const_smul c, fun d => ⟨fun γ g hγ => by
      simp only [Pi.smul_apply, (hx.2 d).1 γ g hγ], fun i' h1 h2 g => by
      simp only [Pi.smul_apply, smul_eq_mul]
      rw [avg_mul, (hx.2 d).2 i' h1 h2 g, mul_zero]⟩⟩

theorem lT_dia_mem_cuS (hA : St_avg) (hb : BlockMatrixIdentities (Ad k) i l) (z : (Ad k)ˣ) {x : G k (i + l) → ℂ} (hx : x ∈ cuS hA) :
    lT (blockScalarDiagonal i z : G k (i + l)) x ∈ cuS hA := by
  refine ⟨hx.1.comp (continuous_const.mul continuous_id), fun d => ⟨fun γ g hγ => ?_, fun i' h1 h2 g => ?_⟩⟩
  · simp only [lT_apply, dia_mul_bl hb]
    rw [← mul_assoc, GeneralLinearForms.Proofs₂.TwistCentralCharacter.scalarMatrix_comm₃, mul_assoc]; exact (hx.2 d).1 γ _ hγ
  · simp only [lT_apply, dia_mul_bl hb]
    have := (hx.2 d).2 i' h1 h2 (blockScalarDiagonal i z * g)
    simp only [← mul_assoc, GeneralLinearForms.Proofs₂.TwistCentralCharacter.scalarMatrix_comm₃ z] at this ⊢
    exact this

end
end GeneralLinearForms.GodementJacquet.ConstantTermTranslateSpan
