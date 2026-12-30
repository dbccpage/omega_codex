import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.LocalLanglandsComparison.Steps

open Matrix PiTensorProduct
open scoped TensorProduct

noncomputable section
namespace GeneralLinearForms.LocalLanglandsComparisonSteps
open GeneralLinearForms.LocalBijection
namespace Embeds

theorem two (s : Fin 2 → Type) [∀ i, AddCommGroup (s i)] [∀ i, Module ℂ (s i)] : ∃ j : s 0 ⊗[ℂ] s 1 →ₗ[ℂ] ⨂[ℂ] i, s i, Function.Injective j ∧
    ∀ (f : ∀ i, Module.End ℂ (s i)) z, j (TensorProduct.map (f 0) (f 1) z) = map f (j z) := by
  let c : s 0 → s 1 → ∀ i, s i := fun a b => Fin.cons a (Fin.cons b finZeroElim)
  let j : s 0 ⊗[ℂ] s 1 →ₗ[ℂ] ⨂[ℂ] i, s i := TensorProduct.lift (LinearMap.mk₂ ℂ (fun a b => tprod ℂ (c a b))
    (fun _ _ _ => MultilinearMap.cons_add ..) (fun _ _ _ => MultilinearMap.cons_smul ..)
    (fun a _ _ => ((PiTensorProduct.tprod ℂ).curryLeft a).cons_add ..) (fun _ a _ => ((PiTensorProduct.tprod ℂ).curryLeft a).cons_smul ..))
  let k : (⨂[ℂ] i, s i) →ₗ[ℂ] s 0 ⊗[ℂ] s 1 := lift (MultilinearMap.mk' (fun y => y 0 ⊗ₜ y 1)
    (fun y => Fin.forall_fin_two.2 (by simp [TensorProduct.add_tmul, TensorProduct.tmul_add]))
    (fun y => Fin.forall_fin_two.2 (by simp [TensorProduct.smul_tmul'])))
  have e : k ∘ₗ j = .id := TensorProduct.ext' fun a b => lift.tprod (c a b)
  refine ⟨j, Function.LeftInverse.injective (g := k) (LinearMap.congr_fun e), fun f => LinearMap.congr_fun (f := j ∘ₗ TensorProduct.map (f 0) (f 1)) (g := map f ∘ₗ j)
    (TensorProduct.ext' fun a b => ?_)⟩
  exact (congrArg (PiTensorProduct.tprod ℂ) (funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩) : c (f 0 a) (f 1 b) = fun i => f i (c a b i))).trans (map_tprod f _).symm

variable {m m' : ℕ} (h : 0 < m) (h' : 0 < m')
abbrev blocks : SymplecticTransfer.Blocks (m + m') := ⟨2, fun a => if a.val < m then 0 else 1,
  fun a b e => by have : a.val ≤ b.val := e; dsimp only; split_ifs <;> omega,
  Fin.forall_fin_two.2 ⟨⟨⟨0, by omega⟩, by simp [h]⟩, ⟨⟨m, by omega⟩, by simp⟩⟩⟩
def fst : (blocks h h').B (0 : Fin 2) ≃ Fin m where
  toFun a := ⟨a.1, by simpa using a.2⟩
  invFun a := ⟨a.castAdd m', by simp⟩
def snd : (blocks h h').B (1 : Fin 2) ≃ Fin m' where
  toFun a := ⟨a.1 - m, by have := a.1.2; have : m ≤ a.1.val := by simpa using a.2
                          omega⟩
  invFun a := ⟨a.natAdd m, by simp⟩
  left_inv a := by
    have : m ≤ a.1.val := by simpa using a.2
    ext; simp [this]
  right_inv a := by ext; simp
theorem rho : (blocks h h').rho (0 : Fin 2) = (m' / 2 : ℝ) ∧ (blocks h h').rho (1 : Fin 2) = (-(m / 2) : ℝ) := by
  simp only [SymplecticTransfer.Blocks.rho, Finset.card_filter, Fin.sum_univ_add]
  simp [neg_div]
theorem root {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : (√(a ^ m' / b ^ m) : ℝ) = (a : ℂ) ^ ((m' / 2 : ℝ) : ℂ) * (b : ℂ) ^ ((-(m / 2) : ℝ) : ℂ) := by
  rw [← Complex.ofReal_cpow ha, ← Complex.ofReal_cpow hb, ← Complex.ofReal_mul, Real.sqrt_eq_rpow, Real.div_rpow (by positivity) (by positivity),
    ← Real.rpow_natCast_mul ha, ← Real.rpow_natCast_mul hb, Real.rpow_neg hb, mul_one_div, mul_one_div, div_eq_mul_inv]

end Embeds
open Embeds AutomorphicRepresentationsGL.Lc

theorem s_embeds : St_embeds := by
  rintro G x r P _ m m' rfl π τ τ' ⟨ℓ, l0, hl⟩
  have g : ∀ {n} (π : Irr x.v n), (underlyingRep π).Good := fun π => ((G x _).2 π π).1
  let σ : ∀ i : Fin 2, AutomorphicComparison.Rp (AutomorphicComparison.GLv ((blocks τ.pos τ'.pos).B i) x.v) :=
    Fin.cons (AutomorphicRepresentationsGL.reidx (fst _ _) (underlyingRep τ)) (Fin.cons (AutomorphicRepresentationsGL.reidx (snd _ _) (underlyingRep τ')) finZeroElim)
  obtain ⟨j, ji, hj⟩ := two fun i => (σ i).Y
  refine ⟨_, underlyingRep π, blocks τ.pos τ'.pos, σ, g π, rfl, ⟨Fin.forall_fin_two.2 ⟨good_reidx _ (g τ), good_reidx _ (g τ')⟩, ?_⟩,
    (emb_fr (g π)).2 ⟨j ∘ₗ ℓ, fun e => l0 (LinearMap.ext fun y => ji ((LinearMap.congr_fun e y).trans (map_zero j).symm)), fun l p y e => ?_⟩⟩
  · rw [← P.rx (fst τ.pos τ'.pos) (g τ), ← P.rx (snd τ.pos τ'.pos) (g τ')]; rfl
  have b : Blocks rfl p (rx (fst _ _) (l (0 : Fin 2))) (rx (snd _ _) (l (1 : Fin 2))) := ⟨fun a b => p.val (a.castAdd _) (b.natAdd _), by
    ext (a | a) (b | b) : 1
    exacts [e.2 _ ((fst _ _).symm a) ((fst _ _).symm b), rfl, e.1 (a.natAdd _) (b.castAdd _) (by simp), e.2 _ ((snd _ _).symm a) ((snd _ _).symm b)]⟩
  refine (congrArg j (hl p _ _ y b)).trans ((j.map_smul _ _).trans (congrArg₂ (· • ·) ?_ (hj (fun i => (σ i).π (l i)) (ℓ y))))
  rw [root (norm_nonneg _) (norm_nonneg _), det_reindexGL₂, det_reindexGL₂, ← (rho τ.pos τ'.pos).1, ← (rho τ.pos τ'.pos).2]
  simp only [Pi.zero_apply, zero_add]
  rw [Fin.prod_univ_two]

end GeneralLinearForms.LocalLanglandsComparisonSteps
