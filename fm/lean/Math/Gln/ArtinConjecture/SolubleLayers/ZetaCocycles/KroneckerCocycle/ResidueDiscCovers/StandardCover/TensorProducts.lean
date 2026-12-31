import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.FlippedTypes.LubinTateCovers.ProductDisc
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.FlippedTypes.MultilinearForms
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.LocalModel.FractionsProduct
noncomputable section
namespace ArtinSoluble.Z.K.ResidueDiscCover.StandardCover
open Filter Topology Function C.Rec C.Rec.Disc
open scoped C.Rec.Symb
set_option linter.unusedSectionVars false
variable {p : ℕ} [Fact p.Prime] {A d X W : Type} {δ Y V : A → Type} [Fintype A] (ε : d ≃ Σ i, δ i)

def tens₀ (α : ∀ a, M p (δ a)) : M p d := ⟨⟨fun b => ∏ a, α a ((FamProd.poles ε).symm b a), continuous_of_discreteTopology⟩, by
  rw [cocompact_eq_cofinite, tendsto_zero_iff_norm_tendsto_zero]
  simpa [comp_def] using (C.Zeta.Flip.Proj.null_prod fun a => tendsto_zero_iff_norm_tendsto_zero.1 (Symb.null (α a))).comp (FamProd.poles ε).symm.injective.tendsto_cofinite⟩

theorem norm_tens (α : ∀ a, M p (δ a)) : ‖tens₀ ε α‖ ≤ ∏ a, ‖α a‖ :=
  Symb.norm_le.2 fun _ => (norm_prod _ _).trans_le (Finset.prod_le_prod₀ (by simp) fun _ _ => Symb.apply_le _ _)

def tens : ContinuousMultilinearMap ℂ_[p] (fun a => M p (δ a)) (M p d) :=
  let c (b : Pole p d) := (MultilinearMap.mkPiAlgebra ℂ_[p] A ℂ_[p]).compLinearMap fun a => (Symb.ev ((FamProd.poles ε).symm b a)).1
  MultilinearMap.mkContinuous ⟨tens₀ ε, fun α a x y => DFunLike.ext _ _ fun b => (c b).map_update_add α a x y,
    fun α a x y => DFunLike.ext _ _ fun b => (c b).map_update_smul α a x y⟩ 1 fun α => (norm_tens ε α).trans (one_mul _).ge

theorem tens_eq {α : ∀ a, M p (δ a)} {β : M p d} (h : ∀ b, β (FamProd.poles ε b) = ∏ a, α a (b a)) : β = tens ε α :=
  DFunLike.ext _ _ fun b => (congrArg β (Equiv.apply_symm_apply _ b)).symm.trans (h _)

variable [Fintype d] [DecidableEq d] [TopologicalSpace W] {D : Disc p d X} {F F' : d → X → ℂ_[p]} {w : W → X} {Φ : W → ℂ_[p]} {U : X → ℂ_[p]} {α : M p d}

variable (D F w Φ U α) in
def Has : Prop := D.FractionHypotheses F w Φ U 1 ∧ D.frac F w Φ U 1 = α

open Matrix in
theorem Has.scale (h : Has D F w Φ U α) (s : Equiv.Perm d) {r : d → ℂ_[p]} (r0 : ∀ i, r i ≠ 0) (e : ∀ i x, F' i x = (r i)⁻¹ * F (s i) x) (b c : ℂ_[p]) :
    Has D F' w (b • Φ) (c • U) ((s.sign * b * c * ∏ i, r i) • α) := by
  obtain ⟨h, rfl⟩ := h
  have sm (c : ℂ_[p]) {f} (h : f ∈ D.hol) : (fun _ => c) * f ∈ D.hol := mul_mem (const_mem trivial) h
  have z := h.zeros
  have ok : D.FractionHypotheses F' w Φ (c • U) 1 := { h with
    num := sm c h.num
    zeros := ⟨fun i => by rw [funext (e i)]; exact sm _ (z.mem _), by simp [e, z.zero], z.inj, z.cont, z.proper,
      fun ρ hρ U hU t => z.near ρ hρ U hU (s.surjective.forall.2 fun i => by simpa [e, r0] using (t i).const_mul (r i))⟩ }
  refine ⟨{ ok with smooth := h.smooth.comp (b * ·), compact := h.compact.comp_left (g := (b * ·)) (mul_zero b), ne := by simp }, ?_⟩
  rw [ok.frac_smul, show (s.sign * b * c * ∏ i, r i) = b * (s.sign * c * ∏ i, r i) by ring, mul_smul b]
  refine congrArg _ ?_
  rw [← Disc.mul_const (D := D), h.mul_frac (const_mem trivial)]
  obtain rfl : (diagonal (fun i (_ : X) => (r i)⁻¹) * s.permMatrix (X → ℂ_[p])) *ᵥ F = F' := by
    ext; simp [← mulVec_mulVec, mulVec_diagonal, permMatrix_mulVec, e]
  refine FractionHypotheses.frac_congr (fun i j => ?_) { h with num := sm _ h.num } ok ?_
  · rw [diagonal_mul]; refine sm _ ?_
    simp only [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply]; split_ifs <;> simp
  · rw [det_mul, det_permutation, det_diagonal]; convert Submodule.zero_mem _
    have : ∏ i, r i ≠ 0 := by simp [Finset.prod_eq_zero_iff, r0]
    ext x; obtain h | h := Int.units_eq_one_or s.sign <;> simp [h] <;> field_simp <;> ring

theorem dense_tens (z : D.IsZeros F w) {S : ∀ a, Set (M p (δ a))} (dense : ∀ a, Dense (S a))
    (h : ∀ α : ∀ a, M p (δ a), (∀ a, α a ∈ S a) → ∃ (Φ : _) (c : ℂ_[p]), Has D F w Φ 1 (c • tens ε α) ∧ c ≠ 0) :
    Dense {α | ∃ Ψ, IsLocallyConstant Ψ ∧ HasCompactSupport Ψ ∧ α = D.frac F w Ψ 1 1} := by
  have ok {Ψ} a b : D.FractionHypotheses F w Ψ 1 1 := ⟨z, a, b, one_mem _, one_mem _, by simp⟩
  let N : Submodule ℂ_[p] (M p d) :=
    { carrier := {α | ∃ Ψ, IsLocallyConstant Ψ ∧ HasCompactSupport Ψ ∧ α = D.frac F w Ψ 1 1}
      zero_mem' := ⟨0, .const 0, .zero, by simpa using ((ok (Ψ := 0) (.const 0) .zero).frac_smul 0).symm⟩
      add_mem' := by rintro _ _ ⟨_, a, b, rfl⟩ ⟨_, a', b', rfl⟩; exact ⟨_, a.add a', b.add b', ((ok a b).frac_add (ok a' b')).symm⟩
      smul_mem' := by rintro c _ ⟨Ψ, a, b, rfl⟩; exact ⟨c • Ψ, a.comp (c * ·), b.comp_left (g := (c * ·)) (mul_zero c), ((ok a b).frac_smul c).symm⟩ }
  have this (α) : tens ε α ∈ N.topologicalClosure := map_mem_closure (tens ε).coe_continuous (dense_pi .univ (fun a _ => dense a) α) fun α m => by
    obtain ⟨Φ, c, h, c0⟩ := h α fun a => m a trivial
    exact (N.smul_mem_iff c0).1 ⟨Φ, h.1.smooth, h.1.compact, h.2.symm⟩
  refine fun α => N.isClosed_topologicalClosure.mem_of_tendsto (Symb.hasSum_single α) (.of_forall fun s => N.topologicalClosure.sum_mem fun b _ => Submodule.smul_mem _ _ ?_)
  obtain ⟨b, rfl⟩ := (FamProd.poles ε).surjective b
  rw [tens_eq ε (β := .single (FamProd.poles ε b)) (α := fun a => .single (b a)) fun c => by simp only [Symb.single_apply, Finset.prod_boole]; congr 1; simp [funext_iff]]
  exact this _

variable [∀ i, Fintype (δ i)] [∀ i, DecidableEq (δ i)] [∀ i, TopologicalSpace (V i)]
  {E : ∀ i, Disc p (δ i) (Y i)} {f : ∀ i, δ i → Y i → ℂ_[p]} {v : ∀ i, V i → Y i} {Ψ : ∀ i, V i → ℂ_[p]} {u : ∀ i, Y i → ℂ_[p]}

theorem has_tens (h : ∀ a, (E a).FractionHypotheses (f a) (v a) (Ψ a) (u a) 1) (φ : X → ∀ a, Y a) (T : ∀ x, (FamProd.disc E ε).T (φ x) = D.T x)
    (s : W ≃ₜ ∀ a, V a) (hs : ∀ x a, φ (w x) a = v a (s x a)) (o : d ≃ Σ i, δ i) {r : ∀ a, δ a → ℂ_[p]} (r0 : ∀ a i, r a i ≠ 0)
    (e : ∀ i x, F i x = (r _ (o i).2)⁻¹ * f _ (o i).2 (φ x _)) {b c} (e1 : ∀ x, Φ x = b * ∏ a, Ψ a (s x a)) (e2 : ∀ x, U x = c * ∏ a, u a (φ x a)) :
    Has D F w Φ U ((Equiv.Perm.sign (o.trans ε.symm) * b * c * ∏ a, ∏ i, r a i) • tens ε fun a => (E a).frac (f a) (v a) (Ψ a) (u a) 1) := by
  have ok := FamProd.ok ε h
  rw [← tens_eq ε (FamProd.frac_apply ε h), funext e1, funext e2, ← Fintype.prod_sigma', ← o.prod_comp]
  simp only [Pi.one_apply, Finset.prod_const_one] at ok ⊢
  have m : D.IsMor (FamProd.disc E ε) ⊤ φ := fun i a => by simpa only [T] using T_mem i a
  have hs : φ ∘ w = (fun c a => v a (c a)) ∘ s := funext₂ hs
  have z := ok.zeros.comp s
  rw [← hs] at z
  have ok' : D.FractionHypotheses (fun i x => f _ (ε i).2 (φ x _)) w (fun x => ∏ a, Ψ a (s x a)) (fun x => ∏ a, u a (φ x a)) 1 :=
    ⟨⟨fun i => m.comp_mem (z.mem i), z.zero, z.inj.of_comp, by simpa only [comp_apply, T] using z.cont, by simpa only [rad, comp_apply, T] using z.proper,
      fun ρ hρ U hU t => by simpa [T, comp_def] using z.near ρ hρ (U.map φ) (by simpa [rad, T] using hU) t⟩,
      ok.smooth.comp_continuous s.continuous, ok.compact.comp_homeomorph s, m.comp_mem ok.num, one_mem _, by simp⟩
  exact Has.scale ⟨ok', ok'.frac_eq (FProd.isFrac_rename (e := .refl d) (fun x => congrFun (T x)) hs ok.isFrac)⟩ _ (fun _ => r0 _ _)
    (fun i x => (e i x).trans (congrArg (fun t : Σ i, δ i => _ * f t.1 t.2 (φ x _)) (ε.apply_symm_apply (o i)).symm)) b c

end ArtinSoluble.Z.K.ResidueDiscCover.StandardCover
