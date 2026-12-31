import Gln.GaussianModel.Arakelov.ThetaMultipliers.Vanishing.TateBundles
import Gln.GaussianModel.Varieties.Heart.Toric.Free

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Arakelov.Theta.Core
open GaussianVarieties GaussianVarieties.Jets MulOpposite Finset Arakelov.Theta.Core.Right Both
open GaussianVarieties.Heart (Toric toric)

variable {R M I : Type} [Ring R] [Algebra Qbar R] [AddCommGroup M] {r : ℕ} {a b g : ℤ}

theorem reg_of_exact {Λ σ : Type} [Ring Λ] [Module Λ M] [Fintype σ] [LinearOrder σ] {P : Axial σ Λ M} (h : ∀ g ≥ b, Heart.Exact P g) : Reg P (b + 1) := fun g l z m e => by
  simp only [pow_one] at e ⊢
  choose y p q using fun n : ℕ => h (g + n - 1) (by omega) (x := fun U => if #U + 1 = n + 1 then z U else 0)
    ⟨fun U _ => ite_mem.2 ⟨fun _ => (congrArg P.deg (by omega)).le (m U), fun _ => zero_mem _⟩, funext fun U => (kos_cut (· = n + 1) z U).trans (by simp [e])⟩
  refine ⟨fun U => y (#U + 1) U, fun U => (congrArg P.deg (by omega)).le (p (#U + 1) U trivial), funext fun U => .trans ?_ (congr($(q #U) U).trans (ite_eq_left rfl))⟩
  simp +contextual only [kos_apply, card_erase_add_one]

theorem reg_line : Reg (line R r b).axial (b + 1) := fun g l z m e => by
  have this (v) : kos ((line R r b).axial.axis · ^ 1) v = kos ((Heart.freeRankOneAxial R r).axis · ^ 1) v := by ext; simp only [kos_apply, pow_one]; rfl
  have d (U : Finset (Fin (r + 1))) : g + #U * (1 : ℕ) - b = g - b + #U * (1 : ℕ) := by ring
  obtain ⟨y, p, q⟩ := reg_of_exact (b := 0) (fun _ _ => Heart.exact_line (R := R) (by omega)) (g - b) (by omega) z (fun U => d U ▸ m U) (this z ▸ e)
  exact ⟨y, fun U => show _ ∈ (toric R r).deg _ from d U ▸ p U, this y ▸ q⟩

structure Sliced (N : Both (toric R r) M) where
  slice : Module.Dual Qbar R → M →+ M
  mem (φ) : ∀ {g v}, v ∈ N.deg g → slice φ v ∈ N.deg g
  central (φ f v) : N.act (op f) (slice φ v) = N.left f (slice φ v)
  left (φ ψ f v) : slice φ (N.left f (slice ψ v)) = N.left ((Algebra.linearMap _ R ∘ₗ φ).rTensor _ f) (slice ψ v)
  sum (v) : v ∈ AddSubgroup.closure {w | ∃ (t : R) (φ : _), N.left (t ⊗ₜ 1) (slice φ v) = w}

theorem eventually_sum (t : R) : letI B := Module.Free.chooseBasis Qbar R
    ∀ᶠ s in Filter.atTop, ∑ i ∈ s, B i * algebraMap _ R (B.coord i t) = t :=
  (total ((Module.Free.chooseBasis Qbar R).repr t)).mono fun s e => by
    simpa [← Algebra.commutes, ← Algebra.smul_def] using congr((Module.Free.chooseBasis Qbar R).repr.symm $e)

def slicedLineSum : Sliced ((line R r b).sum I) where
  slice φ := Finsupp.mapRange.addMonoidHom ((Algebra.linearMap _ R ∘ₗ φ).rTensor _).toAddMonoidHom
  mem φ g v h := (mem_sum _).2 fun i => by
    obtain ⟨w, e⟩ := (mem_sum _).1 h i
    refine ⟨(Algebra.linearMap _ R ∘ₗ φ).rTensor _ w, .trans ?_ (congrArg ((Algebra.linearMap _ R ∘ₗ φ).rTensor _) e)⟩
    clear e; induction w using TensorProduct.inductionOn <;> simp_all
  central φ f v := Finsupp.ext fun i => show Commute ((Algebra.linearMap _ R ∘ₗ φ).rTensor _ (v i)) f by
    induction v i using TensorProduct.inductionOn with
    | add _ _ p q => rw [map_add]; exact p.add_left q
    | tmul => exact f.inductionOn (motive := (Commute _ ·)) (fun _ _ => .tmul (Algebra.commutes ..) (.all ..)) fun _ _ => .add_right
  left φ ψ f v := Finsupp.ext fun i => show (Algebra.linearMap _ R ∘ₗ φ).rTensor _ (f * (Algebra.linearMap _ R ∘ₗ ψ).rTensor _ (v i)) =
      (Algebra.linearMap _ R ∘ₗ φ).rTensor _ f * (Algebra.linearMap _ R ∘ₗ ψ).rTensor _ (v i) by
    induction v i using TensorProduct.inductionOn with
    | add => simp only [mul_add, map_add, *]
    | tmul => induction f using TensorProduct.inductionOn with
      | add => simp only [add_mul, map_add, *]
      | tmul t => simp [← Algebra.commutes _ t, ← Algebra.smul_def _ t, ← map_mul, mul_comm (ψ _), Algebra.smul_def _ (algebraMap _ R _)]
  sum v := by
    let B := Module.Free.chooseBasis Qbar R
    have this (f : Toric R r) : ∀ᶠ s in Filter.atTop, ∑ i ∈ s, B i ⊗ₜ 1 * (Algebra.linearMap _ R ∘ₗ B.coord i).rTensor _ f = f := by
      induction f using TensorProduct.inductionOn with
      | add _ _ p q => exact (p.and q).mono (by simp +contextual [mul_add, sum_add_distrib])
      | tmul t p => exact (eventually_sum t).mono fun s e => by simpa [TensorProduct.sum_tmul] using congr($e ⊗ₜ[Qbar] p)
    obtain ⟨s, e⟩ := (v.support.eventually_all.2 fun i _ => this (v i)).exists
    refine Set.mem_of_eq_of_mem (Finsupp.ext fun i => ?_) (AddSubgroup.sum_mem _ (t := s) fun i _ => AddSubgroup.subset_closure ⟨B i, B.coord i, rfl⟩)
    rw [Finsupp.finsetSum_apply]
    by_cases h : v i = 0
    exacts [by simp [Both.sum, h], (e i (by simpa)).symm]

variable {N : Both (toric R r) M}

theorem Sliced.exists_cover (S : Sliced N) (h : Reg N.axial a) (l : a + r ≤ b) : ∃ (I : Type) (p : _) (k : ((line R r b).sum I).Hom N p),
    (∀ g ≥ b, N.deg g ≤ (((line R r b).sum I).deg g).map p) ∧ Nonempty (Sliced k.ker) := by
  let I := Module.Dual Qbar R × N.deg b
  let F := (line R r b).sum I
  let p : (I →₀ Toric R r) →+ M := Finsupp.liftAddHom fun i => .mk' (N.left · (S.slice i.1 i.2)) (by simp)
  have e (i f) : p (.single i f) = N.left f (S.slice i.1 i.2) := Finsupp.liftAddHom_apply_single ..
  have k : F.Hom N p.toIntLinearMap := by
    refine ⟨⟨fun m => sum_mem fun i _ => N.left_mem ((mem_sum _).1 m i) (S.mem _ i.2.2), fun t v => ?_⟩, fun t v => ?_⟩ <;>
      induction v using Finsupp.induction_linear
    any_goals simp only [map_zero, map_add, *]; done
    · rename_i i f
      refine (congrArg p (((line R r b).hom_single i).comm t f).symm).trans ((e i (f * t.unop)).trans ?_)
      simp [e, ← N.comm, ← S.central _ t.unop]
    · rename_i i f
      exact (congrArg p (((line R r b).hom_single i).left t f).symm).trans ((e i (t * f)).trans (by simp [e]))
  refine ⟨I, _, k, Int.leInduction (fun v m => ?a) fun g _ ih v n => ?b, ⟨(slicedLineSum (b := b)).slice, fun φ _ v m => ⟨slicedLineSum.mem φ m.1, ?c⟩,
    slicedLineSum.central, slicedLineSum.left, slicedLineSum.sum⟩⟩
  case a =>
    refine (AddSubgroup.closure_le ((F.deg b).map p.toIntLinearMap).toAddSubgroup).2 ?_ (S.sum v)
    rintro _ ⟨t, φ, rfl⟩
    exact ⟨_, ((line R r b).hom_single ((φ, ⟨v, m⟩) : I)).mem (v := t ⊗ₜ 1) (Submodule.tmul_mem_baseChange_of_mem _ (by simpa using MvPolynomial.isWeightedHomogeneous_one ..)), e (φ, ⟨v, m⟩) _⟩
  case b =>
    obtain ⟨y, m, rfl⟩ := h.generate n one_pos (by simp; omega)
    refine sum_mem fun j _ => ?_
    obtain ⟨w, u, v⟩ := ih (by simpa using m j)
    exact ⟨_, F.axial.axis_mem j u, by rw [pow_one, ← v]; exact k.comm ..⟩
  · refine Eq.trans ?_ ((congrArg (S.slice φ) (show p v = 0 from m.2)).trans (map_zero _))
    clear m
    induction v using Finsupp.induction_linear with
    | zero => simp
    | add _ _ u v => simp only [map_add, u, v]
    | single i f => simp [slicedLineSum, e, S.left]

theorem Sliced.fine (Θ : Linear R r) {c k} {T : Ray (toric R r) c} (h : ((line R r 0).dual Θ.L 0).Fine k a T) (high : Θ.bound ≤ a)
    (S : Sliced N) (reg : Reg N.axial b) : (N.dual Θ.L 0).Fine k (a + b + (r + 1) * (r + 1)) T := by
  suffices ∀ (j : ℕ) (M : Type) [AddCommGroup M] (N : Both (toric R r) M) b q, Sliced N → Reg N.axial b → k ≤ q → r + 1 ≤ q + j →
    (N.dual Θ.L 0).Fine q (a + b + j * (r + 1)) T from this (r + 1) M N b k S reg le_rfl (by omega)
  unfold Linear.bound at high; push_cast at high
  intro j
  induction j with
  | zero => exact fun M _ N b q _ reg _ l => fine_of_reg T ((reg_dual Θ.resolves reg (r + 2) 0 (by simp)).mono (by simp; nlinarith)) (by simpa)
  | succ j ih =>
    intro M _ N b q S reg u v
    obtain ⟨I, p, hom, onto, ⟨S'⟩⟩ := S.exists_cover reg le_rfl
    have i : hom.ker.Hom ((line R r (b + r)).sum I) .id := ⟨⟨And.left, fun _ _ => rfl⟩, fun _ _ => rfl⟩
    have s : Short (b + r + 1) _ _ _ _ _ := ⟨i.right, hom.right, fun _ _ _ _ => id, fun _ _ => And.right, fun _ _ v m => ⟨v, m, rfl⟩, fun g _ => onto g (by omega)⟩
    have reg' := s.reg.2.1 (reg_sum _ reg_line) reg.mono
    have t := short_dual Θ.resolves s i hom reg'
    have : 0 ≤ (j * (r + 1) : ℤ) := by positivity
    have l : b + r + 1 + ((r + 2 : ℕ) + 1) * (Fintype.card (Fin (r + 1)) * Θ.b) ≤ a + b + (j + 1 : ℕ) * (r + 1) := by simp; linarith
    exact Short.quot ⟨t.1, t.2, fun g o => t.inj g (l.trans o), t.zero, fun g o => t.exact g (l.trans o), fun g o => t.onto g (l.trans o)⟩
      (ih _ _ _ (q + 1) S' reg' (by omega) (by omega)).mono (fine_sum ((h.mono ⟨le_rfl, u⟩).congr (e := -(b + r)) rfl fun g _ => by
        ext; simp only [mem_dual]; exact and_congr_left' (forall_congr' fun _ => show _ ∈ (toric R r).deg _ ↔ _ ∈ (toric R r).deg _ by ring_nf)))

end Arakelov.Theta.Core
