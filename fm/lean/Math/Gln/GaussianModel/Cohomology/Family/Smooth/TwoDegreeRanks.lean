import Gln.GaussianModel.Cohomology.Family.Smooth.LinearPresentation
import Gln.GaussianModel.Cohomology.Family.Smooth.PresentedModule

noncomputable section
namespace GaussianCohomology.Family.Smooth
open Finset Function CategoryTheory Limits RamanujanBound Matrix
open GaussianFoundations (Site)
open GaussianFoundations.Laurent (OpField)
open FormsAsCovers.Hall.Angles.Free (Fits)
variable {k R J ι κ μ ν : Type} [Field k] [OpField R] [Algebra k R] [Fintype J] [Fintype ι] [Fintype κ] [Fintype μ] [Fintype ν] {S : Set Site} {r : ℕ}
  (F : FormsAsCovers.Hall.Angles.RankFn ((Axes.space r).Mod R)) (K : (Variety.space k (Fin (r + 1))).Rep R) (j : R →+* Far R S) (c : ℝ) (o : ℤ)

def ev (j : R →+* R) (v : (J →₀ ℕ) → R) : Pol R J →+ R :=
  (Finsupp.liftAddHom fun m => (AddMonoidHom.mulRight (v m)).comp j.toAddMonoidHom).comp AddMonoidAlgebra.coeffAddEquiv.toAddMonoidHom

omit [Fintype J] in
@[simp] theorem ev_single (j : R →+* R) (v : (J →₀ ℕ) → R) (m a) : ev j v (.single m a) = j a * v m := Finsupp.liftAddHom_apply_single ..

def Starts (j : R →+* R) (v : (Fin (r + 1) →₀ ℕ) → R) : Prop := ∀ {ι κ : Type} [Fintype ι] [Fintype κ] {α : ι → ℤ} {A : Matrix ι κ _},
  Graded α (fun _ => o) A → (∀ s, α s = o - 1 ∨ α s = o) → F.r (mat α (fun _ => o) A) = c * mrank (A.map (ev j v))

def onParts (α : ι → ℤ) (A : Matrix ι κ (Pol R (Fin (r + 1)))) : (∀ s, K.Part (α s)) →ₗ[R] κ → K where
  toFun v := vm K j A fun s => inPart K _ (v s)
  map_add' _ _ := map_add (vm K j A) ..
  map_smul' _ _ := by ext; simp only [vecMulAction_apply, Pi.smul_apply, map_smul, smul_sum, RingHom.id_apply]

structure Agrees : Prop where
  pos : 0 < c
  lives : Lives K S
  rank {ι κ : Type} [Fintype ι] [Fintype κ] {α : ι → ℤ} {β : κ → ℤ} {A : Matrix ι κ (Pol R (Fin (r + 1)))} : Graded α β A → (∀ s, o ≤ α s) → (∀ t, o ≤ β t) →
    F.r (mat α β A) = c * linearMapRealRank (onParts K j α A)

variable {F K j c o} {α : ι → ℤ} {β : κ → ℤ} {γ : μ → ℤ} {δ : ν → ℤ}

theorem Starts.agrees {v g} (h : Starts F c o ((Subring.subtype _).comp j) v) (fits : Fits F) (one : 1 ≤ o) (pos : 0 < c)
    (p : Presented K o (v 0) (v <| .single · 1) g) (lives : Lives K S) (far : ∀ a : Far R S, spect K a.1 g = a.1 • g) (fix : ∀ m, v m * v 0 = v m) :
    Agrees F K j c o := by
  classical
  refine ⟨pos, lives, fun {ι κ} _ _ {α β A} gA lα lβ => ?_⟩
  set E := ev ((Subring.subtype _).comp j) v
  have Es m a : E (.single m a) = j a * v m := ev_single ..
  let C := Σ t, Mono (Fin (r + 1)) (β t - o)
  have val {κ : Type} [Fintype κ] {β : κ → ℤ} (w : _ → K) t : vm K j (cov R _ o β) w t = ∑ m, xm k m.1 • w ⟨t, m⟩ := by
    rw [vecMulAction_apply, Fintype.sum_sigma, sum_eq_single t] <;> simp +contextual [cov, lives.countableDualBasis.one]
  obtain ⟨ε, hε⟩ : ∃ ε : (C → R) →ₗ[R] κ → K, ∀ w, ε w = vm K j (cov R _ o β) (w · • g) :=
    ⟨.pi fun t => ∑ s, rmul K j (cov R _ o β s t) ∘ₗ (LinearMap.proj s).smulRight g, fun _ => by ext; simp [vecMulAction_apply]⟩
  let B : Matrix (Σ t, {x : Mono (Fin (r + 1)) (β t - o) × Mono _ (β t - o) × _ × _ // x.1.1 + .single x.2.2.1 1 = x.2.1.1 + .single x.2.2.2 1}) C (Pol R (Fin (r + 1))) :=
    .of fun x => Pi.single ⟨x.1, x.2.1.1⟩ (.single (.single x.2.1.2.2.1 1) 1) + Pi.single ⟨x.1, x.2.1.2.1⟩ (.single (.single x.2.1.2.2.2 1) (-1))
  obtain ⟨-, m, Q, gQ, row, ex⟩ := exists_linear fits one lβ (B := B) (fun _ _ => .add (by
    rw [Pi.single_apply]; split; exacts [.single _ (by simp [wt_eq]), .zero]) (by rw [Pi.single_apply]; split; exacts [.single _ (by simp [wt_eq]), .zero]))
    (Matrix.ext fun x t => by
      simp only [mul_apply, B, of_apply, Pi.add_apply, add_mul, sum_add_distrib, Pi.single_apply, ite_mul, zero_mul, sum_ite_eq', mem_univ, ite_true]
      erw [Fintype.sum_ite_eq', Fintype.sum_ite_eq']
      by_cases e : x.1 = t <;> simp [cov, e, add_comm (Finsupp.single _ _), x.2.2])
  have zero := gQ.mul_eq_zero graded_cov ex.zero
  have onto := (exists_linear (ι := Empty) fits one lα (B := 0) nofun (Matrix.zero_mul _)).1
  obtain ⟨D, sq⟩ := (graded_cov.mul gA (α := fun _ => o)).exists_cov
  have gD : Graded (fun _ => o) (fun _ => o) (D.map (AddMonoidAlgebra.single (0 : Fin (r + 1) →₀ ℕ))) := fun _ _ => .single _ (by simp)
  have left := ex.desc (mat (fun _ => o) _ (D.map (.single 0)))
  rw [← rank_rows, ← gD.mat_mul, sq, graded_cov.mat_mul, F.onto_comp onto, h (gQ.rows gD) (by simp), h gQ (by simp)] at left
  let T := (Q.map E).vecMulLinear.range
  let U := ((Q.fromRows (D.map (.single 0))).map E).vecMulLinear.range
  have sup : U = T ⊔ ((D.map (.single 0)).map E).vecMulLinear.range := by
    simp only [U, T, range_vecMulLinear, ← Submodule.span_union, ← Set.Sum.elim_range, fromRows_map]; rfl
  have kill : T ≤ ε.ker := by
    obtain ⟨x, hx⟩ := p.exists_monomials
    obtain ⟨Ψ, e⟩ : ∃ Ψ : Pol R (Fin (r + 1)) →+ K, ∀ m a, Ψ (.single m a) = (j a).1 • x m :=
      ⟨(Finsupp.liftAddHom fun m => .mk' (fun a => (j a).1 • x m) (by simp [add_smul])).comp AddMonoidAlgebra.coeffAddEquiv.toAddMonoidHom,
        fun _ _ => Finsupp.liftAddHom_apply_single ..⟩
    refine (range_vecMulLinear _).trans_le (Submodule.span_le.2 (Set.range_subset_iff.2 fun s => funext fun t => .trans ?_ (congr(Ψ ($zero s t)).trans Ψ.map_zero)))
    rw [hε, val, mul_cov, map_sum]
    refine sum_congr rfl fun n _ => ?_
    have := gQ s ⟨t, n⟩
    change xm k n.1 • E (Q s ⟨t, n⟩) • g = _
    generalize Q s ⟨t, n⟩ = f at this
    induction this with
    | zero => simp
    | add _ _ a b => simp only [map_add, add_smul, smul_add, add_mul, a, b]
    | @single l a d =>
      obtain ⟨i, rfl⟩ := (Finsupp.sum_eq_one_iff l).1 (show l.degree = 1 by simpa [wt_eq] using d)
      rw [AddMonoidAlgebra.single_mul_single, e, add_comm _ n.1, hx, Es, mul_one, mul_smul, smul_comm]
  have inf : U ⊓ ε.ker = T := le_antisymm (fun w ⟨u, z⟩ => by
    have fixed t : w t * v 0 = w t := by
      obtain ⟨y, rfl⟩ := u
      have (f : Pol R _) : E f * v 0 = E f := f.induction_linear (by simp) (by simp +contextual [add_mul]) (by simp [Es, mul_assoc, fix])
      simp only [vecMulLinear_apply, vecMul, dotProduct, sum_mul, mul_assoc, map_apply, this]
    let put t : (Mono (Fin (r + 1)) (β t - o) → R) →ₗ[R] C → R := LinearMap.lsum R _ ℕ fun n => .single R (fun _ : C => R) ⟨t, n⟩
    rw [show w = ∑ t, put t (w ⟨t, ·⟩ * v 0) from (univ_sum_single w).symm.trans (by simp [put, fixed, Fintype.sum_sigma, C])]
    refine T.sum_mem fun t _ => p.rel (β t) (T.comap (put t)) (fun a b i l e => ?_) _ ((val (w · • g) t).symm.trans congr($((hε w).symm.trans z) t))
    refine (range_vecMulLinear _).ge (Submodule.subset_span ⟨.inl ⟨t, (a, b, i, l), e⟩, ?_⟩)
    simp only [map_sub, put, LinearMap.lsum_piSingle]; ext s
    simp [Matrix.row, row, B, Pi.single_apply, apply_ite E, Es, sub_eq_add_neg, neg_ite]) (le_inf (sup ▸ le_sup_left) kill)
  have image : U.map ε = (onParts K j α A).range := by
    have eq w : ε (w ᵥ* (D.map (.single 0)).map E) = vm K j A (vm K j (cov R _ o α) (w · • g)) := by
      rw [lives.mul, ← sq, ← lives.mul, hε]
      exact congrArg _ (funext fun s => by simp [vecMulAction_apply, vecMul, dotProduct, Es, sum_smul, mul_smul, p.fix, far])
    rw [sup, Submodule.map_sup, LinearMap.le_ker_iff_map.1 kill, bot_sup_eq, ← LinearMap.range_comp]
    refine le_antisymm ?_ ?_ <;> rintro _ ⟨x, rfl⟩
    · exact ⟨fun s => ⟨_, lives.mem (j := j) graded_cov (v := (x · • g)) (fun _ => K.act_mem _ p.mem) s⟩, (eq x).symm⟩
    choose w e using fun s => p.gen (α s) _ (x s).2
    exact ⟨fun s => w s.1 s.2, (eq _).trans (congrArg (vm K j A) (funext fun s => (val ..).trans (e s)))⟩
  have right := realModuleDim_inf_ker_add_map ε U
  rw [inf, image] at right
  change c * rdim R U = c * rdim R T + _ at left
  rw [← right] at left; unfold linearMapRealRank; linarith

theorem graded_one [DecidableEq ι] : Graded α α (1 : Matrix ι ι (Pol R (Fin (r + 1)))) := fun s t => by
  rw [one_apply]; split; exacts [.single _ (by simp [*]), .zero]

namespace Agrees
variable [Tame K] (h : Agrees F K j c o)
include h

theorem dim (l : ∀ s, o ≤ α s) : F.dim (fr r R α) = c * rdim R (∀ s, K.Part (α s)) := by
  classical
  rw [← linearMapRealRank_of_injective (f := onParts K j α 1) fun x y e => funext fun s => Variety.Rep.Part.ext congr($((h.lives.one _).symm.trans (e.trans (h.lives.one _))) s),
    ← h.rank graded_one l l]
  refine congrArg F.r (fr_ext fun s t => ?_)
  obtain rfl | n := eq_or_ne s t
  exacts [by simp [act_one], by simp [n, biproduct.ι_π_ne]]

theorem cycles {A : Matrix ι κ _} {A' : Matrix μ ν _} {e : Matrix μ ι _} {f : Matrix ν κ (Pol R (Fin (r + 1)))} (gA : Graded α β A) (gA' : Graded γ δ A')
    (ge : Graded γ α e) (lα : ∀ s, o ≤ α s) (lβ : ∀ s, o ≤ β s) (lγ : ∀ s, o ≤ γ s) (lδ : ∀ s, o ≤ δ s)
    (le : F.dim (fr r R α) + F.r (mat γ δ A') ≤ F.r (biprod.lift (mat γ α e) (mat γ δ A')) + F.r (mat α β A)) (sq : A' * f = e * A) (u) (m : IsHomogeneousVector K α u) (z : vm K j A u = 0) :
    ∃ x, IsHomogeneousVector K γ x ∧ vm K j A' x = 0 ∧ vm K j e x = u := by
  classical
  have := (countableDualBasis_iff.1 (Tame.countableDualBasis K)).1
  have (ι : Type) [Fintype ι] : Module.Projective R (ι → K) := .of_equiv DFinsupp.linearEquivFunOnFintype
  let i : (∀ s, K.Part (α s)) →ₗ[R] ι → K := .pi fun s => inPart K _ ∘ₗ .proj s
  suffices (onParts K j γ A').ker.map (onParts K j γ e) = (onParts K j α A).ker.map i from
    let ⟨x, a, b⟩ := this.ge ⟨fun s => ⟨u s, m s⟩, z, rfl⟩; ⟨_, fun s => (x s).2, a, b⟩
  refine eq_of_le_of_realDim_le ?_ ?_
  · rintro _ ⟨x, z, rfl⟩
    exact ⟨fun s => ⟨_, h.lives.mem (j := j) ge (fun s => (x s).2) s⟩, (h.lives.mul e A _).trans (by rw [← sq, ← h.lives.mul]; exact (congrArg _ z).trans (map_zero _)), rfl⟩
  grw [rank_cols] at le
  rw [h.dim lα, h.rank gA lα lβ, h.rank gA' lγ lδ, h.rank (A := e.fromCols A') (β := Sum.elim α δ) (fun s => Sum.rec (ge s) (gA' s)) lγ (Sum.rec lα lδ), ← mul_add, ← mul_add,
    mul_le_mul_iff_right₀ h.pos] at le
  have a := realModuleDim_inf_ker_add_map (onParts K j γ e) (onParts K j γ A').ker
  rw [show (onParts K j γ A').ker ⊓ (onParts K j γ e).ker = (onParts K j γ (e.fromCols A')).ker from Submodule.ext fun x =>
    (and_comm.trans (and_congr funext_iff funext_iff)).trans ((funext_iff (f := onParts K j γ (e.fromCols A') x) (g := 0)).trans Sum.forall).symm] at a
  rw [← realModuleDim_congr (Submodule.equivMapOfInjective i (fun x y e => funext fun s => Variety.Rep.Part.ext congr($e s)) _)]
  linarith [realDim_ker_add_lrank (onParts K j α A), realDim_ker_add_lrank (onParts K j γ A'), realDim_ker_add_lrank (onParts K j γ (e.fromCols A'))]

theorem exact {A : Matrix ι κ _} {B : Matrix κ μ _} (gA : Graded α β A) (gB : Graded β γ B) (lα : ∀ s, o ≤ α s) (lβ : ∀ s, o ≤ β s) (lγ : ∀ s, o ≤ γ s)
    (e : F.r (mat α β A) + F.r (mat β γ B) = F.dim (fr r R β)) (sq : A * B = 0) (v) (m : IsHomogeneousVector K β v) (z : vm K j B v = 0) : ∃ u, IsHomogeneousVector K α u ∧ vm K j A u = v :=
  (h.cycles (A' := 0) (f := 0) (δ := α) gB (fun _ _ => .zero) gA lβ lγ lα lα (by
    simpa [← e, F.zero] using F.left (biprod.lift (mat α β A) (mat α α 0)) biprod.fst) (by simp [sq]) v m z).imp fun _ h => ⟨h.1, h.2.2⟩

end Agrees
end GaussianCohomology.Family.Smooth
