import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.UnipotentFunctions.FreeProPEvaluation
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.Formality.AdjointAction

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions.K
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions Filter Matrix
open ProPGrothendieck.SurfaceGroupOuterActions.A (gcC matrixConstantCoeff gc_c gc_0 gcD gc_d gc_t r1_cm)
open scoped PowerSeries
attribute [local instance 100] LieRing.ofAssociativeRing
variable {p : ℕ} [Fact p.Prime] {X : Fr p}
variable (X) in
abbrev homogeneousTensors (m : ℕ) : Submodule ℚ_[p] (GeneratorFreeAlgebra₂ X) := Submodule.span ℚ_[p] (Set.range (FreeAlgebra.ι ℚ_[p] : X.I → GeneratorFreeAlgebra₂ X)) ^ m
def gcP (f : X.F) (t : GeneratorFreeAlgebra₂ X) : ℂ_[p] := (FreeAlgebra.lift ℚ_[p] (fun k => (MonoidAlgebra.of ℚ_[p] X.Q (X.z k) - 1)) t).coeff.sum fun q c => c • f q
section
variable {S : Type} [Ring S] [Algebra ℚ_[p] S] {x : S} (hx : ∀ s, Commute x s)
include hx
theorem gc_hom (y : X.I → S) {j : ℕ} {t : GeneratorFreeAlgebra₂ X} (h : t ∈ homogeneousTensors X j) : FreeAlgebra.lift ℚ_[p] (fun k => x * y k) t = x ^ j * FreeAlgebra.lift ℚ_[p] y t := by
  induction h using Submodule.pow_induction_on_left' with
  | algebraMap r => simp
  | add u v i _ _ a b => simp [a, b, mul_add]
  | mem_mul m o i u _ a =>
    rw [map_mul, map_mul, a, show FreeAlgebra.lift ℚ_[p] (fun k => x * y k) m = x * FreeAlgebra.lift ℚ_[p] y m by
      induction o using Submodule.span_induction with
      | mem _ e => obtain ⟨k, rfl⟩ := e; simp
      | zero => simp
      | add _ _ _ _ a b => simp [a, b, mul_add]
      | smul _ _ _ a => simp [a], pow_succ', mul_assoc, mul_assoc, ((hx _).pow_left i).left_comm]
theorem gc_arc (ψ : X.Q →* S) (y : X.Q → S) (e : ∀ q, ψ q = 1 + x * y q) (Λ : S →ₗ[ℚ_[p]] ℂ_[p]) :
    (∀ c, (Continuous fun q => Λ (ψ q)) → (∀ s, Λ (x ^ c * s) = 0) → IsKilledByIteratedDifferences ⊤ c fun q => Λ (ψ q)) ∧
    ∀ j, ∀ t ∈ homogeneousTensors X j, gcP (fun q => Λ (ψ q)) t = Λ (x ^ j * FreeAlgebra.lift ℚ_[p] (y ∘ X.z) t) := by
  have d : ∀ l : List X.Q, ∃ s, ∀ q, IteratedDifference₂ l (fun q => Λ (ψ q)) q = Λ (x ^ l.length * s * ψ q) := fun l => by
    induction l with
    | nil => exact ⟨1, fun q => by simp [IteratedDifference₂]⟩
    | cons u l i =>
      obtain ⟨s, i⟩ := i
      refine ⟨s * y u, fun q => ?_⟩
      show IteratedDifference₂ l _ (u * q) - IteratedDifference₂ l _ q = _
      rw [i, i, ← map_sub, map_mul, e u, List.length_cons, pow_succ, mul_assoc _ x, (hx s).left_comm]
      congr 1; noncomm_ring
  refine ⟨fun c k o => ⟨k, fun l u _ => funext fun q => ?_⟩, fun j t h => ?_⟩
  · obtain ⟨s, i⟩ := d l
    rw [i, u, mul_assoc, o]; rfl
  rw [← gc_hom hx _ h, show FreeAlgebra.lift ℚ_[p] (fun k => x * (y ∘ X.z) k) = (MonoidAlgebra.lift ℚ_[p] S X.Q ψ).comp
    (FreeAlgebra.lift ℚ_[p] fun k => (MonoidAlgebra.of ℚ_[p] X.Q (X.z k) - 1)) by ext k; simp [e], AlgHom.comp_apply, MonoidAlgebra.lift_apply, map_finsuppSum]
  simp only [map_smul]; rfl
end
variable {σ n : Type} [Fintype n] [DecidableEq n]
theorem gc_div (α : X.Q →* Matrix n n (PS p Unit)) (h : ∀ q k l, (α q - 1) k l 0 = 0) : ∃ a : X.Q → Matrix n n (PowerSeries ℂ_[p]), ∀ q,
    α q = 1 + (PowerSeries.X : PowerSeries ℂ_[p]) • a q ∧ matrixConstantCoeff (a q) = of fun l m => α q l m (.single () 1) := by
  choose a e using fun q k l => PowerSeries.X_dvd_iff.2 (h q k l)
  have e : ∀ q, α q = 1 + (PowerSeries.X : PowerSeries ℂ_[p]) • of (a q) := fun q => sub_eq_iff_eq_add'.1 (Matrix.ext (e q))
  refine ⟨fun q => of (a q), fun q => ⟨e q, Matrix.ext fun k l => .symm (show gcC k l 1 (α q) = _ from ?_)⟩⟩
  rw [e, map_add, ← pow_one PowerSeries.X, gc_c, ← gc_0, show gcC k l 1 1 = 0 from show PowerSeries.coeff 1 ((1 : Matrix n n (PowerSeries ℂ_[p])) k l) = 0 by
    rw [one_apply]; split_ifs <;> simp [PowerSeries.coeff_one]]
  simp
theorem gc_fam (α : X.Q →* Matrix n n (PS p Unit)) (f : ∀ k l I, Continuous fun q => α q k l I) (h : ∀ q k l, (α q - 1) k l 0 = 0) (k l : n) (c : ℕ) :
    (IsKilledByIteratedDifferences ⊤ (c + 1) fun q => α q k l (.single () c)) ∧ ∀ j ≥ c, ∀ t ∈ homogeneousTensors X j, gcP (fun q => α q k l (.single () c)) t =
      if j = c then FreeAlgebra.lift ℚ_[p] (fun i => (of fun l m => α (X.z i) l m (.single () 1) : Matrix n n ℂ_[p])) t k l else 0 := by
  obtain ⟨a, e⟩ := gc_div α h
  obtain ⟨u, v⟩ := gc_arc (S := Matrix n n (PowerSeries ℂ_[p])) (x := algebraMap (PowerSeries ℂ_[p]) _ PowerSeries.X) (fun s => Algebra.commutes _ s) α a
    (fun q => by rw [← Algebra.smul_def]; exact (e q).1) (gcC k l c)
  refine ⟨u _ (f k l _) fun s => by rw [← map_pow, ← Algebra.smul_def, gc_c, if_neg (by omega)], fun j o t m => (v j t m).trans ?_⟩
  rw [← map_pow, ← Algebra.smul_def, gc_c]
  refine ite_congr (by simp; omega) (fun w => ?_) fun _ => rfl
  rw [w, Nat.sub_self, gc_0, ← AlgHom.comp_apply]
  exact congrArg (fun φ : GeneratorFreeAlgebra₂ X →ₐ[ℚ_[p]] Matrix n n ℂ_[p] => φ t k l) (FreeAlgebra.hom_ext (funext fun i => by simp [(e _).2]))
omit [DecidableEq n] in
theorem gc_mul {T : X.F → X.F} (h : EvOp T) {a b : X.Q → Matrix n n (PS p σ)} (u : a ∈ evM X σ n (evS X)) (v : b ∈ evM X σ n (evS X)) (w : a * b ∈ evM X σ n (evS X)) (q) :
    cw T (a * b) q = cw T a q * b q + a q * cw T b q := Matrix.ext fun k l => funext fun I => by
  classical
  have e : ∀ x y : Matrix n n (PS p σ), (x * y) k l I = ∑ s : n × Finset.HasAntidiagonal.antidiagonal I, x k s.1 s.2.1.1 * y s.1 l s.2.1.2 := fun x y => by
    show MvPowerSeries.coeff I ((x * y) k l) = _
    rw [mul_apply, map_sum, Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun m _ => by rw [MvPowerSeries.coeff_mul, ← Finset.sum_coe_sort]; rfl
  refine (h.cop _ (fun x _ => x) Eq (fun _ _ _ e => ⟨rfl, e ▸ rfl⟩) (fun s : n × Finset.HasAntidiagonal.antidiagonal I => (a · k s.1 s.2.1.1)) (fun s => (b · s.1 l s.2.1.2)) _
    (fun s => ⟨u _ _ _, v _ _ _⟩) (w k l I) (fun x y o => o ▸ e _ _) q q rfl).trans ?_
  show _ = (cw T a q * b q) k l I + (a q * cw T b q) k l I
  rw [e, e, Finset.sum_add_distrib]; rfl
def gcA (α : X.Q →* Matrix n n ℂ_[p]⟦X⟧) : X.Q →* Module.End ℂ_[p]⟦X⟧ (Matrix n n ℂ_[p]⟦X⟧ × ℂ_[p]⟦X⟧) where
  toFun q := ((LinearMap.mulLeftRight ℂ_[p]⟦X⟧ (α q, α q⁻¹)).coprod (LinearMap.toSpanSingleton ℂ_[p]⟦X⟧ _ ((PowerSeries.X : ℂ_[p]⟦X⟧) • gcD (α q) * α q⁻¹))).prod (.snd _ _ _)
  map_one' := LinearMap.ext fun x => by simp [show gcD (1 : Matrix n n ℂ_[p]⟦X⟧) = 0 by simpa using gc_d (1 : Matrix n n ℂ_[p]⟦X⟧) 1]
  map_mul' x y := LinearMap.ext fun r => by
    have : ∀ s, α y * (α y⁻¹ * s) = s := fun s => by rw [← mul_assoc, ← map_mul, mul_inv_cancel, map_one, one_mul]
    simp [gc_d, mul_add, add_mul, mul_assoc, this]; abel
theorem gc_lie (Y : X.I → Matrix n n ℂ_[p]) (y : X.I → Module.End ℂ_[p]⟦X⟧ (Matrix n n ℂ_[p]⟦X⟧ × ℂ_[p]⟦X⟧))
    (h : ∀ k r, matrixConstantCoeff (y k r).1 = ⁅Y k, matrixConstantCoeff r.1⁆ + PowerSeries.constantCoeff r.2 • Y k ∧ (y k r).2 = 0) {j : ℕ} {t : GeneratorFreeAlgebra₂ X} (m : t ∈ homogeneousTensors X j) :
    ∃ u ∈ homogeneousTensors X j, ∃ s : ℚ_[p], u ∈ LieSubalgebra.lieSpan ℚ_[p] (GeneratorFreeAlgebra₂ X) (Set.range (FreeAlgebra.ι ℚ_[p])) ∧ (j ≠ 0 → s = 0) ∧
      matrixConstantCoeff (FreeAlgebra.lift ℚ_[p] y t (0, 1)).1 = FreeAlgebra.lift ℚ_[p] Y u ∧ (FreeAlgebra.lift ℚ_[p] y t (0, 1)).2 = s • 1 := by
  induction m using Submodule.pow_induction_on_left' with
  | algebraMap r => exact ⟨0, zero_mem _, r, zero_mem _, by simp, by simp, by simp⟩
  | add _ _ i _ _ a b =>
    obtain ⟨u, a1, s, a2, a3, a4, a5⟩ := a
    obtain ⟨v, b1, r, b2, b3, b4, b5⟩ := b
    exact ⟨u + v, add_mem a1 b1, s + r, add_mem a2 b2, fun o => by simp [a3 o, b3 o], by simp [a4, b4], by simp [a5, b5, add_smul]⟩
  | mem_mul m o i v _ a =>
    obtain ⟨u, a1, s, a2, a3, a4, a5⟩ := a
    have k : ∀ r, matrixConstantCoeff (FreeAlgebra.lift ℚ_[p] y m r).1 = ⁅FreeAlgebra.lift ℚ_[p] Y m, matrixConstantCoeff r.1⁆ + PowerSeries.constantCoeff r.2 • FreeAlgebra.lift ℚ_[p] Y m ∧
        (FreeAlgebra.lift ℚ_[p] y m r).2 = 0 := fun r => by
      induction o using Submodule.span_induction with
      | mem _ e => obtain ⟨k, rfl⟩ := e; simpa using h k r
      | zero => simp
      | add _ _ _ _ a b => simp [a, b]; abel
      | smul c _ _ a => simp [a, smul_comm c]
    have o' := LieSubalgebra.submodule_span_le_lieSpan o
    refine ⟨⁅m, u⁆ + s • m, add_mem (sub_mem ((pow_succ' (Submodule.span ℚ_[p] (Set.range (FreeAlgebra.ι ℚ_[p]))) i).ge (Submodule.mul_mem_mul o a1)) (Submodule.mul_mem_mul a1 o)) ?_, 0,
      add_mem (LieSubalgebra.lie_mem _ o' a2) (LieSubalgebra.smul_mem _ _ o'), fun _ => rfl, ?_, by simp [k]⟩
    · obtain rfl | z := eq_or_ne i 0
      exacts [Submodule.smul_mem _ _ (by simpa using o), by simp [a3 z]]
    rw [map_mul, Module.End.mul_apply, (k _).1, a4, a5]
    simp [Ring.lie_def, ← Algebra.algebraMap_eq_smul_one, PowerSeries.algebraMap_apply]
theorem gc_dyn (an : LogarithmConvergenceBounds₂) (α : X.Q →* Matrix n n (PS p Unit)) (f : ∀ k l I, Continuous fun q => α q k l I) (h : ∀ q k l, (α q - 1) k l 0 = 0) {w : WordCombination X} {m δ} (s : HasOrderWithLeadingTerm w m δ) (i)
    (d : δ i ∈ homogeneousTensors X (m + 1)) : ∃ u ∈ homogeneousTensors X (m + 1), u ∈ LieSubalgebra.lieSpan ℚ_[p] (GeneratorFreeAlgebra₂ X) (Set.range (FreeAlgebra.ι ℚ_[p])) ∧
      FreeAlgebra.lift ℚ_[p] (fun i => (of fun l m => α (X.z i) l m (.single () 1) : Matrix n n ℂ_[p])) (δ i - u) = 0 := by
  obtain ⟨a, e⟩ := gc_div α h
  have z1 : ∀ q, matrixConstantCoeff (α q) = 1 := fun q => Matrix.ext fun k l => by rw [(e q).1, map_add, map_one, Matrix.add_apply, ← gc_0, ← pow_one (PowerSeries.X : ℂ_[p]⟦X⟧), gc_c]; simp
  let y : X.Q → Module.End ℂ_[p]⟦X⟧ (Matrix n n ℂ_[p]⟦X⟧ × ℂ_[p]⟦X⟧) := fun q => ((LinearMap.mulLeftRight ℂ_[p]⟦X⟧ (a q, α q⁻¹) - LinearMap.mulRight ℂ_[p]⟦X⟧ (a q * α q⁻¹)).coprod
    (LinearMap.toSpanSingleton ℂ_[p]⟦X⟧ _ (gcD (α q) * α q⁻¹))).prod 0
  obtain ⟨u, u1, _, u2, -, u3, -⟩ := gc_lie (fun i => of fun l m => α (X.z i) l m (.single () 1)) (y ∘ X.z) (fun k r => ⟨by
    rw [← (e _).2]
    have : matrixConstantCoeff (gcD (α (X.z k))) = matrixConstantCoeff (a (X.z k)) := (Matrix.ext fun k l => by rw [← gc_0]; exact (PowerSeries.coeff_derivative _ 0).trans (by simp; rfl)).trans (e _).2.symm
    have b : ∀ (c : ℂ_[p]⟦X⟧) (x : Matrix n n ℂ_[p]⟦X⟧), matrixConstantCoeff (c • x) = PowerSeries.constantCoeff c • matrixConstantCoeff x := fun c x => Matrix.ext fun k l => map_mul PowerSeries.constantCoeff c _
    simp [y, b, z1, this, Ring.lie_def], rfl⟩) d
  let F : X.Q → Matrix n n (PS p Unit) := fun q => (PowerSeries.X : ℂ_[p]⟦X⟧) • gcD (α q) * α q⁻¹
  have th : ∀ k l j, (fun q => ((PowerSeries.X : ℂ_[p]⟦X⟧) • gcD (α q)) k l (.single () j)) = (j : ℂ_[p]) • fun q => α q k l (.single () j) := fun k l j => funext fun q => gc_t _ k l j
  have g : ∀ k l j, (IsKilledByIteratedDifferences ⊤ (j + 1) fun q => F q k l (.single () j)) ∧ gcP (fun q => F q k l (.single () j)) (δ i) = gcC k l j ((PowerSeries.X : ℂ_[p]⟦X⟧) ^ (m + 1) • (FreeAlgebra.lift ℚ_[p] (y ∘ X.z) (δ i) (0, 1)).1) := fun k l j => by
    obtain ⟨b, c⟩ := gc_arc (x := algebraMap ℂ_[p]⟦X⟧ _ (PowerSeries.X : ℂ_[p]⟦X⟧)) (fun s => Algebra.commutes _ s) (gcA α) y (fun q => LinearMap.ext fun r => by
      have : α q * α q⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
      rw [(e q).1, add_mul, one_mul, smul_mul_assoc] at this
      refine Prod.ext ?_ (by simp [gcA, y])
      show α q * r.1 * α q⁻¹ + r.2 • ((PowerSeries.X : ℂ_[p]⟦X⟧) • gcD (α q) * α q⁻¹) = r.1 + (PowerSeries.X : ℂ_[p]⟦X⟧) • (a q * r.1 * α q⁻¹ - r.1 * (a q * α q⁻¹) + r.2 • (gcD (α q) * α q⁻¹))
      rw [smul_add, smul_sub, smul_comm (PowerSeries.X : ℂ_[p]⟦X⟧) r.2, ← mul_smul_comm (PowerSeries.X : ℂ_[p]⟦X⟧) r.1, eq_sub_of_add_eq' this, smul_mul_assoc]
      conv_lhs => rw [(e q).1, add_mul, add_mul, one_mul, smul_mul_assoc, smul_mul_assoc, ← (e q).1]
      rw [mul_sub, mul_one]; abel) (gcC k l j ∘ₗ ⟨⟨fun s => (s (0, 1)).1, fun _ _ => rfl⟩, fun _ _ => rfl⟩)
    have o : (fun q => F q k l (.single () j)) = fun q => gcC k l j (gcA α q (0, 1)).1 := funext fun q => congrArg (gcC k l j) (show F q = α q * 0 * α q⁻¹ + (1 : ℂ_[p]⟦X⟧) • F q by simp)
    rw [o]
    refine ⟨b _ (o ▸ r1_cm (fun k l I => ?_) (fun k l I => (f k l I).comp continuous_inv) k l _) fun s => ?_, (c _ _ d).trans ?_⟩
    · rw [Finsupp.unique_single I]; exact th k l _ ▸ (f k l _).const_smul _
    all_goals rw [← map_pow, ← Algebra.smul_def]
    exacts [(gc_c k l j _ _).trans (if_neg (by omega)), rfl]
  have m1 : ⇑α ∈ evM X Unit n (evS X) := fun k l I => Finsupp.unique_single I ▸ mem_evS_of_unipotent an isOpen_univ (gc_fam α f h k l _).1
  have Fα : F * ⇑α = fun q => (PowerSeries.X : ℂ_[p]⟦X⟧) • gcD (α q) := funext fun q => by rw [Pi.mul_apply, mul_assoc, ← map_mul, inv_mul_cancel, map_one, mul_one]
  have q := gc_mul (ev_ev an w) (a := F) (fun k l I => Finsupp.unique_single I ▸ mem_evS_of_unipotent an isOpen_univ (g k l _).1) m1
    (fun k l I => by rw [Fα, Finsupp.unique_single I]; exact th k l _ ▸ Submodule.smul_mem _ _ (m1 k l _)) (X.z i)
  have c1 : ∀ k l, ∀ j ≤ m + 1, gcC k l j (cw (ev w) α (X.z i)) = _ := fun k l j o => (s _ (unipotent_mono (gc_fam α f h k l j).1 le_rfl (by omega)) i).trans ((gc_fam α f h k l j).2 _ o _ d)
  have c2 : ∀ k l, ∀ j ≤ m + 1, gcC k l j (cw (ev w) F (X.z i)) = _ := fun k l j o => (s _ (unipotent_mono (g k l j).1 le_rfl (by omega)) i).trans (g k l j).2
  choose D e1 using fun k l => (PowerSeries.X_pow_dvd_iff (n := m + 1) (φ := cw (ev w) α (X.z i) k l)).2 fun j o => (c1 k l j o.le).trans (if_neg o.ne')
  choose G e2 using fun k l => (PowerSeries.X_pow_dvd_iff (n := m + 1) (φ := cw (ev w) F (X.z i) k l)).2 fun j o => (c2 k l j o.le).trans ((gc_c ..).trans (if_neg o.not_ge))
  replace e1 : cw (ev w) α (X.z i) = (PowerSeries.X : ℂ_[p]⟦X⟧) ^ (m + 1) • of D := Matrix.ext e1
  replace e2 : cw (ev w) F (X.z i) = (PowerSeries.X : ℂ_[p]⟦X⟧) ^ (m + 1) • of G := Matrix.ext e2
  refine ⟨(m + 1 : ℚ_[p])⁻¹ • u, Submodule.smul_mem _ _ u1, LieSubalgebra.smul_mem _ _ u2, ?_⟩
  rw [map_sub, map_smul, sub_eq_zero, eq_inv_smul_iff₀ (Nat.cast_add_one_ne_zero m), ← u3]
  ext k l
  have q1 : gcC k l (m + 1) (cw (ev w) (F * ⇑α) (X.z i)) = (m + 1 : ℕ) * gcC k l (m + 1) (cw (ev w) α (X.z i)) := by
    rw [Fα]; exact (congrArg (ev w · _) (th k l _)).trans (congrFun ((ev_ev an w).smul _ _ (m1 k l _)) _)
  have q2 := c2 k l _ le_rfl
  have z2 : matrixConstantCoeff (F (X.z i)) = 0 := Matrix.ext fun k l => by rw [← gc_0, show F _ = _ from smul_mul_assoc .., ← pow_one (PowerSeries.X : ℂ_[p]⟦X⟧), gc_c]; simp
  rw [c1 k l _ le_rfl, if_pos rfl, q, e1, e2, smul_mul_assoc, mul_smul_comm, ← smul_add, gc_c, if_pos le_rfl, Nat.sub_self, gc_0, map_add, map_mul, map_mul, z1, z2] at q1
  rw [e2, gc_c, gc_c, if_pos le_rfl, if_pos le_rfl, Nat.sub_self, gc_0, gc_0] at q2
  rw [← q2]
  simpa [Algebra.smul_def] using q1.symm
theorem gc_sh (c : ℕ) : ∃ (n : Type) (_ : Fintype n) (_ : DecidableEq n) (Y : X.I → Matrix n n ℂ_[p]), (∀ i k l, ‖Y i k l‖ ≤ 1) ∧
    ∀ t ∈ homogeneousTensors X c, FreeAlgebra.lift ℚ_[p] Y t = 0 → t = 0 := by
  have := (List.finite_length_le X.I c).fintype
  let Y : X.I → Matrix {l : List X.I | l.length ≤ c} {l : List X.I | l.length ≤ c} ℂ_[p] := fun i => of fun a b => if a.1 = i :: b.1 then 1 else 0
  obtain ⟨π, e⟩ := (Algebra.linearMap ℚ_[p] ℂ_[p]).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 (algebraMap ℚ_[p] ℂ_[p]).injective)
  have w : ∀ l : List X.I, l.length ≤ c → ∀ a, FreeAlgebra.lift ℚ_[p] Y (l.map (FreeAlgebra.ι ℚ_[p])).prod a ⟨[], c.zero_le⟩ = if a.1 = l then 1 else 0 := fun l => by
    induction l with
    | nil => simp [one_apply, Subtype.ext_iff]
    | cons i l h =>
      intro o a
      rw [List.map_cons, List.prod_cons, map_mul, mul_apply, Finset.sum_eq_single ⟨l, Nat.le_of_succ_le o⟩ (fun b _ s => by rw [h (Nat.le_of_succ_le o), if_neg (mt Subtype.ext s), mul_zero]) (by simp)]
      simp [h (Nat.le_of_succ_le o), Y]
  refine ⟨_, this, inferInstance, Y, fun i k l => by simp only [Y, of_apply]; split_ifs <;> simp, fun t h z => ?_⟩
  suffices t = ∑ a, π (FreeAlgebra.lift ℚ_[p] Y t a ⟨[], c.zero_le⟩) • (a.1.map (FreeAlgebra.ι ℚ_[p])).prod by simpa [z] using this
  clear z
  rw [homogeneousTensors, Submodule.span_pow] at h
  induction h using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨f, rfl⟩ := Set.mem_pow.1 h
    choose u v using fun i => (f i).2
    rw [show (List.ofFn fun i => (f i).1) = (List.ofFn u).map (FreeAlgebra.ι ℚ_[p]) by rw [List.map_ofFn]; exact congrArg _ (funext fun i => (v i).symm),
      Finset.sum_eq_single ⟨.ofFn u, List.length_ofFn.le⟩ (fun b _ s => by rw [w _ List.length_ofFn.le, if_neg (mt Subtype.ext s), map_zero, zero_smul]) (by simp),
      w _ List.length_ofFn.le, if_pos rfl, show π 1 = 1 by simpa using congr($e 1), one_smul]
  | zero => simp
  | add _ _ _ _ a b => simp only [map_add, Matrix.add_apply, add_smul, Finset.sum_add_distrib, ← a, ← b]
  | smul _ _ _ a => simp only [map_smul, Matrix.smul_apply, smul_assoc, ← Finset.smul_sum, ← a]
theorem gc_of_analytic (an : LogarithmConvergenceBounds₂) (rp : FamiliesFromGenerators₂) : LeadingTermLieRepresentative := by
  rintro p _ X m δ ⟨⟨w, s⟩, d⟩
  obtain ⟨n, _, _, Y, b, k⟩ := gc_sh (X := X) (m + 1)
  let A : X.I → Matrix n n ℂ_[p]⟦X⟧ := fun i => 1 + (PowerSeries.X : ℂ_[p]⟦X⟧) • (Y i).map PowerSeries.C
  have c : ∀ i k l j, (A i k l).coeff j = if j = 0 then (1 : Matrix n n ℂ_[p]) k l else if j = 1 then Y i k l else 0 := fun i k l j => by
    rcases j with _ | _ | j <;> simp [A, one_apply, apply_ite, PowerSeries.coeff_one, PowerSeries.coeff_X]
  have c0 : ∀ i, matrixConstantCoeff (A i) = 1 := fun i => Matrix.ext fun k l => (gc_0 ..).symm.trans (c i k l 0)
  obtain ⟨α, ⟨f, e⟩, -⟩ := rp.1 p X Unit n A fun i k l I => ⟨by
    rw [Finsupp.unique_single I]
    refine (congrArg _ (c i k l _)).trans_le ?_
    rw [one_apply]; split_ifs <;> simp [b], by
    rw [show (A i - 1) k l 0 = matrixConstantCoeff (A i - 1) k l from rfl, map_sub, c0, map_one]; simp⟩
  have h : ∀ q, matrixConstantCoeff (α q) = 1 := mem_closed_submonoid_of_generators₂ X.pro X.fr (MonoidHom.mker ((matrixConstantCoeff : _ →ₐ[ℚ_[p]] Matrix n n ℂ_[p]).toMonoidHom.comp α))
    (isClosed_eq (X := n → n → ℂ_[p]) (continuous_pi fun k => continuous_pi fun l => (f k l 0).1) continuous_const) fun i => (congrArg matrixConstantCoeff (congrFun e i)).trans (c0 i)
  refine ⟨δ, ⟨⟨w, s⟩, d⟩, fun φ _ i => by simp [ev], fun i => ?_⟩
  obtain ⟨u, u1, u2, u3⟩ := gc_dyn an α (fun k l I => (f k l I).1) (fun q k l => by
    rw [show (α q - 1) k l 0 = matrixConstantCoeff (α q - 1) k l from rfl, map_sub, h, map_one]; simp) s i (d i)
  rw [show (fun i => (of fun l m => α (X.z i) l m (.single () 1) : Matrix n n ℂ_[p])) = Y from funext fun i => Matrix.ext fun l m => by
    rw [show α (X.z i) = A i from congrFun e i]; exact c i l m 1] at u3
  exact sub_eq_zero.1 (k _ (sub_mem (d i) u1) u3) ▸ u2
end ProPGrothendieck.SurfaceGroupOuterActions.K
