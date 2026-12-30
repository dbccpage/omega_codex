import Gln.GaussianModel.FiniteCovers.InfinitePlace.Uniqueness.FunctionalEquation
import Gln.GaussianModel.FiniteCovers.InfinitePlace.Uniqueness.PoleOrders
import Gln.GaussianModel.QuaternionForms.Statement.LocalGroups
import Gln.GaussianModel.LanglandsGroup.Group.FrobeniusExistence

noncomputable section
namespace FiniteCoverTheory
open GaussianFoundations Filter
open GaussianFoundations.Integers (Cover)
open QuaternionForms (WeilReal FactorOf)
variable {L L' : Lin} [World L] [World L'] {Z Z' : Flow} {Θ : Integers.Theta L} {Θ' : Integers.Theta L'} {N : Cover Θ Z} {N' : Cover Θ' Z'}
  {ι ι' : WeilReal →ₜ* Z} {Fr Fr' : Nat.Primes → Z}

theorem Completion.unique {α α' μ μ'} (h : Completion α μ) (h' : Completion α' μ') (e : α =ᶠ[cofinite] α') (l : ∀ m ∈ μ, 0 ≤ m.re)
    (l' : ∀ m ∈ μ', 0 ≤ m.re) : μ = μ' := (h.poles_eq h' e l l').2

theorem HasShifts.unique {χ χ' μ} (h : HasShifts χ μ) (h' : HasShifts χ' μ) : χ = χ' := funext fun w => (h.eq_sum w).trans (h'.eq_sum w).symm

theorem Completes.map (h : Completes ι Fr) (f : Z →ₜ* Z') (pos : ∀ z, Z'.pos (f z) = Z.pos z) : Completes (f.comp ι) fun p => f (Fr p) :=
  ⟨fun w => (pos _).trans (h.pos w), fun π => h.out (π.comp f)⟩

theorem Completes.congr_reps (h : Completes ι Fr)
    (c : ∀ {d} (π : Z →ₜ* Matrix.unitaryGroup (Fin d) ℂ), Galois.NoSmallSubgroups (Matrix.unitaryGroup (Fin d) ℂ) →
      ∀ᶠ p in cofinite, IsConj (π (Fr p)) (π (Fr' p))) : Completes ι Fr' := by
  refine ⟨h.pos, fun {d} π => ?_⟩
  obtain ⟨μ, s, ⟨k⟩⟩ := h.out π
  have := c π (open scoped Matrix.Norms.Operator in
    Galois.noSmallSubgroups_of_injective (A := Matrix (Fin d) (Fin d) ℂ) (Submonoid.subtype _) continuous_subtype_val Subtype.val_injective)
  exact ⟨μ, s, k.congr (this.mono fun _ c => congrArg _ (Completion.charpoly_eq c)) (fun _ => Completion.norm_root _) fun _ => Completion.norm_root _⟩

theorem Completes.congr (h : Completes ι Fr) (c : ∀ᶠ p in cofinite, IsConj (Fr p) (Fr' p)) : Completes ι Fr' :=
  h.congr_reps fun π _ => c.mono fun _ => π.toMonoidHom.map_isConj

theorem Completes.trace_eq (h : Completes ι Fr) {d} (π : Z →ₜ* Matrix.unitaryGroup (Fin d) ℂ) {α μ χ} (c : Completion α μ) (s : HasShifts χ μ)
    (e : ∀ᶠ p in cofinite, (π (Fr p)).1.charpoly.roots = α p) (w) : (π (ι w)).1.trace = χ w := by
  obtain ⟨μ', s', ⟨c'⟩⟩ := h.out π
  obtain rfl := c'.unique c e s'.re_nonneg s.re_nonneg
  exact congrFun (s'.unique s) w

theorem Completes.isConj (h : Completes ι Fr) (h' : Completes ι' Fr) (w) : IsConj (ι w) (ι' w) :=
  Completion.isConj_of_char ((h.pos w).trans (h'.pos w).symm) fun ρ => by
    obtain ⟨d, π, e⟩ := Completion.exists_unitary ρ
    obtain ⟨μ, s, ⟨c⟩⟩ := h'.out π
    rw [e, e, h.trace_eq π c s (.of_forall fun _ => rfl)]

theorem Completes.exists_conj (h : Completes ι Fr) (h' : Completes ι' Fr) : ∃ g, ∀ u, ι' (toWeil u) = g * ι (toWeil u) * g⁻¹ :=
  Completion.exists_conj_of_isConj (ι.comp toWeil) (ι'.comp toWeil) fun _ => h.isConj h' _

theorem Completes.of_equation (pos : ∀ w, Z.pos (ι w) = WeilReal.pos w)
    (h : ∀ (ρ : Zeros.URep Z) gamma, FactorOf WeilReal.Basic (fun w => ρ.char (ι w)) gamma → ∃ M r, QuaternionForms.HasEquation gamma M r ∧
      (∀ p : Nat.Primes, ∃ χ, FactorOf (QuaternionForms.WeilGroup.Basic p) χ (M p)) ∧ ∀ᶠ p in cofinite, ∀ s : ℂ, 1 < s.re →
        M p s = Complex.exp (∑' j : ℕ+, ρ.char (Fr p ^ (j : ℕ)) / (j : ℕ) * (p : ℂ) ^ (-((j : ℕ) : ℂ) * s)))
    (log : ∀ᶠ p in cofinite, Z.pos (Fr p) = Real.log p) : Completes ι Fr := by
  refine .congr (Fr := fun p => Z.real (Real.log p) * Z.phase (Fr p)) ⟨pos, Completion.of_colours pos (by simp) fun ρ μ s => ?_⟩
    (log.mono fun p e => by rw [← e, Z.real_mul_phase])
  obtain ⟨M, r, eq, usual, e⟩ := h ρ _ s.factorOf
  have l (p) := Completion.norm_root ⟨_, ρ.mem_unitary (Fr p)⟩
  simp only [map_mul, ρ.real, one_mul, ρ.hom_phase]
  refine Completion.of_equation eq (fun p => (usual p).elim fun _ => .of_factorOf) l (e.mono fun p e s k => ?_)
  simp only [e s k, Completion.factor_eq_exp p (l p) (one_pos.trans k), Zeros.URep.char, map_pow, Motives.Induction.trace_pow]

theorem Completes.of_frobenius [Integers.Large L] (h : Completes ι Fr) (f : ∀ᶠ p in cofinite, LanglandsGroupTheory.IsFrobenius N p (Fr p))
    (f' : ∀ᶠ p in cofinite, LanglandsGroupTheory.IsFrobenius N p (Fr' p)) : Completes ι Fr' := h.congr_reps fun π lie => by
  filter_upwards [f, f', LanglandsGroupTheory.eventually_conj N π lie] with p f f' c
  exact (c _ _ f f').elim fun g e => e ▸ π.toMonoidHom.map_isConj (isConj_iff.2 ⟨g, rfl⟩)

theorem IsInfinite.completes [Integers.Large L] (h : IsInfinite N ι) (f : ∀ᶠ p in cofinite, LanglandsGroupTheory.IsFrobenius N p (Fr p)) : Completes ι Fr :=
  h.elim fun _ h => h.2.of_frobenius (.of_forall h.1) f

theorem Completes.isInfinite [Integers.Large L] (h : Completes ι Fr) (f : ∀ᶠ p in cofinite, LanglandsGroupTheory.IsFrobenius N p (Fr p)) : IsInfinite N ι :=
  ⟨_, LanglandsGroupTheory.isFrobenius_frob N, h.of_frobenius f (.of_forall (LanglandsGroupTheory.isFrobenius_frob N))⟩

theorem IsInfinite.exists_conj [Integers.Large L] (h : IsInfinite N ι) (h' : IsInfinite N ι') :
    ∃ g, ∀ u, ι' (toWeil u) = g * ι (toWeil u) * g⁻¹ := h.elim fun _ h => h.2.exists_conj (h'.completes (.of_forall h.1))

theorem IsInfinite.map [Integers.Large L'] (h : IsInfinite N ι) {f} (m : LanglandsGroupTheory.IsMorphism N N' f) : IsInfinite N' (f.comp ι) := by
  obtain ⟨Fr, frob, c⟩ := h
  refine ⟨_, LanglandsGroupTheory.isFrobenius_frob N', (c.map f m.pos).congr_reps fun π lie => (m.frobenius π lie).mono fun p c => ?_⟩
  exact (c _ _ (LanglandsGroupTheory.isFrobenius_frob N' p) (frob p)).elim fun g e => e ▸ π.toMonoidHom.map_isConj (isConj_iff.2 ⟨g, rfl⟩).symm

theorem IsInfinite.pos_toWeil (h : IsInfinite N ι) (u : ℂˣ) : Z.pos (ι (toWeil u)) = Real.log (‖u.1‖ ^ 2) := by
  obtain ⟨_, -, c⟩ := h
  refine (c.pos _).trans (congrArg Real.log (show ‖(u.1 : Quaternion ℝ)‖ ^ 2 = _ from ?_))
  rw [sq, ← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def', Complex.sq_norm, Complex.normSq_apply]; simp [sq]

end FiniteCoverTheory
