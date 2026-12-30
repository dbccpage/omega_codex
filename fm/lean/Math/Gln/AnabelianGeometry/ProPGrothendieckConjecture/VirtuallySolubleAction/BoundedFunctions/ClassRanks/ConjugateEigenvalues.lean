import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.BoundedFunctions.ClassRanks.PointExtension
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.BoundedFunctions.Cocycles.FixedVector

noncomputable section
namespace ProPGrothendieck.VirtuallySolubleAction
open Function Polynomial MatrixRepresentation MonoidAlgebra
open scoped Classical
variable {Γ R S S' Ω k Λ ι ι' : Type} [Monoid Γ] [CommRing R] [CommRing S] [CommRing S'] [Field Ω] [Field k] [Fintype Λ] [Fintype ι] [Fintype ι']
def t0M (δ : Λ → Γ → S) : Prop := ∃ a a' g g', δ a g * δ a' g' ≠ δ a' g * δ a g'
def derivedCharacterRelation (D : Λ → S →+ S) (χ : Γ → S) : Prop := t0M fun a g => D a (χ g)
omit [Monoid Γ] in
theorem t0_m {δ : Λ → Γ → k} : t0M δ ↔ ∃ l m : Λ → k, ∀ α β, (∀ g, ∑ a, (α * l a + β * m a) * δ a g = 0) → α = 0 ∧ β = 0 := by
  refine ⟨fun ⟨a, a', g, g', n⟩ => ⟨Pi.single a 1, Pi.single a' 1, fun α β h => ?_⟩, fun ⟨l, m, h⟩ => by_contra fun n => ?_⟩
  · simp only [add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum, Pi.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true] at h
    exact ⟨mul_right_cancel₀ (sub_ne_zero.2 n) (by linear_combination δ a' g' * h g - δ a' g * h g'), mul_right_cancel₀ (sub_ne_zero.2 n) (by linear_combination δ a g * h g' - δ a g' * h g)⟩
  simp only [t0M, not_exists, not_not] at n
  simp only [add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum] at h
  refine one_ne_zero (h 1 0 fun g => ?_).1
  rw [one_mul, zero_mul, add_zero, ← neg_eq_zero]
  refine (h (∑ a, m a * δ a g) _ fun g' => ?_).2
  rw [neg_mul, add_neg_eq_zero, mul_comm, Finset.sum_mul_sum, Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun a' _ => by linear_combination -(l a * m a') * n a a' g g'
omit [Monoid Γ] [Fintype Λ] in
theorem relation_map_iff_of_injective {δ : Λ → Γ → S} {f : S →+* S'} (i : Injective f) : (t0M fun a g => f (δ a g)) ↔ t0M δ := by simp only [t0M, ← map_mul, i.ne_iff]
omit [Monoid Γ] [Fintype Λ] in
theorem relation_of_relation_map {δ : Λ → Γ → S} (f : S →+* S') (h : t0M fun a g => f (δ a g)) : t0M δ := h.imp fun _ => .imp fun _ => .imp fun _ => .imp fun _ n o => n (by rw [← map_mul, o, map_mul])
theorem exists_dualNumber_hom_of_derivations {π : S →+* S'} {d : Λ → S →+ S'} (h : ∀ a, isDerivationAlong₃ π (d a)) (c : Λ → S') : ∃ e : S →+* DualNumber S', ∀ x, (e x).fst = π x ∧ (e x).snd = ∑ a, c a * d a x := by
  simpa using isDerivationAlong₃.dh (π := π) (d := ∑ a, (AddMonoidHom.mulLeft (c a)).comp (d a)) fun x y => by
    simp only [AddMonoidHom.finsetSum_apply, AddMonoidHom.comp_apply, AddMonoidHom.coe_mulLeft, h _ x y, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
theorem t0_ci {ρ σ : MatrixRepresentation Γ S} {f : S →+* S'} (i : Injective f) (h : (ρ.mp f).ch = (σ.mp f).ch) : ρ.ch = σ.ch := funext fun g => i (by simpa only [ch_mp_apply] using congrFun h g)
theorem matrixRepresentation_map_map (ρ : MatrixRepresentation Γ R) (f : R →+* S) (g : S →+* S') {e} (h : ∀ x, g (f x) = e x) : (ρ.mp f).mp g = ρ.mp e := by obtain rfl : e = g.comp f := RingHom.ext fun x => (h x).symm; rfl
theorem not_derivedCharacterRelation_of_sum [CharZero k] {D : Λ → Ω →+ Ω} (h : ∀ a, isDerivationAlong₃ (.id Ω) (D a)) (j : Ω →+* k) {ρ : ι → MatrixRepresentation Γ Ω} (I : ∀ m, (ρ m).IsAbsolutelyIrreducible₂) (n : ¬ t0M fun a g => ∑ m, j (D a ((ρ m).ch g))) (m) : ¬ derivedCharacterRelation D (ρ m).ch := fun r => by
  obtain ⟨l, l', q⟩ := t0_m.1 ((relation_map_iff_of_injective j.injective).2 r)
  refine n (t0_m.2 ⟨l, l', fun α β o => q α β ?_⟩)
  obtain ⟨e, w⟩ := exists_dualNumber_hom_of_derivations (fun a => (h a).cp j (.id Ω)) fun a => α * l a + β * l' a
  have u := fun m => matrixRepresentation_map_map (ρ m) e (TrivSqZeroExt.fstHom k k k).toRingHom (e := j) fun x => (w x).1
  have := (direction_kills_iff_snd_character_eq_zero (fun m => (ρ m).mp e) _ (fun _ => rfl) (fun m => u m ▸ (I m).mp j) (fun a b o => by rw [u, u] at o; funext g; rw [ch_mp_apply, ch_mp_apply, t0_ci j.injective o]) m).1 fun b b' _ => by
    induction b * b' using induction_linear with
    | single g =>
      have : ((∑ m, ((ρ m).mp e).ch) g).snd = 0 := by
        simp only [Finset.sum_apply, ch_mp_apply, TrivSqZeroExt.snd_sum, w]
        rw [Finset.sum_comm]
        simp only [← Finset.mul_sum]
        exact o g
      rw [semilinearExtension_single, DualNumber.snd_mul, this]
      simp [TrivSqZeroExt.algebraMap_eq_inl]
    | zero => simp
    | add _ _ u v => rw [map_add, TrivSqZeroExt.snd_add, u, v, add_zero]
  simp only [ch_mp_apply, w] at this
  exact this
theorem charpoly_ev_map (ρ : MatrixRepresentation Γ S) (f : R →+* S) (π : S →+* S') (b) : ((ρ.mp π).ev (π.comp f) b).charpoly = (ρ.ev f b).charpoly.map π := by rw [ev_mp]; exact Matrix.charpoly_map ..
theorem t0_e1 [IsAlgClosed k] [CharZero k] {σ ρ : MatrixRepresentation Γ k} (h : σ.ch = ρ.ch) {f : R →+* k} {b μ} (m : (σ.ev f b).charpoly.IsRoot μ) : (ρ.ev f b).charpoly.IsRoot μ :=
  (isRoot_charpoly_of_character_eq_sum (ρ := fun _ : Unit => ρ) (by simpa) f b m).elim fun _ => id
theorem isRoot_map_of_isRoot_map_injective [IsAlgClosed Ω] {j : S →+* Ω} (i : Injective j) {f g : S[X]} (m : f.Monic) (h : ∀ x, (f.map j).IsRoot x → (g.map j).IsRoot x) (π : S →+* k) {μ} (r : (f.map π).IsRoot μ) : (g.map π).IsRoot μ := by
  have : f.map j ∣ (g ^ (f.map j).roots.card).map j := by
    conv_lhs => rw [(IsAlgClosed.splits (f.map j)).eq_prod_roots_of_monic (m.map j)]
    simpa using Multiset.prod_dvd_prod_of_dvd (S := (f.map j).roots) (X - C ·) (fun _ => g.map j) fun a o => dvd_iff_isRoot.2 (h a (isRoot_of_mem_roots o))
  have := r.dvd (Polynomial.map_dvd π ((map_dvd_map j i m).1 this))
  rw [IsRoot, Polynomial.map_pow, eval_pow] at this
  exact (pow_eq_zero_iff'.1 this).1
theorem t0_zd [CharZero Ω] {ρ : ι → MatrixRepresentation Γ Ω} (I : ∀ j, (ρ j).IsAbsolutelyIrreducible₂) (F : (Γ → Ω) → Prop) (f : R →+* Ω) : ∃ b, ∀ u v, ¬ F (ρ u).ch → F (ρ v).ch → IsCoprime ((ρ u).ev f b).charpoly ((ρ v).ev f b).charpoly := by
  obtain ⟨b, h⟩ := t0_k2 I F
  let M (u) : Matrix _ _ (MvPolynomial b.coeff.support Ω) := ∑ g : b.coeff.support, (MvPolynomial.X g : MvPolynomial b.coeff.support Ω) • ((ρ u).r g.1).map MvPolynomial.C
  let P := ∏ u, ∏ v, if ¬ F (ρ u).ch ∧ F (ρ v).ch then resultant (M u).charpoly (M v).charpoly else 1
  have e : ∀ x, MvPolynomial.eval x P ≠ 0 ↔ ∀ u v, ¬ F (ρ u).ch → F (ρ v).ch → IsCoprime (∑ g, x g • (ρ u).r g.1).charpoly (∑ g, x g • (ρ v).r g.1).charpoly := fun x => by
    have : ∀ u, (M u).map (MvPolynomial.eval x) = ∑ g, x g • (ρ u).r g.1 := fun u => by ext; simp [M, Matrix.sum_apply]
    simp only [P, map_prod, Finset.prod_ne_zero_iff, Finset.mem_univ, true_imp_iff, ← and_imp, ← this, Matrix.charpoly_map, ← map_resultant_ne_zero_iff_isCoprime₂ (Matrix.charpoly_monic _) (Matrix.charpoly_monic _)]
    exact forall₂_congr fun u v => by
      split_ifs with o
      exacts [by simp [o], iff_of_true (by simp) fun q => o ⟨q.1, q.2.1⟩]
  have n : MvPolynomial.eval (fun g => b.coeff g.1) P ≠ 0 := (e _).2 fun u v o o' => by
    have : ∀ u, ∑ g : b.coeff.support, b.coeff g • (ρ u).r g = (ρ u).ev (.id Ω) b := fun u => by
      conv_rhs => rw [← sum_coeff_single b]
      simp [Finsupp.sum, Finset.sum_attach _ fun g => b.coeff g • (ρ u).r g]
    rw [this, this, h, h, if_neg o, if_pos o', Matrix.charpoly_zero, Matrix.charpoly_one]
    exact .pow ⟨1, -1, by ring⟩
  obtain ⟨x, m, n⟩ : ∃ x ∈ Set.pi .univ fun _ => Set.range f, MvPolynomial.eval x P ≠ 0 := by
    by_contra! o
    exact n (by rw [MvPolynomial.funext_set (p := P) (q := 0) (fun _ => Set.range f) (fun _ => Set.infinite_of_injective_forall_mem (f := (Nat.cast : ℕ → Ω)) Nat.cast_injective fun n => ⟨n, map_natCast ..⟩) (by simpa using o), map_zero])
  choose y q using fun g => m g trivial
  exact ⟨∑ g, single g.1 (y g), by simpa [q] using (e x).1 n⟩
theorem t0_in [IsNoetherianRing R] [CharZero Ω] [Algebra R Ω] {ρ : ι → MatrixRepresentation Γ Ω} (I : ∀ j, (ρ j).IsAbsolutelyIrreducible₂) {T : Γ → R} (h : algebraMap R Ω ∘ T = ∑ j, (ρ j).ch) (j b) {μ} (r : ((ρ j).ev (algebraMap R Ω) b).charpoly.IsRoot μ) : IsIntegral R μ := by
  obtain ⟨F, f, q⟩ := entries_mem_of_sum_character_mem I
  replace q := q (Submodule.span R F).toAddSubgroup (fun x m g => h ▸ mul_comm x _ ▸ Algebra.smul_def (T g) x ▸ Submodule.smul_mem _ _ (Submodule.subset_span m)) j
  have e : ∀ b r s, (ρ j).ev (algebraMap R Ω) b r s ∈ Submodule.span R F := fun b r s => by
    induction b using induction_linear with
    | single g a => simpa [← Algebra.smul_def] using Submodule.smul_mem _ a (q g r s)
    | _ => simp_all [add_mem]
  rw [IsRoot, Matrix.eval_charpoly, ← Matrix.exists_mulVec_eq_zero_iff] at r
  obtain ⟨v, n, r⟩ := r
  obtain ⟨i, n⟩ := ne_iff.1 n
  have p : ∀ m : ℕ, ((ρ j).ev (algebraMap R Ω) (b ^ m)).mulVec v = μ ^ m • v := fun m => by
    induction m with
    | zero => simp
    | succ m i => rw [pow_succ, map_mul, ← Matrix.mulVec_mulVec, show ((ρ j).ev _ b).mulVec v = μ • v by simpa [Matrix.sub_mulVec, sub_eq_zero, funext_iff, Matrix.mulVec_diagonal, eq_comm] using r, Matrix.mulVec_smul, i, smul_smul, pow_succ']
  refine isIntegral_of_smul_mem_submodule (.span R (Set.range fun m : ℕ => μ ^ m * v i)) (fun o => n (by simpa using o.le (Submodule.subset_span ⟨0, rfl⟩))) (((Submodule.fg_span f).mul (Submodule.fg_span (Set.finite_range v))).of_le (Submodule.span_le.2 ?_)) μ
    fun _ m => (Submodule.span_le (p := Submodule.comap (LinearMap.mulLeft R μ) (.span R (Set.range fun m : ℕ => μ ^ m * v i)))).2 (by rintro _ ⟨m, rfl⟩; exact Submodule.subset_span (Set.mem_range.2 ⟨m + 1, by simp [pow_succ', mul_assoc]⟩)) m
  rintro _ ⟨m, rfl⟩
  exact Set.mem_of_eq_of_mem (congrFun (p m) i).symm (show ∑ s, _ * v s ∈ Submodule.span R F * Submodule.span R (Set.range v) from sum_mem fun s _ => Submodule.mul_mem_mul (e (b ^ m) i s) (Submodule.subset_span (Set.mem_range_self s)))
variable [IsDomain R] [Algebra R Ω] [FaithfulSMul R Ω] [Algebra.IsAlgebraic R Ω]
omit [IsDomain R] in
theorem derivation_eq_of_isAlgebraic [CharZero k] {f : R →+* S} {π : S →+* k} {π' : Ω →+* k} {d d'} (h : isDerivationAlong₃ π d) (h' : isDerivationAlong₃ π' d') (e : ∀ r, π (f r) = π' (algebraMap R Ω r)) (e' : ∀ r, d (f r) = d' (algebraMap R Ω r)) (z : ∀ x, π x = 0 → d x = 0)
    {x y} (o : π x = π' y) : d x = d' y := by
  obtain ⟨g, n, r⟩ := Algebra.IsAlgebraic.isAlgebraic (R := R) y
  exact derivation_eq_of_algebraic_root h h' e e' z (fun x o => by rw [(map_eq_zero π').1 o, map_zero]) o g ((Polynomial.map_ne_zero_iff (f := π'.comp (algebraMap R Ω)) (π'.injective.comp (FaithfulSMul.algebraMap_injective R Ω))).2 n) r
theorem exists_ringHom_extension_of_isAlgClosed [IsAlgClosed k] {e : R →+* k} (i : Injective e) : ∃ π : Ω →+* k, ∀ r, π (algebraMap R Ω r) = e r := by
  let := e.toAlgebra
  have : Module.IsTorsionFree R k := Module.isTorsionFree_iff_algebraMap_injective.2 i
  exact ⟨_, (IsAlgClosed.lift : Ω →ₐ[R] k).commutes⟩
omit [Fintype Λ] in
theorem exists_isRoot_charpoly_conjugate [IsIntegrallyClosed R] [IsNoetherianRing R] [IsAlgClosed Ω] [CharZero Ω] {D : Λ → Ω →+ Ω} (hD : ∀ a, isDerivationAlong₃ (.id Ω) (D a)) {D₀ : Λ → R → R} (c : ∀ a r, D a (algebraMap R Ω r) = algebraMap R Ω (D₀ a r))
    {ρ : ι → MatrixRepresentation Γ Ω} (I : ∀ j, (ρ j).IsAbsolutelyIrreducible₂) {T : Γ → R} (h : algebraMap R Ω ∘ T = ∑ j, (ρ j).ch) (j b) {μ ν} (r : ((ρ j).ev (algebraMap R Ω) b).charpoly.IsRoot μ) (r' : ((minpoly R μ).map (algebraMap R Ω)).IsRoot ν) :
    ∃ i, (derivedCharacterRelation D (ρ i).ch ↔ derivedCharacterRelation D (ρ j).ch) ∧ ((ρ i).ev (algebraMap R Ω) b).charpoly.IsRoot ν := by
  let := FractionRing.liftAlgebra R Ω
  have := (IsFractionRing.comap_isAlgebraic_iff (A := R) (K := FractionRing R) (C := Ω)).1 inferInstance
  have : IsAlgClosure (FractionRing R) Ω := ⟨‹_›, this⟩
  obtain ⟨σ, rfl⟩ := minpoly.exists_algEquiv_of_root' (K := FractionRing R) (this.2.1 μ) (x := ν) (by
    rw [minpoly.isIntegrallyClosed_eq_field_fractions' _ (t0_in I h j b r), aeval_map_algebraMap, aeval_def, eval₂_eq_eval_map]; exact r')
  have s : ∀ r, σ.toRingHom (algebraMap R Ω r) = algebraMap R Ω r := (σ.restrictScalars R).commutes
  obtain ⟨i, e⟩ := t0_mem (fun j => (I j).mp σ.toRingHom) I (funext fun g => by simp only [Finset.sum_apply, ch_mp_apply, ← map_sum]; rw [← Finset.sum_apply, ← h]; exact s _) j
  refine ⟨i, ?_, t0_e1 e.symm ?_⟩
  · rw [derivedCharacterRelation, derivedCharacterRelation, ← relation_map_iff_of_injective (δ := fun a g => D a ((ρ j).ch g)) σ.toRingHom.injective, e]
    exact iff_of_eq (congrArg _ (funext₂ fun a g => derivation_eq_of_isAlgebraic (f := algebraMap R Ω) (hD a) ((hD a).cp σ.toRingHom (.id Ω)) (fun r => (s r).symm) (fun r => by simpa [c] using (s _).symm) (by rintro _ rfl; simp) (ch_mp_apply ..)))
  · rw [← RingHom.ext (f := σ.toRingHom.comp _) s, charpoly_ev_map]
    exact r.map
end ProPGrothendieck.VirtuallySolubleAction
