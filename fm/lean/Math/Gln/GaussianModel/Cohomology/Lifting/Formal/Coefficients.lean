import Gln.GaussianModel.Cohomology.Lifting.Defs
import Gln.GaussianModel.Cohomology.Lifting.Formal.Cokernel
import Gln.GaussianModel.Cohomology.Lifting.DeFinetti.Main

noncomputable section
namespace GaussianCohomology.Lift
open RamanujanBound Variety TensorProduct Function Filter GaussianFoundations GaussianFoundations.Laurent
open scoped PowerSeries
variable {k Λ N : Type} [Field k] {X : Variety k} [Ring Λ] [Algebra k Λ] [Ring N] [Algebra k N]

variable (X) in
abbrev onSeries (ρ : Λ →ₐ[k] N) : X.A ⊗[k] Λ⟦X⟧ →+* X.A ⊗[k] N⟦X⟧ := (Arrow.of (.id X) (PowerSeries.mapAlgHom ρ)).ring

def coefficient (f : X.A →ₗ[k] k) (l : ℕ) : X.A ⊗[k] Λ⟦X⟧ →ₗ[k] Λ := lift (f.smulRight ((PowerSeries.coeff (R := Λ) l).restrictScalars k))

@[simp] theorem coefficient_tmul (f : X.A →ₗ[k] k) (l a) (p : Λ⟦X⟧) : coefficient f l (a ⊗ₜ p) = f a • p.coeff l := rfl

theorem coefficient_map (ρ : Λ →ₐ[k] N) (f l z) : coefficient f l (onSeries X ρ z) = ρ (coefficient f l z) :=
  z.inductionOn (by simp [PowerSeries.mapAlgHom_apply]) (by simp +contextual)

theorem onSeries_eqn (ρ : Λ →ₐ[k] N) (S : X.System (Fin 2)) : onSeries X ρ (S.eqn .X) = S.eqn .X := by simp [System.eqn, PowerSeries.mapAlgHom_apply]

theorem eq_zero_of_coefficients {z : X.A ⊗[k] Λ⟦X⟧} (h : ∀ f l, coefficient f l z = 0) : z = 0 := by
  classical
  let b := Module.Free.chooseBasis k X.A
  exact (equivFinsuppOfBasisLeft b).map_eq_zero_iff.1 <| Finsupp.ext fun i => PowerSeries.ext fun l =>
    .trans (z.inductionOn (motive := fun z => (equivFinsuppOfBasisLeft b z i).coeff l = coefficient (b.coord i) l z) (by simp) (by simp +contextual)) (h (b.coord i) l)

theorem exists_quotient {S : X.System (Fin 2)} {g n} {z : X.A ⊗[k] Λ⟦X⟧} (m : z ∈ X.O.timesDeg _ g) (h : ∃ u v, z = S.eqn .X * u + 1 ⊗ₜ (.X ^ n) * v) :
    ∃ u ∈ X.O.timesDeg Λ⟦X⟧ (g - S.deg), ∀ f, ∀ l < n, coefficient f l (z - S.eqn .X * u) = 0 := by
  obtain ⟨u, v, e⟩ := h
  let π (g) : X.A ⊗[k] Λ⟦X⟧ →ₗ[k] X.A ⊗[k] Λ⟦X⟧ := (X.O.proj g).rTensor _
  have a : π g z = z := Mod.times_induction (M := X.O) m (fun _ m _ => by simp [π, X.O.proj_of_mem m]) (by simp +contextual)
  have b : S.eqn .X * π (g - S.deg) u = π g (S.eqn .X * u) := u.inductionOn (fun a _ => by
    simp [π, System.eqn, sub_mul, show ∀ i, X.O.proj g (S.val i * a) = _ from fun i => X.O.proj_smul (S.mem i) g a]) (by simp +contextual [mul_add])
  refine ⟨π (g - S.deg) u, u.inductionOn (fun a _ => Mod.tmul_mem_times (X.O.proj_mem _ a) _) fun x y p q => (π _).map_add x y ▸ add_mem p q, fun f l lt => ?_⟩
  rw [b, ← a, ← map_sub, e, add_sub_cancel_left]
  exact v.inductionOn (by simp [π, PowerSeries.coeff_X_pow_mul', lt.not_ge]) (by simp +contextual [mul_add])

theorem exists_universal [X.Projective] {I : Type} (δ : I → X.G) : ∃ (W : Type) (_ : Ring W) (_ : Algebra k W) (z : I → X.A ⊗[k] W⟦X⟧), (∀ i, z i ∈ X.O.timesDeg _ (δ i)) ∧
    ∀ (Λ : Type) [Ring Λ] [Algebra k Λ] (y : I → X.A ⊗[k] Λ⟦X⟧), (∀ i, y i ∈ X.O.timesDeg _ (δ i)) → ∃ ρ : W →ₐ[k] Λ, ∀ i, onSeries X ρ (z i) = y i := by
  choose n x span using fun i => Submodule.fg_iff_exists_fin_generating_family.1 (X.fg_deg (δ i))
  refine ⟨FreeAlgebra k (Σ i, Fin (n i) × ℕ), inferInstance, inferInstance, fun i => ∑ s, x i s ⊗ₜ .mk fun l => FreeAlgebra.ι k ⟨i, s, l⟩,
    fun i => sum_mem fun s _ => Mod.tmul_mem_times (M := X.O) ((span i).le (Submodule.subset_span ⟨s, rfl⟩)) _, fun Λ _ _ y m => ?_⟩
  have ex i : ∃ c : Fin (n i) → Λ⟦X⟧, ∑ s, x i s ⊗ₜ c s = y i := Mod.times_induction (M := X.O) (m i)
    (fun a m p => let ⟨c, e⟩ := (Submodule.mem_span_range_iff_exists_fun k).1 ((span i).ge m); ⟨(c · • p), by simp [← e, sum_tmul, smul_tmul]⟩)
    fun _ _ ⟨c, p⟩ ⟨d, q⟩ => ⟨c + d, by simp [← p, ← q, tmul_add, Finset.sum_add_distrib]⟩
  choose c e using ex
  refine ⟨FreeAlgebra.lift k fun a => (c a.1 a.2.1).coeff a.2.2, fun i => ?_⟩
  rw [← e, map_sum]
  exact Finset.sum_congr rfl fun s _ => (Arrow.ring_tmul ..).trans (congrArg _ (by ext; simp [PowerSeries.mapAlgHom_apply]))

variable (Λ) in
theorem exists_corank (V : Type) [AddCommGroup V] [Module Λ V] [Module.FinitePresentation Λ V] : ∃ (m n : ℕ) (A : Matrix (Fin m) (Fin n) Λ),
    ∀ (N : Type) [Ring N] [Norm N] [Neumann N] (φ : Λ →+* N), mrank (A.map φ) = n - rdim N (Induced φ V) := by
  obtain ⟨n, π, s⟩ := Module.Finite.exists_fin' Λ V
  obtain ⟨m, A, e⟩ := Submodule.fg_iff_exists_fin_generating_family.1 (Module.FinitePresentation.fg_ker π s)
  refine ⟨m, n, .of A, fun N _ _ _ φ => ?_⟩
  have free n := (IsInduced.self φ).pow (Fin n)
  have := linearMapRealRank_add_of_exact <| (free m).right_exact (f := (Matrix.of A).vecMulLinear) (f' := ((Matrix.of A).map φ).vecMulLinear) (free n) (isInduced_of φ V)
    (fun v => funext fun i => (φ.map_vecMul _ v i).symm) ((free n).map_apply π) (LinearMap.exact_iff.2 (e.symm.trans (range_vecMulLinear _).symm)) s
  rw [show linearMapRealRank ((free n).map _ π) = _ from realModuleDim_congr (.ofTop _ (LinearMap.range_eq_top.2 ((free n).surjective (isInduced_of φ V) ((free n).map_apply π) s)))] at this
  exact eq_sub_of_add_eq (this.trans (by simp))

variable {R W : Type} [OpField R] [Algebra k R] [Ring W] [Algebra k W]

theorem exists_ext_forced (A : ℕ → ∀ N : NeumannAlg k, (R ⊗[k] W →+* N) → Prop) (h : ∀ (Λ : NeumannAlg k) (j : R →ₐ[k] Λ), DeFinettiTheory.Tame j → ∀ l,
      ∃ (N : NeumannAlg k) (Q : Pairing k Λ W N), A l N (Q.comap j (.id k W)).both) :
    ∃ (E : Ext k R) (ρ : W →ₐ[k] E) (φ : R ⊗[k] W →+* E), (∀ r w, φ (r ⊗ₜ w) = (Pairing.sites k E).right (E.emb r) * (Pairing.sites k E).left (ρ w)) ∧
      ∀ {m n} (d : Matrix (Fin m) (Fin n) (R ⊗[k] W)) r, (∀ᶠ l in atTop, ∀ N ψ, A l N ψ → mrank (d.map ψ) = r) → mrank (d.map φ) = r := by
  obtain ⟨E, ρ, H⟩ := exists_ext_of_tame (I := {z : (Σ m n, Matrix (Fin m) (Fin n) (R ⊗[k] W)) × ℝ // ∀ᶠ l in atTop, ∀ N ψ, A l N ψ → mrank (z.1.2.2.map ψ) = z.2})
    (·.1.1.2.2) (·.1.2) fun Λ j t F => let ⟨l, e⟩ := ((eventually_all_finset F).2 fun i _ => i.2).exists; let ⟨N, Q, a⟩ := h Λ j t l; ⟨N, Q, fun i m => e i m _ _ a⟩
  obtain ⟨e, a, b⟩ : ∃ e : Site ↪ Site, TestsBoundedBy.even.trans e = TestsBoundedBy.odd ∧ TestsBoundedBy.odd.trans e = TestsBoundedBy.even :=
    let j : Site ⊕ Site ↪ Site := ⟨_, TestsBoundedBy.even.injective.sumElim TestsBoundedBy.odd.injective (Set.disjoint_range_iff.1 disjoint_even_odd)⟩
    ⟨Equiv.Perm.viaEmbedding (.sumComm ..) j, DFunLike.ext _ _ fun s => Equiv.Perm.viaEmbedding_apply _ j (.inl s), DFunLike.ext _ _ fun s => Equiv.Perm.viaEmbedding_apply _ j (.inr s)⟩
  exact ⟨E, ρ, (copyAlg k E e).comp ((Pairing.sites k E).comap E.emb.alg ρ).both, by simp [Pairing.sites, copyAlg, ClassSpace.copyAlong_twice, a, b],
    fun d r h => (mrank_map (d.map _) (copyAlg k E e)).trans (H ⟨⟨⟨_, _, d⟩, r⟩, h⟩)⟩

theorem exists_factor_functional {A B : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup B] [NormedSpace ℝ B] (μ : A →ₗ[ℝ] ℝ) (T : A →ₗ[ℝ] B)
    (h : ∀ x, |μ x| ≤ ‖T x‖) : ∃ ν : B →L[ℝ] ℝ, ‖ν‖ ≤ 1 ∧ ∀ x, ν (T x) = μ x := by
  have le : T.ker ≤ μ.ker := fun x (z : _ = _) => by simpa [z] using h x
  obtain ⟨f, e⟩ : ∃ f : T.range →ₗ[ℝ] ℝ, ∀ x m, f ⟨T x, m⟩ = μ x :=
    ⟨T.ker.liftQ μ le ∘ₗ T.quotKerEquivRange.symm, fun x m => congrArg (T.ker.liftQ μ le) (T.quotKerEquivRange_symm_apply_image x m)⟩
  obtain ⟨ν, a, b⟩ := exists_extension_norm_eq _ (f.mkContinuous 1 (by rintro ⟨_, x, rfl⟩; exact (congrArg abs (e x _)).trans_le ((h x).trans (one_mul _).ge)))
  exact ⟨ν, b.trans_le (f.mkContinuous_norm_le zero_le_one _), fun x => (a ⟨_, x, rfl⟩).trans (e ..)⟩

end GaussianCohomology.Lift
