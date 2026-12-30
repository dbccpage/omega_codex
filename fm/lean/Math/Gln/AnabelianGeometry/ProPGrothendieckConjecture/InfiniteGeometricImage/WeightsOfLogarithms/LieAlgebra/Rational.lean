import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.WeightsOfLogarithms.LieAlgebra.Conjugation
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.WeightsOfLogarithms.LieAlgebra.AdjointSubquotient

noncomputable section
namespace ProPGrothendieck.SO.F
open Filter Topology Module Matrix ProPGrothendieck.VirtuallySolubleAction ProPGrothendieck.MarkedExtensions₂.B
open ProPGrothendieck.SurfaceActionWeightCriterion (ClosedProPSurfaceGroup Ac)
open ProPGrothendieck.SurfaceGroupOuterActions (bc)
variable {p : ℕ} [Fact p.Prime] {Y : ClosedProPSurfaceGroup p} {Z : Ac Y} {n : ℕ} (ρ : Z.E →* Matrix (Fin n) (Fin n) ℚ_[p])
instance gm_fd : FiniteDimensional ℚ_[p] (SenTheoryCharts.Mx (Fin n) ℚ_[p]) := inferInstanceAs (FiniteDimensional ℚ_[p] (Matrix (Fin n) (Fin n) ℚ_[p]))
def gmU (D : Subgroup Z.E) : Submodule ℚ_[p] (Matrix (Fin n) (Fin n) ℚ_[p]) := tangentConeSubmodule (M := SenTheoryCharts.Mx (Fin n) ℚ_[p]) p (ρ.comp D.subtype)
def isMatrixLogarithm (e : Z.E) (A : Matrix (Fin n) (Fin n) ℚ_[p]) : Prop := laL (M := SenTheoryCharts.Mx (Fin n) ℚ_[p]) p (ρ e) A
def conjugationStable (S : Submodule ℚ_[p] (Matrix (Fin n) (Fin n) ℚ_[p])) : Prop := ∀ e, ∀ Y ∈ S, ρ e * Y * ρ e⁻¹ ∈ S
variable {ρ}
theorem gm_lm {e A} (h : isMatrixLogarithm ρ e A) : lm p (bc (ρ e)) = bc A := Tendsto.limUnder_eq ((((continuous_id.matrix_map (continuous_algebraMap ℚ_[p] ℂ_[p])).tendsto _).comp h).congr fun i => by
  show (Algebra.ofId ℚ_[p] ℂ_[p]).mapMatrix (((p : ℚ_[p]) ^ i)⁻¹ • (ρ e ^ p ^ i - 1 : Matrix (Fin n) (Fin n) ℚ_[p])) = _
  rw [map_smul, map_sub, map_one, map_pow, ← algebraMap_smul ℂ_[p], map_inv₀, map_pow, map_natCast]; rfl)
theorem baseChange_smul_algebraMap (s : ℚ_[p]) (A : Matrix (Fin n) (Fin n) ℚ_[p]) : bc (s • A) = algebraMap ℚ_[p] ℂ_[p] s • bc A := Matrix.ext fun _ _ => map_mul (algebraMap ℚ_[p] ℂ_[p]) _ _
theorem gm_i {e X} (a : isMatrixLogarithm ρ e X) (u : IsNilpotent (ρ e - 1)) (v : IsNilpotent (ρ e⁻¹ - 1)) {S} (s : conjugationStable ρ S) (Y) :
    (X * Y - Y * X ∈ S → ρ e * Y * ρ e⁻¹ - Y ∈ S) ∧ (X * (X * Y - Y * X) - (X * Y - Y * X) * X ∈ S → X * Y - Y * X - (ρ e * Y * ρ e⁻¹ - Y) ∈ S) := by
  rw [mul_assoc (ρ e)]
  exact gm_in (M := SenTheoryCharts.Mx (Fin n) ℚ_[p]) (ρ := ρ) a u v (S := S) (fun y m => Set.mem_of_eq_of_mem (mul_assoc (ρ e) y _).symm (s e y m)) Y
variable (c : Continuous ρ) {D : Subgroup Z.E} (d : IsClosed (D : Set Z.E))
include c d
theorem gm_u : (∀ e ∈ D, ∀ A, isMatrixLogarithm ρ e A → A ∈ gmU ρ D) ∧ (∀ A ∈ gmU ρ D, ∃ s : ℚ_[p], s ≠ 0 ∧ ∃ e ∈ D, isMatrixLogarithm ρ e (s • A)) ∧ (D.Normal → conjugationStable ρ (gmU ρ D)) ∧
    (∀ S, conjugationStable ρ S → ∀ A ∈ gmU ρ D, ∀ Y ∈ S, A * Y - Y * A ∈ S) ∧ ((∀ e ∈ D, ∃ A, isMatrixLogarithm ρ e A) → ul ρ D = matrixScalarExtension (gmU ρ D)) := by
  have : CompactSpace D := isCompact_iff_compactSpace.1 d.isCompact
  have a : ∀ e ∈ D, ∀ A, isMatrixLogarithm ρ e A → A ∈ gmU ρ D := fun e m A h => log_mem_tangentCone (M := SenTheoryCharts.Mx (Fin n) ℚ_[p]) (ρ := ρ.comp D.subtype) (c.comp continuous_subtype_val) (x := ⟨e, m⟩) h
  have b : ∀ A ∈ gmU ρ D, ∃ s : ℚ_[p], s ≠ 0 ∧ ∃ e ∈ D, isMatrixLogarithm ρ e (s • A) := fun A m => by
    obtain ⟨s, x, s0, -, h⟩ := exists_log_eq_smul_of_mem_tangentConeSubmodule (M := SenTheoryCharts.Mx (Fin n) ℚ_[p]) (ρ := ρ.comp D.subtype) (c.comp continuous_subtype_val) m
    exact ⟨s, s0, x, x.2, h⟩
  refine ⟨a, b, fun _ e y m => Set.mem_of_eq_of_mem (mul_assoc _ _ _) (gm_st (M := SenTheoryCharts.Mx (Fin n) ℚ_[p]) (ρ := ρ) c D e y m), fun S s A m y o =>
    commutator_mem_of_mem_tangentCone (M := SenTheoryCharts.Mx (Fin n) ℚ_[p]) (ρ := ρ) c D (S := S) (fun e y m => Set.mem_of_eq_of_mem (mul_assoc (ρ e) y _).symm (s e y m)) m o, fun h => le_antisymm (Submodule.span_le.2 ?_) (gm_le fun A m => ?_)⟩
  · rintro _ ⟨e, m, rfl⟩
    obtain ⟨A, k⟩ := h e m
    exact Set.mem_of_eq_of_mem (gm_lm k) (baseChange_mem_matrixScalarExtension (a e m A k))
  · obtain ⟨s, s0, e, o, k⟩ := b A m
    rw [← Submodule.smul_mem_iff _ ((map_ne_zero (algebraMap ℚ_[p] ℂ_[p])).2 s0), ← baseChange_smul_algebraMap, ← gm_lm k]
    exact Submodule.subset_span ⟨e, o, rfl⟩
omit c d
theorem gm_holds : LogsModBracketsAndInner := by
  intro p _ Y Z 𝓦 Θ _ ⟨⟨I, mI⟩, nt, w, a⟩ n ρ P c kr un
  have D1 : ∀ J ∈ 𝓦, ∀ e ∈ P, e ∈ J → Z.pr e = 1 → e ∈ GeometricInertiaClosure 𝓦 P := fun J m e x y z => Subgroup.le_topologicalClosure _ (Subgroup.subset_closure ⟨x, z, J, m, y⟩)
  have D2 : GeometricInertiaClosure 𝓦 P ≤ Z.pr.ker := Subgroup.topologicalClosure_minimal _ ((Subgroup.closure_le _).2 fun e m => m.2.1) (isClosed_singleton.preimage Z.con.2.2)
  have D3 : (GeometricInertiaClosure 𝓦 P).Normal := @Subgroup.is_normal_topologicalClosure _ _ _ _ _ ⟨fun x m g => by
    refine Subgroup.mem_comap (f := (MulAut.conj g).toMonoidHom).1 ((Subgroup.closure_le _).2 ?_ m)
    exact fun e ⟨k, l, J, o, q⟩ => Subgroup.subset_closure ⟨P.isNormal'.conj_mem _ k g, by simp [l], _, (w J o).2.2.1 g, e, q, rfl⟩⟩
  have D4 : ∀ᶠ q in 𝓝 1, Z.j q ∈ GeometricInertiaClosure 𝓦 P := mem_of_superset (Z.con.1.tendsto' 1 1 (map_one _) (P.isOpen.mem_nhds P.one_mem)) fun q m => D1 I mI _ m ((w I mI).2.1 ⟨q, rfl⟩) (Z.inn 1 q).2
  obtain ⟨u1, u2, u3, u4, u5⟩ := gm_u c (D := GeometricInertiaClosure 𝓦 P) (Subgroup.isClosed_topologicalClosure _)
  obtain ⟨t1, -, t3, t4, t5⟩ := gm_u c (D := Z.j.range) (isCompact_range Z.con.1).isClosed
  generalize GeometricInertiaClosure 𝓦 P.toSubgroup = D at *
  have lg : ∀ e ∈ D, ∃ A, isMatrixLogarithm ρ e A := fun e m => exists_log_of_tendsto_pow_one (M := SenTheoryCharts.Mx (Fin n) ℚ_[p]) (tendsto_pow_prime_pow_of_unipotent (M := SenTheoryCharts.Mx (Fin n) ℚ_[p]) (un e m))
  rw [u5 lg, t5 fun e m => (k_lm c kr ((w I mI).2.2.2.1 e ((w I mI).2.1 m)).1).imp fun _ h => h.1]
  replace u3 := u3 D3
  replace t3 := t3 ⟨by rintro _ ⟨q, rfl⟩ g; exact ⟨_, (Z.inn g q).1⟩⟩
  generalize gmU ρ D = u at *
  generalize gmU ρ Z.j.range = t at *
  have cj : ∀ e A B, ρ e * (A * B - B * A) * ρ e⁻¹ = ρ e * A * ρ e⁻¹ * (ρ e * B * ρ e⁻¹) - ρ e * B * ρ e⁻¹ * (ρ e * A * ρ e⁻¹) := fun e A B => by simp only [← gm_ap (p := p), map_sub, gm_mu]
  let k := t ⊔ .span ℚ_[p] {C | ∃ A ∈ u, ∃ B ∈ u, C = A * B - B * A}
  have k1 : ∀ A ∈ u, ∀ B ∈ u, A * B - B * A ∈ k := fun A x B y => Submodule.mem_sup_right (Submodule.subset_span ⟨A, x, B, y, rfl⟩)
  have k2 : conjugationStable ρ k := fun e y m => gm_ap (p := p) ρ e y ▸ (sup_le (c := k.comap (conjugationRepresentation p ρ e)) (fun A x => show conjugationRepresentation p ρ e A ∈ k by rw [gm_ap]; exact Submodule.mem_sup_left (t3 e A x)) (Submodule.span_le.2 (by
    rintro _ ⟨A, x, B, y, rfl⟩; exact show conjugationRepresentation p ρ e _ ∈ k by rw [gm_ap, cj]; exact k1 _ (u3 e A x) _ (u3 e B y))) m :)
  let nr (S : Submodule ℚ_[p] (Matrix (Fin n) (Fin n) ℚ_[p])) := ⨅ A ∈ S, S.comap (LinearMap.mulLeft ℚ_[p] A - LinearMap.mulRight ℚ_[p] A)
  have n1 : ∀ S y, y ∈ nr S ↔ ∀ A ∈ S, A * y - y * A ∈ S := fun S y => by simp [nr]
  have n2 : ∀ S, conjugationStable ρ S → conjugationStable ρ (nr S) ∧ Θ _ ρ ∈ matrixScalarExtension (nr S) := fun S s => ⟨fun e y m => (n1 _ _).2 fun A x => by
    have := s e _ ((n1 _ _).1 m _ (s e⁻¹ A x))
    rwa [cj, show ρ e * (ρ e⁻¹ * A * ρ e⁻¹⁻¹) * ρ e⁻¹ = A by rw [← gm_ap (p := p), ← gm_ap (p := p), ← End.mul_apply, ← map_mul, mul_inv_cancel, map_one, End.one_apply]] at this, fun τ => (n1 _ _).2 fun A x => by
    obtain ⟨_, _, _, _, -, -, -, -, -, h⟩ := gm_ad nt c S S s s
    have := neg_mem ((h _ (baseChange_mem_matrixScalarExtension x)).1 τ)
    rwa [sub_map_dual, baseChange_mul_map_dual, gm_tr, neg_sub] at this⟩
  have n3 : u ≤ nr u ⊓ nr t := fun y m => ⟨(n1 _ _).2 fun A x => u4 u u3 A x y m, (n1 _ _).2 fun A x => neg_sub (y * A) _ ▸ neg_mem (u4 t t3 y m A x)⟩
  have n4 : matrixScalarExtension u ≤ matrixScalarExtension (nr u ⊓ nr t) := fun _ h τ => n3 (h τ)
  have n5 : Θ _ ρ ∈ matrixScalarExtension (nr u ⊓ nr t) := fun τ => ⟨(n2 u u3).2 τ, (n2 t t3).2 τ⟩
  have i1 : ∀ e ∈ D, ∀ y ∈ u, ρ e * y * ρ e⁻¹ - y ∈ k := fun e m y o => (lg e m).elim fun X h => (gm_i h (un e m) (un _ (inv_mem m)) k2 y).1 (k1 _ (u1 e m X h) y o)
  have i0 : ∀ e ∈ Z.κ.ker, ∀ y, ρ e * y * ρ e⁻¹ - y ∈ k := fun e m y => by rw [show ρ e = 1 from kr m, show ρ e⁻¹ = 1 from kr (inv_mem m), one_mul, mul_one, sub_self]; exact k.zero_mem
  obtain ⟨v, ν, φ, ψ, a1, a2, a3, a4, -, a6⟩ := gm_ad nt c (nr u ⊓ nr t) k (fun e y m => ⟨(n2 u u3).1 e y m.1, (n2 t t3).1 e y m.2⟩) k2
  obtain ⟨m, μ, -, π, b1, -, -, b4, b5, b6⟩ := gm_ad nt c u k u3 k2
  replace a := (a v ν ⟨a1, fun e o => a4 e fun y _ => i0 e o y, D4.mono fun q o => a4 _ fun y x => (lg _ o).elim fun X h => Submodule.mem_sup_left
    ((gm_i h (un _ o) (un _ (inv_mem o)) t3 y).1 ((n1 _ _).1 x.2 _ (t1 _ ⟨q, rfl⟩ X h)))⟩).2.1 (u.map φ) ⟨by
      rintro e _ ⟨y, o, rfl⟩; exact ⟨_, u3 e y o, (a2 y (n3 o)).1 e⟩, fun J o => mem_of_superset (P.isOpen.mem_nhds P.one_mem) fun e x y z q => by
      have g := D1 J o e x y z
      obtain ⟨X, h⟩ := lg e g
      constructor
      · obtain ⟨y, l, rfl⟩ := a3 q
        exact ⟨_, (gm_i h (un e g) (un _ (inv_mem g)) u3 y).1 ((n1 _ _).1 l.1 _ (u1 e g X h)), by rw [map_sub, (a2 y l).1]⟩
      rintro ⟨y, l, rfl⟩
      rw [← (a2 y (n3 l)).1, ← sub_eq_zero, ← map_sub]
      exact (a2 _ (n3 (sub_mem (u3 e y l) l))).2.2 (i1 e g y l)⟩
  refine ⟨m, μ, π ∘ₗ (matrixScalarExtension u).subtype, ⟨b1, fun e o => b4 e fun y _ => i0 e o y, D4.mono fun q o => b4 _ (i1 _ o)⟩, fun e o => b4 _ (i1 _ o), fun y => (b5 y).elim fun X h => ⟨⟨X, h.1⟩, h.2⟩,
    ext_of_mulVec_single fun i => ?_, fun e A B h => ?_, fun A B => commutator_mem_matrixScalarExtension (u4 u u3) A.2 B.2, fun A => (b6 _ A.2).2.2.2.trans (SetLike.ext_iff.1 (le_antisymm (gm_le fun C h => ?_) (sup_le (a := matrixScalarExtension t) (fun _ h τ => Submodule.mem_sup_left (h τ)) (Submodule.span_le.2 ?_))) _)⟩
  · obtain ⟨X, h, q⟩ := b5 (Pi.single i 1)
    rw [← q, zero_mulVec]
    refine gm_le (T := LinearMap.ker ((Θ _ μ ^ 2 * (Θ _ μ - 1)).mulVecLin ∘ₗ π)) (fun A x => ?_) h
    obtain ⟨s, s0, e, g, h⟩ := u2 A x
    rw [← Submodule.smul_mem_iff _ ((map_ne_zero (algebraMap ℚ_[p] ℂ_[p])).2 s0), ← baseChange_smul_algebraMap]
    have x := u1 e g _ h
    generalize s • A = X at h x
    have y0 : Θ _ ν *ᵥ ψ (Θ _ ρ) = 0 := by rw [← (a6 _ n5).2.1, sub_self, map_zero]
    have x0 := baseChange_mem_matrixScalarExtension x
    have x1 := (b6 _ x0).1
    have x2 := (b6 _ x1).1
    have x3 := (b6 _ x2).1
    have y1 : ψ (bc X * Θ _ ρ - Θ _ ρ * bc X - (bc (ρ e) * Θ _ ρ * bc (ρ e⁻¹) - Θ _ ρ)) = 0 := (a6 _ (sub_mem (neg_sub (Θ _ ρ * bc X) _ ▸ neg_mem (n4 x1)) (sub_mem (fun τ => by
      rw [gm_tr, baseChange_mul_map_dual]; exact ⟨(n2 u u3).1 e _ (n5 τ).1, (n2 t t3).1 e _ (n5 τ).2⟩) n5))).2.2.2.2 fun τ => by
        rw [sub_map_dual, sub_map_dual, sub_map_dual, baseChange_mul_map_dual, gm_tr, gm_tr, baseChange_mul_map_dual]
        exact (gm_i h (un e g) (un _ (inv_mem g)) k2 _).2 (k1 _ x _ ((n1 _ _).1 (n5 τ).1 _ x))
    rw [← neg_sub (Θ _ ρ * bc X), map_sub, map_neg, map_sub ψ (_ * _ * _), (a6 _ n5).2.2.1, sub_eq_zero, eq_sub_iff_add_eq] at y1
    have := a e _ (D2 g) y0
    rw [← mulVec_mulVec, ← mulVec_mulVec, ← y1, mulVec_add, y0, add_zero, mulVec_neg, mulVec_neg, neg_eq_zero, sub_mulVec, one_mulVec, ← (a6 _ (n4 x1)).2.1, ← (a6 _ (n4 x2)).2.1, ← map_sub] at this
    have := (b6 _ (sub_mem x3 x2)).2.2.2.2 ((a6 _ (n4 (sub_mem x3 x2))).2.2.2.1 this)
    rw [map_sub, (b6 _ x2).2.1, (b6 _ x1).2.1, (b6 _ x0).2.1] at this
    show (Θ _ μ ^ 2 * (Θ _ μ - 1)) *ᵥ π (bc X) = 0
    rwa [mul_sub_one, sq, sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec]
  · refine (congrArg π ?_).trans ((b6 _ A.2).2.2.1 e)
    rw [← h, mul_assoc, ← Matrix.map_mul, ← map_mul, mul_inv_cancel, map_one, Matrix.map_one _ (map_zero _) (map_one _), mul_one]; rfl
  · refine sup_le (c := (Submodule.restrictScalars ℚ_[p] (matrixScalarExtension t ⊔ .span ℂ_[p] {C | ∃ A B : matrixScalarExtension u, C = ⁅A.1, B.1⁆})).comap (Algebra.ofId ℚ_[p] ℂ_[p]).mapMatrix.toLinearMap) (fun A x => ?_) (Submodule.span_le.2 ?_) h
    · exact Submodule.mem_sup_left (S := matrixScalarExtension t) (baseChange_mem_matrixScalarExtension x)
    rintro _ ⟨A, x, B, y, rfl⟩
    refine Submodule.mem_sup_right (S := matrixScalarExtension t) (Submodule.subset_span ⟨⟨_, baseChange_mem_matrixScalarExtension x⟩, ⟨_, baseChange_mem_matrixScalarExtension y⟩, ?_⟩)
    rw [AlgHom.toLinearMap_apply, map_sub, map_mul, map_mul]; rfl
  rintro _ ⟨A, B, rfl⟩
  exact commutator_mem_matrixScalarExtension k1 A.2 B.2
end ProPGrothendieck.SO.F
