import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Statements.Part03
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.CurveMaps.UnipotentGroupLaw

noncomputable section
namespace ProPGrothendieck.CurveTowers
open IntermediateField ProPGrothendieck.SurfaceActionWeightCriterion
open ProPGrothendieck.IR (ContinuousTwistedCocycles TwistedCoboundaries HomologyTrivialStabilizer₂ ActsIrreduciblyOnLayer)
theorem continuous_and_cocycle_of_mem_Zc {V R : Type} [Group V] [TopologicalSpace V] [CommRing R] [TopologicalSpace R] [IsTopologicalRing R] {ψ : V →* R} {c : V → R} (h : c ∈ ContinuousTwistedCocycles ψ) :
    Continuous c ∧ ∀ u v, c (u * v) = c u + ψ u * c v := by
  induction h using Submodule.span_induction with
  | mem _ h => exact h
  | zero => exact ⟨continuous_const, by simp⟩
  | add x y _ _ a b => exact ⟨a.1.add b.1, fun u v => by simp only [Pi.add_apply, a.2, b.2]; ring⟩
  | smul r x _ a => exact ⟨continuous_const.mul a.1, fun u v => by simp only [Pi.smul_apply, smul_eq_mul, a.2]; ring⟩
theorem eq_top_of_matrices_mulVec_mem {K : Type} [Field K] {r : ℕ} (G : (Fin r × Fin r → K) → Prop)
    (H : ∀ (f : MvPolynomial (Fin r × Fin r) K) n, f.IsHomogeneous n → (∀ ρ, G ρ → MvPolynomial.eval ρ f = 0) → f = 0)
    (W : Submodule K (Fin r → K)) (a : Fin r → K) (n : a ≠ 0) (s : ∀ ρ, G ρ → (fun i => ∑ j, ρ (i, j) * a j) ∈ W) : W = ⊤ := by
  by_contra t
  obtain ⟨l, l0, lw⟩ := Submodule.exists_le_ker_of_lt_top W (lt_top_iff_ne_top.2 t)
  have ev : ∀ ρ : Fin r × Fin r → K, MvPolynomial.eval ρ (∑ i, ∑ j, MvPolynomial.C (l (Pi.single i 1) * a j) * MvPolynomial.X (i, j)) = l fun i => ∑ j, ρ (i, j) * a j := fun ρ => by
    rw [LinearMap.pi_apply_eq_sum_univ l]
    simp only [map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X, smul_eq_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [show (fun k => if i = k then (1 : K) else 0) = Pi.single i 1 from funext fun k => by simp [Pi.single_apply, eq_comm]]
    ring
  have z := H _ 1 (MvPolynomial.IsHomogeneous.sum _ _ _ fun i _ => MvPolynomial.IsHomogeneous.sum _ _ _ fun j _ =>
    MvPolynomial.isHomogeneous_C_mul_X (l (Pi.single i 1) * a j) (i, j)) fun ρ g => (ev ρ).trans (lw (s ρ g))
  obtain ⟨j, hj⟩ := Function.ne_iff.1 n
  have hj : a j ≠ 0 := hj
  refine l0 (LinearMap.ext fun v => ?_)
  have := ev fun z => if z.2 = j then v z.1 / a j else 0
  rw [z, map_zero] at this
  rw [LinearMap.zero_apply, this]
  congr 1
  funext i
  simp [hj]
theorem UI_of_UG2 : HyperbolicCurves.NonhyperellipticGaloisAction → LayerIndependenceLemma := by
  intro U p _ Ω _ _ _ Y M h G g6 nh S
  let _ : Algebra ℚ_[p] Ω := ((algebraMap (PadicAlgCl p) Ω).comp (algebraMap ℚ_[p] _)).toAlgebra
  have : IsScalarTower ℚ_[p] (PadicAlgCl p) Ω := .of_algebraMap_eq fun _ => rfl
  obtain ⟨L, li, la, -⟩ := HyperbolicCurves.mu_co Y
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := Fin 12) (β := Fin Y.g ⊕ Fin Y.g) (by simp; omega)
  obtain ⟨ψ, r, c, lc, -, cz, H⟩ := U p Ω Y.Q M h S Y.odd G nh ⟨L ∘ e, li.comp e e.injective, fun _ => la _⟩
  refine ⟨ψ.comp (⊤ : Subgroup Y.Q).subtype, lc.continuous.comp continuous_subtype_val, fun o => ?_, fun W bw wz iv => ?_⟩
  · have o' : ∀ x, ψ x = 1 := fun x => DFunLike.congr_fun o ⟨x, trivial⟩
    have := ((cz 0).1 ⟨continuous_const, by simp⟩).unique (y₁ := (0, 0)) (y₂ := (0, 1)) (by simp) (by simp [o'])
    simp at this
  let T : (Fin r → ℂ_[p]) →ₗ[ℂ_[p]] ((⊤ : Subgroup Y.Q) → ℂ_[p]) := Fintype.linearCombination ℂ_[p] fun i x => c i x
  have tv : ∀ a x, T a x = ∑ i, a i * c i x := fun a x => by simp [T, Fintype.linearCombination_apply]
  let β : (⊤ : Subgroup Y.Q) → ℂ_[p] := fun u => ψ u - 1
  have hb : β ∈ TwistedCoboundaries (ψ.comp (⊤ : Subgroup Y.Q).subtype) := Submodule.subset_span rfl
  have dc : ∀ w ∈ ContinuousTwistedCocycles (ψ.comp (⊤ : Subgroup Y.Q).subtype), ∃ (a : Fin r → ℂ_[p]) (b : ℂ_[p]), w = T a + b • β := fun w o => by
    obtain ⟨o1, o2⟩ := continuous_and_cocycle_of_mem_Zc o
    obtain ⟨a, ha, -⟩ := (cz fun x => w ⟨x, trivial⟩).1 ⟨o1.comp (continuous_id.subtype_mk _), fun x y => o2 ⟨x, trivial⟩ ⟨y, trivial⟩⟩
    exact ⟨a.1, a.2, funext fun x => by rw [Pi.add_apply, tv]; exact ha x⟩
  refine or_iff_not_imp_left.2 fun n => le_antisymm wz ?_
  obtain ⟨w, w1, w2⟩ := SetLike.exists_of_lt (lt_of_le_of_ne bw (Ne.symm n))
  obtain ⟨a, b, rfl⟩ := dc w (wz w1)
  have aw : T a ∈ W := by simpa using W.sub_mem w1 (W.smul_mem b (bw hb))
  have tp := eq_top_of_matrices_mulVec_mem (fun ρ => ∃ (s : Ω ≃ₐ[ℚ_[p]] Ω) (κ : MulAut Y.Q), (∀ x ∈ S, s x = x) ∧ (∀ u : Ge M, ∃ v : Ge M, (∀ x, v.1 (s x) = s (u.1 x)) ∧ h v = κ (h u)) ∧
      (∀ x, κ x * x⁻¹ ∈ (commutator Y.Q).topologicalClosure) ∧ ∀ j, ∃ b, ∀ x, c j (κ x) = ∑ i, ρ (i, j) * c i x + b * (ψ x - 1))
    (fun f n hf o => H f n hf fun s κ ρ a1 a2 a3 a4 => o ρ ⟨s, κ, a1, a2, a3, a4⟩) (W.comap T) a
    (fun o => w2 (by rw [o, map_zero, zero_add]; exact Submodule.smul_mem _ _ hb)) ?_
  · intro w o
    obtain ⟨a, b, rfl⟩ := dc w o
    exact W.add_mem (show a ∈ W.comap T from tp ▸ trivial) (W.smul_mem b (bw hb))
  rintro ρ ⟨s, κ, a1, a2, a3, a4⟩
  choose b hb' using a4
  have := iv (fun y => ⟨κ y, trivial⟩) ⟨⟨κ, ⟨s.toRingEquiv, 1, a1, fun z => s.commutes z, fun u => ?_⟩, fun _ => rfl⟩, fun l hl y => ?_⟩ _ aw
  · have := W.sub_mem this (W.smul_mem (∑ j, a j * b j) (bw hb))
    rw [Submodule.mem_comap]
    convert this using 1
    funext x
    simp only [Pi.sub_apply, Function.comp_apply, tv, hb', Pi.smul_apply, smul_eq_mul, β, mul_add, Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum, mul_assoc, add_sub_cancel_right]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  · obtain ⟨v, v1, v2⟩ := a2 u
    exact ⟨v, v1, by simp [v2]⟩
  · let l' : Y.Q →* Multiplicative ℤ_[p] := l.comp Subgroup.topEquiv.symm.toMonoidHom
    have cl : Continuous l' := hl.comp (continuous_id.subtype_mk _)
    have : κ y * (y : Y.Q)⁻¹ ∈ l'.ker := (commutator Y.Q).topologicalClosure_minimal (Abelianization.commutator_subset_ker l') (isClosed_singleton.preimage cl) (a3 y)
    rw [MonoidHom.mem_ker, map_mul, map_inv, mul_inv_eq_one] at this
    exact this
end ProPGrothendieck.CurveTowers
