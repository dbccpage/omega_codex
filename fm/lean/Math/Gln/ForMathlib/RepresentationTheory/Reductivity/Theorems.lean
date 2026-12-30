import Gln.ForMathlib.RepresentationTheory.Reductivity.Proof.Coefficients
import Gln.ForMathlib.RepresentationTheory.Reductivity.Proof.Lie

open Module LieAlgebra

namespace Science.ChevalleyTensorSemisimple

attribute [local instance 100] LieRing.ofAssociativeRing

variable {k G V T : Type*} [Field k] [Group G] [AddCommGroup V] [Module k V]
  [AddCommGroup T] [Module k T] [FiniteDimensional k V] [FiniteDimensional k T]
  {π : Representation k G V} {ρ : Representation k G T}

omit [FiniteDimensional k V] [FiniteDimensional k T] in
theorem Semisimple.prod (hπ : π.IsSemisimpleRepresentation) (hρ : ρ.IsSemisimpleRepresentation) :
    (π.prod ρ).IsSemisimpleRepresentation := semisimple_iff.2 fun W hW => by
  obtain ⟨A, hA, a⟩ := semisimple_iff.1 hπ (W.comap (LinearMap.inl k V T)) fun g v hv => by simpa using hW g _ hv
  obtain ⟨B, hB, b⟩ := semisimple_iff.1 hρ (W.map (LinearMap.snd k V T)) (by
    rintro g _ ⟨w, hw, rfl⟩
    exact ⟨_, hW g w hw, rfl⟩)
  refine ⟨A.prod B, fun g w hw => ⟨hA g _ hw.1, hB g _ hw.2⟩, Submodule.disjoint_def.2 fun w hw h => ?_,
    codisjoint_iff.2 (eq_top_iff.2 fun w _ => ?_)⟩
  · have h2 : w.2 = 0 := Submodule.disjoint_def.1 b.disjoint _ ⟨w, hw, rfl⟩ h.2
    have h1 : w.1 = 0 := Submodule.disjoint_def.1 a.disjoint _ (by
      change (w.1, (0 : T)) ∈ W
      rwa [← h2]) h.1
    exact Prod.ext h1 h2
  · obtain ⟨_, ⟨u, hu, rfl⟩, y, hy, e⟩ := Submodule.mem_sup.1 (b.sup_eq_top.ge (Submodule.mem_top (x := w.2)))
    obtain ⟨c, hc, x, hx, e'⟩ := Submodule.mem_sup.1 (a.sup_eq_top.ge (Submodule.mem_top (x := w.1 - u.1)))
    refine Submodule.mem_sup.2 ⟨u + (c, 0), W.add_mem hu hc, (x, y), ⟨hx, hy⟩, Prod.ext ?_ ?_⟩
    · simp [add_assoc, e']
    · simpa using e

theorem Semisimple.dual (hπ : π.IsSemisimpleRepresentation) :
    π.dual.IsSemisimpleRepresentation := semisimple_iff.2 fun W hW => by
  obtain ⟨C, hC, hc⟩ := semisimple_iff.1 hπ W.dualCoannihilator fun g w hw => by
    rw [Submodule.mem_dualCoannihilator] at hw ⊢
    intro ξ hξ
    have : ξ (π g⁻¹⁻¹ w) = 0 := hw _ (hW g⁻¹ ξ hξ)
    rwa [inv_inv] at this
  refine ⟨C.dualAnnihilator, fun g ξ hξ => ?_, ?_⟩
  · rw [Submodule.mem_dualAnnihilator] at hξ ⊢
    exact fun w hw => hξ _ (hC _ w hw)
  · simpa [Subspace.dualCoannihilator_dualAnnihilator_eq] using Subspace.isCompl_dualAnnihilator hc

variable [IsAlgClosed k] [CharZero k]

theorem exists_invariant {π : Representation k G V} (hπ : π.IsSemisimpleRepresentation)
    {ρ : Representation k G T} (hρ : HasCoeffsIn ρ (coeffAlgebra π)) (f : Module.Dual k T) (hf : ∀ g t, f (ρ g t) = f t) (h0 : f ≠ 0) :
    ∃ t, f t ≠ 0 ∧ ∀ g, ρ g t = t := by
  classical
  have := finiteDimensional_invariantDerivations (π := π)
  have a1 := fun z (hz : z ∈ radical k (invariantDerivations π)) => radical_action hπ (differentialHom (hasCoeffsIn_self π))
    (differential_mem _) (fun g D => ⟨conj g D, differential_conj _ g D⟩) hz
  have a2 := fun z (hz : z ∈ radical k (invariantDerivations π)) => radical_action (Semisimple.dual hπ)
    (differentialHom (hasCoeffsIn_dual_self π))
    (differential_mem _) (fun g D => ⟨conj g D, differential_conj _ g D⟩) hz
  obtain ⟨t, ht, ht'⟩ := lie_exists_invariant
    (fun z hz x => invariantDerivation_eq_zero _ ((a1 z hz).1 x) ((a2 z hz).1 x)) (differentialHom hρ)
    (fun z hz w hw => eq_of_coefficient hρ fun ξ => by
      rw [differentialHom_apply, ← apply_coefficient, map_zero]
      refine eq_zero_of_sq _ (iSup_eigenspace_eq_top z (a1 z hz).2 (a2 z hz).2) _ ?_
      change z.1 (z.1 _) = 0
      rw [apply_coefficient, apply_coefficient, show differential hρ z (differential hρ z w) = 0 from hw]; simp)
    f (fun D w => by
      have : coefficient hρ w f = algebraMap k _ (f w) := Subtype.ext (funext fun g => hf g w)
      rw [differentialHom_apply, apply_differential, this, Derivation.map_algebraMap]; rfl) h0
  have fin := finite_orbit hρ ht'
  refine ⟨∑ s ∈ fin.toFinset, s, ?_, fun g => ?_⟩
  · rw [map_sum, Finset.sum_congr rfl (g := fun _ => f t) (fun s hs => by
      obtain ⟨g, rfl⟩ := fin.mem_toFinset.1 hs
      exact hf g t), Finset.sum_const, nsmul_eq_mul]
    refine mul_ne_zero (Nat.cast_ne_zero.2 (Finset.card_ne_zero.2 ⟨ρ 1 t, fin.mem_toFinset.2 ⟨1, rfl⟩⟩)) ht
  · rw [map_sum]
    refine Finset.sum_nbij' (ρ g) (ρ g⁻¹) ?_ ?_ (by simp) (by simp) (by simp)
    · intro s hs
      obtain ⟨h, rfl⟩ := fin.mem_toFinset.1 hs
      exact fin.mem_toFinset.2 ⟨g * h, by simp⟩
    · intro s hs
      obtain ⟨h, rfl⟩ := fin.mem_toFinset.1 hs
      exact fin.mem_toFinset.2 ⟨g⁻¹ * h, by simp⟩

theorem semisimple_of_hasCoeffsIn {π : Representation k G V} (hπ : π.IsSemisimpleRepresentation)
    {ρ : Representation k G T} (hρ : HasCoeffsIn ρ (coeffAlgebra π)) :
    ρ.IsSemisimpleRepresentation := semisimple_iff.2 fun W hW => by
  by_cases h0 : W = ⊥
  · exact ⟨⊤, fun _ _ _ => trivial, h0 ▸ isCompl_bot_top⟩
  obtain ⟨w₀, hw₀, hne⟩ := (Submodule.ne_bot_iff W).1 h0
  obtain ⟨ξ, hξ⟩ := not_forall.1 (mt (forall_dual_apply_eq_zero_iff k w₀).1 hne)
  let E : Submodule k (T →ₗ[k] T) :=
    { carrier := {φ | (∀ t, φ t ∈ W) ∧ ∃ c : k, ∀ w ∈ W, φ w = c • w}
      add_mem' := fun ⟨p, c, hc⟩ ⟨q, e, he⟩ =>
        ⟨fun t => add_mem (p t) (q t), c + e, fun w hw => by simp [hc w hw, he w hw, add_smul]⟩
      zero_mem' := ⟨fun _ => zero_mem W, 0, by simp⟩
      smul_mem' := fun a _ ⟨p, c, hc⟩ =>
        ⟨fun t => W.smul_mem a (p t), a * c, fun w hw => by simp [hc w hw, mul_smul]⟩ }
  have hE (g : G) : E ≤ E.comap (ρ.linHom ρ g) := fun φ ⟨p, c, hc⟩ =>
    ⟨fun t => hW g _ (p _), c, fun w hw => by simp [hc _ (hW g⁻¹ w hw)]⟩
  obtain ⟨C, hC⟩ := W.exists_isCompl
  obtain ⟨⟨φ, p, c, hc⟩, h1, h2⟩ := exists_invariant hπ (ρ := (ρ.linHom ρ).subrepresentation E hE)
    (fun η φ => by
      obtain ⟨η', rfl⟩ := LinearMap.exists_extend η
      exact hasCoeffsIn_linHom hρ η' φ)
    (ξ ∘ₗ LinearMap.applyₗ w₀ ∘ₗ E.subtype)
    (fun g ⟨φ, p, c, hc⟩ => by
      change ξ (ρ g (φ (ρ g⁻¹ w₀))) = ξ (φ w₀)
      simp [hc _ (hW g⁻¹ _ hw₀), hc _ hw₀])
    (DFunLike.ne_iff.2 ⟨⟨W.subtype ∘ₗ W.projectionOnto C hC, fun t => Submodule.coe_mem _, 1, fun w hw => by
      simpa using congrArg Subtype.val (Submodule.projectionOnto_apply_left hC ⟨w, hw⟩)⟩, by
      have := congrArg Subtype.val (Submodule.projectionOnto_apply_left hC ⟨w₀, hw₀⟩)
      change ξ (W.projectionOnto C hC w₀) ≠ 0
      rw [show (W.projectionOnto C hC w₀ : T) = w₀ from this]
      exact hξ⟩)
  have c0 : c ≠ 0 := fun e => h1 (by
    change ξ (φ w₀) = 0
    simp [hc _ hw₀, e])
  have comm (g : G) (t : T) : φ (ρ g t) = ρ g (φ t) := by
    have : ρ g (φ (ρ g⁻¹ (ρ g t))) = φ (ρ g t) := congr(($(h2 g)).1 (ρ g t))
    simpa using this.symm
  refine ⟨LinearMap.ker φ, fun g t ht => ?_, ?_, ?_⟩
  · rw [LinearMap.mem_ker] at ht ⊢
    rw [comm, ht, map_zero]
  · rw [Submodule.disjoint_def]
    intro w hw h
    exact (smul_eq_zero.1 ((hc w hw).symm.trans h)).resolve_left c0
  · rw [codisjoint_iff, eq_top_iff]
    intro t _
    refine Submodule.mem_sup.2 ⟨c⁻¹ • φ t, W.smul_mem _ (p t), t - c⁻¹ • φ t, ?_, by simp⟩
    simp [hc _ (p t), smul_smul, c0]

theorem Semisimple.tprod (hπ : π.IsSemisimpleRepresentation) (hρ : ρ.IsSemisimpleRepresentation) :
    (π.tprod ρ).IsSemisimpleRepresentation := by
  refine semisimple_of_hasCoeffsIn (Semisimple.prod hπ hρ) fun ξ t => ?_
  obtain ⟨ξ, rfl⟩ := (TensorProduct.dualDistribEquiv k V T).surjective ξ
  obtain ⟨S, rfl⟩ := TensorProduct.exists_finset ξ
  obtain ⟨U, rfl⟩ := TensorProduct.exists_finset t
  convert sum_mem fun u (_ : u ∈ U) => sum_mem fun s (_ : s ∈ S) =>
    mul_mem (hasCoeffsIn_self (π.prod ρ) (s.1 ∘ₗ LinearMap.fst k V T) (u.1, 0))
      (hasCoeffsIn_self (π.prod ρ) (s.2 ∘ₗ LinearMap.snd k V T) (0, u.2)) using 1
  ext g
  simp only [map_sum, LinearMap.sum_apply, Finset.sum_apply]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun s _ => ?_
  have e (x y z : k) (h : x = y * z ∨ x = z * y) : x = y * z := h.elim id fun h => h.trans (mul_comm _ _)
  exact e _ _ _ (by simp)

variable {m : Type*} [Fintype m] [DecidableEq m]

theorem semisimple_kronPow {σ : G →* Matrix m m k} (h : (ofMatrix σ).IsSemisimpleRepresentation) (r : ℕ) :
    (ofMatrix (kronPow σ r)).IsSemisimpleRepresentation :=
  semisimple_of_hasCoeffsIn h (hasCoeffsIn_ofMatrix (kronPow_mem (entry_mem σ) r))

theorem semisimple_kronPow_conjMatrix {σ : G →* Matrix m m k} (h : (ofMatrix σ).IsSemisimpleRepresentation)
    (r : ℕ) : (ofMatrix (kronPow (conjMatrix σ) r)).IsSemisimpleRepresentation :=
  semisimple_of_hasCoeffsIn h (hasCoeffsIn_ofMatrix (kronPow_mem
    (fun i j => mul_mem (entry_mem σ i.1 j.1) (comp_inv_mem (entry_mem σ j.2 i.2))) r))

end Science.ChevalleyTensorSemisimple
