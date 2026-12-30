import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.Statements.FunctionFields
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.Measures.PadicContinuity

noncomputable section
namespace ProPGrothendieck.CuspidalExtension
open Multiplicative ProPGrothendieck.MeasureValuedCocycles AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.FreeProPHodgeTateWeights
open AbsoluteGrothendieck.CuspedSurfaceGroupWeights (Cusp)

section
variable {F F' : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [Group F'] [TopologicalSpace F'] [IsTopologicalGroup F']
theorem cyc_le_cyc_iff_mem {a b : F} : Cyc a ≤ Cyc b ↔ a ∈ Cyc b :=
  ⟨fun h => h (Subgroup.le_topologicalClosure _ (Subgroup.mem_zpowers a)),
    fun h => Subgroup.topologicalClosure_minimal _ ((Subgroup.zpowers_le).2 h) (Subgroup.isClosed_topologicalClosure _)⟩

theorem map_mem_cyc_of_continuous₃ (ψ : F →* F') (hψ : Continuous ψ) {a b : F} (h : a ∈ Cyc b) : ψ a ∈ Cyc (ψ b) := by
  have : Cyc b ≤ (Cyc (ψ b)).comap ψ := Subgroup.topologicalClosure_minimal _ ((Subgroup.zpowers_le).2 (cyc_le_cyc_iff_mem.1 (le_refl (Cyc (ψ b)))))
    ((Subgroup.isClosed_topologicalClosure _).preimage hψ)
  exact this h

theorem conjCyc_map_of_continuous (ψ : F →* F') (hψ : Continuous ψ) {a b : F} (h : ConjCyc a b) : ConjCyc (ψ a) (ψ b) := by
  obtain ⟨t, ht⟩ := h
  refine ⟨ψ t, ?_⟩
  rw [← map_inv, ← map_mul, ← map_mul]
  exact le_antisymm (cyc_le_cyc_iff_mem.2 (map_mem_cyc_of_continuous₃ ψ hψ (cyc_le_cyc_iff_mem.1 ht.le))) (cyc_le_cyc_iff_mem.2 (map_mem_cyc_of_continuous₃ ψ hψ (cyc_le_cyc_iff_mem.1 ht.ge)))
end

section
variable (p : ℕ) [Fact p.Prime] {Γ Γ' : Subgroup (padicAbsGaloisGroup p)} {E E' : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  [Group E'] [TopologicalSpace E'] [IsTopologicalGroup E'] (π : E →* Γ) (π' : E' →* Γ') (φ : E' →* E) (θ : π'.ker ≃* π.ker)

theorem noStableNoncuspidalClass_transport [φ.range.FiniteIndex] (h1 : Continuous θ) (h2 : Continuous θ.symm) (h3 : ∀ f, (θ f : E) = φ f) {n : ℕ} (x : Fin n → π'.ker)
    (h : AbsoluteGrothendieck.ClosedSurfaceGroups.NoStableNoncuspidalClassInExtension p π fun c => θ (x c)) : AbsoluteGrothendieck.ClosedSurfaceGroups.NoStableNoncuspidalClassInExtension p π' x := by
  classical
  rintro c ⟨c1, c2⟩ c3 ⟨S, hS⟩
  refine h (θ c) ⟨fun t => c1 (θ.injective (t.trans (map_one θ).symm)), fun d hd => ?_⟩ ?_ ?_
  · obtain ⟨d, rfl⟩ := θ.surjective d
    have t := map_mem_cyc_of_continuous₃ (θ.symm : π.ker →* π'.ker) h2 (cyc_le_cyc_iff_mem.1 hd)
    simp only [MonoidHom.coe_coe, MulEquiv.symm_apply_apply] at t
    exact cyc_le_cyc_iff_mem.2 (map_mem_cyc_of_continuous₃ (θ : π'.ker →* π.ker) h1 (cyc_le_cyc_iff_mem.1 (c2 d (cyc_le_cyc_iff_mem.2 t))))
  · rintro ⟨i, t, ht⟩
    have t := map_mem_cyc_of_continuous₃ (θ.symm : π.ker →* π'.ker) h2 ht
    simp only [MonoidHom.coe_coe, MulEquiv.symm_apply_apply, map_mul, map_inv] at t
    exact c3 ⟨i, _, t⟩
  · have := Fintype.ofFinite (E ⧸ φ.range)
    refine ⟨(Finset.univ ×ˢ S).image fun q : (E ⧸ φ.range) × π'.ker => (MulAut.conjNormal q.1.out (θ q.2) : π.ker), fun γ c' hc' => ?_⟩
    set r : E := (QuotientGroup.mk γ : E ⧸ φ.range).out with hr
    obtain ⟨e, he⟩ : r⁻¹ * γ ∈ φ.range := QuotientGroup.eq.mp (QuotientGroup.out_eq' _)
    obtain ⟨z, z1, z2⟩ := hS e (MulAut.conjNormal e c) (MulAut.conjNormal_apply _ _)
    let ψ : π'.ker →* π.ker := (MulAut.conjNormal r : MulAut π.ker).toMonoidHom.comp θ.toMonoidHom
    have hv : ∀ v, (ψ v : E) = r * θ v * r⁻¹ := fun v => MulAut.conjNormal_apply _ _
    have hψ : Continuous ψ := by
      refine continuous_induced_rng.2 ?_
      have : (Subtype.val ∘ ψ) = fun v => r * θ v * r⁻¹ := funext hv
      rw [this]
      exact (continuous_const.mul (continuous_subtype_val.comp h1)).mul continuous_const
    refine ⟨ψ z, Finset.mem_image.2 ⟨(QuotientGroup.mk γ, z), by simp [z1], rfl⟩, ?_⟩
    have e1 : c' = ψ (MulAut.conjNormal e c) := by
      apply Subtype.ext
      rw [hv, h3, MulAut.conjNormal_apply, hc', h3, map_mul, map_mul, map_inv, he]
      group
    rw [e1]
    exact conjCyc_map_of_continuous ψ hψ z2

omit [IsTopologicalGroup E] [IsTopologicalGroup E'] in
theorem we_transport_of_compatible_proj (h0 : Continuous φ) (h1 : Continuous θ) (h2 : Continuous θ.symm) (h3 : ∀ f, (θ f : E) = φ f)
    (h4 : ∀ e, (π (φ e) : padicAbsGaloisGroup p) = π' e) (h : AbsoluteGrothendieck.CrossedProductExtension.KernelHomologyHodgeTateZeroOne p π) : AbsoluteGrothendieck.CrossedProductExtension.KernelHomologyHodgeTateZeroOne p π' := by
  intro V hV f hf
  let W : Subgroup π.ker := V.comap (θ.symm : π.ker →* π'.ker)
  have mW : ∀ y, θ y ∈ W ↔ y ∈ V := fun y => by
    show θ.symm (θ y) ∈ V ↔ _
    rw [θ.symm_apply_apply]
  let m : V → W := fun v => ⟨θ v, (mW v).2 v.2⟩
  let m' : W → V := fun v => ⟨θ.symm v, v.2⟩
  have m1 : Continuous m := (h1.comp continuous_subtype_val).subtype_mk _
  have m2 : Continuous m' := (h2.comp continuous_subtype_val).subtype_mk _
  have t := h W (hV.preimage h2) (f ∘ m') ⟨hf.1.comp m2, fun u v => by
    have : m' (u * v) = m' u * m' v := Subtype.ext (map_mul θ.symm _ _)
    simp only [Function.comp_apply, this, hf.2]⟩
  have t2 := Submodule.mem_map_of_mem (f := LinearMap.funLeft ℂ_[p] ℂ_[p] m) t
  rw [Submodule.map_span] at t2
  have e : LinearMap.funLeft ℂ_[p] ℂ_[p] m (f ∘ m') = f := funext fun v => congrArg f (Subtype.ext (θ.symm_apply_apply v))
  rw [e] at t2
  refine Submodule.span_mono ?_ t2
  rintro _ ⟨ψ, ⟨a1, k, U, a2, a3, a4⟩, rfl⟩
  refine ⟨⟨a1.1.comp m1, fun u v => ?_⟩, k, U.comap φ, a2, a3.preimage h0, fun e he u y hy => ?_⟩
  · have : m (u * v) = m u * m v := Subtype.ext (map_mul θ _ _)
    show ψ (m (u * v)) = ψ (m u) + ψ (m v)
    rw [this, a1.2]
  · obtain ⟨b1, b2⟩ := a4 (φ e) he (m u) (θ y) (by
      show (θ y : E) = φ e * θ u * (φ e)⁻¹
      rw [h3, h3, hy, map_mul, map_mul, map_inv])
    rw [h4] at b2
    exact ⟨(mW y).1 b1, b2⟩
end

section
variable {p : ℕ} [Fact p.Prime] {g n : ℕ} {B F E : Type} [Group B] [TopologicalSpace B] [Pf B] [Group F] [TopologicalSpace F] [Pf F]
  [Group E] [TopologicalSpace E] [Pf E] {χ : B →* ℤ_[p]ˣ} (M : Mx χ g n F E)
def carriesCuspToClass (e : E) (i i' : Fin n) : Prop := ∃ r, M.π r = 1 ∧ ∀ t : ℤ_[p],
  e * M.j (M.S.c i (ofAdd t)) * e⁻¹ = r * M.j (M.S.c i' (ofAdd (χ (M.π e) * t))) * r⁻¹

theorem cuspRelation_mul {e e' : E} {i i' i'' : Fin n} (h : carriesCuspToClass M e i i') (h' : carriesCuspToClass M e' i' i'') : carriesCuspToClass M (e' * e) i i'' := by
  obtain ⟨r, r1, r2⟩ := h
  obtain ⟨s, s1, s2⟩ := h'
  refine ⟨e' * r * e'⁻¹ * s, by simp [r1, s1], fun t => ?_⟩
  have a := s2 (χ (M.π e) * t)
  rw [map_mul M.π, map_mul χ, Units.val_mul, mul_assoc (χ (M.π e') : ℤ_[p])]
  calc _ = e' * (e * M.j (M.S.c i (ofAdd t)) * e⁻¹) * e'⁻¹ := by group
    _ = e' * r * e'⁻¹ * (e' * M.j (M.S.c i' (ofAdd (χ (M.π e) * t))) * e'⁻¹) * (e' * r * e'⁻¹)⁻¹ := by rw [r2]; group
    _ = _ := by rw [a]; group

theorem cuspRelation_inv {e : E} {i i' : Fin n} (h : carriesCuspToClass M e i i') : carriesCuspToClass M e⁻¹ i' i := by
  obtain ⟨r, r1, r2⟩ := h
  refine ⟨e⁻¹ * r⁻¹ * e, by simp [r1], fun t => ?_⟩
  have a := r2 (χ (M.π e⁻¹) * t)
  rw [← mul_assoc (χ (M.π e) : ℤ_[p]), ← Units.val_mul, ← map_mul, ← map_mul, mul_inv_cancel, map_one, map_one, Units.val_one, one_mul] at a
  calc _ = e⁻¹ * r⁻¹ * (r * M.j (M.S.c i' (ofAdd t)) * r⁻¹) * (e⁻¹ * r⁻¹)⁻¹ := by group
    _ = _ := by rw [← a]; group

theorem cuspRelation_self_of_proj_eq_one {e : E} (h : M.π e = 1) (i : Fin n) : carriesCuspToClass M e i i := ⟨e, h, fun t => by simp [h]⟩

theorem exists_cuspRelation (e : E) (i : Fin n) : ∃ i', carriesCuspToClass M e i i' := by
  have : ∀ q, ∃ s, M.j s = e * M.j q * e⁻¹ := fun q => (M.ex _).1 (by simp [(M.ex _).2 ⟨q, rfl⟩])
  choose σ hσ using this
  obtain ⟨i', hi⟩ := (M.mark e σ hσ).1 i
  obtain ⟨q, hq⟩ := isConj_iff.1 hi
  refine ⟨i', M.j q, (M.ex _).2 ⟨q, rfl⟩, fun t => ?_⟩
  refine map_apply_ofAdd_eq_conj_of_one (M.j.comp (M.S.c i)) (M.j.comp (M.S.c i')) (MulAut.conj e).toMonoidHom
    ((continuous_const.mul continuous_id).mul continuous_const) _ _ ?_ t
  show e * M.j (M.S.c i (ofAdd 1)) * e⁻¹ = M.j q * M.j _ * _
  rw [← hσ, ← hq, map_mul, map_mul, map_inv]; rfl

theorem exists_isOpen_subgroup_cuspRelation_self (hχ : Continuous χ) : ∃ U : Subgroup B, IsOpen (U : Set B) ∧ ∀ e, M.π e ∈ U → ∀ i, carriesCuspToClass M e i i := by
  let H : Subgroup E :=
    { carrier := {e | ∀ i, carriesCuspToClass M e i i}
      mul_mem' := fun ha hb i => cuspRelation_mul M (hb i) (ha i)
      one_mem' := cuspRelation_self_of_proj_eq_one M (map_one _)
      inv_mem' := fun ha i => cuspRelation_inv M (ha i) }
  have hc : IsClosed (H : Set E) := by
    have : (H : Set E) = ⋂ i, Prod.fst '' ({q : E × E | M.π q.2 = 1} ∩ ⋂ t : ℤ_[p], {q : E × E |
        q.1 * M.j (M.S.c i (ofAdd t)) * q.1⁻¹ = q.2 * M.j (M.S.c i (ofAdd (χ (M.π q.1) * t))) * q.2⁻¹}) := by
      ext e
      simp only [Set.mem_iInter, Set.mem_image, Set.mem_inter_iff, Set.mem_ofPred_eq]
      exact forall_congr' fun i => ⟨fun ⟨r, a⟩ => ⟨(e, r), a, rfl⟩, fun ⟨q, a, b⟩ => b ▸ ⟨q.2, a⟩⟩
    rw [this]
    refine isClosed_iInter fun i => isClosedMap_fst_of_compactSpace _ (IsClosed.inter
      (isClosed_eq (M.π.continuous.comp continuous_snd) continuous_const) (isClosed_iInter fun t => isClosed_eq (by fun_prop) ?_))
    refine (continuous_snd.mul (M.j.continuous.comp ((M.S.c i).continuous.comp (continuous_ofAdd.comp ?_)))).mul continuous_snd.inv
    exact (Units.continuous_val.comp (hχ.comp (M.π.continuous.comp continuous_fst))).mul continuous_const
  choose f hf using exists_cuspRelation M
  have : Finite (E ⧸ H) := Finite.of_injective (fun q : E ⧸ H => f q.out) fun a b h => by
    rw [← QuotientGroup.out_eq' a, ← QuotientGroup.out_eq' b, QuotientGroup.eq]
    intro i
    have t := hf a.out i
    have h' : f a.out = f b.out := h
    rw [h'] at t
    exact cuspRelation_mul M (hf b.out i) (cuspRelation_inv M t)
  have : H.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  have : (H.map M.π.toMonoidHom).FiniteIndex := ⟨fun h => Subgroup.FiniteIndex.index_ne_zero (H := H)
    (Nat.eq_zero_of_zero_dvd (h ▸ Subgroup.index_map_dvd H M.surj))⟩
  refine ⟨H.map M.π.toMonoidHom, Subgroup.isOpen_of_isClosed_of_finiteIndex _ (hc.isCompact.image M.π.continuous).isClosed, ?_⟩
  rintro e ⟨e', a, b⟩ i
  have b' : M.π e' = M.π e := b
  have t := cuspRelation_mul M (a i) (cuspRelation_self_of_proj_eq_one M (e := e * e'⁻¹) (by simp [b']) i)
  rwa [inv_mul_cancel_right] at t
end
end ProPGrothendieck.CuspidalExtension
