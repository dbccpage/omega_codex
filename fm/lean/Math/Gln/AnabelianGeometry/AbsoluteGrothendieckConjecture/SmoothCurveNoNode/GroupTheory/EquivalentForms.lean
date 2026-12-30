import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SmoothCurveNoNode.IntermediateStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SmoothCurveNoNode.GroupTheory.ProcyclicSubgroups

namespace AbsoluteGrothendieck.SmoothCurveNoNode.ProcyclicGroupTheory
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0 AbsoluteGrothendieck.SmoothCurveNoNode
noncomputable section
variable {p : ℕ} [Fact p.Prime]

section
variable {A : Type} [Group A] [TopologicalSpace A] [IsTopologicalGroup A]

theorem mem_procyclic_self₂ (y : A) : y ∈ Cyc y :=
  Subgroup.le_topologicalClosure _ (Subgroup.mem_zpowers y)

theorem procyclic_le_of_mem {a b : A} (h : a ∈ Cyc b) : Cyc a ≤ Cyc b :=
  Subgroup.topologicalClosure_minimal _ ((Subgroup.zpowers_le).2 h) (Subgroup.isClosed_topologicalClosure _)
end

section
variable {Γ : Subgroup (padicAbsGaloisGroup p)} {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]

def kerConj (π : E →* Γ) (e : E) : π.ker ≃* π.ker := MulAut.conjNormal e

variable (π : E →* Γ)

theorem coe_kerConj_apply (e : E) (y : π.ker) : ((kerConj π e y : π.ker) : E) = e * y * e⁻¹ :=
  MulAut.conjNormal_apply e y

theorem kerConj_mul_apply (a b : E) (y : π.ker) : kerConj π (a * b) y = kerConj π a (kerConj π b y) := by
  apply Subtype.ext; simp only [coe_kerConj_apply]; group

theorem kerConj_one_apply (y : π.ker) : kerConj π 1 y = y := by
  apply Subtype.ext; simp only [coe_kerConj_apply]; group

theorem conjProcyclic_kerConj (e : E) {a b : π.ker} (h : ConjCyc a b) : ConjCyc (kerConj π e a) (kerConj π e b) :=
  (conjProcyclic_map_iff (kerConj π e) (continuous_conjNormal₄ e) (continuous_conjNormal_symm e) a b).2 h

theorem procyclic_kerConj_congr (e : E) {a b : π.ker} (h : Cyc a = Cyc b) : Cyc (kerConj π e a) = Cyc (kerConj π e b) :=
  (procyclic_map_eq_map_iff (kerConj π e) (continuous_conjNormal₄ e) (continuous_conjNormal_symm e) a b).2 h

theorem conjProcyclic_kerConj_of_mem_ker (v : E) (hv : v ∈ π.ker) (y : π.ker) : ConjCyc y (kerConj π v y) :=
  ⟨⟨v, hv⟩, congrArg Cyc (Subtype.ext (by simp [coe_kerConj_apply]))⟩

theorem kerConj_mem_procyclic_of_eq (n : E) (y : π.ker) (h : Cyc (kerConj π n y) = Cyc y) :
    kerConj π n y ∈ Cyc y ∧ kerConj π n⁻¹ y ∈ Cyc y := by
  refine ⟨h ▸ mem_procyclic_self₂ _, ?_⟩
  have := procyclic_kerConj_congr π n⁻¹ h
  rw [← kerConj_mul_apply, inv_mul_cancel, kerConj_one_apply] at this
  exact this ▸ mem_procyclic_self₂ _

theorem procyclic_kerConj_eq_of_mem (n : E) (y : π.ker) (h1 : kerConj π n y ∈ Cyc y) (h2 : kerConj π n⁻¹ y ∈ Cyc y) :
    Cyc (kerConj π n y) = Cyc y := by
  refine le_antisymm (procyclic_le_of_mem h1) ?_
  have := (procyclic_map_le_map_iff (kerConj π n) (continuous_conjNormal₄ n) (continuous_conjNormal_symm n) _ _).2 (procyclic_le_of_mem h2)
  rwa [← kerConj_mul_apply, mul_inv_cancel, kerConj_one_apply] at this
end

section
variable {Γ G3 : Subgroup (padicAbsGaloisGroup p)} {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  [CompactSpace E] [T2Space E]
  {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F]
  {π : E →* Γ} {j : F ≃* π.ker} {ρ3 : G3 →* MulAut F}

theorem continuous_kerEquiv_symm (hj : Continuous j) : Continuous j.symm :=
  (hj.homeoOfEquivCompactToT2 (f := j.toEquiv)).symm.continuous

theorem noStableClass_of_noStableNoncuspidalClass (hπ : Continuous π) (hS : Sct π j ρ3) {n : ℕ} (x : Fin n → F)
    (hN : ClosedSurfaceGroups.NoStableNoncuspidalClassInExtension p π (fun c : Fin n => j (x c))) : NoStableNoncuspidalProcyclic p ρ3 x := by
  obtain ⟨hG3, hj, s, hs, hπs, hρ⟩ := hS
  have hj' := continuous_kerEquiv_symm hj
  rintro c hc hx ⟨H, hH, hHc⟩
  refine hN (j c) ((maxProcyclic_map_iff j hj hj' c).2 hc) (fun h => hx ((map_mem_cusp_map_iff j hj hj' x c).1 h)) ?_
  let U : Subgroup E := ((G3 ⊓ H).comap Γ.subtype).comap π
  have hU : IsOpen (U : Set E) :=
    (hG3.inter hH).preimage (continuous_subtype_val.comp hπ)
  have hfin : Finite (E ⧸ U) := Subgroup.quotient_finite_of_isOpen U hU
  have h1 : ∀ e ∈ U, ConjCyc (j c) (kerConj π e (j c)) := by
    intro e he
    have he' : ((π e : Γ) : padicAbsGaloisGroup p) ∈ G3 ∧ ((π e : Γ) : padicAbsGaloisGroup p) ∈ H := he
    let σ : G3 := ⟨_, he'.1⟩
    have hv : e * (s σ)⁻¹ ∈ π.ker := by
      rw [MonoidHom.mem_ker, map_mul, map_inv, mul_inv_eq_one]
      exact Subtype.ext (hπs σ).symm
    have e1 : kerConj π e (j c) = kerConj π (e * (s σ)⁻¹) (j (ρ3 σ c)) := by
      apply Subtype.ext; simp only [coe_kerConj_apply, hρ]; group
    rw [e1]
    have h2 : ConjCyc (j c) (j (ρ3 σ c)) := (conjProcyclic_map_iff j hj hj' _ _).2 (hHc σ he'.2)
    exact conjProcyclic_trans (conjProcyclic_kerConj_of_mem_ker π _ hv (j c)) (conjProcyclic_kerConj π _ h2)
  refine ⟨(Set.finite_range (fun q : E ⧸ U => kerConj π q.out (j c))).toFinset, fun γ c' hc' => ?_⟩
  have ec : c' = kerConj π γ (j c) := Subtype.ext (by rw [coe_kerConj_apply]; exact hc')
  obtain ⟨k, hk⟩ := QuotientGroup.mk_out_eq_mul U γ
  refine ⟨kerConj π (QuotientGroup.mk γ : E ⧸ U).out (j c), (Set.Finite.mem_toFinset _).2 ⟨_, rfl⟩, ?_⟩
  have e2 : c' = kerConj π (QuotientGroup.mk γ : E ⧸ U).out (kerConj π (k : E)⁻¹ (j c)) := by
    rw [ec]; apply Subtype.ext; simp only [coe_kerConj_apply, hk]; group
  rw [e2]
  exact conjProcyclic_kerConj π _ (h1 _ (U.inv_mem k.2))

theorem noStableNoncuspidalClass_of_ns1 (hS : Sct π j ρ3) {n : ℕ} (x : Fin n → F)
    (hN : NoStableNoncuspidalProcyclic p ρ3 x) : ClosedSurfaceGroups.NoStableNoncuspidalClassInExtension p π (fun c : Fin n => j (x c)) := by
  obtain ⟨hG3, hj, s, hs, hπs, hρ⟩ := hS
  have hj' := continuous_kerEquiv_symm hj
  rintro c0 hc hx ⟨S, hS⟩
  obtain ⟨c, rfl⟩ := j.surjective c0
  let St : Subgroup E :=
    { carrier := {e | ConjCyc (j c) (kerConj π e (j c))}
      one_mem' := by
        show ConjCyc (j c) (kerConj π 1 (j c))
        rw [kerConj_one_apply]; exact conjProcyclic_refl _
      mul_mem' := fun {a b} (ha : ConjCyc (j c) (kerConj π a (j c)))
          (hb : ConjCyc (j c) (kerConj π b (j c))) => by
        show ConjCyc (j c) (kerConj π (a * b) (j c))
        rw [kerConj_mul_apply]
        exact conjProcyclic_trans ha (conjProcyclic_kerConj π a hb)
      inv_mem' := fun {a} (ha : ConjCyc (j c) (kerConj π a (j c))) => by
        show ConjCyc (j c) (kerConj π a⁻¹ (j c))
        have := conjProcyclic_kerConj π a⁻¹ ha
        rw [← kerConj_mul_apply, inv_mul_cancel, kerConj_one_apply] at this
        exact conjProcyclic_symm this }
  have hz : ∀ γ : E, ∃ z ∈ S, ConjCyc z (kerConj π γ (j c)) := fun γ => hS γ _ (coe_kerConj_apply π γ _)
  choose z hzS hzc using hz
  have hfin : Finite (E ⧸ St) := by
    refine Finite.of_injective (fun q : E ⧸ St => (⟨z q.out, hzS _⟩ : S)) fun q q' h => ?_
    have h' : z q.out = z q'.out := congrArg Subtype.val h
    rw [← QuotientGroup.out_eq' q, ← QuotientGroup.out_eq' q', QuotientGroup.eq]
    have h3 : ConjCyc (kerConj π q.out (j c)) (kerConj π q'.out (j c)) :=
      conjProcyclic_trans (conjProcyclic_symm (hzc q.out)) (h' ▸ hzc q'.out)
    have := conjProcyclic_kerConj π (q.out)⁻¹ h3
    rw [← kerConj_mul_apply, ← kerConj_mul_apply, inv_mul_cancel, kerConj_one_apply] at this
    exact this
  let N0 : Set E := {e | kerConj π e (j c) ∈ Cyc (j c) ∧ kerConj π e⁻¹ (j c) ∈ Cyc (j c)}
  have hcc : Continuous fun e : E => kerConj π e (j c) := continuous_induced_rng.2 (by
    have : (Subtype.val ∘ fun e : E => kerConj π e (j c)) = fun e => e * ((j c : π.ker) : E) * e⁻¹ :=
      funext fun e => coe_kerConj_apply π e _
    rw [this]; fun_prop)
  have hN0 : IsClosed N0 :=
    ((Subgroup.isClosed_topologicalClosure (Subgroup.zpowers (j c))).preimage hcc).inter
      ((Subgroup.isClosed_topologicalClosure (Subgroup.zpowers (j c))).preimage (hcc.comp continuous_inv))
  have hSt : (St : Set E) = (fun q : F × E => ((j q.1 : π.ker) : E) * q.2) '' (Set.univ ×ˢ N0) := by
    ext e; constructor
    · intro (he : ConjCyc (j c) (kerConj π e (j c)))
      obtain ⟨t, ht⟩ := he
      have h4 : Cyc (kerConj π ((t : E)⁻¹ * e) (j c)) = Cyc (j c) := by
        rw [kerConj_mul_apply, procyclic_kerConj_congr π _ ht]
        congr 1; apply Subtype.ext; simp only [coe_kerConj_apply, Subgroup.coe_mul, Subgroup.coe_inv]; group
      refine ⟨(j.symm t, (t : E)⁻¹ * e), ⟨trivial, kerConj_mem_procyclic_of_eq π _ _ h4⟩, by simp⟩
    · rintro ⟨⟨f, m⟩, ⟨-, hm1, hm2⟩, rfl⟩
      show ConjCyc (j c) (kerConj π (((j f : π.ker) : E) * m) (j c))
      refine ⟨j f, ?_⟩
      rw [kerConj_mul_apply, procyclic_kerConj_congr π _ (procyclic_kerConj_eq_of_mem π m (j c) hm1 hm2)]
      congr 1
  have hStc : IsClosed (St : Set E) := by
    rw [hSt]
    exact ((isCompact_univ.prod hN0.isCompact).image
      ((continuous_subtype_val.comp (hj.comp continuous_fst)).mul continuous_snd)).isClosed
  have : St.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  have hSo := St.isOpen_of_isClosed_of_finiteIndex hStc
  refine hN c ((maxProcyclic_map_iff j hj hj' c).1 hc) (fun h => hx ((map_mem_cusp_map_iff j hj hj' x c).2 h))
    ⟨(St.comap s).map G3.subtype, ?_, fun σ hσ => ?_⟩
  · rw [Subgroup.coe_map]
    exact hG3.isOpenMap_subtype_val _ (hSo.preimage hs)
  · obtain ⟨σ', hσ', he⟩ := Subgroup.mem_map.1 hσ
    have : σ' = σ := Subtype.ext he
    subst this
    have h5 : ConjCyc (j c) (kerConj π (s σ') (j c)) := hσ'
    have h6 : kerConj π (s σ') (j c) = j (ρ3 σ' c) := Subtype.ext (by rw [coe_kerConj_apply, hρ])
    rw [h6] at h5
    exact (conjProcyclic_map_iff j hj hj' _ _).1 h5

theorem noStableNoncuspidalClass_iff_noStableClass (hπ : Continuous π) (hS : Sct π j ρ3) {n : ℕ} (x : Fin n → F) :
    ClosedSurfaceGroups.NoStableNoncuspidalClassInExtension p π (fun c : Fin n => j (x c)) ↔ NoStableNoncuspidalProcyclic p ρ3 x :=
  ⟨noStableClass_of_noStableNoncuspidalClass hπ hS x, noStableNoncuspidalClass_of_ns1 hS x⟩
end

variable (p)

theorem noStableClassFormsEquivalent_holds : NoStableClassFormsEquivalent p := by
  intro Γ G3 E _ _ _ _ _ _ F _ _ _ _ _ _ π j ρ3 n x hπ hS
  exact noStableNoncuspidalClass_iff_noStableClass hπ hS x

end
end AbsoluteGrothendieck.SmoothCurveNoNode.ProcyclicGroupTheory
