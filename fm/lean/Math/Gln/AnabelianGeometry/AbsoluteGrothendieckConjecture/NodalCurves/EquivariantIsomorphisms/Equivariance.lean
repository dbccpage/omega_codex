import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.EquivariantIsomorphisms.CurveTransport

namespace AbsoluteGrothendieck.MarkedGraphOfGroups
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.ClassGroupPTorsion AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspGroups₂ AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂
open AbsoluteGrothendieck.L0 (Qb)
open AbsoluteGrothendieck.CrossedProductExtension (Fx)
noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {Γ : Subgroup (padicAbsGaloisGroup p)} {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  [CompactSpace E] [T2Space E] [TotallyDisconnectedSpace E] {π : E →* Γ} {g n k : ℕ} {α β : Fin g → π.ker}
  {x : Fin n → π.ker} {G : CuspidalGraphOfGroups π.ker k n} {ε : ℕ → Qb p} {C : Cvs G} {h : Fin (G.r + 1) → ℤ_[p]ˣ}
  {E' : Type} [Group E'] [TopologicalSpace E'] [IsTopologicalGroup E']
  [CompactSpace E'] [T2Space E'] [TotallyDisconnectedSpace E'] {π' : E' →* Γ} {g' k' : ℕ} {α' β' : Fin g' → π'.ker}
  {x' : Fin n → π'.ker} {G' : CuspidalGraphOfGroups π'.ker k' n} {C' : Cvs G'} {h' : Fin (G'.r + 1) → ℤ_[p]ˣ}

section
variable {F1 A1 J1 F2 A2 J2 F3 A3 J3 F4 A4 J4 : Type} [Group F1] [Group A1] [Group F2] [Group A2] [Group F3] [Group A3]
  [Group F4] [Group A4] {C1 : Cv p F1 A1 J1} {C2 : Cv p F2 A2 J2} {C3 : Cv p F3 A3 J3} {C4 : Cv p F4 A4 J4}
  {T1 : Fx C1.π ≃+* Fx C3.π} {T : Fx C1.π ≃+* Fx C2.π} {T2 : Fx C2.π ≃+* Fx C4.π}

theorem tower_semilinear_symm_trans_trans {σ : padicAbsGaloisGroup p} (a1 : C1.SemiT C3 1 T1) (a : C1.SemiT C2 σ T) (a2 : C2.SemiT C4 1 T2) :
    C3.SemiT C4 σ ((T1.symm.trans T).trans T2) := fun s => by
  have h1 : T1.symm (C3.cs s) = C1.cs s := T1.symm_apply_eq.2 (a1 s).symm
  rw [RingEquiv.trans_apply, RingEquiv.trans_apply, h1, a, a2]
  rfl

theorem tower_over_symm_trans_trans {ψ1 : C1.M ≃+* C3.M} {A : C1.M ≃+* C2.M} {ψ2 : C2.M ≃+* C4.M} (a1 : C1.OverT C3 ψ1 T1)
    (a : C1.OverT C2 A T) (a2 : C2.OverT C4 ψ2 T2) :
    C3.OverT C4 ((ψ1.symm.trans A).trans ψ2) ((T1.symm.trans T).trans T2) := fun z => by
  obtain ⟨z, rfl⟩ := ψ1.surjective z
  rw [← a1]
  simp only [RingEquiv.trans_apply, RingEquiv.symm_apply_apply]
  rw [a, a2]

theorem tower_conj_symm_trans_trans {e1 : A1} {e2 : A2} {e3 : A3} {e4 : A4} (a1 : C1.ConjugatesAction C3 T1 e1 e3) (a : C1.ConjugatesAction C2 T e1 e2)
    (a2 : C2.ConjugatesAction C4 T2 e2 e4) : C3.ConjugatesAction C4 ((T1.symm.trans T).trans T2) e3 e4 := fun z => by
  obtain ⟨z, rfl⟩ := T1.surjective z
  rw [← a1]
  simp only [RingEquiv.trans_apply, RingEquiv.symm_apply_apply]
  rw [a, a2]
end

theorem mem_vertexGroup_iff_mem_vertexStabiliser₃ (hS : Stab_Cut p) (hp : p ≠ 2) (hH : Hyp p π α β x) (hG : G.Good p x g) (hN : Nodes π x G.c)
    (v : Fin (G.r + 1)) (a : π.ker) : a ∈ G.D v ↔ (a : E) ∈ VertexStabiliser₂ G v :=
  ⟨fun ha => (inc G v ⟨a, ha⟩).2, as_kerEv hS hp hH hG hN⟩

theorem induced_equivariant_at_vertex (hS : Stab_Cut p) (hp : p ≠ 2) (hH : Hyp p π α β x) (hG : G.Good p x g) (hN : Nodes π x G.c)
    (hH' : Hyp p π' α' β' x') (hG' : G'.Good p x' g') (hN' : Nodes π' x' G'.c) {Θ : E ≃* E'}
    (hπ : ∀ e : E, π' (Θ e) = π e) {e : E} {v w : Fin (G.r + 1)} {v' w' : Fin (G'.r + 1)} {f1 f2 : π'.ker}
    (a1 : ∀ γ : E, γ ∈ VertexStabiliser₂ G v ↔ (f1 : E')⁻¹ * Θ γ * f1 ∈ VertexStabiliser₂ G' v')
    (a2 : ∀ γ : E, γ ∈ VertexStabiliser₂ G w ↔ (f2 : E')⁻¹ * Θ γ * f2 ∈ VertexStabiliser₂ G' w')
    (hA : ∀ d : π.ker, d ∈ G.D v ↔ MulAut.conjNormal e d ∈ G.D w) : ∃ e' : E', π' e' = π e ∧
    (∀ d : π'.ker, d ∈ G'.D v' ↔ MulAut.conjNormal e' d ∈ G'.D w') ∧ ∀ (d1 : G'.D v') (d2 : G'.D w'),
      ((d2 : π'.ker) : E') = e' * (d1 : π'.ker) * e'⁻¹ → ∃ (c1 : G.D v) (c2 : G.D w),
        ((c2 : π.ker) : E) = e * (c1 : π.ker) * e⁻¹ ∧
        (inc G' v' d1 : E') = (f1 : E')⁻¹ * Θ (inc G v c1 : E) * f1 ∧
        (inc G' w' d2 : E') = (f2 : E')⁻¹ * Θ (inc G w c2 : E) * f2 := by
  have q1 : π' f1 = 1 := f1.2
  have q2 : π' f2 = 1 := f2.2
  have hπ' : π' ((f2 : E')⁻¹ * Θ e * f1) = π e := by
    rw [map_mul, map_mul, map_inv, q1, q2, hπ, inv_one, one_mul, mul_one]
  have hd : ∀ d' : π'.ker, ∃ d : π.ker, (d' : E') = (f1 : E')⁻¹ * Θ d * f1 := fun d' => by
    have q3 : π' d' = 1 := d'.2
    refine ⟨⟨Θ.symm (f1 * d' * (f1 : E')⁻¹), ?_⟩, ?_⟩
    · rw [MonoidHom.mem_ker, ← hπ, MulEquiv.apply_symm_apply, map_mul, map_mul, map_inv, q1, q3]; simp
    · rw [MulEquiv.apply_symm_apply]; group
  have hc : ∀ (d : π.ker) (d' : E'), d' = (f1 : E')⁻¹ * Θ d * f1 →
      (f2 : E')⁻¹ * Θ e * f1 * d' * ((f2 : E')⁻¹ * Θ e * f1)⁻¹ =
        (f2 : E')⁻¹ * Θ (MulAut.conjNormal e d : π.ker) * f2 := fun d d' h1 => by
    rw [h1, MulAut.conjNormal_apply, map_mul, map_mul, map_inv]; group
  refine ⟨_, hπ', fun d' => ?_, fun d1 d2 h1 => ?_⟩
  · obtain ⟨d, h1⟩ := hd d'
    rw [mem_vertexGroup_iff_mem_vertexStabiliser₃ hS hp hH' hG' hN', mem_vertexGroup_iff_mem_vertexStabiliser₃ hS hp hH' hG' hN', MulAut.conjNormal_apply, hc d _ h1, h1, ← a1,
      ← a2, ← mem_vertexGroup_iff_mem_vertexStabiliser₃ hS hp hH hG hN, ← mem_vertexGroup_iff_mem_vertexStabiliser₃ hS hp hH hG hN]
    exact hA d
  · obtain ⟨d, h2⟩ := hd d1
    have m0 := (mem_vertexGroup_iff_mem_vertexStabiliser₃ hS hp hH' hG' hN' _ _).1 d1.2
    rw [h2] at m0
    have m1 : d ∈ G.D v := (mem_vertexGroup_iff_mem_vertexStabiliser₃ hS hp hH hG hN v d).2 ((a1 _).2 m0)
    refine ⟨⟨d, m1⟩, ⟨_, (hA d).1 m1⟩, MulAut.conjNormal_apply _ _, ?_, ?_⟩
    · rw [as_inc_val, as_inc_val]
      exact h2
    · rw [as_inc_val, as_inc_val]
      exact h1.trans (hc d _ h2)

theorem equivariant_of_induced₃ (hS : Stab_Cut p) (hp : p ≠ 2) (hH : Hyp p π α β x) (hG : G.Good p x g) (hN : Nodes π x G.c)
    (hH' : Hyp p π' α' β' x') (hG' : G'.Good p x' g') (hN' : Nodes π' x' G'.c) {δ : GraphFieldBijection C C'} {Θ : E ≃* E'}
    (hπ : ∀ e : E, π' (Θ e) = π e) (hs : ∀ v : Fin (G.r + 1), ProPCurveIsomorphisms.Semi p 1 (δ.ψ v)) (hδ : δ.Ind Θ) : δ.Eqv := by
  intro e v w A hA
  refine (hδ v).elim fun f1 a => a.elim fun T1 a1 => (hδ w).elim fun f2 a => a.elim fun T2 a2 => ?_
  refine hA.2.elim fun T a0 => ?_
  refine (induced_equivariant_at_vertex hS hp hH hG hN hH' hG' hN' hπ a1.1 a2.1 hA.1).elim fun e' b => ?_
  have s0 : (C v).SemiT (C w) (π' e') T := fun s =>
    (a0.1 s).trans (congrArg (fun a : Γ => (C w).cs ((a : padicAbsGaloisGroup p) s)) b.1.symm)
  have s3 := tower_semilinear_symm_trans_trans (tower_semilinear_of_semilinear_of_over (hs v) a1.2.1) s0 (tower_semilinear_of_semilinear_of_over (hs w) a2.2.1)
  have s4 := tower_over_symm_trans_trans a1.2.1 a0.2.1 a2.2.1
  refine ⟨e', _, b.1, ⟨b.2.1, _, s3, s4, fun d1 d2 h1 => ?_⟩,
    fun z => congrArg (fun a => δ.ψ w (A a)) ((δ.ψ v).symm_apply_apply z).symm⟩
  exact (b.2.2 d1 d2 h1).elim fun c1 c => c.elim fun c2 c =>
    tower_conj_symm_trans_trans (a1.2.2 _ _ c.2.1) (a0.2.2 c1 c2 c.1) (a2.2.2 _ _ c.2.2)

end
end AbsoluteGrothendieck.MarkedGraphOfGroups
