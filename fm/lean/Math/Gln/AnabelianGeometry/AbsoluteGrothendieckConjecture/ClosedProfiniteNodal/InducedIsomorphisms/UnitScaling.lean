import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedProfiniteNodal.NodalDataIntermediateStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalDataProfiniteIntegers.InducedIsomorphisms.GluingBijective

namespace AbsoluteGrothendieck.ClosedProfiniteNodalTheorem
open AbsoluteGrothendieck.NodalCurveGraphOfGroups
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.ClassGroupPTorsion AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspGroups₂ AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂ AbsoluteGrothendieck.MarkedGraphOfGroups
open AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal (PreAll IsCompatiblePrimitiveRootSystem₃)
open AbsoluteGrothendieck.L0 (Qb)
noncomputable section
variable {p : ℕ} [Fact p.Prime]

section
variable {F E J : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [T2Space F] [Group E]
  [TopologicalSpace E] {C : Cv p F E J} {ε : ℕ+ → Qb p} {ι : F →* E} {pr : E →* padicAbsGaloisGroup p} {y w : J → F}
  {u h : ProfiniteInt₂ˣ} {g : ℕ}

theorem isA_of_unit_pow_generators (hC : IsMaximalUnramifiedTower C ε ι pr y ((u * h : ProfiniteInt₂ˣ) : ProfiniteInt₂) g) (hw : ∀ c : J, PwA (y c) u (w c)) :
    IsMaximalUnramifiedTower C ε ι pr w h g := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11⟩ := hC
  refine ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, fun c => ?_⟩
  obtain ⟨γ, z, b1, b2, b3⟩ := a11 c
  refine ⟨γ, z, b1, ?_, b3⟩
  have := profinitePow_trans (profinitePow_unit_symm (hw c)) b2
  rwa [Units.val_mul, Units.inv_mul_cancel_left] at this

theorem cvA_of_unit_pow_generators (hV : IsAffineHyperbolicExtension ι pr y g) (hw : ∀ c : J, PwA (y c) u (w c)) : IsAffineHyperbolicExtension ι pr w g := by
  obtain ⟨a1, a2, a3, a4, a5, m, α, β, z, ev, b1, b2, b3, b4⟩ := hV
  refine ⟨a1, a2, a3, a4, a5, m, α, β, z, ev, b1, b2, b3, fun j => ?_⟩
  obtain ⟨t, ht⟩ := b4 j
  exact ⟨t, ht.trans (cyc_conj_eq_cyc_conj t (procyclic_eq_of_profinitePow_unit (hw _)).symm)⟩
end

theorem exists_thickness_unit_mul {Γ : Subgroup (padicAbsGaloisGroup p)} {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
    {π : E →* Γ} {k n : ℕ} {G : CuspidalGraphOfGroups π.ker k n} {C : Cvs G} {ε : ℕ+ → Qb p} {h : Fin (G.r + 1) → ProfiniteInt₂ˣ}
    {v w : Fin (G.r + 1)} {b1 : FlagAtVertex G v} {b2 : FlagAtVertex G w} {t : π.ker} {s1 : (C v).M} {s2 : (C w).M}
    {θ : E → ProfiniteInt₂} (u : ProfiniteInt₂ˣ) (hθ : IsThicknessClass C ε h b1 b2 t s1 s2 θ) :
    ∃ θ1 : E → ProfiniteInt₂, IsThicknessClass C ε (fun v : Fin (G.r + 1) => u * h v) b1 b2 t s1 s2 θ1 := by
  obtain ⟨O1, O2, κ1, κ2, a1, a2, a3, a4, a5⟩ := hθ
  refine ⟨fun e => u * θ e, O1, O2, κ1, κ2, a1, a2, a3, a4, fun γ γ' b c => ?_⟩
  simp only [a5 γ γ' b c, Units.val_mul]
  ring

section
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [T2Space F] {k n : ℕ}

abbrev graphWithGenerators (G : CuspidalGraphOfGroups F k n) (w : ∀ b : GraphFlag k n, G.D (G.vx b)) : CuspidalGraphOfGroups F k n :=
  { G with y := fun b : GraphFlag k n => w b, hy := fun b : GraphFlag k n => (w b).2 }

theorem conj_mul_eq_one_of_pwA {P : Type} [Group P] [TopologicalSpace P] [IsTopologicalGroup P] [T2Space P] {s a b a' b' : P}
    {u : ProfiniteInt₂} (ha : PwA a u a') (hb : PwA b u b') (h : s * a * s⁻¹ * b = 1) : s * a' * s⁻¹ * b' = 1 := by
  have h1 := profinitePow_conj s ha
  rw [eq_inv_of_mul_eq_one_left h] at h1
  rw [profinitePow_unique h1 (profinitePow_inv_base hb), inv_mul_cancel]

variable {G : CuspidalGraphOfGroups F k n} {w : ∀ b : GraphFlag k n, G.D (G.vx b)} {u : ProfiniteInt₂ˣ}

theorem relations_graphWithGenerators (hw : ∀ b : GraphFlag k n, PwA (G.yD b) u (w b)) (hR : ex_Rel G) : ex_Rel (graphWithGenerators G w) := fun e =>
  conj_mul_eq_one_of_pwA (profinitePow_map (G.D _).subtype continuous_subtype_val (hw _))
    (profinitePow_map (G.D _).subtype continuous_subtype_val (hw _)) (hR e)

theorem presT_graphWithGenerators (hw : ∀ b : GraphFlag k n, PwA (G.yD b) u (w b)) (hP : ProfinitePresentationProperty G) : ProfinitePresentationProperty (graphWithGenerators G w) := by
  intro P _ _ _ _ _ _ φ s hφ hc
  exact hP P φ s hφ fun e =>
    conj_mul_eq_one_of_pwA (profinitePow_map (φ _) (hφ _) (profinitePow_unit_symm (hw _))) (profinitePow_map (φ _) (hφ _) (profinitePow_unit_symm (hw _))) (hc e)

theorem cyc_self_normalizing_of_cyc_eq {y z : F} (e : Cyc z = Cyc y) (hN : ∀ f : F, f⁻¹ * y * f ∈ Cyc y → f ∈ Cyc y) (f : F)
    (h : f⁻¹ * z * f ∈ Cyc z) : f ∈ Cyc z := by
  have h1 := grp_le_of_mem h (by simpa only [inv_inv] using conj_mem_cyc_conj_of_mem₂ f⁻¹ (e.ge (grp_self y)))
  rw [e] at h1 ⊢
  exact hN f h1
end

section
variable {F F' : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [Group F'] [TopologicalSpace F']
  [IsTopologicalGroup F'] {k k' n : ℕ} {G : CuspidalGraphOfGroups F k n} {G' : CuspidalGraphOfGroups F' k' n}

theorem exists_vertex_maps_edge_elements_eq (I : CuspidalGraphOfGroups.Iso G G') (hL : Legs I)
    (hM : ∀ (b : GraphFlag k' n) (f : F'), f⁻¹ * G'.y b * f ∈ Cyc (G'.y b) → f ∈ Cyc (G'.y b)) (hR : ex_Rel G')
    (hc : ∀ w : Fin (G'.r + 1), IsClosed (G'.D w : Set F'))
    (φ : ∀ v : Fin (G.r + 1), G.D v ≃* G'.D (I.σ v)) (s : Fin k → F')
    (h1 : ∀ b : GraphFlag k n, ∃ a : G'.D (I.σ (G.vx b)), (φ _ (G.yD b) : F') = a * G'.y (I.τ b) * (a : F')⁻¹)
    (h2 : ∀ e : Fin k, s e * φ _ (G.yD (Sum.inl (e, false))) * (s e)⁻¹ * φ _ (G.yD (Sum.inl (e, true))) = 1) :
    ∃ A : ∀ b : GraphFlag k n, G.D (G.vx b),
      (∀ b : GraphFlag k n, (φ _ (G.yD b) : F') = φ _ (A b) * G'.y (I.τ b) * (φ _ (A b) : F')⁻¹) ∧
      ∀ e : Fin k, s e = φ _ (A (Sum.inl (e, true))) * ex_T G' (I.τ (Sum.inl (e, true))) *
        (φ _ (A (Sum.inl (e, false))) : F')⁻¹ := by
  choose a ha using h1
  have h3 : ∀ b : GraphFlag k n, ∃ c : G'.D (I.σ (G.vx b)), (φ _ (G.yD b) : F') = c * G'.y (I.τ b) * (c : F')⁻¹ ∧
      (∀ e : Fin k, b = Sum.inl (e, true) → c = a b) ∧ ∀ e : Fin k, b = Sum.inl (e, false) →
        s e = a (Sum.inl (e, true)) * ex_T G' (I.τ (Sum.inl (e, true))) * (c : F')⁻¹ := by
    rintro (⟨e, _ | _⟩ | j)
    · obtain ⟨a', e1⟩ := (ex_leg hL).1 (e, true)
      have e2 : I.τ (Sum.inl (e, false)) = flip (Sum.inl a') := by rw [← e1]; exact I.hfl (Sum.inl (e, true))
      have h4 := ex_T_rel hR a'
      rw [← e2, ← e1] at h4
      have h5 := h2 e
      rw [ha, ha] at h5
      have h6 := ex_cen h4 h5
      have h7 := (Subgroup.inv_mem_iff _).1 <| hM _ (((ex_T G' (I.τ (Sum.inl (e, true))))⁻¹ * (a (Sum.inl (e, true)) : F')⁻¹ *
        s e * a (Sum.inl (e, false)))⁻¹) (by rw [inv_inv, h6]; exact CuspGroups₂.grp_self _)
      have h8 : Cyc (G'.y (I.τ (Sum.inl (e, false)))) ≤ G'.D (I.σ (G.vx (Sum.inl (e, false)))) := by
        rw [← I.hvx]
        exact Subgroup.topologicalClosure_minimal _ (Subgroup.zpowers_le.2 (G'.hy _)) (hc _)
      refine ⟨a _ * (⟨_, h8 h7⟩ : G'.D _)⁻¹, ?_, fun _ h => by simp at h, fun e3 h => ?_⟩
      · rw [ha, Subgroup.coe_mul, Subgroup.coe_inv]
        exact conj_eq_conj_mul_inv_of_conj_eq h6 _
      · obtain rfl : e = e3 := by simpa using h
        rw [Subgroup.coe_mul, Subgroup.coe_inv]; group
    · exact ⟨a _, ha _, fun _ _ => rfl, fun _ h => by simp at h⟩
    · exact ⟨a _, ha _, fun _ _ => rfl, fun _ h => by simp at h⟩
  choose c c1 c2 c3 using h3
  refine ⟨fun b => (φ _).symm (c b), fun b => ?_, fun e => ?_⟩
  · rw [MulEquiv.apply_symm_apply]; exact c1 b
  · rw [MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply, c2 _ e rfl]; exact c3 _ e rfl
end

end
end AbsoluteGrothendieck.ClosedProfiniteNodalTheorem
