import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalDataProfiniteIntegers.InducedIsomorphisms.FlagGroupNormalisers
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.StabiliserGluing.EdgeDoubleCosets

namespace AbsoluteGrothendieck.NodalCurveGraphOfGroups
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.ClassGroupPTorsion AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspGroups₂ AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂ AbsoluteGrothendieck.MarkedGraphOfGroups
open AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal (PreAll IsCompatiblePrimitiveRootSystem₃)
open AbsoluteGrothendieck.ProfiniteNodalTheorem (HasHyperbolicVertexGroups PresAll MarkedSurfaceExtensionHypotheses Nod Can)
open AbsoluteGrothendieck.L0 (Qb)
open AbsoluteGrothendieck.CrossedProductExtension (Fx)
noncomputable section
variable {p : ℕ} [Fact p.Prime]
section

variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] {k n : ℕ}

theorem fundamentalGroup_hom_eq_conj {G : CuspidalGraphOfGroups F k n} (hP : ProfinitePresentationProperty G) (hR : ex_Rel G) {P : Type} [Group P] [TopologicalSpace P]
    [IsTopologicalGroup P] [CompactSpace P] [T2Space P] [TotallyDisconnectedSpace P]
    (ψ1 ψ2 : F →* P) (h1 : Continuous ψ1) (h2 : Continuous ψ2) (r : Fin (G.r + 1) → P)
    (hd : ∀ (v : Fin (G.r + 1)) (d : F), d ∈ G.D v → ψ2 d = r v * ψ1 d * (r v)⁻¹)
    (ht : ∀ e : Fin k, ψ2 (G.t e) = r (G.vt e) * ψ1 (G.t e) * (r (G.vo e))⁻¹) :
    (∀ v : Fin (G.r + 1), r v = r 0) ∧ ∀ f : F, ψ2 f = r 0 * ψ1 f * (r 0)⁻¹ := by
  have hc : G.Cmp (fun v => ψ1.comp (G.D v).subtype) (fun e => ψ1 (G.t e)) := fun e => by
    have h := congrArg ψ1 (hR e)
    rw [map_mul, map_mul, map_mul, map_inv, map_one] at h
    exact h
  obtain ⟨a, -, ha⟩ := hP P _ _ (fun v => h1.comp continuous_subtype_val) hc
  have e1 := ha (ψ1, fun _ => 1) ⟨h1, rfl, fun v d => by simp, fun e => by simp⟩
  have e2 := ha ((MulAut.conj (r 0)⁻¹).toMonoidHom.comp ψ2, fun v => (r 0)⁻¹ * r v)
    ⟨(continuous_const.mul h2).mul continuous_const, inv_mul_cancel _, fun v d => by
      change (r 0)⁻¹ * ψ2 d * (r 0)⁻¹⁻¹ = (r 0)⁻¹ * r v * ψ1 d * ((r 0)⁻¹ * r v)⁻¹
      rw [hd v d d.2]; group, fun e => by
      change (r 0)⁻¹ * ψ2 (G.t e) * (r 0)⁻¹⁻¹ = (r 0)⁻¹ * r _ * ψ1 (G.t e) * ((r 0)⁻¹ * r _)⁻¹
      rw [ht e]; group⟩
  have e3 := e2.trans e1.symm
  refine ⟨fun v => (inv_mul_eq_one.1 (congrFun (congrArg Prod.snd e3) v)).symm, fun f => ?_⟩
  have h : (r 0)⁻¹ * ψ2 f * (r 0)⁻¹⁻¹ = ψ1 f := DFunLike.congr_fun (congrArg Prod.fst e3) f
  rw [← h]; group

end

section

variable {F F' : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
  [TotallyDisconnectedSpace F] [Group F'] [TopologicalSpace F'] [IsTopologicalGroup F'] {k k' n : ℕ}
  {G : CuspidalGraphOfGroups F k n} {G' : CuspidalGraphOfGroups F' k' n}

theorem fundamentalGroup_hom_inverse_edge (I : CuspidalGraphOfGroups.Iso G G') (hL : Legs I) (hP : ProfinitePresentationProperty G') (hR : ex_Rel G)
    (φ : ∀ v : Fin (G.r + 1), G.D v ≃* G'.D (I.σ v)) (hφ : ∀ v : Fin (G.r + 1), Continuous (φ v).symm)
    (A : ∀ b : GraphFlag k n, G.D (G.vx b))
    (hy : ∀ b : GraphFlag k n, (φ _ (G.yD b) : F') = φ _ (A b) * G'.y (I.τ b) * (φ _ (A b) : F')⁻¹) :
    ∃ (ψ : F' →* F) (q : Fin (G'.r + 1) → F), Continuous ψ ∧
      (∀ (v : Fin (G.r + 1)) (d : G.D v), ψ (φ v d) = q (I.σ v) * d * (q (I.σ v))⁻¹) ∧
      ∀ a : Fin k × Bool, ψ (ex_T G' (I.τ (Sum.inl a))) = q (I.σ (G.vx (Sum.inl a))) *
        ((A (Sum.inl a) : F)⁻¹ * ex_T G (Sum.inl a) * A (flip (Sum.inl a))) *
        (q (I.σ (G.vx (flip (Sum.inl a)))))⁻¹ := by
  have h0 : ∀ w : Fin (G'.r + 1), ∃ χ : G'.D w →* F, Continuous χ ∧
      ∀ (v : Fin (G.r + 1)) (d : G.D v) (d' : G'.D w), I.σ v = w → (d' : F') = φ v d → χ d' = d := fun w => by
    obtain ⟨v, rfl⟩ := I.σ.surjective w
    refine ⟨(G.D v).subtype.comp (φ v).symm.toMonoidHom, continuous_subtype_val.comp (hφ v),
      fun v1 d d' h e => ?_⟩
    obtain rfl := I.σ.injective h
    obtain rfl : d' = φ v1 d := Subtype.ext e
    exact congrArg Subtype.val ((φ v1).symm_apply_apply d)
  choose χ hχ hs using h0
  let S : GraphFlag k n → F := fun b => (A b : F)⁻¹ * ex_T G b * A (flip b)
  have hS : ∀ b : GraphFlag k n, S (flip b) = (S b)⁻¹ := fun b => by
    have e : (A (flip (flip b)) : F) = A b := congrArg (fun b => (A b : F)) (graphFlag_flip_flip b)
    change (A (flip b) : F)⁻¹ * ex_T G (flip b) * A (flip (flip b)) = ((A b : F)⁻¹ * ex_T G b * A (flip b))⁻¹
    rw [e, ex_T_flip]; group
  have h1 : ∀ (b : GraphFlag k n) (b' : GraphFlag k' n), I.τ b = b' → χ _ (G'.yD b') = (A b : F)⁻¹ * G.y b * A b := by
    rintro b _ rfl
    refine hs _ (G.vx b) ((A b)⁻¹ * G.yD b * A b) _ (I.hvx b).symm ?_
    rw [map_mul, map_mul, map_inv, Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_inv, hy]
    change G'.y (I.τ b) = _
    group
  have hc : G'.Cmp χ fun e => S (I.τ.symm (Sum.inl (e, true))) := fun e => by
    obtain ⟨a, ha⟩ := (ex_leg hL).2 (e, true)
    have hb : I.τ (flip (Sum.inl a)) = Sum.inl (e, false) := by rw [I.hfl, ha]; rfl
    have h2 := ex_T_rel hR a
    change S (I.τ.symm (Sum.inl (e, true))) * _ * (S (I.τ.symm (Sum.inl (e, true))))⁻¹ * _ = 1
    rw [h1 _ _ ha, h1 _ _ hb, ← ha, Equiv.symm_apply_apply, eq_inv_of_mul_eq_one_right h2]
    simp only [S]; group
  obtain ⟨⟨ψ, q⟩, ⟨hψ, -, o1, o2⟩, -⟩ := hP F χ _ hχ hc
  refine ⟨ψ, q, hψ, fun v d => ?_, fun a => ?_⟩
  · exact (o1 _ (φ v d)).trans (by rw [hs _ v d _ rfl rfl])
  · obtain ⟨a', ha⟩ := (ex_leg hL).1 a
    have h3 := ex_half (Q := fun b' : GraphFlag k' n => ψ (ex_T G' b') =
        q (G'.vx b') * S (I.τ.symm b') * (q (G'.vx (flip b')))⁻¹) (fun b' h => by
      obtain ⟨b, rfl⟩ := I.τ.surjective b'
      rw [Equiv.symm_apply_apply] at h
      rw [ex_T_flip, map_inv, h, graphFlag_flip_flip, ← I.hfl, Equiv.symm_apply_apply, hS]; group) o2 a'
    rw [← ha, Equiv.symm_apply_apply, ← I.hfl, I.hvx, I.hvx] at h3
    exact h3

end

variable {F F' : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [Group F'] [TopologicalSpace F']
  [IsTopologicalGroup F'] [CompactSpace F'] [T2Space F'] [TotallyDisconnectedSpace F'] {k k' n g m : ℕ}
  {G : CuspidalGraphOfGroups F k n} {G' : CuspidalGraphOfGroups F' k' n} {α β : Fin g → F'} {x : Fin m → F'}

theorem exists_flag_conjugators_edge_eq (I : CuspidalGraphOfGroups.Iso G G') (hL : Legs I) (hM : IsRigidProfiniteGraph G') (hR : ex_Rel G')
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
      have h7 := (Subgroup.inv_mem_iff _).1 <| flagGroup_self_normalizing hM hc hR (f := ((ex_T G' (I.τ (Sum.inl (e, true))))⁻¹ * (a (Sum.inl (e, true)) : F')⁻¹ *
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
end AbsoluteGrothendieck.NodalCurveGraphOfGroups
