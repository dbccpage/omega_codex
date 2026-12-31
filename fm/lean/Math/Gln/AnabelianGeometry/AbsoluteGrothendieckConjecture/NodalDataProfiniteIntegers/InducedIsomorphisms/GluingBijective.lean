import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalDataProfiniteIntegers.InducedIsomorphisms.MapsFromFundamentalGroup
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.StabiliserGluing.GluedHomomorphism

namespace AbsoluteGrothendieck.NodalCurveGraphOfGroups
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.ClassGroupPTorsion AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspGroups₂ AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂ AbsoluteGrothendieck.MarkedGraphOfGroups
open AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal (PreAll IsCompatiblePrimitiveRootSystem₃)
open AbsoluteGrothendieck.ProfiniteNodalTheorem (HasHyperbolicVertexGroups PresAll MarkedSurfaceExtensionHypotheses Nod Can)
open AbsoluteGrothendieck.L0 (Qb)
open AbsoluteGrothendieck.CrossedProductExtension (Fx)
noncomputable section
variable {p : ℕ} [Fact p.Prime]
section

variable {F F' : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
  [TotallyDisconnectedSpace F] [Group F'] [TopologicalSpace F'] [IsTopologicalGroup F'] [CompactSpace F']
  [T2Space F'] [TotallyDisconnectedSpace F'] {k k' n : ℕ} {G : CuspidalGraphOfGroups F k n} {G' : CuspidalGraphOfGroups F' k' n}

theorem glued_hom_bijective (I : CuspidalGraphOfGroups.Iso G G') (hL : Legs I) (hP : ProfinitePresentationProperty G) (hP' : ProfinitePresentationProperty G') (hR : ex_Rel G)
    (hR' : ex_Rel G')
    (φ : ∀ v : Fin (G.r + 1), G.D v ≃* G'.D (I.σ v)) (hφ : ∀ v : Fin (G.r + 1), Continuous (φ v).symm)
    (A : ∀ b : GraphFlag k n, G.D (G.vx b))
    (hy : ∀ b : GraphFlag k n, (φ _ (G.yD b) : F') = φ _ (A b) * G'.y (I.τ b) * (φ _ (A b) : F')⁻¹)
    (ψ : F →* F') (q : Fin (G.r + 1) → F') (hψ : Continuous ψ)
    (hd : ∀ (v : Fin (G.r + 1)) (d : G.D v), ψ d = q v * φ v d * (q v)⁻¹)
    (ht : ∀ e : Fin k, ψ (G.t e) = q (G.vt e) * (φ _ (A (Sum.inl (e, true))) * ex_T G' (I.τ (Sum.inl (e, true))) *
      (φ _ (A (Sum.inl (e, false))) : F')⁻¹) * (q (G.vo e))⁻¹) : Function.Bijective ψ := by
  obtain ⟨χ, r, hχ, c1, c2⟩ := fundamentalGroup_hom_inverse_edge I hL hP' hR φ hφ A hy
  have ht1 := ex_half (Q := fun b : GraphFlag k n => ψ (ex_T G b) = q (G.vx b) * (φ _ (A b) * ex_T G' (I.τ b) *
      (φ _ (A (flip b)) : F')⁻¹) * (q (G.vx (flip b)))⁻¹) (fun b h => by
    have e : (φ _ (A (flip (flip b))) : F') = φ _ (A b) := congrArg (fun b => (φ _ (A b) : F')) (graphFlag_flip_flip b)
    have e1 : q (G.vx (flip (flip b))) = q (G.vx b) := by rw [graphFlag_flip_flip]
    rw [ex_T_flip, map_inv, h, e, e1, I.hfl, ex_T_flip]; group) ht
  constructor
  · have h := (fundamentalGroup_hom_eq_conj hP hR (MonoidHom.id F) (χ.comp ψ) continuous_id (hχ.comp hψ)
      (fun v => χ (q v) * r (I.σ v)) (fun v d hd1 => by
        change χ (ψ d) = _ * d * _
        rw [hd v ⟨d, hd1⟩, map_mul, map_mul, map_inv, c1]; group) (fun e => by
        change χ (ψ (G.t e)) = _ * G.t e * _
        rw [ht, map_mul, map_mul, map_mul, map_mul, map_inv, map_inv, c1, c1, c2]
        change _ * (_ * (_ * (_ * G.t e * (A (Sum.inl (e, false)) : F)) * (r (I.σ (G.vo e)))⁻¹) * _) * _ = _
        simp only [CuspidalGraphOfGroups.vt, CuspidalGraphOfGroups.vo]; group)).2
    refine (injective_iff_map_eq_one ψ).2 fun f hf => ?_
    have h1 : χ (ψ f) = _ * f * _ := h f
    rw [hf, map_one] at h1
    exact conj_eq_one_iff.1 h1.symm
  · have h := (fundamentalGroup_hom_eq_conj hP' hR' (MonoidHom.id F') (ψ.comp χ) continuous_id (hψ.comp hχ)
      (fun w => ψ (r w) * q (I.σ.symm w)) (fun w d hd1 => by
        obtain ⟨v, rfl⟩ := I.σ.surjective w
        obtain ⟨d1, e⟩ := (φ v).surjective ⟨d, hd1⟩
        obtain rfl : (φ v d1 : F') = d := congrArg Subtype.val e
        change ψ (χ (φ v d1)) = _ * (φ v d1 : F') * _
        rw [c1, map_mul, map_mul, map_inv, hd, Equiv.symm_apply_apply]; group) (fun e => by
        obtain ⟨a, ha⟩ := (ex_leg hL).2 (e, true)
        have e1 : G'.vt e = I.σ (G.vx (Sum.inl a)) := by rw [← I.hvx, ha]; rfl
        have e2 : G'.vo e = I.σ (G.vx (flip (Sum.inl a))) := by rw [← I.hvx, I.hfl, ha]; rfl
        have e3 : G'.t e = ex_T G' (I.τ (Sum.inl a)) := by rw [ha]; rfl
        change ψ (χ (G'.t e)) = _ * G'.t e * _
        rw [e1, e2, e3, c2, map_mul, map_mul, map_mul, map_mul, map_inv, map_inv, hd, hd, ht1,
          Equiv.symm_apply_apply, Equiv.symm_apply_apply]; group)).2
    intro f
    obtain ⟨c, hc⟩ : ∃ c : F', ∀ f : F', ψ (χ f) = c * f * c⁻¹ := ⟨_, h⟩
    exact ⟨χ (c⁻¹ * f * c), by rw [hc]; group⟩

end

variable {Γ E E' : Type} [Group Γ] [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [Group E']
  [TopologicalSpace E'] [IsTopologicalGroup E'] {π : E →* Γ} {π' : E' →* Γ} {k n : ℕ}
  {G : CuspidalGraphOfGroups π.ker k n} {B : Subgroup E} {A : Fin (G.r + 1) → Subgroup E} {Θ : ∀ v : Fin (G.r + 1), A v →* E'}
  {ψ : π.ker →* π'.ker}

variable [T2Space E'] [TotallyDisconnectedSpace E'] [CompactSpace π'.ker]

theorem n6_ex_key (hP : ProfinitePresentationProperty G) (hR : ex_Rel G) (hψ : Continuous ψ) (h : ex_Dat G B A Θ ψ)
    {x : E} (hx : x ∈ B) {y : Fin (G.r + 1) → E'} (hy : ∀ v : Fin (G.r + 1), ex_Y Θ ψ v x (y v)) :
    (∀ v : Fin (G.r + 1), y v = y 0) ∧
      ∀ f : π.ker, (ψ (MulAut.conjNormal x f) : E') = y 0 * ψ f * (y 0)⁻¹ := by
  let r : Fin (G.r + 1) → π'.ker := fun v => ⟨y 0 * (y v)⁻¹, by
    rw [MonoidHom.mem_ker, map_mul, map_inv, ex_Y_pi h (hy 0), ex_Y_pi h (hy v), mul_inv_cancel]⟩
  have hr : r 0 = 1 := Subtype.ext (mul_inv_cancel _)
  obtain ⟨h1, h2⟩ := fundamentalGroup_hom_eq_conj hP hR (ψ.comp (MulAut.conjNormal x : MulAut π.ker).toMonoidHom)
    ((MulAut.conjNormal (y 0) : MulAut π'.ker).toMonoidHom.comp ψ) (hψ.comp (continuous_conjNormal_ker₃ x))
    ((continuous_conjNormal_ker₃ (y 0)).comp hψ) r (fun v d hd => Subtype.ext (by
      change y 0 * ψ d * (y 0)⁻¹ = y 0 * (y v)⁻¹ * ψ (MulAut.conjNormal x d) * (y 0 * (y v)⁻¹)⁻¹
      rw [ex_Y_D h (hy v) hd]; group)) (fun e => Subtype.ext (by
      change y 0 * ψ (G.t e) * (y 0)⁻¹ =
        y 0 * (y (G.vt e))⁻¹ * ψ (MulAut.conjNormal x (G.t e)) * (y 0 * (y (G.vo e))⁻¹)⁻¹
      rw [ex_Y_t h hx (hy _) (hy _)]; group))
  refine ⟨fun v => ?_, fun f => ?_⟩
  · exact (mul_inv_eq_one.1 (congrArg Subtype.val ((h1 v).trans hr))).symm
  · have h3 := h2 f
    rw [hr, one_mul, inv_one, mul_one] at h3
    exact (congrArg Subtype.val h3).symm

theorem exists_continuous_glued_hom [T2Space E] [CompactSpace π.ker] [CompactSpace (A 0)] (hP : ProfinitePresentationProperty G) (hR : ex_Rel G)
    (hψ : Continuous ψ) (hΘ : Continuous (Θ 0)) (h : ex_Dat G B A Θ ψ) :
    ∃ Ψ : B →* E', Continuous Ψ ∧ ∀ (v : Fin (G.r + 1)) (f : π.ker) (γ : A v) (x : B), (x : E) = f * γ →
      Ψ x = ψ f * Θ v γ := by
  choose Y hY using ex_Y_ex h
  have hk := fun x : B => n6_ex_key hP hR hψ h x.2 (y := fun v => Y v x) fun v => hY v x
  have h0 : ∀ (v : Fin (G.r + 1)) (f : π.ker) (γ : A v) (x : B), (x : E) = f * γ → Y 0 x = ψ f * Θ v γ :=
    fun v f γ x e => ((hk x).1 v).symm.trans (ex_Y_uniq h (hY v x) ⟨f, γ, e, rfl⟩)
  have hm : ∀ x x1 : B, Y 0 (x * x1) = Y 0 x * Y 0 x1 := fun x x1 => by
    obtain ⟨f1, γ1, e1⟩ := h.dec 0 x1 x1.2
    obtain ⟨f, γ, e0⟩ := h.dec 0 x x.2
    have e2 : (ψ (MulAut.conjNormal (x : E) f1) : E') = Y 0 x * ψ f1 * (Y 0 x)⁻¹ := (hk x).2 f1
    rw [h0 0 (MulAut.conjNormal (x : E) f1 * f) (γ * γ1) (x * x1) (by
      simp only [Subgroup.coe_mul, MulAut.conjNormal_apply]; rw [e1, e0]; group),
      map_mul, map_mul, Subgroup.coe_mul, e2, h0 0 f γ x e0, h0 0 f1 γ1 x1 e1]
    group
  refine ⟨MonoidHom.mk' (Y 0) hm, ?_, h0⟩
  let m : π.ker × A 0 → B := fun a => ⟨a.1 * a.2, B.mul_mem (h.ker a.1.2) (h.le 0 a.2.2)⟩
  have hc : Continuous m :=
    ((continuous_subtype_val.comp continuous_fst).mul (continuous_subtype_val.comp continuous_snd)).subtype_mk _
  have hq := hc.isClosedMap.isQuotientMap hc fun x => by
    obtain ⟨f, γ, e⟩ := h.dec 0 x x.2
    exact ⟨(f, γ), Subtype.ext e.symm⟩
  refine hq.continuous_iff.2 (Continuous.congr (f := fun a : π.ker × A 0 => (ψ a.1 : E') * Θ 0 a.2) ?_
    fun a => (h0 0 a.1 a.2 (m a) rfl).symm)
  exact (continuous_subtype_val.comp (hψ.comp continuous_fst)).mul (hΘ.comp continuous_snd)

end
end AbsoluteGrothendieck.NodalCurveGraphOfGroups
