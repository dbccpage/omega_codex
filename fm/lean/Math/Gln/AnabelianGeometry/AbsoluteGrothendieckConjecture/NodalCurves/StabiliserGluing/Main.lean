import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.StabiliserGluing.StabiliserData
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.StabiliserGluing.GluedHomomorphism
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.StabiliserGluing.Bijectivity
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.StabiliserGluing.EdgeDoubleCosets
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.GaloisActionStatement

namespace AbsoluteGrothendieck.MarkedGraphOfGroups
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem ext1_main : StabiliserIsosGlueToFlagFixing p := by
  intro hS hLm hp Γ E _ _ _ _ _ _ π g n α β x E' _ _ _ _ _ _ π' g' α' β' x' k k' G G' I Θ φ s hH hH' hG hN hG' hN'
    hL hv he
  have : CompactSpace π.ker := ClosedSurfaceGroups.InertiaExtension.compactSpace_ker_galois_extension p π hH.2.1
  have : CompactSpace π'.ker := ClosedSurfaceGroups.InertiaExtension.compactSpace_ker_galois_extension p π' hH'.2.1
  have := compactSpace_vertexStabiliser₃ hS hp hH hG hN 0
  have := compactSpace_vertexGroup₄ hH hG
  have := compactSpace_vertexGroup₄ hH' hG'
  obtain ⟨-, -, -, -, hK, hE, hF, -⟩ := hS hp Γ E' π' g' n α' β' x' k' G' hH' hG' hN'
  have hP := hLm _ k n G hG.2.2.2.2.1
  let Θ0 : ∀ v : Fin (G.r + 1), VertexStabiliser₂ G v →* E' := fun v => (VertexStabiliser₂ G' (I.σ v)).subtype.comp (Θ v).toMonoidHom
  let φ0 : ∀ v : Fin (G.r + 1), G.D v →* π'.ker := fun v => (G'.D (I.σ v)).subtype.comp (φ v).toMonoidHom
  have h0 : ∀ (v : Fin (G.r + 1)) (d : G.D v), Θ0 v (inc G v d) = φ0 v d := fun v d =>
    congrArg Subtype.val ((hv v).2.2.2.1 d)
  have hc : G.Cmp φ0 s := ex_cmp hS hp hH hG hN h0 he
  obtain ⟨⟨ψ, q⟩, ⟨hψ, -, ho⟩, -⟩ := hP π'.ker hH'.2.2.2.1 φ0 s
    (fun v => continuous_subtype_val.comp (hv v).2.1) hc
  have hD := ex_dat hS hp hH hG hN (Θ := Θ0) (fun v => (hv v).2.2.1) h0 he ho
  have hy : ∀ b : GraphFlag k n, ∃ a : G'.D (I.σ (G.vx b)),
      (φ _ (G.yD b) : π'.ker) = a * G'.y (I.τ b) * (a : π'.ker)⁻¹ := fun b => by
    obtain ⟨a, ha⟩ := isConj_iff.1 ((hv (G.vx b)).2.2.2.2 ⟨b, rfl⟩ ⟨I.τ b, I.hvx b⟩ rfl).symm
    exact ⟨a, (congrArg Subtype.val ha).symm⟩
  obtain ⟨A, a1, a2⟩ := ex_A I hL hH'.2.2.2.1 hH'.2.2.2.2.1 hG'.1.2.1 (fun w => (hG'.1.1 w).1)
    (fun b => (hF b).2.2.2.2.1) φ s hy hc
  have hb := ex_bij I hL hP (hLm _ k' n G' hG'.2.2.2.2.1) hG.1.2.1 hG'.1.2.1 hH.2.2.2.1 hH'.2.2.2.1 φ
    (fun v => as_symm_cont (φ v) (hv v).2.1) A a1 ψ q hψ ho.1 fun e => by rw [← a2]; exact ho.2 e
  obtain ⟨Ψ, hΨ, c⟩ := ex_hom hP hG.1.2.1 hH'.2.2.2.1 hψ
    ((continuous_const.mul (continuous_subtype_val.comp (hv 0).1)).mul continuous_const) hD
  have c1 : ∀ (f : π.ker) (z : E1 G), (z : E) = f → Ψ z = ψ f := fun f z e => by
    rw [c 0 f 1 z (e.trans (mul_one _).symm), map_one, mul_one]
  have c2 : ∀ (v : Fin (G.r + 1)) (γ : VertexStabiliser₂ G v) (z : E1 G), (z : E) = γ → Ψ z = q v * Θ v γ * (q v : E')⁻¹ :=
    fun v γ z e => by
      rw [c v 1 γ z (e.trans (one_mul _).symm), map_one, Subgroup.coe_one, one_mul]; rfl
  have c3 : ∀ z : E1 G, π' (Ψ z) = π z := fun z => by
    obtain ⟨f, γ, e⟩ := hD.dec 0 z z.2
    exact ex_Y_pi hD ⟨f, γ, e, c 0 f γ z e⟩
  have c4 : ∀ z : E1 G, Ψ z ∈ E1 G' := fun z => by
    obtain ⟨f, γ, e⟩ := hD.dec 0 z z.2
    rw [c 0 f γ z e]
    exact mul_mem (hK (ψ f).2) (mul_mem (mul_mem (hK (q 0).2) (Θ 0 γ).2.1) (inv_mem (hK (q 0).2)))
  have hB := ex_five hD.ker (Ψ.codRestrict (E1 G') c4) (fun y => by
    obtain ⟨f, γ, e⟩ := ex_dec (hE (I.σ 0)).2.1 y y.2
    obtain ⟨η, rfl⟩ := (Θ 0).surjective γ
    exact ⟨⟨η, η.2.1⟩, by rw [e, map_mul, f.2, one_mul]; exact ((hv 0).2.2.1 η).symm⟩) c3 c1 hb
  refine ⟨MulEquiv.ofBijective _ hB, q, hΨ.subtype_mk c4, c3, fun j z e => ?_, c2⟩
  obtain ⟨a, ha⟩ := hy (Sum.inr j)
  have i1 : IsConj (ψ (G.y (Sum.inr j))) (ψ (x j)) := ψ.map_isConj (hG.2.2.2.2.2.2 j)
  have i2 : IsConj (G'.y (Sum.inr j)) (ψ (G.y (Sum.inr j))) := isConj_iff.2 ⟨q (G.vx (Sum.inr j)) * a, by
    rw [hL j] at ha
    have h1 : ψ (G.y (Sum.inr j)) = q _ * φ _ (G.yD (Sum.inr j)) * (q _)⁻¹ := ho.1 _ (G.yD (Sum.inr j))
    rw [h1, ha]; group⟩
  obtain ⟨f, hf⟩ := isConj_iff.1 (((hG'.2.2.2.2.2.2 j).symm.trans i2).trans i1)
  exact ⟨f, (c1 _ z e).trans (congrArg Subtype.val hf).symm⟩

theorem ext_main : Ext_Cut p := by
  intro hS hLm hp Γ E _ _ _ _ _ _ π g n α β x E' _ _ _ _ _ _ π' g' α' β' x' k k' G G' I Θ φ s hH hH' hG hN hG' hN'
    h1 h1' hL hv he
  obtain ⟨Ψ, q, c0, c1, c2, c3⟩ := ext1_main p hS hLm hp Γ E π g n α β x E' π' g' α' β' x' k k' G G' I Θ φ s
    hH hH' hG hN hG' hN' hL hv he
  have m : ∀ z : E, z ∈ E1 G := fun z => h1 ▸ Subgroup.mem_top z
  have hc : Continuous fun z : E => (Ψ ⟨z, m z⟩ : E') :=
    continuous_subtype_val.comp (c0.comp (continuous_id.subtype_mk m))
  exact ⟨((Subgroup.topEquiv.symm.trans (MulEquiv.subgroupCongr h1.symm)).trans Ψ).trans
    ((MulEquiv.subgroupCongr h1').trans Subgroup.topEquiv), q,
    ⟨hc, fun z => c1 ⟨z, m z⟩,
      fun j => c2 j ⟨x j, m _⟩ rfl⟩, fun v γ => c3 v γ ⟨γ, m _⟩ rfl⟩

end
end AbsoluteGrothendieck.MarkedGraphOfGroups
