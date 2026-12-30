import Gln.GaussianModel.FormsAsCovers.Boundary.TriangularPlaces.BallPoints

noncomputable section
namespace FormsAsCovers.Boundary.Bars
open Grand Grand.𝔸 Grand.Chain Grand.Chain.Blocks MeasureTheory Set Filter Topology
open Matrix hiding vec
variable {n : ℕ} {w : ℝ} {S : Radii n} {g : GL (Fin n) 𝔸} {c : Chain n} {φ : Test (Fin n) ℝ}

theorem isBall_move {s} (h : IsBall S s) (g) (p : 0 < w) : IsBall (S.move g p) s := ⟨fun a => Radii.ae_move g p (h.1 a), h.2⟩

theorem exists_graph_move (γ : Graph (Fin n)) (g : GL (Fin n) 𝔸) (p : 0 < w) :
    ∃ δ : Graph (Fin n), δ.m = γ.m ∧ ∀ t t', ENNReal.ofReal w • (γ.shell t t').map (g.1 *ᵥ ·) = δ.shell t t' := by
  let L (g : GL (Fin n) 𝔸) : (Fin γ.ℓ ⊕ Fin n → 𝔸) →ₗ[ℚ] Fin γ.ℓ ⊕ Fin n → 𝔸 :=
    (LinearEquiv.sumArrowLequivProdArrow _ _ ℚ 𝔸).symm.toLinearMap ∘ₗ (LinearMap.funLeft ℚ 𝔸 .inl).prod (g.1.mulVecLin.restrictScalars ℚ ∘ₗ pt)
  have cont (g) : Continuous (L g) := continuous_pi (Sum.rec (fun i => continuous_apply (Sum.inl i)) (continuous_pi_iff.1 ((continuous_mulVec g.1).comp continuous_pt)))
  have inv (g z) : L g⁻¹ (L g z) = z := funext (Sum.rec (fun _ => rfl) (congrFun (inv_mulVec_mulVec g (pt z))))
  have h : IsHaar (γ.H.comap (L g⁻¹)).toAddSubgroup (γ.μ.map (L g)) := γ.haar.map (L g).toAddMonoidHom (cont g) (γ.haar.isClosed.preimage (cont _))
    (le_antisymm (AddSubgroup.map_le_iff_le_comap.2 fun z m => show L g⁻¹ (L g z) ∈ γ.H by rwa [inv]) fun z m => ⟨_, m, by simpa using inv g⁻¹ z⟩)
    fun K k => ⟨_, k.image (cont g⁻¹), fun z _ m => ⟨_, m, inv g z⟩⟩
  refine ⟨⟨γ.ℓ, γ.m, _, _, h.smul p, fun m => γ.waste_eq (z := L g⁻¹ _) m⟩, rfl, fun t t' => Measure.ext_of_lintegral _ fun F m => ?_⟩
  rw [Graph.lintegral_shell _ m, lintegral_smul_measure, lintegral_map m (continuous_mulVec _).measurable,
    γ.lintegral_shell (F := fun x => F (g.1 *ᵥ x)) (m.comp (continuous_mulVec _).measurable), smul_eq_mul, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun r => ?_
  dsimp only
  rw [lintegral_smul_measure, lintegral_map (by fun_prop) (cont g).measurable]; rfl

theorem Blocked.move (h : Blocked S) (g) (p : 0 < w) : Blocked (S.move g p) := fun s => (h s).imp (isBall_move · g p) fun ⟨γ, hm, m⟩ =>
  have ⟨δ, e, k⟩ := exists_graph_move γ.toGraph g p
  ⟨⟨δ, γ.ρ, γ.mono, γ.scale_eq, fun l => by rw [← k, ← γ.green_eq l]; rfl, fun m => (γ.ends m).imp fun _ => .imp_left (isBall_move · g p)⟩, e.trans_le hm, m⟩

theorem Whole.smul (h : Whole c) (g : GL (Fin n) 𝔸) : Whole (g • c) := ⟨h.fwd.move g one_pos, h.bwd.move (dualGL g) (absDet_pos g⁻¹)⟩

theorem upto_move {c' : Chain n} {p : 0 < w} (e : c'.fwd.1 = c.fwd.1.move g p) (z : φ 0 = 0) (s) : c'.upto s φ = w * c.upto s (g⁻¹ • φ) := by
  have a := (c'.tendsto_upto_atBot z).const_sub (c'.upto s φ)
  have b := ((c.tendsto_upto_atBot (φ := g⁻¹ • φ) (by simpa)).const_sub (c.upto s (g⁻¹ • φ))).const_mul w
  rw [sub_zero] at a b
  exact tendsto_nhds_unique_of_eventuallyEq a b ((eventually_le_atBot s).mono fun _ l => by simp only [upto_sub _ l, e, Radii.integral_move])

theorem upto_smul (c : Chain n) (g : GL (Fin n) 𝔸) (z : φ 0 = 0) (s) : (g • c).upto s φ = c.upto s (g⁻¹ • φ) :=
  (upto_move (c := c) (c' := g • c) (g := g) (p := one_pos) rfl z s).trans (one_mul _)

theorem upto_smul_mirror (c : Chain n) (g : GL (Fin n) 𝔸) (z : φ 0 = 0) (s) :
    (g • c).mirror.upto s φ = absDet g⁻¹ * c.mirror.upto s ((dualGL g)⁻¹ • φ) :=
  upto_move (c := c.mirror) (c' := (g • c).mirror) (g := dualGL g) (p := absDet_pos g⁻¹) rfl z s

end FormsAsCovers.Boundary.Bars
