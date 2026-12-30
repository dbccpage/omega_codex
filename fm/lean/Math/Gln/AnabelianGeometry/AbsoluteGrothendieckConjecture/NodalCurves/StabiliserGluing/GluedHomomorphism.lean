import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.StabiliserGluing.CompatibleMapsKey

namespace AbsoluteGrothendieck.MarkedGraphOfGroups
open AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights
noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {Γ E E' : Type} [Group Γ] [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [Group E']
  [TopologicalSpace E'] [IsTopologicalGroup E'] {π : E →* Γ} {π' : E' →* Γ} {k n : ℕ}
  {G : CuspidalGraphOfGroups π.ker k n} {B : Subgroup E} {A : Fin (G.r + 1) → Subgroup E} {Θ : ∀ v : Fin (G.r + 1), A v →* E'}
  {ψ : π.ker →* π'.ker}

theorem continuous_conjNormal_ker₃ (x : E) : Continuous (MulAut.conjNormal x : π.ker → π.ker) :=
  continuous_induced_rng.2 ((continuous_const.mul continuous_subtype_val).mul continuous_const)

variable [T2Space E'] [TotallyDisconnectedSpace E'] [CompactSpace π'.ker]

theorem ex_key (hP : G.IsProPPresentation p) (hR : ex_Rel G) (hp : ProP p π'.ker) (hψ : Continuous ψ) (h : ex_Dat G B A Θ ψ)
    {x : E} (hx : x ∈ B) {y : Fin (G.r + 1) → E'} (hy : ∀ v : Fin (G.r + 1), ex_Y Θ ψ v x (y v)) :
    (∀ v : Fin (G.r + 1), y v = y 0) ∧
      ∀ f : π.ker, (ψ (MulAut.conjNormal x f) : E') = y 0 * ψ f * (y 0)⁻¹ := by
  let r : Fin (G.r + 1) → π'.ker := fun v => ⟨y 0 * (y v)⁻¹, by
    rw [MonoidHom.mem_ker, map_mul, map_inv, ex_Y_pi h (hy 0), ex_Y_pi h (hy v), mul_inv_cancel]⟩
  have hr : r 0 = 1 := Subtype.ext (mul_inv_cancel _)
  obtain ⟨h1, h2⟩ := ex_uniq hP hR hp (ψ.comp (MulAut.conjNormal x : MulAut π.ker).toMonoidHom)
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

theorem ex_hom [T2Space E] [CompactSpace π.ker] [CompactSpace (A 0)] (hP : G.IsProPPresentation p) (hR : ex_Rel G)
    (hp : ProP p π'.ker) (hψ : Continuous ψ) (hΘ : Continuous (Θ 0)) (h : ex_Dat G B A Θ ψ) :
    ∃ Ψ : B →* E', Continuous Ψ ∧ ∀ (v : Fin (G.r + 1)) (f : π.ker) (γ : A v) (x : B), (x : E) = f * γ →
      Ψ x = ψ f * Θ v γ := by
  choose Y hY using ex_Y_ex h
  have hk := fun x : B => ex_key hP hR hp hψ h x.2 (y := fun v => Y v x) fun v => hY v x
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

omit [TopologicalSpace E] [IsTopologicalGroup E] [TopologicalSpace E'] [IsTopologicalGroup E'] [T2Space E']
  [TotallyDisconnectedSpace E'] [CompactSpace π'.ker] in
theorem ex_five {B' : Subgroup E'} (hk : π.ker ≤ B) (Ψ : B →* B') (hπ : ∀ y : B', ∃ x : B, π x = π' y)
    (h1 : ∀ x : B, π' (Ψ x) = π x) (h2 : ∀ (f : π.ker) (x : B), (x : E) = f → (Ψ x : E') = ψ f)
    (hb : Function.Bijective ψ) : Function.Bijective Ψ := by
  refine ⟨(injective_iff_map_eq_one Ψ).2 fun x hx => ?_, fun y => ?_⟩
  · have h3 : (x : E) ∈ π.ker := by rw [MonoidHom.mem_ker, ← h1, hx, Subgroup.coe_one, map_one]
    have h4 : ψ ⟨x, h3⟩ = 1 := Subtype.ext ((h2 ⟨x, h3⟩ x rfl).symm.trans (congrArg Subtype.val hx))
    have h5 := congrArg Subtype.val ((injective_iff_map_eq_one ψ).1 hb.1 _ h4)
    exact Subtype.ext h5
  · obtain ⟨x, hx⟩ := hπ y
    obtain ⟨f, hf⟩ := hb.2 ⟨y * (Ψ x : E')⁻¹, by
      rw [MonoidHom.mem_ker, map_mul, map_inv, h1, hx, mul_inv_cancel]⟩
    exact ⟨⟨f, hk f.2⟩ * x, Subtype.ext (by
      rw [map_mul, Subgroup.coe_mul, h2 f _ rfl, hf, inv_mul_cancel_right])⟩

end
end AbsoluteGrothendieck.MarkedGraphOfGroups
