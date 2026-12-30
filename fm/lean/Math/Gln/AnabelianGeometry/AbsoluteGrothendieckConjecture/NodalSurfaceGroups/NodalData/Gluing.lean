import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalSurfaceGroups.NodalData.VertexIsomorphisms

namespace AbsoluteGrothendieck.NodalSurfaceGroup
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.ClassGroupPTorsion AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspGroups₂ AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂ AbsoluteGrothendieck.MarkedGraphOfGroups
open AbsoluteGrothendieck.L0 (Qb)
open AbsoluteGrothendieck.CrossedProductExtension (Fx)
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem as_glue (hI : In p) (hIs : ExtensionIsoFromTowers₂ p) (hS : Stab_Cut p) : ActionOnTowerUnion p := by
  intro hp Γ E _ _ _ _ _ _ π g α β k G ε C h hH hG hN hε hC e v w hD
  have hs := hS hp Γ E π g α β k G hH hG hN
  have hR := hs.1
  have hn := hs.2.2.2.1
  refine (hs.2.1 e).elim fun I hI0 => ?_
  refine hI0.2.1.elim fun f h0 => ?_
  have h1 := h0.1
  have h2 := h0.2
  clear hs h0 hI0
  have hvf := hR.1 w (I.σ v) (f v) fun d hd => by
    obtain ⟨a, rfl⟩ := (MulAut.conjNormal e : MulAut π.ker).surjective d
    exact (h1 v a).1 ((hD a).2 hd)
  have hv := hvf.1
  have hf := hvf.2
  clear hvf
  subst hv
  have b1 : Continuous (MulAut.conj e : E ≃* E) := (continuous_const.mul continuous_id).mul continuous_const
  have b2 : ∀ y : π.ker, (((MulAut.conjNormal e : MulAut π.ker) y : π.ker) : E) = (MulAut.conj e : E ≃* E) y :=
    fun y => by rw [MulAut.conjNormal_apply, MulAut.conj_apply]
  have b3 : ∀ a : E, (π ((MulAut.conj e : E ≃* E) a) : padicAbsGaloisGroup p) = (π e : padicAbsGaloisGroup p) * π a * (π e : padicAbsGaloisGroup p)⁻¹ :=
    fun a => by rw [MulAut.conj_apply, map_mul, map_mul, map_inv]; rfl
  have b4 : ∀ a : E, a ∈ E1 G ↔ (MulAut.conj e : E ≃* E) a ∈ E1 G := fun a =>
    ⟨fun ha => hn.conj_mem a ha e, fun ha => by simpa [mul_assoc] using hn.conj_mem _ ha e⁻¹⟩
  have b5 : ∀ b : FlagAtVertex G v, ∃ d ∈ G.D (I.σ v), IsPadicPower₄ p (G.y (as_tau I v b).1) (chE π e)
      (d⁻¹ * (MulAut.conjNormal e : MulAut π.ker) (G.y b.1) * d) := fun b => by
    obtain ⟨b, rfl⟩ := b
    obtain ⟨d, hd, hb⟩ := h2 b
    exact ⟨_, mul_mem hf hd, hb⟩
  have key := mem_vertexStabiliser_iff_and_unit_relation hI hIs hS hp hH hG hN hH hG hN hε hC hC (MulAut.conj e) (MulAut.conjNormal e) b1 b2 (π e) b3 b4
    hD (as_tau I v) (chE π e) b5
  have a2 := key.2.1
  refine key.2.2.elim fun ψ k1 => k1.elim fun T k2 => ?_
  have a3 := k2.1
  have a4 := k2.2.1
  have a5 := k2.2.2.1
  have a6 := k2.2.2.2.2
  have a7 : (h v : ℤ_[p]) * (padicCyclotomicChar (π e : padicAbsGaloisGroup p) : ℤ_[p]ˣ) =
    h (I.σ v) * (padicCyclotomicChar (π e : padicAbsGaloisGroup p) : ℤ_[p]ˣ) := by
    unfold chE chG at a2; exact a2
  exact ⟨Units.ext (mul_right_cancel₀ (Units.ne_zero _) a7).symm, T, tower_semilinear_of_semilinear_of_over a3 a4,
    fun γ γ' h5 => a5 γ γ' (by rw [MulAut.conj_apply, h5]),
    fun T1 c1 c2 => a6 T1 c1 fun d d' h5 => c2 d d' (by rw [h5, MulAut.conj_apply])⟩

end
end AbsoluteGrothendieck.NodalSurfaceGroup
