import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.GaloisActionStatement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.InducedIsomorphisms.LocalIsomorphismsConjugation
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.GaloisAction.SemilinearTransport

namespace AbsoluteGrothendieck.MarkedGraphOfGroups
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.ClassGroupPTorsion AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspGroups₂ AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂
open AbsoluteGrothendieck.L0 (Qb)
open AbsoluteGrothendieck.CrossedProductExtension (Fx)
noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {Γ : Subgroup (padicAbsGaloisGroup p)} {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  [CompactSpace E] [T2Space E] [TotallyDisconnectedSpace E] {π : E →* Γ} {g n k : ℕ} {α β : Fin g → π.ker}
  {x : Fin n → π.ker} {G : CuspidalGraphOfGroups π.ker k n} {ε : ℕ → Qb p} {C : Cvs G} {h : Fin (G.r + 1) → ℤ_[p]ˣ}

def ac_Mu (C : Cvs G) (a : E) (v w : Fin (G.r + 1)) (A : (C v).M ≃+* (C w).M) : Prop :=
  (∀ d : π.ker, d ∈ G.D v ↔ MulAut.conjNormal a d ∈ G.D w) ∧ ProPCurveIsomorphisms.Semi p (π a) A ∧
    ∃ T : Fx (C v).π ≃+* Fx (C w).π, (C v).OverT (C w) A T ∧
      ∀ (γ : VertexStabiliser₂ G v) (γ' : VertexStabiliser₂ G w), (γ' : E) = a * γ * a⁻¹ → (C v).ConjugatesAction (C w) T γ γ'

omit [CompactSpace E] [T2Space E] [TotallyDisconnectedSpace E]

theorem conjNormal_coe_ker_apply₂ (f d : π.ker) : MulAut.conjNormal (f : E) d = f * d * f⁻¹ := rfl

theorem ac_inc (v : Fin (G.r + 1)) (d : G.D v) : ((inc G v d : VertexStabiliser₂ G v) : E) = ((d : π.ker) : E) := rfl

theorem ac_D_mul {a : E} {v w : Fin (G.r + 1)} (hD : ∀ d : π.ker, d ∈ G.D v ↔ MulAut.conjNormal a d ∈ G.D w)
    {c : π.ker} (hc : c ∈ G.D w) (d : π.ker) : d ∈ G.D v ↔ MulAut.conjNormal ((c : E) * a) d ∈ G.D w := by
  rw [hD, map_mul, MulAut.mul_apply, conjNormal_coe_ker_apply₂, (G.D w).mul_mem_cancel_right (inv_mem hc),
    (G.D w).mul_mem_cancel_left hc]

theorem ac_pi_mul (c : π.ker) (a : E) : π ((c : E) * a) = π a := by
  rw [map_mul, show π c = 1 from c.2, one_mul]

theorem ac_mu_mul (hC : HasCurveVertexStabilisers C ε h) {a : E} {v w : Fin (G.r + 1)} {A : (C v).M ≃+* (C w).M} (H : ac_Mu C a v w A)
    {c : π.ker} (hc : c ∈ G.D w) : ac_Mu C ((c : E) * a) v w A := by
  refine H.2.2.elim fun T hT => ⟨ac_D_mul H.1 hc, by rw [ac_pi_mul]; exact H.2.1,
    T.trans ((C w).Φ (inc G w ⟨c, hc⟩)), ac_g_over (hC w) _ hT.1, fun γ γ' e => cj_trans_of_conj _ (hT.2 γ _ ?_)⟩
  rw [Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_inv, ac_inc, e]
  group

theorem ac_mu_mv {a : E} {v w : Fin (G.r + 1)} {A : (C v).M ≃+* (C w).M} (H : ac_Mu C a v w A) :
    CarriesVertexGroupInducing C a v w A :=
  H.2.2.elim fun T hT => ⟨H.1, T, tower_semilinear_of_semilinear_of_over H.2.1 hT.1, hT.1, fun _ _ e => hT.2 _ _ e⟩

theorem ac_mv_mul (hC : HasCurveVertexStabilisers C ε h) {a : E} {v w : Fin (G.r + 1)} {A : (C v).M ≃+* (C w).M} (H : CarriesVertexGroupInducing C a v w A)
    {c : π.ker} (hc : c ∈ G.D w) : CarriesVertexGroupInducing C ((c : E) * a) v w A := by
  refine H.2.elim fun T hT => ⟨ac_D_mul H.1 hc, T.trans ((C w).Φ (inc G w ⟨c, hc⟩)), ?_,
    ac_g_over (hC w) _ hT.2.1, fun d d' e => cj_trans_of_conj _ ?_⟩
  · exact ac_g_semi (hC w) _ (congrArg Subtype.val (ac_pi_mul c a)) hT.1
  · have e1 : (inc G w ⟨c, hc⟩)⁻¹ * inc G w d' * inc G w ⟨c, hc⟩ = inc G w ((⟨c, hc⟩ : G.D w)⁻¹ * d' * ⟨c, hc⟩) := by
      rw [MonoidHom.map_mul, MonoidHom.map_mul, MonoidHom.map_inv]
    rw [e1]
    refine hT.2.2 d _ ?_
    simp only [Subgroup.coe_mul, Subgroup.coe_inv]
    rw [e]
    group

theorem vertex_eq_and_exists_mul_of_same_image (hR : G.Rig) {a e : E} (hae : π e = π a) {v w w' : Fin (G.r + 1)}
    (h1 : ∀ d : π.ker, d ∈ G.D v ↔ MulAut.conjNormal a d ∈ G.D w)
    (h2 : ∀ d : π.ker, d ∈ G.D v ↔ MulAut.conjNormal e d ∈ G.D w') :
    w' = w ∧ ∃ c ∈ G.D w, a = (c : E) * e := by
  obtain ⟨c, hc⟩ : ∃ c : π.ker, a = (c : E) * e :=
    ⟨⟨a * e⁻¹, by rw [MonoidHom.mem_ker, map_mul, map_inv, hae, mul_inv_cancel]⟩, by simp⟩
  have H := hR.1 w' w c⁻¹ fun d hd => by
    obtain ⟨d, rfl⟩ := (MulAut.conjNormal e : MulAut π.ker).surjective d
    have := (h1 d).1 ((h2 d).2 hd)
    rwa [hc, map_mul, MulAut.mul_apply, conjNormal_coe_ker_apply₂, ← inv_inv c, inv_inv c⁻¹] at this
  exact ⟨H.1, c, by simpa using inv_mem H.2, hc⟩

theorem ac_NE (a : E) {D D' : Subgroup π.ker} (hn : (E1 G).Normal)
    (hD : ∀ d : π.ker, d ∈ D ↔ MulAut.conjNormal a d ∈ D') (γ : E) :
    γ ∈ E1 G ⊓ ExtensionNormaliser π D ↔ (MulAut.conj a : E ≃* E) γ ∈ E1 G ⊓ ExtensionNormaliser π D' :=
  and_congr ⟨fun ha => hn.conj_mem γ ha a, fun ha => by simpa [mul_assoc] using hn.conj_mem _ ha a⁻¹⟩
    (as_NE_tr (MulAut.conj a) (MulAut.conjNormal a)
      (fun y => by rw [MulAut.conjNormal_apply, MulAut.conj_apply]) hD γ)

end
end AbsoluteGrothendieck.MarkedGraphOfGroups
