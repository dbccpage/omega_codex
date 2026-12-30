import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.GraphsOfSurfaceGroups.Defs
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.LevelQuotients.CentralCocycleGluing

noncomputable section
namespace ProPGrothendieck.SO.SurfaceGraphMultiplier
open SemidirectProduct
variable {p : ℕ} [Fact p.Prime] {Q : Type} [Group Q] [TopologicalSpace Q] [MeasureValuedCocycles.Pf Q] (pr : AbsoluteGrothendieck.SecondMomentDistributions.ProP p Q) {τ : Multiplicative ℤ_[p] →* MulAut Q} (c : Continuous fun z : _ × Q => τ z.1 z.2)
include pr c
theorem sd_E : ∃ (E : Type) (_ : Group E) (_ : TopologicalSpace E) (_ : MeasureValuedCocycles.Pf E) (j : Q →* E) (κ : E →* MulAut Q) (π : E →* Multiplicative ℤ_[p]) (σ : _ →* E) (l : E → Q), AbsoluteGrothendieck.SecondMomentDistributions.ProP p E ∧ Continuous j ∧ Function.Injective j ∧ Continuous π ∧
    π.ker = j.range ∧ (∀ e q, j (κ e q) = e * j q * e⁻¹) ∧ Continuous σ ∧ Continuous l ∧ (∀ z, π (σ z) = z ∧ ∀ q, l (j q * σ z) = q) ∧ ∀ e, κ e = MulAut.conj (l e) * τ (π e) := by
  let _ : TopologicalSpace (Q ⋊[τ] Multiplicative ℤ_[p]) := .induced equivProd inferInstance
  have i : Topology.IsInducing (equivProd (φ := τ)) := ⟨rfl⟩
  have c1 : Continuous (left (φ := τ)) := continuous_fst.comp i.continuous
  have c2 : Continuous (right (φ := τ)) := continuous_snd.comp i.continuous
  have := V.profinite_t2Space (B := Q)
  have : IsTopologicalGroup (Q ⋊[τ] Multiplicative ℤ_[p]) :=
    { continuous_mul := i.continuous_iff.2 (((c1.comp continuous_fst).mul (c.comp ((c2.comp continuous_fst).prodMk (c1.comp continuous_snd)))).prodMk ((c2.comp continuous_fst).mul (c2.comp continuous_snd)))
      continuous_inv := i.continuous_iff.2 ((c.comp (c2.inv.prodMk c1.inv)).prodMk c2.inv) }
  have := (equivProd.toHomeomorphOfIsInducing i).symm.compactSpace
  have := (equivProd.toHomeomorphOfIsInducing i).symm.totallyDisconnectedSpace
  have cj : Continuous (inl (φ := τ)) := i.continuous_iff.2 (continuous_id.prodMk continuous_const)
  have cσ : Continuous (inr (φ := τ)) := i.continuous_iff.2 (continuous_const.prodMk continuous_id)
  have : MeasureValuedCocycles.Pf (Q ⋊[τ] Multiplicative ℤ_[p]) := {}
  refine ⟨_, _, _, this, inl, lift MulAut.conj τ fun z => MonoidHom.ext fun q => MulEquiv.ext fun y => by simp, rightHom, inr, left, fun N o n => ?_, cj, inl_injective, c2, range_inl_eq_ker_rightHom.symm,
    fun e q => by ext <;> simp [lift, mul_assoc], cσ, c1, by simp, fun _ => rfl⟩
  obtain ⟨a, u⟩ := pr (N.comap inl) (o.preimage cj) inferInstance
  obtain ⟨b, v⟩ := M.proP_multiplicative_padicInt₃ (N.map rightHom) (Subgroup.isOpen_mono (H₁ := N.comap inr) (fun z m => ⟨_, m, rfl⟩) (o.preimage cσ)) inferInstance
  rw [Subgroup.index_map, MonoidHom.range_eq_top.2 rightHom_surjective, Subgroup.index_top, mul_one] at v
  exact ⟨a + b, by rw [← Subgroup.relIndex_mul_index (le_sup_left (b := rightHom.ker)), v, Subgroup.relIndex_sup_left, ← range_inl_eq_ker_rightHom, ← Subgroup.index_comap, u, pow_add]⟩
theorem sd_c (a : Q) : ∃ (τ' : Multiplicative ℤ_[p] →* MulAut Q) (d : _ → Q), Continuous d ∧ d (.ofAdd 1) = a ∧ (Continuous fun z : _ × Q => τ' z.1 z.2) ∧ ∀ z, τ' z = MulAut.conj (d z) * τ z := by
  obtain ⟨E, _, _, _, j, κ, π, σ, l, a1, -, -, a2, a3, -, -, a4, a5, a6⟩ := sd_E pr c
  have := V.profinite_t2Space (B := E)
  obtain ⟨-, e, b1, b2, -⟩ := AbsoluteGrothendieck.MarkedGraphOfGroups.exists_padicPower a1 (j a * σ (.ofAdd 1)) 1
  have h : ∀ z, κ (e z) = MulAut.conj (l (e z)) * τ z := fun z => by
    rw [a6, show π (e z) = z from AbsoluteGrothendieck.MarkedGraphOfGroups.padicPower_unique (u := z.toAdd) ⟨π.comp e, a2.comp b1, (congrArg π b2).trans (by rw [map_mul, show π (j a) = 1 from a3.ge ⟨a, rfl⟩, (a5 _).1, one_mul]; rfl), rfl⟩ ⟨.id _, continuous_id, rfl, rfl⟩]
  have := a4.comp b1
  exact ⟨κ.comp e, l ∘ e, this, (congrArg l b2).trans ((a5 _).2 a), (((this.comp continuous_fst).mul c).mul (this.comp continuous_fst).inv).congr fun z => (DFunLike.congr_fun (h z.1) z.2).symm, h⟩
end ProPGrothendieck.SO.SurfaceGraphMultiplier
