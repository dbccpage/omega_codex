import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.TraceDeterminantStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SurfaceGroupCase.Layers.GoodLayers
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SurfaceGroupCase.Jets.ChainRule
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SurfaceGroupCase.Cohomology.UniversalCharacter
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SurfaceGroupCase.Cohomology.FoxCalculus

noncomputable section
namespace ProPGrothendieck.IR
open MvPowerSeries TrivSqZeroExt
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
open scoped MvPowerSeries.WithPiTopology
section
variable {p : ℕ} [Fact p.Prime] {Q : Type} [Group Q] [TopologicalSpace Q] {G : Subgroup (MulAut Q)} {O : Subgroup Q}
theorem Kd_comp_of_fixes_character (hG : ∀ k ∈ G, Continuous k) (hO : IsOpenCharacteristicSubgroup O) {ω : O → ℂ_[p]} {c : MulAut Q} (hc : c ∈ G) (hω : ∀ u v : O, (v : Q) = c u → ω v = ω u) {l : Q → ℂ_[p]}
    (H : IsTraceRatioConstantAlong p (cs G) O (· = ω) l) : IsTraceRatioConstantAlong p (cs G) O (· = ω) (l ∘ c) := by
  rintro ψ cψ ⟨v, hv⟩ rfl s k ⟨⟨_, ⟨c', hc', rfl⟩, k1⟩, k2⟩ A γ hA e
  have c1 := hG c hc
  have c2 := hG c⁻¹ (G.inv_mem hc)
  let σ : O ≃* O :=
    { toFun := fun v => ⟨c v, hO.2 c c1 _ v.2⟩
      invFun := fun v => ⟨c⁻¹ v, hO.2 _ c2 _ v.2⟩
      left_inv := fun v => Subtype.ext (by simp)
      right_inv := fun v => Subtype.ext (by simp)
      map_mul' := fun u v => Subtype.ext (by simp) }
  have σ1 : Continuous σ := (c1.comp continuous_subtype_val).subtype_mk _
  have σ2 : Continuous σ.symm := (c2.comp continuous_subtype_val).subtype_mk _
  obtain ⟨A', hE, E1, E2⟩ := kl_cj' (ψ' := ψ.comp σ.symm.toMonoidHom) σ σ1 σ2 (fun _ => rfl) hA
  refine H (ψ.comp σ.symm.toMonoidHom) (cψ.comp σ2) ⟨σ v, by simpa using hv⟩
    (funext fun u => (hω (σ.symm u) u (congrArg Subtype.val (σ.apply_symm_apply u)).symm).symm) (fun u => (s (σ.symm u)).trans ?_) (σ ∘ k ∘ σ.symm)
    ⟨⟨_, ⟨c * c' * c⁻¹, G.mul_mem (G.mul_mem hc hc') (G.inv_mem hc), rfl⟩, fun u => congrArg c (k1 _)⟩, fun m cm u => ?_⟩ _ γ hE ?_
  · exact congrArg (fun z => (ψ (σ.symm u)).fst * l z) (congrArg Subtype.val (σ.apply_symm_apply u))
  · exact (k2 (m.comp σ.toMonoidHom) (cm.comp σ1) (σ.symm u)).trans (congrArg m (σ.apply_symm_apply u))
  · exact (congrArg (γ * ·) E1).trans (e.trans E2.symm)
theorem exists_dualNumber_deformation_character (ω : O →* ℂ_[p]) (cω : Continuous ω) {l : Q → ℂ_[p]} (hl : IsZeroExtendedHom ⊤ l) :
    ∃ ψ : O →* DualNumber ℂ_[p], Continuous ψ ∧ (∀ y, (ψ y).fst = ω y) ∧ ∀ y, (ψ y).snd = (ψ y).fst * l y := by
  have la (u v : O) : l (u * v : O) = l u + l v := hl.2.2 _ trivial _ trivial
  have l1 : l (1 : O) = 0 := by simpa using la 1 1
  refine ⟨{ toFun := fun v => inl (ω v) + inr (ω v * l v), map_one' := by rw [l1]; ext <;> simp, map_mul' := fun u v => ?_ },
    (TrivSqZeroExt.continuous_inl.comp cω).add (TrivSqZeroExt.continuous_inr.comp (cω.mul (hl.1.comp continuous_subtype_val))), by simp, by simp⟩
  rw [la]
  ext
  · simp
  · simp; ring
end
theorem derivative_linear_and_finite_orbit : ForallSurfaceGroupAutomorphisms fun p _ Q _ _ _ G => ∀ (O : Subgroup Q) h (x : Fin h ⊕ Fin h → O) (χ : O →* SurfacePowerSeriesRing p h), IsOpenCharacteristicSubgroup O → IsUniversalSurfaceCharacter x χ → ∀ ω : O →* ℂ_[p], Continuous ω →
    ((∃ y, ω y ≠ 1) → ∀ k ∈ HomologyTrivialStabilizer₂ p (cs G) O, ∃ w : _ → ℂ_[p], ∀ (ψ : O →* DualNumber ℂ_[p]) (l : Q → ℂ_[p]), Continuous ψ → (∀ y, (ψ y).fst = ω y) → (∀ y, (ψ y).snd = (ψ y).fst * l y) →
      (∃ γ, IsTracePowerOverDet ψ k γ) ∧ ∀ γ, IsTracePowerOverDet ψ k γ → γ.snd = ∑ i, l (x i) * w i) ∧
    ∀ m, (∀ v, ω v ^ p ^ m = 1) → ∀ c ∈ G, ∃ n : ℕ, n ≠ 0 ∧ ∀ u v : O, (v : Q) = (c ^ n) u → ω v = ω u := by
  intro p _ Q _ _ _ _ _ _ g a b G hp pp sf inn hG O h x χ hO hx ω cω
  obtain ⟨f1, -, f3, -⟩ := foxVectorStatement_holds p Q g a b G hp pp sf inn hG O h x χ hO hx
  have j := foxMatrixStatement_of_foxVector foxVectorStatement_holds p Q g a b G hp pp sf inn hG O h x χ hO hx
  have f4 (ω : O →* ℂ_[p]) (cω : Continuous ω) : ∃ e : SurfacePowerSeriesRing p h →+* ℂ_[p], Continuous e ∧ ∀ y, e (χ y) = ω y := by
    obtain ⟨ev, ce, he⟩ := f3 ((inlHom ℂ_[p] ℂ_[p]).toMonoidHom.comp ω) (TrivSqZeroExt.continuous_inl.comp cω)
    exact ⟨klF ev, continuous_fst_eval ce, fun y => congrArg fst (DFunLike.congr_fun he y)⟩
  have f5 {e e' : SurfacePowerSeriesRing p h →+* ℂ_[p]} (c : Continuous e) (c' : Continuous e') (H : ∀ i, e (χ (x i)) = e' (χ (x i))) : e = e' := continuous_eval_mvPowerSeries_ext c c' fun i => by
    have := H i
    rwa [hx.2.2.2, map_add, map_add, map_one, map_one, add_right_inj] at this
  refine ⟨?_, fun m hm c hc => ?_⟩
  · rintro ⟨v, hv⟩ k hk
    obtain ⟨e0, c0, h0⟩ := f4 ω cω
    obtain ⟨J, t, δ, hJ⟩ := (j k hk).1
    obtain ⟨u, hu⟩ := (isUnit_of_isSurfaceCohomologyMatrix hJ).exists_left_inv
    have e' : t ^ (2 * h - 2) * u * δ = t ^ (2 * h - 2) := by rw [mul_assoc, hu, mul_one]
    refine ⟨fun i => e0 (onePlusXMulPderiv i (t ^ (2 * h - 2) * u)), fun ψ l cψ p1 s => ?_⟩
    obtain ⟨ev, hev, rfl⟩ := f3 ψ cψ
    obtain rfl : klF ev = e0 := f5 (continuous_fst_eval hev) c0 fun i => (p1 _).trans (h0 _).symm
    obtain ⟨⟨B⟩, A, A1, A2, A3⟩ := (j k hk).2 J t δ hJ _ ev _ hev rfl (by
      by_contra! n
      exact hv ((h0 v).symm.trans (kl_one f1 (klF ev) (fun i => by simpa [isUnit_iff_isUnit_fst, kl_F] using n i) v)))
    have A4 : LinearMap.trace _ _ A ^ Module.finrank (DualNumber ℂ_[p]) (TwistedFirstCohomology (ev.toMonoidHom.comp χ)) = ev (t ^ (2 * h - 2) * u) * ev δ := by
      rw [A2, Module.finrank_eq_card_basis B, Fintype.card_fin, ← map_mul, e', map_pow]
    refine ⟨⟨_, A, A1, by rw [A3, A4]⟩, ?_⟩
    rintro γ ⟨A', hA, e⟩
    obtain rfl : A' = A := induced_cohomology_map_unique hA A1
    rw [A3, A4, ((isUnit_of_isSurfaceCohomologyMatrix hJ).map ev).mul_left_inj] at e
    rw [e, snd_eval_eq_sum_onePlusXMulPderiv_surface hx hev s]
  · have cn (n : ℕ) := (hG _ (G.pow_mem hc n)).1
    let σ (n : ℕ) : O →* O := ((c ^ n).toMonoidHom.comp O.subtype).codRestrict O fun v => hO.2 _ (cn n) _ v.2
    have cσ n : Continuous (ω.comp (σ n)) := cω.comp (((cn n).comp continuous_subtype_val).subtype_mk _)
    have fin : {z : ℂ_[p] | z ^ p ^ m = 1}.Finite := (Polynomial.nthRootsFinset (p ^ m) (1 : ℂ_[p])).finite_toSet.subset fun z hz =>
      (Polynomial.mem_nthRootsFinset (pow_pos (Fact.out : p.Prime).pos m) 1).2 hz
    obtain ⟨n, n', lt, e⟩ := Set.Finite.exists_lt_map_eq_of_forall_mem (t := {f | ∀ i, f i ∈ {z : ℂ_[p] | z ^ p ^ m = 1}}) (f := fun n : ℕ => fun i => ω (σ n (x i))) (fun n i => hm _) (Set.Finite.pi' fun _ => fin)
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt lt
    obtain ⟨e1, c1, h1⟩ := f4 _ (cσ n)
    obtain ⟨e2, c2, h2⟩ := f4 _ (cσ (n + d + 1))
    obtain rfl := f5 c1 c2 fun i => (h1 _).trans ((congrFun e i).trans (h2 _).symm)
    refine ⟨d + 1, d.succ_ne_zero, fun u v huv => ?_⟩
    let y : O := ⟨(c ^ n)⁻¹ u, hO.2 _ (hG _ (G.inv_mem (G.pow_mem hc n))).1 _ u.2⟩
    have : ω (σ (n + d + 1) y) = ω (σ n y) := (h2 y).symm.trans (h1 y)
    rwa [show σ n y = u from Subtype.ext (by simp [σ, y]), show σ (n + d + 1) y = v from Subtype.ext (by
      rw [huv, add_assoc, add_comm n]
      show (c ^ (d + 1 + n)) ((c ^ n)⁻¹ u) = _
      rw [← MulAut.mul_apply, pow_add, mul_inv_cancel_right])] at this
end ProPGrothendieck.IR
