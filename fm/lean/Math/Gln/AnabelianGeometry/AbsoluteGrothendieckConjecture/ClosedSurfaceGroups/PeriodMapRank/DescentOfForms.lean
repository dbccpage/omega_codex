import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.PeriodMapRank.CoverFormBasis

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem.R1
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.GaussFields.LogDerivativeLimits AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights
  AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.SenOperatorDepthTwo.E AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Up.L0 AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Up.TransportRankOne
  AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Up.TransportRankOne.S0 AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Up.TransportRankOne.Tra AbsoluteGrothendieck.TransportRankOne.ConvergesOnOpenPolydisc₂ AbsoluteGrothendieck.TransportRankOne.FormDescentKernel AbsoluteGrothendieck.TransportRankOne.Fl AbsoluteGrothendieck.TransportRankOne.EigensectionSubspace AbsoluteGrothendieck.TransportRankOne.Pair AbsoluteGrothendieck.SenSplittingMarkedGroup.SenConjugationTransport
  AbsoluteGrothendieck.SenSplittingMarkedGroup.O AbsoluteGrothendieck.GaussPointSenTheory.SenOperator AbsoluteGrothendieck.SenSplittingMarkedGroup.OpenGroupFoxCalculus Filter Topology
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem r1_desc_vec {X : Ctx p} {M M' : Mod X} (k' : ℕ) (π : M'.B →ₗ[ℤ_[p]] M.B) (hV : M.IsModPowerKernel k' M'.V)
    (hπ : ∀ w ∈ M'.V, M.ab w = π (M'.ab w)) (f : Fin M'.h → ℂ_[p])
    (hf : ∀ a : M'.B, π a = 0 → form f a = 0) : ∃ f0 : Fin M.h → ℂ_[p], pullbackFormCoords π f0 = f := by
  classical
  set t : ℤ_[p] := (p : ℤ_[p]) ^ k' with ht
  have hl : ∀ b : M.B, ∃ a : M'.B, π a = t • b := r1_lift k' π hV hπ
  let A : Fin M.h → M'.B := fun i => (hl (Pi.single i 1)).choose
  have hA : ∀ i, π (A i) = t • (Pi.single i 1 : M.B) := fun i => (hl _).choose_spec
  have heq : ∀ a a' : M'.B, π a = π a' → form f a = form f a' := fun a a' h => by
    have := hf (a - a') (by rw [map_sub, h, sub_self])
    rw [h2_form_sub] at this
    exact sub_eq_zero.1 this
  refine ⟨fun i => form f (A i) / GaussFieldAbelConverse.zc p t, ?_⟩
  funext j
  have hb : π (∑ i, (π (Pi.single j 1)) i • A i) = π (t • (Pi.single j 1 : M'.B)) := by
    rw [map_sum, map_smul]
    simp only [map_smul, hA]
    have hs : π (Pi.single j 1) = ∑ i, (π (Pi.single j 1)) i • (Pi.single i 1 : M.B) := by
      ext l
      simp [Finset.sum_apply, Pi.single_apply]
    conv_rhs => rw [hs, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_comm]
  have h1 := heq _ _ hb
  rw [form_sum_lattice, form_smul_lattice, form_single_one₂] at h1
  simp only [form_smul_lattice] at h1
  show form (fun i => form f (A i) / GaussFieldAbelConverse.zc p t) (π (Pi.single j 1)) = f j
  have hz := zc_prime_pow_ne_zero (p := p) k'
  rw [← ht] at hz
  rw [show form (fun i => form f (A i) / GaussFieldAbelConverse.zc p t) (π (Pi.single j 1)) =
    ∑ i, GaussFieldAbelConverse.zc p (π (Pi.single j 1) i) * (form f (A i) / GaussFieldAbelConverse.zc p t) from rfl]
  rw [← mul_div_cancel_left₀ (f j) hz, ← h1, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

theorem pi_intertwines_actions_on_inf {X : Ctx p} {M M' : Mod X} (π : M'.B →ₗ[ℤ_[p]] M.B) (hle : M'.V ≤ M.V)
    (hπ : ∀ w ∈ M'.V, M.ab w = π (M'.ab w)) (act : OpenInertiaAction p M.h) (act' : OpenInertiaAction p M'.h)
    (hP : Pair p X.ρ M.V act M.ab) (hP' : Pair p X.ρ M'.V act' M'.ab) :
    IntertwinesAlong₂ p act' act (MulEquiv.refl (padicInertiaSubgroup p)) (fun i k => π (Pi.single i 1) k) (act'.G ⊓ act.G) := by
  refine ⟨by rw [Subgroup.coe_inf]; exact act'.G_open.inter act.G_open, fun τ hτ => ⟨hτ.1, hτ.2, ?_⟩⟩
  set Mπ : Fin M'.h → Fin M.h → ℤ_[p] := fun i k => π (Pi.single i 1) k
  let L : padicRationalSpace p M'.h →ₗ[ℚ_[p]] padicRationalSpace p M.h :=
    { toFun := vM p Mπ
      map_add' := fun a b => by funext k; simp [vM, add_mul, Finset.sum_add_distrib]
      map_smul' := fun r a => by funext k; simp [vM, Finset.mul_sum, mul_assoc] }
  let σ : X.H0 := ⟨τ, hP'.1 hτ.1⟩
  have hint : ∀ a' : M'.B, act τ (vM p Mπ (toV p a')) = vM p Mπ (act' τ (toV p a')) := by
    intro a'
    obtain ⟨v, hv, rfl⟩ := hP'.2.2.2.1 a'
    have hv' : X.ρ σ v ∈ M'.V := (hP'.2.1 σ hτ.1 v).2 hv
    have e1 : toV p (M.ab (X.ρ σ v)) = act τ (toV p (M.ab v)) := funext fun i => hP.2.2.2.2 σ hτ.2 v (hle hv) i
    have e2 : toV p (M'.ab (X.ρ σ v)) = act' τ (toV p (M'.ab v)) := funext fun i => hP'.2.2.2.2 σ hτ.1 v hv i
    rw [vM_toV_eq_toV_map, ← hπ v hv, ← e1, ← e2, vM_toV_eq_toV_map, ← hπ _ hv']
  have hL : (act τ).toLinearMap ∘ₗ L = L ∘ₗ (act' τ).toLinearMap := by
    refine LinearMap.pi_ext fun i x => ?_
    have hx : (Pi.single i x : padicRationalSpace p M'.h) = x • toV p (Pi.single i 1) := by
      rw [← single_one_eq_toV]; funext k; by_cases hk : k = i
      · subst hk; simp
      · simp [Pi.single_apply, hk]
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, hx, map_smul]
    exact congrArg (x • ·) (hint _)
  intro a
  exact LinearMap.congr_fun hL a

theorem r1_disj {X : Ctx p} {M' : Mod X} (z' : Pt M') (act' : OpenInertiaAction p M'.h)
    (C : Fin (M'.d + 1) → (padicRationalSpace p M'.h →+ ℂ_[p])) (UP : Fin M'.e → (padicRationalSpace p M'.h →+ ℂ_[p]))
    (hHT : openActionHodgeTateData p M'.d M'.e act' C UP) (hC : ∀ j a, C j (toV p a) = form (z'.c j) a)
    (v : Fin M'.h → ℂ_[p]) (h1 : v ∈ Submodule.span ℂ_[p] (Set.range z'.c))
    (h2 : v ∈ Submodule.span ℂ_[p] (Set.range fun m i => UP m (Pi.single i 1))) : v = 0 := by
  obtain ⟨α, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ_[p]).1 h1
  obtain ⟨β, hβ⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ_[p]).1 h2
  have hCi : ∀ j i, C j (Pi.single i 1) = z'.c j i := fun j i => by
    rw [single_one_eq_toV, hC, form_single_one₂]
  have hβi : ∀ i, ∑ m, β m * UP m (Pi.single i 1) = ∑ j, α j * z'.c j i := fun i => by
    have := congrFun hβ i
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using this
  have key := hHT.2.2.2.2.2.2.2 α (-β) fun a => by
    simp only [AbsoluteGrothendieck.HodgeTateRankTwoLattice.Gd.continuous_addHom_eq_sum_single (C _) (hHT.2.2.1 _) a,
      AbsoluteGrothendieck.HodgeTateRankTwoLattice.Gd.continuous_addHom_eq_sum_single (UP _) (hHT.2.2.2.1 _) a, hCi, Finset.mul_sum, Pi.neg_apply]
    rw [Finset.sum_comm, Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
      (f := fun (m : Fin M'.e) (i : Fin M'.h) => -β m * (algebraMap ℚ_[p] ℂ_[p] (a i) * UP m (Pi.single i 1))),
      ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun i _ => ?_
    have e := hβi i
    calc ∑ j, α j * (algebraMap ℚ_[p] ℂ_[p] (a i) * z'.c j i) +
          ∑ m, -β m * (algebraMap ℚ_[p] ℂ_[p] (a i) * UP m (Pi.single i 1))
        = algebraMap ℚ_[p] ℂ_[p] (a i) * ((∑ j, α j * z'.c j i) - ∑ m, β m * UP m (Pi.single i 1)) := by
          rw [mul_sub, Finset.mul_sum, Finset.mul_sum, sub_eq_add_neg, ← Finset.sum_neg_distrib]
          congr 1
          · exact Finset.sum_congr rfl fun j _ => by ring
          · exact Finset.sum_congr rfl fun m _ => by ring
      _ = 0 := by rw [e, sub_self, mul_zero]
  rw [key.1]
  simp

end
end AbsoluteGrothendieck.CompleteCurveLocalTheorem.R1
