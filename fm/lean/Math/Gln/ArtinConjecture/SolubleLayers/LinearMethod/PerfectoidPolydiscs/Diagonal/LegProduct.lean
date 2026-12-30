import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.Covers.Evaluation
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.LocalModel.Cover
noncomputable section
open Filter Topology
namespace ArtinSoluble.L.BerkovichSpaces.DiagonalClasses
open C.Rec Loc 
variable {p : ℕ} [Fact p.Prime] {𝔈 : Curve p} {K : PField p} [FiniteDimensional ℚ_[p] K]
variable {F : Model 𝔈 K} {Λ : Legs F} (𝔅 : FarguesFontaineRing Λ) {N : ℕ}

variable (Λ) in
theorem mor_prod : (LegDisc Λ (Fin F.a)).IsMor (EntryDisc F) ⊤ Λ.prod := by
  have this (j) : ∀ h (I : Fin (j + 1) → Fin F.a), (LegDisc Λ (Fin F.a)).IsMor (Λ.T.G j h).D ⊤ fun x => Λ.T.prod j h (x ∘ I) := by
    induction j with
    | zero => intro h I; simp only [Λ.T.prod_zero]; exact PerfectoidCovers.mor_legAt _
    | succ j ih =>
      intro h I
      simp only [Λ.T.prod_succ j h _ 0]
      exact ((Λ.T.mul j h).mor.mono le_top).comp ((PerfectoidCovers.mor_legAt (I 0)).prod (ih _ (I ∘ Fin.succAbove 0)))
  exact (Λ.mor.mono le_top).comp (this _ _ id)

variable (Λ) in
def mulMap : Hol (EntryDisc F) →ₐ[ℂ_[p]] Hol (LegDisc Λ (Fin F.a)) := Hol.pull _ _ Λ.prod
@[simp] theorem ev_mulMap (y f) : Hol.ev _ y (mulMap Λ f) = Hol.ev _ (Λ.prod y) f := Hol.ev_pull (mor_prod Λ) _ _
def mu (q : Pt p (Hol (LegDisc Λ (Fin F.a)))) : Pt p (Hol (EntryDisc F)) := q.comap (mulMap Λ)
def leg {J : Type} [Fintype J] (j : J) (q : Pt p (Hol (LegDisc Λ J))) : Pt p (Hol Λ.B1.D) := q.comap (legAt Λ j)
@[fun_prop] theorem continuous_mu : Continuous (mu (Λ := Λ)) := Pt.continuous_comap _
@[fun_prop] theorem continuous_leg {J : Type} [Fintype J] (j : J) : Continuous (leg (Λ := Λ) j) := Pt.continuous_comap _
theorem leg_act {J : Type} [Fintype J] (j : J) (q : Pt p _) (u w) : leg j (q.comap (monomialPullback Λ u w)) = (leg (w j) q).comap (dilationPullback Λ (u j)) := by
  simp only [leg, Pt.comap_comap, actP_comp_legAt]
theorem leg_cpt (i : Fin F.a) (y) : leg i (cpt (LegDisc Λ _) y) = cpt _ (y i) := by ext; simp [leg, cpt]
theorem mu_cpt (y) : mu (cpt (LegDisc Λ _) y) = cpt _ (Λ.prod y) := by ext; simp [mu, cpt]

theorem prod_perm (y) (w : Equiv.Perm (Fin F.a)) : Λ.prod (fun i => y (w i)) = Λ.prod y :=
  F.ext_l fun τ => by rw [Λ.l_prod, Λ.l_prod, Equiv.prod_comp w fun i => Λ.l τ (y i)]
theorem prod_smul (y : Fin F.a → Λ.B1.X) (u : Fin F.a → K) : Λ.prod (fun i => u i • y i) = 𝔈.lin (F.mulM (∏ i, u i)) (Λ.prod y) :=
  F.ext_l fun τ => by
    simp only [F.l_mulM, Λ.l_prod, Legs.l, Λ.B1.q_smul, Finset.prod_mul_distrib, map_prod]
    exact mul_left_comm _ _ _
theorem actP_comp_mulMap {u : Fin F.a → Kˣ} (h : ∏ i, u i = 1) (w) : (monomialPullback Λ u w).comp (mulMap Λ) = mulMap Λ := by
  ext f y
  simp only [AlgHom.comp_apply, eval_actP, ev_mulMap]
  rw [prod_smul, prod_perm, ← Units.coe_prod, h, F.ext_l (x := 𝔈.lin _ _) (y := Λ.prod y) fun τ => by simp [F.l_mulM]]

variable {q : Pt p (Hol (LegDisc Λ (Fin F.a)))}
theorem mu_act {u : Fin F.a → Kˣ} (h : ∏ i, u i = 1) (w) : mu (q.comap (monomialPullback Λ u w)) = mu q := by
  simp only [mu, Pt.comap_comap, actP_comp_mulMap h]
theorem mu_spec (h : q ∈ spec _) : mu q ∈ spec _ := Hol.mapsTo_pull (mor_prod Λ) h
theorem mu_l (τ) : mu q (lA F τ) = ‖Λ.c τ‖ * ∏ i, leg i q (lE Λ τ) := by
  have : mulMap Λ (lA F τ) = Λ.c τ • ∏ i, legAt Λ i (lE Λ τ) := by ext; simp [Λ.l_prod]
  simp [mu, this, leg]
end ArtinSoluble.L.BerkovichSpaces.DiagonalClasses
