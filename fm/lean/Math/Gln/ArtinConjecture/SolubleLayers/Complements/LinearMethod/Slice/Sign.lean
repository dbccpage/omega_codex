import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Slice.Sign
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.Families.ThetaExistence
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.Families.Sign.CentralValue
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.Families.Tower
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
noncomputable section
namespace ArtinSoluble.L
open Filter
variable {p : ℕ} [Fact p.Prime] {D : Setting p} [Fam.IsIso D.B] {V : Fam.Values D.B D.basic}

namespace Fam
variable {S : Set (Place p)} [lev : Fact (IsLevel D.K.toSubgroup S)]

theorem RootNumber₂.exists_lower (hV : V.Laws) {T π C} (hπ : IsLim D.B D.basic D.K π T C) (b t) (δ : Chars (Cl D.K.toSubgroup S) ℂ_[p]) :
    ∀ᶠ n in atTop, Even n → let ψ := tw (br D b) ((edge D.B D.K S).θ V.z n * δ)
      IsCrit D.B D.basic t ψ → Z.UnrOut T ψ → ∃ y, HasL D.B π (V.per t) T ψ y := by
  have := Fact.mk hπ.level
  have th (g) := FamilyFunctionalEquation.θ_congr ((FamilyFunctionalEquation.ell_toCl (B := D.B) (L := D.K) (S := S) g).trans (FamilyFunctionalEquation.ell_toCl (S := T) g).symm)
  by_cases u : Z.UnrOut T (δ.comp (toCl _ S))
  · obtain ⟨γ, e⟩ := LimitFieldTwists.exists_cl _ (fun _ => δ.norm_sub_one_lt (p := p) _) u
    filter_upwards [((hV.hasΘ_lim (S := T) hπ (isFix_branchCharacter D b) fun g => Coef.Wr_le_unramifiedCompositumRing (branchCharacter_mem D b g)).out _ rfl t).val.at γ] with n h even
    rw [show tw (br D b) ((edge D.B D.K S).θ V.z n * δ) = tw (br D b) ((edge D.B D.K T).θ V.z n * γ) from ContinuousMonoidHom.ext fun g => by
      simp only [FamilyFunctionalEquation.tw_apply, ContinuousMonoidHom.mul_apply, th, e]; rfl]
    exact fun cr _ => ⟨_, h even V.z cr⟩
  · refine .of_forall fun n _ _ k => (u fun w n g I => ?_).elim
    have := k w n g I
    rwa [FamilyFunctionalEquation.tw_apply, ContinuousMonoidHom.mul_apply, th, LimitFieldTwists.toCl_inertia n g I, map_one, br_unramifiedOutside D b T w n g I, one_mul, one_mul] at this

theorem Tower.sign {Λ : Type} [CommRing Λ] [IsLocalRing Λ] [IsNoetherianRing Λ] [PComplete p Λ] [IsAdicComplete (IsLocalRing.maximalIdeal Λ) Λ]
    [Algebra ℤ_[p] Λ] (𝒯 : Tower D Λ) (hV : V.Laws) (b t) (hR : D.R ⊆ S) (cS : D.CStable S) {q : Place p} (mem : q ∈ S) (deep : q.IsDeep D.K)
    (inert : G.Inert D.toR D.K q) (only : ∀ w ∈ S, G.Inert D.toR D.K w → w ∈ q.prime D.K) [IsFiniteZpModule p (D.T S)] {E}
    (h : (edge D.B D.K S).IsHom E (D.classGroupToMinusQuotient S)) (ell : ∀ g, E.ℓ (D.classGroupToMinusQuotient S g) = (edge D.B D.K S).ℓ g) :
    Edge.map h (.id Λ) (CentralTwist.centre D Λ le_rfl S (𝒯.Θ (Z.reached_K _) V b S t)) = 0 := by
  have r := Z.reached_K D.toR
  refine eq_of_dense fun a z => 𝒯.hasLims r a fun x hx => z x ?_
  have Θ : V.IsTheta x ((𝒯.fam _ r).π x) (br D b) S t (𝒯.Θ r V b S t) := (𝒯.hasΘ r hV b (Set.union_subset lev.1.2 hR)).out x hx t
  generalize 𝒯.Θ r V b S t = F at Θ ⊢
  obtain ⟨hx, y, rfl, hπ⟩ := hx
  have low := RootNumber₂.level_diff lev.1 fun m => G.not_inert le_rfl (.inl m) inert
  replace hπ := hπ.mono low ((𝒯.level _ r).subset.trans (Set.union_subset low.2 fun _ m => ⟨hR m, fun ⟨_, a, e⟩ =>
    G.not_inert le_rfl (.inr (D.R_good ((D.R_primeSet.stable.smul_mem_iff (D.K_le_F a)).1 (e.symm ▸ m)))) inert⟩)) le_rfl
  obtain ⟨η, hη, sq⟩ := FamilyFunctionalEquation.exists_half _ (CentralTwist.half_mem D Λ le_rfl S) hx fun g => by
    rw [← D.sqrtEps_spec.1 g]; simp [CentralTwist.half_toCl, Z.Family.map_algebraMap_padicInt₂ hx]
  replace sq (g : D.GK) := sq g (D.cK g) (by simp)
  obtain ⟨δ, hδ⟩ := RootNumber₂.exists_anti D.basic t D (fun w m => (lev.1.stable.smul_mem_iff (D.N_le_K D.c_sq)).1 (smul_smul D.c D.c w ▸ cS _ m)) sq
  have pol (χ : Chars (D.T S) ℂ_[p]) : RootNumber₂.Pol S q (tw (br D b) (η * χ.comp (D.classGroupToMinusQuotient S))) := by
    refine ⟨lev.1, mem, deep, inert, only, fun w n g I => ?_, fun g => ?_, fun g m => ?_⟩
    · rw [FamilyFunctionalEquation.tw_apply, LimitFieldTwists.toCl_inertia n g I, map_one, br_unramifiedOutside D b S w n g I, one_mul]
    · have a : br D b (D.cK g) = br D b g := DFunLike.congr_fun (conj_branchCharacter r b fun _ => D.conj_mem_K D.c_mem_F) g
      have e : br D b g * br D b g = 1 := DFunLike.congr_fun ((pow_two _).symm.trans (br_sq_eq_one D b)) g
      have k (g) : (η * χ.comp (D.classGroupToMinusQuotient S)) (toCl _ S g) = η (toCl _ S g) * χ (D.toT S g) := rfl
      rw [← Units.val_mul, FamilyFunctionalEquation.tw_apply, FamilyFunctionalEquation.tw_apply, mul_mul_mul_comm, a, e, one_mul, k, k, mul_mul_mul_comm, D.toT_cK_eq_inv, map_inv, inv_mul_cancel, mul_one, mul_comm]
      exact sq g
    · rw [FamilyFunctionalEquation.tw_apply, br_eq_one_of_mem D b m, one_mul]; exact Chars.norm_sub_one_lt (p := p) (η * χ.comp (D.classGroupToMinusQuotient S)) _
  have ov := Θ.overAt.twist _ (CentralTwist.half_mem D Λ le_rfl S)
  refine (y.overAt_map (.id Λ) h ov).eqAt (y.overAt_of_isOver (by rw [← (algebraMap (Iwasawa Λ (D.T S)) (E.𝔸 Λ)).map_zero]; apply Bdry.isOver_algebraMap)) V.z δ fun ξ f => Nat.frequently_even.mp ?_
  let γ := η * (δ * ξ).comp (D.classGroupToMinusQuotient S)
  filter_upwards [(far_of_near ((y.valAt_map (.id Λ) h ov).and (y.valAt_eul 0 1))).at (δ * ξ),
    (far_of_near (Θ.overAt.valAt_twist _ (CentralTwist.half_mem D Λ le_rfl S) η hη)).at ((δ * ξ).comp (D.classGroupToMinusQuotient S)), Θ.val.at γ,
    (hV.isU.scal_ne_zero (S := S) t hπ.isFix_cen (isFix_branchCharacter D b)).at γ, RootNumber₂.exists_lower hV hπ b t γ] with n e1 e2 val ne bdd even
  have e : (E.θ V.z n * (δ * ξ)).comp (D.classGroupToMinusQuotient S) = (edge D.B D.K S).θ V.z n * (δ * ξ).comp (D.classGroupToMinusQuotient S) := by rw [← Edge.θ_comp ell]; rfl
  obtain ⟨e1, e0⟩ := e1 even V.z
  rw [eul, map_zero, map_zero, Polynomial.eval₂_zero] at e0
  rw [e0, e1, e, RingHom.comp_id, e2 even, mul_left_comm]
  have pol := pol (E.θ V.z n * (δ * ξ))
  rw [e, mul_left_comm] at pol
  obtain ⟨_, li⟩ := hδ _ ((isFix_branchCharacter D b).tw (((edge D.B D.K S).isOfFinOrder_θ V.z n).mul (LimitFieldTwists.fin_comp f (D.classGroupToMinusQuotient S)))).fin
  rw [← FamilyFunctionalEquation.tw_mul, mul_assoc, show ξ.comp (D.classGroupToMinusQuotient S) * (η * δ.comp (D.classGroupToMinusQuotient S)) = γ from mul_rotate' ..] at li
  have cr : IsCrit D.B D.basic t _ := ⟨_, _, li, RootNumber₂.weights_critical⟩
  exact (mul_eq_zero.1 <| (Algebra.smul_def _ _).symm.trans (pol.eq_zero li hπ (fun c e => (𝒯.polarised _ r (fun _ => D.conj_mem_K D.c_mem_F) (D.N_le_K D.c_sq)).forms c e _ hx)
    (val even _ cr) (bdd even cr))).resolve_left ((map_ne_zero (algebraMap ℂ_[p] (Ultra ℂ_[p]))).2 (ne even _ cr))

end Fam

theorem SliceTheory.Meas.of_sign {X : R.Slice D.toR} (𝒯 : Fam.Tower D X.Λ) (hV : V.Laws) : (of 𝒯 V).Sign := by
  intro t b T q dl mem only _ E h
  have : D.B.HasEll (L := D.K) (D.toT T.S) := by
    have n : D.c ∉ D.B.LimitFieldOfE := by rw [← D.E_eq]; exact D.c_notMem_E
    obtain ⟨l, e⟩ := LagrangianBundles.Lev.exists_hom_of_isAnticyclotomic (D := D) (S := T.S) (h := (D.B.ell ·)) ⟨(D.B.ellRestrict D.K).continuous, map_mul (D.B.ellRestrict D.K),
      fun w h _ => D.B.ell_unr (h <| dl.level.2 ·), fun g h e => by simp [e, D.B.ell_conj, Base.sign, n]⟩
    exact D.B.hasEll_mk l e
  let E₀ := D.B.edge (L := D.K) (D.toT T.S)
  have ell : ∀ g, E₀.ℓ (D.classGroupToMinusQuotient T.S g) = (Fam.edge D.B D.K T.S).ℓ g := (toCl_surjective _ _).forall.2 fun g =>
    (this.ellOn_apply g).trans (Base.HasEll.ellOn_apply (π := toCl D.K.toSubgroup T.S) g).symm
  have un : E₀.D = (Fam.edge D.B D.K T.S).D.map (D.classGroupToMinusQuotient T.S).toMonoidHom := by
    simp only [E₀, Base.edge_D, unitsIn, Subgroup.map_iSup, Subgroup.map_map]; rfl
  have h₀ : (Fam.edge D.B D.K T.S).IsHom E₀ (D.classGroupToMinusQuotient T.S) := ⟨fun d m => un.ge ⟨d, m, rfl⟩, fun d _ => by rw [ell]⟩
  have h₁ : E₀.IsHom E (.id _) := by
    constructor <;> rw [un] <;> rintro _ ⟨d, m, rfl⟩
    exacts [h.mem d m, (h.ker d m).trans (ell d).symm.congr_left]
  have := congrArg (Edge.map h₁ (.id X.Λ)) (𝒯.sign hV b t dl.R_subset dl.cStable mem q.isDeep.deep (G.probe_line_and_inert q .K).2 only h₀ ell)
  exact (Edge.map_map (h := h₀) (f := .id X.Λ) h₁ (.id X.Λ) h _).symm.trans (this.trans (map_zero _))

end ArtinSoluble.L
