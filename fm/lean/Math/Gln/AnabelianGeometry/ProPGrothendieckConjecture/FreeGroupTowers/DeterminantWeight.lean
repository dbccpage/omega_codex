import Gln.AnabelianGeometry.ProPGrothendieckConjecture.FreeGroupTowers.Statements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HomologyCharacter.AxSenTate.Main

noncomputable section
namespace ProPGrothendieck.FreeGroupTowers
open AbsoluteGrothendieck AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions ProPGrothendieck.MetabelianQuotients Matrix
open AbsoluteGrothendieck.L0 (Qb chi form)
variable {p : ℕ} [Fact p.Prime] {n : ℕ}
def rowHasWeight (A : padicAbsGaloisGroup p → Matrix (Fin n) (Fin n) ℤ_[p]) (k : ℕ) (c : Fin n → ℂ_[p]) : Prop := ∃ U : Subgroup (padicAbsGaloisGroup p),
  IsOpen (U : Set (padicAbsGaloisGroup p)) ∧ ∀ σ ∈ U, ∀ l, form c (fun i => A σ i l) = chi p σ ^ k * galoisExtendCompletion σ (c l)

theorem cyclotomicChar_pow_eq_det_iff_weight_eq (hp : p ≠ 2) (A : padicAbsGaloisGroup p → Matrix (Fin n) (Fin n) ℤ_[p]) (hs : ⊤ ≤ Submodule.span ℂ_[p] {c | rowHasWeight A 0 c ∨ rowHasWeight A 1 c}) :
    ∃ w ≤ n, (∀ w', (∃ u : Fin w' → Fin n → ℂ_[p], (∀ i, rowHasWeight A 1 (u i)) ∧ LinearIndependent (Qb p) u) ↔ w' ≤ w) ∧
      ∀ w' : ℕ, (∃ U : Subgroup (padicInertiaSubgroup p), IsOpen (U : Set (padicInertiaSubgroup p)) ∧ ∀ σ ∈ U,
        ((padicCyclotomicChar (σ : padicAbsGaloisGroup p) : ℤ_[p]ˣ) : ℤ_[p]) ^ w' = (A σ).det) ↔ w' = w := by
  classical
  let b0 := Module.Basis.ofSpan hs
  let b := b0.reindex (b0.indexEquiv (Pi.basisFun ℂ_[p] (Fin n)))
  have hb : ∀ i, ∃ k ≤ 1, rowHasWeight A k (b i) := fun i =>
    (Module.Basis.ofSpan_subset hs ⟨_, (b0.reindex_apply _ i).symm⟩).elim (fun h => ⟨0, by simp, h⟩) fun h => ⟨1, le_rfl, h⟩
  choose k k1 U0 u1 u2 using hb
  have hU := W71.Ex.isOpen_subgroup_iInf_fin U0 u1
  have u3 := fun σ (h : σ ∈ ⨅ i, U0 i) i => u2 i σ (Subgroup.mem_iInf.1 h i)
  generalize ⨅ i, U0 i = U at hU u3
  have oH : ∀ V : Subgroup (padicAbsGaloisGroup p), IsOpen (V : Set (padicAbsGaloisGroup p)) → IsOpen (V.comap (padicInertiaSubgroup p).subtype : Set (padicInertiaSubgroup p)) :=
    fun V h => h.preimage continuous_subtype_val
  let B : Matrix (Fin n) (Fin n) ℂ_[p] := Matrix.of b
  have d0 : B.det ≠ 0 := ((isUnit_iff_isUnit_det _).1 (linearIndependent_rows_iff_isUnit.1 b.linearIndependent)).ne_zero
  have hc : Fintype.card {i // k i = 1} = ∑ i, k i := by
    rw [Fintype.card_subtype, Finset.card_filter]
    exact Finset.sum_congr rfl fun i _ => by have := k1 i; split_ifs <;> omega
  have zi : Function.Injective (GaussFieldAbelConverse.zc p) := (algebraMap ℚ_[p] ℂ_[p]).injective.comp Subtype.val_injective
  refine ⟨∑ i, k i, hc ▸ (Fintype.card_subtype_le _).trans (by simp), fun w' => ⟨fun ⟨u, h1, h2⟩ => ?_, fun h => ?_⟩, ?_⟩
  · have key : ∀ c, rowHasWeight A 1 c → c ∈ Submodule.span (Qb p) (Set.range fun i : {i // k i = 1} => b i) := fun c ⟨V, v1, v2⟩ => by
      have e : ∀ l, c l = ∑ i, b.repr c i * b i l := fun l => by simpa using congrFun (b.sum_repr c).symm l
      have h3 : ∀ σ ∈ U ⊓ V, ∀ i, b.repr c i * chi p σ ^ k i = chi p σ * galoisExtendCompletion σ (b.repr c i) := fun σ hσ i => by
        refine sub_eq_zero.1 (congrFun (eq_zero_of_vecMul_eq_zero (M := (galoisExtendCompletion σ).mapMatrix B)
          (by rw [← RingHom.map_det]; exact (map_ne_zero _).2 d0)
          (v := fun i => b.repr c i * chi p σ ^ k i - chi p σ * galoisExtendCompletion σ (b.repr c i)) (funext fun l => ?_)) i)
        have h4 := v2 σ hσ.2 l
        rw [e l, ← b.sum_repr c, TowerFormsPoints.CU.form_sum_smul₃, b.sum_repr c] at h4
        simp only [u3 σ hσ.1, map_sum, map_mul, pow_one, Finset.mul_sum] at h4
        simp [vecMul, dotProduct, B, sub_mul, mul_assoc, h4]
      rw [← b.sum_repr c]
      refine Submodule.sum_mem _ fun i _ => ?_
      by_cases hi : k i = 1
      · obtain ⟨a, ha⟩ := TowerFormsPoints.CU.exists_algebraMap_eq_of_fixed_by_open₂ (U ⊓ V) (hU.inter v1) (b.repr c i) fun σ hσ => by
          have := h3 σ hσ i
          rw [hi, pow_one, mul_comm] at this
          exact (mul_left_cancel₀ (TowerFormsPoints.CU.chi_ne_zero₃ σ) this).symm
        rw [ha, algebraMap_smul]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨i, hi⟩, rfl⟩)
      · rw [SenSplittingMarkedGroup.WeightOneOccurrence.tateTwistNoInvariants_holds hp _ 1 (b.repr c i) (oH (U ⊓ V) (hU.inter v1)) one_ne_zero fun σ hσ => ?_, zero_smul]
        · exact Submodule.zero_mem _
        have := h3 σ hσ i
        rw [show k i = 0 by have := k1 i; omega, pow_zero, mul_one] at this
        rw [W71.Ex.cyclotomicCharPow_eq_chi_zpow, zpow_one]
        exact this.symm
    have := Module.Finite.span_of_finite (Qb p) (Set.finite_range fun i : {i // k i = 1} => b i)
    have h5 := (LinearIndependent.of_comp (v := fun i => (⟨u i, key _ (h1 i)⟩ : Submodule.span (Qb p) _)) (Submodule.subtype _) h2).fintype_card_le_finrank
    rw [Fintype.card_fin] at h5
    exact h5.trans (hc ▸ finrank_range_le_card _)
  · obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le (α := Fin w') (β := {i // k i = 1}) (by rwa [Fintype.card_fin, hc])
    exact ⟨fun i => b (f i), fun i => ⟨U, hU, fun σ hσ l => (u3 σ hσ _ l).trans (by rw [(f i).2])⟩,
      (b.linearIndependent.restrict_scalars' (Qb p)).comp _ (Subtype.val_injective.comp f.injective)⟩
  obtain ⟨G, g1, -, g2⟩ := CharacterOnH2FromWeights.Adm.adm_main p hp _ (fun σ => (A σ).det * ((padicCyclotomicChar (σ : padicAbsGaloisGroup p))⁻¹ : ℤ_[p]ˣ) ^ ∑ i, k i) B.det (oH U hU) d0
    fun σ hσ => by
      have e : B * (GaussFieldAbelConverse.zc p).mapMatrix (A σ) = Matrix.of fun i l => chi p σ ^ k i * (galoisExtendCompletion (σ : padicAbsGaloisGroup p)).mapMatrix B i l := by
        ext i l
        exact (Finset.sum_congr rfl fun j _ => mul_comm _ _).trans (u3 σ hσ i l)
      have e1 := congrArg det e
      rw [det_mul, det_mul_column, ← RingHom.map_det, ← RingHom.map_det, Finset.prod_pow_eq_pow_sum] at e1
      show galoisExtendCompletion _ _ = GaussFieldAbelConverse.zc p _ * _
      refine mul_left_cancel₀ (pow_ne_zero (∑ i, k i) (TowerFormsPoints.CU.chi_ne_zero₃ σ)) ?_
      rw [← e1, ← mul_assoc, chi, ← map_pow, ← map_mul, mul_left_comm, ← mul_pow, Units.mul_inv, one_pow, mul_one, mul_comm]
  have g3 : ∀ σ ∈ G, ((padicCyclotomicChar (σ : padicAbsGaloisGroup p) : ℤ_[p]ˣ) : ℤ_[p]) ^ ∑ i, k i = (A σ).det := fun σ hσ => by
    rw [← one_mul (_ ^ _), ← g2 σ hσ, mul_assoc, ← mul_pow, Units.inv_mul, one_pow, mul_one]
  refine fun w' => ⟨fun ⟨V, v1, v2⟩ => ?_, fun e => e ▸ ⟨G, g1, g3⟩⟩
  by_contra hne
  refine one_ne_zero (SenSplittingMarkedGroup.WeightOneOccurrence.tateTwistNoInvariants_holds hp (G ⊓ V) ((w' : ℤ) - (∑ i, k i : ℕ)) 1 (g1.inter v1) (by omega) fun σ hσ => ?_)
  have e := congrArg (GaussFieldAbelConverse.zc p) ((v2 σ hσ.2).trans (g3 σ hσ.1).symm)
  rw [map_pow, map_pow] at e
  rw [W71.Ex.cyclotomicCharPow_eq_chi_zpow, zpow_sub₀ (TowerFormsPoints.CU.chi_ne_zero₃ _), zpow_natCast, zpow_natCast, show σ • (1 : ℂ_[p]) = 1 from map_one (galoisExtendCompletion _), mul_one]
  exact div_eq_one_iff_eq (pow_ne_zero _ (TowerFormsPoints.CU.chi_ne_zero₃ _)) |>.2 e

theorem allDeterminantCharacter_of_allTowerSection (sch : allFreeProPSchreier) (bas : allHomologyCoordinates) (sec : allTowerSection) : allDeterminantCharacter := by
  classical
  intro p _ G _ _ _ _ _ _ r hF T V st hV
  obtain ⟨e, ab, b1, b2, b3, -, b5, b6⟩ := bas p G r hF V hV
  obtain ⟨B0, c0⟩ := exists_finset_mulAut_restricts_to_open_subgroup hV T
  obtain ⟨B1, -, -, c1⟩ := exists_finset_determining_map_up_to_subgroup T V hV
  obtain ⟨G1, H0, ρ1, ρ, s, ha, ⟨s1, s2⟩, hG, hW, -⟩ := sec p G r hF T (B0 ∪ B1) st
  have kV : ∀ σ, ∀ v ∈ V, ρ1 σ v ∈ V := fun σ v hv => by
    obtain ⟨μ, hμ⟩ := c0 _ _ _ _ Finset.subset_union_left (s1 σ)
    exact hμ ⟨v, hv⟩ ▸ (μ _).2
  have rc : ∀ σ, Continuous (ρ1 σ) := fun σ => ha.2.1.comp (Continuous.prodMk_right σ)
  have core : ∀ W : Subgroup (padicAbsGaloisGroup p), IsOpen (W : Set (padicAbsGaloisGroup p)) → ∃ B, ∀ (σ : padicAbsGaloisGroup p) τ κ, T.LiesOverWithActionFixing σ τ κ B →
      σ ∈ W ∧ ∃ hσ : σ ∈ G1, ∃ u ∈ V, ∀ v, κ v = u * ρ1 ⟨σ, hσ⟩ v * u⁻¹ := fun W hW => by
    obtain ⟨c, hc⟩ := (openSubgroupsFiniteConstants_holds p).2 (W ⊓ G1) (hW.inter ha.1)
    refine ⟨B1 ∪ c.image (algebraMap (Qb p) _), fun σ τ κ o => ?_⟩
    obtain ⟨h0, hσ⟩ := hc σ fun x hx => (algebraMap (Qb p) T.KK).injective
      ((o.1 x).symm.trans (o.2.2 _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hx))))
    obtain ⟨u, hu, eu⟩ := c1 σ (s ⟨σ, hσ⟩) τ σ.surjective (s1 ⟨σ, hσ⟩).1 o.1 (fun z hz => (s1 _).2.2 z (Finset.mem_union_right _ hz))
      fun z hz => o.2.2 z (Finset.mem_union_left _ hz)
    refine ⟨h0, hσ, u, hu, fun v => T.inj (RingEquiv.ext fun z => ?_)⟩
    obtain ⟨z, rfl⟩ := τ.surjective z
    rw [← o.2.1, eu, eu, (s1 ⟨σ, hσ⟩).2.1, ← branchedGaloisCover_action_mul, ← branchedGaloisCover_action_mul, inv_mul_cancel_right]
  have sm : ∀ B, ∃ W : Subgroup (padicAbsGaloisGroup p), IsOpen (W : Set (padicAbsGaloisGroup p)) ∧ W ≤ G1 ∧ ∀ σ : G1, (σ : padicAbsGaloisGroup p) ∈ W → T.LiesOverWithActionFixing (σ : padicAbsGaloisGroup p) (s σ) (ρ1 σ) B :=
    fun B => by
      choose O hO hr using s2
      refine ⟨G1 ⊓ ⨅ z ∈ B, O z, ?_, inf_le_left, fun σ h => ⟨(s1 σ).1, (s1 σ).2.1, fun z hz => hr z σ ((biInf_le O hz :) h.2)⟩⟩
      simp only [Subgroup.coe_inf, Subgroup.coe_iInf]
      exact ha.1.inter (isOpen_biInter_finset fun z _ => hO z)
  have am : ∀ v ∈ V, ∀ v' ∈ V, ab (v * v') = ab v + ab v' := fun v h v' h' => funext fun i => (b2 i).2 v h v' h'
  have cj : ∀ u ∈ V, ∀ v ∈ V, ab (u * v * u⁻¹) = ab v := fun u hu v hv => by
    have := am _ (mul_mem (mul_mem hu hv) (inv_mem hu)) u hu
    rw [inv_mul_cancel_right, am u hu v hv, add_comm] at this
    exact (add_right_cancel this).symm
  have fc : ∀ c, ContinuousOn (fun v => form c (ab v)) V := fun c =>
    continuousOn_finsetSum _ fun i _ => (TowerFormsPoints.CU.continuous_zc_cuspGroups.comp_continuousOn (b2 i).1).mul continuousOn_const
  have fe : ∀ (c : _ → ℂ_[p]) l, form c (ab (e l)) = c l := fun c l => by rw [b3, W71.Ex.form_single_one]
  let A : padicAbsGaloisGroup p → Matrix _ _ ℤ_[p] := fun σ => if h : σ ∈ G1 then Matrix.of fun i l => ab (ρ1 ⟨σ, h⟩ (e l)) i else 1
  have hA : ∀ σ (h : σ ∈ G1) l, (fun i => A σ i l) = ab (ρ1 ⟨σ, h⟩ (e l)) := fun σ h l => by simp only [A, dif_pos h]; rfl
  obtain ⟨w, w1, w2, w3⟩ := cyclotomicChar_pow_eq_det_iff_weight_eq hF.1 A fun c _ => by
    have h1 := Submodule.mem_map_of_mem (f := LinearMap.funLeft ℂ_[p] ℂ_[p] fun l => (⟨e l, b1 l⟩ : V))
      (PuncturedLineInertia.langFixedVectorBasis_holds p G1 H0 G ρ1 ρ ha (sch p G r hF).2.1 hG V hV (fun v => form c (ab v))
        ⟨(fc c).domRestrict, fun u v => by simp only [Subgroup.coe_mul, am _ u.2 _ v.2, TowerFormsPoints.CU.form_add_right₂]⟩)
    rw [Submodule.map_span] at h1
    rw [← funext (fe c)]
    refine Submodule.span_mono ?_ h1
    rintro _ ⟨ψ, ⟨h2, k, H, h3, h4⟩, rfl⟩
    by_cases h0 : ψ = 0
    · exact .inl ⟨⊤, isOpen_univ, fun σ _ l => by simp [h0, form]⟩
    have h5 : ∀ v : V, ψ v = form (fun l => ψ ⟨e l, b1 l⟩) (ab v) := fun v => by
      simpa [b1] using b5 (fun g => if h : g ∈ V then ψ ⟨g, h⟩ else 0)
        (continuousOn_iff_continuous_domRestrict.2 (h2.1.congr fun x => by simp [Set.domRestrict]))
        (fun a h a' h' => by simp only [dif_pos h, dif_pos h', dif_pos (mul_mem h h')]; exact h2.2 ⟨a, h⟩ ⟨a', h'⟩) v v.2
    have h6 : ∀ m : ℕ, k = m → rowHasWeight A m fun l => ψ ⟨e l, b1 l⟩ := fun m hm => ⟨H ⊓ G1, h3.inter ha.1, fun σ hσ l => by
      obtain ⟨a, b⟩ := h4 ⟨σ, hσ.2⟩ hσ.1 ⟨e l, b1 l⟩
      rw [hA σ hσ.2, ← zpow_natCast, ← hm]
      exact (h5 ⟨_, a⟩).symm.trans b⟩
    refine (hW V ((H ⊓ G1).comap (padicInertiaSubgroup p).subtype) k ψ hV ((h3.inter ha.1).preimage continuous_subtype_val)
      (fun σ h => (ha.2.2.1 σ).2 h.2) h0 ⟨h2, fun σ hσ u hu => ?_⟩).imp (h6 0) (h6 1)
    obtain ⟨a, b⟩ := h4 ⟨_, hσ.2⟩ hσ.1 u
    exact (congrArg ψ (Subtype.ext (DFunLike.congr_fun (ha.2.2.2 σ ⟨_, hσ.2⟩ rfl) _).symm)).trans
      (b.trans (congrArg (· * _) (W71.Ex.cyclotomicCharPow_eq_chi_zpow p σ k).symm))
  refine ⟨w, w1, fun w' => Iff.trans ⟨fun ⟨u, h1, h2⟩ => ?_, fun ⟨u, h1, h2⟩ => ?_⟩ (w2 w'), fun w' => Iff.trans ⟨fun ⟨B, h⟩ => ?_, fun ⟨U, h1, h2⟩ => ?_⟩ (w3 w')⟩
  · refine ⟨fun i l => u i (e l), fun i => ?_, Fintype.linearIndependent_iff.2 fun c hc => congrFun (h2 c fun v hv => ?_)⟩
    · obtain ⟨a1, a2, B, a3⟩ := h1 i
      obtain ⟨W, o1, o2, o3⟩ := sm B
      exact ⟨W, o1, fun σ hσ l => by
        rw [hA σ (o2 hσ), ← b5 _ a1 a2 _ (kV _ _ (b1 l)), pow_one]
        exact a3 σ _ _ (o3 ⟨σ, o2 hσ⟩ hσ) _ (b1 l)⟩
    · simp only [fun i => b5 _ (h1 i).1 (h1 i).2.1 v hv]
      rw [← TowerFormsPoints.CU.form_sum_smul₃]
      simp only [algebraMap_smul, hc]
      simp [form]
  · refine ⟨fun i v => form (u i) (ab v), fun i => ⟨fc _, fun v h v' h' => by simp only [am v h v' h', TowerFormsPoints.CU.form_add_right₂], ?_⟩,
      fun c hc => funext (Fintype.linearIndependent_iff.1 h2 c (funext fun l => by simpa [fe, Algebra.smul_def] using hc _ (b1 l)))⟩
    obtain ⟨W, o1, o2⟩ := h1 i
    obtain ⟨B, hB⟩ := core W o1
    refine ⟨B, fun σ τ κ o v hv => ?_⟩
    obtain ⟨a1, hσ, y, a2, a3⟩ := hB σ τ κ o
    have zf : ∀ x, galoisExtendCompletion σ (GaussFieldAbelConverse.zc p x) = GaussFieldAbelConverse.zc p x := fun x => padicAbsGalois_smul_algebraMap σ _
    have h3 := b5 (fun v => form (u i) (ab (ρ1 ⟨σ, hσ⟩ v))) ((fc _).comp (rc _).continuousOn (kV _))
      (fun a h a' h' => by simp only [map_mul, am _ (kV _ a h) _ (kV _ a' h'), TowerFormsPoints.CU.form_add_right₂]) v hv
    simp only [← hA σ hσ, o2 σ a1] at h3
    simp only [a3, cj y a2 _ (kV _ v hv), h3, padicAbsGalois_smul_def]
    simp only [form, map_sum, map_mul, zf, pow_one, Finset.mul_sum, mul_left_comm]
  · obtain ⟨W, o1, o2, o3⟩ := sm B
    refine ⟨W.comap (padicInertiaSubgroup p).subtype, o1.preimage continuous_subtype_val, fun σ hσ => ?_⟩
    simp only [A, dif_pos (o2 hσ : (σ : padicAbsGaloisGroup p) ∈ G1)]
    exact (b6 _ (kV _) (rc _).continuousOn (fun a _ a' _ => map_mul _ a a') _).1 (h σ σ.2 _ _ _ (fun _ => rfl) (o3 ⟨σ, o2 hσ⟩ hσ))
  · obtain ⟨O, o1, o2⟩ := isOpen_induced_iff.1 h1
    obtain ⟨W, hW⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one o1 (o2.ge U.one_mem)
    obtain ⟨B, hB⟩ := core W.toSubgroup W.isOpen
    refine ⟨B, fun σ hH σ0 τ κ e0 o => ?_⟩
    obtain rfl : σ0 = σ := funext e0
    obtain ⟨a1, hσ, y, a2, a3⟩ := hB σ τ κ o
    refine (b6 κ (fun v hv => a3 v ▸ mul_mem (mul_mem a2 (kV _ v hv)) (inv_mem a2)) ((ga_holds₂ _ _ T).2.2.1 _ _ _ _ o).continuousOn
      (fun a _ a' _ => map_mul _ a a') _).2 ((h2 ⟨σ, hH⟩ (o2.le (hW a1))).trans ?_)
    simp only [A, dif_pos hσ, a3, fun l => cj y a2 _ (kV ⟨σ, hσ⟩ _ (b1 l))]
end ProPGrothendieck.FreeGroupTowers
