import Gln.ArtinConjecture.SolubleLayers.PadicPeriods.Weights
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AinfModules.Spanning
noncomputable section
namespace ArtinSoluble.P
open Filter Topology ClassFieldsTheory.LA PadicPeriodWeights
open PadicHodge hiding io
variable {p : ℕ} [hp : Fact p.Prime] {H : Subgroup (Γ p)} {l : Γ p → ℚ_[p]} {g : Γ p}

theorem IsHom.isHom_algebraMap_comp (h : IsHom H l) : IsHom H fun g => algebraMap _ (Qp p) (l g) :=
  ⟨fun a ha b hb => by simp only [h.1 a ha b hb, map_add], (continuous_algebraMap _ _).comp_continuousOn h.2⟩

theorem IsHom.unram_of_hasWt (h : IsHom H l) (ho : IsOpen (H : Set (Γ p)))
    (w : HasWt (fun g => algebraMap _ (Qp p) (l g)) 1 0) (hg : g ∈ H) (d : Deg g 0 0) : l g = 0 := by
  obtain ⟨U, -, o, φ, ch, e⟩ := exists_exp h.isHom_algebraMap_comp ho
  have lgφ := fun g hg => (toCp_padicLog_eq_lg (e g hg).1).symm.trans (congrArg toPadicComplex₂ (e g hg).2)
  have : ∀ g ∈ U, ∃ η : ℤ_[p]ˣ, algebraMap ℚ_[p] _ (η : ℤ_[p]) = φ g := fun g hg => by
    have nr := (e g hg).1
    obtain ⟨a, ha⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := ℚ_[p]) (φ g)).2 fun t =>
      toPadicComplex₂.injective ((galois_toCp_comm _ _).symm.trans (eq_of_padicLog_eq₂ (nr.σ t) nr (by rw [← sigmaC_lg_eq_lg_sigmaC nr, lgφ g hg, galois_toCp_comm, t.commutes])))
    exact ⟨PadicInt.mkUnits (u := a) (by rw [← norm_algebraMap' (Qp p), ha, ← norm_toCp_eq, nr.norm]), ha⟩
  choose! η hη using this
  obtain ⟨β, hβ⟩ := hasWt_iff.1 w
  obtain ⟨a, ha⟩ := approx β (ClassFieldsTheory.LA.p_pos (p := p))
  obtain ⟨x, nr, hx⟩ := exists_padicLog_eq₂ (y := β - toPadicComplex₂ a) ha
  obtain ⟨W, oW, hW⟩ := ex_open ((ev_open o).and (hβ.and (ev_fix a)))
  have le : W ≤ U := fun g hg => (hW g hg).1
  obtain ⟨W', le', o', u⟩ := PeriodModulesAndTowers.sen p W η x oW
    (fun a ha b hb => Units.ext (Subtype.ext ((algebraMap ℚ_[p] (Qp p)).injective (by
      rw [hη _ (le (mul_mem ha hb)), ch.mul a (le ha) b (le hb), ← hη a (le ha), ← hη b (le hb), ← map_mul]; rfl))))
    (((algebraMap_isometry ℚ_[p] (Qp p)).isEmbedding.comp IsEmbedding.subtypeVal).continuousOn_iff.2
      ((ch.cont.mono le).congr fun g hg => hη g (le hg))) nr.ne fun g hg => by
      obtain ⟨m, c, f⟩ := hW g hg
      simp only [inv_one, AlgEquiv.one_apply, mul_zero, sub_zero] at c
      rw [IsScalarTower.algebraMap_apply ℚ_[p] (Qp p) ℂ_[p], hη g m]
      refine eq_of_padicLog_eq₂ (nr.σ g) ((e g m).1.mul nr) ?_
      rw [← sigmaC_lg_eq_lg_sigmaC nr, ClassFieldsTheory.LA.padicLog_mul₃ (e g m).1 nr, hx, lgφ g m, c, map_sub, galois_toCp_comm, f]; ring
  have := W'.quotient_finite_of_isOpen o'
  obtain ⟨n, n0, -, hn⟩ := W'.exists_pow_mem_of_index_ne_zero W'.index_ne_zero_of_finite g
  obtain ⟨P, -, -, hP⟩ := (PadicHodge.trans p).ind (IsAlgClosed.lift : CharactersWithLocalConditions.Qb →ₐ[ℚ] Qp p).toRingHom
  have dn : Deg (g ^ n) 0 0 := by
    rw [← (PadicHodge.trans p).ine _ _ _ hP] at d ⊢; rw [map_pow]; exact Subgroup.pow_mem _ d n
  have pw : ∀ n : ℕ, l (g ^ n) = n * l g := fun n => by
    induction n with
    | zero => simpa using h.1 1 H.one_mem 1 H.one_mem
    | succ n ih => rw [pow_succ, h.1 _ (H.pow_mem hg n) _ hg, ih]; push_cast; ring
  have z := (e _ (le (le' hn))).2
  rw [← hη _ (le (le' hn)), u _ hn dn, pw] at z
  simpa [n0.ne'] using z

theorem exists_wt_comb {ι : Type} [Fintype ι] (ho : IsOpen (H : Set (Γ p))) (l : ι → Γ p → ℚ_[p])
    (h : ∀ i, IsHom H (l i)) (card : Fintype.card ι = H.index)
    (ind : ∀ c : ι → ℚ_[p], (∀ g ∈ H, Deg g 0 0 → ∑ i, c i * l i g = 0) → ∀ i, c i = 0)
    (a : Γ p → Qp p) (ha : ∀ s, ∀ g ∈ H, a (s * g) = a s) :
    ∃ c : ι → Qp p, ∀ s, ∑ i, c i * wtHom (fun g => algebraMap _ (Qp p) (l i g)) s = a s := by
  classical
  have W := fun i => (h i).isHom_algebraMap_comp.hasWt ho 1
  have ws : ∀ i s, wtHom (fun g => algebraMap _ (Qp p) (l i g)) s =
      s (wtHom (fun g => algebraMap _ (Qp p) (l i g)) 1) := fun i s => by
    simpa only [AlgEquiv.commutes, mul_one] using ((W i).gal s).wtHom_eq
  obtain ⟨K, fd, rfl⟩ := (PadicHodge.trans p).fixed H ho
  let w (i) : K := ⟨wtHom (fun g => algebraMap _ (Qp p) (l i g)) 1,
    (InfiniteGalois.fixedField_fixingSubgroup K).le fun g =>
      (ws i g).symm.trans (by simpa only [one_mul] using (h i).isHom_algebraMap_comp.wtHom_mul_right (s := 1) ho g.2)⟩
  have li : LinearIndependent ℚ_[p] w := Fintype.linearIndependent_iff.2 fun c hc => ind c fun g hg d => by
    refine IsHom.unram_of_hasWt (l := fun g => ∑ i, c i * l i g) ⟨fun a ha b hb => ?_,
      continuousOn_finsetSum _ fun i _ => continuousOn_const.mul (h i).2⟩ ho ?_ hg d
    · simp only [fun i => (h i).1 a ha b hb, mul_add, Finset.sum_add_distrib]
    have s := HasWt.sum Finset.univ fun i => (W i).const_mul (algebraMap _ _ (c i))
    have z := congrArg K.val hc
    simp only [map_sum, map_smul, map_zero] at z
    simp only [Algebra.smul_def] at z
    simp only [map_sum, map_mul]
    exact z ▸ s
  have sp := li.span_eq_top_of_card_eq_finrank' (card.trans (K.finrank_eq_fixingSubgroup_index).symm)
  have := K.fixingSubgroup.quotient_finite_of_isOpen ho
  obtain ⟨e⟩ : Nonempty (ι ≃ Γ p ⧸ K.fixingSubgroup) := Finite.card_eq.1 (Nat.card_eq_fintype_card.trans card)
  let σ (q : ι) : K →ₐ[ℚ_[p]] Qp p := (e q).out.toAlgHom.comp K.val
  have inj : Function.Injective σ := fun q r E => e.injective <| by
    rw [← (e q).out_eq', ← (e r).out_eq']
    exact QuotientGroup.eq.2 fun x => (AlgEquiv.symm_apply_eq _).2 congr($E.symm x)
  have u : IsUnit (Matrix.of fun q i => σ q (w i)) := Matrix.linearIndependent_rows_iff_isUnit.1 <|
    Fintype.linearIndependent_iff.2 fun d hd =>
      Fintype.linearIndependent_iff.1 ((linearIndependent_algHom_toLinearMap ℚ_[p] K (Qp p)).comp σ inj) d
        (LinearMap.ext_on_range sp fun i => by simpa using congrFun hd i)
  obtain ⟨c, hc⟩ := Matrix.mulVec_surjective_iff_isUnit.2 u fun q => a (e q).out
  refine ⟨c, fun s => ?_⟩
  obtain ⟨g, hg⟩ := QuotientGroup.mk_out_eq_mul K.fixingSubgroup s
  obtain ⟨q, hq⟩ := e.surjective s
  rw [← hq] at hg
  rw [← ha s g g.2, ← hg]
  refine (Finset.sum_congr rfl fun i _ => ?_).trans (congrFun hc q)
  rw [← (h i).isHom_algebraMap_comp.wtHom_mul_right ho g.2, ← hg, ws, mul_comm]; rfl

end ArtinSoluble.P
