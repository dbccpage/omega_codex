import Gln.GaussianModel.AllRanks.Units.RationalFunctionField
import Gln.GaussianModel.AllRanks.Base.CommonBase
import Gln.GaussianModel.AllRanks.Descent.Main
import Gln.GaussianModel.AllRanks.Descent.TwistedLine
import Gln.GaussianModel.AllRanks.MirrorAutomorphism.Main
import Gln.GaussianModel.AllRanks.Heights.FarHeight.Flow
import Gln.GaussianModel.AllRanks.Theta.FirstLeg.Main

noncomputable section

namespace Grand
open GaussianFoundations GaussianFoundations.Galois Filter Topology Maass Function Descent Far

variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] [NeZero n] {ι B Λ : Type} [Finite ι] (H : FarHeight (matrices L) n)

theorem FarHeight.vote_exists_hasSize_mixture {e : Formula (Const L) Pos Λ ι} {u S R} (b : IsUniformDisjointLabel u S R) (r : On S e.rel) {I : Type} (f : I → Pos → Λ → Cond n)
    (h : ∀ w l, ∃ K c, IsCompact K ∧ ∀ i, support (f i w l).1 ⊆ K ∧ ∀ x, (f i w l).1 x ≤ c) :
    ∃ s, ∀ i, HasSize (H.emb (e.formulaMixtureVote u S (Sht.const _ n) fun w l => Sht.model (matrices L) n w (f i w l))) s 0 := by
  have this (w : Pos) (l : Λ) : ∃ s, ∀ i, HasSize (H.model w (f i w l)) s 0 := by
    obtain ⟨K, c, k, h⟩ := h w l
    obtain ⟨R, one, M, z, box⟩ := Height.exists_box k
    have := FarHeight.basisConst_pos n; have := w.2; have := Real.log_nonneg one
    exact ⟨_, fun i => (H.origin.hasSize_kernel w one z ((h i).1.trans box) (κ := max c 1) (by simp) fun x => le_max_of_le_left ((h i).2 x)).mono
      (mul_le_of_le_one_right (by positivity) (min_le_left ..)) le_rfl⟩
  choose c size using this
  refine ⟨∑ s, c (e.kind (e.frame s)) (e.label s), fun i => ?_⟩
  rw [Formula.map_formulaMixtureVote b r, ← Formula.vote_mixture_eq_of_alike b r (T := fun w l => H.model w (f i w l)) fun w => by exact (H.isGeneric.alike_model w).comp (f i w)]
  obtain ⟨g, eq⟩ := (Formula.vote_eventually_mixture_eq_eval b.shared r (H.emb.comp (Sht.const _ n)) u fun w l => H.model w (f i w l)).exists
  have neutral {ι : Type} [Finite ι] (X : (Const L).Sub ι) : Neutral (H.emb.comp (Sht.const _ n) X) := by simpa using H.neutral_coeff X
  have x : HasSize (e.eval (H.emb.comp (Sht.const _ n)) (fun w l => H.model w (f i w l)) g) _ _ :=
    (HasSize.of_neutral (neutral e.rel)).relImage ((HasSize.pi fun s => (hasSize_perm (g (e.frame s))).2 (size _ (e.label s) i)).reindex _)
  simp only [Finset.sum_const_zero, zero_add, hasSize_zero] at x
  exact eq ▸ hasSize_zero.2 (((b.image _).vote_bdl_mixture_and_ht_le (fun _ => neutral _) x.1).imp_right (·.trans x.2))

namespace Stage

omit [NeZero n] in
theorem untwist {X : Type*} {l : Filter X} {f : (Fin n → 𝔸) → X} (h : Tendsto (fun ξ => f ((twist n).1.mulVec ξ)) (cocompact _) l) : Tendsto f (cocompact _) l :=
  (h.comp (𝔸.mulEquiv (twist n)).toHomeomorph.map_cocompact.le).congr fun ξ => by simp [𝔸.mulEquiv]

variable (S : Stage (matrices L) n) (m : Mirror (matrices L) n) {A : Maass.Curve H.world (FarGroup n) (Fin n → 𝔸)} {x : (Sht.line (matrices L) n).Ext A} (O : Above A 0)
  (emb : x.emb = H.emb.comp m.emb) (pt : ∀ u, x.pt u = u)

abbrev first : Base.View S.flow := S.view x O (pt 0) (farMean n) Theta.farMean_le_far fun X => by simpa [emb] using H.neutral_coeff X

theorem tame_of_values {X : S.field.Sub ι} {Z : (Fin n → 𝔸) → (Sht (matrices L) n).Sub ι} {s : ℝ} (b : S.var.Subbundle₃ X) (z : ∀ u, HasSize (H.emb (m (Z u))) s 0)
    (t : Tendsto (fun u => dist (S.var.val (S.ext.pt u) X) (S.ext.emb (Z u))) (cocompact _) (𝓝 0)) : (S.first H m O emb pt).Tame X s := by
  refine ⟨b, fun {r} p => ⟨(S.hom x O).field ((S.flow.hom p).field b.1), fun Λ l =>
    Mean.Le.approx (Mean.le_const _ (r * s + Λ * 0)) fun ε q => (eventually_map (m := O.ext.pt) (f := cocompact _)).2 ?_⟩⟩
  filter_upwards [(mul_zero Λ ▸ t.const_mul Λ).eventually_le_const q] with u d
  obtain ⟨Y, e⟩ := S.isOver.exists_val b.1 u
  rw [← e, Emb.dist_eq] at d
  have size := ((H.hasSize_flow _ r.log).2 (z u)).move (Y := H.emb (Sht.flow _ n r.log (m Y))) (ε := dist Y (Z u)) (by simp [dist_comm])
  simp only [General.tilt, flow_emb]
  rw [← pt u, S.val_hom x O ((S.isOver.flow _).field b.1), S.isOver.val_flow _ b.1, ← e, S.isOver.flow_emb, hom_emb, General.ofExt_emb, emb, SitedFieldEmbedding.comp_apply, m.map_flow]
  exact (size.tiltHt_le l).trans (by rw [Real.exp_log p]; linarith)

theorem field_le_first : S.var.field ≤ Base.limits {S.first H m O emb pt} := by
  obtain ⟨e, u, T, R, b, r, moves⟩ := (Sht.isGeneric (matrices L) n).vote_exists_coordInvariant_not_tendsto
  obtain ⟨F, f, t⟩ := m.exists_function S.ext S.var S.isOver.const_eq.ge S.isOver.frames b r
  refine S.isOver.field_le S.full f (fun c => ?_) (fun ι _ X c ε p => ?_) fun ξ k y X bdl val ε p => ⟨X, bdl, by simp [p.le], forall_eq.2 ?_⟩
  · obtain ⟨Y, rfl⟩ := S.onto c
    refine moves (m Y) (untwist <| tendsto_iff_dist_tendsto_zero.2 (t.congr fun ξ => ?_))
    rw [S.var.val_const _ c, Emb.dist_eq, ← m.emb.dist_eq, dist_comm, m.apply_symm_apply]
  · obtain ⟨Y, rfl⟩ := S.onto c
    obtain ⟨e, gap⟩ := (Sht.isGeneric (matrices L) n).emb_mem (m Y) ε p
    obtain ⟨T, c, o, r⟩ := Site.exists_large ((eventually_on (m Y)).and (eventually_on e.rel))
    obtain ⟨u, R, b, -⟩ := exists_isUniformDisjointLabel (rich_top : (⊤ : SubField (Const L)).Rich).packings c
    obtain ⟨s, size⟩ := H.vote_exists_hasSize_mixture b r (fun (_ : Unit) _ l => l) fun _ l =>
      let ⟨c, h⟩ := l.1.continuous.bddAbove_range_of_hasCompactSupport l.1.hasCompactSupport; ⟨_, c, l.1.hasCompactSupport, fun _ => ⟨subset_tsupport _, fun x => h ⟨x, rfl⟩⟩⟩
    let Z := m.symm (e.formulaMixtureVote u T (Sht.const _ n) (Sht.model (matrices L) n))
    have bdl := (S.var.const_iff.1 (S.isOver.const Z)).1
    refine ⟨S.ext.emb Z, bdl, ?_, forall_eq.2 ⟨s, S.tame_of_values H m O emb pt (Z := fun _ => Z) bdl (fun _ => by simpa [Z] using size ())
      (by simp [S.var.val_const _ (S.isOver.const Z)])⟩⟩
    rw [dist_comm, Emb.dist_eq, ← m.emb.dist_eq, m.apply_symm_apply]
    exact (Formula.vote_dist_mixture_le_gap b r _ _ o).trans (by simpa using gap.le)
  obtain ⟨s, size⟩ := H.vote_exists_hasSize_mixture b r (fun ξ w E => ((E.divisorAtFrequency ξ).divisorProfile, w.1)) fun _ E => let ⟨c, h⟩ := E.exists_apply_le
    ⟨_, c, E.hasCompactSupport_points.isCompact.image continuous_fst, fun ξ => ⟨fun u n => ⟨(u, _), subset_tsupport _ n, rfl⟩, fun _ => h _⟩⟩
  refine ⟨_, S.tame_of_values H m O emb pt (Z := fun v => Sht.flow _ n ξ (m.symm (e.formulaMixtureVote u T (Sht.const _ n) ((Sht.model (matrices L) n).kernelsAtFrequency ((twist n).1.mulVec ((k : ℚ)⁻¹ • v + y))))))
    (s := ξ.exp * s) bdl (fun v => by rw [m.map_flow, m.apply_symm_apply, H.hasSize_flow]; exact size _) ?_⟩
  refine (t.comp ((Homeomorph.smulOfNeZero (k : ℚ)⁻¹ (by simp)).trans (.addRight y)).map_cocompact.le).congr fun v => ?_
  rw [val, S.isOver.val_flow _ f.1, ← S.isOver.flow_emb, PartialRankEmbedding.dist_eq _ (S.var.const_le (S.var.const_val (S.isOver.rational _) f.1)) (S.var.const_le (S.isOver.const _))]; rfl

end Stage
end Grand
