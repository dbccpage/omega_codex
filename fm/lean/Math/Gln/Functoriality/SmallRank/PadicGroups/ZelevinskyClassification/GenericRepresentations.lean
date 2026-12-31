import Gln.Functoriality.SmallRank.PadicGroups.ZelevinskyClassification.LanglandsEmbedding
import Gln.Functoriality.SmallRank.PadicGroups.BernsteinZelevinsky.UnlinkedSegments
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
open scoped TensorProduct Pointwise NNReal
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace LocalHarmonicAnalysis.LinkedSegments
open AutomorphicComparison (Rp GLv ParabolicInducedSpace Quo mem_parabolicInducedSpace)
open SymplecticTransfer hiding IndS dualP
open SymplecticTransfer.GeometricLemmaDoubleCoset SymplecticTransfer.G1 AdelicSymplecticBasics WhittakerFunctionals AutomorphicRepresentationsGL.Red LB PiTensorProduct
open AutomorphicRepresentationsGL.Lc hiding rec_iso rec_reidx rec_tw rec_triv emb_sc exists_isCuspidalSupport_sum_of_subquotient std cs_seg cs_uniq cs_sup supp rec_nu
open LocalHarmonicAnalysis.Jac hiding act AA
open WeilDeligneTheory (Pt GoodPsi)
open AutomorphicRepresentationsGL (reidx SCusp IsDual rhoB reindexToFin SC IsSeg InD IsSegmentQuotientFamily)
open AutomorphicRepresentationsGL.ZelevinskyClassification (tr sy iso_reidx_of_iso reidx_perm_iso reidx_iso_reidx rx2 reidx_reidx_iso iso_tw reidx_twist_iso)
open LocalHarmonicAnalysis.BernsteinZelevinskyTheory (Ref fl exists_blocks_refinement emb_le le_of le_iso one_blk sq_iso sum_card exists_sub emb_of BlockInducedRepresentation IsCentralExponent IsGenericRepresentation W1 IsGLWhittakerFunctional)
variable {x : Pt} {n : ℕ} {ι ι' : Type} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι']
variable {β : Blocks n} {π : ∀ i, Rp (GLv (β.B i) x.v)} {L M : List (Cl x)} {φ φ' : Cl x} {Δ Δ' : AutomorphicRepresentationsGL.Sg x.v}
def GenericDeterminedBySupport : Prop := ∀ (x : Pt) (ψ : AddChar x.K Circle) (φ φ' : Cl x), GoodPsi x ψ → IsGenericClass ψ φ → IsGenericClass ψ φ' → supp φ = supp φ' → φ = φ'
def pts (Δ : AutomorphicRepresentationsGL.Sg x.v) : List (Cl x) := List.ofFn fun i : Fin (Δ.k + 1) => cl (Δ.σ.tw ((i : ℕ) - Δ.k / 2))
theorem mem_pts {d} {τ : Rp (GLv (Fin d) x.v)} : Δ.Mem d τ ↔ cl τ ∈ pts Δ := by
  simp only [pts, List.mem_ofFn, cl_eq]
  exact ⟨fun ⟨e, i, h, k⟩ => ⟨⟨i, Nat.lt_succ_of_le h⟩, e, k⟩, fun ⟨i, e, k⟩ => ⟨e, i, Nat.le_of_lt_succ i.2, k⟩⟩
theorem sub_iff : Δ.Sub Δ' ↔ pts Δ ⊆ pts Δ' :=
  ⟨fun h c hc => cl_out c ▸ mem_pts.1 (h _ _ (mem_pts.2 ((cl_out c).symm ▸ hc))), fun h _ _ k => mem_pts.2 (h (mem_pts.1 k))⟩
theorem ex_tw {ρ : Rp (GLv ι x.v)} (g : ρ.Good) (t : ℝ) : ex (cl (ρ.tw t)) = ex (cl ρ) + Fintype.card ι * t :=
  ex_eq (good_tw g _) ((centralExponent_ex g).tw t)
theorem pts_nodup (Δ : AutomorphicRepresentationsGL.Sg x.v) : (pts Δ).Nodup := List.nodup_ofFn.2 fun i j h => by
  have k : ∀ i : ℕ, (i - Δ.k / 2 : ℂ) = ((i - Δ.k / 2 : ℝ) : ℂ) := fun i => by simp
  have := congrArg ex h
  simp only [k, ex_tw Δ.sc.2.1, Fintype.card_fin, add_right_inj] at this
  have := mul_left_cancel₀ (Nat.cast_ne_zero.2 Δ.sc.1.ne') this
  exact Fin.ext (by simpa using this)
theorem pts_len (Δ : AutomorphicRepresentationsGL.Sg x.v) : (pts Δ).length = Δ.k + 1 := by simp [pts]
theorem unl (S : Multiset (Cl x)) (h : ∀ c ∈ S, Cu c) : ∃ l : List (AutomorphicRepresentationsGL.Sg x.v),
    (l.map fun Δ => (pts Δ : Multiset (Cl x))).sum = S ∧ l.Pairwise fun a b => ¬ a.Linked b := by
  classical
  induction' e : S.card using Nat.strong_induction_on with N ih generalizing S
  subst e
  by_cases z : S = 0
  · exact ⟨[], z.symm, .nil⟩
  have le : ∀ Δ : AutomorphicRepresentationsGL.Sg x.v, (∀ c ∈ pts Δ, c ∈ S) → (pts Δ : Multiset (Cl x)) ≤ S := fun Δ k =>
    (Multiset.le_iff_subset (Multiset.coe_nodup.2 (pts_nodup Δ))).2 k
  obtain ⟨c, hc⟩ := Multiset.exists_mem_of_ne_zero z
  obtain ⟨m, σ, sc, rfl⟩ := h c hc
  obtain ⟨_, ⟨Δ, k, rfl⟩, mx⟩ := Set.exists_max_image {k | ∃ Δ : AutomorphicRepresentationsGL.Sg x.v, (∀ c ∈ pts Δ, c ∈ S) ∧ Δ.k = k} id
    ((Set.finite_Iic S.card).subset (by
      rintro _ ⟨Δ, k, rfl⟩
      have := Multiset.card_le_card (le Δ k)
      rw [Multiset.coe_card, pts_len] at this; exact Nat.le_of_succ_le this))
    ⟨0, ⟨m, σ, 0, sc⟩, by simpa [pts, AutomorphicComparison.tw_zero] using hc, rfl⟩
  obtain ⟨S', rfl⟩ := Multiset.le_iff_exists_add.1 (le Δ k)
  obtain ⟨l, rfl, b⟩ := ih _ (by simp [pts_len]) S' (fun c hc => h c (Multiset.mem_add.2 (.inr hc))) rfl
  refine ⟨Δ :: l, by simp, List.pairwise_cons.2 ⟨fun Δ' m' ⟨_, n2, U, hU⟩ => n2 (sub_iff.2 ?_), b⟩⟩
  have hU : ∀ c, c ∈ pts U ↔ c ∈ pts Δ ∨ c ∈ pts Δ' := fun c => by
    have := hU _ c.out.2; simpa only [mem_pts, cl_out] using this
  have := mx _ ⟨U, fun c hc => ((hU c).1 hc).elim (k c) fun hc => Multiset.mem_add.2 (.inr
    (Multiset.mem_of_le (List.single_le_sum (by simp) _ (List.mem_map_of_mem m')) hc)), rfl⟩
  have p := (List.subperm_of_subset (pts_nodup Δ) fun c hc => (hU c).2 (.inl hc)).perm_of_length_le
    (by rw [pts_len, pts_len]; exact Nat.succ_le_succ this)
  exact fun c hc => p.symm.subset ((hU c).2 (.inr hc))
theorem seg_supp {ρ : Rp (GLv (Fin n) x.v)} (h : IsSeg Δ.σ Δ.k ρ) : supp (cl ρ) = pts Δ := by
  obtain ⟨c, g, β, π, r, f, q⟩ := h
  choose f hf using f
  obtain rfl := funext hf
  rw [← induced_twist_zero_eq] at q
  refine (IsQuotientOfProduct₂.sq (L := pts Δ) ⟨n, ρ, β, _, g, rfl, ⟨fun i => good_tw (good_reidx _ c.2.1) _, ?_⟩, q⟩).supp_eq_of_subquotient_supercuspidal
    (List.forall_mem_ofFn_iff.2 fun i => ⟨_, _, AutomorphicRepresentationsGL.ZelevinskyClassification.sc_tw c _, rfl⟩)
  rw [pts, List.ofFn_congr r]
  refine congrArg _ (funext fun i => (cl_eq.2 ⟨f _, ?_⟩).symm)
  rw [AutomorphicRepresentationsGL.ZelevinskyClassification.rb r]; simpa using reidx_twist_iso ..
theorem Dat.fn {α : Type*} {l : List α} {f} (d : Dat β π (l.map f)) :
    ∃ a : Fin β.r → α, List.ofFn a = l ∧ ∀ i, cl (π i) = f (a i) := by
  have : l.length = β.r := by simpa using (congrArg List.length d.2).symm
  obtain ⟨a, rfl⟩ : ∃ a : Fin β.r → α, List.ofFn a = l := ⟨fun i => l[i.val], List.ext_getElem (by simp [this]) (by simp)⟩
  exact ⟨a, rfl, congrFun (List.ofFn_injective (d.2.trans (List.map_ofFn ..)))⟩
theorem seg_cl {m k} {σ : Rp (GLv (Fin m) x.v)} {ρ : Rp (GLv (Fin n) x.v)} {ρ' : Rp (GLv ι x.v)} (h : IsSeg σ k ρ)
    (e : cl ρ = cl ρ') : IsSeg σ k (reindexToFin ρ') :=
  let ⟨f, i⟩ := cl_eq.1 e
  AutomorphicRepresentationsGL.ZelevinskyClassification.transf (fun _ ρ => IsSeg σ k ρ) (fun _ _ _ => AutomorphicRepresentationsGL.ZelevinskyClassification.seg_iso) ((Fintype.equivFin ι).symm.trans f)
    (tr (sy (rx2 f _ _ _)) (iso_reidx_of_iso _ i)) h
theorem genericEqUnlinkedSegmentProduct_of_support (U : GenericDeterminedBySupport) (Z : AutomorphicRepresentationsGL.UnlinkedSegmentsIrreducible) : AutomorphicRepresentationsGL.GenericEqUnlinkedSegmentProduct := fun x n ρ ψ n0 g G ⟨_, ⟨Λ, hΛ, y, rfl⟩, w0⟩ => by
  have gn : IsGenericClass ψ (cl ρ) := ⟨n, ρ, g, rfl, Λ, fun z => w0 (by simp [z]; rfl), hΛ⟩
  obtain ⟨l, a, b⟩ := unl _ (isSupercuspidalClass_of_mem_supp (φ := cl ρ) (by rw [dm_class_eq_card g]; simpa))
  choose Q hQ using fun Δ : AutomorphicRepresentationsGL.Sg x.v => AutomorphicRepresentationsGL.ZelevinskyClassification.seg_ex (k := Δ.k) Δ.sc rfl
  obtain ⟨β, π, d⟩ := exists_dat (L := l.map fun Δ => cl (Q Δ)) (List.forall_mem_map.2 fun Δ _ => by
    rw [dm_class_eq_card (hQ Δ).2.1, Fintype.card_fin]; exact DescendingProductExponents.seg_pos (hQ Δ)) rfl
  generalize (List.map dm _).sum = N at β π d
  obtain ⟨Δ, rfl, e⟩ := d.fn
  have q : IsSegmentQuotientFamily β π Δ := fun i => seg_cl (hQ _) (e i).symm
  have u : ∀ i j, ¬ (Δ i).Linked (Δ j) := fun i j k => by
    rcases lt_trichotomy i j with c | rfl | c
    · exact List.pairwise_ofFn.1 b c k
    · exact k.1 fun _ _ => id
    · exact List.pairwise_ofFn.1 b c ⟨k.2.1, k.1, k.2.2.imp fun _ h d τ => (h d τ).trans or_comm⟩
  have gX : (AutomorphicRepresentationsGL.parabolicProduct β π).Good := ⟨smooth_induced_rep, BernsteinZelevinskyTheory.irr_fn.1 (Z x _ β π Δ q u)⟩
  have s : IsQuotientOfProduct₂ (cl (AutomorphicRepresentationsGL.parabolicProduct β π)) _ := ⟨_, _, β, π, gX, rfl, d, AutomorphicComparison.quo_of (AutomorphicComparison.rightInvariant_parabolicInducedSpace _ _ _) LinearMap.id Function.surjective_id fun _ _ => rfl⟩
  have := U x ψ _ _ G ⟨_, _, gX, rfl, d.gn G (List.forall_mem_map.2 fun Δ _ =>
    ⟨_, _, (hQ Δ).2.1, rfl, DescendingProductExponents.qGen x _ _ _ _ _ ψ G (hQ Δ)⟩)⟩ gn (by
      rw [s.sq.supp, ← a, List.map_map]; exact congrArg _ (List.map_congr_left fun Δ _ => seg_supp (hQ Δ)))
  obtain rfl : N = n := by simpa [dm_class_eq_card g, dm_class_eq_card gX] using congrArg dm this
  exact ⟨β, π, Δ, q, u, iso_of_class_eq₂ gX g this⟩
open AutomorphicRepresentationsGL.ZelevinskyClassification in
theorem sq_seg (Z : AutomorphicRepresentationsGL.GenericEqUnlinkedSegmentProduct) (n0 : 0 < n) (δ : SqInt x.v (Fin n)) : ∃ Δ : AutomorphicRepresentationsGL.Sg x.v, IsSeg Δ.σ Δ.k (AutomorphicComparison.squareIntegrableRep δ) := by
  obtain ⟨ψ, gp⟩ := DescendingProductExponents.psi x
  have g := AutomorphicComparison.sq_good δ
  obtain ⟨l, l0, hl⟩ := LocalHarmonicAnalysis.GelfandKazhdan.sqInt_generic (LocalHarmonicAnalysis.casselmanCriterionGL_holds _) δ gp.1 gp.2
  obtain ⟨y, hy⟩ := not_forall.1 fun e => l0 (LinearMap.ext e)
  obtain ⟨β, π, Δ, s, -, T, hT⟩ := Z x n _ _ n0 g gp ⟨_, ⟨l, hl, y, rfl⟩, fun e => hy (by simpa using congrFun e 1)⟩
  have gi := fun i => AutomorphicRepresentationsGL.Lt.good_fin (s i).2.1
  have q : Quo (ParabolicInducedSpace β π 0) (AutomorphicComparison.squareIntegrableRep δ) := AutomorphicComparison.quo_of _ T.toLinearMap T.surjective hT
  have E : Emb (ParabolicInducedSpace β π 0) (AutomorphicComparison.squareIntegrableRep δ) := let ⟨T', h'⟩ := sy ⟨T, hT⟩
    (LocalHarmonicAnalysis.BernsteinZelevinskyTheory.emb_of (AutomorphicComparison.rightInvariant_parabolicInducedSpace _ _ _)).2 ⟨T'.toLinearMap, fun k y _ => h' k y, T'.injective⟩
  choose π' g1 d1 using fun i => exists_dual (gi i)
  obtain ⟨τ, g2, d2, E'⟩ := quo_dual gi g1 d1 g q
  obtain ⟨δ', d3⟩ := sq_dual δ
  replace E' := emb_iso E' (dual_uniq g g2 (AutomorphicComparison.sq_good δ') d2 d3)
  choose c hc using fun i => LocalHarmonicAnalysis.BernsteinZelevinskyTheory.exists_isCentralExponent (gi i)
  have c0 : ∀ i, (Fintype.card (β.B i) : ℝ) ≠ 0 := fun i => Nat.cast_ne_zero.2 (Fintype.card_pos_iff.2 (ne_B β i)).ne'
  have all : ∀ i : Fin β.r, i = ⟨0, (β.blk ⟨0, n0⟩).pos⟩ := fun i => by_contra fun hi => by
    have p := sq_pos δ E (e := fun i => c i / Fintype.card (β.B i)) (fun i => by
      rw [mul_div_cancel₀ _ (c0 i)]; exact continuousLocalEmbedding_of (hc i)) _ (fun i => Nat.zero_le _) hi
    have p' := sq_pos δ' E' (e := fun i => -(c i / Fintype.card (β.B i))) (fun i => by
      rw [mul_neg, mul_div_cancel₀ _ (c0 i)]; exact continuousLocalEmbedding_of ((hc i).dual (g1 i) (d1 i))) _ (fun i => Nat.zero_le _) hi
    linarith
  obtain ⟨r, b, m, u⟩ := β
  obtain rfl : r = 1 := by
    have := (b ⟨0, n0⟩).pos
    have := congrArg Fin.val (all ⟨r - 1, by show r - 1 < r; omega⟩)
    simp at this; omega
  obtain rfl : b = fun _ => 0 := funext fun _ => Subsingleton.elim _ _
  let ρ := reidx (AutomorphicRepresentationsGL.Ld.e1 n0 (0 : Fin 1)).symm (π (0 : Fin 1))
  have gρ : ρ.Good := good_reidx _ (gi _)
  obtain ⟨U, hU⟩ := sy (AutomorphicRepresentationsGL.Ld.one_iso n0 gρ)
  obtain ⟨Q, a, b⟩ := quo_congr (β := AutomorphicRepresentationsGL.Ld.β1 n0) (π' := fun i => reidx (AutomorphicRepresentationsGL.Ld.e1 n0 i) ρ) (fun i => by
    obtain rfl := Subsingleton.elim (α := Fin 1) i 0; exact sy (reidx_reidx_iso _ _ _)) q
  have i : AutomorphicRepresentationsGL.IsIsomorphicRep ρ (AutomorphicComparison.squareIntegrableRep δ) := AutomorphicRepresentationsGL.Red.repIso_of_intertwiner_ne_zero gρ g (T := Q ∘ₗ Submodule.subtype _ ∘ₗ U.toLinearMap)
    (fun k y _ => (congrArg (fun f => Q f.1) (hU k y)).trans (b k _ (U y).2)) fun z => by
      obtain ⟨y, hy⟩ := @exists_ne _ δ.irr.1 0
      obtain ⟨f, hf, rfl⟩ := a.ge (Submodule.mem_top (x := y))
      obtain ⟨w, hw⟩ := U.surjective ⟨f, hf⟩
      exact hy ((congrArg (fun f => Q f.1) hw).symm.trans (LinearMap.congr_fun z w))
  exact ⟨Δ (0 : Fin 1), transf (fun _ ρ => IsSeg _ _ ρ) (fun _ _ _ => seg_iso)
    ((AutomorphicRepresentationsGL.Ld.e1 n0 (0 : Fin 1)).symm.trans (Fintype.equivFin _)) (tr (rx2 _ _ _ _) i) (s (0 : Fin 1))⟩
theorem seg_tw {m k} {σ : Rp (GLv (Fin m) x.v)} {ρ : Rp (GLv (Fin n) x.v)} (h : IsSeg σ k ρ) (z : ℂ) : IsSeg (σ.tw z) k (ρ.tw z) := by
  obtain ⟨c, b, β, π, r, f, q⟩ := h
  choose f hf using f
  obtain rfl := funext hf
  refine ⟨AutomorphicRepresentationsGL.ZelevinskyClassification.sc_tw c z, good_tw b _, β, _, r, fun i => ⟨f i, rfl⟩, ?_⟩
  rw [tw_eq ρ, tw_eq σ]
  exact AutomorphicRepresentationsGL.ZelevinskyClassification.quotient_induced_charTwist (WeilDeligneTheory.E.continuous_normQuasicharacter _) (fun i => sy (AutomorphicRepresentationsGL.ZelevinskyClassification.reidx_charTwist_iso ..)) q
theorem quasiSquareIntegrableIffSegment_of_generic (Z : AutomorphicRepresentationsGL.GenericEqUnlinkedSegmentProduct) : AutomorphicRepresentationsGL.QuasiSquareIntegrableIffSegment := fun x ι _ _ ρ ne g => by
  refine ⟨fun ⟨e, h⟩ => ?_, fun ⟨Δ, h⟩ => ?_⟩
  · obtain ⟨δ, i⟩ := essentiallySquareIntegrable_of_iso (ρ' := reindexToFin ρ) (Fintype.equivFin ι).symm RIso.refl h
    obtain ⟨Δ, s⟩ := sq_seg Z Fintype.card_pos δ
    exact ⟨⟨Δ.m, Δ.σ.tw e, Δ.k, AutomorphicRepresentationsGL.ZelevinskyClassification.sc_tw Δ.sc e⟩, AutomorphicRepresentationsGL.ZelevinskyClassification.seg_iso (sy i) (seg_tw s e)⟩
  · exact (DescendingProductExponents.essentiallySquareIntegrable_of_isSeg h).imp fun e => essentiallySquareIntegrable_of_iso (Fintype.equivFin ι) (reidx_reidx_iso (Fintype.equivFin ι).symm (Fintype.equivFin ι) ρ)
end LocalHarmonicAnalysis.LinkedSegments
