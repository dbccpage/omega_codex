import Gln.Functoriality.SmallRank.PadicGroups.TemperedGL2.CharacterProducts
import Gln.Functoriality.SmallRank.AutomorphicForms.TensorProduct.WeakProductRanks
section
open NumberField Filter Matrix
open scoped Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace GT.TwoCharacterPrincipalSeries
open AutomorphicRepresentationsGL hiding WBC IsCusp
open WeilDeligneTheory BaseChangeAndInduction AutomorphicTensorProduct
open AutomorphicComparison (Rp GLv ParabolicInducedSpace)
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm ClassSubquotientOfProduct Dat dm_class_eq_card)
variable {x : Pt}
theorem ex_str {M : Multiset (Cl x × ℕ)} (cu : CuspidalMultisegment M) (hM : ∀ p ∈ M, Ex p.1 0) (hc : Multiset.card (M.bind str) ≤ 2)
    {c : Cl x} (m : c ∈ M.bind str) (d : dm c = 1) :
    ∃ t : ℝ, (t = 0 ∨ t = 1 / 2 ∨ t = -1 / 2) ∧ ∀ u, ‖(cc c u : ℂ)‖ = ‖(u : x.K)‖ ^ t := by
  obtain ⟨p, mp, mc⟩ := Multiset.mem_bind.1 m
  have l : p.2 + 1 ≤ 2 := by
    have := (Multiset.card_le_card (Multiset.le_bind M mp)).trans hc
    simpa [str] using this
  obtain ⟨j, hj, rfl⟩ := Multiset.mem_map.1 mc
  have hj' : j ≤ p.2 := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
  have dp : dm p.1 = 1 := by rw [← d, rank_class_twist (nu_cont _)]
  refine ⟨(j : ℝ) - p.2 / 2, ?_, fun u => ?_⟩
  · have : p.2 = 0 ∨ p.2 = 1 := by omega
    rcases this with e | e
    · obtain rfl : j = 0 := by omega
      simp [e]
    · have : j = 0 ∨ j = 1 := by omega
      rcases this with rfl | rfl <;> simp [e] <;> norm_num
  · have e : cc (tw (nu x ((j : ℂ) - p.2 / 2)) p.1) = nu x ((j : ℂ) - p.2 / 2) * cc p.1 := by
      rw [cc_tw (nu_cont _) (by omega), dp]
      exact congrArg (· * cc p.1) (MonoidHom.ext fun u => pow_one (nu x ((j : ℂ) - p.2 / 2) u))
    have e2 := hM p mp u
    rw [e]
    show ‖((nu x _ u * cc p.1 u : ℂˣ) : ℂ)‖ = _
    rw [Units.val_mul, norm_mul, AutomorphicTensorProduct.norm_nu, e2]; simp
theorem aux {ρ : Rp (GLv (Fin 2) x.v)} (g : ρ.Good) {M} (h : IsUnlinkedSegmentProduct (cl ρ) M) (hM : ∀ p ∈ M, Ex p.1 0) :
    SCusp ρ ∨ ∃ (χ : Fin 2 → Chr x) (t : Fin 2 → ℝ), AutomorphicComparison.IsSubquotientRep (PS (χ 0) (χ 1)) ρ ∧
      ∀ i, (t i = 0 ∨ t i = 1 / 2 ∨ t i = -1 / 2) ∧ ∀ u, ‖(χ i u : ℂ)‖ = ‖(u : x.K)‖ ^ t i := by
  have d2 : dm (cl ρ) = 2 := by rw [dm_class_eq_card g]; simp
  obtain ⟨L, hc, he⟩ := LocalHarmonicAnalysis.LinkedSegments.cs (φ := cl ρ) (by omega)
  have hs : M.bind str = L := h.supp.symm.trans (he.sq.supp_eq_of_subquotient_supercuspidal hc)
  obtain ⟨sum, pos⟩ := he.dim
  rw [d2] at sum
  match L, hc, he, hs, sum, pos with
  | [], _, _, _, sum, _ => simp at sum
  | [c], hc, he, _, sum, pos =>
    have e : cl ρ = c := (LocalHarmonicAnalysis.LinkedSegments.self_aux (pos c (by simp))).2 _ he.sq
    exact Or.inl (e ▸ hc c (by simp) : Cu (cl ρ)).sc
  | c₁ :: c₂ :: c₃ :: l, _, _, _, sum, pos =>
    have := pos c₁ (by simp)
    have := pos c₂ (by simp)
    have := pos c₃ (by simp)
    simp at sum
    omega
  | [c₁, c₂], hc, he, hs, sum, pos =>
    have p₁ := pos c₁ (by simp)
    have p₂ := pos c₂ (by simp)
    have d₁ : dm c₁ = 1 := by simp at sum; omega
    have d₂ : dm c₂ = 1 := by simp at sum; omega
    obtain ⟨χ₁, k₁, rfl⟩ := exists_charClass_of_dim_eq_one d₁
    obtain ⟨χ₂, k₂, rfl⟩ := exists_charClass_of_dim_eq_one d₂
    have cd : Multiset.card (M.bind str) ≤ 2 := by rw [hs]; simp
    obtain ⟨t₁, a₁, b₁⟩ := ex_str h.cu hM cd (hs ▸ by simp) d₁
    obtain ⟨t₂, a₂, b₂⟩ := ex_str h.cu hM cd (hs ▸ by simp) d₂
    rw [centralChar_charClass k₁] at b₁
    rw [centralChar_charClass k₂] at b₂
    refine Or.inr ⟨![χ₁, χ₂], ![t₁, t₂], sq_ps (fun i => ?_) g he.sq, fun i => ?_⟩
    · fin_cases i <;> assumption
    · fin_cases i
      · exact ⟨a₁, b₁⟩
      · exact ⟨a₂, b₂⟩
end GT.TwoCharacterPrincipalSeries
namespace GT
theorem dic : Dic := fun k _ π v ⟨_, h, hM⟩ => Or.imp id id (TwoCharacterPrincipalSeries.aux (x := WeilDeligneTheory.ptV k v) (BaseChangeAndInduction.CuspFormLocalComponents₂.loc_good π v) h hM)
end GT
end
end
section
open NumberField Filter Matrix
open scoped Classical TensorProduct
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace GT.TemperedRankTwoDichotomy
open AutomorphicRepresentationsGL hiding WBC IsCusp
open WeilDeligneTheory BaseChangeAndInduction AutomorphicTensorProduct
open AutomorphicComparison (Rp GLv ParabolicInducedSpace)
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm ClassSubquotientOfProduct ClassEmbedsInProduct Dat dm_class_eq_card)
open LocalHarmonicAnalysis.GeometricLemma (nx)
open GT.TwoCharacterPrincipalSeries (bl pr el ind_mem)
variable {x : Pt}
theorem emb_ps {χ : Fin 2 → Chr x} (k : ∀ i, Continuous (χ i)) {ρ : Rp (GLv (Fin 2) x.v)} (g : ρ.Good)
    (h : ClassEmbedsInProduct (cl ρ) [ch (χ 0), ch (χ 1)]) : AutomorphicRepresentationsGL.Lc.Emb (PS (χ 0) (χ 1)) ρ := by
  have d : Dat bl (pr χ) [ch (χ 0), ch (χ 1)] := by
    have gd : ∀ i, (pr χ i).Good := fun i => Lc.good_reidx _ (good_chr (k i))
    refine ⟨gd, ?_⟩
    have e : ∀ i, cl (pr χ i) = ch (χ i) := fun i => LocalHarmonicAnalysis.LinkedSegments.class_reindex _ (good_chr (k i))
    simp [List.ofFn_succ, e]
  obtain ⟨T, i, m, e⟩ := LocalHarmonicAnalysis.LinkedSegments.ClassEmbedsInProduct.any g d h
  let L : (GLv (Fin 2) x.v → ⨂[ℂ] i : Fin bl.r, (pr χ i).Y) ≃ₗ[ℂ] (GLv (Fin 2) x.v → ℂ) :=
    LinearEquiv.piCongrRight fun _ => el χ
  have s : (ParabolicInducedSpace bl (pr χ) 0).map L.toLinearMap ≤ PS (χ 0) (χ 1) :=
    (Submodule.map_span_le L.toLinearMap _ _).2 fun f hf => Submodule.subset_span (ind_mem χ hf)
  refine ⟨L.toLinearMap ∘ₗ T, L.injective.comp i, fun y => s ⟨_, m y, rfl⟩, fun g y => ?_⟩
  show L (T (ρ.π g y)) = _
  rw [e]; rfl
theorem sym_ex {ρ : Rp (GLv (Fin 2) x.v)} (g : ρ.Good) (d : IsDual ρ (AutomorphicRepresentationsGL.Ex.cj ρ)) {M} (s : IsUnlinkedSegmentProduct (cl ρ) M) {p} (m : p ∈ M) :
    ∃ q ∈ M, q.2 = p.2 ∧ nx q.1 = -nx p.1 := by
  refine ⟨_, hermitian_segments_symmetric two_pos g d s m, rfl, ?_⟩
  show nx (tw (nu x _) p.1) = _
  rw [← Complex.ofReal_neg, tw_re, LocalHarmonicAnalysis.GeometricLemma.nx_twc_eq_add (s.cu p m).pos]
  ring
theorem tempered_rank_two_dichotomy {ρ : Rp (GLv (Fin 2) x.v)} (g : ρ.Good) (d : IsDual ρ (AutomorphicRepresentationsGL.Ex.cj ρ)) {M} (s : IsUnlinkedSegmentProduct (cl ρ) M) :
    (∀ p ∈ M, Ex p.1 0) ∨ ∃ (χ : Fin 2 → Chr x) (t : ℝ), (∀ i, Continuous (χ i)) ∧ t < 0 ∧
      (∀ u, ‖(χ 0 u : ℂ)‖ = ‖(u : x.K)‖ ^ t) ∧ (∀ u, ‖(χ 1 u : ℂ)‖ = ‖(u : x.K)‖ ^ (-t)) ∧ AutomorphicRepresentationsGL.Lc.Emb (PS (χ 0) (χ 1)) ρ := by
  have cu := s.cu
  by_cases h : ∀ p ∈ M, nx p.1 = 0
  · left
    intro p m
    have := hasCentralExponent_of_cuspidal (cu p m)
    rwa [h p m] at this
  right
  push Not at h
  obtain ⟨p, pm, pl⟩ : ∃ p ∈ M, nx p.1 < 0 := by
    obtain ⟨p₀, m₀, n₀⟩ := h
    rcases lt_or_gt_of_ne n₀ with l | l
    · exact ⟨p₀, m₀, l⟩
    · obtain ⟨q, qm, -, e⟩ := sym_ex g d s m₀
      exact ⟨q, qm, by linarith⟩
  obtain ⟨q, qm, -, nq⟩ := sym_ex g d s pm
  have ne : q ≠ p := fun e => by rw [e] at nq; linarith
  have d2 : dm (cl ρ) = 2 := by rw [dm_class_eq_card g]; simp
  obtain ⟨L, hc, he⟩ := LocalHarmonicAnalysis.LinkedSegments.cs (φ := cl ρ) (by omega)
  have hs : M.bind str = L := s.supp.symm.trans (he.sq.supp_eq_of_subquotient_supercuspidal hc)
  obtain ⟨sum, pos⟩ := he.dim
  rw [d2] at sum
  obtain ⟨M₁, e₁⟩ := Multiset.exists_cons_of_mem pm
  have qm₁ : q ∈ M₁ := (Multiset.mem_cons.1 (e₁ ▸ qm)).resolve_left ne
  obtain ⟨M₂, e₂⟩ := Multiset.exists_cons_of_mem qm₁
  have eM : M = p ::ₘ q ::ₘ M₂ := by rw [e₁, e₂]
  have cs : ∀ r : Cl x × ℕ, Multiset.card (str r) = r.2 + 1 := fun r => by simp [str]
  have cl2 : Multiset.card (M.bind str) ≤ 2 := by
    have := List.length_le_sum_of_one_le (L.map dm) fun i hi => by
      obtain ⟨a, m, rfl⟩ := List.mem_map.1 hi
      exact pos a m
    rw [List.length_map] at this
    rw [hs, Multiset.coe_card]
    omega
  rw [eM, Multiset.cons_bind, Multiset.cons_bind, Multiset.card_add, Multiset.card_add, cs, cs] at cl2
  have p0 : p.2 = 0 := by omega
  have q0 : q.2 = 0 := by omega
  have m0 : M₂ = 0 := by
    refine Multiset.eq_zero_of_forall_notMem fun r hr => ?_
    have := Multiset.card_le_card (Multiset.le_bind (f := str) M₂ hr)
    rw [cs] at this
    omega
  obtain ⟨c₁, k₁⟩ := p
  obtain ⟨c₂, k₂⟩ := q
  obtain rfl : k₁ = 0 := p0
  obtain rfl : k₂ = 0 := q0
  subst m0
  have st : ∀ c : Cl x, str (c, 0) = {c} := fun c => by simp [str, tw_nu_zero]
  have pc₁ : Cu c₁ := cu _ pm
  have pc₂ : Cu c₂ := cu _ qm
  have hd : dm c₁ + dm c₂ = 2 := by
    have := congrArg (fun S => (Multiset.map dm S).sum) hs
    simp only [eM, Multiset.cons_bind, st] at this
    simpa [sum] using this
  have d₁ : dm c₁ = 1 := by have := pc₁.pos; have := pc₂.pos; omega
  have d₂ : dm c₂ = 1 := by have := pc₁.pos; have := pc₂.pos; omega
  obtain ⟨χ₁, f₁, rfl⟩ := exists_charClass_of_dim_eq_one d₁
  obtain ⟨χ₂, f₂, rfl⟩ := exists_charClass_of_dim_eq_one d₂
  have sl : IsUnlinkedSegmentProduct (cl ρ) (.ofList [(ch χ₁, 0), (ch χ₂, 0)]) := by
    rw [show (Multiset.ofList [(ch χ₁, 0), (ch χ₂, 0)]) = (ch χ₁, 0) ::ₘ (ch χ₂, 0) ::ₘ 0 from rfl, ← eM]
    exact s
  have l := sl.el.1
  simp only [List.map_cons, List.map_nil, segmentClass_zero pc₁, segmentClass_zero pc₂] at l
  have x₁ := hasCentralExponent_of_cuspidal pc₁
  have x₂ := hasCentralExponent_of_cuspidal pc₂
  refine ⟨![χ₁, χ₂], nx (ch χ₁), fun i => ?_, pl, fun u => ?_, fun u => ?_, emb_ps (fun i => ?_) g l⟩
  · fin_cases i <;> assumption
  · have := x₁ u
    rw [centralChar_charClass f₁, d₁] at this
    simpa using this
  · have := x₂ u
    simp only at nq
    rw [centralChar_charClass f₂, d₂, nq] at this
    simpa using this
  · fin_cases i <;> assumption
end GT.TemperedRankTwoDichotomy
end
end
