import Gln.Functoriality.SmallRank.PadicGroups.IwahoriSegments.ParahoricFixedVectors
import Gln.Functoriality.SmallRank.AutomorphicForms.TensorProduct.Defs
section
open NumberField Matrix Filter
open scoped TensorProduct
open AutomorphicComparison (Rp GLv ParabolicInducedSpace Quo mem_parabolicInducedSpace)
open SymplecticTransfer hiding IndS dualP
open LocalHarmonicAnalysis.Jac hiding act
open SymplecticTransfer.LB AutomorphicRepresentationsGL AutomorphicRepresentationsGL.Lc PiTensorProduct
open WeilDeligneTheory (Pt GoodPsi)
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm cl_eq dm_class_eq_card Dat ClassEmbedsInProduct)
open BaseChangeAndInduction (nu ch Chr)
open LocalCoefficients (chr)
open AutomorphicRepresentationsGL.ZelevinskyClassification (tr sy)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace AutomorphicTensorProduct.ParahoricSubgroups
variable {x : Pt} {n m k : ℕ} {ι ι' : Type} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι'] {μ ν : ι → ℤ}
theorem iwahori_fixed_iff_unramified_support {ρ : Rp (GLv (Fin n) x.v)} (hn : 0 < n) (g : ρ.Good) :
    Fixes ρ (ParahoricSubgroup₂ x.v (m0 n)) ↔ ∀ a ∈ supp (cl ρ), ∃ z, a = ch (nu x z) := by
  have d : dm (cl ρ) = n := (dm_class_eq_card g).trans (Fintype.card_fin n)
  obtain ⟨M, cu, el⟩ := LocalHarmonicAnalysis.LinkedSegments.cs (φ := cl ρ) (by omega)
  rw [el.sq.supp_eq_of_subquotient_supercuspidal cu]
  have D := el.dim
  refine ⟨fun f a ha => ?_, fun h => ?_⟩
  · obtain ⟨β, π, c⟩ := LocalHarmonicAnalysis.LinkedSegments.exists_dat D.2 (D.1.symm.trans d)
    obtain ⟨s, hs⟩ := mackey.1 (fix_emb (el.any g c) f)
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 (c.2 ▸ Multiset.mem_coe.1 ha)
    exact cusp_fix (cu _ (c.mem i)) (hs i)
  choose z hz using fun i : Fin M.length => h (M.get i) (Multiset.mem_coe.2 (List.get_mem _ _))
  obtain rfl : n = M.length := by
    rw [← d, D.1, List.map_congr_left (g := fun _ => 1) fun a ha => by
      obtain ⟨z, rfl⟩ := h a ha; exact BaseChangeAndInduction.dim_charClass (BaseChangeAndInduction.nu_cont z)]; simp
  have U : ∀ a, Unique ((borel M.length).B a) := fun a => ⟨⟨⟨a, rfl⟩⟩, fun b => Subtype.ext b.2⟩
  let π : ∀ i, Rp (GLv ((borel M.length).B i) x.v) := fun i => reidx (Equiv.ofUnique _ _) (chr x (nu x (z i)))
  have e : ∀ i, cl (π i) = ch (nu x (z i)) := fun i => LocalHarmonicAnalysis.ClassTwistDual.cl_rx' _ _
  obtain ⟨q, q0, hq⟩ := (emb_fr g).1 (el.any (π := π) g ⟨fun i => good_reidx _ (BaseChangeAndInduction.good_chr (BaseChangeAndInduction.nu_cont _)), by
    simp only [e, ← hz]; exact List.ofFn_get M⟩)
  obtain ⟨y, hy⟩ := DFunLike.ne_iff.1 q0
  obtain ⟨L, hL⟩ := Module.Projective.exists_dual_eq_one ℂ hy
  rw [← iwahori_eq_parahoricSubgroup]
  refine HasBorelExponent.fixes_iwahori_of_borelExponent (w := fun a => z a + 0 + rhoB _ a) g.1 ⟨L ∘ₗ q, fun k => by simpa [hL] using LinearMap.congr_fun k y,
    fun b ub y => ?_⟩
  obtain ⟨l, hl⟩ := (borel _).exists_hasLeviComponent (p := b) ub
  rw [LinearMap.comp_apply, hq l b y hl, act_borel_eq_prod_norm_cpow_smul_one e hl]; simp
theorem key {β : Blocks n} {π : ∀ i, Rp (GLv (β.B i) x.v)} {Δ} (q : IsSegmentQuotientFamily β π Δ) (f : Fixes (parabolicProduct β π) (ParahoricSubgroup₂ x.v (m0 n))) :
    (∀ i, ∃ z, cl (Δ i).σ = ch (nu x z)) ∧ (∀ i, Fintype.card (β.B i) = (Δ i).k + 1) ∧ ∀ κ : Fin n → ℤ,
      (Fixes (parabolicProduct β π) (ParahoricSubgroup₂ x.v κ) ↔ ∃ s : Fin n ≃ Fin n, ∀ i, Function.Injective fun a : β.B i => κ (s a.1)) := by
  obtain ⟨s, hs⟩ := mackey.1 f
  have a := fun i => segment_unramifiedChar_of_fixes_parahoric (q i) ((fixes_reindex_parahoricSubgroup_iff _).2 (hs i))
  have I : ∀ i (κ : β.B i → ℤ), Fixes (π i) (ParahoricSubgroup₂ x.v κ) → Function.Injective κ := fun i κ h =>
    (injective_of_segment_fixes_parahoric _ (q i) ((fixes_reindex_parahoricSubgroup_iff _).2 h)).of_comp_right (Equiv.surjective _)
  exact ⟨a, fun i => let ⟨_, e⟩ := a i; (seg_dim (q i) e).2, fun κ => mackey.trans (exists_congr fun s =>
    forall_congr' fun i => ⟨I i _, fun h => fix_any h (hs i)⟩)⟩
open Finset in
theorem comb {X A C : Type} [Fintype X] [Fintype A] [Fintype C] [DecidableEq A] [DecidableEq C] (b' : X → A) (b : X → C) :
    (∃ s : X ≃ X, ∀ a a', b' a = b' a' → b (s a) = b (s a') → a = a') ↔ ∃ M : A → Finset C,
      (∀ j, (M j).card = (univ.filter fun a => b' a = j).card) ∧
      ∀ i, (univ.filter fun j => i ∈ M j).card = (univ.filter fun a => b a = i).card := by
  constructor
  · rintro ⟨s, h⟩
    refine ⟨fun j => (univ.filter fun a => b' a = j).image (b ∘ s), fun j => card_image_of_injOn fun a ha a' ha' e =>
      h a a' (by simp at ha ha'; rw [ha, ha']) e, fun i => ?_⟩
    rw [← card_equiv s (s := univ.filter fun a => b (s a) = i) (by simp)]
    refine (card_bij (fun a _ => b' a) (fun a ha => ?_) (fun a ha a' ha' e => h a a' e ?_) fun j hj => ?_).symm
    · simp at ha ⊢; exact ⟨a, rfl, ha⟩
    · simp at ha ha'; rw [ha, ha']
    · simp at hj ⊢; obtain ⟨a, c, d⟩ := hj; exact ⟨a, d, c⟩
  rintro ⟨M, h1, h2⟩
  let Y := {p : A × C // p.2 ∈ M p.1}
  let u : X ≃ Y := Equiv.ofFiberEquiv (f := b') (g := fun p : Y => p.1.1) fun j => Fintype.equivOfCardEq (by
    rw [Fintype.card_subtype, ← h1, ← Fintype.card_coe]
    exact Fintype.card_congr ⟨fun c => ⟨⟨(j, c.1), c.2⟩, rfl⟩, fun p => ⟨p.1.1.2, by obtain ⟨⟨⟨a, c⟩, h⟩, rfl⟩ := p; exact h⟩, fun _ => rfl,
      by rintro ⟨⟨⟨a, c⟩, h⟩, rfl⟩; rfl⟩)
  let w : X ≃ Y := Equiv.ofFiberEquiv (f := b) (g := fun p : Y => p.1.2) fun i => Fintype.equivOfCardEq (by
    rw [Fintype.card_subtype, ← h2, ← Fintype.card_subtype]
    exact Fintype.card_congr ⟨fun c => ⟨⟨(c.1, i), c.2⟩, rfl⟩, fun p => ⟨p.1.1.1, by obtain ⟨⟨⟨a, c⟩, h⟩, rfl⟩ := p; exact h⟩, fun _ => rfl,
      by rintro ⟨⟨⟨a, c⟩, h⟩, rfl⟩; rfl⟩)
  have hu : ∀ a, (u a).1.1 = b' a := Equiv.ofFiberEquiv_map (g := fun p : Y => p.1.1) _
  have hw : ∀ a, (w a).1.2 = b a := Equiv.ofFiberEquiv_map (g := fun p : Y => p.1.2) _
  refine ⟨u.trans w.symm, fun a a' e e' => u.injective (Subtype.ext (Prod.ext (by rw [hu, hu, e]) ?_))⟩
  simpa [← hw] using e'
open Finset in
theorem sum_t {A A' : Type} [Fintype A] [Fintype A'] (l : A → ℕ) (l' : A' → ℕ) {N} (h : ∀ j, l j ≤ N) :
    ∑ i ∈ range N, (univ.filter fun j => i < l j).card * (univ.filter fun j => i < l' j).card =
      ∑ j, ∑ j', min (l j) (l' j') := by
  simp only [card_filter, sum_mul_sum]
  rw [sum_comm]; refine sum_congr rfl fun j _ => ?_
  rw [sum_comm]; refine sum_congr rfl fun j' _ => ?_
  simp only [mul_ite, mul_one, mul_zero, ← ite_and]
  rw [← card_filter, ← card_range (min _ _)]; congr 1; ext i; have := h j; simp; omega
theorem seg_chr' {σ : Rp (GLv (Fin m) x.v)} {Δ : Rp (GLv (Fin n) x.v)} {z} (h : IsSeg σ k Δ) (e : cl σ = ch (nu x z)) :
    IsSeg (chr x (nu x z)) k Δ := by
  have := LocalCoefficients.PrincipalSeriesSegments.fact_weilGroupTheorems
  obtain rfl := (seg_dim h e).1
  exact LocalCoefficients.PrincipalSeriesSegments.seg_to (LocalHarmonicAnalysis.LinkedSegments.iso_of_class_eq₂ h.1.2.1 (BaseChangeAndInduction.good_chr (BaseChangeAndInduction.nu_cont z)) e) h
open Polynomial in
theorem deg0 {β : Blocks n} {π : ∀ i, Rp (GLv (β.B i) x.v)} {Δ} {β' : Blocks m} {π' : ∀ i, Rp (GLv (β'.B i) x.v)} {Δ'}
    {ρ : Rp (GLv (Fin n) x.v)} {ρ' : Rp (GLv (Fin m) x.v)} (hn : 0 < n) (hm : 0 < m) (g : ρ.Good) (g' : ρ'.Good)
    (q : IsSegmentQuotientFamily β π Δ) (q' : IsSegmentQuotientFamily β' π' Δ') (i : AutomorphicRepresentationsGL.IsIsomorphicRep (parabolicProduct β π) ρ) (i' : AutomorphicRepresentationsGL.IsIsomorphicRep (parabolicProduct β' π') ρ')
    (f : Fixes ρ (ParahoricSubgroup₂ x.v (m0 n))) (f' : Fixes ρ' (ParahoricSubgroup₂ x.v (m0 m))) {ψ} (G : GoodPsi x ψ) {P} (h : LF ρ ρ' ψ P) :
    P.natDegree = ∑ i, ∑ j, min ((Δ i).k + 1) ((Δ' j).k + 1) := by
  have := LocalCoefficients.PrincipalSeriesSegments.fact_weilGroupTheorems
  choose z hz using (key q (fix_iso (sy i) f)).1
  choose z' hz' using (key q' (fix_iso (sy i') f')).1
  have a := LocalCoefficients.psIrr x n ρ β π _ _ (fun i => BaseChangeAndInduction.nu_cont (z i)) (fun i => seg_chr' (q i) (hz i)) g (sy i)
  have b := LocalCoefficients.psIrr x m ρ' β' π' _ _ (fun i => BaseChangeAndInduction.nu_cont (z' i)) (fun i => seg_chr' (q' i) (hz' i)) g' (sy i')
  have L := LocalCoefficients.PrincipalSeriesSegments.L_all G LocalCoefficients.tate11 hn hm (LocalCoefficients.PrincipalSeriesSegments.st_of a.1) (LocalCoefficients.PrincipalSeriesSegments.st_of b.1) (a.2 ψ G) (b.2 ψ G) h
  have q0 : (qv x.v : ℂ) ≠ 0 := by exact_mod_cast residueCard_ne_zero₄ x.v
  let c : Fin β.r → Fin β'.r → ℕ → ℂ := fun i j t => ((nu x (z i) * nu x (z' j)) (unif x.v) : ℂ) *
    (qv x.v : ℂ) ^ (-(((Δ i).k + (Δ' j).k - 2 * t : ℕ) : ℂ) / 2)
  have c0 : ∀ i j t, c i j t ≠ 0 := fun i j t => mul_ne_zero (Units.ne_zero _) fun e =>
    q0 ((Complex.cpow_eq_zero_iff _ _).1 e).1
  have d1 : ∀ i j t, (1 - C (c i j t) * X).natDegree = 1 := fun i j t => by
    have := c0 i j t
    compute_degree!
  have d0 : ∀ i j t, (1 - C (c i j t) * X) ≠ 0 := fun i j t e => by simpa [e] using d1 i j t
  have : P = ∏ i, ∏ j, ∏ t ∈ Finset.range (min (Δ i).k (Δ' j).k + 1), (1 - C (c i j t) * X) :=
    LocalHarmonicAnalysis.WhittakerTypeLFactors.poly_ext (v := x.v) fun s => by
      refine (L s).trans ?_
      simp only [AutomorphicRepresentationsGL.Ld.tenP_sum_left₂, SymmetricPowerDeduction.Loc.tensorParameter_sum, LocalCoefficients.PrincipalSeriesSegments.L_sum, eval_prod]
      rw [Finset.prod_comm]
      refine Finset.prod_congr rfl fun i _ => ?_
      refine Finset.prod_congr rfl fun j _ => ?_
      rw [LocalCoefficients.PrincipalSeriesSegments.tenP_spQ_clebschGordan (BaseChangeAndInduction.nu_cont _) (BaseChangeAndInduction.nu_cont _), LocalCoefficients.PrincipalSeriesSegments.L_sum]
      refine Finset.prod_congr rfl fun t _ => ?_
      rw [LocalCoefficients.PrincipalSeriesSegments.parameterLFactorInv_specialParameter ((BaseChangeAndInduction.nu_cont _).mul (BaseChangeAndInduction.nu_cont _)), LocalCoefficients.InverseTateLFactor, if_pos ((LocalCoefficients.PrincipalSeriesSegments.unramified_normCharacter_mul_iff _).2 fun u hu =>
        Units.ext (by rw [om_eq_norm_cpow, hu]; simp))]
      simp only [eval_sub, eval_one, eval_mul, eval_C, eval_X, c, LocalHarmonicAnalysis.MirabolicRankinSelberg.Xs, mul_assoc, ← Complex.cpow_add _ _ q0]
      congr 3; ring
  rw [this, natDegree_prod _ _ fun i _ => Finset.prod_ne_zero_iff.2 fun j _ => Finset.prod_ne_zero_iff.2 fun t _ => d0 i j t]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [natDegree_prod _ _ fun j _ => Finset.prod_ne_zero_iff.2 fun t _ => d0 i j t]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [natDegree_prod _ _ fun t _ => d0 i j t]
  simp [d1, Nat.succ_min_succ]
end AutomorphicTensorProduct.ParahoricSubgroups
end
end
section
open NumberField Matrix Filter
open scoped Classical
open AutomorphicComparison (Rp GLv)
open SymplecticTransfer (Blocks)
open AutomorphicRepresentationsGL WeilDeligneTheory CharactersWithLocalConditions
open AutomorphicRepresentationsGL.ZelevinskyClassification (sy)
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace AutomorphicTensorProduct
open ParahoricSubgroups
variable {k : Fld} [NumberField k] {v : Pl k} {n m r r' : ℕ}
theorem ParahoricSubgroups.par_eq (β : Blocks n) : Par v β = ParahoricSubgroup₂ v (AutomorphicRepresentationsGL.Red.mu β) := by
  rw [← Subgroup.closure_eq (ParahoricSubgroup₂ v _), Par]; congr 1; ext g; simp [mem_parahoricSubgroup₂, AutomorphicRepresentationsGL.Red.mu]
theorem ParahoricSubgroups.sz_eq (β : Blocks n) (i : Fin β.r) : sz β i = Fintype.card (β.B i) := by
  rw [Fintype.card_subtype, sz]; simp only [Fin.val_inj]
theorem iwc : IwahoriLevelIffUnramifiedSupport := fun k _ v n ρ hn g _ => by
  rw [iwahori_eq_parahoricSubgroup]; exact iwahori_fixed_iff_unramified_support (x := ptV k v) hn g
theorem iwahori_segment_product_holds : IwP := fun k _ v n r ρ l β _ _ ⟨β', π, Δ, e, q, _, i, hl⟩ f => by
  rw [iwahori_eq_parahoricSubgroup] at f
  obtain ⟨-, c, K⟩ := key (x := ptV k v) q (fix_iso (sy i) f)
  rw [par_eq, (⟨fix_iso (sy i), fix_iso i⟩ : Fixes ρ _ ↔ Fixes (parabolicProduct β' π) _)]
  refine (K _).trans <| Iff.trans (exists_congr fun s => ⟨fun h a a' e1 e2 => ?_, fun h i a a' e2 => ?_⟩)
    ((comb (fun a => e.symm (β'.blk a)) β.blk).trans (exists_congr fun M => and_congr (forall_congr' fun j => ?_)
      (forall_congr' fun i => ?_)))
  · exact congrArg Subtype.val (h (β'.blk a') (a₁ := ⟨a, e.symm.injective e1⟩) (a₂ := ⟨a', rfl⟩)
      (by simp [AutomorphicRepresentationsGL.Red.mu, e2]))
  · exact Subtype.ext (h _ _ (by simp only [a.2, a'.2]) (Fin.ext (by simpa [AutomorphicRepresentationsGL.Red.mu] using e2)))
  · rw [hl, ← c, Fintype.card_subtype]; simp only [Equiv.symm_apply_eq]
  · rw [sz_eq, Fintype.card_subtype]
theorem degL {ρ : Rp (GLv (Fin n) v)} {ρ' : Rp (GLv (Fin m) v)} {l : Fin r → ℕ} {l' : Fin r' → ℕ} (hn : 0 < n)
    (hm : 0 < m) (g : ρ.Good) (g' : ρ'.Good) : HasUnlinkedSegmentLengths ρ l → HasUnlinkedSegmentLengths ρ' l' → Fixes ρ (Iw v n) → Fixes ρ' (Iw v m) →
    Deg ρ ρ' (∑ i, ∑ j, min (l i) (l' j)) := fun ⟨β, π, Δ, e, q, _, i, hl⟩ ⟨β', π', Δ', e', q', _, i', hl'⟩ f f' P h => by
  rw [iwahori_eq_parahoricSubgroup] at f f'
  rw [deg0 (x := ptV k v) hn hm g g' q q' i i' f f' (WeilDeligneTheory.F.psi_good _) h, ← e.sum_comp]
  exact Finset.sum_congr rfl fun i _ => by rw [← e'.sum_comp]; simp only [hl, hl']
theorem exists_segments_of_generic {ρ : Rp (GLv (Fin n) v)} (hn : 0 < n) (g : ρ.Good) (w : Generic ρ (ψv v)) :
    ∃ r, ∃ l : Fin r → ℕ, HasUnlinkedSegmentLengths ρ l :=
  let ⟨β, π, Δ, q, u, i⟩ := LocalHarmonicAnalysis.LinkedSegments.genericEqUnlinkedSegmentProduct_of_unlinkedIrreducible LocalHarmonicAnalysis.zelevinsky_classification.2.2.2 (ptV k v) n ρ _ hn g (WeilDeligneTheory.F.psi_good _) w
  ⟨_, _, β, π, Δ, .refl _, q, u, i, fun _ => rfl⟩
theorem HasUnlinkedSegmentLengths.pos {ρ : Rp (GLv (Fin n) v)} {l : Fin r → ℕ} : HasUnlinkedSegmentLengths ρ l → ∀ j, 0 < l j :=
  fun ⟨_, _, _, _, _, _, _, h⟩ j => h j ▸ Nat.succ_pos _
theorem HasUnlinkedSegmentLengths.sum {ρ : Rp (GLv (Fin n) v)} {l : Fin r → ℕ} : HasUnlinkedSegmentLengths ρ l → Fixes ρ (Iw v n) → ∑ j, l j = n :=
  fun ⟨β, π, Δ, e, q, _, i, hl⟩ f => by
  rw [iwahori_eq_parahoricSubgroup] at f
  simp only [hl, ← (key (x := ptV k v) q (fix_iso (sy i) f)).2.1]
  exact (e.sum_comp fun i => Fintype.card (β.B i)).trans (LocalHarmonicAnalysis.BernsteinZelevinskyTheory.sum_card β)
open Finset in
theorem tr_blocks (l : Fin r → ℕ) (h : ∑ j, l j = n) :
    ∃ β : Blocks n, (∀ j, l j ≤ β.r) ∧ ∀ i, sz β i = (univ.filter fun j => i < l j).card := by
  have le : ∀ j, l j ≤ univ.sup l := fun j => le_sup (mem_univ j)
  obtain ⟨β, a, e, c⟩ := LocalHarmonicAnalysis.LinkedSegments.blocks_list (n := n) (List.range (univ.sup l))
    (fun i => (univ.filter fun j => i < l j).card) (fun i hi => by
      obtain ⟨j, -, hj⟩ := Finset.lt_sup_iff.1 (List.mem_range.1 hi)
      exact card_pos.2 ⟨j, by simpa using hj⟩) (by
      rw [← h, show ∀ (f : ℕ → ℕ) N, ((List.range N).map f).sum = ∑ i ∈ range N, f i from fun _ _ => rfl]
      simp only [card_filter]
      rw [sum_comm]; refine sum_congr rfl fun j _ => ?_
      rw [← card_filter]; refine Eq.trans ?_ (card_range (l j)); congr 1; ext i; have := le j
      rw [mem_filter, mem_range, mem_range]; omega)
  have R : β.r = univ.sup l := by simpa using congrArg List.length e
  refine ⟨β, fun j => R ▸ le j, fun i => ?_⟩
  by_cases hi : i < β.r
  · have : a ⟨i, hi⟩ = i := by
      have := List.getElem_of_eq e (i := i) (by simpa using hi)
      simpa using this
    rw [← this, ← c, this]; exact sz_eq β ⟨i, hi⟩
  · rw [sz, card_eq_zero.2 (filter_false_of_mem fun a _ => by have := (β.blk a).2; omega),
      card_eq_zero.2 (filter_false_of_mem fun j _ => by have := le j; omega)]
open Finset in
theorem exists_parahoric_fixed_of_iwahori_fixed {ρ : Rp (GLv (Fin n) v)} {l : Fin r → ℕ} (hn : 0 < n) (g : ρ.Good) (s : HasUnlinkedSegmentLengths ρ l) (f : Fixes ρ (Iw v n)) :
    ∃ β, Antitone (sz β) ∧ Fixes ρ (Par v β) ∧ ∀ i, sz β i = (univ.filter fun j => i < l j).card := by
  obtain ⟨β, a, b⟩ := tr_blocks l (s.sum f)
  refine ⟨β, fun i i' e => ?_, (iwahori_segment_product_holds k v n r ρ l β hn g s f).2 ⟨fun j => univ.filter fun i => (i : ℕ) < l j, fun j => ?_,
    fun i => by simp [b]⟩, b⟩
  · rw [b, b]; exact card_le_card fun j => by simp; omega
  · rw [Fin.card_filter_val_lt, min_eq_right (a j)]
theorem iwahori_segment_parahoric_holds : IwA := fun k _ v n m ρ ρ' hn hm g g' w w' f f' => by
  obtain ⟨r, l, s⟩ := exists_segments_of_generic hn g w
  obtain ⟨r', l', s'⟩ := exists_segments_of_generic hm g' w'
  obtain ⟨β, a, b, c⟩ := exists_parahoric_fixed_of_iwahori_fixed hn g s f
  obtain ⟨β', a', b', c'⟩ := exists_parahoric_fixed_of_iwahori_fixed hm g' s' f'
  refine ⟨β, β', a, a', b, b', ?_⟩
  simp only [c, c']
  rw [sum_t l l' fun j => s.sum f ▸ Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)]
  exact degL hn hm g g' s s' f f'
theorem padic_group_auxiliary_property : IwB := fun k _ v n d e ρ β hn g w H f D => by
  have := LocalCoefficients.PrincipalSeriesSegments.fact_weilGroupTheorems
  have G := WeilDeligneTheory.F.psi_good (ptV k v)
  have fI : Fixes ρ (Iw v n) := by
    rw [par_eq] at f; rw [iwahori_eq_parahoricSubgroup]; exact fix_any m0_inj f
  have g' := BaseChangeAndInduction.good_chr (x := ptV k v) (χ := 1) continuous_one
  have w' : Generic (LocalCoefficients.chr (ptV k v) 1) (ψv v) := LocalCoefficients.PrincipalSeriesSegments.gen_seg G (LocalCoefficients.PrincipalSeriesSegments.seg_chr continuous_one Lc.RIso.refl)
  obtain ⟨r, l, s⟩ := exists_segments_of_generic hn g w
  obtain ⟨r', l', s'⟩ := exists_segments_of_generic (v := v) one_pos g' w'
  have f' : Fixes (LocalCoefficients.chr (ptV k v) 1) (Iw v 1) := ⟨(1 : ℂ), one_ne_zero (α := ℂ), fun j _ => by
    rw [LocalCoefficients.PrincipalSeriesSegments.chr_pi]; simp⟩
  obtain ⟨P, Pd, ε, h⟩ := LocalHarmonicAnalysis.rankinSelbergLocalFactors_holds (ptV k v) n 1 ρ _ _ hn one_pos g g' G w w'
  have h : LF ρ (LocalCoefficients.chr (ptV k v) 1) (ψv v) P := h.imp (fun a => ⟨a.1, a.2.1⟩)
    (Or.imp (fun a => ⟨a.1, a.2.1⟩) fun ⟨a, b⟩ => ⟨a, b.1⟩)
  rw [← D P h, degL hn one_pos g g' s s' fI f' P h]
  obtain ⟨M, -, hM⟩ := (iwahori_segment_product_holds k v n r ρ l β hn g s fI).1 f
  have j0 : Fin r' := ⟨0, Nat.pos_of_ne_zero (by rintro rfl; simpa using s'.sum f')⟩
  calc d = _ := H.1.symm.trans (hM ⟨0, (β.blk ⟨0, hn⟩).pos⟩).symm
    _ ≤ ∑ _i : Fin r, 1 := (Finset.card_filter_le _ _).trans (by simp)
    _ ≤ _ := Finset.sum_le_sum fun i _ => (le_min (s.pos i) (s'.pos j0)).trans
      (Finset.single_le_sum (f := fun j => min (l i) (l' j)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j0))
end AutomorphicTensorProduct
end
end
