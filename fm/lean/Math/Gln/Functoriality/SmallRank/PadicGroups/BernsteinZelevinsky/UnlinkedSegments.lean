import Gln.Functoriality.SmallRank.PadicGroups.BernsteinZelevinsky.GenericEmbedding
import Gln.Functoriality.SmallRank.AutomorphicForms.GeneralLinearGroups.ZelevinskyTheorems
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
open scoped TensorProduct Pointwise NNReal
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace LocalHarmonicAnalysis.BernsteinZelevinskyTheory
open AutomorphicComparison (Rp GLv ParabolicInducedSpace Quo mem_parabolicInducedSpace)
open SymplecticTransfer hiding IndS dualP
open SymplecticTransfer.GeometricLemmaDoubleCoset SymplecticTransfer.G1 AdelicSymplecticBasics WhittakerFunctionals AutomorphicRepresentationsGL.Red LB PiTensorProduct
open AutomorphicRepresentationsGL.Lc hiding rec_iso rec_reidx rec_tw rec_triv emb_sc exists_isCuspidalSupport_sum_of_subquotient std cs_seg cs_uniq cs_sup supp rec_nu
open LocalHarmonicAnalysis.Jac hiding act AA
open SymmetricPowerDeduction.Loc
open WeilDeligneTheory hiding shift
open AutomorphicRepresentationsGL (RecFun rec' WeilGroupTheorems LocalLanglandsGL reidx SCusp IsDual rhoB)
variable {x : Pt} {n : ℕ} {ι ι' : Type} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι'] {r : RecFun x}
open AutomorphicRepresentationsGL (IsSeg reindexToFin parabolicProduct)
open AutomorphicRepresentationsGL.Lt (SegmentPoints SegmentPrecedes₃ add_mem_segmentPoints_iff segmentPoints_linked_of_precedes of_start prec_iff good_fin)
open AutomorphicRepresentationsGL.CM (good_iso)
variable {m : ℕ} {β : Blocks n} {π π' : ∀ i, Rp (GLv (β.B i) x.v)}
theorem ex_quo {z} (g : ∀ i, (π i).Good) : ∃ ρ, Rp.Good ρ ∧ Quo (ParabolicInducedSpace β π z) ρ := by
  have g' := fun i => good_tw (g i) (z i)
  have := Submodule.nontrivial_iff_ne_bot.2 (ind_ne (z := 0) g')
  obtain ⟨ρ, a, T, b, c, -⟩ := exists_quo g' (I := ⊥) (fun _ _ h => by simp_all) bot_ne_top
  exact ⟨ρ, a, induced_twist_zero_eq π z ▸ quo_of _ b c⟩
theorem irr_fn : AutomorphicRepresentationsGL.IrrFn (ParabolicInducedSpace β π 0) ↔ Irred (BlockInducedRepresentation π) := ⟨fun h => rep_irr _ h.1 h.2, fun i =>
  ⟨Submodule.nontrivial_iff_ne_bot.1 i.1, fun I l hI => (i.2 (I.comap (Submodule.subtype _)) fun g f hf => hI g f.1 hf).imp
    (fun e => eq_bot_iff.2 fun f hf => congrArg Subtype.val (show (⟨f, l hf⟩ : ParabolicInducedSpace β π 0) = 0 from e.le hf))
    fun e => l.antisymm fun f hf => e.ge (Submodule.mem_top (x := ⟨f, hf⟩))⟩⟩
theorem irr_dual (g : ∀ i, (π i).Good) (g' : ∀ i, (π' i).Good) (d : ∀ i, IsDual (π i) (π' i)) (h : Irred (BlockInducedRepresentation π)) : Irred (BlockInducedRepresentation π') := by
  obtain ⟨B, inv, nd, nd'⟩ := ind_pair g g' d
  refine ⟨Submodule.nontrivial_iff_ne_bot.2 (ind_ne g'), fun C hC => ?_⟩
  let A : Submodule ℂ (ParabolicInducedSpace β π 0) := ⨅ c : C, LinearMap.ker (B.flip c.1)
  have mA : ∀ y, y ∈ A ↔ ∀ c ∈ C, B y c = 0 := by simp [A]
  refine ((h.2 A fun k y hy => (mA _).2 fun c hc => by
    rw [← pi_inv' (π := BlockInducedRepresentation π') k c, inv, (mA _).1 hy _ (hC _ c hc)]).imp (fun z => ?_) fun z => ?_).symm
  · exact perf (B := B.flip) LocalHarmonicAnalysis.GelfandKazhdan.small_GL smooth_induced_rep (admissible_IX_of_good g) (fun k y y' => inv k y' y) nd' hC fun y hy => z.le ((mA y).2 hy)
  · exact eq_bot_iff.2 fun c hc => nd' c (LinearMap.ext fun y => (mA y).1 (z.ge trivial) c hc)
variable (W : WeilGroupTheorems) (P : Rc x r)
section
variable {ψ : AddChar x.K Circle} (G : GoodPsi x ψ)
include W P G
def AllEmbeddedGeneric (r : RecFun x) (ψ : AddChar x.K Circle) (l : List (Sg x)) : Prop := ∀ φ, EmbedsInInducedParameters r φ (l.map s1) → IsGenericParameter r ψ φ
theorem AllEmbeddedGeneric.base {A B : List (Sg x)} {c d} (h : AllEmbeddedGeneric r ψ (A ++ c :: d :: B)) : ¬ BernsteinZelevinskyTheory.SegmentPrecedes c d := fun k => by
  have l2 := langlands_embedsInInduced_of_pairwise_not_precedes W P (l := [c, d]) (List.pairwise_pair.2 fun k' => (prec_lt k).not_gt (prec_lt k'))
  obtain ⟨φ, e⟩ := exists_embedsInInduced P (L := A.map s1 ++ ml [c, d] :: B.map s1) (List.forall_mem_append.2 ⟨dims W A,
    List.forall_mem_cons.2 ⟨by rw [(l2.dim P).1]; have := dim_segmentParameter_pos W c; simp only [List.map_cons, List.sum_cons]; omega, dims W B⟩⟩)
  exact (GP_iff_unlinked W P G).1 (e.sq.gp P G (h φ (by simpa using e.ins P l2)) (ml [c, d]) (by simp)) c (by simp) d (by simp) k
theorem AllEmbeddedGeneric.swap {A B : List (Sg x)} {c d} (h1 : ¬ BernsteinZelevinskyTheory.SegmentPrecedes c d) (h2 : ¬ BernsteinZelevinskyTheory.SegmentPrecedes d c) (h : AllEmbeddedGeneric r ψ (A ++ c :: d :: B)) :
    AllEmbeddedGeneric r ψ (A ++ d :: c :: B) := fun φ e => by
  obtain ⟨α, a, b⟩ := EmbedsInInducedParameters.grp P (φ := φ) (A := A.map s1) (B := B.map s1) (M := [d, c].map s1) (by simpa using e) (by simp)
  have u : Unlinked (ml [d, c]) := fun p hp q hq => by
    simp only [Multiset.mem_coe, List.mem_cons, List.not_mem_nil, or_false] at hp hq
    rcases hp with rfl | rfl <;> rcases hq with rfl | rfl
    exacts [fun k => (prec_lt k).false, h2, h1, fun k => (prec_lt k).false]
  obtain rfl := a.eq W P G u ((GP_iff_unlinked W P G).2 u)
  have k : EmbedsInInducedParameters r (ml [d, c]) [s1 c, s1 d] := (show ml [c, d] = ml [d, c] from Multiset.cons_swap _ _ 0) ▸
    langlands_embedsInInduced_of_pairwise_not_precedes W P (List.pairwise_pair.2 h2)
  exact h φ (by simpa using b.ins P k)
theorem AllEmbeddedGeneric.far {B : List (Sg x)} {c d} (u : List (Sg x)) : ∀ A, AllEmbeddedGeneric r ψ (A ++ c :: (u ++ d :: B)) →
    AllEmbeddedGeneric r ψ ((A ++ c :: (u ++ d :: B)).map dl1) → ¬ BernsteinZelevinskyTheory.SegmentPrecedes c d ∧ ¬ BernsteinZelevinskyTheory.SegmentPrecedes d c := by
  have b : ∀ {A B c d}, AllEmbeddedGeneric r ψ (A ++ c :: d :: B) → AllEmbeddedGeneric r ψ ((A ++ c :: d :: B).map dl1) → ¬ BernsteinZelevinskyTheory.SegmentPrecedes c d ∧ ¬ BernsteinZelevinskyTheory.SegmentPrecedes d c :=
    fun {A B c d} h h' => ⟨h.base W P G, fun k => AllEmbeddedGeneric.base W P G (A := A.map dl1) (B := B.map dl1) (by simpa using h')
      (segmentPrecedes_of_segmentDual W (by rwa [segmentDual_segmentDual W, segmentDual_segmentDual W]))⟩
  induction u with
  | nil => exact fun _ => b
  | cons e u ih =>
    intro A h h'
    obtain ⟨k1, k2⟩ := b h h'
    refine ih (A ++ [e]) (by simpa using h.swap W P G k1 k2) ?_
    simpa using AllEmbeddedGeneric.swap W P G (A := A.map dl1) (B := (u ++ d :: B).map dl1) (fun k => k2 (segmentPrecedes_of_segmentDual W k)) (fun k => k1 (segmentPrecedes_of_segmentDual W k))
      (by simpa using h')
theorem Dat.ag {l : List (Sg x)} (d : Dat r β π (l.map s1)) (i : Irred (BlockInducedRepresentation π)) : AllEmbeddedGeneric r ψ l := by
  rintro _ e
  obtain ⟨m, ρ, β', π', g, rfl, d', -⟩ := id e
  obtain rfl : m = n := (d'.sum P).symm.trans (d.sum P)
  have gi : (parabolicProduct β π).Good := ⟨smooth_induced_rep, i⟩
  rw [← P.reciprocity_eq_of_iso gi (sq_iso gi g ((sq_iff _).1 (e.any P g d).subquotient_of_embedding))]
  exact (generic_iff_isGenericParameter P gi).1 (d.gn P G (List.forall_mem_map.2 fun c _ => isGenericParameter_segment W P G c))
theorem prod_seg {a : Fin β.r → Sg x} (h : ∀ i, (π i).Good ∧ r _ (π i) = {a i}) :
    (AutomorphicRepresentationsGL.IrrFn (ParabolicInducedSpace β π 0) ↔ Unlinked (l := locOf x) (∑ i, {a i})) ∧ IsGenericRepresentation ψ (BlockInducedRepresentation π) ∧ W1 ψ (BlockInducedRepresentation π) := by
  have d : Dat r β π ((List.ofFn a).map s1) := ⟨fun i => (h i).1, by simp only [(h _).2, List.map_ofFn]; rfl⟩
  refine ⟨?_, d.gn P G (List.forall_mem_map.2 fun c _ => isGenericParameter_segment W P G c), d.w1 W P G⟩
  rw [show ∑ i, ({a i} : Par x) = ml (List.ofFn a) from (AutomorphicComparison.sum_sing a).trans (Fin.univ_val_map a), irr_fn]
  refine ⟨fun i => ?_, fun u => d.irr W P G u ((GP_iff_unlinked W P G).2 u)⟩
  choose π' g' d' using fun i => exists_dual (d.1 i)
  have h1 := d.ag W P G i
  have h2 := Dat.ag W P G (l := (List.ofFn a).map dl1) (π := π') ⟨g', by
    simp only [P.dual _ _ _ (d.1 _) (g' _) (d' _), (h _).2, List.map_ofFn]; rfl⟩ (irr_dual d.1 g' d' i)
  generalize List.ofFn a = l at h1 h2
  have : l.Pairwise fun c d => ¬ BernsteinZelevinskyTheory.SegmentPrecedes c d ∧ ¬ BernsteinZelevinskyTheory.SegmentPrecedes d c := List.pairwise_iff_forall_sublist.2 fun {c d} s => by
    obtain ⟨A, t, rfl, hc, s'⟩ := List.cons_sublist_iff.1 s
    obtain ⟨A, u, rfl⟩ := List.append_of_mem hc
    obtain ⟨w, B, rfl⟩ := List.append_of_mem (List.singleton_sublist.1 s')
    exact AllEmbeddedGeneric.far W P G (u ++ w) A (by simpa using h1) (by simpa using h2)
  exact fun c hc d hd => List.Pairwise.forall_of_forall_of_flip (R := fun c d => ¬ BernsteinZelevinskyTheory.SegmentPrecedes c d)
    (fun c _ k => (prec_lt k).false) (this.imp And.left) (this.imp And.right) hc hd
end
include P
theorem seg_rec {σ : Rp (GLv (Fin m) x.v)} {k} {Δ : Rp (GLv (Fin n) x.v)} {a t} (h : IsSeg σ k Δ)
    (e : r _ σ = {((a, 0), t)}) : r _ Δ = {((a, k), t)} := by
  obtain ⟨s, g, β, π, d, f, q⟩ := h
  obtain ⟨b, -⟩ := β.surj ⟨0, by omega⟩
  rw [P.seg n β π a t Δ b.pos (fun i => by
    obtain ⟨f, hf⟩ := f i; rw [hf]; exact ⟨good_reidx _ s.2.1, (P.rx _ s.2.1).trans e⟩) g q, d]; rfl
theorem sc_rec (Δ : AutomorphicRepresentationsGL.Sg x.v) : ∃ a t, r _ Δ.σ = {((a, 0), t)} :=
  (P.sc _ _ ⟨⟨0, Δ.sc.1⟩⟩ Δ.sc.2.1).1 Δ.sc.2.2
include W
theorem ex_sg' (a t k) : ∃ Δ : AutomorphicRepresentationsGL.Sg x.v, Δ.k = k ∧ Δ.m = (locOf x).dim (a, 0) ∧ r _ Δ.σ = {((a, 0), t)} := by
  obtain ⟨σ, g, e⟩ := P.surj (Fin ((locOf x).dim (a, 0))) {((a, 0), t)} (by simp [parameterDim])
  have := (W.laws x).dim_pos (a, 0)
  exact ⟨⟨_, σ, k, this, g, (P.sc _ σ ⟨⟨0, this⟩⟩ g).2 ⟨a, t, e⟩⟩, rfl, rfl, e⟩
theorem seg_ex {ρ : Rp (GLv ι x.v)} (g : ρ.Good) {a : IrrF x × ℝ} (e : r _ ρ = {a}) :
    ∃ Δ : AutomorphicRepresentationsGL.Sg x.v, IsSeg Δ.σ Δ.k (reindexToFin ρ) ∧ Δ.k = a.1.2 ∧ r _ Δ.σ = {((a.1.1, 0), a.2)} := by
  obtain ⟨⟨a, k⟩, t⟩ := a
  obtain ⟨β, u, e1, c, -⟩ := AutomorphicComparison.exists_blocks (n := Fintype.card ι) (Multiset.replicate (k + 1) ())
    (fun _ => (locOf x).dim (a, 0)) (fun _ => 0) (fun _ _ => (W.laws x).dim_pos _) (by
      rw [← P.dim _ ρ g, e]; simp [parameterDim, locOf, mul_comm]; ring)
  have hr : β.r = k + 1 := by simpa using (congrArg Multiset.card e1).symm
  obtain ⟨Δ, rfl, d, h⟩ := ex_sg' W P a t k
  let f := fun i => Fintype.equivFinOfCardEq ((c i).trans d.symm)
  obtain ⟨τ, gτ, q⟩ := ex_quo (π := fun i => reidx (f i) Δ.σ) (z := fun i => -rhoB β.r i)
    fun i => good_reidx _ Δ.sc.2.1
  have k1 : ∀ τ, Rp.Good τ → Quo _ τ → IsSeg Δ.σ Δ.k τ := fun τ g q => ⟨Δ.sc, g, β, _, hr, fun i => ⟨f i, rfl⟩, q⟩
  have g' := good_reidx (Fintype.equivFin ι).symm g
  exact ⟨Δ, k1 _ g' (quo_iso q (P.inj _ _ _ gτ g' ((seg_rec P (k1 _ gτ q) h).trans
    ((P.rx _ g).trans e).symm))), rfl, h⟩
theorem mem_iff {Δ : AutomorphicRepresentationsGL.Sg x.v} {a t} (e : r _ Δ.σ = {((a, 0), t)}) {d} {τ : Rp (GLv (Fin d) x.v)} :
    Δ.Mem d τ ↔ τ.Good ∧ ∃ p ∈ SegmentPoints a (t - Δ.k / 2) Δ.k, r _ τ = {((p.1, 0), p.2)} := by
  have g := fun z => good_tw Δ.sc.2.1 z
  have k : ∀ i : ℕ, r _ (Δ.σ.tw (i - Δ.k / 2)) = {((a, 0), t - Δ.k / 2 + i)} := fun i => by
    rw [show (i - Δ.k / 2 : ℂ) = ((i - Δ.k / 2 : ℝ) : ℂ) by simp, tw_eq_singleton_add_of_good W P Δ.sc.2.1 e]
    congr 2; ring
  constructor
  · rintro ⟨f, i, hi, h⟩
    exact ⟨good_iso (AutomorphicRepresentationsGL.Lc.RIso.symm h) (good_reidx f (g _)), _, ⟨i, hi, rfl⟩,
      (P.reciprocity_eq_of_iso (good_reidx f (g _)) h).symm.trans ((P.rx f (g _)).trans (k i))⟩
  · rintro ⟨h, _, ⟨i, hi, rfl⟩, r⟩
    let f := Fintype.equivOfCardEq ((P.dim _ _ h).symm.trans
      ((congrArg parameterDim (r.trans (k i).symm)).trans (P.dim _ _ (g _))))
    exact ⟨f, i, hi, P.inj _ _ _ (good_reidx f (g _)) h ((P.rx f (g _)).trans ((k i).trans r.symm))⟩
theorem sub_iff {Δ Δ' Δ'' : AutomorphicRepresentationsGL.Sg x.v} {a t a' t' a'' t''} (e : r _ Δ.σ = {((a, 0), t)})
    (e' : r _ Δ'.σ = {((a', 0), t')}) (e'' : r _ Δ''.σ = {((a'', 0), t'')}) :
    (∀ d τ, Δ''.Mem d τ → Δ.Mem d τ ∨ Δ'.Mem d τ) ↔
      SegmentPoints a'' (t'' - Δ''.k / 2) Δ''.k ⊆ SegmentPoints a (t - Δ.k / 2) Δ.k ∪ SegmentPoints a' (t' - Δ'.k / 2) Δ'.k := by
  simp only [mem_iff W P e, mem_iff W P e', mem_iff W P e'']
  refine ⟨fun h p hp => ?_, fun h d τ ⟨g, p, hp, r⟩ => (h hp).imp (⟨g, p, ·, r⟩) (⟨g, p, ·, r⟩)⟩
  obtain ⟨D, -, -, r1⟩ := ex_sg' W P p.1 p.2 0
  have k : ∀ q : BoundedIrreducibleWeilCharacter x.k x.P × ℝ, r _ D.σ = {((q.1, 0), q.2)} → q = p := fun q h => by
    have := Multiset.singleton_inj.1 (h.symm.trans r1)
    simp only [Prod.mk.injEq, and_true] at this
    exact Prod.ext this.1 this.2
  exact (h _ _ ⟨D.sc.2.1, p, hp, r1⟩).imp (fun ⟨_, q, hq, s⟩ => k q s ▸ hq) fun ⟨_, q, hq, s⟩ => k q s ▸ hq
theorem linked_iff {Δ Δ' : AutomorphicRepresentationsGL.Sg x.v} {a b : IrrF x × ℝ} (k : Δ.k = a.1.2 ∧ r _ Δ.σ = {((a.1.1, 0), a.2)})
    (k' : Δ'.k = b.1.2 ∧ r _ Δ'.σ = {((b.1.1, 0), b.2)}) :
    Δ.Linked Δ' ↔ ZelevinskySegmentPrecedes (l := locOf x) a b ∨ ZelevinskySegmentPrecedes (l := locOf x) b a := by
  have s : ∀ {D D' : AutomorphicRepresentationsGL.Sg x.v} {a t a' t'}, r _ D.σ = {((a, 0), t)} → r _ D'.σ = {((a', 0), t')} →
      (D.Sub D' ↔ SegmentPoints a (t - D.k / 2) D.k ⊆ SegmentPoints a' (t' - D'.k / 2) D'.k) := fun e e' => by
    simpa [AutomorphicRepresentationsGL.Sg.Sub] using sub_iff W P e' e' e
  have u : ∀ {D : AutomorphicRepresentationsGL.Sg x.v} {c t}, r _ D.σ = {((c, 0), t)} → ((∀ d τ, D.Mem d τ ↔ Δ.Mem d τ ∨ Δ'.Mem d τ) ↔
      SegmentPoints c (t - D.k / 2) D.k = SegmentPoints a.1.1 (a.2 - Δ.k / 2) Δ.k ∪ SegmentPoints b.1.1 (b.2 - Δ'.k / 2) Δ'.k) := fun e => by
    rw [Set.Subset.antisymm_iff, Set.union_subset_iff, ← sub_iff W P k.2 k'.2 e, ← s k.2 e, ← s k'.2 e]
    exact ⟨fun h => ⟨fun d τ => (h d τ).1, fun d τ m => (h d τ).2 (.inl m), fun d τ m => (h d τ).2 (.inr m)⟩,
      fun h d τ => ⟨h.1 d τ, fun m => m.elim (h.2.1 d τ) (h.2.2 d τ)⟩⟩
  have v : ∀ c t l, SegmentPoints c t l = SegmentPoints a.1.1 (a.2 - Δ.k / 2) Δ.k ∪ SegmentPoints b.1.1 (b.2 - Δ'.k / 2) Δ'.k →
      ∃ D : AutomorphicRepresentationsGL.Sg x.v, ∀ d τ, D.Mem d τ ↔ Δ.Mem d τ ∨ Δ'.Mem d τ := fun c t l h => by
    obtain ⟨D, rfl, -, r⟩ := ex_sg' W P c (t + l / 2) l
    exact ⟨D, (u r).2 (by simpa using h)⟩
  rw [AutomorphicRepresentationsGL.Sg.Linked, s k.2 k'.2, s k'.2 k.2, prec_iff, prec_iff, ← k.1, ← k'.1]
  constructor
  · rintro ⟨h1, h2, D, h⟩
    obtain ⟨c, t, r⟩ := sc_rec P D
    have h := (u r).1 h
    exact (h.le (add_mem_segmentPoints_iff.2 (Nat.zero_le _))).imp (of_start h1 h2 h) (of_start h2 h1 (h.trans (Set.union_comm _ _)))
  · rintro (h | h) <;> obtain ⟨h1, h2, l, h3⟩ := segmentPoints_linked_of_precedes h
    exacts [⟨h1, h2, v _ _ _ h3⟩, ⟨h2, h1, v _ _ _ (h3.trans (Set.union_comm _ _))⟩]
theorem forall_not_linked_iff_unlinked {N} {Δ : Fin N → AutomorphicRepresentationsGL.Sg x.v} {a : Fin N → IrrF x × ℝ}
    (k : ∀ i, (Δ i).k = (a i).1.2 ∧ r _ (Δ i).σ = {(((a i).1.1, 0), (a i).2)}) :
    (∀ i j, ¬ (Δ i).Linked (Δ j)) ↔ Unlinked (l := locOf x) (∑ i, {a i}) := by
  simp only [linked_iff W P (k _) (k _), Unlinked, AutomorphicComparison.sum_sing, Multiset.forall_mem_map_iff, Finset.mem_val,
    Finset.mem_univ, true_imp_iff, not_or]
  exact ⟨fun h i j => (h i j).1, fun h i j => ⟨h i j, h j i⟩⟩
end LocalHarmonicAnalysis.BernsteinZelevinskyTheory
