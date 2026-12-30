import Gln.GaussianModel.FiniteCovers.Square.PlaneExistence
import Gln.GaussianModel.FiniteCovers.Square.Construction.QuotientCurve
import Gln.GaussianModel.FiniteCovers.Square.Construction.PackingUniqueness

noncomputable section
namespace FiniteCoverTheory
open GaussianFoundations GaussianFoundations.Rules GaussianFoundations.Motives GaussianFoundations.Motives.GaloisCurveConstruction Lin.Sub

variable {L : Lin} [World L] [Sheaves L] [Places L] {Z₀ Z Z' : Flow}

theorem Square.isProfile_comp (f : Onto Z Z') {φ} (p : IsProfile φ) : IsProfile (φ ∘ f) :=
  ⟨fun _ => p.nonneg _, f.measurePreserving.integrable_comp_of_integrable p.integrable,
    .intro (Z.isCompact_preimage_pos (p.compact.image Z'.continuous_pos)) fun z n =>
      image_eq_zero_of_notMem_tsupport (f := φ) fun m => n ⟨_, m, f.pos_hom z⟩⟩

namespace Plane

structure Covers (P : Plane L Z) (P' : Plane L Z') (f : Onto Z Z') : Prop where
  good : P.good ⊆ P'.good
  cls (p) : P'.cls p = f (P.cls p)
  ι (u) : P'.ι u = f (P.ι u)
  D : P'.D = P.D
  const : P'.c.C = P.c.C
  rat : P'.Rat ≤ P.Rat
  tr {κ : Type} [Finite κ] {X : L.Sub κ} (u) : P'.Rat X → P'.c.tr (f u) X = P.c.tr u X
  sites : P'.c.σ.sites = P.c.σ.sites
  T : P'.c.σ.T = P.c.σ.T
  K {φ} : IsProfile φ → ∀ k, P'.c.K k φ = P.c.K k (φ ∘ f)

variable {P : Plane L Z} {P' : Plane L Z'} {f : Onto Z Z'} (h : P.Covers P' f) {W : Set Site} (count : W.Countable)
include h count

theorem Covers.exists_aut (a : Frame P.c) (b : Frame P'.c) (e : a.k = b.k) (d : Disjoint W a.S) (d' : Disjoint W b.S) :
    ∃ τ : Aut L, P.Const (Aut.graph τ) ∧ (∀ φ, IsProfile φ → τ • a.K (φ ∘ f) = b.K φ) ∧ ∀ X : L.Sub Unit, On W X → τ • X = X := by
  obtain ⟨k, Φ, S, p, const, c, o, dis⟩ := b
  obtain rfl : a.k = k := e
  obtain ⟨τ, m, e⟩ := Square.Build.exists_aut (C := P.Const) (fun _ _ _ => P.c.C.neutral) P.c.C.ample.1 a.packing p a.const
    (show P.c.C Φ from h.const ▸ const) (count.union P.c.σ.countable)
  refine ⟨τ, m, fun φ q => ?_, fun X x => ?_⟩
  · refine (e _ (On.inr (P.c.on_K ..)) (a.indep (a.off (P.c.on_K ..))) ⟨_, P.c.on_K .., On.compl o (h.sites ▸ dis.symm)⟩).trans ?_
    rw [← h.K q]; rfl
  have i : Indep X a.Φ := ⟨_, x, On.compl a.on d⟩
  have j : Indep X Φ := ⟨_, x, On.compl o d'⟩
  have := e (X.pow _) (Class.pow _ (On.inl x)) (by indep) (by indep)
  simpa [a.packing.packs.pack_pow i.symm, p.packs.pack_pow j.symm] using this

theorem Covers.exists_emb (off : Disjoint W P'.sites) : ∃ π : Equiv.Perm Site, Disjoint (π '' W) P.sites ∧ ∀ w > 0, ∃ e : Emb L L,
    (∀ X : L.Sub Unit, Bdl X → Bdl (e X) ∧ ht (e X) = ht X) ∧ (∀ φ, IsProfile φ → e (P.K w (φ ∘ f)) = P'.K w φ) ∧
      ∀ X : L.Sub Unit, On W X → e (perm π X) = X := by
  obtain ⟨π, fix, d⟩ := GaussianFoundations.exists_copy P.c.σ.countable count P.countable_sites
    (h.sites ▸ off.symm.mono_left (.trans Set.subset_union_left (P'.sites_le 0)))
  replace fix : ∀ s ∈ P.c.σ.sites, π⁻¹ s = s := fun s m => Equiv.Perm.inv_eq_iff_eq.2 (fix s m).symm
  refine ⟨π, d.symm, fun w pos => ?_⟩
  let a := P.frame w
  obtain ⟨τ, -, K, e⟩ := h.exists_aut count ⟨a.k, perm π⁻¹ a.Φ, ⇑π⁻¹ '' a.S, a.packing.perm _, P.c.const_perm.2 a.const, a.countable.image _,
    On.image a.on _, by rw [← Set.EqOn.image_eq_self (f := ⇑π⁻¹) fix]; exact (Set.disjoint_image_iff π⁻¹.injective).2 a.disjoint⟩ (P'.frame w)
    ((P.frame_k pos).trans (P'.frame_k pos).symm)
    (Set.disjoint_right.2 fun _ ⟨s, m, e⟩ i => d.notMem_of_mem_left (P.sites_le w (.inr m)) ⟨_, i, by simp [← e]⟩)
    (off.mono_right (.trans Set.subset_union_right (P'.sites_le w)))
  refine ⟨(Aut.emb τ).comp (perm π⁻¹), fun X b => ?_, fun φ p => ?_, fun X o => by simpa using e X o⟩
  · have c := Invariant.bdl_perm π⁻¹ b
    exact ⟨(Aut.bundle_embedding_iff τ).2 c, (Aut.ht_emb τ c).trans (Invariant.ht_perm _ b)⟩
  rw [Emb.comp_apply, Aut.emb_unit, show P.K w (φ ∘ f) = pack a.Φ (P.c.K a.k (φ ∘ f)) from rfl, Hom.map_pack, On.fixed (P.c.on_K ..) fix]
  exact K φ p

end Plane

theorem Stage.exists_planes (S : Stage L Z₀) (q : Onto Z₀ Z) (f : Onto Z Z') (lie : Z.Lie) (lie' : Z'.Lie) (ι : ℂˣ →ₜ* Z)
    (pos : ∀ u, Z.pos (ι u) = Real.log (‖u.1‖ ^ 2)) :
    ∃ (L' : Lin) (_ : World L') (_ : Sheaves L') (_ : Places L') (P : Plane L' Z) (P' : Plane L' Z'),
      P.ι = ι ∧ P.Covers P' f ∧ (∃ C, S.Realises q P C) ∧ ∃ C, S.Realises (f.comp q) P' C := by
  have := S.ground.large
  obtain ⟨N, r⟩ := exists_quotient S.E.toCover q
  obtain ⟨M, s⟩ := exists_quotient N f
  have r' : Restricts S.E.toCover M (f.comp q) := by
    refine ⟨fun {_ _ X} => s.mem.trans ⟨fun ⟨n, h⟩ => ⟨(r.mem.1 n).1, fun u e => (r.act n u).symm.trans (h _ e)⟩, fun ⟨m, h⟩ => ?_⟩,
      fun m u => (s.act m _).trans (r.act (s.mem.1 m).1 u)⟩
    have n := r.mem.2 ⟨m, fun u e => h u ((congrArg f e).trans (map_one _))⟩
    exact ⟨n, q.surjective.forall.2 fun u e => (r.act n u).trans (h u e)⟩
  obtain ⟨L', _, _, _, ⟨R⟩⟩ := Integers.CoversAreCurves.out N
  obtain ⟨b, R', ext, curve, K⟩ := Square.Build.exists_seed s R
  obtain ⟨C, h⟩ := exists_realises r R lie
  obtain ⟨C', h'⟩ := exists_realises r' R' lie'
  obtain ⟨P, c, D, i, h⟩ := h ι pos
  obtain ⟨P', c', D', i', h'⟩ := h' (f.hom.comp ι) fun u => (f.pos_hom _).trans (pos u)
  refine ⟨L', _, _, _, P, P', i, ⟨fun p g => (h'.good_iff p).2 fun u m => (congrArg f ((h.good_iff p).1 g u m)).trans (map_one _),
    fun p => by rw [h.cls, h'.cls]; rfl, fun u => by rw [i, i']; rfl, by rw [D, D', ext], ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨C, h⟩, C', h'⟩
  all_goals (try unfold Plane.Rat); rw [c, c', curve]
  exacts [rfl, b.alg_le, b.tr_eq, rfl, rfl, fun p => K _ p (Square.isProfile_comp f p)]

end FiniteCoverTheory
