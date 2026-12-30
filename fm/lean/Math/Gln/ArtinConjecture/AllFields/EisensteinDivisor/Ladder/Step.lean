import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Ladder.TorusMap.Sharp
noncomputable section
namespace ArtinAllFields.EisensteinLadder
open ArtinSoluble Gal IsLocalRing EisensteinContinuation₃
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F F' : Fld E} {O R : Type} [CommRing O] [IsCoef p O] [CommRing R]
  {Th : Theory E O} {n m e c : ℕ} {A : Set (Place p)} {S T : F.Lev}

theorem exists_larger_level_transports (H : Hyp Th n) (hF : F.IsBase (n + 2) A) {ψ} (h : F.IsStep F' ψ) (hS : S.IsDeep) (hψ : ψ ∈ S.homs (ZMod p)) :
    BaseChange₃.HoldsAtLargerLevel S fun T _ => ∃ (σ : Site Th n A T) (σ' : Site Th n A (T.above h.le)) (hs : T.HasStep (T.above h.le) ψ),
      σ.Transports σ' hs := by
  let b : Frame F := ⟨A, ψ, S, hψ⟩
  refine (Tr.ready_and_ready_above h hF hS fun V l d => Tr.exists_isTransverse_and_isSeed (b := b) h (Fld.Lev.homs_mono _ l hψ) hF d).mono Filter.univ_mem ?_
  rintro T - - ⟨⟨sd, hs, good⟩, r⟩
  obtain ⟨σ⟩ := Site.nonempty H (r hs).1
  obtain ⟨σ'⟩ := Site.nonempty H (r hs).2
  obtain ⟨ℬ⟩ := nonempty_base O (n := n + 1) (b := b) (S := T)
  obtain ⟨η, pt, hη⟩ := ℬ.isLocPt.exists_flat
  obtain ⟨P', res, pt'⟩ := ℬ.isLocPt.exists_res (S' := T.above h.le) h.le hF.stable subset_rfl (restricts_of_step (b := b) h _)
  obtain ⟨α, lα, eα⟩ := Tr.exists_hom σ.𝒜 pt
  obtain ⟨β, lβ, rfl⟩ := Tr.exists_hom σ'.𝒜 pt'
  refine ⟨σ, σ', hs, ?_⟩
  intro c mode ι _ G f f' m e hG ok ok' pull ord ord' s s' sym sym' R _ _ _ _ y y' hy hy' rs
  have mem := Tr.Sharp.sub_mem ⟨hs, sd, good, α, β, η, lα, lβ, eα, fun w => (hη w).1, res⟩ H mode hG ok ok' pull ord ord' sym sym'
  have : CA.IsCNL R := {}
  have := hy.isLocalHom
  have := hy'.isLocalHom
  have py : IsLocPt _ _ (σ.𝒜.P.map y) := σ.isLocPt.map y.toRingHom
  have py' := σ'.isLocPt.map y'.toRingHom
  have in0 (w) : (σ.𝒜.P.map y).η w = 0 ∨ b.deg w = 1 := or_iff_not_imp_left.2 fun ne => by
    have d := (not_not.1 (mt (py.η_zero w) ne)).1
    have a := rs.restricts _ d
    have a' := restricts_of_step (b := b) h (σ.𝒜.P.map y) _ d
    rw [F.prime_place] at a a'
    rw [Frame.deg_std] at a
    exact Nat.eq_of_mul_eq_mul_right (Place.resDeg_pos F.K _) ((a'.resolve_left ne).symm.trans (a.resolve_left ne))
  have sh := sharp_iff (S := T) (le := h.le) (P' := σ'.𝒜.P.map y') in0
  obtain ⟨z, _, ez⟩ := Tr.exists_hom ℬ (sh.1.2 py)
  have e₁ : y = z.comp α := by
    refine (σ.existsUnique_hom py).unique ⟨‹_›, rfl⟩ ⟨RingHom.isLocalHom_comp z.toRingHom α.toRingHom, ?_⟩
    show (σ.𝒜.P.map α.toRingHom).map z.toRingHom = _
    rw [← ez] at in0
    rw [eα, ← ez]
    refine GPt.ext rfl rfl rfl (funext fun w => (in0 w).elim (fun e => .trans (funext fun i => ?_) e.symm)
      fun e => congrArg (z.toRingHom ∘ ·) ((hη w).2.2 e))
    exact (Ideal.span_le (I := RingHom.ker z.toRingHom)).2 (Set.range_subset_iff.2 (congrFun e)) ((hη w).2.1 i)
  have e₂ : y' = z.comp β := (σ'.existsUnique_hom py').unique ⟨‹_›, rfl⟩ ⟨RingHom.isLocalHom_comp z.toRingHom β.toRingHom,
    IsRes.unique py rs.restricts ((sharp_iff (S := T) (le := h.le) in0).2.1 (by rw [← ez]; exact res.map z.toRingHom)) rs.res (pt'.map z.toRingHom) py'⟩
  rw [e₁, e₂]
  exact (RingHom.sub_mem_ker_iff z.toRingHom).1 (Sh.pair_le.2 ⟨by simpa using hy.c, (congrArg (·.t (.last n)) ez).trans hy.t⟩ mem)

end ArtinAllFields.EisensteinLadder
