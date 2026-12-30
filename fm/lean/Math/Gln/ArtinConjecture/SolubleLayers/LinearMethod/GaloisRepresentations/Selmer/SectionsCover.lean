import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.Points.Codimension
namespace ArtinSoluble.L.Rep.Sect
open R R.Setting R.Setting.PointWeights
variable {p : ℕ} [Fact p.Prime] {D : R.Setting p} {X : SliceRing p D.d} {y : D.Pt X} {s : Set (D.Pt X)}

open Pointwise in
theorem avoid (hs : s.Finite) {G : Type} [Group G] (F : G →* D.W × D.Γ) (h : ∀ y ∈ s, ∃ g, F g ∉ D.ptKer y) :
    ∃ g, ∀ y ∈ s, F g ∉ D.ptKer y := by
  by_contra! k
  obtain ⟨y, hy, f⟩ := Subgroup.exists_finiteIndex_of_leftCoset_cover (s := hs.toFinset) (g := fun _ => 1)
    (H := fun y => (D.ptKer y).comap F) (Set.eq_univ_of_forall fun g => by simpa using k g)
  obtain ⟨g, hg⟩ := h y (hs.mem_toFinset.1 hy)
  exact hg ((pow_mem_ptKer f.1).1 (map_pow F g _ ▸ ((D.ptKer y).comap F).pow_index_mem g))

theorem exists_fn (hs : s.Finite) (h : ∀ y ∈ s, D.MemOpenSet y) : ∃ f ∈ IsLocalRing.maximalIdeal _, (∀ y ∈ s, f ∉ y.asIdeal) ∧
    ∃ x, ∀ y : D.Pt X, f ∉ y.asIdeal → D.MemOpenSet y ∧ (x, 1) ∉ D.ptKer y := by
  obtain ⟨r, v, hv⟩ := (isLevel_pPlaces D.K.toSubgroup).toIsPrimeSet.exists_reps
  obtain ⟨x, hx⟩ := avoid hs (.inl _ _) fun y hy => (h y hy).axis
  obtain ⟨g, hg⟩ := avoid hs (∏ j, wtHom D j) fun y hy => (h y hy).prod.elim fun g a => ⟨⟨g, a.1⟩, by simpa [wtHom] using a.2⟩
  choose a ha using fun k j => avoid hs ((wtHom D j).comp ((v k).D.subgroupOf _).subtype) fun y hy =>
    ((h y hy).noInv _ (hv.mem k) j).elim fun g a => ⟨⟨⟨g, a.2.1⟩, a.1⟩, a.2.2⟩
  refine ⟨(D.bracket X (x, 1) - 1) * ((D.bracket X (∏ j, D.wt j g) - 1) * ∏ k, ∏ j, (D.bracket X (D.wt j (a k j).1) - 1)),
    Ideal.mul_mem_right _ _ (bracket_sub_one _), fun y hy => ?_, x, fun y => ?_⟩ <;>
    simp only [y.2.mul_mem_iff_mem_or_mem, Ideal.IsPrime.prod_mem_iff, ← mem_ptKer, Finset.mem_univ, true_and, not_or, not_exists]
  · exact ⟨hx y hy, by simpa [wtHom] using hg y hy, fun k j => ha k j y hy⟩
  refine fun h => ⟨⟨⟨x, h.1⟩, ⟨g, g.2, h.2.1⟩, fun w hw => ?_⟩, h.1⟩
  obtain ⟨k, g, hg, rfl⟩ := hv.surj w hw
  exact NoInv.smul (fun j => ⟨(a k j).1, (a k j).2, (a k j).1.2, h.2.2 k j⟩) (D.setting_le_conjugationFixedField hg)

theorem exists_cover (hy : D.MemOpenSet y) {n : ℕ} (hn : n ≤ 5) : ∃ K : D.Cover X n, ∀ i, K.f i ∉ y.asIdeal := by
  induction n with
  | zero => exact ⟨(D.nonempty_cover X (Nat.zero_le _)).some, fun i => i.elim0⟩
  | succ n ih =>
    obtain ⟨K, hK⟩ := ih (by omega)
    obtain ⟨f, m, hf, x, hx⟩ := exists_fn (((((Ideal.span (.range K.f)).finite_minimalPrimes_of_isNoetherianRing).preimage
      (f := fun z : D.Pt X => z.asIdeal) fun _ _ _ _ => PrimeSpectrum.ext).inter_of_left {z | D.MemOpenSet z}).insert y)
      (Set.forall_mem_insert.2 ⟨hy, fun _ a => a.2⟩)
    have fy := hf y (.inl rfl)
    refine ⟨⟨Fin.cons f K.f, Fin.cons x K.dir, Fin.cases (fun e : f = 0 => fy (e ▸ zero_mem _)) K.f_ne_zero, Fin.cases m K.f_mem,
      Fin.cases (fun z a => (hx z a).1) K.inU, Fin.cases (fun z a => (hx z a).2) K.dir_notMem, fun z hz => ?_⟩, Fin.cases fy hK⟩
    obtain ⟨P, hP, le⟩ := Ideal.exists_minimalPrimes_le (I := .span (.range K.f)) (J := z.asIdeal) (CA.span_range_le.2 fun i => hz i.succ)
    have := hP.1.1
    rcases lt_or_ge P.height 5 with h | h
    · refine le_trans ?_ (Ideal.height_add_one_le_of_lt_of_isPrime (le.lt_of_not_ge fun k =>
        hf ⟨P, this⟩ (.inr ⟨hP, memOpenSet_of_height_lt_five h⟩) (k (hz 0))))
      push_cast; gcongr
      exact K.height ⟨P, this⟩ (CA.span_range_le.1 hP.1.2)
    · exact le_trans (mod_cast hn) (h.trans (Ideal.height_mono le))

end ArtinSoluble.L.Rep.Sect
