import Gln.ArtinConjecture.SolubleLayers.LinearMethod.KuriharaNumbers.Expansions
noncomputable section
namespace ArtinSoluble.L.KuriharaNumbers
open Function
variable {p : ℕ} [Fact p.Prime] {B : Base p} {L L' : LimitField p} [B.Over L.toSubgroup] [B.Over L'.toSubgroup]
  {Λ R R' ι κ : Type} [CommRing Λ] [IsLocalRing Λ] [IsNoetherianRing Λ] [PComplete p Λ] [CommRing R] [CommRing R']
  [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [IsAdicComplete (IsLocalRing.maximalIdeal Λ) Λ]
  {θ : Sys B L Λ} {T : KuriharaLevel L} {Q : ι → Marked p} {x : BoundaryTwist B L Λ R}

theorem Sys.IsKurihara₂.map {D} (h : θ.IsKurihara₂ x Q D) (j : R →+* R') : θ.IsKurihara₂ (x.map j) Q (j ∘ D) := fun T k m => by
  have := (h T k m).map j
  simp only [j.map_mul, map_prod j] at this; exact this

namespace Sys.Through
variable (h : θ.Through x Q)
include h

theorem exists_tame (le : x.T ≤ T) (mem : ∀ i, (Q i).w ∈ T.S) (Z : KuriharaLevel L) :
    ∃ T', T ≤ T' ∧ IsTame T' Q ∧ IsUnit (θ.eul x (T'.S \ T.S)) ∧ ∀ w ∈ T'.S \ T.S, w.IsDeep L ∧ w ∉ Z.S := 
  (BoundaryExpansions.exists_tame h le mem Z).imp fun _ k => ⟨k.1, k.2.1, k.2.2.1 _ subset_rfl, k.2.2.2⟩

theorem isKur : θ.IsKurihara₂ x Q (θ.kurihara₂ x Q) := Classical.epsilon_spec (BoundaryExpansions.exists_isKur h)

theorem of_expansion (le : x.T ≤ T) (mem : ∀ i, (Q i).w ∈ T.S) (t : IsTame T Q) {D}
    (e : Expansion.HasExpansion (x.raise le).f (θ.meas T) (fun i => algebraMap _ _ (Iwasawa.of Λ (cl L T.S (Q i).τ) - 1))
      (fun i => algebraMap _ _ (θ.base.euler T.S (Q i).w (Q i).φ)) D) (J) :
    D J = θ.eul x (T.S \ (x.T.S ∪ ⋃ i, (Q i).w.prime L)) * ((∏ i ∈ J, θ.cof x (Q i)) * θ.kurihara₂ x Q J) := 
  congrFun (BoundaryExpansions.ex_unique h mem t e (h.isKur T le mem)) J

theorem unique {D} (k : θ.IsKurihara₂ x Q D) : θ.kurihara₂ x Q = D := by
  obtain ⟨T, le, t, u, -⟩ := h.exists_tame (BoundaryExpansions.le_add (Q := Q)) BoundaryExpansions.mem_add x.T
  have m (i) : (Q i).w ∈ T.S := le (BoundaryExpansions.mem_add i)
  exact funext fun J => (BoundaryExpansions.cof_unit h J).mul_left_cancel (u.mul_left_cancel (h.of_expansion (BoundaryExpansions.le_add.trans le) m t (k T _ m) J).symm)

theorem map (j : R →+* R') : θ.Through (x.map j) Q := ⟨h.norm, h.base.map j⟩

theorem kuriharaNumber_map (j : R →+* R') : θ.kurihara₂ (x.map j) Q = j ∘ θ.kurihara₂ x Q := (h.map j).unique (h.isKur.map j)

theorem comp (e : κ ↪ ι) : θ.Through x (Q ∘ e) := ⟨h.norm, h.base.comp e.injective⟩

theorem raise (le : x.T ≤ T) (n : ∀ i, (Q i).w ∉ T.S) : θ.Through (x.raise le) Q := 
  ⟨h.norm.mono le, by rw [BoundaryExpansions.iw_raise_eq_comp_lower]; exact h.base.level T.level le n⟩

theorem kuriharaNumber_raise (le : x.T ≤ T) (n : ∀ i, (Q i).w ∉ T.S) (J) : θ.kurihara₂ (x.raise le) Q J = θ.eul x (T.S \ x.T.S) * θ.kurihara₂ x Q J := by
  refine congrFun ((h.raise le n).unique (D := fun J => θ.eul x (T.S \ x.T.S) * θ.kurihara₂ x Q J) fun U k m => ?_) J
  rw [show ((x.raise le).raise k).f = (x.raise (le.trans k)).f from RingHom.ext fun r => congrArg x.f (BoundaryExpansions.lower_lower le k r)]
  refine (congrArg (BoundaryExpansions.HasExpansionAt θ Q (le.trans k) _) (funext fun J => ?_)).mp (h.isKur U (le.trans k) m)
  simp only [BoundaryExpansions.add_S, BoundaryExpansions.eul_raise le (BoundaryExpansions.ps _ _), BoundaryExpansions.cof_raise, BoundaryExpansions.eul_add le (BoundaryExpansions.add_le k m) n]; ring

theorem kuriharaNumber_congr {Q' : ι → Marked p} (w : ∀ i, (Q' i).w ∈ (Q i).w.prime L)
    (e : ∀ (T : KuriharaLevel L) i, cl L T.S (Q' i).τ = cl L T.S (Q i).τ ∧ cl L T.S (Q' i).φ = cl L T.S (Q i).φ) : θ.kurihara₂ x Q' = θ.kurihara₂ x Q := by
  have H (i) : θ.H (Q' i).w = θ.H (Q i).w := by obtain ⟨g, m, e⟩ := w i; rw [← e, h.norm.H_smul _ (h.base.notMem i) g m]
  have m (T : KuriharaLevel L) (i) : (Q' i).w ∈ T.S ↔ (Q i).w ∈ T.S := by obtain ⟨g, m, e⟩ := w i; rw [← e, T.level.stable.smul_mem_iff m]
  unfold kurihara₂ IsKurihara₂
  simp only [cof, System.euler, System.cofactor, base_H, H, m, e, Place.prime_eq_of_mem (w _)]

theorem of_arc {Z : κ → Marked p} {F : BoundaryTwist B L Λ (PowerSeries R)} {le a b} (k : System.IsArc Z x.iwasawaTwist le F.iwasawaTwist a b) (n : ∀ i, (Q i).w ∉ F.T.S)
    (e : ∀ i, F.ch (Q i).φ = .C (x.ch (Q i).φ)) : θ.Through F Q := by
  refine ⟨h.norm.mono le, (h.base.level F.T.level le n).of_isUnit (fun r u => by rwa [PowerSeries.isUnit_iff_constantCoeff, k.const]) fun i => ?_⟩
  have := h.base.root i
  rw [System.apply_euler, ← BoundaryTwist.ch, ← BoundaryTwist.coef] at this ⊢
  rw [e, show F.coef = PowerSeries.C.comp x.coef from RingHom.ext k.alg, ← Polynomial.map_map, Polynomial.eval_map_apply, this, map_zero]

theorem val_arc {F a b} (k : x.IsArc F Q a b) : ∃ g : PowerSeries R, θ.val F = .X ^ Fintype.card ι * g ∧ g.constantCoeff =
    θ.eul x (F.T.S \ (x.T.S ∪ ⋃ i, (Q i).w.prime L)) * (∏ i, θ.cof x (Q i)) * Expansion.form (θ.kurihara₂ x Q) a b := 
  BoundaryExpansions.lead h k (h.isKur _ k.le k.mem)

omit h in
theorem unfold {Z : κ → Marked p} (h : θ.Through x (Sum.elim Q Z)) {F a b} (k : x.IsArc F Z a b) (n : ∀ i, (Q i).w ∉ F.T.S)
    (e : ∀ i, F.ch (Q i).φ = .C (x.ch (Q i).φ)) : θ.Through F Q ∧ ∀ J, ∃ g : PowerSeries R,
    θ.kurihara₂ F Q J = .X ^ Fintype.card κ * g ∧ g.constantCoeff = θ.eul x (F.T.S \ (x.T.S ∪ ⋃ i, (Z i).w.prime L)) *
      (∏ i, θ.cof x (Z i)) * Expansion.form (fun J' => θ.kurihara₂ x (Sum.elim Q Z) (J.disjSum J')) a b := by
  have hQ : θ.Through x Q := h.comp .inl
  have hZ : θ.Through x Z := h.comp .inr
  have c0 (r) : (F.iwasawaTwist r).constantCoeff = x.iwasawaTwist (System.lower L.toSubgroup Λ (BoundaryExpansions.sub k.le) r) := k.arc.const r
  have hF := hQ.of_arc k.arc n e
  refine ⟨hF, fun J => ?_⟩
  have m0 : ∀ i, (Sum.elim Q Z i).w ∈ (BoundaryExpansions.add F.T Q).S := Sum.forall.2 ⟨BoundaryExpansions.mem_add, fun i => .inl (k.mem i)⟩
  obtain ⟨T, le, t, u, -⟩ := h.exists_tame (k.le.trans BoundaryExpansions.le_add) m0 x.T
  have m (i) := BoundaryExpansions.sub le (m0 i)
  have l := BoundaryExpansions.le_add.trans le
  obtain ⟨c, hc⟩ := h.norm.exists_form (k.le.trans l) h.base.deep (fun i => ⟨m i, h.base.notMem i⟩) h.base.inj t
  have e1 := h.of_expansion (k.le.trans l) m t (.of_eq _ hc)
  obtain ⟨r, r1, r2⟩ : ∃ r, BoundaryExpansions.HasExpansionAt θ Z (k.le.trans l) r (fun J' => (x.raise (k.le.trans l)).f (c (J.disjSum J'))) ∧
      F.f (lower l r) = θ.eul F (T.S \ (BoundaryExpansions.add F.T Q).S) * ((∏ i ∈ J, θ.cof F (Q i)) * θ.kurihara₂ F Q J) := by
    simp only [BoundaryExpansions.form_sum, Sum.elim_inl, Sum.elim_inr] at hc
    have := hF.of_expansion l (fun i => m (.inl i)) (BoundaryExpansions.tame_comp t .inl) (.of_eq _ hc) J
    exact ⟨_, .of_eq _ rfl, this⟩
  have split : BoundaryExpansions.add x.T (Sum.elim Q Z) = BoundaryExpansions.add (BoundaryExpansions.add x.T Z) Q := KuriharaLevel.ext (by
    simp only [BoundaryExpansions.add, Set.iUnion_sum, Sum.elim_inl, Sum.elim_inr]; ac_rfl)
  have v0 : (θ.eul F (T.S \ (BoundaryExpansions.add F.T Q).S) * ∏ i ∈ J, θ.cof F (Q i)).constantCoeff = θ.eul x (T.S \ (BoundaryExpansions.add F.T Q).S) * ∏ i ∈ J, θ.cof x (Q i) := by
    simp only [map_mul, map_prod, Sys.eul, Sys.cof, c0, θ.base.lower_eul _ (BoundaryExpansions.ps _ _), System.lower_cofactor]
  obtain ⟨v, hv⟩ := PowerSeries.isUnit_iff_constantCoeff.2 (v0.symm ▸ u.mul (BoundaryExpansions.cof_unit hQ J))
  obtain ⟨g, g1, g2⟩ := BoundaryExpansions.lead hZ k (c := v.1.constantCoeff * θ.eul x (F.T.S \ (BoundaryExpansions.add x.T Z).S)) (D := fun J' => θ.kurihara₂ x (Sum.elim Q Z) (J.disjSum J'))
    ((congrArg (BoundaryExpansions.HasExpansionAt θ Z k.le (lower l r)) (funext fun J' => by
      rw [e1, hv, v0, BoundaryExpansions.add_S, split, BoundaryExpansions.eul_add (BoundaryExpansions.add_le k.le k.mem) le n]
      simp only [Finset.prod_disjSum, Sum.elim_inl, Sum.elim_inr]; ring)).mp (BoundaryExpansions.ex_lower k.le l r1))
  obtain ⟨g, rfl⟩ := v.isUnit.dvd (a := g)
  rw [r2, ← mul_assoc, ← hv] at g1
  exact ⟨g, v.isUnit.mul_left_cancel (by rw [g1]; ring), (v.isUnit.map PowerSeries.constantCoeff).mul_left_cancel (by rw [← map_mul, g2, BoundaryExpansions.add_S]; ring)⟩

omit h in
theorem kuriharaNumber_sumElim {Z : κ → Marked p} (h : θ.Through x (Sum.elim Q Z)) (J) : θ.kurihara₂ x Q J = θ.kurihara₂ x (Sum.elim Q Z) (J.disjSum ∅) := by
  have hQ : θ.Through x Q := h.comp .inl
  have hZ : θ.Through x Z := h.comp .inr
  obtain ⟨F, le, u, n, c0, alg, ch⟩ := BoundaryExpansions.exists_unram h (Sum.elim 0 (-1))
  simp only [Sum.forall, Sum.elim_inl, Sum.elim_inr, BoundaryTwist.ch, BoundaryTwist.coef, RingHom.comp_apply] at n ch alg
  have arc : System.IsArc Z x.iwasawaTwist (BoundaryExpansions.sub le) F.iwasawaTwist 0 1 := ⟨fun r => (c0 _).trans (congrArg x.f (BoundaryExpansions.lower_alg le r)), alg,
    fun i => by simp [System.cl_tau (hZ.base.deep i) (n.2 i)], by simp [ch.2]⟩
  have hF := hQ.of_arc arc n.1 (by simp [BoundaryTwist.ch, ch.1])
  have l : F.T ≤ BoundaryExpansions.add F.T Z := BoundaryExpansions.le_add
  have n' (i) : (Q i).w ∉ (BoundaryExpansions.add F.T Z).S := fun m => m.elim (n.1 i) fun m =>
    let ⟨j, g, m, e⟩ := Set.mem_iUnion.1 m; Sum.inr_ne_inl (h.base.inj (.inr j) (.inl i) g m e)
  have k : x.IsArc (F.raise l) Z 0 1 := by
    refine ⟨le.trans l, BoundaryExpansions.mem_add, fun r => (c0 _).trans (congrArg x.f (BoundaryExpansions.lower_lower le l r)), (?_ : System.IsArc Z x.iwasawaTwist (BoundaryExpansions.sub (le.trans l)) _ _ _)⟩
    rw [BoundaryExpansions.iw_raise_eq_comp_lower]; exact ⟨by simp [arc.const], by simp [alg], by simp [arc.tau], by simp [arc.phi]⟩
  have a := (h.unfold k n' (by simp [BoundaryTwist.ch, BoundaryExpansions.iw_raise_eq_comp_lower, ch.1])).2 J
  rw [hF.kuriharaNumber_raise l n', BoundaryExpansions.add_S, BoundaryExpansions.add_diff n.2, ← BoundaryExpansions.add_S, Set.union_diff_cancel_left (BoundaryExpansions.disj n.2).le_bot, Sys.eul,
    Expansion.form_eq_single _ ∅ (by simp) (by simp)] at a
  have eu := hF.base.normRel.eul_biUnion hZ.base.inj (fun i => (hZ.base.deep i).isFrob) .univ fun i _ => n.2 i
  have b := (Expansion.Lead.prod .univ fun i _ => arc.lead_euler (hZ.base.root i)).mul (.zero (θ.kurihara₂ F Q J))
  simp only [Finset.mem_univ, Set.iUnion_true] at eu
  rw [← map_prod, ← eu, add_zero, ← Fintype.card_eq_sum_ones] at b
  have c := congrFun (hF.kuriharaNumber_map PowerSeries.constantCoeff) J
  rw [show F.map PowerSeries.constantCoeff = x.raise le from congrArg (BoundaryTwist.mk F.T) (RingHom.ext c0), hQ.kuriharaNumber_raise le n.1, comp_apply] at c
  have := b.unique a
  simp only [← c, Expansion.mono, Pi.one_apply, one_mul, Finset.prod_empty, Finset.prod_const_one, Sys.cof] at this
  exact (u.mul (BoundaryExpansions.cof_unit hZ .univ)).mul_left_cancel (by simp only [Sys.cof]; linear_combination this)

theorem kuriharaNumber_comp (e : κ ↪ ι) (J) : θ.kurihara₂ x (Q ∘ e) J = θ.kurihara₂ x Q (J.map e) := by
  classical
  let ε : κ ⊕ ↥(Set.range e)ᶜ ≃ ι := (Equiv.sumCongr (.ofInjective e e.injective) (.refl _)).trans (Equiv.Set.sumCompl _)
  have h' : θ.Through x (Q ∘ ε) := h.comp ε.toEmbedding
  have k := h'.unique (D := fun J => θ.kurihara₂ x Q (J.map ε.toEmbedding)) fun T le m => by
    have := (h.isKur T le (ε.surjective.forall.2 m)).reindex ε
    rw [← ε.surjective.iUnion_comp] at this
    simp only [Finset.prod_map] at this; exact this
  rw [show Q ∘ ε = Sum.elim (Q ∘ e) (Q ∘ Subtype.val) from funext fun i => by cases i <;> rfl] at h' k
  rw [h'.kuriharaNumber_sumElim, k]
  exact congrArg (θ.kurihara₂ x Q) (Finset.ext fun i => by simp only [Finset.mem_map]; simp [ε])

theorem kuriharaNumber_empty : θ.kurihara₂ x Q ∅ = θ.val x := by
  obtain ⟨s, c, u, e, k⟩ := (h.comp (.ofIsEmpty (α := Empty))).isKur x.T le_rfl nofun
  rw [Expansion.form, Fintype.sum_subsingleton _ ∅, Expansion.mono_eq_prod, Fintype.prod_empty, mul_one] at e
  have k := k ∅
  simp only [← e, RingHom.map_mul, h.kuriharaNumber_comp] at k
  simpa [Sys.eul, Sys.val, BoundaryExpansions.lower_self] using (u.mul_left_cancel k).symm

end Sys.Through
end ArtinSoluble.L.KuriharaNumbers
