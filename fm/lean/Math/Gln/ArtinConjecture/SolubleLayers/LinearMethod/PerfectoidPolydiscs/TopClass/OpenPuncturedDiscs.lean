import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.TopClass.PrimitivesWithSupports
noncomputable section
open Filter Topology Set
namespace ArtinSoluble.L.BerkovichSpaces
open C.Rec
variable {p : ℕ} [Fact p.Prime] {R S : Type} [CommRing R] [Algebra ℂ_[p] R] [CommRing S] [Algebra ℂ_[p] S]
  {f : R →ₐ[ℂ_[p]] S} {Z : Set (Pt p R)} {Z' : Set (Pt p S)} {k l : ℤ}
namespace IsLine
open Top
variable {t : S} {ω b : AlexanderSpanierDeRhamCochain p S} {φ ψ : AlexanderSpanierDeRhamCochain p R} {r ρ : ℝ} {I : Set ℝ} {W : Set (Pt p S)}

theorem closedIn {J : Set ℝ} (c : IsClosed J) (le : ∀ s ∈ J, s ≤ r) : ClosedIn (Z' ∩ {y | y t ∈ J}) (Z' ∩ {y | y t ≤ r}) :=
  ⟨_, c.preimage (Pt.continuous_val t), Set.ext fun _ => ⟨fun h => ⟨⟨h.1, le _ h.2⟩, h.2⟩, fun h => ⟨h.1.1, h.2⟩⟩⟩

theorem circle : ClosedIn (Z' ∩ {y | y t = r}) (Z' ∩ {y | y t ≤ r}) := closedIn (isClosed_singleton (x := r)) fun _ => le_of_eq

variable (f t Z W r k) in
def gen : Submodule ℂ_[p] (AlexanderSpanierDeRhamCochain p S) where
  carrier := {ω | ∃ φ ψ, deRhamComplex.Closed Z (k - 1) φ ∧ deRhamComplex.Closed Z (k - 2) ψ ∧ deRhamComplex.Exact W k (ω - (AlexanderSpanierDeRhamCochain.map f φ * AlexanderSpanierDeRhamCochain.radialCocycle r t + AlexanderSpanierDeRhamCochain.map f ψ * AlexanderSpanierDeRhamCochain.top r t))}
  zero_mem' := ⟨0, 0, .zero, .zero, by simpa using Cx.Exact.zero⟩
  add_mem' := fun ⟨_, _, a, b, e⟩ ⟨_, _, a', b', e'⟩ => ⟨_, _, a.add a', b.add b', by convert e.add e' using 1; simp only [map_add, add_mul]; abel⟩
  smul_mem' := fun c _ ⟨_, _, a, b, e⟩ => ⟨_, _, a.smul c, b.smul c, by simpa [smul_sub] using e.smul c⟩

theorem gen_cut {V e} (he : ChainIn W V 0 e) (le : V ⊆ W) (hb : deRhamComplex.Chain V (k - 1) b) (d : ω ∈ deRhamComplex.deg k)
    (n : ∀ y ∈ W, st y ω = st y (AlexanderSpanierDeRhamCochain.D b) * st y e) (m : b * AlexanderSpanierDeRhamCochain.D e ∈ gen f Z k t r W) : ω ∈ gen f Z k t r W := by
  refine (Submodule.add_mem_iff_left _ (Submodule.smul_mem _ ((-1) ^ (k - 1)) m)).1 ⟨0, 0, .zero, .zero, ?_⟩
  simp only [map_zero, zero_mul, add_zero, sub_zero]
  exact ⟨add_mem d (AlexanderSpanierDeRhamCochain.deg_smul (by simpa using AlexanderSpanierDeRhamCochain.deg_mul hb.1 (AlexanderSpanierDeRhamCochain.deg_D he.1)) _), b * e, by simpa using he.chain le hb,
    fun y m => by simp [null_iff, d_eq, AlexanderSpanierDeRhamCochain.D_mul hb.1, n y m]⟩

variable (h : IsLine f t Z' Z I)
include h

theorem maps : MapsTo (Pt.comap f) Z' Z := fun y m => let ⟨r, i, l⟩ := h.lt y m; (h.proper r i).1 ⟨m, l.le⟩

theorem isSpace : IsSpace Z' := fun y m => by
  obtain ⟨r, i, l⟩ := h.lt y m
  obtain ⟨K, a, b, n⟩ := proper_space (h.proper r i) h.base y ⟨m, l.le⟩
  exact ⟨K, fun _ m => (a m).1, b, (nhdsWithin_restrict' Z' (((Pt.continuous_val t).tendsto y).eventually_le_const l)).le n⟩

theorem inj₀ (hr : r ∈ I) (c : deRhamComplex.Closed Z k φ) (e : deRhamComplex.Exact (Z' ∩ {y | y t = r}) k (AlexanderSpanierDeRhamCochain.map f φ)) : deRhamComplex.Exact Z k φ :=
  (h.inj r hr k φ 0 c .zero (by simpa)).1

theorem bij_disc (hr : r ∈ I) (k) : deRhamComplex.Bij deRhamComplex (AlexanderSpanierDeRhamCochain.map f) Z k (Z' ∩ {y | y t ≤ r}) k :=
  ⟨fun _ c => c.map (h.proper r hr), fun _ c => ⟨fun e => h.inj₀ hr c (e.restrict circle), (·.map (h.proper r hr))⟩, h.disc r hr k⟩

theorem bound (hr : r ∈ I) (c : deRhamComplex.Chain Z' k ω) : ∃ ρ ∈ I, r ≤ ρ ∧ ∀ y ∈ Z', ρ ≤ y t → st y ω = 0 := by
  obtain ⟨K, le, c, n⟩ := c.supp
  rcases K.eq_empty_or_nonempty with rfl | ne; · exact ⟨r, hr, le_rfl, fun y m _ => null_iff.1 (n y ⟨m, id⟩)⟩
  obtain ⟨z, m, max⟩ := c.exists_isMaxOn ne (Pt.continuous_val t).continuousOn
  obtain ⟨ρ, i, l⟩ := h.lt z (le m)
  exact ⟨r ⊔ ρ, max_rec' (· ∈ I) hr i, le_sup_left, fun y m g => null_iff.1 (n y ⟨m, fun k => l.not_ge (le_sup_right.trans (g.trans (max k)))⟩)⟩

theorem exact_on_closedDisc (hr : r ∈ I) (c : deRhamComplex.Closed Z' k ω) (n : ∀ y ∈ Z', r ≤ y t → st y ω = 0) : deRhamComplex.Exact (Z' ∩ {y | y t ≤ r}) k ω := by
  obtain ⟨φ, a, e⟩ := h.disc r hr k ω (c.restrict ⟨_, isClosed_le (Pt.continuous_val t) continuous_const, rfl⟩)
  simpa using e.add ((h.inj₀ hr a (by
    simpa using (exact_null (Z := Z' ∩ {y | y t = r}) c.deg fun y m => null_iff.2 (n y m.1 m.2.ge)).sub (e.restrict circle))).map (h.proper r hr))

theorem mul_rim_mem_gen (hr : r ∈ I) (hρ : ρ ∈ I) (le : W ⊆ Z') (ge : ∀ y ∈ Z', 0 < y t → y ∈ W) (c : deRhamComplex.Closed (Z' ∩ {y | y t = ρ}) (k - 1) b) :
    b * AlexanderSpanierDeRhamCochain.radialCocycle ρ t ∈ gen f Z k t r W := by
  obtain ⟨φ, ψ, u, v, e⟩ := h.surj ρ hρ _ _ c
  rw [show k - 1 - 1 = k - 2 by ring] at v
  have e := exact_mul e (fun y m => ge y m.1 ((h.pos ρ hρ).trans_eq m.2.symm)) (AlexanderSpanierDeRhamCochain.cocycle_rim ρ t) fun y m => AlexanderSpanierDeRhamCochain.rim_mem_null_of_ne fun e => m.2 ⟨le m.1, e⟩
  have pr : IsProper f (W ∩ {y | y t ∈ uIcc ρ r}) Z := by
    rw [(inter_subset_inter_left {y : Pt p S | y t ∈ uIcc ρ r} le).antisymm fun y m => ⟨ge y m.1 ((lt_min (h.pos ρ hρ) (h.pos r hr)).trans_le m.2.1), m.2⟩]
    exact proper_closed (h.proper _ (max_rec' (· ∈ I) hρ hr)) (closedIn isClosed_Icc fun _ m => m.2)
  have a := (exactIn_rim_sub_rim t).base_mul pr (h.maps.mono_left le) u
  have b := (top_radius t (h.pos ρ hρ) (h.pos r hr)).base_mul pr (h.maps.mono_left le) v
  rw [sub_add_cancel] at a b e
  refine ⟨φ, -ψ, u, v.neg, ?_⟩
  convert (e.add a).sub b using 1
  simp only [sub_mul, add_mul, mul_assoc, dlog_mul_rim_eq_neg_top, map_neg]; noncomm_ring

theorem closed_top (hr : r ∈ I) (c : deRhamComplex.Closed Z k φ) : deRhamComplex.Closed Z' (k + 2) (AlexanderSpanierDeRhamCochain.map f φ * AlexanderSpanierDeRhamCochain.top r t) :=
  closed_mul (c.map (h.proper r hr)) inter_subset_left (AlexanderSpanierDeRhamCochain.top_cocycle (h.pos r hr) t) fun _ m => top_null fun e => m.2 ⟨m.1, e.le⟩

theorem exact_map_mul_rim (hr : r ∈ I) (c : deRhamComplex.Closed Z k φ) : deRhamComplex.Exact Z' (k + 1) (AlexanderSpanierDeRhamCochain.map f φ * AlexanderSpanierDeRhamCochain.radialCocycle r t) :=
  ExactIn.base_mul ⟨(AlexanderSpanierDeRhamCochain.cocycle_rim (Z := Z') _ _).1, _, disc_in, fun _ _ => by simp [AlexanderSpanierDeRhamCochain.radialCocycle]⟩ (h.proper r hr) h.maps c

theorem inj_top (hr : r ∈ I) (c : deRhamComplex.Closed Z k φ) (e : deRhamComplex.Exact Z' (k + 2) (AlexanderSpanierDeRhamCochain.map f φ * AlexanderSpanierDeRhamCochain.top r t)) : deRhamComplex.Exact Z k φ := by
  by_cases ex : ∃ r' ∈ I, r < r'; swap
  · exact h.inj₀ hr c (exact_null (AlexanderSpanierDeRhamCochain.deg_map c.deg) fun y m => (ex (m.2 ▸ h.lt y m.1)).elim)
  obtain ⟨r', hr', l⟩ := ex; obtain ⟨b, hb, e⟩ := e.2; obtain ⟨ρ, hρ, le, n⟩ := h.bound hr' hb
  rw [show k + 2 - 1 = k + 1 by ring] at hb
  have r0 := h.pos r hr
  have out : ChainIn (Z' ∩ {y | y t ≤ ρ}) {y | r ≤ y t} 0 (1 - AlexanderSpanierDeRhamCochain.ind {y | y t ≤ r}) := ⟨sub_mem (one_cocycle (Z := Z')).1 (AlexanderSpanierDeRhamCochain.deg_ind _),
    fun y m => sub_mem (one_cocycle.2 y m) (AlexanderSpanierDeRhamCochain.reg_step _), fun y _ n => by simp [null_iff, st_in (not_le.1 n)]⟩
  have c' := c.smul ((-1) ^ k)
  obtain ⟨ψ, u, q⟩ := h.disc ρ hρ _ _ ⟨SoftComplexes.chain_add (SoftComplexes.chain_res hb ⟨_, isClosed_le (Pt.continuous_val t) continuous_const, rfl⟩)
    (((out.mul_dlog (a := t) fun _ => (half_lt_self r0).trans_le).mono subset_rfl inter_subset_left).chain subset_rfl (c'.map (h.proper ρ hρ)).1), fun y m => by
      have : st y (AlexanderSpanierDeRhamCochain.D b) = _ := (st_eq.2 (e y m.1)).symm
      simp [null_iff, d_eq, AlexanderSpanierDeRhamCochain.D_mul (AlexanderSpanierDeRhamCochain.deg_map c.deg), st_D ((c.map (h.proper ρ hρ)).2 y m), sub_mul, AlexanderSpanierDeRhamCochain.D_dlog,
        st_top (half_pos r0) (half_lt_self r0), this, smul_smul, ← mul_zpow]⟩
  obtain ⟨g, hg, q⟩ := (q.restrict circle).2
  simpa [smul_smul, ← mul_zpow] using (h.inj ρ hρ _ _ ((-1 : ℂ_[p]) ^ k • φ) u.neg (by simpa using c')
    ⟨add_mem (AlexanderSpanierDeRhamCochain.deg_map u.neg.deg) (AlexanderSpanierDeRhamCochain.deg_mul (AlexanderSpanierDeRhamCochain.deg_map c'.deg) dlog_deg), g, hg, fun y m => by
      have e : y t = ρ := m.2
      have : st y (AlexanderSpanierDeRhamCochain.dlog (r / 2) t) = st y (AlexanderSpanierDeRhamCochain.dlog (ρ / 2) t) := by apply st_dlog <;> linarith
      rw [← st_eq, ← st_eq.2 (q y m)]
      simp [n y m.1 e.ge, st_out (show r < y t by linarith), this, neg_add_eq_sub]⟩).2.smul ((-1) ^ k)

theorem bij_top (hr : r ∈ I) (k) : deRhamComplex.Bij deRhamComplex (fun φ => AlexanderSpanierDeRhamCochain.map f φ * AlexanderSpanierDeRhamCochain.top r t) Z k Z' (k + 2) := by
  refine ⟨fun _ => h.closed_top hr, fun φ c => ⟨h.inj_top hr c, fun e => exact_mul (e.map (h.proper r hr)) inter_subset_left
    (AlexanderSpanierDeRhamCochain.top_cocycle (h.pos r hr) t) fun _ m => top_null fun e => m.2 ⟨m.1, e.le⟩⟩, fun ω c => ?_⟩
  obtain ⟨ρ, hρ, -, n⟩ := h.bound hr c.1
  obtain ⟨b, hb, e⟩ := (h.exact_on_closedDisc hρ c n).2
  have e (y m l) : st y (AlexanderSpanierDeRhamCochain.D b) = st y ω := (st_eq.2 (e y ⟨m, l⟩)).symm
  obtain ⟨φ, ψ, u, v, q⟩ := gen_cut (disc_in.mono subset_rfl subset_rfl) inter_subset_left hb c.deg (fun y m => by
    rcases lt_trichotomy (y t) ρ with l | l | l
    exacts [by simp [e y m l.le, st_in l], by simp [e y m l.le, n y m l.ge], by simp [st_out l, n y m l.le]])
    (h.mul_rim_mem_gen hr hρ subset_rfl (fun _ m _ => m) ⟨SoftComplexes.chain_res hb circle, fun y m => null_iff.2 ((e y m.1 m.2.le).trans (n y m.1 m.2.ge))⟩)
  have := h.exact_map_mul_rim hr u; rw [sub_add_cancel] at this
  exact ⟨ψ, by simpa using v, by convert q.add this using 1; abel⟩

theorem punct_surj (hr : r ∈ I) (c : deRhamComplex.Closed (Z' ∩ {y | 0 < y t}) k ω) : ∃ φ ψ, deRhamComplex.Closed Z (k - 1) φ ∧ deRhamComplex.Closed Z (k - 2) ψ ∧
    deRhamComplex.Exact (Z' ∩ {y | 0 < y t}) k (ω - (AlexanderSpanierDeRhamCochain.map f φ * AlexanderSpanierDeRhamCochain.radialCocycle r t + AlexanderSpanierDeRhamCochain.map f ψ * AlexanderSpanierDeRhamCochain.top r t)) := by
  obtain ⟨η, ch, eq, z⟩ := isSoft_deRham.exists_extend ⟨_, isOpen_lt continuous_const (Pt.continuous_val t), rfl⟩ c.1
  have c' := isSoft_deRham.closed_extend inter_subset_left ⟨ch, fun y m => by simpa [d_eq] using sub_mem (c.2 y m) (AlexanderSpanierDeRhamCochain.null_D (eq y m))⟩ z
  obtain ⟨ρ, hρ, -, n⟩ := h.bound hr c'.1
  obtain ⟨b, hb, e⟩ := (h.exact_on_closedDisc hρ c' n).2
  have e (y m l) : st y (AlexanderSpanierDeRhamCochain.D b) = st y η := (st_eq.2 (e y ⟨m, l⟩)).symm
  obtain ⟨K, le, cp, n'⟩ := ch.supp
  obtain ⟨δ, d0, hδ⟩ := cp.exists_forall_le' (Pt.continuous_val t).continuousOn fun _ m => (le m).2
  obtain ⟨ε, e0, lt⟩ := exists_between (lt_min d0 (h.pos ρ hρ)); rw [lt_min_iff] at lt
  have n' (y : Pt p S) (m) (l : y t ≤ ε) := null_iff.1 (n' y ⟨m, fun k => lt.1.not_ge ((hδ y k).trans l)⟩)
  refine gen_cut (V := Z' ∩ {y | y t ∈ uIcc ρ ε}) (ring_in.mono subset_rfl (inter_subset_inter_left _ inter_subset_left))
    (fun y m => ⟨m.1, (lt_min (h.pos ρ hρ) e0).trans_le m.2.1⟩) (SoftComplexes.chain_res hb (closedIn isClosed_Icc fun _ m => m.2.trans (max_le le_rfl lt.2.le))) c.deg (fun y m => ?_) ?_
  · rw [st_eq.2 (eq y m)]
    rcases lt_trichotomy (y t) ρ with l | l | l
    · rcases le_or_gt (y t) ε with g | g
      exacts [by simp [e y m.1 l.le, n' y m g], by simp [e y m.1 l.le, st_in l, st_out g]]
    exacts [by simp [e y m.1 l.le, n y m.1 l.ge], by simp [st_out l, st_out (lt.2.trans l), n y m.1 l.le]]
  rw [map_sub, mul_sub]
  exact sub_mem (h.mul_rim_mem_gen hr hρ inter_subset_left (fun _ => And.intro) ⟨SoftComplexes.chain_res hb circle, fun y m => null_iff.2 ((e y m.1 m.2.le).trans (n y m.1 m.2.ge))⟩)
    (h.mul_rim_mem_gen hr (h.lower ρ hρ ⟨e0, lt.2⟩) inter_subset_left (fun _ => And.intro) ⟨SoftComplexes.chain_res hb (closedIn (isClosed_singleton (x := ε)) (by simpa using lt.2.le)),
      fun y m => null_iff.2 ((e y m.1 (m.2.le.trans lt.2.le)).trans (n' y ⟨m.1, e0.trans_le m.2.ge⟩ m.2.le))⟩)
end IsLine
end ArtinSoluble.L.BerkovichSpaces
