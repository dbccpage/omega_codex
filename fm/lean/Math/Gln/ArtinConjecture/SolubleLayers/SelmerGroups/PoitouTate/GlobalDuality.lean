import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.PoitouTate.LocalDuality
noncomputable section
namespace ArtinSoluble.PoitouTate₃
open Filter
variable {p : ℕ} [Fact p.Prime] {M M' A ι : Type} [AddCommGroup M] [AddCommGroup M'] [AddCommGroup A] [Fintype ι]
  {K : LimitField p} {S : Set (Place p)} {v : ι → Place p} {ρ : 𝔾 p → M →+ M} {ρ' : 𝔾 p → M' →+ M'} {B : M →+ M' →+ A}
  {c : 𝔾 p → 𝔾 p → M}

attribute [local irreducible] ApproximationUltrafilter sec fld pl numberFieldLocalInvariant limitLocalInvariant

section
variable {H : Subgroup (𝔾 p)} {U : Idx p → Subgroup GQ} {J : Set (𝔾 p)} {JJ : Idx p → Set GQ}
  (t : ApproximatesSubgroup H U) (s : Sub J JJ) (l : ∀ i, JJ i ⊆ U i) (m : IsMod ρ H p)
  (d : ∀ k, ApproximatesSubgroup ((v k).D ⊓ H) fun i => (pl (v k) i).D ⊓ U i) (Z : Finset ι)
include t s l m d

omit [Fintype ι] in
theorem mem_selmer_iff_eventually {f F} (a : ApproximatesOneCochain U f F) : f ∈ SelmerCocycles₃ ρ H J (fun k => (v k).D ⊓ H) Z ↔
    ∀ᶠ i in ApproximationUltrafilter p, F i ∈ SelmerCocycles₃ (fun x => ρ (sec i x)) (U i) (JJ i) (fun k => (pl (v k) i).D ⊓ U i) Z := by
  simp only [SelmerCocycles₃, Set.mem_setOf_eq, eventually_and, eventually_all_finset]
  exact and_congr (tr_z1 t m.sm.app a) (and_congr (tr_all s l a (· = 0)) (forall₂_congr fun k _ => oneCoboundary_iff_eventually (d k) m.sm.app a.inf))

omit [Fintype ι] in
theorem ev_card (b : Bdd U JJ) : ∀ᶠ i in ApproximationUltrafilter p,
    Nat.card (resSet (U i) (SelmerCocycles₃ (fun x => ρ (sec i x)) (U i) (JJ i) (fun k => (pl (v k) i).D ⊓ U i) Z)) =
      Nat.card (resSet H (SelmerCocycles₃ ρ H J (fun k => (v k).D ⊓ H) Z)) := by
  have := m.1
  obtain ⟨N, hN⟩ := b.lev_limit t s l m
  have := (finite_resSet (C := SelmerCocycles₃ ρ H J (fun k => (v k).D ⊓ H) Z) N fun f h => hN f h.1 h.2.1).to_subtype
  choose f hf e using fun x : resSet H (SelmerCocycles₃ ρ H J (fun k => (v k).D ⊓ H) Z) => x.2
  have eq : ∀ {f g : 𝔾 p → M} {F G}, ApproximatesOneCochain U f F → ApproximatesOneCochain U g G → ((∀ a ∈ H, f a = g a) ↔ ∀ᶠ i in ApproximationUltrafilter p, ∀ a ∈ U i, F i a = G i a) :=
    fun a b => tr_all t (fun _ => le_rfl) (a.comp₂ b Prod.mk) fun x => x.1 = x.2
  have h1 := eventually_all.2 fun x => (mem_selmer_iff_eventually t s l m d Z (hf x).1.1.app).1 (hf x)
  have h2 : ∀ᶠ i in ApproximationUltrafilter p, ∀ x y, (∀ a ∈ U i, f x (sec i a) = f y (sec i a)) → x = y :=
    eventually_all.2 fun x => eventually_all.2 fun y => Ultrafilter.eventually_imp.2 fun h => .of_forall fun _ => Subtype.ext <| by
      rw [← e x, ← e y]; exact funext fun a => (eq (hf x).1.1.app (hf y).1.1.app).2 h a a.2
  have h3 : ∀ᶠ i in ApproximationUltrafilter p, ∀ F ∈ SelmerCocycles₃ (fun x => ρ (sec i x)) (U i) (JJ i) (fun k => (pl (v k) i).D ⊓ U i) Z,
      ∃ x, ∀ a ∈ U i, f x (sec i a) = F a := by
    refine los fun F => Ultrafilter.eventually_imp.2 fun h => ?_
    obtain ⟨g, a⟩ := b.up_z1 (F := F) t m m.sm.app (h.mono fun _ h => h.1) (h.mono fun _ h => h.2.1)
    have hg := (mem_selmer_iff_eventually t s l m d Z a).2 h
    exact ((eq (hf ⟨_, g, hg, rfl⟩).1.1.app a).1 fun x hx => congrFun (e ⟨_, g, hg, rfl⟩) ⟨x, hx⟩).mono fun _ h => ⟨_, h⟩
  filter_upwards [h1, h2, h3] with i h1 h2 h3
  refine (Nat.card_eq_of_bijective (fun x => ⟨_, _, h1 x, rfl⟩) ⟨fun x y h => h2 x y fun a ha => congrFun (congrArg Subtype.val h) ⟨a, ha⟩, ?_⟩).symm
  rintro ⟨_, F, hF, rfl⟩
  exact (h3 F hF).imp fun x h => Subtype.ext (funext fun a => h a a.2)
end

theorem ev_pDeg (K : LimitField p) (w : Place p) :
    ∀ᶠ i in ApproximationUltrafilter p, (if (pl w i).char = p then (fld K.toSubgroup i).relIndex (pl w i).D else 0) = Dual.pDeg K w := by
  classical
  filter_upwards [eventually_char_pl_eq_iff_mem_pPlaces w, (sub_D w).relIndex K] with i a b
  exact if_congr a b rfl

theorem eulerL (w : Place p) (d : IsDual (epsL p) (w.D ⊓ K) ρ ρ' B) :
    Nat.card (resSet (w.D ⊓ K) {h | Z1 ρ (w.D ⊓ K) h}) = Nat.card M ^ (1 + Dual.pDeg K w) * Nat.card (H0 ρ' (w.D ⊓ K)) := of_eventually_approximationUltrafilter p <| by
  have s := sub_loc K w
  have := d.1.1
  filter_upwards [ev_card (ι := Empty) (v := Empty.elim) s sub_empty (fun _ => Set.empty_subset _) d.1 (fun k => k.elim) ∅ (bdd_local K w),
    ev_isDual s d.1.sm.app d.2.sm.app d, ev_H0 s d.2.sm.app, ev_pDeg K w] with i a d e g
  have h := numClasses_selmer_mul_card (J := ∅) d.1 (fun _ h => h.elim) Empty.elim ∅
  simp only [SelmerCocycles₃, Set.mem_empty_iff_false, Finset.notMem_empty, false_imp_iff, implies_true, and_true] at a h
  rw [ClassicalResults.localEuler (isOpen_fld _ i) _ d, a, e, g] at h
  have : Nonempty (H0 (fun x => ρ (sec i x)) ((pl w i).D ⊓ fld K i)) := ⟨0, fun _ _ => map_zero _⟩
  exact Nat.eq_of_mul_eq_mul_right Nat.card_pos (h.symm.trans (by ring))

variable (hK : TotallyComplex K.toSubgroup) (hS : IsLevel K S) (hv : IsReps K S v)
include hK hS hv

theorem sum_limitLocalInvariant_eq_zero (t : IsTorsionKilledByPow p M) (z : Z2 (tw (epsL p) M) K.toSubgroup c) (l : IsRightInvariantTwoCochainOn K.toSubgroup (Out K v) c) :
    ∑ k, limitLocalInvariant K (v k) M c = 0 := of_eventually_approximationUltrafilter p <| by
  filter_upwards [ev_qLevel hK hS hv, (tr_z2 (sub_fld K) app_tw z.1.app).1 z,
    (rightInvariantTwoCochainOn_iff_eventually (sub_fld K) (sub_out K v) (fun _ _ h => h.1) z.1.app).1 l,
    eventually_all.2 fun k => ev_inv (w := v k) t (z.mono inf_le_right) z.1.app] with i q z l e
  simpa only [e] using ((sys p).glob q).sum t z l

theorem exists_global_cocycle_of_orthogonal (d : IsDual (epsL p) K ρ ρ' B) (u : Triv ρ (Out K v)) (x : ι → 𝔾 p → M) (hx : ∀ k, Z1 ρ ((v k).D ⊓ K) (x k))
    (h0 : ∀ h', Z1 ρ' K h' → (∀ j ∈ Out K v, h' j = 0) → ∑ k, limitLocalInvariant K (v k) A (cupOneOne B (x k) h') = 0) :
    ∃ h, Z1 ρ K h ∧ (∀ j ∈ Out K v, h j = 0) ∧ ∀ k, OneCoboundary ρ ((v k).D ⊓ K) (h - x k) := by
  have t := sub_fld K
  have s := sub_out K v
  have h1 : ∀ᶠ i in ApproximationUltrafilter p, ∀ h', Z1 (fun x => ρ' (sec i x)) (fld K.toSubgroup i) h' →
      (∀ j ∈ InertiaOutsidePlaces (fld K.toSubgroup i) fun k => pl (v k) i, h' j = 0) →
      ∑ k, numberFieldLocalInvariant p (fld K.toSubgroup i) (pl (v k) i) A (cupOneOne B (fun a => x k (sec i a)) h') = 0 := by
    refine los fun F => Ultrafilter.eventually_imp.2 fun z => Ultrafilter.eventually_imp.2 fun j => ?_
    obtain ⟨f, a⟩ := (bdd_global K v).up_z1 t d.2 d.2.sm.app z j
    have zf := (tr_z1 t d.2.sm.app a).2 z
    filter_upwards [eventually_all.2 fun k => ev_inv d.tors ((hx k).cup (zf.mono inf_le_right) (d.mono inf_le_right).equiv)
      ((hx k).1.app.cup a.inf B)] with i e
    simpa only [e] using h0 f zf ((tr_all s (fun _ _ h => h.1) a (· = 0)).2 j)
  obtain ⟨F, h⟩ := (((ev_qLevel hK hS hv).and <| (ev_isDual t d.1.sm.app d.2.sm.app d).and <|
    ((tr_all (U := fun _ => ⊤) s (fun _ _ _ => trivial) d.1.sm.app fun f => ∀ m, f m = m).1 u).and <|
    (eventually_all.2 fun k => (tr_z1 (sub_loc K (v k)) d.1.sm.app (hx k).1.app).1 (hx k)).and h1).mono
    fun i h => ((sys p).glob h.1).one h.2.1 h.2.2.1 _ h.2.2.2.1 h.2.2.2.2).choice
  obtain ⟨f, a⟩ := (bdd_global K v).up_z1 (F := F) t d.1 d.1.sm.app (h.mono fun _ h => h.1) (h.mono fun _ h => h.2.1)
  exact ⟨f, (tr_z1 t d.1.sm.app a).2 (h.mono fun _ h => h.1), (tr_all s (fun _ _ h => h.1) a (· = 0)).2 (h.mono fun _ h => h.2.1),
    fun k => (oneCoboundary_iff_eventually (sub_loc K (v k)) d.1.sm.app (a.inf.comp₂ (hx k).1.app (· - ·))).2 (h.mono fun _ h => h.2.2 k)⟩

theorem sha_two_vanishes_limitField (d : IsDual (epsL p) K ρ ρ' B) (u : Triv ρ (Out K v))
    (h1 : ∀ h' ∈ SelmerCocycles₃ ρ' K (Out K v) (fun k => (v k).D ⊓ K) Finset.univ, OneCoboundary ρ' K h')
    (z : Z2 ρ K c) (l : IsRightInvariantTwoCochainOn K.toSubgroup (Out K v) c) (b : ∀ k, IsContinuousCoboundary2 ρ ((v k).D ⊓ K) c) :
    ∃ u, IsContinuousCochain1 u ∧ IsRightInvariantOneCochainOn K.toSubgroup (Out K v) u ∧ ∀ a ∈ K.toSubgroup, ∀ b ∈ K.toSubgroup, c a b = d1 ρ u a b := by
  have t := sub_fld K
  have s := sub_out K v
  have h1 : ∀ᶠ i in ApproximationUltrafilter p, ∀ h' ∈ SelmerCocycles₃ (fun x => ρ' (sec i x)) (fld K.toSubgroup i) (InertiaOutsidePlaces (fld K.toSubgroup i) fun k => pl (v k) i)
      (fun k => (pl (v k) i).D ⊓ fld K i) Finset.univ, OneCoboundary (fun x => ρ' (sec i x)) (fld K.toSubgroup i) h' := by
    refine los fun F => Ultrafilter.eventually_imp.2 fun h => ?_
    obtain ⟨f, a⟩ := (bdd_global K v).up_z1 (F := F) t d.2 d.2.sm.app (h.mono fun _ h => h.1) (h.mono fun _ h => h.2.1)
    exact (oneCoboundary_iff_eventually t d.2.sm.app a).1 (h1 f ((mem_selmer_iff_eventually t s (fun _ _ h => h.1) d.2 (fun k => sub_loc K (v k)) _ a).2 h))
  obtain ⟨F, h⟩ := (((ev_qLevel hK hS hv).and <| (ev_isDual t d.1.sm.app d.2.sm.app d).and <|
    ((tr_all (U := fun _ => ⊤) s (fun _ _ _ => trivial) d.1.sm.app fun f => ∀ m, f m = m).1 u).and <| h1.and <|
    ((tr_z2 t d.1.sm.app z.1.app).1 z).and <| ((rightInvariantTwoCochainOn_iff_eventually t s (fun _ _ h => h.1) z.1.app).1 l).and <|
    eventually_all.2 fun k => ev_bd2 (sub_loc K (v k)) d.1.sm.app z.1.app (b k)).mono
    fun i h => ClassicalResults.sha_two_vanishes_of_dual_sha_one h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2.1 h.2.2.2.2.2.2).choice
  obtain ⟨f, a⟩ := (bdd_global K v).up (F := F) d.1 d.1.sm.app z.1.app h
  exact ⟨f, a.1, (rightInvariantOneCochainOn_iff_eventually t s (fun _ _ h => h.1) a).2 (h.mono fun _ h => h.2.1),
    (tr_eq2 t z.1.app (a.d1 d.1.sm.app)).2 (h.mono fun _ h => h.2.2)⟩

theorem wilesL [DecidableEq ι] (d : IsDual (epsL p) K ρ ρ' B) (u : Triv ρ (Out K v)) (u' : Triv ρ' (Out K v)) (Z : Finset ι) :
    (Nat.card (resSet K.toSubgroup (SelmerCocycles₃ ρ K (Out K v) (fun k => (v k).D ⊓ K) Z)) * ∏ k ∈ Z, Nat.card (H0 ρ ((v k).D ⊓ K))) *
      Nat.card M ^ (∑ k ∈ Z, Dual.pDeg K (v k)) = Nat.card M ^ (K.toSubgroup.index / 2) *
      (Nat.card (resSet K.toSubgroup (SelmerCocycles₃ ρ' K (Out K v) (fun k => (v k).D ⊓ K) Zᶜ)) * ∏ k ∈ Zᶜ, Nat.card (H0 ρ' ((v k).D ⊓ K))) := by
  have deg : ∑ k ∈ Z, Dual.pDeg K (v k) + ∑ k ∈ Zᶜ, Dual.pDeg K (v k) = K.toSubgroup.index / 2 * 2 := by
    classical
    have ev : 2 ∣ K.toSubgroup.index := by
      by_contra h
      have := Fintype.ofFinite (𝔾 p ⧸ K.toSubgroup)
      rw [Subgroup.index, Nat.card_eq_fintype_card] at h
      obtain ⟨⟨g⟩, e⟩ := Equiv.Perm.exists_fixed_point_of_prime (n := 1) h (σ := MulAction.toPermHom _ _ (complexConjugation p))
        (by rw [← map_pow, pow_one, sq, complexConjugation_sq₂, map_one])
      exact hK g⁻¹ (by rw [inv_inv, mul_assoc]; exact QuotientGroup.eq.1 e.symm)
    obtain ⟨u, hu⟩ := QPlace.exists_char_eq (Fact.out : p.Prime)
    have e : ∀ w, w ∈ (Place.ofQ p u).prime ⊤ ↔ w ∈ pPlaces p := fun w => by
      simp only [Place.prime, Set.mem_setOf_eq, Subgroup.mem_top, true_and, ← Place.char_eq_iff, Place.ofQ, Place.char_ofSeq, hu]
      exact eq_comm
    have := IsReps.sum_relIndex (L := K) (w := Place.ofQ p u) le_top (v := fun k : {k // v k ∈ pPlaces p} => v k)
      ⟨fun k => (e _).2 k.2, fun w hw => by
        obtain ⟨k, g, hg, rfl⟩ := hv.surj w (hS.pPlaces_subset ((e w).1 hw))
        exact ⟨⟨k, Place.smul_mem_pPlaces.1 ((e _).1 hw)⟩, g, hg, rfl⟩, fun a b g hg h => Subtype.ext (hv.inj _ _ g hg h)⟩
    rw [Finset.sum_add_sum_compl, Nat.div_mul_cancel ev, ← Subgroup.relIndex_top_right, ← this]
    simp only [inf_top_eq, Dual.pDeg, ← Finset.sum_filter]
    exact Finset.sum_subtype _ (by simp) _
  have t := sub_fld K
  have s := sub_out K v
  have := d.1.1
  have pos : ∀ H, 0 < Nat.card (H0 ρ H) := fun H => have : Nonempty (H0 ρ H) := ⟨0, fun _ _ => map_zero _⟩; Nat.card_pos
  refine of_eventually_approximationUltrafilter p ?_
  filter_upwards [ev_qLevel hK hS hv, ev_isDual t d.1.sm.app d.2.sm.app d,
    (tr_all (U := fun _ => ⊤) s (fun _ _ _ => trivial) d.1.sm.app fun f => ∀ m, f m = m).1 u,
    (tr_all (U := fun _ => ⊤) s (fun _ _ _ => trivial) d.2.sm.app fun f => ∀ m, f m = m).1 u',
    ev_card t s (fun _ _ h => h.1) d.1 (fun k => sub_loc K (v k)) Z (bdd_global K v),
    ev_card t s (fun _ _ h => h.1) d.2 (fun k => sub_loc K (v k)) Zᶜ (bdd_global K v),
    ev_H0 t d.1.sm.app, ev_H0 t d.2.sm.app, eventually_all.2 fun k => ev_H0 (sub_loc K (v k)) d.1.sm.app,
    eventually_all.2 fun k => ev_H0 (sub_loc K (v k)) d.2.sm.app, eventually_all.2 fun k => ev_pDeg K (v k),
    (sub_fld ⊤).relIndex K] with i q d u u' c c' g g' l l' dg ix
  rw [OpenSubgroup.toSubgroup_top, fld_top, Subgroup.relIndex_top_right, Subgroup.relIndex_top_right] at ix
  have W := ClassicalResults.greenberg_wiles_formula q d u Z
  have a := numClasses_selmer_mul_card d.1 u (fun k => (pl (v k) i).D ⊓ fld K i) Z
  have b := numClasses_selmer_mul_card d.2 u' (fun k => (pl (v k) i).D ⊓ fld K i) Zᶜ
  rw [c, g] at a
  rw [c', g', d.card_eq] at b
  simp only [fun k => ClassicalResults.localEuler (isOpen_fld K.toSubgroup i) (pl (v k) i) (d.mono inf_le_right), g, g', l, l', dg, ix,
    Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum] at W
  rw [← Finset.prod_mul_prod_compl Z] at W
  have := d.2.1
  have : Nonempty (H0 ρ' K.toSubgroup) := ⟨0, fun _ _ => map_zero _⟩
  have arith : ∀ {x x' m y y' g g' r r₁ r' e e₁ f : ℕ}, x * m = y * g → x' * m = y' * g' →
      x * g' * m ^ f * (r * r₁) = x' * g * (r₁ * r' * m ^ e₁) → e + e₁ = f * 2 → 0 < g → 0 < g' → 0 < r₁ → 0 < m →
      y * r * m ^ e = m ^ f * (y' * r') := fun {x x' m y y' g g' r r₁ r' e e₁ f} a b W d _ _ _ _ => by
    refine Nat.eq_of_mul_eq_mul_right (m := g * g' * r₁ * m ^ f) (by positivity) ?_
    calc _ = (y * g) * g' * m ^ f * (r * r₁) * m ^ e := by ring
      _ = (x * g' * m ^ f * (r * r₁)) * m * m ^ e := by rw [← a]; ring
      _ = (x' * m) * g * r₁ * r' * m ^ (e + e₁) := by rw [W]; ring
      _ = _ := by rw [b, d]; ring
  exact arith a b W deg (pos _) Nat.card_pos (Finset.prod_pos fun _ _ => pos _) Nat.card_pos

end ArtinSoluble.PoitouTate₃
