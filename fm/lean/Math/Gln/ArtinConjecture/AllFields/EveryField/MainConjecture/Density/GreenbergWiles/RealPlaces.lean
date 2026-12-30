import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.PoitouTate.GlobalDuality
import Gln.ArtinConjecture.SolubleLayers.ClassicalTheorems.PoitouTate
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.PoitouTate.GreenbergWiles.TotallyReal
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFields.EF.MC.ParallelDensity.GreenbergWilesCount
open ArtinSoluble ArtinSoluble.PoitouTate₃ Filter

variable {p : ℕ} [Fact p.Prime] {M M' A ι : Type} [AddCommGroup M] [AddCommGroup M'] [AddCommGroup A] [Fintype ι]
  {K : LimitField p} {S : Set (Place p)} {v : ι → Place p} {ρ : 𝔾 p → M →+ M} {ρ' : 𝔾 p → M' →+ M'} {B : M →+ M' →+ A}

theorem ev_aLevel (odd : p ≠ 2) (hS : IsLevel K S) (hv : IsReps K S v) :
    ∀ᶠ i in ApproximationUltrafilter p, ALevel p (fld K.toSubgroup i) fun k => pl (v k) i := by
  refine eventually_approximationUltrafilter_of <| (ev_le K).mono fun N l => ?_
  have h2 : ∀ᶠ m in NatHyperfilter, ∀ a b, (∃ g ∈ fld K.toSubgroup (N, m), g • placeSeq N (v a) m = placeSeq N (v b) m) → a = b :=
    eventually_all.2 fun a => eventually_all.2 fun b => Ultrafilter.eventually_imp.2 fun h =>
      let ⟨g, hg, e⟩ := exists_smul_eq_of_eventually_placeSeq l h; .of_forall fun _ => hv.inj a b g hg e
  have h3 : ∀ᶠ m in NatHyperfilter, ∀ w : QPlace, w.char = p → ∃ a, ∃ g ∈ fld K.toSubgroup (N, m), g • placeSeq N (v a) m = w :=
    los fun u => Ultrafilter.eventually_imp.2 fun h => by
      obtain ⟨a, h⟩ := hv.surj (Place.ofSeq p u) (hS.pPlaces_subset ((Place.char_ofSeq u).trans (Germ.coe_eq.2 h)))
      exact ((orbit_seq l _ _).2 h).mono fun _ h => ⟨a, h⟩
  filter_upwards [h2, h3] with m h2 h3
  exact ⟨isOpen_fld _ _, .inr odd, fun a b g hg e => h2 a b ⟨g, hg, e⟩, h3⟩

attribute [local irreducible] ApproximationUltrafilter sec fld pl numberFieldLocalInvariant limitLocalInvariant

theorem wilesR [DecidableEq ι] (odd : p ≠ 2) (hS : IsLevel K S) (hv : IsReps K S v) (d : PoitouTate₃.IsDual (epsL p) K ρ ρ' B)
    (u : Triv ρ (Out K v)) (u' : Triv ρ' (Out K v)) (Z : Finset ι) {R : ℕ}
    (har : ∀ᶠ i in ApproximationUltrafilter p, GreenbergWiles₃.ar (fld K.toSubgroup i) (GreenbergWiles₃.res (fld K.toSubgroup i) fun x => ρ' (sec i x)) = R) :
    (Nat.card (resSet K.toSubgroup (SelmerCocycles₃ ρ K (Out K v) (fun k => (v k).D ⊓ K) Z)) * ∏ k ∈ Z, Nat.card (H0 ρ ((v k).D ⊓ K))) *
      Nat.card M ^ (∑ k ∈ Z, Dual.pDeg K (v k)) * R = Nat.card M ^ K.toSubgroup.index *
      (Nat.card (resSet K.toSubgroup (SelmerCocycles₃ ρ' K (Out K v) (fun k => (v k).D ⊓ K) Zᶜ)) * ∏ k ∈ Zᶜ, Nat.card (H0 ρ' ((v k).D ⊓ K))) := by
  have deg : ∑ k ∈ Z, Dual.pDeg K (v k) + ∑ k ∈ Zᶜ, Dual.pDeg K (v k) = K.toSubgroup.index := by
    classical
    obtain ⟨u, hu⟩ := QPlace.exists_char_eq (Fact.out : p.Prime)
    have e : ∀ w, w ∈ (Place.ofQ p u).prime ⊤ ↔ w ∈ pPlaces p := fun w => by
      simp only [Place.prime, Set.mem_setOf_eq, Subgroup.mem_top, true_and, ← Place.char_eq_iff, Place.ofQ, Place.char_ofSeq, hu]
      exact eq_comm
    have := IsReps.sum_relIndex (L := K) (w := Place.ofQ p u) le_top (v := fun k : {k // v k ∈ pPlaces p} => v k)
      ⟨fun k => (e _).2 k.2, fun w hw => by
        obtain ⟨k, g, hg, rfl⟩ := hv.surj w (hS.pPlaces_subset ((e w).1 hw))
        exact ⟨⟨k, Place.smul_mem_pPlaces.1 ((e _).1 hw)⟩, g, hg, rfl⟩, fun a b g hg h => Subtype.ext (hv.inj _ _ g hg h)⟩
    rw [Finset.sum_add_sum_compl, ← Subgroup.relIndex_top_right, ← this]
    simp only [inf_top_eq, Dual.pDeg, ← Finset.sum_filter]
    exact Finset.sum_subtype _ (by simp) _
  have t := sub_fld K
  have s := sub_out K v
  have := d.1.1
  have pos : ∀ H, 0 < Nat.card (H0 ρ H) := fun H => have : Nonempty (H0 ρ H) := ⟨0, fun _ _ => map_zero _⟩; Nat.card_pos
  refine of_eventually_approximationUltrafilter p ?_
  filter_upwards [ev_aLevel odd hS hv, ev_isDual t d.1.sm.app d.2.sm.app d,
    (tr_all (U := fun _ => ⊤) s (fun _ _ _ => trivial) d.1.sm.app fun f => ∀ m, f m = m).1 u,
    (tr_all (U := fun _ => ⊤) s (fun _ _ _ => trivial) d.2.sm.app fun f => ∀ m, f m = m).1 u',
    ev_card t s (fun _ _ h => h.1) d.1 (fun k => sub_loc K (v k)) Z (bdd_global K v),
    ev_card t s (fun _ _ h => h.1) d.2 (fun k => sub_loc K (v k)) Zᶜ (bdd_global K v),
    ev_H0 t d.1.sm.app, ev_H0 t d.2.sm.app, eventually_all.2 fun k => ev_H0 (sub_loc K (v k)) d.1.sm.app,
    eventually_all.2 fun k => ev_H0 (sub_loc K (v k)) d.2.sm.app, eventually_all.2 fun k => ev_pDeg K (v k),
    (sub_fld ⊤).relIndex K, har] with i q d u u' c c' g g' l l' dg ix ha
  rw [OpenSubgroup.toSubgroup_top, fld_top, Subgroup.relIndex_top_right, Subgroup.relIndex_top_right] at ix
  obtain ⟨inv, b⟩ := ClassicalResults.brauer p
  have W := b.base.greenberg_wiles_formula q d u Z (b.count q d u)
  have a := numClasses_selmer_mul_card d.1 u (fun k => (pl (v k) i).D ⊓ fld K i) Z
  have b := numClasses_selmer_mul_card d.2 u' (fun k => (pl (v k) i).D ⊓ fld K i) Zᶜ
  rw [c, g] at a
  rw [c', g', d.card_eq] at b
  simp only [fun k => ClassicalResults.localEuler (isOpen_fld K.toSubgroup i) (pl (v k) i) (d.mono inf_le_right), g, g', l, l', dg, ix, ha,
    Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum] at W
  rw [← Finset.prod_mul_prod_compl Z] at W
  have := d.2.1
  have : Nonempty (H0 ρ' K.toSubgroup) := ⟨0, fun _ _ => map_zero _⟩
  have arith : ∀ {x x' m y y' g g' r r₁ r' e e₁ f A : ℕ}, x * m = y * g → x' * m = y' * g' →
      x * g' * A * (r * r₁) = x' * g * (r₁ * r' * m ^ e₁) → e + e₁ = f → 0 < g → 0 < g' → 0 < r₁ → 0 < m →
      y * r * m ^ e * A = m ^ f * (y' * r') := fun {x x' m y y' g g' r r₁ r' e e₁ f A} a b W d _ _ _ _ => by
    refine Nat.eq_of_mul_eq_mul_right (m := g * g' * r₁ * m) (by positivity) ?_
    calc _ = (y * g) * g' * r * r₁ * m ^ e * A * m := by ring
      _ = (x * g' * A * (r * r₁)) * m * m ^ e * m := by rw [← a]; ring
      _ = (x' * m) * g * r₁ * r' * m ^ (e + e₁) * m := by rw [W]; ring
      _ = _ := by rw [b, ← d]; ring
  exact arith a b W deg (pos _) Nat.card_pos (Finset.prod_pos fun _ _ => pos _) Nat.card_pos

end ArtinAllFields.EF.MC.ParallelDensity.GreenbergWilesCount
