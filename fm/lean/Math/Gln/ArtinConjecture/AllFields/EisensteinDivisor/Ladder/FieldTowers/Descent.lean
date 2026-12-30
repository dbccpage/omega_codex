import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Ladder.FieldTowers.OneStep
noncomputable section
namespace ArtinAllFields.EisensteinLadder.FieldTowers₂
open ArtinSoluble Gal
open PadicInt (toZMod)
variable {p : ℕ} [hp : Fact p.Prime] {E : ImagQuad p} {F K : Fld E} {S : F.Lev} {N G₀ : Subgroup (𝔾 p)} {γ : 𝔾 p → ℤ_[p]} {k : ℕ} {w : Place p}

theorem inertia_le (hw : w.IsDeep F.G) (op : IsOpen (N : Set (𝔾 p))) {e : ℕ} (exp : ∀ g ∈ F.G, g ^ e ∈ N) (le : K ≤ F) (h : e ∣ ramDeg w F K) :
    w.I ⊓ K.G ≤ N := by
  obtain ⟨τ, hτ⟩ := Place.exists_isTau F.K hw.1.not_mem_pPlaces
  have gen : ∀ g ∈ w.I ⊓ F.G, ∃ j : ℕ, (τ ^ j)⁻¹ * g ∈ K.G ⊓ N := fun g hg => by
    have : g ∈ closure (Set.range (τ ^ · : ℤ → 𝔾 p)) :=
      hτ.I_le hw.1 (Subgroup.zpowers τ).isClosed_topologicalClosure (Subgroup.le_topologicalClosure _ (Subgroup.mem_zpowers τ)) hg
    rw [closure_range_zpow_eq_pow] at this
    obtain ⟨_, m, j, rfl⟩ := mem_closure_iff.1 this {x | x⁻¹ * g ∈ K.G ⊓ N}
      ((K.K.isOpen.inter op).preimage (continuous_inv.mul continuous_const)) (by simp)
    exact ⟨j, m⟩
  intro g hg
  obtain ⟨j, hj⟩ := gen g ⟨hg.1, le hg.2⟩
  obtain ⟨i, rfl⟩ := h.trans ((Place.Aux.cyclic (A := w.I ⊓ F.G) (J := K.G) hτ.1
    (fun a ha b hb => by rw [(Place.IsDeep.commute (K := F.K) hw ⟨w.I_le_D ha.1, ha.2⟩ ⟨w.I_le_D hb.1, hb.2⟩).eq]; simp)
    (fun g hg => (gen g hg).imp fun _ a => a.1) j).1 (Place.Aux.mem hg.2 (Place.Aux.sy hj.1)))
  exact Place.Aux.mem (by rw [pow_mul]; exact N.pow_mem (exp τ hτ.1.2) i) hj.2

namespace Axis
variable (X : Axis S γ)
include X

theorem of_pow_dvd_ramDeg (hN : IsGalPExt p F.G N) (un : UnramOutside F.G N S.set) (h0 : N ≤ G₀) (ker : ∀ g ∈ N, (p : ℤ_[p]) ^ k ∣ γ g) (hk : 0 < k)
    (exp : ∀ g ∈ F.G, g ^ p ^ k ∈ N) (h : Node F γ N K) (eff : ∀ w ∈ S.set, EffacesAtPlace F N k K w) : Descends S γ G₀ k K := by
  have := finiteIndex hN
  induction hn : N.relIndex K.G using Nat.strong_induction_on generalizing K with | _ n ih
  subst hn
  obtain ⟨a, ha, a1⟩ := h.onto
  have wild : ∀ w ∈ pPlaces p, w.D ⊓ K.G ≤ N := fun w hw => (eff w (S.isLevel.pPlaces_subset hw)).1 hw
  by_cases c : K.G ≤ Subgroup.zpowers a ⊔ N
  · refine .done ⟨fun g hg d => h0 ?_, fun w hw g hg => ker g (wild w hw hg), fun w g hg => ker g ?_, fun w hw => (eff w hw).2⟩
    · have := c hg
      rw [← SetLike.mem_coe, Subgroup.coe_mul_of_left_le_normalizer_right _ _ ((Subgroup.zpowers_le.2 (h.le ha)).trans
        ((Subgroup.normal_subgroupOf_iff_le_normalizer hN.le).1 hN.normal))] at this
      obtain ⟨_, ⟨j, rfl⟩, x, hx, rfl⟩ := this
      have e : γ (a ^ j * x) = j • γ a + γ x :=
        (X.add le_rfl (⟨a, h.le ha⟩ ^ j) ⟨x, hN.le hx⟩).trans (congrArg (· + γ x) ((X.add le_rfl).zpow ⟨a, h.le ha⟩ j))
      dsimp only at d ⊢
      rw [e, dvd_add_left (ker x hx), a1, zsmul_one, PadicInt.pow_p_dvd_int_iff] at d
      obtain ⟨i, rfl⟩ := d
      rw [zpow_mul, ← Nat.cast_pow, zpow_natCast]
      exact N.mul_mem (N.zpow_mem (exp a (h.le ha)) i) hx
    · by_cases hw : w ∈ S
      · exact (X.deep w hw).elim (fun t => wild w t ⟨w.I_le_D hg.1, hg.2⟩) fun d => inertia_le d hN.isOpen exp h.le ((eff w hw).2 d.1.not_mem_pPlaces) hg
      · exact un w hw ⟨hg.1, h.le hg.2⟩
  obtain ⟨ψ, f1, f2, f3, f4⟩ := exists_class hN h.le le_sup_right c
  have fN : ∀ g : K.G, ↑g ∈ N → ψ g = 0 := fun g hg => f3 g (Subgroup.mem_sup_right hg)
  obtain ⟨T, l, C⟩ := X.corner h le_rfl (deep_above X.deep h.le) X.alive
    ((S.above h.le).mem_homs_zmod.2 ⟨f1, f2, fun w hw g hg => fN g (un w hw ⟨hg, h.le g.2⟩)⟩) fun w hw g hg => X.star w hw g ⟨hg, h.le g.2⟩
  have drop : ∀ j, ∀ L ≤ K, Node F γ N L → (∀ g : K.G, ↑g ∈ L.G → ψ g - j * toZMod (γ g) = 0) → Descends S γ G₀ k L := fun j L le node van => by
    refine ih _ (IsAdd.relIndex_lt (D' := L.G) (f := fun g : K.G => ψ g - j * toZMod (γ g)) (Submodule.sub_mem _ C.hom (Submodule.smul_mem _ j C.hom')).1
      (fun g hg => ?_) ?_ le van) node (fun w hw => effacesAtPlace_mono (eff w hw) h.le le) rfl
    · rw [fN g hg, toZMod_eq_zero.2 ((dvd_pow_self _ hk.ne').trans (ker g hg))]; ring
    · rcases eq_or_ne j 0 with rfl | hj
      · simpa only [zero_mul, sub_zero] using f4
      · exact ⟨⟨a, ha⟩, by simpa [f3 ⟨a, ha⟩ (Subgroup.mem_sup_left (Subgroup.mem_zpowers a)), a1] using hj⟩
  refine X.aux_fan hN h fun L _ s adv node => ?_
  by_cases! dep : ∃ j, ∀ g : L.G, ψ (Fld.res s.le g) - j * toZMod (γ g) = 0
  · exact dep.elim fun j e => drop j L s.le node fun g hg => e ⟨g, hg⟩
  exact X.fan node (C.res s.le) dep (fun w hw g hg _ => fN _ (wild w hw ⟨hg, s.le g.2⟩))
    (fun w hw => (node.wit w hw).imp fun g a => ⟨a.1, a.2.1, a.2.2, fN _ a.2.2⟩) fun j L' st node' =>
    ⟨fun w hw t _ => .inr ((effacesAtPlace_mono (eff w hw) h.le s.le).2 t), drop j L' (st.le.trans s.le) node' fun g hg => (st.ker ⟨g, st.le hg⟩).1 hg,
      fun w hw g => X.torsion h.le C s hw ((adv w (S.isLevel.pPlaces_subset hw)).wild hw) st.le (Fld.res s.le g)⟩

theorem descends (onto : ∃ g ∈ F.G, γ g = 1) (thin : IsThin S G₀ {g | γ g = 0}) (hk : 0 < k) (exp : ∀ g ∈ F.G, g ^ p ^ k ∈ G₀) :
    Descends S γ G₀ k F := by
  have ad : IsAdd fun g : F.G => PadicInt.toZModPow k (γ g) := fun a b => (congrArg _ (X.add le_rfl a b)).trans (map_add _ _ _)
  obtain ⟨M, op, le, mem⟩ : ∃ M : Subgroup (𝔾 p), IsOpen (M : Set (𝔾 p)) ∧ M ≤ F.G ∧ ∀ g : F.G, ↑g ∈ M ↔ (p : ℤ_[p]) ^ k ∣ γ g := by
    refine ⟨ad.hom.ker.map F.G.subtype, F.K.isOpen.isOpenMap_subtype_val _ (((Qb.isLocallyConstant_toZModPow k).isOpen_fiber 0).preimage (X.cont le_rfl)),
      Subgroup.map_subtype_le _, fun g => (Subgroup.mem_map_iff_mem F.G.subtype_injective).trans ?_⟩
    rw [← Ideal.mem_span_singleton, ← PadicInt.ker_toZModPow]; rfl
  have ex : ∀ g ∈ F.G, g ^ p ^ k ∈ M := fun g hg => (mem (⟨g, hg⟩ ^ p ^ k)).2 ⟨γ g, ((X.add le_rfl).pow ⟨g, hg⟩ _).trans (by simp)⟩
  have zero : ∀ g : F.G, γ g = 0 → ↑g ∈ M := fun g e => (mem g).2 (e ▸ dvd_zero _)
  have hN : IsGalPExt p F.G (G₀ ⊓ M) := thin.galois.inf ⟨op, le, fun g hg u hu => (mem (⟨g, hg⟩ * ⟨u, le hu⟩ * ⟨g, hg⟩⁻¹)).2
    (((mem ⟨u, le hu⟩).1 hu).trans ((X.add le_rfl).conj ⟨g, hg⟩ ⟨u, le hu⟩).symm.dvd), k, ex⟩
  exact advancingStep_induction hN S.set k (fun K => Node F γ (G₀ ⊓ M) K → Descends S γ G₀ k K)
    (fun K eff h => X.of_pow_dvd_ramDeg hN (fun w hw g hg => ⟨thin.unram w hw hg, zero ⟨g, hg.2⟩ ((S.mem_homs_padic.1 X.hom).2.2 w hw _ hg.1)⟩) inf_le_left
      (fun g hg => (mem ⟨g, le hg.2⟩).1 hg.2) hk (fun g hg => ⟨exp g hg, ex g hg⟩) h eff)
    (fun K ih h => X.aux_fan hN h ih) le_rfl ⟨le_rfl, fun w hw => (thin.witness w hw).imp fun g a => ⟨a.1, a.2.1, a.2.2.1, zero g a.2.2.2⟩, onto⟩
end Axis
end ArtinAllFields.EisensteinLadder.FieldTowers₂
