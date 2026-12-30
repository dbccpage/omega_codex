import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.StrictSystems.Frame
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Representations.Basic

namespace ArtinSoluble.R.ShapiroX
open Setting Topology

variable {p : ℕ} [Fact p.Prime] {D : Setting p} [D.Strict] {B : D.Layer} {R k : Type} [CommRing R] [AddCommGroup k] [Module R k]

variable (B) in
noncomputable def up : B.U.toSubgroup →* D.GK := Subgroup.inclusion B.le_K

theorem isOpenEmbedding_up : IsOpenEmbedding (up B) :=
  IsOpenEmbedding.inclusion (s := (B.U : Set (𝔾 p))) (t := (D.K : Set (𝔾 p))) B.le_K
    (B.U.isOpen.preimage continuous_subtype_val)

def rt (g : B.U.toSubgroup) : ZMod p := D.rot g

@[simp] theorem additiveMap_mul (g h : B.U.toSubgroup) : rt (g * h) = rt g + rt h :=
  D.rot_mul_Kω (B.le_Kω g.2) (D.K_le_F (B.le_K h.2))

@[simp] theorem additiveMap_one₂ : rt (1 : B.U.toSubgroup) = 0 := D.rot_one

@[simp] theorem additiveMap_inv₂ (g : B.U.toSubgroup) : rt g⁻¹ = -rt g := by
  rw [eq_neg_iff_add_eq_zero, ← additiveMap_mul, inv_mul_cancel, additiveMap_one₂]

theorem forall_mem {P : D.GK → Prop} : (∀ g ∈ B.sub ⊓ D.basisVectorStabilizer, P g) ↔ ∀ g, rt g = 0 → P (up B g) :=
  ⟨fun h g e => h _ ⟨g.2, e⟩, fun h g e => h ⟨g, e.1⟩ e.2⟩

theorem exists_section (hB : B.Abelian) : ∃ s : ZMod p → B.U.toSubgroup, s 0 = 1 ∧ ∀ j, rt (s j) = j := by
  choose s h1 h2 _ using hB.exists_rot
  refine ⟨fun j => if j = 0 then 1 else ⟨s j, h1 j⟩, if_pos rfl, fun j => ?_⟩
  beta_reduce
  split_ifs with h
  exacts [by rw [h, additiveMap_one₂], h2 j]

theorem cobd_iff {π : Representation R B.U.toSubgroup (ZMod p → k)} (hπ : ∀ g x j, π g x j = x (j - rt g))
    (hB : B.Abelian) {J c} (hc : IsContCocycle R π J c) : (∃ y, ∀ g, c g = π g y - y) ↔ ∀ g, rt g = 0 → c g 0 = 0 := by
  refine ⟨fun ⟨y, hy⟩ g hg => by simp [hy, hπ, hg], fun h => ?_⟩
  obtain ⟨s, -, hs⟩ := exists_section hB
  have h1 (g) : c g 0 = c (s (rt g)) 0 := by
    have e : rt (g * (s (rt g))⁻¹) = 0 := by simp [hs]
    have := congrFun (hc.mul (g * (s (rt g))⁻¹) (s (rt g))) 0
    rwa [inv_mul_cancel_right, Pi.add_apply, hπ, h _ e, e, sub_zero, zero_add] at this
  refine ⟨fun j => c (s (-j)) 0, fun g => funext fun j => ?_⟩
  have := congrFun (hc.mul (s (-j)) g) 0
  rw [h1, Pi.add_apply, hπ, additiveMap_mul, hs, neg_add_eq_sub] at this
  simp [hπ, this]

variable {n : ℕ} (lam : ℤ_[p]ˣ) {B : D.Adm n}

theorem isH1_iff {f : D.GK → k} : (D.frame n lam).IsH1 B f ↔
    (∀ g, rt g = 0 → ∀ h, rt h = 0 → f (up B.L (g * h)) = f (up B.L g) + f (up B.L h)) ∧
      (∀ᶠ g in 𝓝 1, f (up B.L g) = 0) ∧ ∀ g ∈ inertiaOff B.L.U.toSubgroup (pPlaces p), f (up B.L g) = 0 := by
  constructor
  · rintro ⟨⟨hm, U, hU, h0⟩, hu⟩
    refine ⟨fun g a h b => hm (up _ g) ⟨g.2, a⟩ (up _ h) ⟨h.2, b⟩, ?_, fun g ⟨w, hw, hg⟩ =>
      hu _ ⟨g.2, (D.mem_K1.1 (D.K1_unram w ⟨hg, D.K_le_F (B.L.le_K g.2)⟩)).2⟩ ⟨w, hw, hg⟩⟩
    filter_upwards [(isOpenEmbedding_up (B := B.L)).continuous.tendsto' 1 1 (map_one _) hU,
      (D.K1.isOpen.preimage (continuous_subtype_val (p := (· ∈ B.L.U.toSubgroup)))).mem_nhds
        (x := (1 : B.L.U.toSubgroup)) D.K1.one_mem] with g a b
    exact h0 _ ⟨g.2, (D.mem_K1.1 b).2⟩ a
  · rintro ⟨hm, h0, hu⟩
    refine ⟨⟨forall_mem.2 fun g a => forall_mem.2 (hm g a), {g | f g = 0}, ?_, fun _ _ h => h⟩,
      forall_mem.2 fun g _ => hu g⟩
    rw [← map_one (up B.L), ← isOpenEmbedding_up.map_nhds_eq]
    exact h0

theorem exists_cocycle {π : Representation R B.L.U.toSubgroup (ZMod p → k)} (hπ : ∀ g x j, π g x j = x (j - rt g))
    (hB : B.L.Abelian) {f : D.GK → k} (hf : (D.frame n lam).IsH1 B f) :
    ∃ c, IsContCocycle R π (inertiaOff _ (pPlaces p)) c ∧ ∀ g, rt g = 0 → c g 0 = f (up B.L g) := by
  obtain ⟨hm, h0, hu⟩ := (isH1_iff lam).1 hf
  obtain ⟨s, s0, hs⟩ := exists_section hB
  let c (g : B.L.U.toSubgroup) (j) := f (up B.L ((s j)⁻¹ * g * s (j - rt g)))
  have mul (g h) : c (g * h) = c g + π g (c h) := funext fun j => by
    rw [Pi.add_apply, hπ]
    refine Eq.trans (congrArg (fun x => f (up B.L x)) ?_) (hm _ (by simp [hs]) _ (by simp [hs]))
    rw [additiveMap_mul, sub_sub]; group
  have hK1 (g : B.L.U.toSubgroup) (h : (g : 𝔾 p) ∈ D.K1) (j) : c g j = f (up B.L ((s j)⁻¹ * g * s j)) := by
    simp only [c, show rt g = 0 from (D.mem_K1.1 h).2, sub_zero]
  have near : ∀ᶠ g in 𝓝 1, c g = 0 := by
    simp only [funext_iff, Filter.eventually_all]
    intro j
    filter_upwards [((by fun_prop : Continuous fun g => (s j)⁻¹ * g * s j).tendsto' 1 1 (by simp)).eventually h0,
      (D.K1.isOpen.preimage (continuous_subtype_val (p := (· ∈ B.L.U.toSubgroup)))).mem_nhds
        (x := (1 : B.L.U.toSubgroup)) D.K1.one_mem] with g a b
    exact (hK1 g b j).trans a
  refine ⟨c, ⟨mul, .of_isLocallyConstant ((IsLocallyConstant.iff_eventually_eq _).2 fun g => ?_), ?_⟩,
    fun g hg => by simp [c, hg, s0]⟩
  · filter_upwards [((continuous_const_mul g⁻¹).tendsto' g 1 (inv_mul_cancel g)).eventually near] with a ha
    simpa only [mul_inv_cancel_left, ha, map_zero, add_zero] using mul g (g⁻¹ * a)
  · rintro g ⟨w, hw, hg⟩
    ext j
    rw [hK1 g (D.K1_unram w ⟨hg, D.K_le_F (B.L.le_K g.2)⟩)]
    exact hu _ ⟨(s j : 𝔾 p)⁻¹ • w, by simpa using hw, Place.mem_I_smul.2 (by simpa [mul_assoc] using hg)⟩

end ArtinSoluble.R.ShapiroX
