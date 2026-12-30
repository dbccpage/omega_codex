import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.Tower
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.Tower.SmoothCochains
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.Inflation.CocycleRelation
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.LimitFields.Basic
namespace ArtinSoluble.R.Local
open DiscreteCohomology Setting
variable {p : ℕ} [Fact p.Prime] {D : Setting p} {T : D.Tower} {Pb : Set (Place p)} {B : D.Layer}

theorem exists_global_char (A : Type) {k : Type} [CommRing A] [AddCommGroup k] [Module A k] (hk : ∀ x : k, p • x = 0)
    (hB : T.Bot B) (hPb : Pb ⊆ pPlaces p) (st : IsStable D.K Pb) (f : Place p → D.GK → k)
    (mul : ∀ v ∈ Pb, ∀ a b : D.GK, (a : 𝔾 p) ∈ v.D ⊓ B.U → (b : 𝔾 p) ∈ v.D ⊓ B.U → f v (a * b) = f v a + f v b)
    (sm : ∀ v ∈ Pb, ∀ᶠ a : D.GK in nhds 1, (a : 𝔾 p) ∈ v.D ⊓ B.U → f v a = 0)
    (inv : ∀ v ∈ Pb, ∀ a g : D.GK, (a : 𝔾 p) ∈ v.D ⊓ B.U → (g : 𝔾 p) ∈ B.U → (g : 𝔾 p) ∈ D.K1 →
      f ((g : 𝔾 p) • v) (g * a * g⁻¹) = f v a) :
    ∃ B', T.Ext (pPlaces p) B B' ∧ ∃ ψ ∈ B'.chars A k, ∀ v ∈ Pb, ∀ a : D.GK, (a : 𝔾 p) ∈ v.D ⊓ B.U → ψ a = f v a := by
  classical
  let ρ : Representation A D.GK (ZMod p → k) :=
    { toFun g := LinearMap.funLeft _ _ (D.act (g⁻¹ : D.GK))
      map_one' := by ext; simp
      map_mul' a b := LinearMap.ext fun m => funext fun j => congrArg m (by
        rw [mul_inv_rev]; exact D.act_mul (D.K_le_F b⁻¹.2) (D.K_le_F a⁻¹.2) j) }
  have hρ : ∀ g m j, ρ g m j = m (D.act (g⁻¹ : D.GK) j) := fun _ _ _ => rfl
  have ρ1 : ∀ g : D.GK, (g : 𝔾 p) ∈ D.K1 → ∀ m, ρ g m = m := fun g hg m => funext fun j =>
    congrArg m (D.act_K1 (inv_mem hg) j)
  have ρD : ∀ v ∈ pPlaces p, ∀ g : D.GK, (g : 𝔾 p) ∈ v.D → ∀ m, ρ g m = m := fun v hv g hg =>
    ρ1 g (D.K1_split v hv ⟨hg, D.K_le_F g.2⟩)
  clear_value ρ
  have mod : T.IsModule ρ := ⟨fun m => ⟨1, funext fun j => by rw [pow_one]; exact hk _⟩,
    fun m => ⟨_, hB.over_K1.mem, fun g hg => ρ1 g hg.2 m⟩⟩
  have : ∀ j, ∃ s : D.GK, (s : 𝔾 p) ∈ B.U ∧ D.rot s = -j := fun j => by
    obtain ⟨g, hg, e⟩ := T.exists_mem_H_rot (-j)
    exact ⟨⟨g, B.le_K (Setting.Tower.mem_H.1 hg B hB)⟩, Setting.Tower.mem_H.1 hg B hB, e⟩
  choose s sB rs using this
  have cj : ∀ (g : D.GK) {v : Place p} {a : D.GK}, (a : 𝔾 p) ∈ v.D ⊓ B.U →
      ((g * a * g⁻¹ : D.GK) : 𝔾 p) ∈ ((g : 𝔾 p) • v).D ⊓ B.U := fun g _ _ ha =>
    ⟨Place.conj_mem_D_smul.2 ha.1, B.conj_mem _ (D.setting_le_conjugationFixedField g.2) _ ha.2⟩
  have rm : ∀ g h : D.GK, (g : 𝔾 p) ∈ B.U → D.rot (g * h : D.GK) = D.rot g + D.rot h := fun g h hg =>
    D.rot_mul_Kω (B.le_Kω hg) (D.K_le_F h.2)
  let x : Place p → D.GK → ZMod p → k := fun v =>
    if v ∈ Pb then fun a j => f ((s j : 𝔾 p) • v) (s j * a * (s j)⁻¹) else 0
  have hx : ∀ v ∈ Pb, ∀ a j, x v a j = f ((s j : 𝔾 p) • v) (s j * a * (s j)⁻¹) := fun v hv => by simp [x, hv]
  have x0 : ∀ v ∉ Pb, x v = 0 := fun v hv => if_neg hv
  clear_value x
  have any : ∀ v ∈ Pb, ∀ (a g : D.GK) j, (a : 𝔾 p) ∈ v.D ⊓ B.U → (g : 𝔾 p) ∈ B.U → D.rot g = -j →
      x v a j = f ((g : 𝔾 p) • v) (g * a * g⁻¹) := fun v hv a g j ha hg e => by
    obtain ⟨u, rfl⟩ := mul_right_surjective (s j) g
    have hu : (u : 𝔾 p) ∈ B.U := (B.U.toSubgroup.mul_mem_cancel_right (sB j)).1 hg
    rw [rm _ _ hu, rs, add_eq_right] at e
    rw [hx v hv, ← inv _ (st _ (s j).2 v hv) _ u (cj _ ha) hu (D.mem_K1.2 ⟨B.le_Kω hu, e⟩)]
    simp [mul_assoc, mul_smul]
  obtain ⟨B', e, h, hh, H⟩ := mod.exists_global hB x (fun v hp => by
    by_cases hv : v ∈ Pb
    swap; rw [x0 v hv]; exact zero_mem _
    have add : ∀ a b : D.GK, (a : 𝔾 p) ∈ v.D ⊓ B.U → (b : 𝔾 p) ∈ v.D ⊓ B.U → x v (a * b) = x v a + x v b := by
      intro a b ha hb; funext j
      simp only [Pi.add_apply, hx v hv]
      rw [← mul _ (st _ (s j).2 v hv) _ _ (cj _ ha) (cj _ hb), conj_mul]
    obtain ⟨U, hU⟩ := LayerTower.exists_sub_nhds (Filter.eventually_all.2 fun j =>
      ((IsTopologicalGroup.continuous_conj (s j)).tendsto' 1 1 (by simp)).eventually (sm _ (st _ (s j).2 v hv)))
    refine ⟨⟨U, fun a u ha hu h => ?_⟩, fun a b ha hb => by rw [ρD v hp a ha.1, add a b ha hb]⟩
    rw [add a u ha hu, add_eq_left]; funext j
    rw [hx v hv]; exact hU u h j (cj _ hu)) (fun v hp g hg => ⟨0, fun a ha => by
    by_cases hv : v ∈ Pb
    swap; simp [x0 v hv, x0 _ (mt (st.smul_mem_iff g.2).1 hv)]
    rw [map_zero, sub_zero, Pi.sub_apply, sub_eq_zero]; funext j
    have h1 := rm g g⁻¹ hg
    rw [mul_inv_cancel, Subgroup.coe_one, D.rot_one] at h1
    rw [hρ, any v hv _ (s j * g) _ (by simpa using cj g⁻¹ ha) (B.U.mul_mem (sB j) hg) (by
      rw [rm _ _ (sB j), rs, D.act_Kω (g := (g⁻¹ : D.GK)) (B.le_Kω (inv_mem hg))]; linear_combination -h1),
      hx _ (st _ g.2 v hv)]
    simp [mul_assoc, mul_smul]⟩)
  refine ⟨B', e, fun g => h g 0, ⟨⟨(hh.1.1.comp₂ hh.1.1 fun m _ => m 0).anti inf_le_left, fun a b ha hb => ?_⟩,
    fun w hw g hg hg' => congrFun (hh.2 w hw g hg hg'.1) 0⟩, fun v hv a ha => ?_⟩
  · simp [hh.1.2 a b ha.1 hb.1, ρ1 a ha.2]
  · obtain ⟨m, hm⟩ := H v (hPb hv)
    have := hm a ha
    rw [ρD v (hPb hv) a ha.1, sub_self, Pi.sub_apply, sub_eq_zero] at this
    simpa [this] using any v hv a 1 0 ha (one_mem _) (by simp)

end ArtinSoluble.R.Local
