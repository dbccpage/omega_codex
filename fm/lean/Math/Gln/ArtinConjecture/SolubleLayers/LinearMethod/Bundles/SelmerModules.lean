import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Bundles.ShuffleRegularity
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Bundles.Atlas
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.GaloisRepresentations.Selmer.Defs
noncomputable section
namespace ArtinSoluble.L.LagrangianBundles
open Function Charts R.Setting

variable {p : ℕ} [Fact p.Prime] {D : R.Setting p} {X : R.Slice D} [X.Principal] {L B : D.Layer} {Q Q' : Finset D.Probe} {y : D.Pt X.toSliceRing}

theorem card_ker_mul_r (le : L ≤ B) : Nat.card (Layer.res le).ker * B.r = L.r := by
  have r (L : D.Layer) : L.r = Nat.card L.Gal * (p * D.K.toSubgroup.relIndex D.E.E) := by
    rw [show Nat.card L.Gal = L.sub.index from rfl, mul_comm]; simpa using R.Layers.card_add_r L ∅
  rw [r, r, ← (Layer.res le).ker.card_mul_index, Subgroup.index_ker, MonoidHom.range_eq_top.2 (Layer.res_surjective le), Subgroup.card_top, mul_assoc]

namespace Data
variable (C : Data X)

variable (L Q y) in
def Unit (Z : Bool → L.Places Q ⊕ L.Places Q → Prop) : Prop := ∃ Y a, Fits L.r Y ∧ zone Y a = Z ∧ UnitAt y (C.ρ (tensor (C.w L Q) Y a))

theorem tensorκ (Y a) : tensor (C.wκ L Q) Y a = C.ρ (tensor (C.w L Q) Y a) := congrFun (tensor_map ..) a
theorem tensorK (Y a) : tensor (C.wK L Q) Y a = C.i (tensor (C.w L Q) Y a) := congrFun (tensor_map ..) a

theorem exists_unit (h : Bottom X B Q y) : ∃ Z, C.Unit B Q y Z :=
  let ⟨Y, f, _, a, u⟩ := C.sound h; ⟨_, Y, a, f, rfl, C.tensorκ Y a ▸ u⟩

variable {C}

theorem Unit.bot {Z} : C.Unit L Q y Z → C.Unit L Q ⊥ Z
  | ⟨Y, a, f, e, b, hb, c, hc, x⟩ => ⟨Y, a, f, e, b, fun h => hb (bot_le (a := y) h), c, fun h => hc (bot_le (a := y) h), x⟩

theorem Unit.up {Z} (u : C.Unit B Q y Z) (h : Bottom X B Q y) (s : Q ⊆ Q') (k : X.SafeAt L Q' y)
    (m : L ∈ R.Cube.layers B Q' (R.Cube.harmlessSet y)) : C.Unit L Q' y fun b => fin L Q' (amb (Z b)) := by
  obtain ⟨Y, a, f, rfl, u⟩ := u
  have cs := h.case k.1 (k.2.subset s)
  have G := C.goodκ cs
  have g := C.goodκ h.self
  obtain ⟨c, uc, eq⟩ := C.residual.kida h.1 h.2 h.3 (R.Layers.mem_layers_subset m s) k.1
  have n := mul_ne_zero_iff.1 (C.ne_zero uc)
  obtain ⟨e, e₁, e₂⟩ := exists_prod Q m.1
  obtain ⟨Y₁, a₁, f₁, t₁, z₁⟩ := tensor_kida (Layer.isPGroup_ker m.1) g.pluck G.pluck e (act := fun g => galMulPlaces g.1) e₁ e₂ (c := c) (Bool.rec n.2 n.1) g.exists_ne
    (fun t J => by rw [G.form, g.form, eq, Nat.card_eq_fintype_card]) (fun t g _ => G.stable t g) (fun t => G.pull t B m.1 (G.ne t)) f a
  rw [← Nat.card_eq_fintype_card, card_ker_mul_r] at f₁
  obtain ⟨d, ud, Y₂, f₂, x⟩ := C.exists_ext cs s k f₁
  obtain ⟨a₂, t₂, z₂⟩ := x a₁
  refine ⟨Y₂, a₂, f₂, ?_, ?_⟩
  · ext b k
    simp only [z₂, fin_amb_iff m.1 s, mem_range_placesInclusion, two, ← z₁]
    exact or_congr_left ⟨fun ⟨j, x, y⟩ => ⟨_, ⟨j, x, rfl⟩, y⟩, fun ⟨_, ⟨j, x, e⟩, y⟩ => ⟨j, x, by rwa [← e] at y⟩⟩
  · rw [t₂, map_mul, C.ρ_o, ← C.tensorκ, t₁, C.tensorκ]
    exact (unitAt_algebraMap ud).mul (uc.mul (u.pow _))

variable (C)

theorem exists_model (h : Bottom X B Q y) (le : L ≤ B) (k : Case X L Q) {Y a} (f : Fits L.r Y) (u : UnitAt y (C.ρ (tensor (C.w L Q) Y a))) :
    ∃ Ω, Ω a = 1 ∧ Alt Y Ω ∧ (∀ b, flag (C.wK L Q) b = cut Y (C.f y ∘ Ω) a b) ∧ ∀ b, tensor (C.w L Q) Y b = tensor (C.w L Q) Y a * C.oy y (Ω b) := by
  choose z hz using C.tensor_mul_mem h le k f a
  have uz := u.mul u
  rw [← map_mul, ← hz, C.rho_apply_eq_loc_reduction] at uz
  obtain ⟨v, hv⟩ := (IsUnit.of_map _ _ (C.isUnit_of_loc uz)).exists_left_inv
  have eq (b) : tensor (C.w L Q) Y b = tensor (C.w L Q) Y a * C.oy y (v * z b) := by
    have := congrArg (C.oy y) hv
    simp only [map_mul, hz, map_one] at this ⊢
    linear_combination -tensor (C.w L Q) Y b * this
  have n := C.i_ne (C.ne_zero u)
  have G := C.good k
  have e : tensor (C.wK L Q) Y = C.i (tensor (C.w L Q) Y a) • (C.f y ∘ fun b => v * z b) := funext fun b => by rw [C.tensorK, eq b, map_mul]; rfl
  refine ⟨fun b => v * z b, hv, .of_map (C.f_inj y) fun a i j x y z => ?_, fun b => ?_, eq⟩
  · exact (mul_eq_zero.1 ((congrFun e a).symm.trans (alt_tensor G.vec Y a i j x y z))).resolve_left n
  · rw [flag_eq_cut G.vec G.rank f ((C.tensorK Y a).trans_ne n), e, cut_smul n.isUnit]

variable {C} in
theorem Unit.hasChart {Z} (u : C.Unit L Q y Z) (h : Bottom X B Q y) (le : L ≤ B) (k : Case X L Q) (b) : HasChart (C.f y) (flag (C.wK L Q) b) (Z b) := by
  obtain ⟨Y, a, f, rfl, u⟩ := u
  obtain ⟨Ω, one, alt, e, -⟩ := C.exists_model h le k f u
  rw [e]
  refine ⟨fun v hv z => funext fun k => ?_, fun x => ⟨∑ j with Y j = b, x (a j) • fun k => Ω (update a j k),
    map_mem_cut _ (sum_mem fun j hj => Submodule.smul_mem _ _ ((Finset.mem_filter.1 hj).2 ▸ alt.col_mem a j)), ?_⟩⟩
  · simpa [one] using (hv k).trans (Finset.sum_eq_zero fun j hj => mul_eq_zero_of_left (z _ ⟨j, (Finset.mem_filter.1 hj).2, rfl⟩) _)
  · rintro _ ⟨i, rfl, rfl⟩
    simpa [one] using alt.sum a i (x ∘ a)

variable {C} in
theorem Unit.chart_up {Z} (u : C.Unit B Q y Z) (h : Bottom X B Q y) (s : Q ⊆ Q') (k : X.SafeAt L Q' y)
    (m : L ∈ R.Cube.layers B Q' (R.Cube.harmlessSet y)) (b) : HasChart (C.f y) (flag (C.wK L Q') b) (fin L Q' (amb (Z b))) :=
  have h' : Bottom X B Q' y := ⟨h.1, h.2, h.3.mono s (k.2.mono m.1) k.simple⟩
  (u.up h s k m).hasChart h' m.1 (h'.case k.1 k.2) b

theorem flag_drop (h : Case X L Q) (s : Q ⊆ Q') (k : L.Splits Q') : ∀ b, ∀ v ∈ flag (C.wK L Q') b,
    (∀ z : L.Places Q', z.1.1 ∉ Q → v (.inl z) = 0) → v ∘ two (placesInclusion s) ∈ flag (C.wK L Q) b
  | false, v, hv, z => ⟨C.drop h s k _ v hv.1 z, C.drop h s k _ v hv.2 z⟩
  | true, _, hv, z => by
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hv
    have bt := Bottom.bot Layer.isAnticyclotomic_top h.suff
    obtain ⟨Z, u⟩ := C.exists_unit bt
    choose c m e using fun i => (u.chart_up bt s ⟨h.1, k, memOpenSet_bot, fun q _ => simple_bot q⟩ (R.Cube.mem_layers_bot.2 ⟨le_top, k⟩) false).surj (Pi.single i 1)
    obtain ⟨x, hx, e⟩ : ∃ x ∈ flag (C.wK L Q') false, ∀ z : L.Places Q', z.1.1 ∉ Q → x (.inl z) = a (.inl z) :=
      ⟨∑ i, a i • (C.f ⊥ ∘ c i), sum_mem fun i _ => Submodule.smul_mem _ _ (m i), fun z n => by
        simp [e _ (.inl z) ((shape_sub_amb _).inl _ n _), Pi.single_apply]⟩
    rw [show a + b = (a - x) + (x + b) by abel]
    exact Submodule.add_mem_sup (C.drop h s k _ _ (sub_mem ha hx.1) fun z n => sub_eq_zero.2 (e z n).symm)
      (C.drop h s k _ _ (add_mem hx.2 hb) fun i n => (congrArg (· + _) (e i n)).trans (z i n))

open Classical in
def modules {O : Type} [CommRing O] (g : O →+* C.K) (W : ∀ (L : D.Layer) Q, Submodule C.K (L.Places Q ⊕ L.Places Q → C.K))
    (stable : ∀ {L Q}, Case X L Q → ∀ x, ∀ v ∈ W L Q, v ∘ two (galMulPlaces x) ∈ W L Q)
    (pull : ∀ {L B Q} (le : L ≤ B), Case X L Q → ∀ v ∈ W B Q, v ∘ two (under le) ∈ W L Q) : R.SafeModules D O where
  mod L Q := if (⊤ : D.Layer).Sufficient (⊥ : D.Pt X.toSliceRing) Q then lattice g (W L Q) else ⊥
  stable s k x v := by
    split_ifs with h
    exacts [stable ⟨s, k, h⟩ x (g ∘ v), by rintro rfl; rfl]
  pull le s k v := by
    split_ifs with h
    exacts [pull le ⟨s, k, h⟩ (g ∘ v), by rintro rfl; rfl]

def mod (b : Bool) := C.modules (C.i.comp C.o) (fun L Q => flag (C.wK L Q) b) (fun h x => (C.good h).flag_stable x b) fun le h => (C.good h).flag_pull le b

theorem mod_eq (h : Case X L Q) (b) : (C.mod b).mod L Q = lattice (C.i.comp C.o) (flag (C.wK L Q) b) := if_pos h.suff

theorem f_bot : C.f ⊥ = C.i.comp C.o := RingHom.ext fun z => congrArg (C.i.comp C.o) ((X.reduction D.Γ).spec_self z)

variable {C} in
theorem Unit.chartAt {Z} (u : C.Unit B Q y Z) (h : Bottom X B Q y) (s : Q ⊆ Q') (k : X.SafeAt L Q' y) (m : L ∈ R.Cube.layers B Q' (R.Cube.harmlessSet y))
    {g} (hg : C.f y = (C.i.comp C.o).comp g) (b) : (C.mod b).family.ChartAt g L Q Q' (amb (Z b)) := by
  have cs := h.case k.1 (k.2.subset s)
  apply chartAt_of _ m.1 s k.1 k.2 <;> rw [C.mod_eq (cs.mono s k.2)]
  · exact (hg ▸ u.chart_up h s k m b).lattice (g := C.i.comp C.o) (f := g) (C.i_inj.comp C.o_inj)
  · rw [C.mod_eq cs]
    exact fun v hv z => C.flag_drop cs s k.2 b (C.i.comp C.o ∘ v) hv fun i n => by simp [z i n]

def sel : Rep.SelmerModules X where
  mod := C.mod
  le L Q := by
    simp only [mod, modules]; split_ifs
    exacts [Submodule.comap_mono inf_le_sup, le_rfl]
  relabel := C.j
  lam_ne := C.j_lam ▸ C.lam_ne
  atlas b {B Q y} k ac cl suf := by
    obtain ⟨Z, u⟩ := C.exists_unit ⟨ac, cl, suf⟩
    exact ⟨amb (Z b), ac, shape_sub_amb _, (C.mod b).family_mono, (C.mod b).family_eq_bot,
      fun s le sp sf => u.bot.chartAt (.bot ac suf) s ⟨sf, sp, memOpenSet_bot, fun q _ => simple_bot q⟩ (R.Cube.mem_layers_bot.2 ⟨le, sp⟩) C.f_bot b,
      fun s sim m sf => u.chartAt ⟨ac, cl, suf⟩ s ⟨sf, m.2.1, k.inU, sim⟩ m rfl b⟩
  truth b {B Q} ac suf := by
    have h := Bottom.bot ac suf
    obtain ⟨_, Y, a, f, -, u⟩ := C.exists_unit h
    obtain ⟨Ω, one, alt, e, eq⟩ := C.exists_model h le_rfl h.self f u
    have ua : IsUnit (Ω a) := one ▸ isUnit_one
    have tr := C.mem_cut_iff h f (Ω := (X.reduction D.Γ).red ⊥ ∘ Ω) (C.ne_zero u)
      (funext fun b => by rw [C.tensorκ, eq b, map_mul, C.rho_apply_eq_loc_reduction]; rfl) (ua.map _) (.id _ _) b
    rw [C.mod_eq h.self, e, ← C.f_bot, show lattice (C.f ⊥) (cut Y (C.f ⊥ ∘ Ω) a b) = cut Y Ω a b from Submodule.ext fun _ => map_mem_cut_iff (C.f_inj ⊥)]
    refine (Set.image_subset_iff.2 fun v hv => (tr _).1 (map_mem_cut ((X.reduction D.Γ).red ⊥) hv)).antisymm fun v hv => ?_
    obtain ⟨v, rfl⟩ := (C.j.equiv B Q _).surjective v
    obtain ⟨x, hx, rfl⟩ := alt.exists_lift ua ((X.reduction D.Γ).red_surjective ⊥) ((tr v).2 hv)
    exact ⟨x, hx, rfl⟩

end Data
end ArtinSoluble.L.LagrangianBundles

