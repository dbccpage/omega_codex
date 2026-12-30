import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.LongSheaves.RegularityAlongPolarisation.ApproximatePresentations
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.LongSheaves.Cone.CodesFromLengthsReveal
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.LongSheaves.Cone.KernelFiltration
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.LongSheaves.MultipleCovers.BoundedHulls

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Far.Slow
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit RamanujanBound Ram Filter Topology Diagonal Seeds PartialClassEmbedding Native Subquotient₃ LatticeTranslates
open Wide (via via_sup via_inf via_le worse)
open scoped ENNReal NNReal

section

variable {R M : Type} [Ring R] [AddCommGroup M] [Module R M] {G : Gauge R} {e y : ℝ≥0} {Γ Γ' Y U V U' V' hi lo hi' lo' : Submodule R M}

theorem via_both (a : G U V ≤ e) (b : G U V' ≤ y) : G U (V ⊓ V') ≤ ↑(e + y) := (G.mono_left (le_inf le_rfl le_rfl)).trans (via_inf a b)

theorem onto_part (a : G Y Γ ≤ y) (b : G hi (Y ⊔ lo) ≤ e) : G (Γ ⊓ hi) (Y ⊔ Γ ⊓ lo) ≤ ↑(e + y) :=
  worse (via (via_inf (via_le (le_refl Γ)) (via b (via_sup (via_both (via_le le_rfl) a) (via_le le_rfl))))
    (via_le (by rw [inf_comm, sup_inf_assoc_of_le _ inf_le_right, inf_comm lo]; exact sup_le_sup_right inf_le_left _)))

theorem near_block (a : G Y (Γ ⊓ hi) ≤ y) (b : G hi (Y ⊔ lo) ≤ e) : Wide.Near G (e + y) Y (Y ⊓ (Γ ⊓ lo)) (Γ ⊓ hi) (Γ ⊓ lo) :=
  ⟨worse a le_add_self, worse (via_le inf_le_right) zero_le, onto_part ((G.anti_right inf_le_left).trans a) b, worse (via_le le_rfl) zero_le⟩

theorem near_parts (k : Wide.Near G e hi lo hi' lo') (le : Γ ≤ Γ') (sub : lo ≤ hi) (onto : G hi (Γ ⊔ lo) ≤ e) : Wide.Near G (3 * e) (Γ ⊓ hi) (Γ ⊓ lo) (Γ' ⊓ hi') (Γ' ⊓ lo') := by
  have more : 0 + e ≤ 3 * e := (le_self_add (b := 2 * e)).trans_eq (by ring)
  replace onto : G hi (Γ ⊓ hi ⊔ lo) ≤ e := by rwa [inf_comm, inf_sup_assoc_of_le _ sub, G.self_inf]
  exact ⟨worse (via_inf (via_le le) k.hi) more, worse (via_inf (via_le le) k.lo) more, worse (onto_part (via_le (inf_le_left.trans le))
    (via (via k.onto (via_sup (via onto (via_sup (via_le le_rfl) k.lo)) (via_le le_rfl))) (via_le (sup_right_idem ..).le))),
      (G.mono_left (show Γ ⊓ hi ⊓ (Γ' ⊓ lo') ≤ Γ ⊓ (hi ⊓ lo') from fun _ m => ⟨m.1.1, m.1.2, m.2.2⟩)).trans (worse (via_inf (via_le (le_refl Γ)) k.inj) more)⟩

variable (G e) in
def Exceeds (U V : Submodule R M) : Prop := V ≤ U ∧ G U V ≤ e

theorem Exceeds.near (a : Exceeds G e hi U) (b : Exceeds G e lo V) : Wide.Near G e U V hi lo ∧ Wide.Near G e hi lo U V :=
  have u := worse (f := e) (via_le (G := G) a.1) zero_le; have v := worse (f := e) (via_le (G := G) b.1) zero_le; ⟨.of u a.2 v b.2, .of a.2 u b.2 v⟩

theorem near_spots (k : Wide.Near G y U V U' V') (a : Exceeds G e hi U ∧ Exceeds G e lo V) (b : Exceeds G e hi' U' ∧ Exceeds G e lo' V') : Wide.Near G (4 * y + 6 * e) hi lo hi' lo' :=
  (((a.1.near a.2).2.trans k).trans (b.1.near b.2).1).mono (le_of_eq (by ring))

end

local notation "𝔤" => ParametrisedFamilies.gauge _
local notation "𝐩" => Tests.Space.polar

variable {P : Type} [Divisors P] {d : ℕ} [NeZero d] {X : Summit.Model P d} {H h : (convex P).Convex} {A : Native X} {B : Diagonal.Base X} {wide : ℕ → Set (UltraPower X.F tripleUltrafilter)}
  {β : Set (X.self.Fn →ₒ X.self.Fn)} {F₀ : Subring X.F} {κ : Diagonal.Kernel B wide β F₀} {t : ℝ} {c : Numbers P} {f : ScaledKernel κ t} {L : A.Limit} {dom : H.1 ∈ Deg h} {p : κ.S.Rule}
  {e y z : ℝ≥0} {Γ Z Γ' Z' Y N : Deg h → A.Sub} {U V U' V' W W' Δ : L.host.Sub} {n : ℕ} {D : P → ℝ}

theorem exceeds_of {S : Submodule L.host.R (f.AmbientQuotient L.host p)} (k : f.row L.host p D U ≤ S ∧ 𝔤 S (f.row L.host p D U) ≤ e) :
    Exceeds (ParametrisedFamilies.gauge L.R) e (S.comap (Submodule.mkQ _)) (blur f L.host p D U) := by
  rw [show blur f L.host p D U = (f.row L.host p D U).comap (Submodule.mkQ _) from (sup_comm ..).trans (Submodule.comap_map_mkQ ..).symm]
  exact ⟨Submodule.comap_mono k.1, (Gauge.comap_le ..).trans k.2⟩

section

variable (faithful : ∀ ⦃Z⦄, A.Full Z → ParametrisedFamilies.gauge _ Z ⊥ ≠ ∞ → ParametrisedFamilies.gauge _ Z ⊥ ≤ ParametrisedFamilies.gauge _ (L.lim Z) ⊥)
include faithful

theorem lim_inf (u : A.Lattice Γ) (v : A.Lattice Z) (a b) : 𝔤 (L.lim (Γ a) ⊓ L.lim (Z b)) (L.lim (Γ a ⊓ Z b)) ≤ (0 : ℝ≥0) :=
  (Double.lim_square L faithful (π := .id) (π' := .id) (fun _ _ => rfl) (by simp) (u.full a) (v.full b) (u.finite a) (v.finite b)).2.le

theorem near_lim (u : A.Lattice Γ) (v : A.Lattice Z') {a b V U'} (k : Wide.Near 𝔤 y (Γ a) V U' (Z' b)) : Wide.Near 𝔤 y (L.lim (Γ a)) (L.lim V) (L.lim U') (L.lim (Z' b)) :=
  ⟨(L.gauge ..).trans k.hi, (L.gauge ..).trans k.lo, L.sup .. ▸ (L.gauge ..).trans k.onto, worse (via (lim_inf faithful u v a b) ((L.gauge ..).trans k.inj))⟩

theorem Numbers.Stands.inf (u : c.Stands L dom y Γ U) (v : c.Stands L dom z Z V) (regular : IsRegular c.N c.δ c.m c.η dom (Γ ⊓ Z)) : c.Stands L dom (y + z) (Γ ⊓ Z) (U ⊓ V) :=
  ⟨regular, fun D _ l => u.keeps D _ (l.trans inf_le_left), fun a => inf_le_inf (u.full a) (v.full a), (Gauge.mono_left _ (le_inf (L.mono inf_le_left) (L.mono inf_le_right))).trans (via_inf u.large v.large),
    fun n l => worse (via (via_both (u.under.mono inf_le_left n l) (v.under.mono inf_le_right n l)) (lim_inf faithful u.regular.1 v.regular.1 _ _))⟩

theorem Numbers.Under.comap (u : c.Under L dom y Γ U) (top : A.Lattice Γ) (bot : A.Lattice N) {π : Module.End A.R A.N} {τ : Module.End L.R L.N}
    (const : ∀ (a : X.self.C) v, π (A.y (emb _ _ a) v) = A.y (emb _ _ a) (π v)) (comm : ∀ s, Commute τ (L.w s)) (eq : ∀ Z, (L.lim Z).map τ = L.lim (Z.map π)) (long : c.Under L dom 0 N W)
    (lasts : ∀ n ≤ c.b + 3, letI a := lift dom ((n + 3 * d : ℝ) • 𝐩 H); 𝔤 (Γ a ⊓ (N a).comap π) (Z a) ≤ z) : c.Under L dom (y + z) Z (U ⊓ W.comap τ) := fun n l =>
  have le (D) : spanned X.self.wide L.w (U ⊓ W.comap τ) D ≤ (spanned X.self.wide L.w W D).comap τ := spanned_le fun s m v j =>
    (congrArg (· ∈ spanned X.self.wide L.w W D) (LinearMap.congr_fun (comm s) v)).mpr (mem_spanned m (Submodule.mem_inf.1 j).2)
  worse (via (via_both (u.mono inf_le_left n l) ((Gauge.mono_left _ (le _)).trans ((Gauge.comap_le _ τ ..).trans (long n l))))
    (via (e := 0) (Double.lim_square L faithful const eq (top.full _) (bot.full _) (top.finite _) (bot.finite _)).2.le ((L.gauge ..).trans (lasts n l))))

end

namespace Numbers

theorem Stands.mono (s : c.Stands L dom y Z U) (le : y ≤ z) : c.Stands L dom z Z U := ⟨s.1, s.2, s.3, worse s.4 le, s.5.le le_rfl le⟩

theorem Stands.sup (s : c.Stands L dom y Z U) (full : L.host.Full V) (k : c.Under L dom z Z V) : c.Stands L dom (y + z) Z (U ⊔ V) :=
  ⟨s.1, s.2, fun a => Wide.sup_comap (s.3 a) (full a), (Gauge.anti_right _ le_sup_left).trans (worse s.4 le_self_add), s.5.sup k⟩

variable (g : c.Gauges f L dom p y Δ) (low : n ≤ c.b) (mem : D ∈ Set.Icc ((t * (n + 2 * c.θ)) • H.1) ((t * (n + c.δ / 16)) • H.1))

variable (c L dom y Δ) in
structure Presents (Γ Z : Deg h → A.Sub) (U V : L.host.Sub) : Prop where
  hi : c.Stands L dom y Γ U
  lo : c.Stands L dom y Z V
  le : Z ≤ Γ
  top : U ⊔ V ≤ Δ

variable (c L dom y) in
def Akin (Γ Z Γ' Z' : Deg h → A.Sub) : Prop := ∀ n ≤ c.b, Wide.Near 𝔤 y (slow L dom Γ n) (slow L dom Z n) (slow L dom Γ' n) (slow L dom Z' n)

include g low mem

theorem Gauges.akin (a : c.Presents L dom y Δ Γ Z U V) (b : c.Presents L dom y Δ Γ' Z' U' V') (k : c.Akin L dom y Γ Z Γ' Z') :
    Wide.Near 𝔤 (c.loss y) (blur f L.host p D U) (blur f L.host p D V) (blur f L.host p D U') (blur f L.host p D V') :=
  g.near low mem a.hi a.lo b.hi b.lo.full b.lo.large b.lo.under (sup_le a.top b.top) a.le b.le k

end Numbers

end FormsAsCovers.Summit.Far.Slow
