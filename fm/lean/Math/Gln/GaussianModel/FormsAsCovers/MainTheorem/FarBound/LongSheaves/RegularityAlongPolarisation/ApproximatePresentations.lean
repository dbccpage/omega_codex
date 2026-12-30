import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.LongSheaves.RegularityAlongPolarisation.SheetAndLengths
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.LongSheaves.Cone.ApproximatePresentations

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Far.Slow
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit RamanujanBound Ram Filter Topology Diagonal Seeds PartialClassEmbedding PartialClassEmbedding.Test Native Subquotient₃ LatticeTranslates
open GaussianFoundations.TestsBoundedBy (odd)
open Wide (AveragingRow via via_sup via_inf via_le worse)
open scoped ENNReal NNReal

local notation "𝔤" => ParametrisedFamilies.gauge _
local notation "𝐩" => Tests.Space.polar

variable {P : Type} [Divisors P] {d : ℕ} [NeZero d] {X : Summit.Model P d} {H h : (convex P).Convex} {A : Native X} {B : Diagonal.Base X} {wide : ℕ → Set (UltraPower X.F tripleUltrafilter)}
  {β : Set (X.self.Fn →ₒ X.self.Fn)} {F₀ : Subring X.F} {κ : Diagonal.Kernel B wide β F₀} {t ζ : ℝ} (c : Numbers P) (f : ScaledKernel κ t) (L : A.Limit) (dom : H.1 ∈ Deg h) (p : κ.S.Rule) (y : ℝ≥0)

instance : Module L.R (ScaledKernel.Space L.host f) := L.module
instance : SMulCommClass κ.S.Φ L.R (ScaledKernel.Space L.host f) := (f.scene L.host).comm

def blur (A : MatrixSequenceModule X) (p : κ.S.Rule) (D : P → ℝ) (U : A.Sub) : Submodule A.R (f.scene A).T.A := (f.scene A).row D U ⊔ (f.scene A).T.whole p.ker

omit [NeZero d] in
variable {f p} in
theorem len_blur {A : MatrixSequenceModule X} {D U} : 𝔤 (blur f A p D U) (blur f A p D ⊥) = 𝔤 (f.row A p D U) ⊥ := by
  rw [f.len_row, blur, blur, show (f.scene A).row D (⊥ : A.Sub) = ⊥ from iSup₂_eq_bot.2 fun _ _ => Submodule.map_bot _, bot_sup_eq]; exact Gauge.sup_self ..

omit [NeZero d] in
theorem blur_sup (A : MatrixSequenceModule X) (D U V) : blur f A p D (U ⊔ V) = blur f A p D U ⊔ blur f A p D V := (congrArg (· ⊔ _) (Wide.prod_sup (f.scene A) _)).trans (sup_sup_distrib_right ..)

abbrev slow (Z : Deg h → A.Sub) (n : ℕ) : L.host.Sub := L.lim (Z (lift dom ((n + 3 * d : ℝ) • 𝐩 H)))

def Numbers.Under (Z : Deg h → A.Sub) (U : L.host.Sub) : Prop := ∀ n ≤ c.b + 3, 𝔤 (spanned X.self.wide L.w U ((n : ℝ) • H.1 + (c.δ / 8) • h.1)) (slow L dom Z n) ≤ y

structure Numbers.Stands (Z : Deg h → A.Sub) (U : L.host.Sub) : Prop where
  regular : IsRegular c.N c.δ c.m c.η dom Z
  keeps (D) : L.Keeps (Z D)
  full : L.host.Full U
  large : 𝔤 (slow L dom Z 0) U ≤ y
  under : c.Under L dom y Z U

variable (X H h) in
structure Numbers.Allow : Prop where
  le : H.1 ≤ h.1
  large : IsLarge H.1
  above : (2 * d : ℝ) • H.1 ≤ c.U
  shrinks : Shrinks X c.U ((2 * d + c.θ) • H.1) c.θ
  pos : 0 < c.θ
  small : (4 * c.N + 32) * c.θ ≤ c.δ
  one : c.δ ≤ 1
  far : c.b + 3 + 3 * d ≤ c.N
  error : (((d + 2) ^ c.N + 2) * more d c.N + 1) * c.η ≤ y

structure Numbers.Gauges (Δ : L.host.Sub) : Prop extends c.Allow X H h y where
  measures : ∃ ζ, c.Measures f L dom ζ
  on : p.RuleLiesOnSites (.range odd)
  slight : κ.C.Slight c.ν p.B
  high : ∀ Γ ≤ Δ, ∀ n ≤ c.b, 𝔤 (f.row L.host p ((t * (n + c.δ / 16)) • H.1) Γ) ⊥ ≤ c.μ * (c.size H h L Γ n + ↑((4 * c.C + 2) * y))

variable {c f L dom p y} {Γ Z Γ' Z' : Deg h → A.Sub} {U V U' V' Δ : L.host.Sub} {n : ℕ} {D : P → ℝ}

namespace Numbers

theorem under_of_wide {W : (P → ℝ) → L.host.Sub} (wide : ∀ ⦃D E⦄, ∀ s ∈ X.self.wideSec (E - D), W D ≤ (W E).comap (L.w s))
    (k : ∀ n ≤ c.b + 3, 𝔤 (W (D + ((n : ℝ) • H.1 + (c.δ / 8) • h.1))) (slow L dom Z n) ≤ y) : c.Under L dom y Z (W D) :=
  fun n l => (Gauge.mono_left _ (spanned_le fun s m => wide s (by rwa [add_sub_cancel_left]))).trans (k n l)

theorem Under.mono (k : c.Under L dom y Z U) (le : V ≤ U) : c.Under L dom y Z V := fun n l => (Gauge.mono_left _ (spanned_le fun _ m _ j => mem_spanned m (le j))).trans (k n l)

theorem Under.sup {z} (a : c.Under L dom y Z U) (b : c.Under L dom z Z V) : c.Under L dom (y + z) Z (U ⊔ V) := fun n l => by
  have le (D) : spanned X.self.wide L.w (U ⊔ V) D ≤ spanned X.self.wide L.w U D ⊔ spanned X.self.wide L.w V D := spanned_le fun s m v j => by
    obtain ⟨_, x, _, z, rfl⟩ := Submodule.mem_sup.1 j; rw [map_add]; exact Submodule.add_mem_sup (mem_spanned m x) (mem_spanned m z)
  exact (Gauge.mono_left _ (le _)).trans ((Gauge.sup_le_add ..).trans (add_le_add (a n l) (b n l)))

theorem Under.le {z} (a : c.Under L dom y Z U) (le : Z ≤ Γ) (more : y ≤ z) : c.Under L dom z Γ U := fun n l => (Gauge.anti_right _ (L.mono (le _))).trans (worse (a n l) more)

set_option maxHeartbeats 800000

theorem Measures.gauges (k : c.Measures f L dom ζ) (a : c.Allow X H h y) (regular : IsRegular c.N c.δ c.m c.η dom Z) (keeps : ∀ D, L.Keeps (Z D)) (t0 : 0 ≤ t) (pos : 0 ≤ ζ)
    (room : lengths (Z <| lift dom ·) (c.b + 3) + 2 * y ≤ c.m + c.η) (under : c.Under L dom y Z Δ) :
    Forced κ ζ fun p => p.RuleLiesOnSites (.range odd) → κ.C.Slight (c.ν - ζ) p.B → c.Gauges f L dom p y Δ := fun _ count =>
  (k.forced regular keeps a.le a.large a.above a.shrinks a.pos a.small a.one a.far t0 a.error room under count).imp fun _ => .imp_right (.imp_right fun high p ker on slight =>
    ⟨a, ⟨_, k⟩, on, κ.C.mono (sub_le_self _ pos) subset_rfl slight, fun Γ le => high p ker on slight Γ (le_sup_of_le_left le)⟩)

variable (g : c.Gauges f L dom p y Δ) (low : n ≤ c.b) (mem : D ∈ Set.Icc ((t * (n + 2 * c.θ)) • H.1) ((t * (n + c.δ / 16)) • H.1))

def Gauges.meter : AveragingRow (ParametrisedFamilies.gauge L.R) ((4 * c.C + 2) * y) c.μ (f.scene L.host).T.A L.N where
  row := ⟨blur f L.host p D, blur_sup f p L.host D⟩
  span U := spanned X.self.wide L.w U ((n : ℝ) • H.1 + (c.δ / 8) • h.1)
  full := ⟨{U | L.host.Full U}, fun _ a _ b x => sup_le ((a x).trans (Submodule.comap_mono le_sup_left)) ((b x).trans (Submodule.comap_mono le_sup_right)), fun _ a _ b x => inf_le_inf (a x) (b x)⟩
  top := Δ
  high U le := len_blur.trans_le ((row_le f (A := L.host) le_rfl mem.2 le_rfl).trans (g.high U le n low))

theorem more_error : y ≤ (4 * c.C + 2) * y := le_mul_of_one_le_left' (one_le_two.trans le_add_self)

theorem Stands.lower (s : c.Stands L dom y Z V) : (g.meter low mem).Low c.C (slow L dom Z 0, slow L dom Z n) := by
  refine ⟨ne_top_of_le_ne_top (s.regular.finite _) (L.gauge_bot _), fun U z (full : L.host.Full U) large => ?_⟩
  have pδ : 0 < c.δ := g.small.trans_lt' (mul_pos (by positivity) g.pos)
  obtain ⟨_, -, plain⟩ := exists_plain X g.large.nonneg; obtain ⟨_, tame⟩ := s.regular.exists_tame g.le pδ.le plain; obtain ⟨_, k⟩ := g.measures
  have close : 𝔤 (slow L dom Z 0) (L.hull (Z (lift dom (d • 𝐩 H))) (((0 : ℕ) + 2 * d : ℝ) • H.1)) ≤ y :=
    (Gauge.mono_left _ (L.mono (tame.mono (c := ((0 : ℕ) + 3 * d + c.δ) • 𝐩 H) (smul_le_smul_of_nonneg_right (le_add_of_nonneg_right pδ.le) g.large.nonneg)))).trans
      (worse (Tame.close (k := tame) (L := L) (n := 0) (by have := g.far; omega))
        (((mul_assoc ..).ge.trans (mul_le_mul_left (le_add_right (mul_le_mul_left (add_le_add le_rfl one_le_two) _)) _)).trans g.error))
  have := k.low (y := z + y) (Γ := U ⊓ L.hull (Z (lift dom (d • 𝐩 H))) (((0 : ℕ) + 2 * d : ℝ) • H.1)) g.on g.slight s.regular s.keeps
    (fun a => inf_le_inf (full a) (spanned_keeps (F := X.self.wide) (w := L.w) (Summit.Model.Over.wideSec_mono (sub_self _).ge (wild_const a))))
    (inf_le_right.trans (spanned_mono (le_add_of_le_of_nonneg (by simpa using g.above) (smul_nonneg (div_nonneg pδ.le (by simp)) (g.large.nonneg.trans g.le)))))
    ((ENNReal.coe_toNNReal (s.regular.finite _)).trans_le ((s.keeps _ _ le_rfl).trans ((Gauge.triangle ..).trans ((add_comm ..).trans_le
      (add_le_add le_rfl ((Gauge.mono_left _ (le_inf le_rfl le_rfl)).trans (via_inf large close))))))) low
  refine (mul_le_mul_right ((L.gauge_bot _).trans (ENNReal.coe_toNNReal (s.regular.finite _)).ge) _).trans (this.trans
    (add_le_add ((row_le f (A := L.host) le_rfl mem.1 inf_le_left).trans len_blur.ge) (ENNReal.coe_le_coe.2 (mul_le_mul_right (mul_le_mul_right ?_ _) _))))
  exact (add_le_add ((le_mul_of_one_le_left' le_add_self).trans g.error) le_rfl).trans ((le_self_add (b := 4 * c.C * y)).trans_eq (by ring))

theorem Stands.like (s : c.Stands L dom y Z U) (le : U ≤ Δ) : (g.meter low mem).Like (slow L dom Z 0, slow L dom Z n) U :=
  ⟨s.full, le, worse s.large more_error, worse (s.under n (le_add_right low)) more_error⟩

variable (c y) in
def loss : ℝ≥0 := (6 + 9 * c.C) * (c.μ * ((4 * c.C + 2) * y))

include g low mem

theorem Gauges.fills (s : c.Stands L dom y Z U') (top : U' ≤ Δ) (under : c.Under L dom y Z U) (le : U ≤ Δ) (full : L.host.Full V) (large : 𝔤 (slow L dom Z 0) V ≤ y) :
    𝔤 (blur f L.host p D U) (blur f L.host p D V) ≤ c.loss y := by
  let m := g.meter low mem
  have high := (m.high (sup_le le top)).trans (mul_le_mul_right (add_le_add ((Gauge.triangle _ _ (slow L dom Z n) _).trans
    (add_le_add (worse (under.sup s.under n (le_add_right low)) (add_le_add (more_error (c := c)) (more_error (c := c)))) le_rfl)) le_rfl) _)
  refine (Gauge.mono _ (OrderHomClass.mono m.row le_sup_left) (OrderHomClass.mono m.row inf_le_left)).trans (worse ((s.lower g low mem).cancel (V := V ⊓ U')
    (e := 3 * (c.μ * ((4 * c.C + 2) * y))) (OrderHomClass.mono m.row (inf_le_right.trans (le_sup_right (a := U)))) (m.full.inf_mem full s.full)
    ((Gauge.mono_left _ (le_inf le_rfl le_rfl)).trans (via_inf (worse large (more_error (c := c))) (worse s.large (more_error (c := c))))) (high.trans_eq (by push_cast; ring))) ?_)
  exact (le_self_add (b := (3 + 6 * c.C) * (c.μ * ((4 * c.C + 2) * y)))).trans_eq (by rw [loss]; ring)

theorem Gauges.near (u : c.Stands L dom y Γ U) (v : c.Stands L dom y Z V) (u' : c.Stands L dom y Γ' U') (full : L.host.Full V') (large : 𝔤 (slow L dom Z' 0) V' ≤ y)
    (under : c.Under L dom y Z' V') (top : U ⊔ V ⊔ (U' ⊔ V') ≤ Δ) (le : Z ≤ Γ) (le' : Z' ≤ Γ')
    (near : ∀ n ≤ c.b, Wide.Near 𝔤 y (slow L dom Γ n) (slow L dom Z n) (slow L dom Γ' n) (slow L dom Z' n)) :
    Wide.Near 𝔤 (c.loss y) (blur f L.host p D U) (blur f L.host p D V) (blur f L.host p D U') (blur f L.host p D V') := by
  simp only [sup_le_iff] at top
  exact AveragingRow.near (Z' := (slow L dom Z' 0, slow L dom Z' n)) (u.lower g low mem) (v.lower g low mem) (u'.lower g low mem) (u.like g low mem top.1.1) (v.like g low mem top.1.2)
    (u'.like g low mem top.2.1) ⟨full, top.2.2, worse large more_error, worse (under n (le_add_right low)) more_error⟩ (L.mono (le _)) (L.mono (le' _))
    ((near 0 c.b.zero_le).mono more_error) ((near n low).mono more_error)

end Numbers

end FormsAsCovers.Summit.Far.Slow
