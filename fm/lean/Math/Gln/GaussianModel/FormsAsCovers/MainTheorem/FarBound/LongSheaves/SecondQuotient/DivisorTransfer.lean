import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.LongSheaves.SecondQuotient.AmbientModule
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.LongSheaves.SecondQuotient.Skoda
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.LongSheaves.SecondQuotient.ExactFamilies
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.RelativeFreeModule.BaseSections
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.Sheaves.LatticeQuotientLimit

set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace FormsAsCovers.Summit.Far.Second
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit Filter Topology Diagonal Pairing MulOpposite
open Submodule (span map_le_iff_le_comap)
open Subquotient₃ (ScaledKernel)
open Seeds (raise twice twice_mk)
open Boxes (isConvex_add₂ isConvex_smul isConvex_nsmul isConvex_congr)
open scoped ENNReal NNReal

local notation "𝔤" => Grand.ParametrisedFamilies.gauge _

variable {P I : Type} [Divisors P] {d : ℕ} {X : Summit.Model P d} {B : Diagonal.Base X} {D D' E F H : P → ℝ} {ε : ℝ≥0∞} {l : Filter I} {S : Pairing X}

local notation "𝔽" => X.self.Fn

theorem move_center {K : Type} [OpField K] {z : K} (m : z ∈ Subring.center K) (j) : QuaternionForms.move j z = z := by simp [QuaternionForms.move, smul_center m]

variable (H D) in
def HasRoom : Prop := ∃ c > (0 : ℝ), IsConvex (D - c • H)

theorem HasRoom.add : HasRoom D H → IsConvex E → HasRoom (D + E) H | ⟨c, p, x⟩, y => ⟨c, p, isConvex_congr (isConvex_add₂ x y)⟩

theorem HasRoom.convex : HasRoom D H → IsConvex H → IsConvex D | ⟨c, _, x⟩, y => isConvex_congr (isConvex_add₂ x (isConvex_smul y c))

theorem HasRoom.eventually (h : HasRoom D H) (y : IsConvex H) : ∀ᶠ θ : ℝ in 𝓝[>] 0, 0 < θ ∧ IsConvex (D - θ • H) := by
  obtain ⟨_, p, x⟩ := h
  filter_upwards [Ioo_mem_nhdsGT p] with θ m using ⟨m.1, isConvex_congr (isConvex_add₂ x (isConvex_smul y _ (sub_nonneg.2 m.2.le)))⟩

theorem hasRoom {c : ℝ} (p : 0 < c) : HasRoom (c • H) H := ⟨c, p, isConvex_congr Wild.Base.convex_zero⟩

theorem large_smul {c : ℝ} (p : 0 < c) : IsLarge H → IsLarge (c • H) | ⟨a, q, l⟩ => ⟨a / c, div_pos q p, by rwa [smul_smul, div_mul_cancel₀ _ p.ne']⟩

variable (X) in
theorem exists_narrow (large : IsLarge H) : ∃ w > (0 : ℝ), w • X.first ≤ H :=
  let ⟨c, l, p⟩ := ((large.eventually_le X.isConvex_first).and (eventually_gt_atTop 0)).exists; ⟨c⁻¹, inv_pos.2 p, (inv_smul_le_iff_of_pos p).2 l⟩

variable (S B) in
def Shares : Prop := ∀ F ∈ B.cone, ∀ ⦃U⦄, IsLarge U → ∃ g ∈ secs X U, IsUnit g ∧ Seeds.Spans (secs X) g {b | b ∈ secs X F ∧ S.x b = S.y b} F U

theorem shares {A : Fibration X} (Z : A.Seed) (Q : A.Square)
    (h : ∀ D ∈ B.cone, ∀ w > (0 : ℝ), ∃ g ∈ secs X (w • X.first), IsUnit g ∧ Seeds.Spans (secs X) g (B.secs D ∩ .range (twice (emb A.L X.F))) D (w • X.first)) :
    Shares B (Z.pairing Q) := fun F m U large => by
  obtain ⟨w, pos, le⟩ := exists_narrow X large
  obtain ⟨g, mem, unit, spans⟩ := h F m w pos
  refine ⟨g, sections_mono₂ le mem, unit, fun R cv s k => AddSubmonoid.closure_mono (Set.mul_subset_mul ?_ (sections_mono₂ (add_le_add_left le R))) (spans cv s k)⟩
  rintro _ ⟨m, b, rfl⟩
  obtain ⟨b, rfl⟩ := mk₂_surjective b
  exact ⟨B.le _ m, by simp only [twice_mk, Q.agree]⟩

theorem unit_injective {K R V : Type} [Ring K] [Ring R] [AddCommGroup V] [Module K V] [Module R V] [SMulCommClass K R V] {g : K} (u : IsUnit g) :
    Function.Injective (DistribSMul.toLinearMap R V g) := u.smul_bijective.1

theorem length_le_of_map {R V : Type} [Ring R] [AddCommGroup V] [Module R V] (G : Gauge R) {f : Module.End R V} (i : Function.Injective f) {U W} (le : U ≤ (G.closure W).comap f) :
    G U ⊥ ≤ G W ⊥ := by
  rw [← G.map_eq i, Submodule.map_bot, ← G.closure_left W]; exact G.mono_left (map_le_iff_le_comap.2 le)

theorem Shares.rank_le (h : Shares B S) (free : S.IsFree) (cv : IsConvex D) (m : F ∈ B.cone) (large : IsLarge E) : Rk (S.gen (F + D)) ⊥ ≤ Rk (S.gen (E + D)) ⊥ := by
  obtain ⟨g, -, unit, spans⟩ := h F m large
  refine (Gauge.closure_left ..).trans_le (length_le_of_map _ (unit_injective (unit.map S.x)) (Submodule.span_le.2 (Set.forall_mem_image2.2 fun s k u i => Gauge.le_closure _ _ ?_)))
  rw [DistribSMul.toLinearMap_apply, smul_smul, ← map_mul]
  refine AddSubmonoid.closure_induction (Set.forall_mem_image2.2 fun b p n q => ?_) (by simp) (fun _ _ _ _ a b => by simpa [add_smul] using add_mem a b) (spans cv s k)
  rw [map_mul, p.2, mul_smul]; exact free.y_mem b _ ⟨_, Gauge.le_closure _ _ (Submodule.subset_span (Set.mem_image2_of_mem q i)), rfl⟩

theorem rank_mono (le : D ≤ D') : Rk (S.gen D) ⊥ ≤ Rk (S.gen D') ⊥ := Gauge.mono_left _ (Gauge.closure_mono _ (Submodule.span_mono (lat_mono le)))

theorem lat_keeps {s u} (m : s ∈ secs X E) (le : D + E ≤ D') : u ∈ S.lat D → S.x s • u ∈ S.lat D'
  | ⟨_, k, u, i, e⟩ => ⟨_, sections_mono₂ ((add_comm ..).trans_le le) (mul_mem_sections₂ m k), u, i, by simp [← e, mul_smul]⟩

variable [NeZero d]

variable (S) in
theorem spanned_lat : IsSpanned ((Module.toModuleEnd S.Φᵐᵒᵖ (S := S.E) S.U).comp S.x.toRingHom) (span _ <| S.lat ·) where
  keeps m le := Submodule.span_le.2 fun _ k => Submodule.subset_span (lat_keeps m le k)
  spans h _ cv := Submodule.span_le.2 <| Set.forall_mem_image2.2 fun s m u i => by
    obtain ⟨w, k, rfl⟩ := skoda h cv m
    simp only [map_sum, map_mul, Finset.sum_smul, mul_smul (α := S.E)]
    exact sum_mem fun j _ => Submodule.mem_iSup_of_mem j ⟨_, Submodule.subset_span (Set.mem_image2_of_mem (k j) i), rfl⟩

theorem eventually_rank (free : S.IsFree) (cv : IsConvex H) (large : IsLarge H) (room : HasRoom D H) (pos : 0 < ε) :
    ∀ᶠ θ : ℝ in 𝓝[>] 0, Rk (S.gen (D + θ • H)) ⊥ ≤ Rk (S.gen (D - θ • H)) ⊥ + ε := by
  have fin := free.finite (room.convex cv); obtain ⟨c, p, room⟩ := room
  simp only [gen, Gauge.closure_left] at fin ⊢
  exact ((spanned_lat S).eventually_gap Rk cv large.nonneg p room fin pos).mono fun _ le => (Gauge.triangle ..).trans ((add_le_add_left le _).trans (add_comm ..).le)

theorem Shares.rank_base (h : Shares B S) (free : S.IsFree) (cv : IsConvex H) (large : IsLarge H) (room : HasRoom D H) (m : F ∈ B.cone) : Rk (S.gen (D + F)) ⊥ ≤ Rk (S.gen D) ⊥ :=
  ENNReal.le_of_forall_pos_le_add fun ε pos _ => by
    obtain ⟨θ, le, p, -⟩ := ((eventually_rank free cv large room (ENNReal.coe_pos.2 pos)).and (room.eventually cv)).exists
    grw [add_comm D, h.rank_le free (room.convex cv) m (large_smul p large), add_comm _ D, le, rank_mono (sub_le_self D (smul_nonneg p.le large.nonneg))]

variable {wide : ℕ → Set (UltraPower X.F tripleUltrafilter)} {β : Set (X.self.Fn →ₒ X.self.Fn)} {F₀ : Subring X.F} {κ : Diagonal.Kernel B wide β F₀} {t : ℝ} (f : ScaledKernel κ t)

section
variable {A : MatrixSequenceModule X} {Z Z' : A.Sub}

omit [NeZero d] in
theorem onLeft_center {z} (m : z ∈ Subring.center 𝔽) : onLeft f z = κ.S.x (f.φ z) := congrArg κ.S.x (move_center (PartialClassEmbedding.central_map f.φ m) _)

theorem skoda_flow (h : (convex P).Convex) (cv : IsConvex D) {s} (m : s ∈ secs X (t • (D + (2 * d + 1) • h.1))) :
    ∃ w : _ → 𝔽, (∀ j, w j ∈ secs X (t • (D + (2 * d) • h.1))) ∧ ∑ j, onLeft f (axis X h j) * κ.S.x (w j) = κ.S.x s := by
  obtain ⟨s, rfl⟩ := f.flows.onto s
  obtain ⟨w, k, rfl⟩ := skoda h cv (f.flows.secs.1 m)
  exact ⟨(f.φ <| w ·), (f.flows.secs.2 <| k ·), by simp only [map_sum, map_mul, onLeft_center f (Subtype.prop _)]⟩

variable (Z) in
theorem spanned_cover (pos : 0 ≤ t) : IsSpanned (native f A).y fun D => cover f A (t • D) Z :=
  ⟨fun m le => cover_keeps f m (by rw [← smul_add, add_comm]; exact smul_le_smul_of_nonneg_left le pos), fun h _ cv => (f.scene A).T.prod_le.2 <| Set.forall_mem_image2.2 fun s m u i v z => by
    obtain ⟨w, k, e⟩ := skoda_flow f h cv m
    simp only [← e, Finset.sum_smul, map_sum, LinearMap.sum_apply, mul_smul (α := κ.S.E)]
    exact sum_mem fun j _ => Submodule.mem_iSup_of_mem j ⟨_, (f.scene A).T.mul_mem (Set.mem_image2_of_mem (k j) i) z, ((f.scene A).T.smul_mul ..).symm⟩⟩

omit [NeZero d] in
theorem mul_center {z u} (c : z ∈ Subring.center 𝔽) (m : u ∈ κ.S.lat D) (v) : (f.scene A).T.mul u (A.y (raise z) v) = κ.S.y (f.φ z) • (f.scene A).T.mul u v := by
  obtain ⟨s, -, u, i, rfl⟩ := m
  rw [κ.plain.seed] at i; obtain ⟨a, -, u, i, rfl⟩ := i
  replace c := PartialClassEmbedding.central_map f.φ c
  have same : κ.S.onSeed (f.φ z) = κ.S.ι (f.φ z) := (congrArg ev (move_center (PartialClassEmbedding.central_map κ.S.ι c) _)).trans (move_center (PartialClassEmbedding.central_map κ.S.ι c) _)
  rw [← Product.smul_mul, smul_smul, ((PartialClassEmbedding.central_map κ.S.y c).comm _).eq, mul_smul, smul_comm (κ.S.y _), κ.plain.y_smul _ u i, same, smul_smul, ← op_mul,
    ((PartialClassEmbedding.central_map κ.S.ι c).comm _).eq, op_mul, mul_smul, smul_comm _ (op (κ.S.ι _)), Product.mul_smul, ← f.flows.back]; rfl

omit [NeZero d] in
theorem trade_le {B'} (h : Shares B' κ.S) (cv : IsConvex D) (m : t • F ∈ B'.cone) (large : IsLarge E) (low : A.Full Z) (high : A.Full Z') (le : ∀ s ∈ secs X F, Z ≤ Z'.comap (A.y (raise s)))
    (fin : 𝔤 (cover f A (E + D) Z) ⊥ ≠ ∞) : 𝔤 (cover f A (t • F + D) Z ⊔ cover f A D Z') ⊥ ≤ 𝔤 (cover f A (E + D) Z') ⊥ := by
  obtain ⟨g, mem, unit, spans⟩ := h _ m large
  refine length_le_of_map _ (unit_injective (V := (f.scene A).T.A) (unit.map κ.S.x)) (sup_le ((f.scene A).T.prod_le.2 (Set.forall_mem_image2.2 fun s k u i v z => ?_))
    (map_le_iff_le_comap.1 (((f.scene A).T.map_lat mem ..).trans (Gauge.le_closure ..))))
  rw [Submodule.mem_comap, DistribSMul.toLinearMap_apply, ← Product.smul_mul, smul_smul, ← map_mul]
  refine AddSubmonoid.closure_induction (Set.forall_mem_image2.2 fun b p n q => ?_) (by simp) (fun _ _ _ _ a b => by simpa [add_smul] using add_mem a b) (spans cv s k)
  rw [map_mul, p.2, mul_smul, Product.smul_mul]
  exact (Gauge.le_closure_iff _).2 ((f.scene A).flat.y_le (s := b) _ (f.full low) (f.full high) (f.times_le fun c e => le c (f.flows.secs.1 (Eq.symm e ▸ p.1))) fin)
    ⟨_, (f.scene A).T.mul_mem (Set.mem_image2_of_mem q i) z, rfl⟩

omit [NeZero d] in
theorem exists_back {B'} (h : Shares B' κ.S) (m : t • F ∈ B'.cone) (large : IsLarge (t • E)) : ∃ g : κ.S.Eˣ, ∀ ⦃D Z Z'⦄, A.Full Z → A.Full Z' →
    (∀ s ∈ secs X E, Z ≤ Z'.comap (A.y (raise s))) → 𝔤 (cover f A D Z) ⊥ ≠ ∞ →
      cover f A D (⨆ z ∈ scalars X F ∩ secs X F, Z.map (A.y (raise z))) ≤ ((𝔤).closure (cover f A (D + t • F) Z')).comap ((f.scene A).T.act g) := by
  obtain ⟨g, -, unit, spans⟩ := h _ m large
  refine ⟨(unit.map κ.S.y).unit, fun D Z Z' low high le fin => iSup₂_le fun u i => map_le_iff_le_comap.2 (iSup₂_le fun z k => map_le_iff_le_comap.2 fun v x => ?_)⟩
  change κ.S.y g • (f.scene A).T.mul u (A.y (raise z) v) ∈ (𝔤).closure (cover f A (D + t • F) Z')
  rw [mul_center f (scalars_central k.1) i, smul_smul, ← map_mul]
  refine AddSubmonoid.closure_induction (Set.forall_mem_image2.2 fun b p n q => ?_) (by simp) (fun _ _ _ _ a b => by simpa [add_smul] using add_mem a b)
    (spans Wild.Base.convex_zero (f.φ z) ((add_zero (t • F)).symm ▸ f.flows.secs.2 k.2))
  rw [map_mul, ← p.2]
  exact (f.scene A).base_le p.1 q (f.full low) (f.full high) (f.times_le fun c e => le c (f.flows.secs.1 (add_zero (t • E) ▸ e))) fin ⟨_, (f.scene A).T.mul_mem i x, rfl⟩

variable (A) in
structure IsHull (W : (P → ℝ) → A.Sub) : Prop extends IsSpanned (A.y.comp (raise (F := X.F)).toRingHom) W where
  full (D : P → ℝ) : A.Full (W D)

theorem isHull {A : Native X} (L : A.Limit) (V) (O : P → ℝ) (cv : IsConvex O) : IsHull L.host fun D => L.hull V (O + D) where
  keeps {D E D' s} m le := by
    change _ ≤ Submodule.comap (L.host.y (raise s)) _
    rw [L.y_raise]; exact LatticeTranslates.spanned_keeps (mem_sections_iff_termwise.1 (sections_mono₂ (by rw [add_sub_add_left_eq_sub]; exact le_sub_iff_add_le'.2 le) m))
  spans h Q q := LatticeTranslates.spanned_le fun s m v z => by
    obtain ⟨w, k, rfl⟩ := skoda_wide h (isConvex_add₂ cv q) (wide_congr m)
    simp only [map_sum, map_mul, LinearMap.sum_apply]
    exact sum_mem fun j _ => Submodule.mem_iSup_of_mem j ⟨_, LatticeTranslates.mem_spanned (wide_congr (k j)) z, LinearMap.congr_fun (L.y_raise _) _⟩
  full _ c := LatticeTranslates.spanned_keeps (by rw [sub_self]; exact wild_const c)

omit [NeZero d] in
theorem IsHull.le_twist {W b B'} (k : IsHull A W) (h : Shares B' κ.S) (t0 : 0 < t) (cv : IsConvex H) (large : IsLarge H) (room : HasRoom b H) (m : F ∈ B'.cone)
    (top : 𝔤 (W (b + F)) ⊥ ≠ ∞) (fin : 𝔤 (cover f A D (W b)) ⊥ ≠ ∞) (cD : IsConvex D) : Rk (κ.S.gen D) ⊥ * 𝔤 (W (b + F)) ⊥ ≤ 𝔤 (cover f A (D + t • F) (W b)) ⊥ := by
  refine ENNReal.le_of_forall_pos_le_add fun ε ε0 _ => ?_
  obtain ⟨c, c0, more⟩ := room.add (B'.convex m)
  obtain ⟨θ, gap, p, less⟩ := ((k.eventually_gap 𝔤 cv large.nonneg c0 more top (ENNReal.div_pos (ENNReal.coe_pos.2 ε0).ne' (κ.free.finite cD))).and (room.eventually cv)).exists
  have half := large_smul (half_pos p) large
  obtain ⟨g, le⟩ := exists_back (A := A) f h (B'.cone.smul_mem t0.le m) (large_smul t0 half)
  obtain ⟨s, sub, spans⟩ := k.exists_scalars less (B'.convex m) half
  replace le := (cover_mono f le_rfl (spans.trans (Finset.sup_le fun z i => le_iSup₂_of_le z ⟨sub i, scalars_mem (B'.convex m) (sub i)⟩ le_rfl))).trans
    (le (D := D) (k.full _) (k.full b) (fun s m => k.keeps m (le_of_eq (by module))) (ne_top_of_le_ne_top fin (Gauge.mono_left _ (cover_mono f le_rfl
      (k.mono (le_of_eq_of_le (by module) (sub_le_self b half.nonneg)))))))
  replace gap := (Gauge.mono _ (k.mono (le_add_of_nonneg_right (smul_nonneg p.le large.nonneg))) (k.mono (add_sub_right_comm ..).le)).trans gap
  grw [Gauge.triangle 𝔤 _ (W (b - θ • H + F)), gap, mul_add, ENNReal.mul_div_le, add_comm, gen, Gauge.closure_left]
  exact add_le_add_left (((f.scene A).le_row _ (f.full (k.full _))).trans (length_le_of_map _ ((f.scene A).T.injective_act g) le)) _

theorem IsHull.le_cover {W b} (k : IsHull A W) (h : Shares B κ.S) (t0 : 0 < t) (cv : IsConvex H) (large : IsLarge H) (room : HasRoom b H) (m : F ∈ B.cone) (_ : 0 ≤ F) :
    𝔤 (W (b + F)) ⊥ ≠ ∞ → 𝔤 (cover f A D (W b)) ⊥ ≠ ∞ → IsConvex D → Rk (κ.S.gen D) ⊥ * 𝔤 (W (b + F)) ⊥ ≤ 𝔤 (cover f A (D + t • F) (W b)) ⊥ := k.le_twist f h t0 cv large room m

end

variable {A : I → MatrixSequenceModule X} {Z : ∀ i, (A i).Sub}

variable (l Z) in
abbrev IsDeepInProduct : Prop := IsDeep (𝓢 := (f.scene <| A ·)) l Z

variable {f} (cv : IsConvex H) (large : IsLarge H) (room : HasRoom D H)
include cv large room

theorem IsDeepInProduct.margin (deep : IsDeepInProduct l f Z) (pos : 0 < ε) : ∀ᶠ θ : ℝ in 𝓝[>] 0, ∀ ⦃E⦄, IsConvex E → Rk (κ.S.gen E) ⊥ ≤ Rk (κ.S.gen (D + θ • H)) ⊥ →
    ∀ᶠ i in l, ∀ ⦃U V : (native f (A i)).Sub⦄, 𝔤 (U ⊔ V) ⊥ ≤ 𝔤 (cover f (A i) E (Z i)) ⊥ → Rk (κ.S.gen (D - θ • H)) ⊥ * 𝔤 (Z i) ⊥ ≤ 𝔤 V ⊥ → 𝔤 U V ≤ ε := by
  obtain ⟨m, bound⟩ := deep.bounded
  filter_upwards [eventually_rank κ.free cv large room (ENNReal.div_pos (ENNReal.half_pos pos.ne').ne' (ENNReal.coe_ne_top (r := m)))] with θ rank E cE le
  filter_upwards [bound, Below.iff.1 (deep.below κ.free cE) _ (ENNReal.half_pos pos.ne'), deep.finite κ.free cE] with i (bound : 𝔤 (Z i) ⊥ ≤ m) size fin U V u v
  refine ENNReal.le_of_add_le_add_right (ne_top_of_le_ne_top fin ((Gauge.mono_left _ le_sup_right).trans u)) ?_
  rw [← Gauge.sup_self, Gauge.add_of_le _ le_sup_right bot_le]
  refine u.trans (size.trans (show _ * 𝔤 (Z i) ⊥ + _ ≤ _ from ?_))
  grw [le, rank, add_mul, v, bound, mul_comm, ENNReal.mul_div_le, add_assoc, ENNReal.add_halves, add_comm]

omit [NeZero d] cv large room in
theorem le_cover {A : MatrixSequenceModule X} {Z} (full : A.Full Z) (le : E ≤ D) : Rk (κ.S.gen E) ⊥ * 𝔤 Z ⊥ ≤ 𝔤 (cover f A D Z) ⊥ := by
  grw [rank_mono le, gen, Gauge.closure_left]; exact (f.scene A).le_row _ (f.full full)

theorem IsDeepInProduct.eventually_gap (deep : IsDeepInProduct l f Z) (h : Shares B κ.S) (full : ∀ i, (A i).Full (Z i)) (pos : 0 < ε) :
    ∀ᶠ θ : ℝ in 𝓝[>] 0, ∀ F ∈ B.cone, 0 ≤ F → ∀ᶠ i in l, 𝔤 (cover f (A i) (D + θ • H + F) (Z i)) (cover f (A i) (D - θ • H) (Z i)) ≤ ε := by
  filter_upwards [deep.margin cv large room pos, room.eventually cv] with θ small p F k G0
  have more := room.add (isConvex_smul cv θ p.1.le); have up := smul_nonneg p.1.le large.nonneg
  exact (small ((more.add (B.convex k)).convex cv) (h.rank_base κ.free cv large more k)).mono fun i z => z (Gauge.mono_left _ (sup_le le_rfl
    (cover_mono f (le_add_of_le_of_nonneg (le_add_of_le_of_nonneg (sub_le_self _ up) up) G0) le_rfl))) (le_cover (full i) le_rfl)

theorem tendsToZero_trade {W : ∀ i, (P → ℝ) → (A i).Sub} (hull : ∀ i, IsHull (A i) (W i)) (h : Shares B κ.S) (t0 : 0 < t) {b F : I → P → ℝ} (low : ∀ i, HasRoom (b i) H) (base : ∀ i, F i ∈ B.cone ∧ 0 ≤ F i)
    (deep : IsDeepInProduct l f fun i => W i (b i + F i)) : letI U i := cover f (A i) (D + t • F i) (W i (b i)); letI V i := cover f (A i) D (W i (b i + F i))
      TendsToZero l (fun i => 𝔤 (U i) (V i)) ∧ TendsToZero l fun i => 𝔤 (V i) (U i) := by
  simp only [TendsToZero, ENNReal.tendsto_nhds_zero, ← forall₂_and, ← eventually_and]
  intro ε pos
  obtain ⟨θ, small, p, -⟩ := ((deep.margin cv large room pos).and (room.eventually cv)).exists
  have cD := room.convex cv; have cE := isConvex_add₂ (isConvex_smul cv θ) cD; have up := smul_nonneg p.le large.nonneg
  filter_upwards [small cE (rank_mono (add_comm ..).le), deep.finite κ.free cE, deep.bounded.choose_spec] with i z fin top
  replace fin := ne_top_of_le_ne_top fin (Gauge.mono_left _ (cover_mono f le_rfl ((hull i).mono (le_add_of_nonneg_right (a := b i) (base i).2))))
  have sum := trade_le f h cD (B.cone.smul_mem t0.le (base i).1) (large_smul p large) ((hull i).full (b i)) ((hull i).full _) (fun s m => (hull i).keeps m le_rfl) fin
  rw [add_comm (t • F i)] at sum
  exact ⟨z sum (le_cover ((hull i).full _) (sub_le_self _ up)), z (by rwa [sup_comm]) ((mul_le_mul' (rank_mono (sub_le_self _ up)) le_rfl).trans
    ((hull i).le_cover f h t0 cv large (low i) (base i).1 (base i).2 (ne_top_of_le_ne_top ENNReal.coe_ne_top top)
      (ne_top_of_le_ne_top fin (Gauge.mono_left _ (cover_mono f (le_add_of_nonneg_left up) le_rfl))) cD))⟩

end FormsAsCovers.Summit.Far.Second
