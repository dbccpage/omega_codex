import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.LongSheaves.SecondQuotient.DivisorTransfer
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Line.WordRegularity
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.UltralimitComparison.GeneralVectorIndependence

set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace FormsAsCovers.Summit.Far.Second
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit Filter Topology Diagonal Pairing
open Submodule (span map_le_iff_le_comap)
open Subquotient₃ (ScaledKernel)
open Seeds (raise)
open Boxes (isConvex_add₂ isConvex_smul isConvex_nsmul isConvex_congr)
open scoped ENNReal NNReal

local notation "𝔤" => Grand.ParametrisedFamilies.gauge _

section
variable {A A' R V : Type} [Ring A] [Ring A'] [Ring R] [AddCommGroup V] [Module R V] {n r : ℕ} {G : Gauge R} {ρ : A →+* Module.End R V} {x : Fin n → Subring.center A}
  {M M' : Submodule R V} {ε : ℝ≥0∞}

theorem gap_congr {σ : A' →+* Module.End R V} {y : Fin n → Subring.center A'} (e : ∀ j, ρ (x j) = σ (y j)) : gap G ρ x M M' = gap G σ y M M' := by
  rw [gap, gap, show delta ρ x = delta σ y from LinearMap.ext fun c => funext fun T => by simp only [delta_apply, e]]

theorem gap_le_of (k : ∀ j, M ≤ M'.comap (ρ (x j))) (fin : G M' ⊥ ≠ ∞) (l : 2 ^ n * G M' ⊥ ≤ spent G ρ x M' + spent G ρ x M + ε) : gap G ρ x M M' ≤ ε := by
  have e := gap_add (G := G) k; rw [add_comm (gap ..), ← add_assoc] at e
  exact ENNReal.le_of_add_le_add_left (ne_top_of_le_ne_top (ENNReal.mul_ne_top (by simp) fin) (le_self_add.trans e.le)) (e.trans_le l)

variable [RamanujanBound.BigLength R]

open RamanujanBound RamanujanBound.Axes Robustness.Hodge in
open _root_.FormsAsCovers.Sheaf in
theorem defect_le_sum_gap {σ : MvPolynomial (Fin (r + 1)) ℤ →+* Module.End R V} {x : Fin (r + 1) → Subring.center A} {N} (k : PartialClassEmbedding.Keeps (spaceDeg r) σ N) (e : ∀ j, σ (.X j) = ρ (x j)) (a) :
    PartialClassEmbedding.koszulIrregularity σ N a ≤ ∑ j ∈ .Icc (-(r + 1) : ℤ) 0, gap 𝔤 ρ x (N (a + j - 1)) (N (a + j)) := by
  have act {a b s} (m : s ∈ spaceDeg r 1) (e : b - a = 1) v : (k.mod.act a b s v).1 = σ s v.1 := by rw [GrMod.mk'_act (e ▸ m)]; rfl
  have val {a b : ℤ} (eq : b - a = 1) v : (kos (space r) k.mod a b v · |>.1) = Second.delta ρ x (v · |>.1) := funext fun U => by
    let _ := Module.compHom V (σ.comp (Subring.center _).subtype)
    rw [FormsAsCovers.Summit.Far.Line.kos_eq_block, Summit.Model.block_apply, Second.delta_apply]
    simp only [← e]
    exact (Submodule.coe_sum ..).trans ((Finset.sum_congr rfl fun T _ => act (coef_mem (𝔸 := space r) U T) eq _).trans (Koszul.d_eq_sum (M := V) (space r).cen (v · |>.1) U).symm)
  obtain ⟨_, h⟩ := presents_single (𝔸 := space r) (M := k.mod) (c := 0) (y := (space r).cen) (N := k.mod) (fun a => .ofEq _ _ (congrArg N (by simp [space])))
    fun i a v => Subtype.ext ((act ((space r).mem i) (by simp) _).trans (act ((space r).mem i) (by simp [space]) v).symm)
  rw [k.koszulIrregularity_eq_total, PartialClassEmbedding.total_eq_sum]
  refine Finset.sum_le_sum fun j _ => (h.kl_eq (b := a + j) rfl (by simp [space])).trans_le ?_
  generalize a + j = b, j + (r + 1) = p
  refine ((Gauge.mono _ (fun v z => ?_) ?_).trans (Gauge.map_le _ (f := part (r := r) k.mod p b) (kos (space r) k.mod b (b + 1)).ker (kos (space r) k.mod (b - 1) b).range)).trans
    ((Gauge.mono _ (fun v z => ?_) ?_).trans (Gauge.comap_le _ (f := (N b).subtype.compLeft _) ..))
  · let w : Finset (Fin (r + 1)) → k.mod.obj b := fun U => if h : (U.card : ℤ) = p then v ⟨U, h⟩ else 0
    have back : part k.mod p b w = v := funext fun U => dite_eq_left U.2
    refine ⟨w, funext fun U => (congrFun (delta_part (𝔸 := space r) (sub_add_cancel (U.card : ℤ) 1) rfl w) ⟨U, rfl⟩).symm.trans
      (congrFun (g := (0 : Idx r U.card → k.mod.obj (b + 1))) ?_ _), back⟩
    generalize (U.card : ℤ) = q
    obtain ⟨o, rfl⟩ : ∃ o, o + 1 = q := ⟨_, sub_add_cancel ..⟩
    rw [add_sub_cancel_right]
    obtain rfl | n := eq_or_ne o p
    · rwa [back]
    rw [show part k.mod o b w = 0 from funext fun U => dite_eq_right (U.2.trans_ne n), map_zero]
  · rintro _ ⟨_, ⟨v, rfl⟩, rfl⟩; exact ⟨_, delta_part (𝔸 := space r) (M := k.mod) (sub_add_cancel p 1) (sub_add_cancel b 1) v⟩
  · exact ⟨fun T _ => (v T).2, (val (add_sub_cancel_left ..) v).symm.trans (by rw [LinearMap.mem_ker.1 z]; rfl)⟩
  exact fun v ⟨w, m, eq⟩ => ⟨fun T => ⟨w T, m T trivial⟩, funext fun T => Subtype.ext (congrFun ((val (sub_sub_cancel b 1) fun T => ⟨w T, m T trivial⟩).trans eq) T)⟩

end

variable {P I : Type} [Divisors P] {d n : ℕ} {X : Summit.Model P d} {B : Diagonal.Base X} {D D' : P → ℝ} {l : Filter I} {h : (convex P).Convex}

local notation "𝔽" => X.self.Fn

theorem nearlyRegular_of_gap_le {A : Native X} {Z : Deg h → _} (k : A.Lattice Z) {N : ℕ} {η : ℝ≥0}
    (le : ∀ n ≤ N, gap 𝔤 A.y (axis X h) (Z (n • (convex P).polar h - (convex P).polar h)) (Z (n • (convex P).polar h)) ≤ η / (d + 2)) :
    PartialClassEmbedding.IsNearlyRegularLattice (X.self.all.axes h) (A.action h).hom N Z η := by
  refine ⟨fun _ _ => k.finite _, fun a p q => (defect_le_sum_gap (ρ := A.y) (x := axis X h) (fun _ _ _ m => k.keeps (by rw [← map_sub]; exact (X.self.all.axes h).toSpace.mem _ _ m))
    (fun j => (congrArg _ ((X.self.all.axes h).toSpace.ring_x j)).trans ((A.action h).hom_eq ((X.self.all.axes h).mem j))) a).trans
      ((Finset.sum_le_card_nsmul _ _ (η / (d + 2) : ℝ≥0∞) fun j m => ?_).trans ?_)⟩
  · obtain ⟨n, e⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ a + j by rw [Finset.mem_Icc] at m; omega)
    rw [Function.comp_apply, Function.comp_apply, map_sub, e, PartialClassEmbedding.deg_nat, show (X.self.all.axes h).toSpace.deg 1 = _ from (PartialClassEmbedding.deg_nat 1).trans (one_smul ..)]
    exact le n (by rw [Finset.mem_Icc] at m; omega)
  rw [show (Finset.Icc (-(d + 1) : ℤ) 0).card = d + 2 by rw [Int.card_Icc]; omega, nsmul_eq_mul]; push_cast; exact ENNReal.mul_div_le

def along {F G : Type} [OpField F] [OpField G] (φ : F →ₒ G) (x : Fin n → Subring.center F) (j : Fin n) : Subring.center G := ⟨_, PartialClassEmbedding.central_map φ (x j).2⟩

theorem IsWhole.along {F G : Type} [OpField F] [OpField G] {x : Fin n → _} (φ : F →ₒ G) : IsWhole x → IsWhole (along φ x)
  | ⟨w, e⟩ => ⟨(φ <| w ·), by simpa only [map_sum, map_mul, map_one] using! congrArg φ e⟩

theorem whole_axis [NeZero d] (pos : 0 ≤ h.1) : IsWhole (axis X h) :=
  (skoda (X := X) h Wild.Base.convex_zero (one_mem_secs_of_nonneg (add_nonneg le_rfl (nsmul_nonneg pos _)))).imp fun w e =>
    (Finset.sum_congr rfl fun j _ => ((axis X h j).2.comm _).symm.eq).trans e.2

variable {wide : ℕ → Set (UltraPower X.F tripleUltrafilter)} {β : Set (X.self.Fn →ₒ X.self.Fn)} {F₀ : Subring X.F} {κ : Diagonal.Kernel B wide β F₀} {t : ℝ} (f : ScaledKernel κ t)
  (x : Fin n → Subring.center X.self.Fn)

abbrev generic : 𝔽 →+* Module.End κ.S.Φᵐᵒᵖ κ.S.U := (Module.toModuleEnd κ.S.Φᵐᵒᵖ (S := κ.S.E) κ.S.U).comp (onLeft f)

abbrev joint (A : MatrixSequenceModule X) : κ.S.E →+* Module.End A.R (native f A).N := Module.toModuleEnd A.R (S := κ.S.E) (f.scene A).T.A

theorem spent_left {A : MatrixSequenceModule X} {Z} (full : A.Full Z) : spent Rk (generic f) x (span _ (κ.S.lat D)) * 𝔤 Z ⊥ ≤ spent 𝔤 (native f A).y x (cover f A D Z) := by
  obtain ⟨e, u, -⟩ := Robustness.Bridge.exists_units_off (K := X.self.C) (Finset (Fin n)) Set.countable_empty
  have comm i j S T : Commute (emb _ 𝔽 (e i j)) (Regular.koszul (x · |>.1) S T) := .sum_right _ _ _ fun k _ => ((x k).2.comm _).symm.smul_right _
  rw [spent, spent, delta, delta, Regular.gauge_matrix _ _ (u.map (emb _ 𝔽).toRingHom) comm (fun _ _ _ => span_keeps f (emb_const_mem_secs _ le_rfl) (by simp)) ∅,
    Regular.gauge_matrix _ _ (u.map (emb _ 𝔽).toRingHom) comm (fun _ _ _ => full_cover f _) ∅, mul_assoc, ← images, ← images, images_cover]
  refine mul_le_mul_right (le_of_eq_of_le ?_ ((f.scene A).le_row _ (f.full full))) _
  simp only [images, Submodule.map_span, Submodule.span_iUnion]; rfl

theorem spent_right {A : MatrixSequenceModule X} {Z} (full : A.Full Z) :
    Rk (κ.S.gen D) ⊥ * spent 𝔤 A.y (along raise x) Z ≤ spent 𝔤 (joint f A) (along κ.S.y (along f.φ x)) (cover f A D Z) := by
  let T := κ.S.product A.R (Finset (Fin n) → ScaledKernel.Space A f)
  let swap : T.A →ₗ[A.R] Finset (Fin n) → (f.scene A).T.A := ⟨⟨fun a S => (Pi.evalAddMonoidHom _ S).comp a, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  rw [gen, Gauge.closure_left]
  refine ((κ.flat 𝔤).positive (N := Finset (Fin n) → ScaledKernel.Space A f) _ ⊥ (Z := (chains Z).map (delta A.y (along raise x))) ?_).trans ((Gauge.anti_right _ bot_le).trans ?_)
  · rintro c m _ ⟨v, k, rfl⟩; exact ⟨onAll _ A.y (f.ψ c) v, fun S _ => f.full full c m _ (k S trivial), delta_onAll ..⟩
  refine (Gauge.map_eq _ (f := swap) (fun a b e => AddMonoidHom.ext fun u => funext fun S => DFunLike.congr_fun (F := _ →+ _) (congrFun e S) u) ..).ge.trans
    (Gauge.mono _ (map_le_iff_le_comap.2 (T.prod_le.2 ?_)) bot_le)
  rintro u m _ ⟨v, k, rfl⟩
  refine ⟨fun S => (f.scene A).T.mul u (v S), fun S _ => (f.scene A).T.mul_mem m (k S trivial), funext fun S => ?_⟩
  change _ = (f.scene A).T.mul u (delta A.y (along raise x) v S)
  rw [delta_apply, delta_apply]
  exact ((map_sum ..).trans (Finset.sum_congr rfl fun j _ => (map_zsmul ..).trans (congrArg _ (mul_center f (x j).2 m _)))).symm

variable {f x} {A : I → MatrixSequenceModule X} {Z Z' : ∀ i, (A i).Sub}

theorem IsDeepInProduct.fades {K : Type} [Ring K] {ρ : ∀ i, K →+* Module.End (A i).R (native f (A i)).N} {x : I → Fin n → Subring.center K} {M : ∀ i, (native f (A i)).Sub}
    (deep : IsDeepInProduct l f Z) (cv : IsConvex D) (keeps : ∀ i j, M i ≤ (cover f (A i) D (Z i)).comap (ρ i (x i j).1))
    (le : ∀ i, 2 ^ n * (Rk (κ.S.gen D) ⊥ * 𝔤 (Z i) ⊥) ≤ spent 𝔤 (ρ i) (x i) (cover f (A i) D (Z i)) + spent 𝔤 (ρ i) (x i) (M i)) :
    TendsToZero l fun i => gap 𝔤 (ρ i) (x i) (M i) (cover f (A i) D (Z i)) := ENNReal.tendsto_nhds_zero.2 fun ε pos => by
  filter_upwards [deep.finite κ.free cv, Below.iff.1 (deep.below κ.free cv) (ε / 2 ^ n) (ENNReal.div_pos pos.ne' (by simp))] with i fin size
  exact gap_le_of (keeps i) fin ((mul_le_mul_right size _).trans ((mul_add ..).trans_le (add_le_add (le i) ENNReal.mul_div_le)))

theorem IsDeepInProduct.left (deep : IsDeepInProduct l f Z) (full : ∀ i, (A i).Full (Z i)) (cv : IsConvex D') (le : t • h.1 + D ≤ D')
    (zero : gap Rk (generic f) (axis X h) (span _ (κ.S.lat D)) (span _ (κ.S.lat D')) = 0) :
    TendsToZero l fun i => gap 𝔤 (native f (A i)).y (axis X h) (cover f (A i) D (Z i)) (cover f (A i) D' (Z i)) :=
  deep.fades cv (fun _ j => cover_keeps f (scalars_mem h.2 (axis_mem h j)) le) fun i => by
    rw [← mul_assoc, gen, Gauge.closure_left, ← gap_add (ρ := generic f) fun j => span_keeps f (scalars_mem h.2 (axis_mem h j)) le, zero, zero_add, add_mul]
    exact add_le_add (spent_left f _ (full i)) (spent_left f _ (full i))

theorem keeps_right {A : MatrixSequenceModule X} {Z Z' : A.Sub} {j} (le : Z ≤ Z'.comap (A.y (along raise x j))) :
    cover f A D Z ≤ (cover f A D Z').comap (joint f A (along κ.S.y (along f.φ x) j)) :=
  (f.scene A).T.prod_le.2 fun _ m v k => Set.mem_of_eq_of_mem (s := cover f A D Z') (mul_center f (x j).2 m v).symm ((f.scene A).T.mul_mem (Z := Z') m (le k))

theorem IsDeepInProduct.right {x : I → Fin n → _} (deep : IsDeepInProduct l f Z') (full : ∀ i, (A i).Full (Z i) ∧ (A i).Full (Z' i)) (cv : IsConvex D)
    (keeps : ∀ i j, Z i ≤ (Z' i).comap ((A i).y (along raise (x i) j))) (zero : ∀ i, gap 𝔤 (A i).y (along raise (x i)) (Z i) (Z' i) = 0) :
    TendsToZero l fun i => gap 𝔤 (joint f (A i)) (along κ.S.y (along f.φ (x i))) (cover f (A i) D (Z i)) (cover f (A i) D (Z' i)) :=
  deep.fades cv (fun i j => keeps_right (keeps i j)) fun i => by
    rw [mul_left_comm, ← gap_add (keeps i), zero, zero_add, mul_add]; exact add_le_add (spent_right f _ (full i).2) (spent_right f _ (full i).1)

end FormsAsCovers.Summit.Far.Second
