import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.Sheaves.LatticePresentation
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.Sheaves.LatticeHull

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Far.Boxes
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit RamanujanBound Filter Topology Diagonal Diagonal.PartialClassEmbedding Diagonal.LatticeTranslates
open scoped ENNReal

local notation "𝔤" => Grand.ParametrisedFamilies.gauge _

variable {P : Type} [Divisors P] {d : ℕ} {X : Model P d} {a b c D E U V : P → ℝ} {ρ t θ : ℝ}

theorem isConvex_add₂ (x : IsConvex U) (y : IsConvex V) : IsConvex (U + V) := Divisors.add_mem x y
theorem isConvex_smul (x : IsConvex U) (t : ℝ) (p : 0 ≤ t := by positivity) : IsConvex (t • U) := Divisors.smul_mem p x
theorem isConvex_nsmul (x : IsConvex U) (n : ℕ) : IsConvex (n • U) := Nat.cast_smul_eq_nsmul ℝ n U ▸ isConvex_smul x n
theorem isConvex_sup₂ (x : IsConvex U) (y : IsConvex V) : IsConvex (U ⊔ V) := Divisors.sup_mem x y
theorem isConvex_congr (x : IsConvex U) (e : U = V := by module) : IsConvex V := e ▸ x

structure IsFree (A : Native X) (Γ : (P → ℝ) → A.Sub) (ρ : ℝ) : Prop where
  pos : 0 < ρ
  maps {D a : P → ℝ} {s : X.self.Ring} : s ∈ X.self.all.sec D → Γ a ≤ (Γ (D + a)).comap (A.y (X.self.fn s))
  size {a : P → ℝ} : IsConvex a → 𝔤 (Γ a) ⊥ = .ofReal (ρ * X.vol a)
  spans {a D : P → ℝ} : IsConvex a → IsConvex D → ∃ x : Fin (d + 1) → X.self.Ring, (∀ i, x i ∈ X.self.all.sec D) ∧
    Γ (a + (d + 1) • D) ≤ Finset.univ.sup fun i => (Γ (a + d • D)).map (A.y (X.self.fn (x i)))
  inf {a b c : P → ℝ} : IsConvex a → IsConvex b → IsConvex c → a ⊓ b ≤ c → Γ a ⊓ Γ b ≤ Γ c

variable [NeZero d]

theorem isFree (Y : X.Over) (pos : 0 < ρ) : IsFree (Native.free Y pos) (Free.rows Y pos) ρ := by
  have mono {U V v} (l : U ≤ V) (m : v ∈ Free.rows Y pos U) : v ∈ Free.rows Y pos V := by simpa using Free.smul_mem_rows (Y.flat.all.one (sub_nonneg.2 l)) m
  let : Module (Subring.center Y.flat.Ring) (Free.FreeAmbientModule Y pos) := .compHom _ (Y.flat.fn.comp (Subring.subtype _))
  have exact {D a y} (h : Y.flat.all.IsChart D y) (cv : IsConvex a) (c : _ → Free.FreeAmbientModule Y pos) (m : ∀ S, c S ∈ Free.rows Y pos (a + Finset.card S • D)) (z : Koszul.d y c = 0) :
      ∃ b : _ → Free.FreeAmbientModule Y pos, (∀ S, b S ∈ Free.rows Y pos (a + Finset.card S • D)) ∧ Koszul.d y b = c := by
    obtain ⟨⟨L, x, l, par, rfl⟩, Q, q⟩ := And.intro h (X.exists_near cv)
    have row (j : ℕ) : Free.rows Y pos (a + j • D) = _ := Free.rows_eq (q.add (Tests.Tower.near_nsmul l j))
    exact (Free.koszul_pads par l q (fun S => (row _).le (m S)) (congrFun z)).imp fun b k => ⟨fun S => (row _).ge (k.1 S), funext k.2⟩
  refine ⟨pos, fun m v k => ?_, fun {a} cv => ?_, fun {a D} x y => ?_, fun {a b c} x y z l v m => ?_⟩
  · exact (congrArg (· • (show Free.FreeAmbientModule Y pos from v) ∈ _) (fn_ground Y.flat _)).mp (Free.smul_mem_rows (ground_mem Y.flat m) k)
  · exact (gauge_eq_Rk ..).trans (by obtain ⟨Q, q⟩ := X.exists_near cv; rw [Free.rows_eq q]; exact Free.Rk_pads Y pos q)
  · obtain ⟨y, chart, h⟩ := exists_ground Y.flat y
    choose _ s mem e using h
    refine ⟨s, mem, fun (v : Free.FreeAmbientModule Y pos) m => ?_⟩
    obtain ⟨b, k, eq⟩ := exact chart x (fun T => if T = .univ then v else 0) (fun T => by split <;> [simpa [*, -nsmul_eq_mul] using m; simp])
      (funext fun T => Finset.sum_eq_zero fun i _ => by simp [show T.erase i ≠ .univ from fun e => T.notMem_erase i (e ▸ Finset.mem_univ i)])
    rw [← (congrFun eq .univ).trans (ite_eq_left rfl)]
    refine sum_mem fun i o => zsmul_mem (Finset.le_sup (f := fun i => (Free.rows Y pos (a + d • D)).map ((Native.free Y pos).y (X.self.fn (s i)))) o
      ⟨b (Finset.univ.erase i), by simpa [-nsmul_eq_mul] using k (Finset.univ.erase i), ?_⟩) _
    exact congrArg (· • b _) ((fn_ground Y.flat _).symm.trans (congrArg _ (e i)))
  have top := isConvex_sup₂ (isConvex_add₂ z y) (isConvex_add₂ z x)
  obtain ⟨s, chart, mem, -⟩ := Y.flat.all.params (isConvex_add₂ (isConvex_add₂ x y) (isConvex_nsmul top d))
  let δ (T : Finset (Fin (d + 1))) : Free.FreeAmbientModule Y pos := if T = ∅ then v else 0
  obtain ⟨w, inside, eq⟩ := exact chart z (Koszul.d s δ) (fun S => sum_mem fun i o => zsmul_mem (by
    unfold δ; split
    swap; · simp
    obtain ⟨α, p, β, q, _, -, e⟩ := Y.flat.all.skoda (isConvex_add₂ z y) (isConvex_add₂ z x) (sec_le (fun p => by have := l p; simp [add_mul] at this ⊢; grind) (mem i))
    rw [Tests.Filtration.IsWhole.zero, zero_smul, add_zero] at e
    change Y.flat.fn (s i) • (show Free.FreeAmbientModule Y pos from v) ∈ _
    rw [← Finset.card_erase_add_one o, ‹S.erase i = ∅›, Finset.card_empty, ← e, map_add, add_smul (Y.flat.fn α)]
    exact add_mem (mono (le_of_eq (by module)) (Free.smul_mem_rows p m.1)) (mono (le_of_eq (by module)) (Free.smul_mem_rows q m.2))) _) (Koszul.d_d ..)
  obtain ⟨_, -, e⟩ := exact chart (isConvex_sup₂ x z) (δ - w) (fun S => sub_mem (by unfold δ; split <;> [exact mono (by simp [*]) m.1; simp]) (mono (by gcongr; exact le_sup_right) (inside S)))
    (by rw [map_sub, eq, sub_self])
  rw [show v = w ∅ by simpa [δ, Koszul.d, sub_eq_zero] using (congrFun e ∅).symm]; simpa using inside ∅

class Faithful {A : Native X} (L : A.Limit) : Prop where
  size {Z Γ : A.Sub} : Z ≤ Γ → A.Full Γ → 𝔤 Γ ⊥ ≠ ∞ → 𝔤 (L.lim Z) ⊥ = 𝔤 Z ⊥

theorem Faithful.of {A : Native X} {L : A.Limit} (h : ∀ Γ, A.Full Γ → 𝔤 Γ ⊥ ≠ ∞ → L.Keeps Γ) : Faithful L := ⟨fun l a b => (L.gauge_bot _).antisymm (h _ a b _ l)⟩

namespace IsFree
variable {A : Native X} {Γ : (P → ℝ) → A.Sub} (h : IsFree A Γ ρ) (L : A.Limit)
include h

omit [NeZero d] in
theorem mono : Monotone Γ := fun a _ l _ m => by simpa using h.maps (a := a) (X.self.all.one (sub_nonneg.2 l)) m

omit [NeZero d] in
theorem full (a) : A.Full (Γ a) := (UltraPower.mk_surjective _).forall.2 fun c => by
  simpa [X.self.fn_const] using h.maps (a := a) (Model.Over.const_mem_sub (H := 0) c 0)

theorem size_lim [Faithful L] (cv : IsConvex a) : 𝔤 (L.lim (Γ a)) ⊥ = .ofReal (ρ * X.vol a) :=
  (Faithful.size le_rfl (h.full a) ((h.size cv).trans_ne ENNReal.ofReal_ne_top)).trans (h.size cv)

theorem hull_le [Faithful L] (x : IsConvex a) (y : IsConvex D) : 𝔤 (L.hull (Γ a) D) (L.lim (Γ (a + D))) = 0 := by
  have fin := isConvex_add₂ x y; have one := X.isConvex_first
  obtain ⟨U, cv, le⟩ : ∃ U, IsConvex U ∧ X.first ≤ a + D + U := let ⟨M, l⟩ := Divisors.exists_le fin
    ⟨_, isConvex_add₂ one (isConvex_smul Divisors.majorant_mem |M|), fun p => by
      have := (abs_le.1 ((l p).trans (mul_le_mul_of_nonneg_right (le_abs_self M) (Divisors.majorant_pos p).le))).1; dsimp at this ⊢; linarith⟩
  let H : (convex P).Convex := ⟨_, isConvex_add₂ fin cv⟩
  have big : X.IsBig H := ⟨H.2, X.first_nonneg.trans le, X.vol_first.trans_le (Free.vol_mono X one H.2 le)⟩
  have mem {E V} (e : IsConvex E) (v : IsConvex V) (eq : a + D = E + V) : E ∈ (convex P).under H := by
    refine ⟨1, isConvex_congr (isConvex_add₂ H.2 e), isConvex_congr (isConvex_add₂ v cv) ?_⟩; simp only [H, eq]; module
  have lattice : A.Lattice fun g : Deg H => Γ g := ⟨fun a b s m => by simpa using h.maps (a := a) m, fun ⟨g, t, k, _⟩ =>
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (((𝔤).mono_left (h.mono fun p => by
      have := mul_nonneg (neg_le_iff_add_nonneg.1 (neg_le_abs t)) (big.2 p); dsimp at this ⊢; linarith)).trans (h.size (isConvex_add₂ k (isConvex_smul H.2 |t|))).le)⟩
  refine bot_unique ((ge_of_tendsto (ENNReal.Tendsto.sub (ENNReal.tendsto_ofReal ((X.tendsto_vol H.2 fin).const_mul ρ)) tendsto_const_nhds (.inl ENNReal.ofReal_ne_top))
    (eventually_mem_nhdsWithin.mono fun δ (δ0 : 0 < δ) => ENNReal.le_sub_of_add_le_right ENNReal.ofReal_ne_top ?_)).trans (tsub_self _).le)
  rw [← h.size_lim L fin, ← h.size_lim L (isConvex_add₂ (isConvex_smul H.2 δ) fin), ← (𝔤).add_of_le (L.mono (h.mono (le_add_of_nonneg_left (smul_nonneg δ0.le big.2)))) bot_le]
  exact add_le_add (((𝔤).mono_left (L.hull_le big lattice ⟨a, mem x y rfl⟩ ⟨D, mem y x (add_comm ..)⟩ δ0)).trans
    (((𝔤).closure_left ..).trans_le ((𝔤).mono_left (L.mono (h.mono (le_of_eq (show D + a + δ • H.1 = _ by module))))))) le_rfl

theorem le_hull (x : IsConvex a) (y : IsConvex D) (n : ℕ) : L.lim (Γ (a + d • D + n • D)) ≤ L.hull (Γ (a + d • D)) (n • D) := by
  induction n with
  | zero => rw [zero_smul, add_zero]; exact fun v m => by simpa using mem_spanned (w := L.w) (X.self.wide.one le_rfl) m
  | succ n ih =>
  obtain ⟨s, mem, le⟩ := h.spans (isConvex_add₂ x (isConvex_nsmul y n)) y
  refine (L.mono ((h.mono (le_of_eq (by module))).trans le)).trans ((Finset.apply_sup_eq_sup_comp L.lim L.sup L.bot).trans_le (Finset.sup_le fun i _ => ?_))
  rw [Function.comp_apply, ← L.map, add_right_comm, Submodule.map_le_iff_le_comap]
  exact ih.trans (spanned_keeps (by rw [succ_nsmul, add_sub_cancel_left]; exact X.self.steady_mem (mem i)))

set_option maxHeartbeats 600000 in
theorem size_hull [Faithful L] (x : IsConvex a) (large : IsLarge a) (y : IsConvex D) : 𝔤 (L.hull (Γ a) D) ⊥ = .ofReal (ρ * X.vol (a + D)) := by
  refine le_antisymm (((𝔤).triangle ..).trans_eq (by rw [h.hull_le L x y, zero_add]; exact h.size_lim L (isConvex_add₂ x y))) ?_
  obtain ⟨M, M0, le⟩ : ∃ M ≥ 0, ∀ p, |D p| ≤ M * a p := let ⟨M, l⟩ := Divisors.exists_le y; let ⟨c, _, k⟩ := large
    ⟨|M| * c, by positivity, fun p => (l p).trans ((mul_le_mul (le_abs_self M) (k p) (Divisors.majorant_pos p).le (abs_nonneg M)).trans (mul_assoc ..).ge)⟩
  have fin := isConvex_add₂ x y
  refine le_of_tendsto (x := 𝓝[>] (0 : ℝ)) (ENNReal.tendsto_ofReal (m := fun s => ρ * ((1 + s)⁻¹ ^ d * X.vol (s • D + (a + D)))) (.const_mul ρ (by
    simpa using (((by fun_prop (disch := simp) : ContinuousAt (fun s : ℝ => (1 + s)⁻¹ ^ d) 0)).mono_left nhdsWithin_le_nhds).mul (X.tendsto_vol y fin))))
    (eventually_mem_nhdsWithin.mono fun s (s0 : 0 < s) => ?_)
  obtain ⟨n, n0, big⟩ := ((eventually_gt_atTop 0).and ((tendsto_const_div_atTop_nhds_zero_nat (d * M)).eventually_le_const
    (half_pos (sub_pos.2 (inv_lt_one_of_one_lt₀ (lt_add_of_pos_right 1 s0)))))).exists
  rw [← X.vol_smul (isConvex_add₂ (isConvex_smul y s) fin) (by positivity), ← h.size_lim L (isConvex_smul (isConvex_add₂ (isConvex_smul y s) fin) (1 + s)⁻¹),
    show (1 + s)⁻¹ • (s • D + (a + D)) = (1 + s)⁻¹ • a + D by match_scalars <;> field_simp; ring]
  have small p : |d * ((n : ℝ)⁻¹ * D p)| ≤ (1 - (1 + s)⁻¹) / 2 * a p := by
    have : 0 ≤ a p := large.nonneg p
    grw [← big, abs_mul, abs_mul, le p]; exact le_of_eq (by simp; ring)
  have key := h.le_hull L (isConvex_smul x ((1 + (1 + s)⁻¹) / 2)) (isConvex_smul y (n : ℝ)⁻¹) n
  rw [show n • (n : ℝ)⁻¹ • D = D by match_scalars; field_simp] at key
  refine (𝔤).mono_left ((L.mono (h.mono fun p => ?_)).trans (key.trans (L.hull_mono (h.mono fun p => ?_)))) <;>
    simp only [Pi.add_apply, Pi.smul_apply, nsmul_eq_mul d (_ : ℝ), smul_eq_mul] <;> linarith [abs_le.1 (small p)]

theorem inf_hull [Faithful L] (x : IsConvex a) (large : IsLarge a) (u : IsConvex U) (v : IsConvex V) (y : IsConvex D) (l : U ⊓ V ≤ D) :
    𝔤 (L.hull (Γ a) U ⊓ L.hull (Γ a) V) (L.hull (Γ a) D) = 0 := by
  have null {Z W : Submodule L.R L.N} (k : 𝔤 Z W = 0) (le : 𝔤 W ⊥ ≤ 𝔤 Z ⊥) (fin : 𝔤 W ⊥ ≠ ∞) : 𝔤 W Z = 0 := by
    have e := ((𝔤).sup_left Z W ⊥).symm.trans (sup_comm Z W ▸ (𝔤).sup_left W Z ⊥)
    rw [sup_bot_eq, sup_bot_eq, k] at e; exact bot_unique (ENNReal.le_of_add_le_add_left fin ((add_le_add le le_rfl).trans e.le))
  have modular {R N : Type} [Ring R] [BigLength R] [AddCommGroup N] [Module R N] (Z W : Submodule R N) : 𝔤 (Z ⊔ W) ⊥ + 𝔤 (Z ⊓ W) ⊥ = 𝔤 Z ⊥ + 𝔤 W ⊥ := by
    rw [(𝔤).sup_left, sup_bot_eq, add_assoc, inf_comm, ← (𝔤).inf_right, inf_bot_eq]
  have top := isConvex_add₂ x (isConvex_sup₂ u v); have fin := (h.size top).trans_ne ENNReal.ofReal_ne_top
  have p := h.mono (add_le_add (le_refl a) (le_sup_left : U ≤ U ⊔ V)); have q := h.mono (add_le_add (le_refl a) (le_sup_right : V ≤ U ⊔ V))
  have size {Z} (l : Z ≤ Γ (a + U ⊔ V)) := Faithful.size (L := L) l (h.full _) fin
  have e := modular (L.lim (Γ (a + U))) (L.lim (Γ (a + V)))
  rw [← L.sup, size p, size q, size (sup_le p q), ← modular (Γ _), ENNReal.add_right_inj (ne_top_of_le_ne_top fin ((𝔤).mono_left (sup_le p q)))] at e
  refine (𝔤).zero_trans (bot_unique (((𝔤).inf_le_add ..).trans ((add_le_add (((𝔤).mono_left inf_le_left).trans (h.hull_le L x u).le)
    (((𝔤).mono_left inf_le_right).trans (h.hull_le L x v).le)).trans (add_zero _).le))) ((𝔤).zero_trans
      (null ((𝔤).eq_zero (le_inf (L.mono inf_le_left) (L.mono inf_le_right))) (e.trans (size (inf_le_of_left_le p)).symm).le
        (e.trans_ne (ne_top_of_le_ne_top fin ((𝔤).mono_left (inf_le_of_left_le p))))) ((𝔤).zero_trans
      ((𝔤).eq_zero (L.mono (h.inf (isConvex_add₂ x u) (isConvex_add₂ x v) (isConvex_add₂ x y) (by grw [← add_inf, l])))) ?_))
  exact null (h.hull_le L x y) ((h.size_lim L (isConvex_add₂ x y)).trans (h.size_hull L x large y).symm).le ((h.size_lim L (isConvex_add₂ x y)).trans_ne ENNReal.ofReal_ne_top)

end IsFree
end FormsAsCovers.Summit.Far.Boxes
