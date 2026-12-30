import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.LongSheaves.SecondQuotient.PureSublatticeLimit
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Subquotient.Thickening.FixedAction
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.RelativeFreeModule.Denominators

set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace FormsAsCovers.Summit.Far.Second
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit RamanujanBound Filter Topology Diagonal Pairing
open Subquotient₃ (ScaledKernel)
open scoped ENNReal NNReal

local notation "𝔤" => Grand.ParametrisedFamilies.gauge _

variable {P J : Type} [Divisors P] {d : ℕ} {X : Summit.Model P d} {B : Diagonal.Base X} {D D' E : P → ℝ} {ε : ℝ≥0∞}

theorem flat_le {S : Pairing X} {c} (𝓢 : S.Scene (B := B) c) {Z : Submodule 𝓢.R 𝓢.N} (full : S.IsFull Z) (K L : Set S.U) (s : S.E) :
    Rk (Submodule.span S.Φᵐᵒᵖ K) (S.act s).range * 𝓢.G Z ⊥ ≤ 𝓢.G (𝓢.T.prod K Z) (𝓢.T.prod L ⊤ ⊔ (𝓢.T.act s).range) + 𝓢.G (𝓢.T.prod L Z) (𝓢.T.act s).range := by
  obtain ⟨t, e⟩ := OpField.regular s
  obtain ⟨p, zero, ker⟩ : ∃ p, (𝓢.T.act s).range.map (𝓢.T.act p) = ⊥ ∧ (S.act p).ker ≤ (S.act s).range :=
    ⟨1 - s * t, LinearMap.le_ker_iff_map.1 (by rintro _ ⟨v, rfl⟩; simp [smul_smul, sub_mul, e]), fun v m => ⟨t • v, by simpa [sub_smul, mul_smul, sub_eq_zero, eq_comm (a := v)] using m⟩⟩
  let W := Submodule.span S.Φᵐᵒᵖ (S.act p '' L)
  grw [Gauge.anti_right _ ker, ← Gauge.map_bot, Submodule.map_span, Gauge.triangle _ _ W, add_mul]
  refine add_le_add ((𝓢.flat.positive _ _ full).trans ?_) ((𝓢.flat.positive _ _ full).trans ?_) <;> rw [← Product.map_prod] <;>
    refine (Gauge.anti_right _ ?_).trans (Gauge.map_le ..)
  · rw [Submodule.map_sup, zero, sup_bot_eq, Product.map_prod]; exact Product.prod_mono _ Submodule.subset_span le_rfl
  exact zero.trans_le bot_le

variable {wide : ℕ → Set (UltraPower X.F tripleUltrafilter)} {β : Set (X.self.Fn →ₒ X.self.Fn)} {F₀ : Subring X.F} {κ : Diagonal.Kernel B wide β F₀} {t : ℝ} (f : ScaledKernel κ t) (A : MatrixSequenceModule X)

def onLeft : X.self.Fn →+* κ.S.E := κ.S.x.toRingHom.comp f.zone.hom

abbrev native : Native X := ⟨A.R, (f.scene A).T.A, (Module.toModuleEnd A.R (S := κ.S.E) _).comp (onLeft f)⟩

def cover (D : P → ℝ) (Z : A.Sub) : (native f A).Sub := (f.scene A).row D Z

variable {A} {Z Z' : A.Sub}

@[gcongr] theorem cover_mono (l : D ≤ D') (k : Z ≤ Z') : cover f A D Z ≤ cover f A D' Z' := Product.prod_mono _ (lat_mono l) k

theorem cover_keeps {s} (m : s ∈ secs X E) (l : t • E + D ≤ D') : cover f A D Z ≤ (cover f A D' Z).comap ((native f A).y s) :=
  Submodule.map_le_iff_le_comap.1 (((f.scene A).T.map_lat (f.zone_mem m) D Z).trans (cover_mono f l le_rfl))

theorem full_cover : (native f A).Full (cover f A D Z) := fun c => cover_keeps f (emb_const_mem_secs c le_rfl) (by simp)

theorem span_keeps {s} (m : s ∈ secs X E) (l : t • E + D ≤ D') : Submodule.span κ.S.Φᵐᵒᵖ (κ.S.lat D) ≤ (Submodule.span _ (κ.S.lat D')).comap (κ.S.act (onLeft f s)) :=
  Submodule.span_le.2 fun _ ⟨a, k, u, i, e⟩ => Submodule.subset_span ⟨_, sections_mono₂ l (mul_mem_sections₂ (f.zone_mem m) k), u, i, by simp [← e, onLeft, mul_smul]⟩

theorem images_cover (x : J → X.self.Fn) (D : J → P → ℝ) (Z) :
    images ((native f A).y <| x ·) (fun k => cover f A (D k) Z) = (f.scene A).T.prod (⋃ k, κ.S.act (onLeft f (x k)) '' κ.S.lat (D k)) Z := by
  rw [Product.prod, iSup_iUnion]; exact iSup_congr fun _ => (f.scene A).T.map_prod ..

theorem isPure (full : A.Full Z) (fin : 𝔤 Z ⊥ ≠ ∞) (cv : IsConvex D) (pos : ε ≠ 0) (size : 𝔤 (cover f A D Z) ⊥ ≤ Rk (κ.S.gen D) ⊥ * 𝔤 Z ⊥ + ε) (E : J → P → ℝ) :
    IsPure (native f A) (cover f A D Z) (fun k => cover f A (E k) ⊤) (fun k => cover f A (E k) Z) (ε + ε) := by
  have rank := κ.free.finite cv
  rw [gen, Gauge.closure_left] at rank size
  obtain ⟨δ, δ0, small⟩ := ENNReal.exists_nnreal_pos_mul_lt (ENNReal.mul_ne_top rank fin) pos
  refine ⟨δ, δ0, fun x s l => size.trans ?_⟩
  have share := (gauge_share X.self.C Rk ((Module.toModuleEnd κ.S.Φᵐᵒᵖ (S := κ.S.E) κ.S.U).comp (onLeft f))
    (fun c => span_keeps f (emb_const_mem_secs c le_rfl) (by simp)) rank s).trans (mul_le_mul' (show ‖s‖ₑ ≤ δ from ENNReal.coe_le_coe.2 l.le) le_rfl)
  rw [images_cover, images_cover, ← add_assoc, ← inf_bot_eq (κ.S.act (onLeft f s)).range, Gauge.inf_right, add_mul]
  exact add_le_add_left (add_le_add (flat_le (f.scene A) (f.full full) ..) ((mul_le_mul' share le_rfl).trans ((mul_assoc ..).trans_le small.le))) _

end FormsAsCovers.Summit.Far.Second
