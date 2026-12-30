import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Subquotient.Thickening.RayRows
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.Sheaves.LatticePairs

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Far.Subquotient₃
open CategoryTheory Limits RamanujanBound RamanujanBound.Axes Transport Filter Finset GenericFibreTheory.Rational Robustness.Ranks Diagonal PartialClassEmbedding
open Language.Thick (coh len_coh)
open Transport.Frame (irreg)
open Robustness (Sub Gauged)
open Robustness.Inner (shift)
open Infinity.Thickness (Thick)
open scoped ENNReal NNReal

local notation "𝔤" => Grand.ParametrisedFamilies.gauge _
variable {r b : ℕ} {l : Stage r} {V : Type} [AddCommGroup V] [Module l.c.R V] {ρ : l.B →+* Module.End l.c.R V} {Γ : Sub l.𝒜 ρ} {Q : l.Cx} {η δ : ℝ≥0}

theorem flaw_lattice_of_rounds {N f c} (h : Rounds (ρ := ρ) b N δ Q f) (fin : Γ.IsFinite) (𝔹) [Same l.𝔸 𝔹] (good : ∀ k < r + 2, LatticeTranslates.Row Γ.row η f (c + k • 𝔹.h)) :
    Robustness.Ranks.koszulHomologyLength₃ 𝔹 (Γ.sp PartialClassEmbedding.none) c ≤ 2 ^ (r + 1) * (r + 2) * (r + 3) * η := by
  obtain ⟨X, u, i, sat, w⟩ := h.1.exists_strict f
  have k := (shows_of sat).gives h.1 i w
  obtain ⟨⟨ψ, image⟩, rows, ⟨j⟩⟩ := And.intro k.exists_map (Rate.Fast.Models.rows (X := Q) ⟨⟨i.symm⟩, sat⟩ 0)
  let U : Sub l.𝒜 ρ := Γ ⊔ ⟨_, fun _ _ _ m v => Keeps.range ψ m v⟩
  have finite : U.IsFinite := fin.sup fun D => ne_top_of_le_ne_top (rows D) (le_self_add.trans ((𝔤).range_add_ker (ψ.app D).hom).le |>.trans (Gauged.eq _).ge)
  obtain ⟨v, rank⟩ : ∃ v : Rate.Fast.toSpaces.obj ⟨_, rows⟩ ⟶ U.sp PartialClassEmbedding.none, ∀ D, rank (v.app D) = (𝔤 (ψ.app D).hom.range ⊥).toReal := by
    rw [finite.sp_eq]
    refine ⟨Rate.Fast.toSpaces.map ⟨GrMod.homMk (fun D => ModuleCat.ofHom (Sub.cls D ∘ₗ (ψ.app D).hom.codRestrict (U.row D) fun v => Submodule.mem_sup_right ⟨v, rfl⟩))
      fun a c x m => ModuleCat.hom_ext (LinearMap.ext fun v => .trans (congrArg (Sub.cls c) (Subtype.ext ?_)) (Sub.act_cls m _).symm)⟩, fun D => ?_⟩
    · exact congr($((ψ.comm a c x).trans (_ ≫= GrMod.mk'_act m)) v)
    rw [Rate.Fast.rank_toSpaces, PartialClassEmbedding.erank_eq, QuaternionForms.Gauge.range_left, QuaternionForms.Gauge.range_left]
    congr 2; ext v; exact Sub.cls_eq_zero
  obtain ⟨u, small⟩ := PartialClassEmbedding.exists_incl finite le_sup_left PartialClassEmbedding.none
  have first := abs_koszulHomologyLength_sub_le_sum_isoError (𝔸 := 𝔹) (c := c) u; have second := abs_koszulHomologyLength_sub_le_sum_isoError (𝔸 := 𝔹) (c := c) v; have third := defect_coh_le_sum_irreg (𝔸 := 𝔹) (c := c) Q
  grw [sum_le_sum fun n m => small _ η (((𝔤).self_sup ..).trans_le (by simpa only [k.le, image] using (good n (mem_range.1 m)).le))] at first
  grw [sum_le_sum (g := fun _ => (η : ℝ)) fun n m => by
    obtain ⟨-, z, -, -, y⟩ := good n (mem_range.1 m)
    simp only [k.ge, k.hrank, image] at y z
    change isoError (v.app (c + n • 𝔹.h)) ≤ _
    rw [Line.isoError_eq_sub, rank, finite.len_sp_obj_eq_toReal, Rate.Fast.len_toSpaces]
    have top := ne_top_of_le_ne_top (finite (c + n • 𝔹.h)) ((𝔤).mono_left le_sup_right)
    have a := ENNReal.toReal_mono top ((Rate.Fast.Models.elen_homology_eq_len_rows (X := Q) ⟨⟨i.symm⟩, sat⟩ 0 _).trans_le ((Robustness.Ranks.cohomologyLength_eq ..).ge.trans z))
    have c := ENNReal.toReal_le_add (((𝔤).triangle (U.row _) _ ⊥).trans (add_le_add (((𝔤).sup_self ..).trans_le y) le_rfl)) (by simp) top
    change _ + (𝔤 (U.row _) ⊥).toReal - _ ≤ _; dsimp only at a c ⊢; linarith [ENNReal.coe_toReal η]] at second
  grw [koszulHomologyLength_eq_of_iso (M := coh 0 Q) j, sum_le_sum (g := fun _ => ((r + 1) * η : ℝ)) fun n m => by
    obtain ⟨neg, -, pos, -⟩ := good n (mem_range.1 m)
    change irreg Q (c + n • 𝔹.h) ≤ _
    rw [irreg_eq, side_eq_zero (J := .Iio 0) neg, zero_add]
    refine (hasSum_le (fun j => ?_) (hasSum_side ..) (hasSum_sum_of_ne_finset_zero (s := Ioc 0 (r + 1 : ℤ))
      (f := fun j => if j ∈ Ioc 0 (r + 1 : ℤ) then (η : ℝ) else 0) fun _ m => ite_eq_right m)).trans (by rw [sum_ite_of_true fun _ => id]; simp)
    by_cases p : 0 < j
    · by_cases q : j ≤ r + 1
      · simpa [p, q, len_coh] using ENNReal.toReal_le_coe_of_le_coe (pos j p)
      simp [p, q, len_coh, h.high _ (not_le.1 q)]
    simp [p]] at third
  simp only [sum_const, card_range, nsmul_eq_mul, abs_le] at first second third
  push_cast at first second third; linarith

variable (r) in
theorem exists_back [NeZero r] : ∃ K : ℕ, ∀ o : ℕ, ∃ C ≥ (0 : ℝ), ∀ {l : Stage r} {T : PartialClassEmbedding.Test l.𝔸} {V : Type} [AddCommGroup V] [Module l.c.R V]
    {ρ : l.B →+* Module.End l.c.R V} {Γ Z : Sub l.𝒜 ρ} {η a a'} {ε : ℝ} {Q}, T.Suits l → Γ.IsFinite → Z ≤ Γ → T.Has ρ (K + o) Γ.row η a → T.Has ρ (K + o) Z.row η a' →
    Thick T.ξ Q → 2 * (r + 1) * η ≤ ε → PartialClassEmbedding.Near K ε ((shift Γ (o • l.h)).sp (shift Z (o • l.h))) Q →
      |value T.t ((Shear.tw _ _ (-(o • l.h))).obj Q) - (a - a')| ≤ C * ε := by
  obtain ⟨K, -, upper⟩ := Line.exists_upper r
  refine ⟨K, fun o => ?_⟩
  have c := cost_twist_constant_pos r o
  refine ⟨cost r o * (12 * (K * K)) + 1, by positivity, fun {l T V _ _ ρ Γ Z η a a' ε Q} s fin le ⟨E, f, x, tE, vE⟩ ⟨F, g, y, tF, vF⟩ thick small near => ?_⟩
  let κ : Kind l.𝒜 := ⟨(T.ξ · |>.x) '' .Ioi 0, ∅, ∅⟩; let t (X : l.Cx) := value T.t ((Shear.tw _ _ (-(o • l.h))).obj X)
  have mem {X : l.Cx} (t : Thick T.ξ X) : κ.Has l.h X := ⟨squeeze_zero (fun _ => thin_nonneg ..) (fun θ => (s.norm_res X θ).symm ▸
    thin_le_of (loss_nonneg ..) (Set.forall_mem_image.2 fun δ p m => s.unique p m ▸ le_rfl)) t, nofun, nofun⟩
  obtain ⟨u, v, z, exact⟩ := sup_of_le_left (show PartialClassEmbedding.none ≤ shift Z (o • l.h) from fun _ => bot_le) ▸
    Sub.IsFinite.exists_short (A := shift Γ (o • l.h)) (A₁ := shift Z (o • l.h)) (fun _ => fin _) (fun _ => le _) PartialClassEmbedding.none
  have key (p : ℝ) (unit : |p| = 1) : p * (value T.t E - value T.t F - t Q) / cost r o ≤ 12 * (K * K) * ε := by
    obtain ⟨σ, -, maps, rows, ext⟩ := upper (l := { l with κ }) (t := (p * t · / cost r o)) rfl ⟨nofun, nofun⟩
      (fun _ _ _ e _ _ _ => by
        simp only [t, PartialClassEmbedding.value, ← add_div, ← sum_add_distrib, ← mul_add, chi_additive (𝔸 := l.𝔸) (R := l.c.R) _ (e.map (Shear.tw _ _ (-(o • l.h))))]) fun X k => by
        rw [abs_div, abs_mul, unit, one_mul, abs_of_pos c, div_le_iff₀' c]
        exact (T.bound _ ((s.thick (U := κ.U) (fun δ p => ⟨δ, p, rfl⟩) k.thick).twist l.A.toAmple _)).trans ((s.size_eq _).ge.trans
          (size_tw l.ample.nef (Nat.cast_smul_eq_nsmul ℝ o l.h ▸ (Dom.refl (l.A.nef.smul_mem o.cast_nonneg l.ample.nef)).neg) X))
    have one {M X e} (n : PartialClassEmbedding.Near (l := l) K e M X) (thick) (k : e ≤ ε) : |σ M - p * t X / cost r o| ≤ 4 * (K * (K * ε)) :=
      (n.abs_le le_rfl maps (rows (mem thick))).trans (by gcongr)
    have back (X : l.Cx) : t ((Shear.tw _ _ (o • l.h)).obj X) = value T.t X := by simp [t, PartialClassEmbedding.value, Large.chi]
    have i := abs_le.1 (one (x.isNear fin le_rfl (by simp) s.h le_rfl) (tE.twist l.A.toAmple _) small)
    have j := abs_le.1 (one (y.isNear (fin.mono le) le_rfl (by simp) s.h le_rfl) (tF.twist l.A.toAmple _) small)
    have k := abs_le.1 (one near thick le_rfl)
    have := ext (η := 0) u v z fun n _ => by
      have e := (GrMod.shortExact_iff _).1 exact (n • l.h)
      have : Mono (u.app (n • l.h)) := e.mono_f; have : Epi (v.app (n • l.h)) := e.epi_g
      have k := len_add _ e
      rw [Line.inexact, rank_of_mono, rank_of_epi]; dsimp at k ⊢; linarith
    simp only [back, mul_zero, mul_sub, sub_div] at i j this ⊢; linarith
  have i := (div_le_iff₀ c).1 (key 1 abs_one); have j := (div_le_iff₀ c).1 (key (-1) (by simp))
  change |t Q - _| ≤ _; rw [abs_le] at vE vF ⊢
  constructor <;> nlinarith [mul_nonneg r.cast_nonneg η.coe_nonneg]

end FormsAsCovers.Summit.Far.Subquotient₃
