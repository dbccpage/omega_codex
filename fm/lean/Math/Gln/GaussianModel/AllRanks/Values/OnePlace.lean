import Gln.GaussianModel.AllRanks.Values.TorsionPointValues
import Gln.GaussianModel.AllRanks.Values.Profiles
import Gln.GaussianModel.AllRanks.Values.Analysis.Main
import Gln.GaussianModel.AllRanks.Laplacian.ExactQuotient
import Gln.GaussianModel.AllRanks.Weight.Points.Closure

noncomputable section

namespace Grand.Value
open GaussianFoundations GaussianFoundations.Laurent GaussianFoundations.Galois QuaternionForms Set Filter Topology MeasureTheory FunField Pointwise
open Maass (Profile)

variable {E L : Type} [VField E] [VField L] {n : ℕ} [NeZero n] {A : Maass.Curve (lin E) (FarGroup n) (FarGroup n)} {G : Test (Fin n) ℝ →ₗ[ℝ] ℝ}

def Linked.HoldsOn (d : Linked n) (A : Maass.Curve (lin E) (FarGroup n) (FarGroup n)) (G : Test (Fin n) ℝ →ₗ[ℝ] ℝ) : Prop :=
  ∃ T ∈ A.frames, T.width = 2 ∧ T.unit = 2⁻¹ ∧
    (∀ ψ ∈ [d.hψ.profile, d.hψ'.profile], ∀ g ∉ (tsupport d.hβ.profile)⁻¹ * tsupport ψ, IntegrablyTransversal A Spans 1 T ψ d.hβ.profile {g}ᶜ) ∧
    ∃ κ, ∀ᵐ u, u ∉ d.poles → Tendsto (fun k => 2 * (capped k (T.K (d.cell u)) (T.K d.hψ.profile) - capped k (T.K (d.cell u)) (T.K d.hψ'.profile)))
      atTop (𝓝 (G (Test.translate (-u) d.div) + κ))

theorem Linked.HoldsOn.holds [A.IsLine] [HasPure L] {F : FunField (lin L) (FarGroup n)} [F.Line] [F.Closed] {e : A.Ext F.curve} {φ : E →ᵥ L} (z : e.pt 1 = 0)
    (fr : ∀ T ∈ A.frames, e.frame T ∈ F.var.frames) (he : ∀ X : (lin E).Sub Unit, e.emb X = F.emb (linEmb φ.toOpHom X)) {d : Linked n} (h : d.HoldsOn A G) :
    d.Holds F.laplacian G := by
  obtain ⟨T, m, w, u, bridged, κ, values⟩ := h
  have p : 0 < d.hβ.profile.mass := by simp
  have l : d.hβ.profile.mass ≤ (e.frame T).width := by simp [e.width_eq m, w]
  have one : (e.frame T).unit * (e.frame T).width = 1 := by simp [e.width_eq m, e.unit_eq m, w, u]
  have key {ψ} (b : IsBump ψ) (mem : b.profile ∈ [d.hψ.profile, d.hψ'.profile]) (sub : tsupport ψ - tsupport d.β ⊆ d.poles) : ∃ a : 𝒪 L,
      F.emb (ran (a : L)) = (e.frame T).K (b.profile.about 0) ∧ HasPoles F.laplacian d.poles (fun k => (FunField.cell (fr T m) p l).exponent a k) ∧
      ∀ (k : ℕ) x, (FunField.cell (fr T m) p l).exponent a k (F.shift (F.tor (Grand.shift x)) F.zero) = 2 * capped k (T.K (d.cell x)) (T.K b.profile) := by
    obtain ⟨a, i, r⟩ : ∃ a : 𝒪 L, a * a = a ∧ ran (a : L) = linEmb φ.toOpHom (T.K (b.profile.about 1)) :=
      have ⟨a, h, i, r⟩ := exists_int_idem (linEmb φ.toOpHom (T.K (b.profile.about 1))); ⟨.mk a h, 𝒪.ext i, r⟩
    have span : F.emb (ran (a : L)) = (e.frame T).K (b.profile.about 0) := by rw [r, ← he, ← e.K_about m, z]
    have le : ran (a : L) ≤ (FunField.cell (fr T m) p l).N := by
      rw [← F.emb.le_iff, span, cell_N, F.emb_down (F.var.const_K_zero (fr T m))]; exact Maass.Frame.K_le ..
    have mono : Monotone fun k : ℕ => (FunField.cell (fr T m) p l).exponent a k := fun j k h => ContinuousMap.le_def.2 fun x => by
      simp only [System.exponent_eq _ _ (Nat.cast_nonneg _)]
      exact intervalIntegral.integral_mono_interval le_rfl j.cast_nonneg (Nat.cast_le.2 h) (.of_forall fun _ => System.tail_nonneg _ _ le)
        ((System.antitone_tail _ x a).intervalIntegrable (μ := volume))
    refine ⟨a, span, ⟨fun k => (exponent_mem le k.cast_nonneg).1, mono, ⟨_, fun k => (exponent_mem le k.cast_nonneg).2⟩, fun {x} out => ?_⟩, fun k x => ?_⟩
    · obtain ⟨g, n, only⟩ : ∃ g ∉ d.poles, ∀ y ∈ ({Grand.shift g}ᶜ : Set _), (F.point (F.tor y)).space ≠ x := by
        obtain ⟨g, rfl⟩ | n := em (∃ g, (F.point (F.tor (Grand.shift g))).space = x)
        · exact ⟨g, fun m => out g m (by simp), fun y n e => n (F.tor_injective (F.point_injective e))⟩
        exact ((ne_univ_iff_exists_notMem _).1 d.isCompact_poles.ne_univ).imp fun g m => ⟨m, fun y _ e => n ⟨Grand.shift.symm y, e⟩⟩
      obtain ⟨α, pos, H⟩ := cauchy_exponent z fr he m (by simp [w, u]) (by norm_num [w]) p l i r (bridged _ mem (Grand.shift g) fun m => n (sub (b.mem_sub d.hβ m))) only
      refine ⟨fun y => α (Grand.shift y), ⟨α.continuous, α.hasCompactSupport, α.nonneg⟩, pos, fun ε q => (H ε q).imp fun k H => H.mono fun y H j => ?_⟩
      obtain h | h := le_total k j
      · exact H j h
      exact (integral_nonpos fun _ => mul_nonpos_of_nonneg_of_nonpos (α.nonneg _) (sub_nonpos.2 (mono h _))).trans q.le
    have : (F.point 0).K (e.frame T) (d.cell x) = linEmb φ.toOpHom (T.K (d.cell x)) := by
      rw [← F.emb.eq_iff, VPoint.K, emb_point, F.var.val_K _ (fr T m), ZeroMemClass.coe_zero, ← z, e.K_about m, he, about_one]
    rw [exponent_shift (fr T m) p l one i _ _ k.cast_nonneg, ← Triple.cell, this, r]
    simp [capped, e.unit_eq m, u, ValuedFieldHom.id, mul_comm]
  obtain ⟨a, s, h, v⟩ := key d.hψ (by simp) (sub_subset_sub_right subset_union_left)
  obtain ⟨a', s', h', v'⟩ := key d.hψ' (by simp) (sub_subset_sub_right subset_union_right)
  refine ⟨_, _, κ, ⟨h, h', fun g => ?_⟩, values.mono fun x t n => (t n).congr fun k => by rw [mul_sub, ← v, ← v']; rfl⟩
  simp only [laplacian_shift, laplacian_zero, affine_point, smul_zero, zero_add]
  exact tendsto_quotient (fr T m) p l ((e.width_eq m).trans w) (by simp) (by simp) (by simp) s s' g

variable (n) in
theorem exists_linked : ∃ t : Set (Linked n), t.Countable ∧ ∀ {E : Type} [VField E] (A : Maass.Curve (lin E) (FarGroup n) (FarGroup n)) [A.IsLine] {G},
    IsOrder G → (∀ d ∈ t, d.HoldsOn A G) → ∃ c : Chain n, ∀ φ, c.val φ = G φ.val :=
  have ⟨t, c, k⟩ := exists_countable_forall_exists_chain_val_eq n
  ⟨t, c, fun A _ _ g h => have ⟨_, _, _, _, F, _, _, _, z, _, fr, he⟩ := exists_closed A 1 (.id _); k F.laplacian g fun d m => (h d m).holds z fr he⟩

end Grand.Value
