import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.LatticeTests.TermwiseAgreement
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.Free.NarrowDenominator

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Summit.Diagonal.PartialClassEmbedding

open GaussianFoundations QuaternionForms RamanujanBound GaussianFoundations.Laurent Grand Grand.Variety Grand.Limit Filter Topology Model.Over

variable {P : Type} [Divisors P] {d : ℕ} {X : Model P d} (Y : X.Over) {D : P → ℝ}

def ground : X.self.Ring →+* Y.Ring := (UltraPower.map late Y.change.hom).toRingHom.compLeft ℕ

def groundFn : X.self.Fn →ₒ Y.Fn := UltraPower.map late (UltraPower.map late Y.change.hom)

theorem fn_ground (s) : Y.fn (ground Y s) = groundFn Y (X.self.fn s) := (UltraPower.map_mk ..).symm

theorem ground_chart {n Q s} (m : s ∈ (X.self.variety n).𝒜 Q) : UltraPower.map late Y.change.hom s ∈ (Y.variety n).𝒜 Q :=
  Powers.BaseChange.mem (X := (X.self.variety n).toPads) (Y := (Y.variety n).toPads) ⟨Y.change.hom, Y.change.const, fun _ => rfl, rfl, rfl,
    fun D i => ((X.chart n).pad_map (K := X.k) _ D i).trans (congrArg _ (((X.chart n).pad_map (K := X.k) (K' := X.k) (.id _) D i).trans (Set.image_id _)).symm),
    Y.change.excess⟩ (X.self.variety n).axioms m

open Free in
theorem ground_mem {s} (m : s ∈ X.self.all.sec D) : ground Y s ∈ Y.all.sec D := by
  have exact {D Q} (q : X.Near D Q) {s : X.self.Ring} (m : ∀ n, s n ∈ (X.self.variety n).𝒜 (Q n)) : ground Y s ∈ Y.all.sec D :=
    (Tests.Tower.mem_sec (T := Y.tower) q).2 (.of_mem fun n => ground_chart Y (m n))
  obtain rfl | ⟨V, Q, q, l, m⟩ := m
  · simp
  refine Y.sec_le l ((Tests.Tower.mem_sec (T := Y.tower) q).2 fun R N near => ?_)
  suffices z : defect Y (ground Y s) R (V + R) = 0 by
    have t := tendsto_defect near (q.add near) (ground Y s) 1
    rw [map_one, Module.End.one_eq_id, Submodule.map_id, ← defect, z] at t
    exact t.congr fun n => congrArg _ (by ext; simp)
  have lim {V} (c : IsConvex V) := ENNReal.tendsto_ofReal ((X.tendsto_vol X.isConvex_first c).sub_const (X.vol V))
  simp only [sub_self, ENNReal.ofReal_zero] at lim
  refine le_zero_iff.1 ((ge_of_tendsto ((lim near.1).add (lim (q.add near).1)) (eventually_mem_nhdsWithin.mono fun t (p : 0 < t) => ?_)).trans_eq (add_zero _))
  have big := X.isBig_first.smul p
  have gap {V} (c : IsConvex V) := gap_le (Y := Y) (ε := X.vol (t • X.first + V) - X.vol V) c (Divisors.add_mem big.1 c)
    (by rw [sup_of_le_left (le_add_of_nonneg_left big.nonneg), sub_add_cancel])
  obtain ⟨N, n⟩ := X.exists_near big.convex
  obtain ⟨τ, a, b, u⟩ := Model.Over.exists_terms q n big.pos ((Tests.Tower.mem_sec (T := X.self.tower) q).2 m)
  obtain ⟨c, small, σ, e⟩ := Free.exists_unit (ground Y τ)
  rw [fn_ground, isUnit_iff_rank.1 (u.map (groundFn Y)), sub_self, norm_le_zero_iff] at small
  have null : defect Y (-ground Y s * Y.const c) R (V + R) ≤ 0 := by
    grw [defect, map_mul, Module.End.mul_eq_comp, Submodule.map_comp, Rk.map_left, Rk.anti_right bot_le, Free.Rk_map_le (Divisors.unit_mem (zero_mem _)) near.1 (const_mem Y c),
      fn_const, small]
    simp
  grw [← σ.mul_inv_cancel_right (ground Y s), defect_mul _ _ _ R, defect_inv near.1, e, defect_le (add_mem (exact n a) (Y.sec_le big.nonneg (const_mem Y c))), gap near.1,
    mul_add, ← sub_neg_eq_add (_ * _), ← neg_mul, defect_sub, null, ← map_mul, defect_le (exact (q.add n) b), add_comm V, add_assoc, gap (q.add near).1, add_zero]

open Tests FormsAsCovers.Tests.Sec Model in
theorem exists_ground (c : IsConvex D) : ∃ y, Y.all.IsChart D y ∧ ∀ i, (y i).1 ∈ Y.all.sec D ∧ ∃ z ∈ X.self.all.sec D, ground Y z = y i := by
  obtain ⟨Q, q⟩ := X.exists_near c
  have (n : ℕ) : ∃ y, IsParams (Y.variety n) (Q n) y ∧ ∀ i, ∃ z ∈ (X.self.variety n).𝒜 (Q n), UltraPower.map late Y.change.hom z = (y i).1 := by
    let J : constants (X.self.variety n) →+* Cen (Y.variety n) :=
      ((UltraPower.map late Y.change.hom).toRingHom.restrict _ (Subring.center _) fun _ => central_map _).comp (constants _).subtype
    obtain ⟨⟨s, hs, e⟩, t, many⟩ := And.intro (q.2 n) (exists_constants (X.self.variety n))
    have le φ (m : φ ∈ s) (G : Val _) : G φ ≤ Q n G := e ▸ Finset.le_sup' G m
    refine (exists_params_over (Y.variety n) (C := J.range) (t := J.rangeRestrict ∘ t) ?_ (fun x y h => by simpa using (many h).map J.rangeRestrict) (q.2 n) le
      fun G => (Finset.le_sup'_iff hs).1 (congrFun e G).le).imp fun y => .imp_right fun h i => Submodule.span_induction
        (p := fun (f : Cen (Y.variety n)) _ => ∃ z ∈ (X.self.variety n).𝒜 (Q n), UltraPower.map late Y.change.hom z = f.1) ?_ ⟨0, zero_mem _, map_zero _⟩
        (fun _ _ _ _ ⟨_, a, x⟩ ⟨_, b, y⟩ => ⟨_, add_mem a b, (map_add ..).trans congr($x + $y)⟩) ?_ (h i)
    · rintro _ ⟨c, rfl⟩
      obtain ⟨a, e⟩ := c.2
      obtain ⟨a, rfl⟩ := UltraPower.mk_surjective late a
      refine ⟨UltraPower.mk late (Y.change.j ∘ a), .trans ?_ (congrArg (UltraPower.map late Y.change.hom) e)⟩
      exact (UltraPower.map_mk ..).trans ((congrArg _ (UltraPower.map_mk ..)).trans
        ((UltraPower.map_mk ..).trans (congrArg _ (funext fun _ => Y.change.const _)))).symm
    · rintro _ ⟨φ, m, rfl⟩; exact ⟨_, (X.self.variety n).unit_mem (le φ m), UltraPower.map_mk ..⟩
    rintro ⟨_, c, rfl⟩ f - ⟨z, m, e⟩
    obtain ⟨a, k⟩ := c.2
    exact ⟨c.1.1 * z, zero_add (Q n) ▸ (X.self.variety n).mul_mem (Set.mem_of_eq_of_mem k.symm ((X.self.variety n).const_mem a)) m, (map_mul ..).trans (congrArg _ e)⟩
  choose y h z m e using this
  exact ⟨_, ⟨Q, y, q, h, rfl⟩, fun i => ⟨(Tower.mem_sec (T := Y.tower) q).2 (.of_mem (h · |>.mem i)), _,
    (Tower.mem_sec (T := X.self.tower) q).2 (.of_mem (m · i)), funext (e · i)⟩⟩

variable (H : (convex P).Convex)

abbrev groundMap : X.self.all.Map Y.all H H := ⟨.id _, ground Y, ground_mem Y⟩

theorem isProper_ground : (groundMap Y H).IsProper := by
  obtain ⟨y, chart, h⟩ := exists_ground Y H.2
  choose _ z m e using h
  refine ⟨fun x => Subring.mem_center_iff.2 fun a => funext fun n => Subring.mem_center_iff.1 (central_map (UltraPower.map late Y.change.hom)
    (Subring.mem_center_iff.2 fun b => congrFun (Subring.mem_center_iff.1 x.2 fun _ => b) n)) (a n), d + 1, fun i => ⟨z i, Subring.mem_center_iff.2 fun a =>
      (UltraPower.map late Y.change.hom).injective.comp_left (show ground Y _ = ground Y _ by simp only [map_mul, e, Subring.mem_center_iff.1 (y i).2])⟩, m, fun s k => ?_⟩
  obtain ⟨b, p, rfl⟩ := Y.again.exists_sum chart (Divisors.unit_mem (zero_mem _)) (s := s) (by rw [zero_add]; exact k)
  refine ⟨b, fun i => Y.sec_le (le_of_eq (by simp [add_smul]; rfl)) (p i), Finset.sum_congr rfl fun i _ => ?_⟩
  rw [show Y.again.ring (y i).1 = y i from funext fun n => (UltraPower.mk_surjective late).forall (p := fun a => UltraPower.map late (.id Y.F) a = a) |>.2
    (fun _ => UltraPower.map_mk ..) _]
  exact (congrArg _ (e i)).trans (Subring.mem_center_iff.1 (y i).2 _)

end FormsAsCovers.Summit.Diagonal.PartialClassEmbedding
