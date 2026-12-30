import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.LevelQuotients.TrivialOnForms
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.MarkedGroups.ClosedQuotient

noncomputable section
namespace ProPGrothendieck.SO.M
open Multiplicative ProPGrothendieck.MeasureValuedCocycles AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions ProPGrothendieck.SurfaceActionWeightCriterion
open AbsoluteGrothendieck.CuspedSurfaceGroupWeights (MarkSys Cusp)
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
theorem a1_of : A1 := fun p _ M => by
  have : Pf M.Q := {}
  obtain ⟨S, hS⟩ := to_S M.pro M.mk' M.u M.lop
  obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (G := M.Q) (U := (Set.range M.x \ {1})ᶜ) ((Set.finite_range M.x).subset Set.sdiff_subset).isClosed.isOpen_compl (fun h => h.2 rfl)
  have tc : ∀ z, z ∈ Cusp M.x → ∃ c q t, z = q * S.c c t * q⁻¹ := fun z hz => (mem_cusp_iff_exists_conj S z).1 (by rw [(funext hS : (fun c => S.c c (ofAdd 1)) = M.x)]; exact hz)
  refine ⟨N, fun l le k τ d hk hO hc f hf => ?_⟩
  have hJ : ∀ z, z ∈ ⋃₀ MarkedSurfaceGroups.In M.x ↔ z = 1 ∨ z ∈ Cusp M.x := fun z => by
    rw [MarkedSurfaceGroups.In, Set.sUnion_insert]
    exact or_congr Iff.rfl ⟨fun ⟨_, ⟨c, r, rfl⟩, a⟩ => ⟨c, r, a⟩, fun ⟨c, r, a⟩ => ⟨_, ⟨c, r, rfl⟩, a⟩⟩
  obtain ⟨K, nK, KO, qK, mn, ctr, cen⟩ := exists_subgroup_center_centralizer_mod S hS (Nat.succ_pos _) l.O l.Y l.q l.con l.sur _ hJ l.ker
  have cO : IsClosed (l.O.toSubgroup : Set M.Q) := l.O.isClosed
  have : CompactSpace l.O.toSubgroup := isCompact_iff_compactSpace.1 cO.isCompact
  have : Pf l.O.toSubgroup := {}
  have kO : ∀ y, k y ∈ l.O.toSubgroup ↔ y ∈ l.O.toSubgroup := fun y => ⟨fun h => by simpa using mul_mem h (inv_mem (hO y)), fun h => by simpa using mul_mem h (hO y)⟩
  obtain ⟨d', rfl⟩ := l.sur d
  let φ := QuotientGroup.mk' K
  have φ1 : ∀ z, φ z = 1 ↔ z ∈ K := fun z => QuotientGroup.eq_one_iff z
  let u : M.Q →* M.Q := (MulAut.conj d'.1⁻¹).toMonoidHom.comp k.toMonoidHom
  have hu : ∀ y, u y = d'.1⁻¹ * k y * d'.1 := fun y => by simp [u]
  have cu : Continuous u := ((continuous_const.mul hk.1).mul continuous_const).congr fun y => (hu y).symm
  have uo : ∀ o ∈ l.O.toSubgroup, φ (u o) = φ o := fun o ho => by
    have e := hc ⟨o, ho⟩ ⟨k o, (kO o).2 ho⟩ rfl
    have e2 : l.q (d'⁻¹ * ⟨k o, (kO o).2 ho⟩ * d' * ⟨o, ho⟩⁻¹) = 1 := by rw [map_mul, map_mul, map_mul, map_inv, map_inv, e, MulAut.conj_apply]; group
    have h3 : φ (u o * o⁻¹) = 1 := (φ1 _).2 (by rw [hu]; exact (qK _).1 e2)
    rwa [map_mul, map_inv, mul_inv_eq_one] at h3
  have uy : ∀ y, φ (u y) = φ y := fun y => by
    have z := (φ1 _).2 (ctr (y⁻¹ * u y) fun o ho => (φ1 _).1 (by
      have e1 := uo (y * o * y⁻¹) (l.O.isNormal'.conj_mem o ho y)
      simp only [map_mul, map_inv] at e1
      rw [uo o ho] at e1
      simp only [map_mul, map_inv, mul_inv_rev, inv_inv]
      rw [show (φ y)⁻¹ * φ (u y) * φ o * ((φ (u y))⁻¹ * φ y) * (φ o)⁻¹ = (φ y)⁻¹ * (φ (u y) * φ o * (φ (u y))⁻¹) * φ y * (φ o)⁻¹ by group, e1]
      group))
    rw [map_mul, map_inv, inv_mul_eq_one] at z
    exact z.symm
  have mk : ∀ c, ∃ κ ∈ K, ∀ s, u (S.c c s) = κ * S.c c s * κ⁻¹ := fun c => by
    by_cases h1 : M.x c = 1
    · refine ⟨1, K.one_mem, fun s => ?_⟩
      have := OrbifoldSurfaceGroup.xa_mem (A := S.c c) (H := ⊥) (by simp) (s := 1) (t := toAdd s) (by rw [hS, h1]; exact Subgroup.mem_bot.2 rfl) (one_dvd _)
      rw [ofAdd_toAdd, Subgroup.mem_bot] at this
      simp [this]
    · have nO : M.x c ∉ K := fun m => hN (le (KO m)) ⟨⟨c, rfl⟩, h1⟩
      have e0 : u (M.x c) = (d'.1⁻¹ * τ c) * M.x c * (d'.1⁻¹ * τ c)⁻¹ := by rw [hu, hk.2 c, Units.val_one, (M.lop c).2]; group
      obtain ⟨r, hr⟩ := cen c (d'.1⁻¹ * τ c) nO ((φ1 _).1 (by rw [← e0, map_mul, map_inv, uy, mul_inv_cancel]))
      refine ⟨_, hr, fun s => ?_⟩
      have e1 : S.c c (ofAdd (toAdd s)) ∈ u.eqLocus (MulAut.conj (d'.1⁻¹ * τ c)).toMonoidHom := OrbifoldSurfaceGroup.xa_mem (A := S.c c)
        (isClosed_eq cu ((continuous_const.mul continuous_id).mul continuous_const)) (s := 1) (by show u _ = _; rw [hS, e0]; rfl) (one_dvd _)
      have e2 : u (S.c c s) = (d'.1⁻¹ * τ c) * S.c c s * (d'.1⁻¹ * τ c)⁻¹ := e1
      have cm : (S.c c r)⁻¹ * S.c c s * S.c c r = S.c c s := by rw [← map_inv, ← map_mul, ← map_mul, mul_comm, mul_inv_cancel_left]
      rw [e2]; nth_rw 1 [← cm]; group
  let σ₀ : l.O.toSubgroup →ₜ* l.O.toSubgroup := ⟨(k.toMonoidHom.comp (Subgroup.subtype _)).codRestrict _ fun w => (kO w.1).2 w.2, (hk.1.comp continuous_subtype_val).subtype_mk _⟩
  obtain ⟨h, kk, T, w1, w2, -⟩ := IR.exists_marked_surface_group_multiplier M.pro l.O.toSubgroup l.O.isOpen k hk.1 σ₀ (fun _ => rfl) ((1 : ℤ_[p]ˣ) : ℤ_[p]) M.mk'
    fun i => ⟨τ i, M.u i (.ofAdd ((1 : ℤ_[p]ˣ) : ℤ_[p])), ⟨M.u i, (M.lop i).1, (M.lop i).2, rfl⟩, hk.2 i⟩
  let σ : l.O.toSubgroup →* l.O.toSubgroup := (u.comp (Subgroup.subtype _)).codRestrict _ fun w => by
    change u w.1 ∈ _; rw [hu]; exact mul_mem (mul_mem (inv_mem d'.2) ((kO w.1).2 w.2)) d'.2
  let F : l.O.toSubgroup →* Multiplicative ℤ_[p] := .mk' (fun w => ofAdd (f w.1)) fun a b => congrArg ofAdd (hf.2.2 a.1 a.2 b.1 b.2)
  have FF := a1_hf T σ ((cu.comp continuous_subtype_val).subtype_mk _) (fun v => v.1 ∈ K) (fun μ hμ v hv => by
      obtain ⟨w, hw, ew⟩ := mn (μ.toMonoidHom.ker.map l.O.toSubgroup.subtype) (cO.isClosedEmbedding_subtypeVal.isClosedMap _ (isClosed_singleton.preimage μ.continuous)) (fun z zO zJ => ⟨⟨z, zO⟩, by
        rcases w2 ⟨z, zO⟩ zJ with e | ⟨b, t, cj⟩
        · rw [e]; exact one_mem _
        · obtain ⟨r, hr⟩ := isConj_iff.1 cj
          rw [← hr]; change μ _ = 1; rw [map_mul, map_mul, hμ, mul_one, map_inv, mul_inv_cancel], rfl⟩) hv
      rw [← Subtype.ext (show w.1 = v.1 from ew)]; exact hw)
    (fun v => (φ1 _).1 (by change φ (u v.1 * v.1⁻¹) = 1; rw [map_mul, map_inv, uy, mul_inv_cancel])) (fun b => by
      rcases (hJ _).1 (w1 b (ofAdd 1)) with e | e
      · exact ⟨1, K.one_mem, Subtype.ext (by change u (T.c b (ofAdd 1)).1 = (1 : M.Q) * (T.c b (ofAdd 1)).1 * (1 : M.Q)⁻¹; simp [e])⟩
      · obtain ⟨c, r, t, e⟩ := tc _ e
        obtain ⟨κ, hκ, hc'⟩ := mk c
        have sK : u r * κ * r⁻¹ ∈ K := (φ1 _).1 (by rw [map_mul, map_mul, map_inv, uy, (φ1 κ).2 hκ, mul_one, mul_inv_cancel])
        refine ⟨⟨_, KO sK⟩, sK, Subtype.ext ?_⟩
        change u (T.c b (ofAdd 1)).1 = (u r * κ * r⁻¹) * (T.c b (ofAdd 1)).1 * (u r * κ * r⁻¹)⁻¹
        rw [e, map_mul, map_mul, map_inv, hc']; group) F (continuous_ofAdd.comp (hf.1.comp continuous_subtype_val))
  funext y
  by_cases hy : y ∈ l.O.toSubgroup
  · have e : (⟨k y, (kO y).2 hy⟩ : l.O.toSubgroup) = d' * σ ⟨y, hy⟩ * d'⁻¹ := Subtype.ext (by change k y = d'.1 * u y * d'.1⁻¹; rw [hu]; group)
    have e2 := congrArg F e
    rw [map_mul, map_mul, map_inv, mul_comm, inv_mul_cancel_left, ← MonoidHom.comp_apply, FF] at e2
    exact ofAdd.injective e2
  · exact (hf.2.1 _ fun z => hy ((kO y).1 z)).trans (hf.2.1 _ hy).symm
end ProPGrothendieck.SO.M
