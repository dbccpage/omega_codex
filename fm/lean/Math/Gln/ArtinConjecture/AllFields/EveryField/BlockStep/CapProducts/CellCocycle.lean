import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.Ends.HomotopyEquivalence
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.Metaplectic.Defs
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.ParabolicInduction.ParabolicGroup
noncomputable section
namespace ArtinAllFields.EF.BlockStep₂
namespace MetaplecticCaps
open Ch _root_.ArtinAllFields.Cx Lc _root_.ArtinAllFields.Cx.Blk _root_.ArtinAllFields.Cx.End EndMap AffineBundleTrace Topology Matrix
variable {p n q g : ℕ} [Fact p.Prime] [NeZero q] {K R W : Type} [Field K] [NumberField K] [CommRing R] [Algebra ℤ_[p] R] [AddCommGroup W] [Module R W]
  {X : Side p K} {S : Set (Pl K)} {k : GeneralLinearOver K (n + 1) → GA K (n + 1) → ZMod q}

theorem unif {A Y Z : Type} [TopologicalSpace A] [TopologicalSpace Y] {f : A → Y → Z} (h : IsLocallyConstant fun z : A × Y => f z.1 z.2) {C : Set Y} (c : IsCompact C) (a) :
    ∀ᶠ x in 𝓝 a, ∀ y ∈ C, f x y = f a y := c.eventually_forall_of_forall_eventually fun y _ =>
  ((h.eventually_eq (a, y)).and ((h.comp_continuous (f := fun z : A × Y => (a, z.2)) (by fun_prop)).eventually_eq (a, y))).mono fun _ e => e.1.trans e.2.symm

abbrev ra : (Fin n → K) →+ Fin n → Af K := ArtinSoluble.Z.K.Ad.diag

theorem dense_ext {f f' : (Fin n → Af K) → ZMod q} (a : Continuous f) (b : Continuous f') (h : ∀ r, f (ra r) = f' (ra r)) (w) : f w = f' w :=
  congrFun (ArtinSoluble.Z.K.Ad.dense_diag.equalizer a b (funext h)) w

theorem lat_fg : ((Adic.lat K (Fin n)).comap (ra (n := n) (K := K))).FG := by
  let f := ((algebraMap (NumberField.RingOfIntegers K) K).toAddMonoidHom.compLeft (Fin n)).toIntLinearMap
  refine (Submodule.fg_iff_addSubgroup_fg ((Adic.lat K (Fin n)).comap (ra (n := n) (K := K))).toIntSubmodule).1 ((Submodule.fg_range f).of_le fun r m => ?_)
  choose a e using fun i => IsDedekindDomain.HeightOneSpectrum.mem_integers_of_valuation_le_one (R := NumberField.RingOfIntegers K) K (r i) fun v =>
    (v.valuedAdicCompletion_eq_valuation' (r i)).ge.trans (Adic.mem_lat.1 m i v)
  exact ⟨a, funext e⟩

set_option maxHeartbeats 600000 in
theorem exists_prim {Y : Type} [TopologicalSpace Y] [WeaklyLocallyCompactSpace Y] (c : (Fin n → K) → (Fin n → Af K) → Y → ZMod q)
    (sm : ∀ r, Continuous fun z : _ × Y => c r z.1 z.2) (add : ∀ r s w y, c (r + s) w y = c r (ra s + w) y + c s w y) :
    ∃ h : _ → Y → ZMod q, Continuous (fun z : _ × Y => h z.1 z.2) ∧ ∀ r y, h (ra r) y = c r 0 y := by
  have zero (w y) : c 0 w y = 0 := by simpa using add 0 0 w y
  have small {C : Set ((Fin n → Af K) × Y)} (cp : IsCompact C) : ∀ᶠ r in .comap (ra (n := n) (K := K)) (𝓝 0), ∀ z ∈ C, c r z.1 z.2 = 0 := by
    obtain ⟨L, lc, lo, s, gen⟩ : ∃ L : AddSubgroup (Fin n → Af K), IsCompact (L : Set (Fin n → Af K)) ∧ IsOpen (L : Set (Fin n → Af K)) ∧ (L.comap (ra (n := n) (K := K))).FG :=
      ⟨Adic.lat K (Fin n), Adic.co_lat.1, Adic.co_lat.2, lat_fg⟩
    have per : ∀ᶠ x in 𝓝 0, ∀ r ∈ L.comap (ra (n := n) (K := K)), ∀ z ∈ C, ∀ w ∈ L, c r (x + (w + z.1)) z.2 = c r (w + z.1) z.2 := by
      filter_upwards [s.eventually_all.2 fun r _ => unif (f := fun x (z : _ × _ × Y) => c r (x + (z.1 + z.2.1)) z.2.2)
        ((IsLocallyConstant.iff_continuous _).2 ((sm r).comp₂ (by fun_prop) (by fun_prop))) (lc.prod cp) 0] with x h r m z l
      replace m := gen.ge m
      induction m using AddSubgroup.closure_induction with
      | mem r m => exact fun w k => by simpa using h r m (w, z) ⟨k, l⟩
      | zero => simp [zero]
      | add r t _ m a b => exact fun w k => by rw [add, add, b w k, add_left_comm, ← add_assoc _ w, a _ (L.add_mem (gen.le m) k)]
      | neg r m a =>
        have e (w y) : c (-r) w y = -c r (ra (-r) + w) y := eq_neg_of_add_eq_zero_right (by rw [← add, add_neg_cancel, zero])
        exact fun w k => by rw [e, e, add_left_comm, ← add_assoc _ w, a _ (L.add_mem (gen.le (neg_mem m)) k)]
    filter_upwards [(((continuous_const_smul (algebraMap K (Af K) (q : K)⁻¹)).tendsto' 0 0 (smul_zero _)).eventually (per.and (lo.eventually_mem L.zero_mem))).comap (ra (n := n) (K := K))] with r h z m
    rw [show algebraMap K (Af K) (q : K)⁻¹ • ra r = ra ((q : K)⁻¹ • r) from funext fun _ => (map_mul ..).symm] at h
    rw [← smul_inv_smul₀ (NeZero.ne (q : K)) r, Nat.cast_smul_eq_nsmul]
    generalize (q : K)⁻¹ • r = r at h
    have e (j : ℕ) : c (j • r) z.1 z.2 = j * c r z.1 z.2 := by
      induction j with
      | zero => simp [zero]
      | succ j ih =>
        have := h.1 (j • r) (by rw [AddSubgroup.mem_comap, map_nsmul]; exact nsmul_mem h.2 j) z m 0 L.zero_mem
        rw [zero_add] at this
        rw [succ_nsmul, add, this, ih]; push_cast; ring
    rw [e]; simp
  have loc (w) (y : Y) : ∃ a, ∀ᶠ z in 𝓝 (w, y), ∀ r, ra r = z.1 → c r 0 z.2 = a := by
    obtain ⟨C, cp, m⟩ := exists_compact_mem_nhds w
    obtain ⟨C', cp', m'⟩ := exists_compact_mem_nhds y
    have := ((continuous_sub.tendsto' (w, w) 0 (sub_self w)).eventually (Filter.eventually_comap.1 (small (cp.prod cp'))))
    rw [nhds_prod_eq] at this
    obtain ⟨U, u, h⟩ := Filter.eventually_prod_self_iff'.1 this
    obtain ⟨s, a, b⟩ := ArtinSoluble.Z.K.Ad.dense_diag.mem_nhds (Filter.inter_mem u m)
    have e := ((IsLocallyConstant.iff_continuous (c s 0)).2 ((sm s).comp₂ continuous_const continuous_id)).eventually_eq y
    refine ⟨c s 0 y, (Filter.Eventually.prod_nhds u (e.and m')).mono fun z l r e => ?_⟩
    rw [← sub_add_cancel r s, add, add_zero, h _ l.1 _ a (r - s) (by rw [map_sub, e]) (_, _) ⟨b, l.2.2⟩, zero_add, l.2.1]
  choose h e using loc
  refine ⟨h, ((IsLocallyConstant.iff_eventually_eq _).2 fun z => (e z.1 z.2).eventually_nhds.mono fun x l => ?_).continuous, fun r y => ((e _ y).self_of_nhds r rfl).symm⟩
  obtain ⟨r, m⟩ := ArtinSoluble.Z.K.Ad.dense_diag.mem_nhds ((e x.1 x.2).and l).curry_nhds
  exact ((Filter.Eventually.self_of_nhds m).1 r rfl).symm.trans ((Filter.Eventually.self_of_nhds m).2 r rfl)

variable (k) in
def stab : Subgroup (LeviBlockGroup n (Af K)) where
  carrier := {j | ∀ γ a, k γ (a * levi j) = k γ a}
  one_mem' := by simp
  mul_mem' a b γ x := by rw [map_mul, ← mul_assoc, b, a]
  inv_mem' a γ x := by rw [← a, map_inv, inv_mul_cancel_right]

@[fun_prop] theorem continuous_cell : Continuous fun z : _ × LeviBlockGroup n (Af K) => X.cell false z.1 z.2 := by have := continuous_nat (N := n + 1) X; unfold Side.cell; fun_prop

variable {M : ℕ} {B : Sh.Blk (n + 1) M K} {ζ : K} (co : Sh.Meta.IsCocycle X S B ζ k) (lev : IsLev p S) (hB : ∀ v, ¬ B.Has v n)
include co lev hB

theorem cell_idem (γ w m) : k γ (X.cell false (idem X.Pᶜ • w) m) = k γ (X.cell false w m) := by
  have tri (w) : B.IsTri X (rad true w) 1 1 := by
    have e (i j : Fin (n + 1)) (h : j = .last n → j ≤ i) : (rad true w).val i j = (1 : Matrix _ _ (Af K)) i j := by
      cases i using Fin.lastCases <;> cases j using Fin.lastCases <;> simp [one_apply, (Fin.castSucc_ne_last _).symm] at h ⊢
    refine ⟨map_one _, fun v m i j => ?_, by simp, fun v i j l _ => by simp [e i j fun _ => l]⟩
    rw [e _ _ fun e => (hB v (by simpa [e] using Sh.Par.has_idx m j)).elim]
    simp [one_apply, (Sh.Par.idx_mono B v).injective.eq_iff]
  have t := tri (radAct true m⁻¹ *ᵥ -w)
  rw [← mul_inv_eq_of_eq_mul (levi_mul_rad ..)] at t
  refine (co.tri _ _ _ (Sh.Par.tri_part t X.P) (by simp) (fun _ => ⟨1, by simp⟩) γ _).symm.trans (congrArg _ (ga_ext fun v => ?_))
  have le : v ∈ X.P → v ∈ S := fun h => lev.2 (by obtain ⟨_, _, _, _, e⟩ := X.quad; exact (e.le h).1)
  by_cases h : v ∈ X.P <;> simp [-evalGL_levi, Side.cell, h, le, ev_idem_smul, inverseTranspose_rad, rad_neg, mul_assoc]

theorem exists_split : ∃ h : _ → LeviBlockGroup n (Af K) → ZMod q, Continuous (fun z : _ × _ => h z.1 z.2) ∧ (∀ j ∈ stab k, ∀ w m, h w (m * j) = h w m) ∧ (∀ w m, h (idem X.Pᶜ • w) m = h w m) ∧
    ∀ (γ : par (endSub n K false)) w m, k γ (X.cell false w m) + h w m =
      h (split false (rat γ.1 * rad false w)).1 (em X (lq n K false γ) * m) + k (levi (lq n K false γ)) (levi m) := by
  have kc (γ) := (co.smooth γ).continuous
  have mv (r w m) : X.emb (rad false r) * X.cell false w m = X.cell false (ra r + w) (m : LeviBlockGroup n _) := by rw [Side.cell, Side.cell, emb_rad, rad_add, map_mul, mul_assoc]; rfl
  have c₀ (m : LeviBlockGroup n _) : X.cell false 0 m = levi m := by simp [Side.cell]
  obtain ⟨h, c, e⟩ := exists_prim (fun r w m => k (rad false r) (X.cell false w m)) (fun _ => (kc _).comp continuous_cell) (by simp only [rad_add, co.mul, mv, implies_true])
  have hc (m) {f : (Fin n → Af K) → _} (k : Continuous f := by fun_prop) : Continuous fun w => h (f w) m := c.comp₂ k continuous_const
  have kc (γ m) : Continuous fun w => k γ (X.cell false w m) := (kc γ).comp (continuous_cell.comp₂ continuous_id continuous_const)
  have tr (r m) : ∀ w, h (ra r + w) m = k (rad false r) (X.cell false w m) + h w m :=
    dense_ext (hc m) ((kc ..).add (hc m)) fun s => by rw [← map_add, e, e, rad_add, co.mul, mv, add_zero]
  refine ⟨h, c, fun j l w m => dense_ext (hc (m * j) continuous_id) (hc m continuous_id) (fun r => by simp only [id, e, c₀, map_mul, l _]) w, fun w m => ?_, fun ⟨γ, mem⟩ w m => ?_⟩
  · have add (x) (z : idem X.Pᶜ • x = 0) : ∀ w, h (w + x) m = h w m + h x m :=
      dense_ext (hc m) ((hc m).add continuous_const) fun r => by rw [tr, e, ← cell_idem co lev hB, z]
    have mul (x) (z : idem X.Pᶜ • x = 0) (j : ℕ) : h (w + j • x) m = h w m + j • h x m := by
      induction j with
      | zero => simp
      | succ j ih => simp only [succ_nsmul, ← add_assoc, add x z, ih]
    have := mul ((q : K)⁻¹ • (idem X.Pᶜ • w - w)) (by rw [smul_comm, smul_sub, smul_smul, idem_sq, sub_self, smul_zero]) q
    rw [← Nat.cast_smul_eq_nsmul K, smul_inv_smul₀ (NeZero.ne _)] at this
    simpa using this
  obtain ⟨r, l, rfl⟩ := (mem_par_end false).1 mem
  have ac := emb_cell (X := X) (b := false) ⟨_, levi_mem_par false l⟩ w m
  simp only [lq_apply, split_levi, rat_levi, levi_mul_rad, split_eq] at ac
  simp only [lq_apply, split_eq, map_mul, rat_rad, rat_levi, split_mul_rad]
  erw [tr r]
  rw [co.mul, ac, add_assoc, add_assoc, add_right_inj]
  clear ac; revert w
  refine dense_ext ((kc ..).add (hc m)) ((hc _).add continuous_const) fun s => ?_
  have sw := levi_mul_rad (b := false) (m := l) (w := s)
  have : radAct false (rat l.1, rat l.2) *ᵥ ra s = ra (radAct false l *ᵥ s) := by
    have := congrArg rat sw
    rw [map_mul, map_mul, rat_levi, rat_rad, rat_rad, levi_mul_rad] at this
    exact rad_injective false (mul_right_cancel this)
  rw [this, e, e, ← add_zero (ra s), ← mv, ← co.mul, sw, co.mul, c₀, c₀, emb_levi, ← map_mul]; rfl

end MetaplecticCaps

end ArtinAllFields.EF.BlockStep₂
