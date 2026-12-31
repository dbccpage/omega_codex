import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SolubleFields.InductionLemmas

open NumberField Filter RamanujanSelberg
open Automorphic (IsChar)
open Automorphic.Curve (extend)
open scoped Classical ComplexConjugate
noncomputable section
namespace GeneralLinearForms.Soluble
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements
open GeneralLinearForms.Local (lr sm Sliced)
open GeneralLinearForms.GoodFieldModel (GoodField)
open GeneralLinearForms.NoTransfers (IsCuspidalSystemOfRank sysOf)
open GeneralLinearForms.ProductsFromTransfers (tn)
open GeneralLinearForms.WhittakerExponentBound (ind)
open Module (finrank)
open GeneralLinearForms.Cuspidal.Mem GeneralLinearForms.Main.Top GeneralLinearForms.Descent

namespace Proj
variable {k K : Type} [Field k] [NumberField k] [Field K] [NumberField K]

theorem fibrePowerSum_eq_sum_inertiaDeg (γ : Sys k) {p : Nat.Primes} {u : Pl ℚ} (h : ((p : ℕ) : 𝓞 ℚ) ∈ u.asIdeal) (j : ℕ) : sm γ p j =
    ∑ v ∈ fib k u, if v.asIdeal.inertiaDeg (𝓞 ℚ) ∣ j then v.asIdeal.inertiaDeg (𝓞 ℚ) * FunctorialLifts₂.ps (j / v.asIdeal.inertiaDeg (𝓞 ℚ)) (γ v) else 0 := by
  rw [sm, show {v : Pl k | ((p : ℕ) : 𝓞 k) ∈ v.asIdeal} = fib k u from Set.ext fun v => ((degs k).mem p u h v).trans mem_fib.symm, finsum_mem_coe_finset]
  simp only [fun v => ((degs k).deg v).1]
theorem fibrePowerSum_congr_of_eventuallyEq {α β : Sys k} (h : α =ᶠ[cofinite] β) : ∀ᶠ p in cofinite, ∀ j, sm α p j = sm β p j := by
  obtain ⟨e, he⟩ := rational_places_aux_one
  filter_upwards [(degs k).evP _ (ev_down h)] with p hp j
  have m := ((he p).2 p).1.2 dvd_rfl
  rw [fibrePowerSum_eq_sum_inertiaDeg α m, fibrePowerSum_eq_sum_inertiaDeg β m]
  exact Finset.sum_congr rfl fun v hv => by rw [hp _ m v (mem_fib.1 hv)]
theorem tensor_character_right_eq_twist (α : Sys k) (e) : tn α (ch e) = tw α e := funext fun v => by simp [tn, ten, ch, tw, Multiset.bind_singleton]
theorem character_tensor_eq_twist (α : Sys k) (e) : tn (ch e) α = tw α e := funext fun v => by simp [tn, ten, ch, tw, mul_comm]
theorem tempered_twist₂ {α : Sys k} (h : Tm α) {e} (c : Chr e) : Tm (tw α e) := h.imp fun n h => h.mono fun v hv => ⟨by simp [tw, hv.1], fun z hz => by
  obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.1 hz
  rw [norm_mul, hv.2 y hy, (s_chr k).norm e c, one_mul]⟩

variable [Algebra k K]
theorem ps_ind (c : Sys K) (v : Pl k) {i : ℕ} (hi : 0 < i) : FunctorialLifts₂.ps i (ind K c v) =
    ∑ w ∈ fib K v, if w.asIdeal.inertiaDeg (𝓞 k) ∣ i then w.asIdeal.inertiaDeg (𝓞 k) * FunctorialLifts₂.ps (i / w.asIdeal.inertiaDeg (𝓞 k)) (c w) else 0 := by
  rw [show ind K c v = _ from ai_eq_sum_bind_nthRoots c v, Finset.sum_eq_multiset_sum, show ∀ m : Multiset (Multiset ℂ), m.sum = m.join from fun _ => rfl, ← Multiset.bind, FunctorialLifts₂.ps_bind]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [FunctorialLifts₂.ps_bind]
  simp only [FunctorialLifts₂.ps, eisenstein_sums_aux_two _ _ _ (deg_pos (K := k) w) hi]
  split_ifs <;> simp [Multiset.sum_map_mul_left]
theorem tempered_ind {c : Sys K} (h : Tm c) : Tm (ind K c : Sys k) := by
  obtain ⟨n, h⟩ := h
  refine ⟨n * finrank k K, (ev_down (h.and (Proofs₂.SelbergMembership_all.unr (k := k) (K := K) places_over_level_properties))).mono fun v hv =>
    ⟨?_, norm_ind fun w hw => (hv w hw).1.2⟩⟩
  rw [show ind K c v = _ from ai_eq_sum_bind_nthRoots c v, ← (s_GodementJacquet_St_fib k K v).choose_spec.2.1, Finset.mul_sum, Multiset.card_sum]
  refine Finset.sum_congr rfl fun w hw => ?_
  have := hv w (mem_fib.1 hw)
  simp [Function.comp_def, Polynomial.nthRoots, IsAlgClosed.card_roots_eq_natDegree, this.1.1, this.2]
theorem tempered_res_of_tempered {γ : Sys k} (h : Tm γ) : Tm (res K γ) := h.imp fun n h => (ev_up h).mono fun v hv => ⟨by simp [res, hv.1], fun z hz => by
  obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.1 hz
  rw [norm_pow, hv.2 y hy, one_pow]⟩
theorem proj (c : Sys K) (γ : Sys k) (p) (j : ℕ+) : sm (tn (ind K c) γ) p j = sm (tn c (res K γ)) p j := by
  obtain ⟨e, he⟩ := rational_places_aux_one
  have m := ((he p).2 p).1.2 dvd_rfl
  rw [fibrePowerSum_eq_sum_inertiaDeg _ m, fibrePowerSum_eq_sum_inertiaDeg _ m, ← Finset.sum_fiberwise_of_maps_to (s := fib K (e p)) (t := fib k (e p)) (g := fun w => w.under (𝓞 k)) fun w hw => by
    rw [mem_fib] at hw ⊢; rw [under_under, hw]]
  refine Finset.sum_congr rfl fun v hv => ?_
  rw [show (fib K (e p)).filter (fun w => w.under (𝓞 k) = v) = fib K v from Finset.ext fun w => by
    rw [Finset.mem_filter, mem_fib, mem_fib, and_iff_right_iff_imp]; rintro rfl; rw [← under_under (E := k), mem_fib.1 hv]]
  have f := deg_pos (K := ℚ) v
  split_ifs with d
  · obtain ⟨i, hi⟩ := d
    rw [hi, Nat.mul_div_cancel_left _ f, tn, NoTransfers.powerSum_tensor₆, ps_ind c v (Nat.pos_of_mul_pos_left (hi ▸ j.pos)), Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun w hw => ?_
    rw [deg_mul (K := ℚ) (E := k) w, mem_fib.1 hw, Nat.mul_div_mul_left _ _ f, tn, NoTransfers.powerSum_tensor₆, res, mem_fib.1 hw]
    simp only [Nat.mul_dvd_mul_iff_left f]
    split_ifs with d'
    · simp [FunctorialLifts₂.ps, ← pow_mul, Nat.mul_div_cancel' d', mul_assoc]
    · simp
  · refine (Finset.sum_eq_zero fun w hw => ite_eq_right fun d' => d ?_).symm
    rw [deg_mul (K := ℚ) (E := k) w, mem_fib.1 hw] at d'
    exact dvd_of_mul_right_dvd d'
end Proj
open Proj

theorem s_proj : St_proj := by
  refine ⟨fun k K _ _ _ _ _ c γ => ⟨tempered_ind, tempered_res_of_tempered, proj c γ⟩, fun k _ _ α β a b h => sepA k α β a b fun x c => ?_⟩
  obtain ⟨e, he⟩ := rational_places_aux_one
  obtain ⟨_, a⟩ := tempered_ind (k := ℚ) (tempered_twist₂ a c)
  obtain ⟨_, b⟩ := tempered_ind (k := ℚ) (tempered_twist₂ b c)
  filter_upwards [a, b, e.symm.injective.tendsto_cofinite.eventually (h x c)] with u a b h
  obtain ⟨p, rfl⟩ := e.surjective u
  have m := ((he p).2 p).1.2 dvd_rfl
  refine vandermonde_moment_uniqueness.2 _ _ (fun z => (Multiset.mem_add.1 z).elim (fun z => by simpa using a.2 0 z) fun z => by simpa using b.2 0 z) fun j hj => ?_
  lift j to ℕ+ using hj
  have := h j
  rwa [e.symm_apply_apply, tensor_character_right_eq_twist, tensor_character_right_eq_twist, ← Local.LocalRootsTwistInduction.localSum_induced_eq (tw α x), ← Local.LocalRootsTwistInduction.localSum_induced_eq (tw β x), Local.Mod.sm_eq_ps_of_mem_asIdeal _ m, Local.Mod.sm_eq_ps_of_mem_asIdeal _ m] at this

end GeneralLinearForms.Soluble
