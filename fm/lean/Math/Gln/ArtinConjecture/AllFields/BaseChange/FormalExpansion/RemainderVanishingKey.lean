import Gln.ArtinConjecture.SolubleLayers.Algebra.CohenMacaulay.FlatRegularElements
noncomputable section
namespace ArtinAllFields.BaseChange₃.FormalExpansion
open MvPowerSeries IsLocalRing
variable {p : ℕ} {σ ι α D A κ : Type} [CommRing D] [CommRing A] [Field κ] [Fintype α]

theorem exists_coeff (a : (σ →₀ ℕ) → D) : ∃ f : MvPowerSeries σ D, ∀ d, coeff d f = a d := ⟨a, fun _ => rfl⟩

theorem exists_series {X : Type} [AddCommGroup X] [Module D X] (c : α → X) (f : (σ →₀ ℕ) → X) (h : ∀ d, f d ∈ Submodule.span D (.range c)) :
    ∃ r : α → MvPowerSeries σ D, ∀ d, f d = ∑ j, coeff d (r j) • c j := by
  choose a ha using fun d => (Submodule.mem_span_range_iff_exists_fun D).1 (h d)
  exact ⟨fun j d => a d j, fun d => (ha d).symm⟩

def cont (f : MvPowerSeries σ D) : Ideal D := .span (.range fun d => coeff d f)
theorem cont_le {f : MvPowerSeries σ D} {J} : cont f ≤ J ↔ ∀ d, coeff d f ∈ J := Ideal.span_le.trans Set.range_subset_iff

theorem exists_sum [IsNoetherianRing D] (f : MvPowerSeries σ D) :
    ∃ (n : ℕ) (c : Fin n → D) (r : Fin n → MvPowerSeries σ D), (∀ j, c j ∈ cont f) ∧ f = ∑ j, c j • r j := by
  obtain ⟨n, c, hc⟩ := Submodule.fg_iff_exists_fin_generating_family.1 (IsNoetherian.noetherian (cont f))
  obtain ⟨r, hr⟩ := exists_series c _ (cont_le.1 hc.ge)
  exact ⟨n, c, r, fun j => hc.le (Submodule.subset_span ⟨j, rfl⟩), by ext d; simp [hr, mul_comm]⟩

theorem mem_map_C [IsNoetherianRing D] {f : MvPowerSeries σ D} {J : Ideal D} : f ∈ J.map C ↔ ∀ d, coeff d f ∈ J := by
  refine ⟨fun h d => ?_, fun h => ?_⟩
  · have : J.map C ≤ RingHom.ker (map (σ := σ) (Ideal.Quotient.mk J)) :=
      Ideal.map_le_iff_le_comap.2 fun a h => by simp [Ideal.Quotient.eq_zero_iff_mem.2 h]
    exact Ideal.Quotient.eq_zero_iff_mem.1 (congrArg (coeff d) (this h))
  obtain ⟨n, c, r, hc, e⟩ := exists_sum f
  rw [e]
  exact sum_mem fun j _ => by rw [smul_eq_C_mul]; exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ (cont_le.2 h (hc j)))

theorem mem_max [IsNoetherianRing A] [IsLocalRing A] {f : MvPowerSeries σ A} : f ∈ (maximalIdeal A).map C ↔ map (residue A) f = 0 := by
  simp [mem_map_C, MvPowerSeries.ext_iff]

theorem mem_of_mul_mem [Finite σ] [IsNoetherianRing A] [IsLocalRing A] {θ f : MvPowerSeries σ A} (hθ : map (residue A) θ ≠ 0) {J : Ideal A}
    (h : θ * f ∈ J.map C) : f ∈ J.map C := by
  have := Module.Flat.of_linearEquiv (toAdicCompletionAlgEquiv σ A).toLinearEquiv
  have : IsScalarTower A (MvPolynomial σ A) (MvPowerSeries σ A) := .of_algebraMap_eq fun a => by
    simp [MvPowerSeries.algebraMap_apply', MvPowerSeries.algebraMap_apply]
  have := Module.Flat.trans A (MvPolynomial σ A) (MvPowerSeries σ A)
  refine ArtinSoluble.FlatRegular.of_le_jacobson (A := A) (fun y h => mem_max.2 (by simpa [hθ] using mem_max.1 h))
    (Ideal.map_le_iff_le_comap.2 fun a h => maximalIdeal_le_jacobson _ fun u => h (by simpa [MvPowerSeries.algebraMap_apply] using u.map constantCoeff)) h

def ev (ρ : D →+* A) (c : α → A) (r : α → MvPowerSeries σ D) : MvPowerSeries σ A := ∑ j, C (c j) * map ρ (r j)

theorem ev_mul (ρ : D →+* A) (c : α → A) (z) (r : α → MvPowerSeries σ D) : ev ρ c (fun j => z * r j) = map ρ z * ev ρ c r := by
  simp [ev, Finset.mul_sum, mul_left_comm]

theorem ev_congr [IsNoetherianRing D] {ρ : D →+* A} {c : α → A} {r r' : α → MvPowerSeries σ D} (h : ev ρ c r = ev ρ c r')
    (φ : MvPowerSeries σ D →ₗ[D] MvPowerSeries σ D) : ev ρ c (fun j => φ (r j)) = ev ρ c fun j => φ (r' j) := by
  obtain ⟨N, hN⟩ : ∃ N : Submodule D (α → D), ∀ u, u ∈ N ↔ ∑ j, c j * ρ (u j) = 0 :=
    let _ := ρ.toAlgebra
    ⟨LinearMap.ker (Fintype.linearCombination D c), fun u => by simp only [mul_comm (c _)]; rfl⟩
  obtain ⟨n, u, hu⟩ := Submodule.fg_iff_exists_fin_generating_family.1 (IsNoetherian.noetherian N)
  obtain ⟨x, hx⟩ := exists_series (D := D) u (fun d j => coeff d (r j - r' j)) fun d => by
    simpa [hu, hN, ev, mul_sub, sub_eq_zero] using congrArg (coeff d) h
  have e (j) : r j = ∑ l, u l j • x l + r' j := by ext d; simpa [sub_eq_iff_eq_add, mul_comm] using congrFun (hx d) j
  have z (l) := (hN _).1 (hu.le (Submodule.subset_span ⟨l, rfl⟩))
  ext d
  simp [ev, e, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp [← mul_assoc, ← Finset.sum_mul, z]

theorem map_congr [IsNoetherianRing D] {ρ : D →+* A} (w w' : MvPowerSeries σ D ≃ₐ[D] MvPowerSeries σ D) (r r')
    (h : map ρ (w r) = map ρ (w r')) : map ρ (w' r) = map ρ (w' r') := by
  simpa [ev] using ev_congr (ρ := ρ) (c := fun _ : Unit => 1) (r := fun _ => w r) (r' := fun _ => w r') (by simp [ev, h]) (w.symm.trans w').toLinearMap

variable [Fact p.Prime] [CharP κ p]

theorem ev_div {ρ : D →+* κ} {c : α → κ} {r : α → MvPowerSeries σ D} {ζ : MvPowerSeries σ (ZMod p)}
    (h : map (ZMod.castHom dvd_rfl κ) ζ ∣ ev ρ c r) : ∃ r', ev ρ c r = map (ZMod.castHom dvd_rfl κ) ζ * ev ρ c r' := by
  classical
  let _ := ρ.toAlgebra
  let _ := (ZMod.castHom (dvd_refl p) κ).toAlgebra
  have e (r : α → MvPowerSeries σ D) (d) : coeff d (ev ρ c r) = ∑ j, coeff d (r j) • c j := by
    simp only [ev, map_sum, coeff_C_mul, mul_comm (c _)]; rfl
  obtain ⟨q, hq⟩ := h
  obtain ⟨π, hπ⟩ := (AddSubgroup.toZModSubmodule p (Submodule.span D (.range c)).toAddSubgroup).subtype.exists_leftInverse_of_injective (by simp)
  obtain ⟨r', h⟩ := exists_series (D := D) c (fun d => (π (coeff d q)).1) fun d => (π _).2
  refine ⟨r', ext fun d => ?_⟩
  have m : coeff d (ev ρ c r) ∈ Submodule.span D (.range c) := (Submodule.mem_span_range_iff_exists_fun D).2 ⟨_, (e r d).symm⟩
  have s (a) (b : κ) : ZMod.castHom (dvd_refl p) κ a * b = a • b := rfl
  rw [← show (π (coeff d (ev ρ c r))).1 = coeff d (ev ρ c r) from congr(($hπ ⟨_, m⟩).1), hq]
  simp only [coeff_mul, coeff_map, s, e, ← h, map_sum, map_smul, Submodule.coe_sum, Submodule.coe_smul]

variable (p σ ι D) in
structure WeierstrassDivisionData where
  w : ι → MvPowerSeries σ D ≃ₐ[D] MvPowerSeries σ D
  z : ι → MvPowerSeries σ D
  Z : MvPowerSeries σ D
  ζ : MvPowerSeries σ (ZMod p)
  ne : ζ ≠ 0
  mem : Z ∈ Submonoid.closure (.range z)
  eq : ∀ {κ : Type} [Field κ] [CharP κ p] (ρ : D →+* κ) i, map ρ (w i (z i)) = map (ZMod.castHom dvd_rfl κ) ζ
  div : ∃ q : MvPowerSeries σ D →ₗ[D] MvPowerSeries σ D, ∀ x, q (Z * x) = x

def Test [IsLocalRing A] (ζ : MvPowerSeries σ (ResidueField A)) (𝔞 : Ideal (MvPowerSeries σ A)) (x : MvPowerSeries σ A) : Prop :=
  ∀ f, (∀ s, s * x ∈ 𝔞 → ζ ∣ map (residue A) s * f) → ζ ∣ f

theorem Test.of_mem [IsLocalRing A] {ζ 𝔞} {x : MvPowerSeries σ A} (h : x ∈ 𝔞) : Test ζ 𝔞 x := fun f H => by simpa [h] using H 1

namespace WeierstrassDivisionData
variable (W : WeierstrassDivisionData p σ ι D)
variable (κ) in
abbrev zeta : MvPowerSeries σ κ := map (ZMod.castHom dvd_rfl κ) W.ζ
theorem zeta_ne : W.zeta κ ≠ 0 := fun h => W.ne (ext fun d => (_root_.map_eq_zero (ZMod.castHom (dvd_refl p) κ)).1 (congrArg (coeff d) h))
variable [IsNoetherianRing D]
theorem z_ne (ρ : D →+* κ) (i k) : map ρ (W.w i (W.z k)) ≠ 0 := fun h =>
  W.zeta_ne (κ := κ) (by simpa only [W.eq, map_zero] using map_congr (ρ := ρ) (W.w i) (W.w k) (W.z k) 0 (by simpa))
theorem Z_ne (ρ : D →+* κ) (i) : map ρ (W.w i W.Z) ≠ 0 := by
  have := W.mem
  generalize W.Z = Z at this
  induction this using Submonoid.closure_induction_left with
  | one => simp
  | mul_left _ h Z _ ih => obtain ⟨k, rfl⟩ := h; simp [ih, W.z_ne]

theorem fibre (ρ : D →+* κ) (c : α → κ) {Z} (hZ : Z ∈ Submonoid.closure (.range W.z)) (r : α → MvPowerSeries σ D)
    (H : ∀ i f, (∀ s, map ρ (W.w i Z) ∣ s * ev ρ c (fun j => W.w i (r j)) → W.zeta κ ∣ s * f) → W.zeta κ ∣ f) :
    ∃ r', ev ρ c r = map ρ Z * ev ρ c r' := by
  induction hZ using Submonoid.closure_induction_left generalizing r with
  | one => exact ⟨r, by simp⟩
  | mul_left _ h Z _ ih =>
    obtain ⟨k, rfl⟩ := h
    obtain ⟨t, ht⟩ := ev_div (H k (ev ρ c fun j => W.w k (r j)) fun s h => .trans (by simp [W.eq]) h)
    rw [← W.eq ρ k, ← ev_mul] at ht
    have e : ev ρ c r = ev ρ c fun j => W.z k * (W.w k).symm (t j) := by simpa using ev_congr ht (W.w k).symm.toLinearMap
    obtain ⟨r', h⟩ := ih (fun j => (W.w k).symm (t j)) fun i f K => H i f fun s h => K s <| by
      have := ev_congr e (W.w i).toLinearMap
      simp only [AlgEquiv.toLinearMap_apply, map_mul, ev_mul] at this h
      rwa [this, mul_left_comm, mul_dvd_mul_iff_left (W.z_ne ρ i k)] at h
    exact ⟨r', by rw [e, ev_mul, h, map_mul, mul_assoc]⟩

theorem key [Finite σ] [IsNoetherianRing A] [IsLocalRing A] [CharP (ResidueField A) p] (ρ : D →+* A)
    {q : MvPowerSeries σ D →ₗ[D] MvPowerSeries σ D} (hq : ∀ x, q (W.Z * x) = x) {r} (hr : q r = 0) {θ : ι → MvPowerSeries σ A}
    (hθ : ∀ i, Associated (map (residue A) (θ i)) (map ((residue A).comp ρ) (W.w i W.Z))) (J : Ideal A)
    (H : ∀ i, Test (W.zeta _) (.span {θ i} ⊔ J.map C) (map ρ (W.w i r))) : (cont r).map ρ ≤ J := by
  induction J using WellFoundedGT.induction with | _ J ih =>
  have up (a) (h : a ∉ J) : (cont r).map ρ ≤ .span {a} ⊔ J := ih _ (right_lt_sup.2 (by simpa using h)) fun i f K =>
    H i f fun s h => K s (SetLike.le_def.1 (sup_le_sup_left (Ideal.map_mono le_sup_right) _) h)
  intro a ha
  by_contra na
  have col (m) : a * m ∈ J ↔ m ∈ maximalIdeal A := ⟨fun h u => na ((J.mul_unit_mem_iff_mem u).1 h), fun h => by_contra fun n => by
    obtain ⟨t, j, hj, e⟩ := Ideal.mem_span_singleton_sup.1 (up _ n ha)
    refine na ((J.mul_unit_mem_iff_mem (isUnit_one_sub_self_of_mem_nonunits _ (Ideal.mul_mem_left _ t h))).1 ?_)
    convert hj using 1; linear_combination -e⟩
  have split {b} (h : b ∈ Ideal.span {a} ⊔ J) : ∃ c, b - a * c ∈ J := by
    obtain ⟨t, j, hj, rfl⟩ := Ideal.mem_span_singleton_sup.1 h
    exact ⟨t, by simpa [mul_comm]⟩
  obtain ⟨n, b, x, hb, e⟩ := exists_sum r
  choose c hc using fun j => split (up a na (Ideal.mem_map_of_mem ρ (hb j)))
  have K (φ : MvPowerSeries σ D →ₗ[D] MvPowerSeries σ D) : map ρ (φ r) - C a * ev ρ c (fun j => φ (x j)) ∈ J.map C := by
    simp only [e, map_sum, φ.map_smul, ev, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact sum_mem fun j _ => by
      simpa [smul_eq_C_mul, sub_mul, mul_assoc] using Ideal.mul_mem_right (map ρ (φ (x j))) _ (Ideal.mem_map_of_mem C (hc j))
  have col' (f : MvPowerSeries σ A) : C a * f ∈ J.map C ↔ map (residue A) f = 0 := by simp only [← mem_max, mem_map_C, coeff_C_mul, col]
  have red (x : Fin n → MvPowerSeries σ D) : map (residue A) (ev ρ c x) = ev ((residue A).comp ρ) (residue A ∘ c) x := by simp [ev]
  obtain ⟨t, ht⟩ := W.fibre ((residue A).comp ρ) (residue A ∘ c) W.mem x fun i f L => H i f fun s h => L _ <| by
    obtain ⟨u, j, hj, e⟩ := Ideal.mem_span_singleton_sup.1 h
    have h1 : θ i * u - C a * (s * ev ρ c fun j => W.w i (x j)) ∈ J.map C := by
      convert sub_mem (Ideal.mul_mem_left _ s (K (W.w i).toLinearMap)) hj using 1
      simp only [AlgEquiv.toLinearMap_apply]; linear_combination e
    have h2 := mem_of_mul_mem (J := .span {a} ⊔ J) ((hθ i).ne_zero_iff.2 (W.Z_ne _ i)) ((Submodule.sub_mem_iff_left _
      (Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ (Ideal.mem_sup_left (Ideal.mem_span_singleton_self a))))).1 (Ideal.map_mono le_sup_right h1))
    choose v hv using fun d => split (mem_map_C.1 h2 d)
    obtain ⟨v', hv'⟩ := exists_coeff v
    have h3 : u - C a * v' ∈ J.map C := mem_map_C.2 (by simpa [hv'] using hv)
    have := (col' (s * ev ρ c (fun j => W.w i (x j)) - θ i * v')).1 (by convert sub_mem (Ideal.mul_mem_left _ (θ i) h3) h1 using 1; ring)
    simp only [map_sub, map_mul, red, sub_eq_zero] at this
    exact (hθ i).symm.dvd.trans ⟨_, this⟩
  have h1 := ev_congr (ht.trans (ev_mul ..).symm) q
  rw [← red, (col' _).1 (by simpa [hr] using K q)] at h1
  simp only [hq] at h1
  rw [← h1, mul_zero, ← red, ← col'] at ht
  exact na (Ideal.map_le_iff_le_comap.2 (cont_le.2 (mem_map_C.1 ((Submodule.sub_mem_iff_left _ ht).1 (K .id)) :)) ha)

end WeierstrassDivisionData
end ArtinAllFields.BaseChange₃.FormalExpansion
