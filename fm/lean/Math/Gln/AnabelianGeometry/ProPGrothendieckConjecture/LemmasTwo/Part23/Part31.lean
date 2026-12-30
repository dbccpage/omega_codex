import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part23.Part33

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.W
open Multiplicative Filter Topology Function AbsoluteGrothendieck AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions
open ProPGrothendieck.MeasureValuedCocycles (Pf)
open AbsoluteGrothendieck.ProcyclicUniformWeights (Cyc)
open Subgroup (centralizer)
open scoped Pointwise
theorem Nv_ker_of_injective {p : ℕ} [Fact p.Prime] (Y : SurfaceActionWeightCriterion.ClosedProPSurfaceGroup p) {E' : Type} [Group E'] [TopologicalSpace E'] {j' : Y.Q →* E'} {r' : E' →* padicAbsGaloisGroup p} (cj : Continuous j') (ij : Injective j')
    (rj : r'.comp j' = 1) : OrbifoldSurfaceGroup.NotVirtuallyCommutative r'.ker := fun U => by
  let k : Y.Q →* r'.ker := j'.codRestrict _ fun q => DFunLike.congr_fun rj q
  obtain ⟨x, hx, y, hy, h⟩ := Nv_surface_group Y (U.comap k (cj.subtype_mk _))
  exact ⟨k x, hx, k y, hy, fun c => h (ij (by rw [map_mul, map_mul]; exact congrArg Subtype.val c.eq))⟩
theorem torsionCentralizers_of (sh : ShrinkingClaim) : TorsionCentralizers := by
  intro p _ P E _ _ _ _ _ _ j κ r ax g n S Y E' _ _ _ j' κ' r' f ax' ob i q s s' t hs ht t1
  obtain ⟨kr, mn, cf, rf, φ, a, pr, hφ, a0⟩ := ob
  obtain ⟨y, yv, hm⟩ : ∃ y : Multiplicative ℤ_[p] →ₜ* P, (∀ u, y u = q * S.c i u * q⁻¹) ∧
      ∀ᶠ e in 𝓝 1, ∃ v, ∀ t : ℤ_[p], κ e (y (ofAdd t)) = v * y (ofAdd ((padicCyclotomicChar (r e) : ℤ_[p]ˣ) * t)) * v⁻¹ := ⟨conjOneParameterGroup (S.c i) q, fun _ => rfl, eventually_action_conj_cyclotomic_pow ax mn i q⟩
  simp only [← yv] at ht ⊢
  have ax0 := ax
  obtain ⟨-, -, cj, ij, cr, or, rj, kj, -⟩ := ax
  obtain ⟨-, -, cj', ij', cr', -, rj', kj', -⟩ := ax'
  have := ker_profinite_of_continuous r' cr'
  have : Pf Y.Q := {}
  have hy : 2 < 2 * g + (n + 1) := by have := mn.1; omega
  obtain ⟨-, -, -, mal, -, Ut, tf⟩ := OrbifoldSurfaceGroup.orbifoldQuotientLemma2_holds p g (n + 1) P r'.ker S φ a pr (Nv_ker_of_injective Y cj' ij' rj') n.succ_pos
  have ty : t = φ (y s') := ht.trans (hφ _).symm
  have o1 : φ (y s') ≠ 1 := fun k => t1 (by rw [ty, k]; rfl)
  have o : y s' ≠ 1 := fun k => o1 (by rw [k, map_one])
  obtain ⟨m, b, eb⟩ := padicInt_exists_mul_eq_prime_pow (a0 i)
  have k0 : φ (S.c i (ofAdd (a i))) = 1 := show _ ∈ (φ.toMonoidHom.ker : Set P) from pr.2 ▸ subset_closure (Subgroup.subset_normalClosure ⟨i, rfl⟩)
  have k1 : ∀ z : ℤ_[p], φ (y (ofAdd ((p : ℤ_[p]) ^ m * z))) = 1 := fun z => by
    have := padicInt_hom_mul_eq_one_of_eq_one₂ (φ.comp (S.c i)) k0 (b * z)
    rw [← mul_assoc, eb] at this
    rw [yv, map_mul, map_mul, show φ (S.c i _) = 1 from this, mul_one, ← map_mul, mul_inv_cancel, map_one]
  have fo : ∀ ρ, IsOfFinOrder (φ (y ρ)) := fun ρ => isOfFinOrder_iff_pow_eq_one.2 ⟨p ^ m, pow_pos (Fact.out : p.Prime).pos m, by
    rw [← map_pow, ← map_pow, show ρ ^ p ^ m = ofAdd ((p : ℤ_[p]) ^ m * toAdd ρ) by rw [← Nat.cast_pow, ← nsmul_eq_mul, ofAdd_nsmul, ofAdd_toAdd], k1]⟩
  have cen : ∀ x : r'.ker, x * φ (y s') = φ (y s') * x → ∃ ρ, x = φ (y ρ) := fun x c => by
    obtain ⟨x0, rfl⟩ := pr.1 x
    have c1 : φ (S.c i s') ≠ 1 := fun k => o1 (by rw [yv, map_mul, map_mul, k, mul_one, ← map_mul, mul_inv_cancel, map_one])
    obtain ⟨-, ρ, hρ⟩ := mal i i (q⁻¹ * x0 * q) s' s' (by
      simp only [yv, map_mul, map_inv] at c ⊢
      rw [show (φ q)⁻¹ * φ x0 * φ q * φ (S.c i s') * ((φ q)⁻¹ * φ x0 * φ q)⁻¹ = (φ q)⁻¹ * (φ x0 * (φ q * φ (S.c i s') * (φ q)⁻¹)) * (φ x0)⁻¹ * φ q by group, c]
      group) c1
    refine ⟨ρ, ?_⟩
    simp only [yv, map_mul, map_inv] at hρ ⊢
    rw [← hρ]
    group
  have ct : Tendsto (fun e : E => ((padicCyclotomicChar (r e) : ℤ_[p]ˣ) : ℤ_[p])) (𝓝 1) (𝓝 1) := by
    simpa [Function.comp_def] using (padicCyclotomicChar_cont.comp cr).tendsto 1
  have C : ∀ᶠ e in 𝓝 1, e ∈ AssociatedSubgroup j (y s) → f e ∈ centralizer {t} := by
    filter_upwards [eventually_normalizer_scales_by_cyclotomicChar ax0 y hm S hy hs o, ct.eventually (eventually_prime_pow_dvd_sub_one m)] with e h1 hk me
    obtain ⟨k, hk⟩ := hk
    have e3 : φ (y (ofAdd ((padicCyclotomicChar (r e) : ℤ_[p]ˣ) * toAdd s'))) = φ (y s') := by
      rw [show ((padicCyclotomicChar (r e) : ℤ_[p]ˣ) : ℤ_[p]) * toAdd s' = toAdd s' + (p : ℤ_[p]) ^ m * (k * toAdd s') by linear_combination (toAdd s') * hk, ofAdd_add, map_mul, map_mul, k1, mul_one]
      rfl
    have e1 : f e * t * (f e)⁻¹ = t := by
      rw [ht, ← map_inv, ← map_mul, ← map_mul, ← kj, show y s' = y (ofAdd (toAdd s')) from rfl, h1 me, ← hφ, e3, hφ]
      rfl
    exact Subgroup.mem_centralizer_iff.2 fun h hh => by rw [Set.mem_singleton_iff.1 hh]; exact (mul_inv_eq_iff_eq_mul.1 e1).symm
  have cN : IsClosed (AssociatedSubgroup j (y s) : Set E) := MarkedSurfaceGroups.isClosed_normalizer_of_isClosed (by
    rw [Subgroup.coe_map]
    exact ((Subgroup.isClosed_topologicalClosure _).isCompact.image cj).isClosed)
  have cA : IsClosed (j.range : Set E) := by rw [MonoidHom.coe_range]; exact (isCompact_range cj).isClosed
  have nA : j.range.Normal := kr ▸ inferInstance
  have key : ∀ W ∈ 𝓝 (1 : E), ((j.range : Set E) ∩ W) * ((AssociatedSubgroup j (y s) : Set E) ∩ W) ∈ 𝓝 1 := fun W hW => sh E _ _ W cN cA nA hW (range_mul_Nz_mem_nhds_one ax0 y hm s)
  have of : IsOpen (f.range : Set E') := Subgroup.isOpen_mono (H₁ := r.range.comap r') (fun e' ⟨e0, h0⟩ => by
    obtain ⟨w, hw⟩ := pr.1 ⟨(f e0)⁻¹ * e', by rw [MonoidHom.mem_ker, map_mul, map_inv, ← h0, show r' (f e0) = r e0 from DFunLike.congr_fun rf e0, inv_mul_cancel]⟩
    exact ⟨e0 * j w, by rw [map_mul, ← hφ, hw, mul_inv_cancel_left]⟩) (or.preimage cr')
  refine ⟨⟨Set.isClosed_centralizer {t}, ?_⟩, fun d hd => ?_, C, fun U hU => ?_⟩
  · have := (isOpenMap_of_isOpen_range_compact r cr or).image_mem_nhds (key _ C)
    rw [map_one] at this
    refine mem_of_superset this ?_
    rintro _ ⟨_, ⟨_, ⟨⟨v, rfl⟩, -⟩, n', ⟨hn, hw⟩, rfl⟩, rfl⟩
    exact ⟨f n', hw hn, by rw [map_mul, show r (j v) = 1 from DFunLike.congr_fun rj v, one_mul]; exact DFunLike.congr_fun rf n'⟩
  · have c : (⟨j' d, DFunLike.congr_fun rj' d⟩ : r'.ker) * φ (y s') = φ (y s') * ⟨j' d, DFunLike.congr_fun rj' d⟩ := Subtype.ext (by
      change j' d * (φ (y s') : E') = φ (y s') * j' d
      have := kj' t d
      rw [hd] at this
      rw [← ty]
      exact (mul_inv_eq_iff_eq_mul.1 this.symm).symm)
    obtain ⟨ρ, hρ⟩ := cen _ c
    obtain ⟨k, k0, e⟩ := isOfFinOrder_iff_pow_eq_one.1 (hρ ▸ fo ρ)
    exact eq_one_of_isOfFinOrder_torsionFree (closedSurfaceGroupNoCusps Y) (by have := Y.sf.1; omega) d (isOfFinOrder_iff_pow_eq_one.2 ⟨k, k0, ij' (by rw [map_pow, map_one]; exact congrArg Subtype.val e)⟩)
  · obtain ⟨O', oO, eO⟩ := isOpen_induced_iff.1 Ut.isOpen
    have hO : f ⁻¹' O' ∈ 𝓝 (1 : E) := (oO.preimage cf).mem_nhds (show f 1 ∈ O' by rw [map_one]; exact (Set.ext_iff.1 eO 1).2 Ut.one_mem)
    have := (isOpenMap_of_isOpen_range_compact f cf of).image_mem_nhds (key _ (inter_mem (inter_mem hU C) hO))
    rw [map_one] at this
    filter_upwards [this]
    rintro _ ⟨_, ⟨_, ⟨⟨v, rfl⟩, hv⟩, n', ⟨hn, hw⟩, rfl⟩, rfl⟩ hc
    have fv : f (j v) ∈ centralizer {t} := by
      have := (centralizer {t}).mul_mem hc ((centralizer {t}).inv_mem (hw.1.2 hn))
      rwa [map_mul, mul_inv_cancel_right] at this
    have c : φ v * φ (y s') = φ (y s') * φ v := Subtype.ext (by
      change (φ v : E') * φ (y s') = φ (y s') * φ v
      rw [← ty, hφ]
      exact (Subgroup.mem_centralizer_iff.1 fv t rfl).symm)
    obtain ⟨ρ, hρ⟩ := cen _ c
    have v1 : φ v = 1 := tf _ ((Set.ext_iff.1 eO _).1 (show (φ v : E') ∈ O' by rw [hφ]; exact hv.2)) (hρ ▸ fo ρ)
    exact ⟨n', hw.1.1, hn, by rw [map_mul, ← hφ, v1]; exact (one_mul _).symm⟩
end ProPGrothendieck.MotivicMarkedExtensions.W
