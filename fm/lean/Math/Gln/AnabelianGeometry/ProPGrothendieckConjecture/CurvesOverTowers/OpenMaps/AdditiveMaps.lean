import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.OpenMaps.ProPKernel

noncomputable section
namespace ProPGrothendieck.CurvesOverTowers.K
open ProPGrothendieck.SenTheoryCharts ProPGrothendieck.PadicSimpsonCocycles
open scoped Pointwise
section
variable {G M : Type} [Group G] [AddCommGroup M] {B K : Subgroup G} {l : G → M} (h : ∀ s ∈ B, ∀ t ∈ B, l (s * t) = l s + l t)
def additiveMapToMonoidHom : B →* Multiplicative M := .mk' (fun s => Multiplicative.ofAdd (l s)) fun s t => congrArg Multiplicative.ofAdd (h _ s.2 _ t.2)
def additiveMapKernel : Subgroup G := (additiveMapToMonoidHom h).ker.map B.subtype
theorem mem_additiveMapKernel {s} : s ∈ additiveMapKernel h ↔ s ∈ B ∧ l s = 0 := ⟨by rintro ⟨u, a, rfl⟩; exact ⟨u.2, Multiplicative.ofAdd.injective a⟩, fun a => ⟨⟨s, a.1⟩, congrArg Multiplicative.ofAdd a.2, rfl⟩⟩
theorem additiveMapKernel_subgroupOf : (additiveMapKernel h).subgroupOf B = (additiveMapToMonoidHom h).ker := Subgroup.comap_map_eq_self_of_injective (Subgroup.subtype_injective _) _
theorem additiveMapKernel_subgroupOf_normal : ((additiveMapKernel h).subgroupOf B).Normal := additiveMapKernel_subgroupOf h ▸ inferInstance
include h
theorem additiveMap_pow₂ {s} (m : s ∈ B) (n : ℕ) : l (s ^ n) = n • l s := Multiplicative.ofAdd.injective ((map_pow (additiveMapToMonoidHom h) ⟨s, m⟩ n).trans (ofAdd_nsmul _ _).symm)
theorem additiveMap_inv {s} (m : s ∈ B) : l s⁻¹ = -l s := Multiplicative.ofAdd.injective ((map_inv (additiveMapToMonoidHom h) ⟨s, m⟩).trans (ofAdd_neg _).symm)
theorem additiveMap_one : l 1 = 0 := Multiplicative.ofAdd.injective (map_one (additiveMapToMonoidHom h))
omit h
theorem additiveMapKernel_relIndex_eq_pow {p : ℕ} [Fact p.Prime] {l : G → ZMod (p ^ 1)} (h : ∀ s ∈ B, ∀ t ∈ B, l (s * t) = l s + l t) : ∃ e, (additiveMapKernel h).relIndex B = p ^ e := by
  rw [Subgroup.relIndex, additiveMapKernel_subgroupOf, Subgroup.index_ker]
  exact ((Nat.dvd_prime_pow Fact.out).1 (((additiveMapToMonoidHom h).range.card_subgroup_dvd_card).trans (by rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]))).imp fun _ a => a.2
theorem zmod_eq_zero_of_nsmul_eq_zero_of_not_dvd {p n : ℕ} [Fact p.Prime] (d : ¬ p ∣ n) {x : ZMod (p ^ 1)} (e : n • x = 0) : x = 0 := by
  have u : IsUnit (n : ZMod (p ^ 1)) := (ZMod.isUnit_iff_coprime _ _).2 (by rw [pow_one]; exact ((Nat.Prime.coprime_iff_not_dvd Fact.out).2 d).symm)
  rw [nsmul_eq_mul] at e
  exact u.mul_right_eq_zero.1 e
variable (c : ∀ a ∈ B, ∀ k ∈ K, a * k * a⁻¹ ∈ K)
include c
theorem exists_eq_mul_of_mem_sup {e} (m : e ∈ B ⊔ K) : ∃ a ∈ B, ∃ k ∈ K, e = a * k := by
  have := (Set.ext_iff.1 (Subgroup.coe_mul_of_left_le_normalizer_right B K fun a u => Subgroup.mem_normalizer_iff.2 fun k => ⟨c a u k, fun o => by simpa [mul_assoc] using c _ (inv_mem u) _ o⟩) e).1 m
  obtain ⟨a, u, k, v, w⟩ := Set.mem_mul.1 this
  exact ⟨a, u, k, v, w.symm⟩
theorem exists_mul_pow_eq_pow_mul {a k} (u : a ∈ B) (v : k ∈ K) (n : ℕ) : ∃ k' ∈ K, (a * k) ^ n = a ^ n * k' := by
  induction n with
  | zero => exact ⟨1, one_mem _, by simp⟩
  | succ n i =>
    obtain ⟨x, y, z⟩ := i
    exact ⟨a⁻¹ * x * a * k, mul_mem (by simpa using c _ (inv_mem u) _ y) v, by rw [pow_succ, z, pow_succ]; group⟩
end
variable {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p} {D : CurveWithCusps X} {H : Subgroup X.Au} {V : X.ValuationRings}
theorem additive_apply_eq_zero_of_mem_Kp {l : X.Au → ZMod (p ^ 1)} (h : ∀ s ∈ D.J, ∀ t ∈ D.J, l (s * t) = l s + l t) (o : D.IsCoveringGroup H) (z : ∀ s ∈ H, l s = 0) {s} (k : s ∈ ProPQuotientKernel₂ D) : l s = 0 :=
  ((mem_additiveMapKernel h).1 (Subgroup.mem_sInf.1 k (additiveMapKernel h) ⟨k_up o (fun s m => (mem_additiveMapKernel h).2 ⟨o.1 m, z s m⟩) fun _ m => ((mem_additiveMapKernel h).1 m).1, additiveMapKernel_subgroupOf_normal h, additiveMapKernel_relIndex_eq_pow h⟩)).2
theorem Kp_le_J_implicit : ProPQuotientKernel₂ D ≤ D.J := sInf_le ⟨(curveWithCusps_le_self D).1, by rw [Subgroup.subgroupOf_self]; infer_instance, 0, by simp⟩
theorem mem_proPKernel_of_smul_eq_noncusp (v : IsPlaceTrivialOnConstants ℚ_[p] V) (c : V ∉ D.C) {s} (m : s ∈ D.J) (e : s • V = V) : s ∈ ProPQuotientKernel₂ D := Subgroup.mem_sInf.2 fun _ h => h.1.2.2 V v c s m e
theorem open_comap_conj_of_normalizes {g} (n : D.NormalisesGroupAndCusps g) (o : D.IsCoveringGroup H) : D.IsCoveringGroup (H.comap (MulAut.conj g).toMonoidHom) := by
  refine ⟨fun u m => (n.1 u).1 (o.1 m), ?_, fun V v c u m e => o.2.2 (g • V) (Pl_smul_valuationSubring v g) (mt (n.2 V).1 c) (g * u * g⁻¹) ((n.1 u).2 m) (by rw [mul_smul, mul_smul, inv_smul_smul, e])⟩
  obtain ⟨S, f, a⟩ := o.2.1
  refine ⟨(fun x => g⁻¹ x) '' S, f.image _, fun u m => a _ (mem_Fx_iff_forall_apply_eq.2 fun x k => ?_)⟩
  have : u (g⁻¹ x) = g⁻¹ x := mem_Fx_iff_forall_apply_eq.1 m _ (k.imp (fun k => ⟨x, k, rfl⟩) fun ⟨c, e⟩ => ⟨_, e ▸ c_res_eq_apply_c g⁻¹ c⟩)
  change (g * u * g⁻¹) x = x
  rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, this, ← AlgEquiv.mul_apply, mul_inv_cancel, AlgEquiv.one_apply]
theorem conj_mem_Kp_of_Nm {g} (n : D.NormalisesGroupAndCusps g) {k} (m : k ∈ ProPQuotientKernel₂ D) : g * k * g⁻¹ ∈ ProPQuotientKernel₂ D := Subgroup.mem_sInf.2 fun H ⟨o, r, e, i⟩ => by
  refine Subgroup.mem_sInf.1 m (H.comap (MulAut.conj g).toMonoidHom) ⟨open_comap_conj_of_normalizes n o, ⟨fun u a w => ?_⟩, e, ?_⟩
  · have := r.conj_mem ⟨g * u * g⁻¹, (n.1 u).2 u.2⟩ a ⟨g * w * g⁻¹, (n.1 w).2 w.2⟩
    simpa [Subgroup.mem_subgroupOf, mul_assoc] using this
  · rw [Subgroup.relIndex_comap, ← i]
    congr 1
    exact le_antisymm (by rintro _ ⟨u, a, rfl⟩; exact (n.1 u).2 a) fun u a => ⟨g⁻¹ * u * g, (n.1 _).1 (by simpa [mul_assoc] using a), by simp [mul_assoc]⟩
end ProPGrothendieck.CurvesOverTowers.K
