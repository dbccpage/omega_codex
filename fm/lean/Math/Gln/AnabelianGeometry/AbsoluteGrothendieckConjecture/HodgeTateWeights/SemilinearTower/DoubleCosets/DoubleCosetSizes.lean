import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeights.SemilinearTower.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroAndOpenSubgroups.CappedGroupWeights.CuspClassCount

namespace AbsoluteGrothendieck.CurveHodgeTateWeights.R.LA
open AbsoluteGrothendieck.CrossedProductTowers (algClosureRootOfUnity IsPadicPower₃ LogFormPullbackAt)
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem padicInt_subgroup_index_eq_prime_pow (H : Subgroup (Multiplicative ℤ_[p])) (hH : H.index ≠ 0) :
    ∃ k : ℕ, H.index = p ^ k ∧ ∀ a : ℤ_[p], Multiplicative.ofAdd a ∈ H ↔ (p : ℤ_[p]) ^ k ∣ a := by
  have hp : p.Prime := Fact.out
  obtain ⟨k, m, hm, h⟩ := Nat.exists_eq_pow_mul_and_not_dvd hH p hp.ne_one
  haveI : NeZero (p ^ k) := ⟨pow_ne_zero _ hp.ne_zero⟩
  let f : Multiplicative ℤ_[p] →* Multiplicative (ZMod (p ^ k)) :=
    AddMonoidHom.toMultiplicative (PadicInt.toZModPow k).toAddMonoidHom
  have hK : ∀ a : ℤ_[p], Multiplicative.ofAdd a ∈ f.ker ↔ (p : ℤ_[p]) ^ k ∣ a := fun a => by
    rw [← Ideal.mem_span_singleton, ← PadicInt.ker_toZModPow]
    rfl
  have hi : f.ker.index = p ^ k := by
    have hs : Function.Surjective f := ZMod.ringHom_surjective (PadicInt.toZModPow k)
    rw [Subgroup.index_ker, MonoidHom.range_eq_top.2 hs, Subgroup.card_top]
    simp
  have hle : f.ker ≤ H := fun a ha => by
    obtain ⟨b, hb⟩ := (hK a.toAdd).1 ha
    have hu : IsUnit (m : ℤ_[p]) := PadicInt.isUnit_iff.2 (PadicInt.norm_natCast_eq_one_iff.2
      ((Nat.Prime.coprime_iff_not_dvd hp).2 hm))
    obtain ⟨u, hu⟩ := hu.exists_right_inv
    have h1 := H.pow_index_mem (Multiplicative.ofAdd (u * b))
    rw [← ofAdd_nsmul, nsmul_eq_mul, h, Nat.cast_mul, Nat.cast_pow, mul_assoc, ← mul_assoc (m : ℤ_[p]), hu, one_mul,
      ← hb] at h1
    exact h1
  have h2 : H.index = p ^ k := Nat.dvd_antisymm (hi ▸ Subgroup.index_dvd_of_le hle) ⟨m, h⟩
  have h3 := Subgroup.relIndex_mul_index hle
  rw [hi, h2] at h3
  have h4 : H ≤ f.ker := Subgroup.relIndex_eq_one.1 (Nat.eq_of_mul_eq_mul_right (pow_pos hp.pos k) (by simpa using h3))
  exact ⟨k, h2, fun a => by rw [← hK]; exact ⟨fun h => h4 h, fun h => hle h⟩⟩

section
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [T2Space F]

theorem padicInt_hom_ofAdd_natCast (e : Multiplicative ℤ_[p] →* F) (n : ℕ) :
    e (Multiplicative.ofAdd (n : ℤ_[p])) = e (Multiplicative.ofAdd 1) ^ n := by
  rw [← map_pow, ← ofAdd_nsmul, nsmul_one]

theorem padicInt_hom_ext_of_continuous₂ {e e' : Multiplicative ℤ_[p] →* F} (he : Continuous e) (he' : Continuous e')
    (h : e (Multiplicative.ofAdd 1) = e' (Multiplicative.ofAdd 1)) (a : ℤ_[p]) :
    e (Multiplicative.ofAdd a) = e' (Multiplicative.ofAdd a) :=
  congrFun (PadicInt.denseRange_natCast.equalizer (he.comp continuous_ofAdd) (he'.comp continuous_ofAdd)
    (funext fun n => by simp only [Function.comp, padicInt_hom_ofAdd_natCast, h])) a

theorem range_padicInt_hom_eq_cyc {e : Multiplicative ℤ_[p] →* F} (he : Continuous e) : e.range = Cyc (e (Multiplicative.ofAdd 1)) := by
  refine le_antisymm ?_ (Subgroup.topologicalClosure_minimal _ (by simp) ?_)
  · rintro _ ⟨a, rfl⟩
    refine PadicInt.denseRange_natCast.induction_on (p := fun a => e (Multiplicative.ofAdd a) ∈
      Cyc (e (Multiplicative.ofAdd 1))) a.toAdd
      ((Subgroup.isClosed_topologicalClosure _).preimage (he.comp continuous_ofAdd)) fun n => ?_
    rw [padicInt_hom_ofAdd_natCast]
    exact pow_mem (Subgroup.le_topologicalClosure _ (Subgroup.mem_zpowers _)) _
  · haveI : CompactSpace (Multiplicative ℤ_[p]) := inferInstanceAs (CompactSpace ℤ_[p])
    exact (isCompact_range he).isClosed

def laS (e : Multiplicative ℤ_[p] →* F) (h : ℤ_[p]) : Multiplicative ℤ_[p] →* F :=
  e.comp (AddMonoidHom.toMultiplicative (AddMonoidHom.mulLeft h))

theorem scaledPadicHom_apply₂ (e : Multiplicative ℤ_[p] →* F) (h a : ℤ_[p]) :
    laS e h (Multiplicative.ofAdd a) = e (Multiplicative.ofAdd (h * a)) := rfl

theorem continuous_scaledPadicHom₂ {e : Multiplicative ℤ_[p] →* F} (he : Continuous e) (h : ℤ_[p]) : Continuous (laS e h) :=
  he.comp (continuous_ofAdd.comp (continuous_const.mul continuous_toAdd))

theorem procyclic_inf_open_subgroup {e : Multiplicative ℤ_[p] →* F} (he : Continuous e) {V : Subgroup F} [V.FiniteIndex] :
    ∃ k : ℕ, V.relIndex (Cyc (e (Multiplicative.ofAdd 1))) = p ^ k ∧
      (∀ a : ℤ_[p], e (Multiplicative.ofAdd a) ∈ V ↔ (p : ℤ_[p]) ^ k ∣ a) ∧
      ∀ d, d ∈ Cyc (e (Multiplicative.ofAdd 1) ^ p ^ k) ↔ d ∈ V ∧ d ∈ Cyc (e (Multiplicative.ofAdd 1)) := by
  obtain ⟨k, h1, h2⟩ := padicInt_subgroup_index_eq_prime_pow (V.comap e) (by
    rw [Subgroup.index_comap]
    exact Subgroup.FiniteIndex.index_ne_zero)
  rw [Subgroup.index_comap, range_padicInt_hom_eq_cyc he] at h1
  refine ⟨k, h1, h2, fun d => ?_⟩
  have h3 := range_padicInt_hom_eq_cyc (continuous_scaledPadicHom₂ he ((p ^ k : ℕ) : ℤ_[p]))
  rw [scaledPadicHom_apply₂, mul_one, padicInt_hom_ofAdd_natCast] at h3
  rw [← h3, ← range_padicInt_hom_eq_cyc he]
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨(h2 _).2 ⟨a.toAdd, by rw [← Nat.cast_pow]; rfl⟩, _, rfl⟩
  · rintro ⟨h4, a, rfl⟩
    obtain ⟨b, hb⟩ := (h2 a.toAdd).1 h4
    exact ⟨Multiplicative.ofAdd b, by rw [scaledPadicHom_apply₂, Nat.cast_pow, ← hb]; rfl⟩

theorem isHom_padicInt_hom_eq_mul {e : Multiplicative ℤ_[p] →* F} (he : Continuous e) {V : Subgroup F} (hV : ∀ a, e a ∈ V)
    {l : F → ℤ_[p]} (hl : IsHom p V l) (a : ℤ_[p]) :
    l (e (Multiplicative.ofAdd a)) = a * l (e (Multiplicative.ofAdd 1)) := by
  have hc : Continuous fun a : ℤ_[p] => l (e (Multiplicative.ofAdd a)) :=
    hl.1.comp_continuous (he.comp continuous_ofAdd) fun a => hV _
  refine congrFun (PadicInt.denseRange_natCast.equalizer hc (continuous_id.mul continuous_const) (funext fun n => ?_)) a
  show l (e _) = (n : ℤ_[p]) * _
  induction n with
  | zero =>
    have := hl.2 1 V.one_mem 1 V.one_mem
    simpa using this
  | succ n ih => rw [Nat.cast_succ, ofAdd_add, map_mul, hl.2 _ (hV _) _ (hV _), ih, add_mul, one_mul]
end

theorem sum_relIndex_doubleCoset_eq_index₂ {G ι : Type} [Group G] (H J : Subgroup G) [H.FiniteIndex] (s : Finset ι) (t : ι → G) (K : ι → Subgroup G)
    (hK : ∀ i g, g ∈ K i ↔ (t i)⁻¹ * g * t i ∈ J)
    (h : ∀ g, ∃! i, i ∈ s ∧ ∃ v ∈ H, ∃ u ∈ J, g = v * t i * u) : ∑ i ∈ s, H.relIndex (K i) = H.index := by
  classical
  haveI := Fintype.ofFinite (G ⧸ H)
  choose f hf hu using h
  have hsm : ∀ (u : J) (g : G), u • (g : G ⧸ H) = ((u * g : G) : G ⧸ H) := fun _ _ => rfl
  rw [Subgroup.index, Nat.card_eq_fintype_card, ← Finset.card_univ,
    Finset.card_eq_sum_card_fiberwise (f := fun x : G ⧸ H => f x.out⁻¹) (t := s) fun x _ => (hf _).1]
  refine Finset.sum_congr rfl fun i hi => ?_
  let φ : J →* K i := MonoidHom.mk' (fun u => ⟨t i * u * (t i)⁻¹, (hK i _).2 (by simp [mul_assoc])⟩)
    fun a b => Subtype.ext (by simp [mul_assoc])
  have hs : Function.Surjective φ := fun g => ⟨⟨_, (hK i g).1 g.2⟩, Subtype.ext (by simp [φ, mul_assoc])⟩
  have h1 : (H.subgroupOf (K i)).comap φ = MulAction.stabilizer J (((t i)⁻¹ : G) : G ⧸ H) := by
    ext u
    rw [MulAction.mem_stabilizer_iff, hsm, eq_comm, QuotientGroup.eq,
      inv_inv, ← mul_assoc]
    rfl
  rw [Subgroup.relIndex, ← Subgroup.index_comap_of_surjective _ hs, h1, MulAction.index_stabilizer,
    ← Set.ncard_coe_finset]
  congr 1
  ext x
  simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq, MulAction.mem_orbit_iff]
  constructor
  · rintro ⟨u, hu'⟩
    rw [hsm, ← x.out_eq, eq_comm, QuotientGroup.eq] at hu'
    exact (hu _ i ⟨hi, _, hu', u⁻¹, inv_mem u.2, by simp [mul_assoc]⟩).symm
  · rintro rfl
    obtain ⟨-, v, hv, u, hu', h2⟩ := hf x.out⁻¹
    refine ⟨⟨u⁻¹, inv_mem hu'⟩, ?_⟩
    rw [hsm]
    conv_rhs => rw [← x.out_eq]
    rw [eq_comm, QuotientGroup.eq]
    convert hv using 1
    conv_lhs => enter [1]; rw [h2]
    simp [mul_assoc]

end
end AbsoluteGrothendieck.CurveHodgeTateWeights.R.LA
