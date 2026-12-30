import Gln.ArtinConjecture.AllFieldsProofs.PatchedComplexes.ArithmeticHomologyFiniteness.FullSupport.NeatLevel
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical
open Topology

namespace ArtinAllFieldsProofs.NeatLevelResolution
open ArtinAllFields.EF.Sh ArtinAllFields.Cx

variable {p N : ℕ} {K : Type} [Field K] [NumberField K] {S : Set (Pl K)} {J : Subgroup (GA K N)} {R : Type} [CommRing R]
  {W : Type} [AddCommGroup W] [Module R W]

def tr (L : Subgroup (GA K N)) (b x : GA K N) (f : GA K N → W) : GA K N → W := fun a => if b⁻¹ * a ∈ L then f (x * b⁻¹ * a) else 0

section
variable (L : Subgroup (GA K N))

theorem tr_add (b x : GA K N) (f g : GA K N → W) : tr L b x (f + g) = tr L b x f + tr L b x g := by
  funext a; simp only [tr, Pi.add_apply]; split_ifs <;> simp

theorem tr_smul (b x : GA K N) (r : R) (f : GA K N → W) : tr L b x (r • f) = r • tr L b x f := by
  funext a; simp only [tr, Pi.smul_apply]; split_ifs <;> simp

theorem tr_zero (b x : GA K N) : tr L b x (0 : GA K N → W) = 0 := by
  funext a; simp [tr]

theorem tr_right (b x : GA K N) {l : GA K N} (hl : l ∈ L) (f : GA K N → W) : tr L (b * l) (x * l) f = tr L b x f := by
  funext a
  simp only [tr, mul_inv_rev, mul_assoc]
  have e : l⁻¹ * (b⁻¹ * a) ∈ L ↔ b⁻¹ * a ∈ L := Subgroup.mul_mem_cancel_left L (L.inv_mem hl)
  simp only [e, mul_inv_cancel_left]

theorem tr_eqv (b x e : GA K N) (f : GA K N → W) :
    tr L (e * b) (e * x) (fun a => f (e⁻¹ * a)) = fun a => tr L b x f (e⁻¹ * a) := by
  funext a
  simp only [tr, mul_inv_rev, mul_assoc, inv_mul_cancel_left]

theorem tr_self (x : GA K N) (f : GA K N → W) : tr L x x f = fun a => if x⁻¹ * a ∈ L then f a else 0 := by
  funext a; simp [tr]

theorem tr_eq_zero {b x : GA K N} {f : GA K N → W} (h : ∀ a, x⁻¹ * a ∈ L → f a = 0) : tr L b x f = 0 := by
  funext a; simp only [tr, Pi.zero_apply]; split_ifs with m
  · exact h _ (by simpa [mul_assoc] using m)
  · rfl

theorem tr_support {b x : GA K N} {f : GA K N → W} {a : GA K N} (h : tr L b x f a ≠ 0) : b⁻¹ * a ∈ L := by
  by_contra m; exact h (by simp [tr, m])

end

variable [Fact p.Prime]

theorem tr_mem (h : IsCompactOpenSubgroupAt S J) (V : Rep.{0} R J) {f : GA K N → V} (hf : f ∈ coef S (cong p K N) (typedJ S J V)) (b x : GA K N) :
    tr (lev p S J) b x f ∈ coef S (cong p K N) (typedJ S J V) := by
  have hf' := Lc.coef_translate hf (x * b⁻¹)
  have := Lc.coef_pointwise hf' (π' := typedJ S J V) (fun a w => if b⁻¹ * a ∈ lev p S J then w else 0) (fun a => by simp)
    (fun u hu a => by
      have : part Sᶜ u ∈ lev p S J := cong_le_lev u hu
      simp only [← mul_assoc, Subgroup.mul_mem_cancel_right _ this])
    (by
      have o : IsOpen {z : GA K N | b⁻¹ * z * b ∈ lev p S J} :=
        (isOpen_lev h).preimage ((continuous_const.mul continuous_id).mul continuous_const)
      filter_upwards [o.mem_nhds (by simp)] with z hz a
      have e : b⁻¹ * (z * a) = (b⁻¹ * z * b) * (b⁻¹ * a) := by group
      simp only [e, Subgroup.mul_mem_cancel_left _ hz])
    (fun y g ⟨hg1, C, hC, hg2⟩ => by
      refine ⟨fun a j => ?_, C, hC, fun a ha => by simp [hg2 a ha]⟩
      have hj : ((j : GA K N)) ∈ lev p S J := J_le_lev j.2
      have e1 : part S (a * (j : GA K N)) = part S a * (j : GA K N) := by rw [map_mul, h.at_ j j.2]
      simp only [e1, ← mul_assoc, Subgroup.mul_mem_cancel_right _ hj, hg1 a j]
      split_ifs <;> simp)
  exact this

def cosets (L : Subgroup (GA K N)) (f : GA K N → W) : Set (GA K N ⧸ L) := {q | ∃ a, f a ≠ 0 ∧ (a : GA K N ⧸ L) = q}

theorem out_mem_iff (L : Subgroup (GA K N)) (q : GA K N ⧸ L) (a : GA K N) : q.out⁻¹ * a ∈ L ↔ q = (a : GA K N ⧸ L) := by
  rw [← QuotientGroup.eq, QuotientGroup.out_eq']

theorem tr_out_eq_zero (L : Subgroup (GA K N)) {f : GA K N → W} {q : GA K N ⧸ L} (hq : q ∉ cosets L f) : tr L q.out q.out f = 0 := by
  rw [tr_self]; funext a; simp only [Pi.zero_apply]
  split_ifs with m
  · by_contra ne; exact hq ⟨a, ne, ((out_mem_iff L q a).1 m).symm⟩
  · rfl

theorem sum_tr (L : Subgroup (GA K N)) (f : GA K N → W) {Q : Finset (GA K N ⧸ L)} (hQ : cosets L f ⊆ Q) :
    ∑ q ∈ Q, tr L q.out q.out f = f := by
  funext a
  rw [Finset.sum_apply]
  simp only [tr_self, out_mem_iff]
  rw [Finset.sum_ite_eq']
  split_ifs with m
  · rfl
  · by_contra ne; exact m (hQ ⟨a, Ne.symm ne, rfl⟩)

theorem finite_cosets_of_mem_coef (h : IsCompactOpenSubgroupAt S J) (V : Rep.{0} R J) {f : GA K N → V} (hf : f ∈ coef S (cong p K N) (typedJ S J V)) :
    (cosets (lev p S J) f).Finite := by
  obtain ⟨h1, -, h3, C, hC, h4⟩ := hf
  obtain ⟨V0, hV0, o0, one0⟩ := mem_nhds_iff.1 h3
  obtain ⟨T, hT⟩ := hC.elim_finite_subcover (fun c : GA K N => (fun y => y * c⁻¹) ⁻¹' V0)
    (fun c => o0.preimage (continuous_mul_const _)) (fun c _ => Set.mem_iUnion.2 ⟨c, by simpa using one0⟩)
  choose CS hCS hCS' using fun t : GA K N => (h1 t).2
  let K0 := (fun z : GA K N × GA K N => z.1 * z.2) '' (C ×ˢ ⋃ t ∈ T, CS t)
  have cK0 : IsCompact K0 := (hC.prod (T.finite_toSet.isCompact_biUnion fun t _ => hCS t)).image continuous_mul
  have sub : ∀ a, f a ≠ 0 → a ∈ K0 := by
    intro a ha
    have ha1 : part Sᶜ a ∈ C := by by_contra m; exact ha (h4 a m)
    obtain ⟨t, ht, m⟩ : ∃ t ∈ T, part Sᶜ a * t⁻¹ ∈ V0 := by simpa using hT ha1
    have e : part Sᶜ a * part S a = a := by
      have := part_mul_compl Sᶜ a; rwa [compl_compl] at this
    have e2 : part Sᶜ a * t⁻¹ * (t * part S a) = a := by rw [mul_assoc, inv_mul_cancel_left, e]
    have hf' : f (t * part S a) ≠ 0 := by
      have := hV0 m (t * part S a)
      rw [← this, e2]; exact ha
    refine ⟨(part Sᶜ a, part S a), ⟨ha1, Set.mem_biUnion ht ?_⟩, e⟩
    by_contra m'; exact hf' (hCS' t a m')
  obtain ⟨T', hT'⟩ := cK0.elim_finite_subcover (fun k : GA K N => (fun y => k⁻¹ * y) ⁻¹' (lev p S J : Set (GA K N)))
    (fun k => (isOpen_lev h).preimage (continuous_const_mul _)) (fun k _ => Set.mem_iUnion.2 ⟨k, by simp⟩)
  refine ((T'.finite_toSet).image (fun k : GA K N => (QuotientGroup.mk k : GA K N ⧸ lev p S J))).subset ?_
  rintro _ ⟨a, ha, rfl⟩
  obtain ⟨k, hk, m⟩ : ∃ k ∈ T', k⁻¹ * a ∈ lev p S J := by simpa using hT' (sub a ha)
  exact ⟨k, hk, QuotientGroup.eq.2 m⟩

def onCoset (L : Subgroup (GA K N)) (z : GA K N) : Submodule R (GA K N → W) where
  carrier := {g | ∀ a, z⁻¹ * a ∉ L → g a = 0}
  add_mem' {f g} hf hg a m := by simp [hf a m, hg a m]
  zero_mem' a _ := rfl
  smul_mem' r g hg a m := by simp [hg a m]

omit [Fact p.Prime] in
theorem finite_onCoset [IsNoetherianRing R] (h : IsCompactOpenSubgroupAt S J) (V : Rep.{0} R J) [Module.Finite R V] (z : GA K N) :
    Module.Finite R ↥(coef S (cong p K N) (typedJ S J V) ⊓ onCoset (lev p S J) z) := by
  let ev : ↥(coef S (cong p K N) (typedJ S J V) ⊓ onCoset (lev p S J) z) →ₗ[R] V :=
    { toFun := fun g => g.1 z, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  refine Module.Finite.of_injective (S := R) (σ := RingHom.id R) (σ' := RingHom.id R) ev ?_
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  rintro ⟨g, ⟨hg, hz⟩⟩ e0
  change g z = 0 at e0
  apply Subtype.ext; funext a; change g a = 0
  by_cases m : z⁻¹ * a ∈ lev p S J
  · obtain ⟨h1, u, hu, hu'⟩ := (mem_lev h).1 m
    have ea : a = z * part S (z⁻¹ * a) * part Sᶜ u := by
      rw [hu', mul_assoc, part_mul_compl, mul_inv_cancel_left]
    have t := (hg.1 z).1 1 ⟨_, h1⟩
    simp only [one_mul, map_one, mul_one] at t
    rw [part_part, Set.inter_self, e0, map_zero] at t
    rw [ea, hg.2.1 u hu]
    exact t
  · exact hz a m

end ArtinAllFieldsProofs.NeatLevelResolution
