import Gln.AnabelianGeometry.TeichmullerForms.Moduli.Nodal
import Gln.AnabelianGeometry.TeichmullerForms.Moduli.Nodal.Global
import Gln.AnabelianGeometry.TeichmullerForms.Prym.Eigendifferentials

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Prym
open Rigidity Moduli.Nodal MulAction WithZero
open scoped Pointwise

variable {k E H : Type} [Field k] [CommRing E] [Algebra k E] [IsFunctionRing k E] [Group H]
  [MulSemiringAction H E] [SMulCommClass H k E]

variable (k) in
def firstKind [IsAlgClosed k] [CharZero k] (x : E) (m : ℕ) : Submodule k E :=
  ⨅ P : Point k E, P.stalk (m * P.ordDiff x)

namespace Induction
variable {ρ : H →* kˣ} {c : Component k E} {P : Point k E} {γ : H} {x α : E} {M : ℕ}

theorem card_mul_card_le {ι Y : Type*} [Fintype ι] [Finite H] [MulAction H Y] (w : ι → Y)
    (hne : ∀ i j (γ : H), γ • w i = w j → i = j) (hM : ∀ i, Nat.card (stabilizer H (w i)) = M)
    {T : Set Y} (hT : T.Finite) (h : ∀ i, orbit H (w i) ⊆ T) :
    Fintype.card ι * Nat.card H ≤ T.ncard * M := by
  grw [← Set.ncard_le_ncard (Set.iUnion_subset h) hT]
  rw [Set.ncard_iUnion_of_finite fun i => hT.subset (h i), finsum_eq_sum_of_fintype, Finset.sum_mul,
    Finset.sum_const_nat (m := Nat.card H) fun i _ => by
      rw [← index_stabilizer, ← hM i, Subgroup.index_mul_card], Finset.card_univ]
  refine fun i j hij => Set.disjoint_range_iff.2 fun γ δ e => hij (hne i j (δ⁻¹ * γ) ?_)
  rw [mul_smul, e, inv_smul_smul]

theorem smul_ring_eq_iff {γ : stabilizer H c} {v w : Place k c.F} :
    γ • v.ring = w.ring ↔ γ.1 • (⟨c, v⟩ : Point k E) = ⟨c, w⟩ := by
  simp [Point.smul_mk, Place.ext_iff, Place.ring_smul]

theorem card_stabilizer_ring (w : Place k c.F) :
    Nat.card (stabilizer (stabilizer H c) w.ring) = Nat.card (stabilizer H (⟨c, w⟩ : Point k E)) :=
  Nat.card_congr ⟨fun γ => ⟨γ.1.1, smul_ring_eq_iff.1 γ.2⟩,
    fun γ => ⟨⟨γ, congrArg Point.component γ.2⟩, smul_ring_eq_iff.2 γ.2⟩, fun _ => rfl, fun _ => rfl⟩

theorem exists_restrict_eq_of_mem_eigenspace [CharZero k] [Fintype H] {u : c.F}
    (hu : u ∈ eigenspace c.F (ρ.comp (stabilizer H c).subtype)) :
    ∃ α : E, c.restrict α = u ∧ (∀ γ : H, γ • α = (ρ γ : k) • α) ∧
      ∀ c' ∉ orbit H c, c'.restrict α = 0 := by
  classical
  obtain ⟨f, hf⟩ := exists_restrict_eq (Pi.single (M := fun c : Component k E => c.F) c u)
  have h₀ {c' : Component k E} {γ : H} (h : γ • c ≠ c') : c'.restrict (γ • f) = 0 := by
    rw [← inv_inv γ, ← c'.smul_restrict_eq_zero, hf, Pi.single_eq_of_ne (mt inv_smul_eq_iff.1 h.symm)]
  have h₁ (γ : H) : c.restrict ((ρ γ : k)⁻¹ • γ • f) = if γ • c = c then u else 0 := by
    split_ifs with h
    · rw [map_smul, ← c.smul_restrict ⟨γ, h⟩, hf, Pi.single_eq_same, mem_eigenspace.1 hu, ← Algebra.smul_def]
      simp
    · rw [map_smul, h₀ h, smul_zero]
  refine ⟨(Finset.card {γ : H | γ • c = c} : k)⁻¹ • ∑ γ : H, (ρ γ : k)⁻¹ • γ • f, ?_, fun γ => ?_,
    fun c' h => by simp [fun γ : H => h₀ (not_exists.1 h γ)]⟩
  · simp only [map_smul _ _ (Finset.sum _ _), map_sum, h₁, ← Finset.sum_filter, Finset.sum_const,
      ← Nat.cast_smul_eq_nsmul k]
    exact inv_smul_smul₀ (Nat.cast_ne_zero.2 (Finset.card_ne_zero.2 ⟨1, by simp⟩)) u
  · simp only [Finset.smul_sum]
    refine Fintype.sum_equiv (.mulLeft γ) _ _ fun δ => ?_
    simp only [smul_comm γ (_ : k), smul_smul, Equiv.coe_mulLeft, map_mul, Units.val_mul]
    congr 1
    field_simp

variable [IsAlgClosed k]

def cotangentScalar (P : Point k E) (γ : H) : k :=
  P.place.eval (P.component.restrict (γ • P.parameter.1) / P.component.restrict P.parameter)

theorem cotangentScalar_eq (γ : stabilizer H P) : cotangentScalar P γ.1 = (P.tangentCharacter H γ)⁻¹ := by
  have := Point.eval_eq_place (Point.mul_mem (Point.smul_mem_of_fixed γ.2 (P.power_mem (-1))) (P.power_mem 1))
  rw [Point.eval, Point.coeff_mul_power, zero_sub, Point.coeff_smul_of_fixed γ (P.power_mem _),
    Point.coeff_power] at this
  simpa [cotangentScalar, Point.power_neg_one, Point.power_one, div_eq_mul_inv] using this.symm

variable [CharZero k]

theorem coeff_ordDiff_smul (hx : IsNonconstant k x) (hH : γ • x = x) (hγ : γ • P = P)
    (hα : α ∈ P.stalk (P.ordDiff x)) :
    P.coeff (P.ordDiff x) (γ • α) = cotangentScalar P γ * P.coeff (P.ordDiff x) α := by
  obtain ⟨y, hy, h₀, hv⟩ : ∃ y : E, γ • y = y ∧ P.ordDiff x + 1 ≠ 0 ∧
      P.valuation y = exp (-(P.ordDiff x + 1)) := by
    by_cases h : x ∈ P.stalk 0
    · exact ⟨_, by simp [smul_sub, hH], by linarith [Point.ordDiff_nonneg hx h], Point.valuation_sub_eval hx h⟩
    · obtain ⟨l, hl, h⟩ := Point.exists_valuation_eq h
      exact ⟨x, hH, by simp [Point.ordDiff_eq hx h hl.ne', h, hl.ne']⟩
  have h := (Point.coeff_smul_of_fixed ⟨γ, hγ⟩ hv.le).symm
  rw [hy, mul_eq_right₀ (Point.coeff_ne_zero hv), zpow_neg, inv_eq_one, zpow_add' (.inr (.inl h₀)),
    zpow_one] at h
  rw [Point.coeff_smul_of_fixed ⟨γ, hγ⟩ hα, cotangentScalar_eq ⟨γ, hγ⟩, eq_inv_of_mul_eq_one_left h]

theorem exists_cotangentCharacter [Finite H] {X : Gluing k E} (h : X.IsAdmissible H) (P : Point k E) :
    ∃ θ : stabilizer H P →* kˣ, Function.Injective θ ∧ ∀ γ, cotangentScalar P γ.1 = θ γ := by
  obtain ⟨v, hv⟩ := (X.branchesOn P.component).exists_notMem
  exact ⟨(P.tangentCharacter H).toHomUnits⁻¹, fun γ δ e => Point.tangentCharacter_injective
    ⟨v, h.free _ (mt Finset.mem_preimage.2 hv)⟩ (by simpa using congrArg Units.val e),
    fun γ => by simp [cotangentScalar_eq]⟩

variable (ρ c) in
def IsCotangentAt (P : Point k E) : Prop := ∃ (w : Place k c.F) (γ : H), γ • (⟨c, w⟩ : Point k E) = P ∧
  ∀ δ ∈ stabilizer H (⟨c, w⟩ : Point k E), cotangentScalar ⟨c, w⟩ δ = ρ δ

structure IsInduced (x : E) (ρ : H →* kˣ) (c : Component k E) (α : E) : Prop where
  mem_stalk : ∀ P : Point k E, α ∈ P.stalk (P.ordDiff x)
  smul_eq : ∀ γ : H, γ • α = (ρ γ : k) • α
  restrict_eq_zero : ∀ c' ∉ orbit H c, c'.restrict α = 0

theorem IsInduced.coeff_eq_zero_iff (h : IsInduced x ρ c α) :
    P.coeff (P.ordDiff x) α = 0 ↔ α ∈ P.stalk (P.ordDiff x - 1) :=
  ⟨fun h₀ => Point.mem_of_coeff (h.mem_stalk P) h₀, fun h => Point.coeff_eq_zero h⟩

section
variable (hx : IsNonconstant k x) (hH : ∀ γ : H, γ • x = x)
include hx hH

theorem exists_isInduced [Fintype H] {u : c.F}
    (hu : u ∈ eigendifferentials (c.restrict x) (ρ.comp (stabilizer H c).subtype)) :
    ∃ α, IsInduced x ρ c α ∧ c.restrict α = u := by
  obtain ⟨α, rfl, hα, h₀⟩ := exists_restrict_eq_of_mem_eigenspace hu.2
  refine ⟨α, ⟨fun P => ?_, hα, h₀⟩, rfl⟩
  by_cases h : P.component ∈ orbit H c
  · obtain ⟨γ, rfl⟩ := mem_orbit_symm.1 h
    have : α ∈ (γ • P).stalk ((γ • P).ordDiff x) := hu.1 (γ • P).place
    rwa [P.smul_ordDiff γ hx, hH, P.mem_smul_stalk, hα, Submodule.smul_mem_iff _ (Units.ne_zero _)] at this
  · exact Point.mem_of_restrict_eq_zero (h₀ _ h)

theorem IsInduced.smul_coeff_eq_zero_iff (h : IsInduced x ρ c α) :
    (γ • P).coeff ((γ • P).ordDiff x) α = 0 ↔ P.coeff (P.ordDiff x) α = 0 := by
  rw [h.coeff_eq_zero_iff, h.coeff_eq_zero_iff, P.smul_ordDiff γ hx, hH, P.mem_smul_stalk, h.smul_eq,
    Submodule.smul_mem_iff _ (Units.ne_zero _)]

theorem IsInduced.isCotangentAt (h : IsInduced x ρ c α) (hP : P.coeff (P.ordDiff x) α ≠ 0) :
    IsCotangentAt ρ c P := by
  obtain ⟨γ, rfl⟩ : c ∈ orbit H P.component := mem_orbit_symm.1 <| by_contra fun hc =>
    hP (h.coeff_eq_zero_iff.2 (Point.mem_of_restrict_eq_zero (h.restrict_eq_zero _ hc)))
  refine ⟨(γ • P).place, γ⁻¹, inv_smul_smul γ P, fun δ hδ => ?_⟩
  have := coeff_ordDiff_smul (P := γ • P) hx (hH δ) hδ (h.mem_stalk _)
  rw [h.smul_eq, map_smul] at this
  exact mul_right_cancel₀ (mt (h.smul_coeff_eq_zero_iff hx hH).1 hP) this.symm

end

structure IsAmple (X : Gluing k E) (ρ : H →* kˣ) (M : ℕ) : Prop where
  admissible : X.IsAdmissible H
  four_le : 4 ≤ M
  pow_eq : ρ ^ M = 1
  faithful : ∀ b ∈ X.branches, ∀ γ ∈ stabilizer H b, ρ γ = 1 → γ = 1
  card : ∀ b ∈ X.branches, Nat.card (stabilizer H b) = M
  exists_branches : ∀ c : Component k E, ∃ s ⊆ X.branches, 3 * M ≤ s.card ∧ (∀ P ∈ s, P.component = c) ∧
    ∀ P ∈ s, ∀ γ : H, γ • P ∈ s → γ • P = P

namespace IsAmple
variable {X : Gluing k E} (h : IsAmple X ρ M)
include h

section
omit [IsAlgClosed k] [CharZero k]

theorem inv : IsAmple X ρ⁻¹ M :=
  { h with pow_eq := by rw [inv_pow, h.pow_eq, inv_one], faithful := by simpa using h.faithful }

theorem smul_mem_branches : γ • P ∈ X.branches ↔ P ∈ X.branches := by
  simp [X.mem_branches, h.admissible.partner_smul]

theorem stabilizer_ne_bot {w : Place k c.F} : stabilizer (stabilizer H c) w.ring ≠ ⊥ ↔ ⟨c, w⟩ ∈ X.branches := by
  rw [Ne, ← Subgroup.card_eq_one, card_stabilizer_ring]
  exact ⟨not_imp_comm.1 fun hw => Subgroup.card_eq_one.2 (bot_unique (h.admissible.free _ hw)),
    fun hw _ => by linarith [h.card _ hw, h.four_le]⟩

theorem card_le_ncard [Finite H] (c : Component k E) :
    3 * Nat.card (stabilizer H c) ≤ {w | Point.mk c w ∈ X.branches}.ncard := by
  obtain ⟨s, hs, hM, hc, hne⟩ := h.exists_branches c
  have (P : s) : ∃ w, Point.mk c w = P.1 := by
    obtain rfl := hc P.1 P.2
    exact ⟨P.1.place, rfl⟩
  choose w hw using this
  have hsmul (γ : stabilizer H c) (P : s) : Point.mk c (γ • w P) = γ.1 • P.1 := by rw [← hw P, Point.smul_mk]
  have := card_mul_card_le (H := stabilizer H c) (M := M) w (T := {w | Point.mk c w ∈ X.branches}) ?_ ?_
    ((X.branchesOn c).finite_toSet.subset fun _ => (Finset.mem_preimage (f := Point.mk c)).2) ?_
  · grw [Fintype.card_coe, ← hM, mul_right_comm] at this
    exact Nat.le_of_mul_le_mul_right this (four_pos.trans_le h.four_le)
  · intro P Q γ e
    replace e : γ.1 • P.1 = Q.1 := by rw [← hsmul γ P, e, hw Q]
    exact Subtype.ext ((hne P.1 P.2 γ.1 (by simp [e])).symm.trans e)
  · intro P
    rw [← h.card P.1 (hs P.2), ← hw P, ← card_stabilizer_ring (w P)]
    simp only [mem_stabilizer_iff, Place.ext_iff, Place.ring_smul]
  · rintro P _ ⟨γ, rfl⟩
    simpa [hsmul, h.smul_mem_branches] using hs P.2

theorem isAmplyRamified [Finite H] (c : Component k E) :
    IsAmplyRamified c.F (ρ.comp (stabilizer H c).subtype) M where
  pow_eq := MonoidHom.ext fun γ => DFunLike.congr_fun h.pow_eq γ.1
  faithful w γ hγ h₁ := by
    rw [mem_stabilizer_iff, smul_ring_eq_iff] at hγ
    ext
    by_cases hw : Point.mk c w ∈ X.branches
    exacts [h.faithful _ hw γ.1 hγ h₁, h.admissible.free _ hw γ.1 hγ]
  card w hw := (card_stabilizer_ring w).trans (h.card _ (h.stabilizer_ne_bot.1 hw))
  many := by simpa only [h.stabilizer_ne_bot] using h.card_le_ncard c

end

variable [Fintype H] (hx : IsNonconstant k x) (hH : ∀ γ : H, γ • x = x)
include hx hH

theorem exists_mem_mul {q : E} (hq : q ∈ firstKind k x 2) (hqH : ∀ γ : H, γ • q = q) {V W : Submodule k E}
    (hV : ∀ α, IsInduced x ρ c α → α ∈ V) (hW : ∀ β, IsInduced x ρ⁻¹ c β → β ∈ W) :
    ∃ r ∈ V * W, (∀ c' ∈ orbit H c, c'.restrict r = c'.restrict q) ∧
      ∀ c' ∉ orbit H c, c'.restrict r = 0 := by
  have hc := ((h.isAmplyRamified c).mul_eq (hx c) (by simp [hH])).ge (x := c.restrict q)
    ⟨fun w => (Submodule.mem_iInf _).1 hq ⟨c, w⟩, by simp [mem_eigenspace, hqH]⟩
  obtain ⟨r, hr, he, hrH, h₀⟩ : ∃ r ∈ V * W, c.restrict r = c.restrict q ∧ (∀ γ : H, γ • r = r) ∧
      ∀ c' ∉ orbit H c, c'.restrict r = 0 := by
    refine Submodule.mul_induction_on hc (fun u hu v hv => ?_) ?_
    · obtain ⟨α, hα, rfl⟩ := exists_isInduced hx hH hu
      obtain ⟨β, hβ, rfl⟩ := exists_isInduced (ρ := ρ⁻¹) hx hH hv
      exact ⟨_, Submodule.mul_mem_mul (hV α hα) (hW β hβ),
        by simp +contextual [hα.smul_eq, hβ.smul_eq, hα.restrict_eq_zero]⟩
    · rintro _ _ ⟨r, hr, rfl, h₁, h₂⟩ ⟨s, hs, rfl, h₃, h₄⟩
      exact ⟨_, add_mem hr hs, by simp +contextual [h₁, h₂, h₃, h₄]⟩
  refine ⟨r, hr, ?_, h₀⟩
  rintro _ ⟨γ, rfl⟩
  simpa [hrH, hqH] using congrArg (c.translate γ) he

theorem exists_separating {ι : Type} [Fintype ι] (b : ι → Point k E) (hb : ∀ i, b i ∈ X.branches)
    (hne : ∀ i j (γ : H), γ • b i = b j → i = j) (hρ : ∀ i, IsCotangentAt ρ c (b i)) {s : Finset ι}
    (hs : 2 * s.card ≤ Fintype.card ι) {i : ι} (hi : i ∉ s) :
    ∃ α, IsInduced x ρ c α ∧ (b i).coeff ((b i).ordDiff x) α ≠ 0 ∧
      ∀ j ∈ s, (b j).coeff ((b j).ordDiff x) α = 0 := by
  choose w γ hγ hρ using hρ
  obtain ⟨u, hu, h₀, hui, hus⟩ := (h.isAmplyRamified c).exists_separating h.four_le (hx c) (by simp [hH]) w
    (fun i => c.restrict (Point.parameter ⟨c, w i⟩)) (fun i => Point.ord_parameter ⟨c, w i⟩)
    (fun i => h.stabilizer_ne_bot.2 (h.smul_mem_branches.1 ((hγ i).symm ▸ hb i)))
    (fun i j δ e => hne i j (γ j * δ * (γ i)⁻¹) (by simp [← hγ, mul_smul, smul_ring_eq_iff.1 e]))
    (fun i δ hδ => by rw [c.smul_restrict]; exact hρ i δ (smul_ring_eq_iff.1 hδ)) hs hi
  obtain ⟨α, hα, rfl⟩ := exists_isInduced hx hH hu
  have (j : ι) : (b j).coeff ((b j).ordDiff x) α = 0 ↔
      0 < (w j).ord (c.restrict α) + canonicalDivisor k (c.restrict x) (w j) := by
    rw [← hγ, hα.smul_coeff_eq_zero_iff hx hH, hα.coeff_eq_zero_iff,
      Point.mem_iff_le (P := ⟨c, w j⟩) ((w j).valuation_eq_exp h₀), Int.le_sub_one_iff, neg_lt_iff_pos_add']
    rfl
  exact ⟨α, hα, mt (this i).1 hui.not_gt, fun j hj => (this j).2 (hus j hj)⟩

theorem exists_isolating {c' : Component k E} {T : Finset (Point k E)} (hne : T.Nonempty)
    (hT : ∀ b ∈ T, b ∈ X.branches ∧ IsCotangentAt ρ c b ∧ IsCotangentAt ρ⁻¹ c' (X.partner b)) :
    ∃ b ∈ T, ∃ α β, IsInduced x ρ c α ∧ IsInduced x ρ⁻¹ c' β ∧ ∀ P ∈ T,
      P.coeff (P.ordDiff x) α * (X.partner P).coeff ((X.partner P).ordDiff x) β = 0 ↔ P ∉ orbit H b := by
  classical
  let ι := T.image (orbit H)
  choose b hb hι using fun i : ι => Finset.mem_image.1 i.2
  have hinj (i j) (γ : H) (e : γ • b i = b j) : i = j := Subtype.ext (by rw [← hι, ← hι, ← e, orbit_smul])
  obtain ⟨i⟩ : Nonempty ι := (hne.image _).to_subtype
  have hcard := Finset.card_erase_add_one (Finset.mem_univ i)
  rw [Finset.card_univ] at hcard
  obtain ⟨s, hs, hn⟩ := (Finset.univ.erase i).exists_subset_card_eq (n := Fintype.card ι / 2) (by omega)
  obtain ⟨α, hα, hαi, hαs⟩ := h.exists_separating hx hH b (fun i => (hT _ (hb i)).1) hinj
    (fun i => (hT _ (hb i)).2.1) (s := s) (by omega) (Finset.subset_erase.1 hs).2
  obtain ⟨β, hβ, hβi, hβs⟩ := h.inv.exists_separating hx hH (fun i => X.partner (b i))
    (fun i => by simpa [X.mem_branches, eq_comm] using (hT _ (hb i)).1)
    (fun i j γ e => hinj i j γ (by simpa [h.admissible.partner_smul] using congrArg X.partner e))
    (fun i => (hT _ (hb i)).2.2) (s := Finset.univ.erase i \ s) (i := i)
    (by rw [Finset.card_sdiff_of_subset hs]; omega) (by simp)
  refine ⟨b i, hb i, α, β, hα, hβ, fun P hP => ?_⟩
  obtain ⟨j, γ, rfl⟩ : ∃ j, ∃ γ : H, γ • b j = P :=
    ⟨_, orbit_eq_iff.1 (hι ⟨_, Finset.mem_image_of_mem _ hP⟩).symm⟩
  rw [mul_eq_zero, h.admissible.partner_smul, hα.smul_coeff_eq_zero_iff hx hH,
    hβ.smul_coeff_eq_zero_iff hx hH, ← orbit_eq_iff, orbit_smul, hι, hι, Subtype.val_inj]
  exact ⟨by rintro h rfl; exact h.elim hαi hβi,
    fun hj => (em (j ∈ s)).imp (hαs j) fun h => hβs j (by simp [hj, h])⟩

end IsAmple
end Induction
end MainClauses.AnabelianReciprocity.Forms.Prym
