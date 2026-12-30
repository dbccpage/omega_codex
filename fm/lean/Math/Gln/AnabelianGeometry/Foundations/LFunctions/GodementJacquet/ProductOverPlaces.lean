import Gln.AnabelianGeometry.Foundations.AutomorphicForms.WhittakerUnfolding.DoubleCosetFunction
noncomputable section
open Classical Pointwise
namespace PadicSections.G.FunctionFieldLanglands.Cv.GodementJacquetCoefficient
open DoubleCosetMass WhittakerUnfolding
variable {G : Type} [Group G] {Om : Type} [Field Om]

theorem fib {X Y : Type} (p : X → Y) (F : X → Om) (h : {x | F x ≠ 0}.Finite) : ∑ᶠ x, F x = ∑ᶠ b, ∑ᶠ (x) (_ : p x = b), F x := by
  have e : ∀ b, ∑ᶠ (x) (_ : p x = b), F x = ∑ x ∈ h.toFinset with p x = b, F x := fun b => by
    rw [finsum_eq_sum_of_support_subset (s := h.toFinset.filter (p · = b))]
    · exact Finset.sum_congr rfl fun x hx => by simp [(Finset.mem_filter.1 hx).2]
    · intro x hx
      by_cases hb : p x = b
      · simpa [hb] using hx
      · simp [hb] at hx
  simp only [e]
  rw [finsum_eq_sum_of_support_subset (s := h.toFinset) _ (by intro x hx; simpa using hx),
    finsum_eq_sum_of_support_subset (s := h.toFinset.image p), Finset.sum_fiberwise_of_maps_to (g := p) fun x hx => Finset.mem_image_of_mem p hx]
  intro b hb
  obtain ⟨x, hx, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero hb
  rw [Finset.mem_filter] at hx
  exact Finset.mem_coe.2 (Finset.mem_image.2 ⟨x, hx⟩)

def IsRightInvariantUnder₆ (J : Subgroup G) (F : G → Om) : Prop := ∀ g, ∀ h ∈ J, F (g * h) = F g
def CosetSum₅ (J : Subgroup G) (F : G → Om) : Om := ∑ᶠ c : G ⧸ J, F c.out
def IsRightInvariantFiniteSupport (J : Subgroup G) (F : G → Om) : Prop := IsRightInvariantUnder₆ J F ∧ {c : G ⧸ J | F c.out ≠ 0}.Finite

theorem tr_eq {X Y : Type} (e : X ≃ Y) (F : X → Om) (F' : Y → Om) (h : ∀ x, F' (e x) = F x) :
    ∑ᶠ x, F x = ∑ᶠ y, F' y ∧ ({x | F x ≠ 0}.Finite ↔ {y | F' y ≠ 0}.Finite) := by
  refine ⟨by rw [← finsum_comp_equiv e]; simp [h], ?_⟩
  have : {x | F x ≠ 0} = e ⁻¹' {y | F' y ≠ 0} := by ext x; simp [h]
  rw [this]
  exact ⟨fun a => a.of_preimage e.surjective, fun a => a.preimage e.injective.injOn⟩

theorem ms_bot_eq_sm_and_fs_bot_iff (J : Subgroup G) {F : G → Om} (hF : IsRightInvariantUnder₆ J F) : ms ⊥ J F = CosetSum₅ J F ∧ (HasFiniteDoubleCosetSupport ⊥ J F ↔ IsRightInvariantFiniteSupport J F) := by
  let e : DoubleCosetQuotient₃ ⊥ J ≃ G ⧸ J := Quot.congrRight fun a b => by
    rw [QuotientGroup.leftRel_apply]
    exact ⟨fun ⟨γ, hγ, h, hh, e⟩ => by rw [e, Subgroup.mem_bot.1 hγ]; simpa using hh, fun h => ⟨1, one_mem _, _, h, by group⟩⟩
  have u : ∀ g, Unique (DoubleCosetStabilizer ⊥ J g) := fun g => ⟨⟨⟨1, by simp⟩⟩, fun a => Subtype.ext (Subsingleton.elim _ _)⟩
  have := tr_eq e (fun c => F c.out) (fun c => F c.out) fun c => by
    have : e c = (c.out : G ⧸ J) := by
      conv_lhs => rw [← c.out_eq]
      rfl
    rw [this, out_mk J F hF]
  refine ⟨?_, fun h => ⟨hF, this.2.1 h.2.1⟩, fun h => ⟨fun g γ hγ h hh => ?_, this.2.2 h.2, fun g _ => by have := u g; infer_instance⟩⟩
  · refine Eq.trans ?_ this.1
    refine finsum_congr fun c => ?_
    have := u c.out
    simp
  · rw [Subgroup.mem_bot.1 hγ, one_mul, hF _ _ hh]

theorem Sm_comp_mul_left (J : Subgroup G) {F : G → Om} (hF : IsRightInvariantUnder₆ J F) (b : G) : CosetSum₅ J (fun y => F (b * y)) = CosetSum₅ J F ∧ (IsRightInvariantFiniteSupport J F → IsRightInvariantFiniteSupport J fun y => F (b * y)) := by
  have := tr_eq (MulAction.toPerm b : G ⧸ J ≃ _) (fun c => F (b * c.out)) (fun c => F c.out) fun c => by
    rw [← out_mk J F hF (b * c.out)]
    congr 2
    conv_lhs => rw [← c.out_eq]
    rfl
  exact ⟨this.1, fun h => ⟨fun g h hh => by simp only [← mul_assoc, hF _ _ hh], this.2.2 h.2⟩⟩

theorem IsRightInvariantFiniteSupport.mono {J : Subgroup G} {F F' : G → Om} (h : IsRightInvariantFiniteSupport J F) (h' : IsRightInvariantUnder₆ J F') (e : ∀ g, F' g ≠ 0 → F g ≠ 0) : IsRightInvariantFiniteSupport J F' :=
  ⟨h', h.2.subset fun _ hc => e _ hc⟩
theorem Sm_finset_sum {J : Subgroup G} {I : Type} (s : Finset I) {f : I → G → Om} (hf : ∀ i, IsRightInvariantFiniteSupport J (f i)) :
    IsRightInvariantFiniteSupport J (fun g => ∑ i ∈ s, f i g) ∧ CosetSum₅ J (fun g => ∑ i ∈ s, f i g) = ∑ i ∈ s, CosetSum₅ J (f i) := by
  refine ⟨⟨fun g h hh => Finset.sum_congr rfl fun i _ => (hf i).1 g h hh, (s.finite_toSet.biUnion fun i _ => (hf i).2).subset fun c hc => ?_⟩, ?_⟩
  · obtain ⟨i, hi, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero hc
    exact Set.mem_biUnion hi h
  · exact finsum_sum_comm s _ fun i _ => (hf i).2
theorem Sm_const_mul (J : Subgroup G) (c : Om) (F : G → Om) : CosetSum₅ J (fun g => c * F g) = c * CosetSum₅ J F := (mul_finsum _ _).symm
theorem Sm_eq_ix_mul_Sm [CharZero Om] (m0 : M0) (lv : MassLevelChange) {J' J : Subgroup G} (hJ : J' ≤ J) (h : J'.relIndex J ≠ 0) {f : G → Om} (h1 : IsRightInvariantUnder₆ J f) :
    (IsRightInvariantFiniteSupport J' f → IsRightInvariantFiniteSupport J f ∧ CosetSum₅ J' f = ix J' J * CosetSum₅ J f) ∧ (IsRightInvariantFiniteSupport J f → IsRightInvariantFiniteSupport J' f) := by
  have h2 : IsRightInvariantUnder₆ J' f := fun g h hh => h1 g h (hJ hh)
  rw [← (ms_bot_eq_sm_and_fs_bot_iff J h1).1, ← (ms_bot_eq_sm_and_fs_bot_iff J h1).2, ← (ms_bot_eq_sm_and_fs_bot_iff J' h2).1, ← (ms_bot_eq_sm_and_fs_bot_iff J' h2).2]
  exact ⟨fun hf => ms_eq_ix_mul_ms m0 lv hJ h hf h1, fun hf => ((lv G Om ⊥ J J' hJ h f).1 hf).1⟩

variable {I : Type} (J : I → Subgroup G)
abbrev XX := ∀ V, G ⧸ J V
variable {J}
def ou (x : XX J) : I → G := fun V => (x V).out
theorem Sm_pi_eq_finsum {F : (I → G) → Om} (hF : IsRightInvariantUnder₆ (Subgroup.pi Set.univ J) F) :
    CosetSum₅ (Subgroup.pi Set.univ J) F = ∑ᶠ x : XX J, F (ou x) ∧ (IsRightInvariantFiniteSupport (Subgroup.pi Set.univ J) F ↔ {x : XX J | F (ou x) ≠ 0}.Finite) := by
  let e : XX J ≃ (I → G) ⧸ Subgroup.pi Set.univ J := Equiv.ofBijective (fun x => ou x) ⟨fun x y h => funext fun V => by
      rw [← (x V).out_eq, ← (y V).out_eq]
      exact QuotientGroup.eq.2 (QuotientGroup.eq.1 h V trivial), fun c => ⟨fun V => c.out V, by
      conv_rhs => rw [← c.out_eq]
      exact QuotientGroup.eq.2 fun V _ => QuotientGroup.eq.1 (QuotientGroup.out_eq' _)⟩⟩
  have := tr_eq e (fun x => F (ou x)) (fun c => F c.out) fun x => out_mk _ F hF _
  exact ⟨this.1.symm, fun h => this.2.2 h.2, fun h => ⟨hF, this.2.1 h⟩⟩
theorem out_one {J : Subgroup G} {c : G ⧸ J} : c.out ∈ J ↔ c = (1 : G) := by
  conv_rhs => rw [← c.out_eq]
  exact ((QuotientGroup.eq (s := J)).trans (by simp)).symm
omit [Field Om] in
theorem IsRightInvariantUnder₆.eq {H : (I → G) → Om} (hH : IsRightInvariantUnder₆ (Subgroup.pi Set.univ J) H) {a b : I → G} (h : ∀ V, (a V)⁻¹ * b V ∈ J V) : H a = H b := by
  rw [← hH a (a⁻¹ * b) fun V _ => h V, mul_inv_cancel_left]

theorem core (L : I → G → Prop) (la : I → Om) {H : (I → G) → Om} (hH : IsRightInvariantUnder₆ (Subgroup.pi Set.univ J) H) (Z : Finset I)
    (h : ∀ V ∈ Z, {c : G ⧸ J V | L V c.out}.Finite ∧ ∀ g, ∑ᶠ (c : G ⧸ J V) (_ : L V c.out), H (g * Pi.mulSingle V c.out) = la V * H g) :
    {x : XX J | ∀ V, if V ∈ Z then L V (x V).out else x V = (1 : G)}.Finite ∧
      ∀ g, ∑ᶠ x ∈ {x : XX J | ∀ V, if V ∈ Z then L V (x V).out else x V = (1 : G)}, H (g * ou x) = (∏ V ∈ Z, la V) * H g := by
  induction Z using Finset.induction_on with
  | empty =>
    have : {x : XX J | ∀ V, if V ∈ (∅ : Finset I) then L V (x V).out else x V = (1 : G)} = {fun _ => ((1 : G) : G ⧸ _)} := by
      ext x; simp [funext_iff]
    rw [this]
    refine ⟨Set.finite_singleton _, fun g => ?_⟩
    rw [finsum_mem_singleton, Finset.prod_empty, one_mul]
    exact hH _ _ fun V _ => out_one.2 rfl
  | insert W Z hW ih =>
    obtain ⟨f1, s1⟩ := ih fun V hV => h V (Finset.mem_insert_of_mem hV)
    obtain ⟨f2, s2⟩ := h W (Finset.mem_insert_self _ _)
    have bij : Set.BijOn (fun p : (G ⧸ J W) × XX J => Function.update p.2 W p.1) (↑(f2.toFinset ×ˢ f1.toFinset))
        {x : XX J | ∀ V, if V ∈ insert W Z then L V (x V).out else x V = (1 : G)} := by
      refine ⟨fun p hp V => ?_, fun p hp q hq e => ?_, fun x hx => ⟨(x W, Function.update x W (1 : G)), ?_, by simp⟩⟩
      · simp only [Finset.coe_product, Set.Finite.coe_toFinset, Set.mem_prod, Set.mem_ofPred_eq] at hp
        by_cases e : V = W
        · subst e; simpa using hp.1
        · simpa [e] using hp.2 V
      · simp only [Finset.coe_product, Set.Finite.coe_toFinset, Set.mem_prod, Set.mem_ofPred_eq] at hp hq
        refine Prod.ext (by simpa using congrFun e W) (funext fun V => ?_)
        by_cases e' : V = W
        · subst e'
          have a := hp.2 V; have b := hq.2 V
          rw [if_neg hW] at a b; rw [a, b]
        · simpa [e'] using congrFun e V
      · simp only [Finset.coe_product, Set.Finite.coe_toFinset, Set.mem_prod, Set.mem_ofPred_eq]
        refine ⟨by simpa using hx W, fun V => ?_⟩
        by_cases e : V = W
        · subst e; simp [hW]
        · simpa [e] using hx V
    refine ⟨bij.image_eq ▸ (Finset.finite_toSet _).image _, fun g => ?_⟩
    rw [← finsum_mem_eq_of_bijOn (f := fun p : (G ⧸ J W) × XX J => H (g * Pi.mulSingle W p.1.out * ou p.2)) _ bij, finsum_mem_coe_finset,
      Finset.sum_product, Finset.prod_insert hW]
    · simp only [← finsum_mem_eq_finite_toFinset_sum, s1]
      rw [mul_comm (la W), mul_assoc, ← s2]; exact (mul_finsum_mem (s := {c : G ⧸ J W | L W c.out}) _ _).symm
    · intro p hp
      simp only [Finset.coe_product, Set.Finite.coe_toFinset, Set.mem_prod, Set.mem_ofPred_eq] at hp
      refine hH.eq fun V => ?_
      by_cases e : V = W
      · subst e
        have a := hp.2 V
        rw [if_neg hW] at a
        simpa [ou, mul_assoc] using out_one.2 a
      · simp [ou, e]
end PadicSections.G.FunctionFieldLanglands.Cv.GodementJacquetCoefficient
