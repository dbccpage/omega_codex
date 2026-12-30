import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.MatrixGroups
section
open Set Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocalHarmonicAnalysis.FourierJacobiUniqueness
open SymplecticTransfer
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
def IsCompactOpenSubgroup₂ (J : Subgroup G) : Prop := IsOpen (J : Set G) ∧ IsCompact (J : Set G)
theorem IsCompactOpenSubgroup₂.inf {J K : Subgroup G} (a : IsCompactOpenSubgroup₂ J) (b : IsCompactOpenSubgroup₂ K) : IsCompactOpenSubgroup₂ (J ⊓ K) :=
  ⟨a.1.inter b.1, a.2.inter_right (K.isClosed_of_isOpen b.1)⟩
def cj (g : G) (J : Subgroup G) : Subgroup G := J.map (MulAut.conj g).toMonoidHom
theorem mem_cj_iff₂ {g x : G} {J : Subgroup G} : x ∈ cj g J ↔ g⁻¹ * x * g ∈ J :=
  ⟨by rintro ⟨y, h, rfl⟩; simpa [mul_assoc] using h, fun h => ⟨_, h, by simp [mul_assoc]⟩⟩
theorem IsCompactOpenSubgroup₂.cj {J : Subgroup G} (a : IsCompactOpenSubgroup₂ J) (g : G) : IsCompactOpenSubgroup₂ (cj g J) :=
  ⟨by rw [show (FourierJacobiUniqueness.cj g J : Set G) = (fun x => g⁻¹ * x * g) ⁻¹' J from Set.ext fun _ => mem_cj_iff₂]
      exact a.1.preimage (by fun_prop), a.2.image (f := fun x => g * x * g⁻¹) (by fun_prop)⟩
def R (H D J : Subgroup G) : ℝ := ((D ⊓ H).relIndex (J ⊓ H) : ℕ)
theorem IsCompactOpenSubgroup₂.idx {D J : Subgroup G} (a : IsCompactOpenSubgroup₂ D) (b : IsCompactOpenSubgroup₂ J) : D.relIndex J ≠ 0 := by
  have : CompactSpace J := isCompact_iff_compactSpace.1 b.2
  have := (D.subgroupOf J).quotient_finite_of_isOpen (a.1.preimage continuous_subtype_val)
  exact Subgroup.index_ne_zero_of_finite
theorem R_pos (H) {D J : Subgroup G} (a : IsCompactOpenSubgroup₂ D) (b : IsCompactOpenSubgroup₂ J) : 0 < R H D J :=
  Nat.cast_pos.2 (Nat.pos_of_ne_zero (Subgroup.relIndex_inter_ne_zero (a.idx b) H))
theorem R_mul (H) {A B C : Subgroup G} (a : A ≤ B) (b : B ≤ C) : R H A B * R H B C = R H A C := by
  rw [R, R, R, ← Nat.cast_mul, Subgroup.relIndex_mul_relIndex _ _ _ (inf_le_inf_right H a) (inf_le_inf_right H b)]
theorem R_cj_cj {H : Subgroup G} {g} (hg : g ∈ H) (A B : Subgroup G) : R H (cj g A) (cj g B) = R H A B := by
  have e : ∀ A : Subgroup G, cj g A ⊓ H = cj g (A ⊓ H) := fun A => Subgroup.ext fun x => by
    simp [mem_cj_iff₂, H.mul_mem_cancel_left (H.inv_mem hg), H.mul_mem_cancel_right hg]
  rw [R, R, e, e, cj, cj, Subgroup.relIndex_map_map_of_injective _ _ (MulAut.conj g).injective]
def Q (H J K : Subgroup G) : ℝ := R H (J ⊓ K) J / R H (J ⊓ K) K
theorem Q_eq (H) {D J K : Subgroup G} (d : IsCompactOpenSubgroup₂ D) (a : IsCompactOpenSubgroup₂ J) (b : IsCompactOpenSubgroup₂ K) (l : D ≤ J) (l' : D ≤ K) :
    Q H J K = R H D J / R H D K := by
  rw [← R_mul H (le_inf l l') inf_le_left, ← R_mul H (le_inf l l') inf_le_right, Q,
    mul_div_mul_left _ _ (R_pos H d (a.inf b)).ne']
theorem Q_pos (H) {J K : Subgroup G} (a : IsCompactOpenSubgroup₂ J) (b : IsCompactOpenSubgroup₂ K) : 0 < Q H J K :=
  div_pos (R_pos H (a.inf b) a) (R_pos H (a.inf b) b)
theorem Q_mul (H) {A B C : Subgroup G} (a : IsCompactOpenSubgroup₂ A) (b : IsCompactOpenSubgroup₂ B) (c : IsCompactOpenSubgroup₂ C) : Q H A B * Q H B C = Q H A C := by
  have d := (a.inf b).inf c
  have l1 : A ⊓ B ⊓ C ≤ A := inf_le_left.trans inf_le_left
  have l2 : A ⊓ B ⊓ C ≤ B := inf_le_left.trans inf_le_right
  rw [Q_eq H d a b l1 l2, Q_eq H d b c l2 inf_le_right, Q_eq H d a c l1 inf_le_right,
    div_mul_div_cancel₀ (R_pos H d b).ne']
theorem Q_cj_cj {H : Subgroup G} {g} (hg : g ∈ H) (A B : Subgroup G) : Q H (cj g A) (cj g B) = Q H A B := by
  rw [Q, Q, ← R_cj_cj hg (A ⊓ B), ← R_cj_cj hg (A ⊓ B),
    show cj g A ⊓ cj g B = cj g (A ⊓ B) from Subgroup.ext fun x => by simp [mem_cj_iff₂]]
theorem Q_le (H) {A B : Subgroup G} (a : IsCompactOpenSubgroup₂ A) (b : IsCompactOpenSubgroup₂ B) (l : A ≤ B) : Q H B A = R H A B := by
  rw [Q_eq H a b a l le_rfl, show R H A A = 1 by simp [R], div_one]
theorem Q_self (H) {A : Subgroup G} (a : IsCompactOpenSubgroup₂ A) : Q H A A = 1 := div_self (R_pos H (a.inf a) a).ne'
theorem Q_cj' {H : Subgroup G} {g} (hg : g ∈ H) {J K : Subgroup G} (a : IsCompactOpenSubgroup₂ J) (b : IsCompactOpenSubgroup₂ K) :
    Q H (cj g J) K = Q H (cj g K) K * Q H J K := by
  rw [← Q_mul H (a.cj g) (b.cj g) b, Q_cj_cj hg, mul_comm]
open Classical in
theorem sum_cos {H D J : Subgroup G} (l : D ≤ J) (h : D.relIndex J ≠ 0) (hH : H ≤ J) :
    ∃ s : Finset (G ⧸ D), (∀ q, q ∈ s ↔ q.out ∈ J) ∧ s.card = D.relIndex J ∧
      (s.filter fun q => ∃ p ∈ H, q = (p : G ⧸ D)).card = D.relIndex H := by
  have k : ∀ K : Subgroup G, D.relIndex K = (MulAction.orbit K ((1 : G) : G ⧸ D)).ncard := fun K => by
    rw [← MulAction.index_stabilizer, Subgroup.relIndex]; congr 1; ext x
    rw [MulAction.mem_stabilizer_iff, Subgroup.mem_subgroupOf, show x • ((1 : G) : G ⧸ D) = (x.1 * 1 : G) from rfl,
      eq_comm, QuotientGroup.eq]; simp
  have o : ∀ (K : Subgroup G) q, q ∈ MulAction.orbit K ((1 : G) : G ⧸ D) ↔ ∃ p ∈ K, q = (p : G ⧸ D) := fun K q =>
    ⟨by rintro ⟨p, rfl⟩; exact ⟨p, p.2, show ((p.1 * 1 : G) : G ⧸ D) = _ by simp⟩,
      by rintro ⟨p, a, rfl⟩; exact ⟨⟨p, a⟩, show ((p * 1 : G) : G ⧸ D) = _ by simp⟩⟩
  have f := Set.finite_of_ncard_ne_zero (k J ▸ h)
  refine ⟨f.toFinset, fun q => ?_, by rw [k, Set.ncard_eq_toFinset_card _ f], ?_⟩
  · rw [f.mem_toFinset, o]
    refine ⟨?_, fun a => ⟨_, a, q.out_eq.symm⟩⟩
    rintro ⟨p, a, rfl⟩
    obtain ⟨d, e⟩ := QuotientGroup.mk_out_eq_mul D p
    exact e ▸ J.mul_mem a (l d.2)
  · rw [k, ← Set.ncard_coe_finset]; congr 1; ext q
    simp only [Finset.coe_filter, f.mem_toFinset, o, mem_ofPred_eq]
    exact ⟨fun a => a.2, fun ⟨p, a, b⟩ => ⟨⟨p, hH a, b⟩, p, a, b⟩⟩
variable (G) in
def SmallCompactOpenFilter : Filter (Subgroup G) := comap (↑) (𝓝 (1 : G)).smallSets ⊓ 𝓟 {J | IsCompactOpenSubgroup₂ J}
theorem ev_co : ∀ᶠ J in SmallCompactOpenFilter G, IsCompactOpenSubgroup₂ J := mem_inf_of_right (mem_principal_self _)
theorem ev_in {p : G → Prop} (h : ∀ᶠ g in 𝓝 (1 : G), p g) : ∀ᶠ J in SmallCompactOpenFilter G, ∀ j ∈ J, p j :=
  mem_inf_of_left (preimage_mem_comap (eventually_smallSets_forall.2 h))
def HasCompactOpenSubgroupBasis₂ (G : Type) [Group G] [TopologicalSpace G] : Prop :=
  ∀ s ∈ 𝓝 (1 : G), ∃ J : Subgroup G, IsOpen (J : Set G) ∧ IsCompact (J : Set G) ∧ (J : Set G) ⊆ s
theorem HasCompactOpenSubgroupBasis₂.ne (h : HasCompactOpenSubgroupBasis₂ G) : (SmallCompactOpenFilter G).NeBot := by
  rw [SmallCompactOpenFilter, inf_principal_neBot_iff]
  rintro U ⟨t, ht, e⟩
  obtain ⟨s, a, b⟩ := eventually_smallSets.1 ht
  obtain ⟨J, c, d, f⟩ := h s a
  exact ⟨J, e (b _ f), c, d⟩
end LocalHarmonicAnalysis.FourierJacobiUniqueness
end
end
section
open Set Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocalHarmonicAnalysis.FourierJacobiUniqueness
open SymplecticTransfer
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable {P : Subgroup G} {Y I : Type} [AddCommGroup Y] [Module ℂ Y] [AddCommGroup I] [Module ℂ I]
def IsStandardSection (E : Representation ℂ P Y) (J : Subgroup G) (y : Y) (f : G → Y) : Prop :=
  (∀ p : P, ∀ j ∈ J, f (p * j) = E p y) ∧ ∀ g, (¬ ∃ p : P, (p : G)⁻¹ * g ∈ J) → f g = 0
def IsFixedByInter (E : Representation ℂ P Y) (J : Subgroup G) (y : Y) : Prop := ∀ p : P, p.1 ∈ J → E p y = y
structure IsCompactInduction (E : Representation ℂ P Y) (ρ : Representation ℂ G I) (ι : I →ₗ[ℂ] G → Y) : Prop where
  sml : HasCompactOpenSubgroupBasis₂ G
  smE : ∀ y, ∀ᶠ g in 𝓝 (1 : G), ∀ h : g ∈ P, E ⟨g, h⟩ y = y
  inj : Function.Injective ι
  eqv : ∀ g f x, ι (ρ g f) x = ι f (x * g)
  sm : ∀ f, ∀ᶠ g in 𝓝 (1 : G), ρ g f = f
  lev : ∀ f (p : P) g, ι f (p * g) = E p (ι f g)
  cs : ∀ f, ∃ C, IsCompact C ∧ ∀ g, ι f g ≠ 0 → ∃ p : P, (p : G)⁻¹ * g ∈ C
  ex : ∀ J y, IsCompactOpenSubgroup₂ J → IsFixedByInter E J y → ∃ f, IsStandardSection E J y (ι f)
variable {E : Representation ℂ P Y} {ρ : Representation ℂ G I} {ι : I →ₗ[ℂ] G → Y}
theorem IsStandardSection.uniq {J y} {f f' : G → Y} (a : IsStandardSection E J y f) (b : IsStandardSection E J y f') : f = f' := funext fun g => by
  by_cases h : ∃ p : P, (p : G)⁻¹ * g ∈ J
  · obtain ⟨p, h⟩ := h
    simpa using (a.1 p _ h).trans (b.1 p _ h).symm
  · rw [a.2 g h, b.2 g h]
theorem IsStandardSection.cj {J y} {f : G → Y} (a : IsStandardSection E J y f) (q : P) : IsStandardSection E (cj q J) (E q y) fun x => f (x * q) :=
  ⟨fun p j h => by simpa [mul_assoc] using a.1 (p * q) _ (mem_cj_iff₂.1 h),
    fun g h => a.2 _ fun ⟨p, e⟩ => h ⟨p * q⁻¹, mem_cj_iff₂.2 (by simpa [mul_assoc] using e)⟩⟩
def Inv (ρ : Representation ℂ G I) (J : Subgroup G) (l : I →ₗ[ℂ] ℂ) : Prop := ∀ j ∈ J, ∀ f, l (ρ j f) = l f
def IsSmoothFunctional (ρ : Representation ℂ G I) (l : I →ₗ[ℂ] ℂ) : Prop := ∀ᶠ g in 𝓝 (1 : G), ∀ f, l (ρ g f) = l f
theorem IsCompactInduction.cnt (C : IsCompactInduction E ρ ι) {D J y f f' l} (d : IsCompactOpenSubgroup₂ D) (a : IsCompactOpenSubgroup₂ J) (le : D ≤ J) (x : IsFixedByInter E J y)
    (h : IsStandardSection E J y (ι f)) (h' : IsStandardSection E D y (ι f')) (i : Inv ρ J l) :
    (R ⊤ D J : ℂ) * l f' = R P D J * l f := by
  classical
  obtain ⟨s, s1, s2, s3⟩ := sum_cos (H := J ⊓ P) le (d.idx a) inf_le_left
  have r : ∀ g, ∀ j ∈ D, ι f' (g * j) = ι f' g := fun g j hj => by
    by_cases c : ∃ p : P, (p : G)⁻¹ * g ∈ D
    · obtain ⟨p, c⟩ := c
      simpa [mul_assoc] using (h'.1 p _ (D.mul_mem c hj)).trans (h'.1 p _ c).symm
    · rw [h'.2 g c, h'.2 _ fun ⟨p, e⟩ => c ⟨p, by simpa [mul_assoc] using D.mul_mem e (D.inv_mem hj)⟩]
  have e : ∑ q ∈ s, ρ q.out f' = (R P D J : ℂ) • f := C.inj (funext fun g => by
    simp only [map_sum, Finset.sum_apply, C.eqv, map_smul, Pi.smul_apply]
    by_cases c : ∃ p : P, (p : G)⁻¹ * g ∈ J
    · obtain ⟨p, c⟩ := c
      obtain ⟨k, hk, rfl⟩ : ∃ k ∈ J, g = p * k := ⟨_, c, by simp⟩
      simp only [mul_assoc, C.lev f', h.1 p k hk]
      rw [← map_sum, ← map_smul, Finset.sum_bijective (t := s) (g := fun q => ι f' q.out) (k • ·)
        (MulAction.bijective k) (fun q => ?_) fun q _ => ?_]
      · rw [Finset.sum_congr rfl (g := fun q => if ∃ p ∈ J ⊓ P, q = (p : G ⧸ D) then y else 0) fun q hq => ?_,
          ← Finset.sum_filter, Finset.sum_const, s3, R, ← Subgroup.inf_relIndex_right D, inf_comm J,
          ← inf_assoc, inf_eq_left.2 (inf_le_left.trans le)]
        · simp [Nat.cast_smul_eq_nsmul]
        split_ifs with z
        · obtain ⟨p, hp, rfl⟩ := z
          obtain ⟨d, e⟩ := QuotientGroup.mk_out_eq_mul D p
          exact e ▸ (h'.1 ⟨p, hp.2⟩ _ d.2).trans (x _ hp.1)
        · refine h'.2 _ fun ⟨p, e⟩ => z ⟨p, ⟨?_, p.2⟩, ?_⟩
          · simpa using J.mul_mem ((s1 q).1 hq) (J.inv_mem (le e))
          · rw [← q.out_eq, eq_comm, QuotientGroup.eq]; exact e
      · obtain ⟨d, e⟩ := QuotientGroup.mk_out_eq_mul D (k * q.out)
        rw [s1, s1, ← q.out_eq, MulAction.Quotient.smul_mk, smul_eq_mul, e, q.out_eq,
          J.mul_mem_cancel_right (le d.2), J.mul_mem_cancel_left hk]
      · obtain ⟨d, e⟩ := QuotientGroup.mk_out_eq_mul D (k * q.out)
        conv_rhs => rw [← q.out_eq, MulAction.Quotient.smul_mk, smul_eq_mul, e, r _ _ d.2]
    · rw [h.2 g c, smul_zero]
      exact Finset.sum_eq_zero fun q hq => h'.2 _ fun ⟨p, e⟩ => c ⟨p, by
        simpa [mul_assoc] using J.mul_mem (le e) (J.inv_mem ((s1 q).1 hq))⟩)
  have := congrArg l e
  rw [map_sum, Finset.sum_congr rfl fun q hq => i _ ((s1 q).1 hq) f', Finset.sum_const, s2] at this
  simpa [R] using this
theorem IsSmoothFunctional.comp {l : I →ₗ[ℂ] ℂ} (h : IsSmoothFunctional ρ l) (g : G) : IsSmoothFunctional ρ (l ∘ₗ ρ g) :=
  (((show Continuous fun x => g * x * g⁻¹ by fun_prop).tendsto' 1 1 (by simp)).eventually h).mono fun x e f => by
    simpa [← Module.End.mul_apply, ← map_mul] using e (ρ g f)
theorem isSmoothFunctional_of_eigen (hs : ∀ f, ∀ᶠ g in 𝓝 (1 : G), ρ g f = f) {l : I →ₗ[ℂ] ℂ}
    (h : ∀ᶠ g in 𝓝 (1 : G), ∃ c, ∀ f, l (ρ g f) = c * l f) : IsSmoothFunctional ρ l := by
  by_cases z : ∀ f, l f = 0
  · exact .of_forall fun g f => by rw [z, z]
  push Not at z
  obtain ⟨f0, z⟩ := z
  filter_upwards [h, hs f0] with g ⟨c, a⟩ b f
  rw [a, (mul_eq_right₀ z).1 (by rw [← a, b] : c * l f0 = l f0), one_mul]
def dP (P : Subgroup G) {K : Subgroup G} (k : IsCompactOpenSubgroup₂ K) : P →* ℝ where
  toFun := fun p => Q P (cj p.1 K) K / Q ⊤ (cj p.1 K) K
  map_one' := by
    rw [show cj ((1 : P) : G) K = K from Subgroup.ext fun x => by simp [mem_cj_iff₂], Q_self _ k, Q_self _ k, div_one]
  map_mul' := fun p q => by
    rw [Subgroup.coe_mul, show cj (p.1 * q.1) K = cj p.1 (cj q.1 K) from Subgroup.ext fun x => by
      simp [mem_cj_iff₂, mul_assoc], Q_cj' p.2 (k.cj _) k, Q_cj' (Subgroup.mem_top p.1) (k.cj _) k, mul_div_mul_comm]
theorem dP_pos {K : Subgroup G} (k : IsCompactOpenSubgroup₂ K) (p : P) : 0 < dP P k p :=
  div_pos (Q_pos _ (k.cj _) k) (Q_pos _ (k.cj _) k)
theorem dP_K {K : Subgroup G} (k : IsCompactOpenSubgroup₂ K) (p : P) (h : p.1 ∈ K) : dP P k p = 1 := by
  show Q P (cj p.1 K) K / Q ⊤ (cj p.1 K) K = 1
  rw [show cj p.1 K = K from Subgroup.ext fun x => by
    simp [mem_cj_iff₂, K.mul_mem_cancel_left (K.inv_mem h), K.mul_mem_cancel_right h], Q_self _ k, Q_self _ k, div_one]
theorem IsCompactInduction.frob (C : IsCompactInduction E ρ ι) {K : Subgroup G} (k : IsCompactOpenSubgroup₂ K) : ∃ (ev : (I →ₗ[ℂ] ℂ) →ₗ[ℂ] Y →ₗ[ℂ] ℂ),
    (∀ l l' (p : P), IsSmoothFunctional ρ l → (∀ f, l' (ρ p f) = l f) → ∀ y, ev l' (E p y) = dP P k p * ev l y) ∧
    (∀ l, IsSmoothFunctional ρ l → (∀ g, ev (l ∘ₗ ρ g) = 0) → l = 0) ∧
    ∀ l l' y (a : ℂ), IsSmoothFunctional ρ l → IsSmoothFunctional ρ l' → (∀ᶠ J in SmallCompactOpenFilter G, ∀ f, IsStandardSection E J y (ι f) → l' f = a * l f) →
      ev l' y = a * ev l y := by
  have ne := C.sml.ne
  let c : Subgroup G → ℂ := fun J => (Q ⊤ J K / Q P J K : ℝ)
  have c0 : ∀ J, IsCompactOpenSubgroup₂ J → c J ≠ 0 := fun J a => Complex.ofReal_ne_zero.2 (div_pos (Q_pos _ a k) (Q_pos _ a k)).ne'
  let Ok : (I →ₗ[ℂ] ℂ) → Y → Subgroup G → Prop := fun l y J => IsCompactOpenSubgroup₂ J ∧ IsFixedByInter E J y ∧ Inv ρ J l
  have ok : ∀ l y, IsSmoothFunctional ρ l → ∀ᶠ J in SmallCompactOpenFilter G, Ok l y J := fun l y h =>
    ev_co.and (((ev_in (C.smE y)).mono fun J e p h => e _ h p.2).and (ev_in h))
  have ex : ∀ l y, IsSmoothFunctional ρ l → ∃ t, ∀ J f, Ok l y J → IsStandardSection E J y (ι f) → l f = c J * t := fun l y h => by
    have dn : ∀ D J f f', IsCompactOpenSubgroup₂ D → D ≤ J → Ok l y J → IsStandardSection E J y (ι f) → IsStandardSection E D y (ι f') →
        l f / c J = l f' / c D := fun D J f f' d le a s s' => by
      have := C.cnt d a.1 le a.2.1 s s' a.2.2
      have r1 := Complex.ofReal_ne_zero.2 (R_pos P d a.1).ne'
      have r2 := Complex.ofReal_ne_zero.2 (R_pos ⊤ d a.1).ne'
      have e : c J = c D * (R ⊤ D J / R P D J) := by
        simp only [c, ← Q_mul _ a.1 d k, Q_le _ d a.1 le]; push_cast; ring
      have := c0 D d
      rw [e]; field_simp; linear_combination -‹_ * l f' = _›
    obtain ⟨J, a⟩ := (ok l y h).exists
    obtain ⟨f, s⟩ := C.ex J y a.1 a.2.1
    refine ⟨l f / c J, fun J' f' a' s' => ?_⟩
    obtain ⟨g, t⟩ := C.ex _ y (a.1.inf a'.1) fun p h => a.2.1 p h.1
    rw [dn _ J f g (a.1.inf a'.1) inf_le_left a s t, ← dn _ J' f' g (a.1.inf a'.1) inf_le_right a' s' t,
      mul_div_cancel₀ _ (c0 _ a'.1)]
  choose! e he using ex
  let S : Submodule ℂ (I →ₗ[ℂ] ℂ) :=
    { carrier := {l | IsSmoothFunctional ρ l}
      zero_mem' := Eventually.of_forall fun _ _ => rfl
      add_mem' := fun a b => (Eventually.and a b).mono fun g h f => by simp [h.1, h.2]
      smul_mem' := fun t l a => Eventually.mono a fun g h f => by simp [h] }
  have a1 : ∀ (l l' : S) y, e (l + l') y = e l y + e l' y := fun l l' y => by
    obtain ⟨J, a, b, d⟩ := ((ok _ y l.2).and ((ok _ y l'.2).and (ok _ y (l + l').2))).exists
    obtain ⟨f, s⟩ := C.ex J y a.1 a.2.1
    refine mul_left_cancel₀ (c0 J a.1) ?_
    rw [mul_add, ← he _ y l.2 J f a s, ← he _ y l'.2 J f b s]; exact (he _ y (l + l').2 J f d s).symm
  have a2 : ∀ (t : ℂ) (l : S) y, e (t • l) y = t • e l y := fun t l y => by
    obtain ⟨J, a, d⟩ := ((ok _ y l.2).and (ok _ y (t • l).2)).exists
    obtain ⟨f, s⟩ := C.ex J y a.1 a.2.1
    refine mul_left_cancel₀ (c0 J a.1) ?_
    rw [smul_eq_mul, mul_left_comm, ← he _ y l.2 J f a s]; exact (he _ y (t • l).2 J f d s).symm
  have a3 : ∀ (l : S) y y', e l (y + y') = e l y + e l y' := fun l y y' => by
    obtain ⟨J, a, b, d⟩ := ((ok _ y l.2).and ((ok _ y' l.2).and (ok _ (y + y') l.2))).exists
    obtain ⟨f, s⟩ := C.ex J y a.1 a.2.1
    obtain ⟨f', s'⟩ := C.ex J y' a.1 b.2.1
    refine mul_left_cancel₀ (c0 J a.1) ?_
    rw [mul_add, ← he _ y l.2 J f a s, ← he _ y' l.2 J f' b s', ← map_add]
    exact (he _ _ l.2 J _ d ⟨fun p j h => by simp [s.1 p j h, s'.1 p j h], fun g h => by simp [s.2 g h, s'.2 g h]⟩).symm
  have a4 : ∀ (t : ℂ) (l : S) y, e l (t • y) = t • e l y := fun t l y => by
    obtain ⟨J, a, d⟩ := ((ok _ y l.2).and (ok _ (t • y) l.2)).exists
    obtain ⟨f, s⟩ := C.ex J y a.1 a.2.1
    refine mul_left_cancel₀ (c0 J a.1) ?_
    rw [smul_eq_mul, mul_left_comm, ← he _ y l.2 J f a s, ← smul_eq_mul t, ← map_smul]
    exact (he _ _ l.2 J _ d ⟨fun p j h => by simp [s.1 p j h], fun g h => by simp [s.2 g h]⟩).symm
  obtain ⟨ev, hev⟩ := LinearMap.exists_extend (LinearMap.mk₂ ℂ (fun (l : S) y => e l y) a1 a2 a3 a4)
  have v : ∀ l y, IsSmoothFunctional ρ l → ev l y = e l y := fun l y h => LinearMap.congr_fun (LinearMap.congr_fun hev ⟨l, h⟩) y
  have cd : ∀ (p : P) J, IsCompactOpenSubgroup₂ J → c J = c (cj p.1 J) * dP P k p := fun p J a => by
    have := Q_pos P (k.cj p.1) k; have := Q_pos ⊤ (k.cj p.1) k; have := Q_pos P a k
    simp only [c, dP, Q_cj' p.2 a k, Q_cj' (Subgroup.mem_top p.1) a k, MonoidHom.coe_mk, OneHom.coe_mk,
      ← Complex.ofReal_mul]
    congr 1; field_simp
  have tr : ∀ {l : I →ₗ[ℂ] ℂ} {J} (g : G), Inv ρ J l → Inv ρ (cj g J) (l ∘ₗ ρ g⁻¹) := fun {l J} g i j h f => by
    simpa [← Module.End.mul_apply, ← map_mul] using i _ (mem_cj_iff₂.1 h) (ρ g⁻¹ f)
  refine ⟨ev, fun l l' p h h' y => ?_, fun l h h0 => LinearMap.ext fun f => ?_, fun l l' y a h h' H => ?_⟩
  · obtain rfl : l' = l ∘ₗ ρ p.1⁻¹ := LinearMap.ext fun f => by
      simp [← h', ← Module.End.mul_apply, ← map_mul]
    obtain ⟨J, a⟩ := (ok _ y h).exists
    obtain ⟨f, s⟩ := C.ex J y a.1 a.2.1
    have := he _ (E p y) (h.comp _) (cj p.1 J) (ρ p f) ⟨a.1.cj _, fun q hq => by
      simpa using congrArg (E p) (a.2.1 (p⁻¹ * q * p) (mem_cj_iff₂.1 hq)), tr _ a.2.2⟩ (by
      simpa only [← C.eqv] using s.cj p)
    rw [h', he _ y h J f a s, cd p J a.1, mul_assoc] at this
    rw [v _ _ h, v _ _ (h.comp _)]
    exact (mul_left_cancel₀ (c0 _ (a.1.cj _)) this).symm
  · obtain ⟨J, a, b, d⟩ := (ev_co.and ((ev_in h).and (ev_in (C.sm f)))).exists
    obtain ⟨B, B1, B2⟩ := C.cs f
    obtain ⟨s, hs⟩ := B1.elim_finite_subcover (fun g : G => {x | g⁻¹ * x ∈ J})
      (fun g => a.1.preimage (by fun_prop)) fun x _ => mem_iUnion.2 ⟨x, by simp⟩
    have B3 : ∀ g, ι f g ≠ 0 → ∃ x ∈ s, ∃ p : P, x⁻¹ * ((p : G)⁻¹ * g) ∈ J := fun g hg =>
      let ⟨p, e⟩ := B2 g hg; let ⟨x, u, w⟩ := mem_iUnion₂.1 (hs e); ⟨x, u, p, w⟩
    clear hs B2
    classical
    induction s using Finset.induction_on generalizing f with
    | empty => rw [C.inj (funext fun g => by_contra fun z => by simpa using B3 g (by simpa using z) : ι f = ι 0)]; simp
    | insert x s _ ih =>
      have r : ∀ g, ∀ j ∈ J, ι f (g * j) = ι f g := fun g j hj => by rw [← C.eqv, d j hj]
      have fx : IsFixedByInter E (cj x J) (ι f x) := fun p hp => by
        rw [← C.lev, ← r x _ (mem_cj_iff₂.1 hp)]; simp [mul_assoc]
      obtain ⟨F, t⟩ := C.ex _ _ (a.cj x) fx
      have z := he (l ∘ₗ ρ x⁻¹) _ (h.comp _) _ F ⟨a.cj x, fx, tr x b⟩ t
      rw [← v _ _ (h.comp _), h0, LinearMap.zero_apply, mul_zero, LinearMap.comp_apply] at z
      have u1 : ∀ (p : P) g, x⁻¹ * ((p : G)⁻¹ * g) ∈ J → ι (ρ x⁻¹ F) g = ι f g := fun p g hg => by
        have := t.1 p ((p : G)⁻¹ * g * x⁻¹) (mem_cj_iff₂.2 (by simpa [mul_assoc] using hg))
        rw [← C.lev, ← r _ _ hg] at this
        simpa [mul_assoc, C.eqv] using this
      have u2 : ∀ g, (¬ ∃ p : P, x⁻¹ * ((p : G)⁻¹ * g) ∈ J) → ι (ρ x⁻¹ F) g = 0 := fun g hg => by
        rw [C.eqv]; exact t.2 _ fun ⟨p, e⟩ => hg ⟨p, by simpa [mul_assoc] using mem_cj_iff₂.1 e⟩
      have := ih (f - ρ x⁻¹ F) (fun j hj => C.inj (funext fun g => ?_)) fun g hg => ?_
      · simpa [z] using this
      · rw [C.eqv]; simp only [map_sub, Pi.sub_apply, r g j hj]
        by_cases y : ∃ p : P, x⁻¹ * ((p : G)⁻¹ * g) ∈ J
        · obtain ⟨p, y⟩ := y
          rw [u1 p g y, u1 p _ (by simpa [mul_assoc] using J.mul_mem y hj), r g j hj]
        · rw [u2 g y, u2 _ fun ⟨p, e⟩ => y ⟨p, by simpa [mul_assoc] using J.mul_mem e (J.inv_mem hj)⟩]
      · rw [map_sub, Pi.sub_apply] at hg
        by_cases y : ∃ p : P, x⁻¹ * ((p : G)⁻¹ * g) ∈ J
        · obtain ⟨p, y⟩ := y
          exact (hg (by rw [u1 p g y, sub_self])).elim
        · rw [u2 g y, sub_zero] at hg
          obtain ⟨w, w1, w2⟩ := B3 g hg
          exact ⟨w, (Finset.mem_insert.1 w1).resolve_left fun e => y (e ▸ w2), w2⟩
  · obtain ⟨J, a1, b, d⟩ := ((ok _ y h).and ((ok _ y h').and H)).exists
    obtain ⟨f, s⟩ := C.ex J y a1.1 a1.2.1
    refine mul_left_cancel₀ (c0 J b.1) ?_
    rw [v _ _ h, v _ _ h', mul_left_comm, ← he _ y h J f a1 s, ← he _ y h' J f b s, d f s]
theorem exists_isStandardSection {J : Subgroup G} {y} (h : IsFixedByInter E J y) : ∃ f, IsStandardSection E J y f ∧ (∀ (p : P) g, f (p * g) = E p (f g)) ∧
    ∀ g, ∀ j ∈ J, f (g * j) = f g := by
  classical
  let f : G → Y := fun g => if h : ∃ p : P, (p : G)⁻¹ * g ∈ J then E h.choose y else 0
  have k1 : ∀ (p : P) g, (p : G)⁻¹ * g ∈ J → f g = E p y := fun p g hg => by
    have h' : ∃ p : P, (p : G)⁻¹ * g ∈ J := ⟨p, hg⟩
    have := h (p⁻¹ * h'.choose) (by simpa [mul_assoc] using J.mul_mem hg (J.inv_mem h'.choose_spec))
    simp only [f, dif_pos h']
    conv_rhs => rw [← this, ← Module.End.mul_apply, ← map_mul, mul_inv_cancel_left]
  have k0 : ∀ g, (¬ ∃ p : P, (p : G)⁻¹ * g ∈ J) → f g = 0 := fun g h => dif_neg h
  refine ⟨f, ⟨fun p j hj => k1 p _ (by simpa using hj), k0⟩, fun p g => ?_, fun g j hj => ?_⟩
  · by_cases h : ∃ p : P, (p : G)⁻¹ * g ∈ J
    · obtain ⟨b, h⟩ := h
      rw [k1 b g h, ← Module.End.mul_apply, ← map_mul]
      exact k1 _ _ (by simpa [mul_assoc] using h)
    · rw [k0 g h, map_zero]
      exact k0 _ fun ⟨b, h'⟩ => h ⟨p⁻¹ * b, by simpa [mul_assoc] using h'⟩
  · by_cases h : ∃ p : P, (p : G)⁻¹ * g ∈ J
    · obtain ⟨a, h⟩ := h
      rw [k1 a g h]; exact k1 a _ (by rw [← mul_assoc]; exact J.mul_mem h hj)
    · rw [k0 g h]
      exact k0 _ fun ⟨a, h'⟩ => h ⟨a, by simpa [mul_assoc] using J.mul_mem h' (J.inv_mem hj)⟩
end LocalHarmonicAnalysis.FourierJacobiUniqueness
end
end
