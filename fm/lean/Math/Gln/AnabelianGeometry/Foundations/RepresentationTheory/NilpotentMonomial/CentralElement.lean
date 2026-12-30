import Gln.AnabelianGeometry.Foundations.Statements.ProductFormula.Imprimitivity
noncomputable section
open Classical Polynomial Kronecker
namespace PadicSections.G.FunctionFieldLanglands.ProductFormulaTraceTheory.CentralElement₂
variable {k G : Type} [Field k] [CharZero k] [Group G] [Fintype G]
abbrev u (k : Type) [CommRing k] {G : Type} [Group G] : G →* MonoidAlgebra k G := MonoidAlgebra.of k G
def cj (g : G) (s : MonoidAlgebra k G) : MonoidAlgebra k G := u k g * s * u k g⁻¹
def IsCharacterIdempotent (H : Subgroup G) (φ : G → k) (s : MonoidAlgebra k G) : Prop := φ 1 = 1 ∧ (∀ g ∈ H, ∀ h ∈ H, φ (g * h) = φ g * φ h) ∧
  ∀ g, s.coeff g = if g ∈ H then (Nat.card H : k)⁻¹ * φ g⁻¹ else 0
theorem exp {R : Type} [CommRing R] (s : MonoidAlgebra R G) : s = ∑ g, s.coeff g • u R g := by
  ext x; simp [MonoidAlgebra.coeff_sum, Finsupp.single_apply]
omit [CharZero k] [Fintype G] in
theorem groupAlgebraConj_conj (g h : G) (s : MonoidAlgebra k G) : cj g (cj h s) = cj (g * h) s := by
  simp only [cj, mul_inv_rev, map_mul, mul_assoc]
omit [CharZero k] [Fintype G] in
theorem groupAlgebraConj_one (s : MonoidAlgebra k G) : cj 1 s = s := by simp only [cj, inv_one, map_one, one_mul, mul_one]
omit [CharZero k] [Fintype G] in
theorem groupAlgebraConj_mul (g : G) (s t : MonoidAlgebra k G) : cj g s * cj g t = cj g (s * t) := by
  have : ∀ x, u k g⁻¹ * (u k g * x) = x := fun x => by rw [← mul_assoc, ← map_mul, inv_mul_cancel, map_one, one_mul]
  simp only [cj, mul_assoc, this]
omit [CharZero k] [Fintype G] in
theorem groupAlgebraConj_zero (g : G) : cj g (0 : MonoidAlgebra k G) = 0 := by simp [cj]
omit [CharZero k] [Fintype G] in
theorem groupAlgebraConj_mul_of (g : G) (s : MonoidAlgebra k G) : cj g s * u k g = u k g * s := by
  rw [cj, mul_assoc, ← map_mul, inv_mul_cancel, map_one, mul_one]
omit [CharZero k] [Fintype G] in
theorem coeff_groupAlgebraConj (g x : G) (s : MonoidAlgebra k G) : (cj g s).coeff x = s.coeff (g⁻¹ * x * g) := by
  simp [cj, MonoidAlgebra.coeff_mul_single_apply, MonoidAlgebra.coeff_single_mul_apply, mul_assoc]
variable {H : Subgroup G} {φ ψ : G → k} {s t : MonoidAlgebra k G}
omit [CharZero k] [Fintype G] in
theorem IsCharacterIdempotent.left (m : IsCharacterIdempotent H φ s) {h : G} (hh : h ∈ H) : u k h * s = φ h • s := by
  ext x
  simp only [MonoidAlgebra.of_apply, MonoidAlgebra.coeff_single_mul_apply, MonoidAlgebra.coeff_smul_apply, m.2.2, one_mul,
    H.mul_mem_cancel_left (H.inv_mem hh), smul_eq_mul, mul_inv_rev, inv_inv]
  split_ifs with hx
  · rw [m.2.1 _ (H.inv_mem hx) _ hh]; ring
  · simp
omit [CharZero k] [Fintype G] in
theorem IsCharacterIdempotent.right (m : IsCharacterIdempotent H φ s) {h : G} (hh : h ∈ H) : s * u k h = φ h • s := by
  ext x
  simp only [MonoidAlgebra.of_apply, MonoidAlgebra.coeff_mul_single_apply, MonoidAlgebra.coeff_smul_apply, m.2.2, mul_one,
    H.mul_mem_cancel_right (H.inv_mem hh), smul_eq_mul, mul_inv_rev, inv_inv]
  split_ifs with hx
  · rw [m.2.1 _ hh _ (H.inv_mem hx)]; ring
  · simp
omit [CharZero k] [Fintype G] in
theorem IsCharacterIdempotent.inv (m : IsCharacterIdempotent H φ s) {h : G} (hh : h ∈ H) : φ h⁻¹ * φ h = 1 := by
  rw [← m.2.1 _ (H.inv_mem hh) _ hh, inv_mul_cancel, m.1]
theorem IsCharacterIdempotent.tot (m : IsCharacterIdempotent H φ s) : ∑ g, s.coeff g * φ g = 1 := by
  have : ∀ g, s.coeff g * φ g = if g ∈ H then (Nat.card H : k)⁻¹ else 0 := fun g => by
    rw [m.2.2]; split_ifs with h
    · rw [mul_assoc, m.inv h, mul_one]
    · simp
  simp only [this]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
  exact mul_inv_cancel₀ (Nat.cast_ne_zero.2 Nat.card_pos.ne')
theorem IsCharacterIdempotent.fixl (m : IsCharacterIdempotent H φ s) {w : MonoidAlgebra k G} (hw : ∀ h ∈ H, u k h * w = φ h • w) : s * w = w := by
  conv_lhs => rw [exp s, Finset.sum_mul]
  conv_rhs => rw [← one_smul k w, ← m.tot, Finset.sum_smul]
  refine Finset.sum_congr rfl fun g _ => ?_
  by_cases h : g ∈ H
  · rw [smul_mul_assoc, hw g h, smul_smul]
  · simp [m.2.2, h]
theorem IsCharacterIdempotent.mul_characterIdempotent_eq_self (m : IsCharacterIdempotent H φ s) {w : MonoidAlgebra k G} (hw : ∀ h ∈ H, w * u k h = φ h • w) : w * s = w := by
  conv_lhs => rw [exp s, Finset.mul_sum]
  conv_rhs => rw [← one_smul k w, ← m.tot, Finset.sum_smul]
  refine Finset.sum_congr rfl fun g _ => ?_
  by_cases h : g ∈ H
  · rw [mul_smul_comm, hw g h, smul_smul]
  · simp [m.2.2, h]
theorem IsCharacterIdempotent.idem (m : IsCharacterIdempotent H φ s) : s * s = s := m.fixl fun _ h => m.left h
theorem IsCharacterIdempotent.supp (m : IsCharacterIdempotent H φ s) (g : G) : s.coeff g ≠ 0 ↔ g ∈ H := by
  rw [m.2.2]; split_ifs with h
  · simpa [h, Nat.card_pos.ne'] using left_ne_zero_of_mul_eq_one (m.inv h)
  · simp [h]
theorem IsCharacterIdempotent.ne (m : IsCharacterIdempotent H φ s) : s ≠ 0 := fun h => (m.supp 1).2 H.one_mem (by simp [h])
omit [CharZero k] [Fintype G] in
theorem IsCharacterIdempotent.orth (m : IsCharacterIdempotent H φ s) (m' : IsCharacterIdempotent H ψ t) (h : s ≠ t) : s * t = 0 := by
  by_contra h0
  apply h
  ext x
  rw [m.2.2, m'.2.2]
  split_ifs with hx
  · have h1 := mul_assoc s (u k x⁻¹) t
    rw [m.right (H.inv_mem hx), m'.left (H.inv_mem hx), smul_mul_assoc, mul_smul_comm] at h1
    rw [smul_left_injective k h0 h1]
  · rfl
omit [CharZero k] [Fintype G] in
theorem IsCharacterIdempotent.conj (m : IsCharacterIdempotent H φ s) (g : G) {H' : Subgroup G} (hH : ∀ x, x ∈ H' ↔ g⁻¹ * x * g ∈ H) :
    Nat.card H' = Nat.card H ∧ IsCharacterIdempotent H' (fun x => φ (g⁻¹ * x * g)) (cj g s) := by
  have hc : Nat.card H' = Nat.card H := Nat.card_congr ((MulAut.conj g⁻¹).toEquiv.subtypeEquiv fun x => by simpa using hH x)
  refine ⟨hc, by simpa using m.1, fun a ha b hb => ?_, fun x => ?_⟩
  · rw [← m.2.1 _ ((hH a).1 ha) _ ((hH b).1 hb)]; congr 1; group
  · rw [coeff_groupAlgebraConj, m.2.2, hc]; simp only [hH, mul_inv_rev, inv_inv, mul_assoc]
omit [CharZero k] in
theorem ex (H : Subgroup G) (φ : G → k) (h1 : φ 1 = 1) (h2 : ∀ g ∈ H, ∀ h ∈ H, φ (g * h) = φ g * φ h) : ∃ s, IsCharacterIdempotent H φ s :=
  ⟨MonoidAlgebra.ofCoeff (Finsupp.equivFunOnFinite.symm fun g => if g ∈ H then (Nat.card H : k)⁻¹ * φ g⁻¹ else 0), h1, h2, fun _ => rfl⟩
omit [Fintype G] in
theorem grp [Group.IsNilpotent G] (N K : Subgroup G) (hn : ∀ g ∈ K, ∀ x ∈ N, g * x * g⁻¹ ∈ N) (hk : ¬ K ≤ N) :
    ∃ a ∈ K, a ∉ N ∧ ∀ g ∈ K, a⁻¹ * (g⁻¹ * a * g) ∈ N := by
  haveI : (N.subgroupOf K).Normal := ⟨fun x hx g => hn g g.2 x hx⟩
  haveI : Nontrivial (K ⧸ N.subgroupOf K) := by
    obtain ⟨a, ha, hb⟩ := SetLike.not_le_iff_exists.1 hk
    exact ⟨(⟨a, ha⟩ : K), 1, fun h => hb ((QuotientGroup.eq_one_iff (⟨a, ha⟩ : K)).1 h)⟩
  obtain ⟨⟨z, hz⟩, h1⟩ := (Subgroup.ne_bot_iff_exists_ne_one).1 (Group.IsNilpotent.center_ne_bot (G := K ⧸ N.subgroupOf K))
  obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective z
  refine ⟨a, a.2, fun h => h1 (Subtype.ext ((QuotientGroup.eq_one_iff _).2 h)), fun g hg => ?_⟩
  have h2 := Subgroup.mem_center_iff.1 hz (⟨g, hg⟩ : K)
  rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, QuotientGroup.eq, Subgroup.mem_subgroupOf] at h2
  simpa [mul_assoc] using h2
end PadicSections.G.FunctionFieldLanglands.ProductFormulaTraceTheory.CentralElement₂
