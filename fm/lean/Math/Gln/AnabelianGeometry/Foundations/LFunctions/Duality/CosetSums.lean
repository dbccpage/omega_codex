import Gln.AnabelianGeometry.Foundations.Statements.ProductFormula.Roots
import Gln.AnabelianGeometry.Foundations.LFunctions.BrauerInduction.LocalFrobenius
noncomputable section
open Classical Polynomial
namespace PadicSections.G.FunctionFieldLanglands.ProductFormulaTraceTheory.CosetSums
open HE HR
section G
variable {G M : Type} [Group G] [AddCommMonoid M] {A B C : Subgroup G} {φ ψ : G → M}
def cs (A B : Subgroup G) (φ : G → M) : M := ∑ᶠ c : A ⧸ B.subgroupOf A, φ c.out.1
theorem cs_cg (h : ∀ x ∈ A, φ x = ψ x) : cs A B φ = cs A B ψ := finsum_congr fun c => h _ c.out.2
omit [AddCommMonoid M] in
theorem out_mk (h : ∀ x ∈ A, ∀ b ∈ A, b ∈ B → φ (x * b) = φ x) (x : A) : φ (x : A ⧸ B.subgroupOf A).out.1 = φ x := by
  obtain ⟨u, hu⟩ := QuotientGroup.mk_out_eq_mul (B.subgroupOf A) x
  rw [hu]; exact h _ x.2 _ u.1.2 u.2
theorem cs_sh (h : ∀ x ∈ A, ∀ b ∈ A, b ∈ B → φ (x * b) = φ x) {a : G} (ha : a ∈ A) : cs A B (fun x => φ (a * x)) = cs A B φ := by
  refine finsum_eq_of_bijective _ (MulAction.bijective (⟨a, ha⟩ : A)) fun c => ?_
  rw [← MulAction.Quotient.mk_smul_out, out_mk h]; rfl
variable [B.FiniteIndex]
theorem cs_c (m : M) : cs A B (fun _ => m) = B.relIndex A • m := by
  have := Fintype.ofFinite (A ⧸ B.subgroupOf A)
  rw [cs, finsum_eq_sum_of_fintype, Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card]; rfl
theorem cs_map {M' : Type} [AddCommMonoid M'] (F : M →+ M') : F (cs A B φ) = cs A B fun x => F (φ x) := F.map_finsum (Set.toFinite _)
theorem cs_sum {ι : Type} (S : Finset ι) (φ : ι → G → M) : cs A B (fun x => ∑ i ∈ S, φ i x) = ∑ i ∈ S, cs A B (φ i) :=
  finsum_sum_comm _ _ fun _ _ => Set.toFinite _
theorem cs_tr (h1 : B ≤ C) (h2 : C ≤ A) (h : ∀ x ∈ A, ∀ b ∈ A, b ∈ B → φ (x * b) = φ x) :
    cs A C (fun x => cs C B fun x' => φ (x * x')) = cs A B φ := by
  have := Subgroup.finiteIndex_of_le h1
  unfold cs
  rw [← finsum_curry (fun q : (A ⧸ C.subgroupOf A) × (C ⧸ B.subgroupOf C) => φ (q.1.out.1 * q.2.out.1)) (Set.toFinite _)]
  refine finsum_eq_of_bijective (fun q => ((q.1.out * ⟨q.2.out.1, h2 q.2.out.2⟩ : A) : A ⧸ B.subgroupOf A)) ⟨?_, fun x => ?_⟩
    fun q => by rw [out_mk h]; rfl
  · rintro ⟨a, b⟩ ⟨a', b'⟩ e
    have e' : (a.out.1 * b.out.1)⁻¹ * (a'.out.1 * b'.out.1) ∈ B := (QuotientGroup.eq (s := B.subgroupOf A)).1 e
    obtain rfl : a = a' := by
      rw [← a.out_eq', ← a'.out_eq']
      refine QuotientGroup.eq.2 (show a.out.1⁻¹ * a'.out.1 ∈ C from ?_)
      convert C.mul_mem (C.mul_mem b.out.2 (h1 e')) (C.inv_mem b'.out.2) using 1; group
    obtain rfl : b = b' := by
      rw [← b.out_eq', ← b'.out_eq']
      refine QuotientGroup.eq.2 (show b.out.1⁻¹ * b'.out.1 ∈ B from ?_)
      convert e' using 1; group
    rfl
  · obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective x
    obtain ⟨u, hu⟩ := QuotientGroup.mk_out_eq_mul (C.subgroupOf A) x
    obtain ⟨v, hv⟩ := QuotientGroup.mk_out_eq_mul (B.subgroupOf C) (⟨u.1.1, u.2⟩⁻¹ : C)
    refine ⟨((x : A ⧸ C.subgroupOf A), ((⟨u.1.1, u.2⟩⁻¹ : C) : C ⧸ B.subgroupOf C)), (QuotientGroup.eq.2 ?_).symm⟩
    simp only [hu, hv, Subgroup.mem_subgroupOf, Subgroup.coe_mul, Subgroup.coe_inv]
    convert (show v.1.1 ∈ B from v.2) using 1; group
omit [B.FiniteIndex]
def zx (A : Subgroup G) (φ : G → M) (g : G) : M := if g ∈ A then φ g else 0
theorem zx_of_mem {g : G} (h : g ∈ A) : zx A φ g = φ g := if_pos h
theorem zx_of_not_mem {g : G} (h : g ∉ A) : zx A φ g = 0 := if_neg h
theorem conj_mem_iff_of_mem_subgroup {g h : G} (hh : h ∈ A) : h * g * h⁻¹ ∈ A ↔ g ∈ A := by
  rw [A.mul_mem_cancel_right (A.inv_mem hh), A.mul_mem_cancel_left hh]
theorem zx_conj (e : ∀ g ∈ A, ∀ h ∈ A, φ (h * g * h⁻¹) = φ g) (g : G) {h : G} (hh : h ∈ A) : zx A φ (h * g * h⁻¹) = zx A φ g := by
  by_cases hg : g ∈ A
  · rw [zx_of_mem hg, zx_of_mem ((conj_mem_iff_of_mem_subgroup hh).2 hg), e g hg h hh]
  · rw [zx_of_not_mem hg, zx_of_not_mem (mt (conj_mem_iff_of_mem_subgroup hh).1 hg)]
theorem zx_conj_mul_right (e : ∀ g ∈ A, ∀ h ∈ A, φ (h * g * h⁻¹) = φ g) (g x : G) {b : G} (hb : b ∈ A) :
    zx A φ ((x * b)⁻¹ * g * (x * b)) = zx A φ (x⁻¹ * g * x) := by
  rw [← zx_conj e _ hb]; congr 1; group
end G
variable {l : ℕ} [Fact l.Prime] {K : Type} [Field K] {H H' H'' N : Subgroup (GK K)} {y y' : GK K → PadicAlgClosure₃ l} {g : GK K} {s : ClosureValuationSubring K} {p n : ℕ}
theorem iy_eq_cs_zx_conj : iy H y H' g = cs H H' fun x => zx H' y (x⁻¹ * g * x) := finsum_congr fun _ => finsum_eq_if
theorem inertiaMean_eq_cosetSum_div : mn H N y s g = cs (H ⊓ InertiaGroupAt s) N (fun x => y (g * x)) / N.relIndex (H ⊓ InertiaGroupAt s) := rfl
theorem iy_congr (h : ∀ x ∈ H', y x = y' x) : iy H y H' g = iy H y' H' g := finsum_congr fun _ => finsum_congr fun hc => h _ hc
theorem iy_inv_eq_iy_comp_inv : iy H y H' g⁻¹ = iy H (fun x => y x⁻¹) H' g := by
  rw [iy_eq_cs_zx_conj, iy_eq_cs_zx_conj]
  refine cs_cg fun x _ => ?_
  rw [show x⁻¹ * g⁻¹ * x = (x⁻¹ * g * x)⁻¹ by group]
  simp only [zx, inv_mem_iff]
theorem iy_eq_zero_of_not_mem (hl : H' ≤ H) (hg : g ∉ H) : iy H y H' g = 0 := by
  rw [iy_eq_cs_zx_conj]
  refine finsum_eq_zero_of_forall_eq_zero fun c => zx_of_not_mem fun h => hg ((conj_mem_iff_of_mem_subgroup (H.inv_mem c.out.2)).1 ?_)
  rw [inv_inv]; exact hl h
theorem iy_finset_sum [H'.FiniteIndex] {ι : Type} (S : Finset ι) (y : ι → GK K → PadicAlgClosure₃ l) : iy H (fun x => ∑ i ∈ S, y i x) H' g = ∑ i ∈ S, iy H (y i) H' g := by
  simp only [iy_eq_cs_zx_conj, ← cs_sum]
  exact cs_cg fun x _ => by unfold zx; split_ifs <;> simp
theorem iy_iy_eq_of_le [H''.FiniteIndex] (h1 : H'' ≤ H') (h2 : H' ≤ H) (e : ∀ g ∈ H'', ∀ h ∈ H'', y (h * g * h⁻¹) = y g) :
    iy H (iy H' y H'') H' g = iy H y H'' g := by
  rw [iy_eq_cs_zx_conj, iy_eq_cs_zx_conj, ← cs_tr h1 h2 fun x _ b _ hb => zx_conj_mul_right e g x hb]
  refine cs_cg fun x _ => ?_
  have : zx H' (iy H' y H'') (x⁻¹ * g * x) = iy H' y H'' (x⁻¹ * g * x) := by
    unfold zx; split_ifs with h
    exacts [rfl, (iy_eq_zero_of_not_mem h1 h).symm]
  rw [this, iy_eq_cs_zx_conj]
  exact cs_cg fun x' _ => congrArg (zx H'' y) (by group)
theorem mn_congr₂ (hg : g ∈ H) (h : ∀ x ∈ H, y x = y' x) : mn H N y s g = mn H N y' s g := by
  rw [inertiaMean_eq_cosetSum_div, inertiaMean_eq_cosetSum_div, cs_cg (A := H ⊓ InertiaGroupAt s) fun x hx => h _ (H.mul_mem hg hx.1)]
theorem inertiaMean_eq_of_invariant [N.FiniteIndex] (h : ∀ x ∈ H ⊓ InertiaGroupAt s, y (g * x) = y g) : mn H N y s g = y g := by
  rw [inertiaMean_eq_cosetSum_div, cs_cg h, cs_c, nsmul_eq_mul, mul_div_cancel_left₀]
  exact Nat.cast_ne_zero.2 Subgroup.FiniteIndex.index_ne_zero
theorem sa_cg (hf : ∀ s ≠ ⊤, fr p H s ∈ H) (h : ∀ x ∈ H, y x = y' x) : sa p H N y n = sa p H N y' n :=
  finsum_congr fun _ => finsum_congr fun ho => by rw [mn_congr₂ (H.pow_mem (H.inv_mem (hf _ ho.1)) _) h]
theorem fin (h1 : ∀ n, {o : PlaceOrbitQuotient H | o.out ≠ ⊤ ∧ dg p H o.out = n}.Finite) (hn : 1 ≤ n) : {o : PlaceOrbitQuotient H | o.out ≠ ⊤ ∧ dg p H o.out ∣ n}.Finite :=
  ((Set.finite_le_nat n).biUnion fun k _ => h1 k).subset fun _ ho => Set.mem_biUnion (Nat.le_of_dvd hn ho.2) ⟨ho.1, rfl⟩
theorem character_conj_eq_of_isMultiplicativeOn (h : IsMultiplicativeOn₄ H (o1 y)) : ∀ g ∈ H, ∀ h ∈ H, y (h * g * h⁻¹) = y g := fun g hg a ha => by
  have m : ∀ g ∈ H, ∀ h ∈ H, y (g * h) = y g * y h := fun g hg a ha => by simpa [o1] using congrFun (congrFun (h.2 g hg a ha) 0) 0
  rw [m _ (H.mul_mem ha hg) _ (H.inv_mem ha), mul_comm, ← m _ (H.inv_mem ha) _ (H.mul_mem ha hg), inv_mul_cancel_left]
end PadicSections.G.FunctionFieldLanglands.ProductFormulaTraceTheory.CosetSums
