import Gln.ArtinConjecture.AllFields.IwahoriLevel.PermutationModules
noncomputable section
namespace ArtinAllFields.EF.An.IwAux
open Finsupp MulAction ArtinAllFields.Loc ArtinAllFields.Loc.ApartmentLocalization
variable {G : Type} [Group G] {J : Subgroup G} {Δ : Submonoid G} {x y : G} {ι κ : Type}

theorem eqv_single {a : Module.End ℤ (G ⧸ J →₀ ℤ)} (ha : Eqv a) (c : G ⧸ J) (n : ℤ) :
    a (single c n) = n • (a (single ((1 : G) : G ⧸ J) 1)).mapDomain (c.out • ·) := by
  rw [← ha, ← map_smul]; simp

theorem eqv_apply {a : Module.End ℤ (G ⧸ J →₀ ℤ)} (ha : Eqv a) (f : G ⧸ J →₀ ℤ) :
    a f = ∑ c ∈ f.support, f c • (a (single ((1 : G) : G ⧸ J) 1)).mapDomain (c.out • ·) := by
  simp only [← eqv_single ha, ← map_sum]
  exact congrArg a f.sum_single.symm

theorem eqv_ext {a b : Module.End ℤ (G ⧸ J →₀ ℤ)} (ha : Eqv a) (hb : Eqv b)
    (e : a (single ((1 : G) : G ⧸ J) 1) = b (single ((1 : G) : G ⧸ J) 1)) : a = b :=
  lhom_ext fun c n => by rw [eqv_single ha, eqv_single hb c, e]

def Reps (x : G) (r : ι → J) : Prop := ∀ k ∈ J, ∃! i, x * k * (x * r i)⁻¹ ∈ J

theorem mk_inv_eq {a b : G} : ((a⁻¹ : G) : G ⧸ J) = (b⁻¹ : G) ↔ a * b⁻¹ ∈ J := by rw [QuotientGroup.eq, inv_inv]

theorem smul_mk (k : J) : k • ((x⁻¹ : G) : G ⧸ J) = ((x * (k⁻¹ : J))⁻¹ : G) := by
  simp only [mul_inv_rev, InvMemClass.coe_inv, inv_inv]; rfl

theorem Reps.inj {r : ι → J} (hr : Reps x r) {i j} (h : x * r i * (x * r j)⁻¹ ∈ J) : i = j :=
  (hr _ (r i).2).unique (by simp only [mul_inv_cancel, one_mem]) h

theorem Reps.hecke_single_eq_sum [Fintype ι] {r : ι → J} (hr : Reps x r) (g : G) :
    hk ℤ J J x⁻¹ (single (g : G ⧸ J) 1) = ∑ i, single ((g * (x * r i)⁻¹ : G) : G ⧸ J) 1 := by
  have : orbit J ((x⁻¹ : G) : G ⧸ J) = .range fun i => (((x * r i)⁻¹ : G) : G ⧸ J) := by
    refine Set.ext fun c => ⟨?_, ?_⟩
    · rintro ⟨k, rfl⟩
      obtain ⟨i, hi, -⟩ := hr _ k⁻¹.2
      exact ⟨i, ((smul_mk k).trans (mk_inv_eq.2 hi)).symm⟩
    · rintro ⟨i, rfl⟩
      exact ⟨(r i)⁻¹, (smul_mk _).trans (by rw [inv_inv])⟩
  rw [Loc.hecke_single₂, this, finsum_mem_range fun i j h => hr.inj (mk_inv_eq.1 h), finsum_eq_sum_of_fintype]
  rfl

theorem exists_reps (fin : (orbit J ((x⁻¹ : G) : G ⧸ J)).Finite) : ∃ (n : ℕ) (r : Fin n → J), Reps x r := by
  obtain ⟨n, f, inj, e⟩ := fin.fin_param
  choose k hk using fun i => e.le (Set.mem_range_self i)
  refine ⟨n, fun i => (k i)⁻¹, fun a ha => ?_⟩
  obtain ⟨i, hi⟩ := e.ge (mem_orbit _ (⟨a, ha⟩ : J)⁻¹)
  simp only [smul_mk, inv_inv] at hk hi
  simp only [← mk_inv_eq, hk, ← hi, inj.eq_iff, existsUnique_eq']

variable (J) in
structure Good (B : Subgroup G) (x : G) : Prop where
  mem : x ∈ B
  conj : ∀ u ∈ J, u ∈ B → x⁻¹ * u * x ∈ J
  fac : ∀ k ∈ J, ∃ n : J, n.1 ∈ B ∧ x * k * (x * n)⁻¹ ∈ J

variable (fin : ∀ c : G ⧸ J, (orbit J c).Finite) {B : Subgroup G}
include fin

theorem Good.reps (h : Good J B x) : ∃ (n : ℕ) (r : Fin n → J), Reps x r ∧ ∀ i, (r i).1 ∈ B := by
  obtain ⟨n, r, hr⟩ := exists_reps (fin (x⁻¹ : G))
  choose s s1 s2 using fun i => h.fac _ (r i).2
  refine ⟨n, s, fun k hk => ?_, s1⟩
  simp only [← mk_inv_eq] at s2
  simpa only [← mk_inv_eq, s2] using hr k hk

theorem hecke_mul_inv_of_good (hx : Good J B x) (hy : Good J B y) : hk ℤ J J (x * y)⁻¹ = hk ℤ J J x⁻¹ * hk ℤ J J y⁻¹ := by
  obtain ⟨n, r, hr, rB⟩ := hx.reps fin
  obtain ⟨m, s, hs, sB⟩ := hy.reps fin
  let t (a : Fin m × Fin n) : J := ⟨_, hy.conj _ (r a.2).2 (rB _)⟩ * s a.1
  have e (a) : x * y * t a = x * r a.2 * (y * s a.1) := by simp [t, mul_assoc]
  have ht : Reps (x * y) t := fun k hk => by
    obtain ⟨j, hj, -⟩ := hs k hk
    obtain ⟨i, hi, -⟩ := hr _ hj
    have h1 : x * y * k * (x * r i * (y * s j))⁻¹ ∈ J := by convert hi using 1; group
    simp only [e]
    refine ⟨(j, i), h1, fun ⟨j', i'⟩ h2 => ?_⟩
    have h3 := mk_inv_eq.1 ((mk_inv_eq.2 h2).symm.trans (mk_inv_eq.2 h1))
    have b (i j) : x * r i * (y * s j) ∈ B := mul_mem (mul_mem hx.mem (rB i)) (mul_mem hy.mem (sB j))
    obtain rfl : j' = j := hs.inj <| by
      convert mul_mem (mul_mem (inv_mem (r i').2) (hx.conj _ h3 (mul_mem (b _ _) (inv_mem (b _ _))))) (r i).2 using 1
      group
    obtain rfl : i' = i := hr.inj (by convert h3 using 1; group)
    rfl
  refine eqv_ext (hecke_equivariant _ _ _) ((hecke_equivariant _ _ _).comp (hecke_equivariant _ _ _)) ?_
  rw [ht.hecke_single_eq_sum, Module.End.mul_apply, hs.hecke_single_eq_sum, map_sum, Fintype.sum_prod_type]
  simp only [hr.hecke_single_eq_sum, e, one_mul, ← mul_inv_rev]

theorem mem_ring (le : J.toSubmonoid ≤ Δ) {a : Module.End ℤ (G ⧸ J →₀ ℤ)} :
    a ∈ Subring.closure ((fun t : G => hk ℤ J J t⁻¹) '' Δ) ↔ Eqv a ∧ ∀ x : G, a (single ((1 : G) : G ⧸ J) 1) x ≠ 0 → x⁻¹ ∈ Δ := by
  classical
  have add {a b : Module.End ℤ (G ⧸ J →₀ ℤ)} (ha : Eqv a) (hb : Eqv b) : Eqv (a + b) := fun g f => by
    simp only [LinearMap.add_apply, ha g, hb g, mapDomain_add]
  have smul {a : Module.End ℤ (G ⧸ J →₀ ℤ)} (ha : Eqv a) (n : ℤ) : Eqv (n • a) := fun g f => by
    simp only [LinearMap.smul_apply, ha g, mapDomain_smul]
  refine ⟨fun h => ?_, and_imp.2 fun h1 h2 => ?_⟩
  · induction h using Subring.closure_induction with
    | mem a h =>
      obtain ⟨t, ht, rfl⟩ := h
      refine ⟨hecke_equivariant _ _ _, fun x hx => ?_⟩
      rw [hecke_single_one_apply (fin _), inv_one, one_mul] at hx
      obtain ⟨u, hu, v, hv, rfl⟩ := (ite_ne_right_iff.1 hx).1
      simpa using mul_mem (le (J.inv_mem hv)) (mul_mem ht (le (J.inv_mem hu)))
    | zero => exact ⟨fun _ _ => by simp, by simp⟩
    | one =>
      refine ⟨fun _ _ => rfl, fun x hx => le ?_⟩
      simpa using QuotientGroup.eq.1 (single_apply_ne_zero.1 hx).1
    | add a b _ _ ha hb =>
      refine ⟨add ha.1 hb.1, fun x => not_imp_comm.1 fun hx => ?_⟩
      simp [not_imp_comm.1 (ha.2 x) hx, not_imp_comm.1 (hb.2 x) hx]
    | neg a _ ha => exact ⟨by simpa using smul ha.1 (-1), fun x hx => ha.2 x (by simpa using hx)⟩
    | mul a b _ _ ha hb =>
      refine ⟨ha.1.comp hb.1, fun x hx => ?_⟩
      rw [Module.End.mul_apply, eqv_apply ha.1, Finset.sum_apply'] at hx
      obtain ⟨c, hc, hx⟩ := Finset.exists_ne_zero_of_sum_ne_zero hx
      obtain ⟨x, rfl⟩ := mul_left_surjective c.out x
      rw [mul_inv_rev]
      exact mul_mem (ha.2 x (ApartmentLocalization.mapDomain_apply c.out (a _) x ▸ right_ne_zero_of_mul hx)) (hb.2 _ (by simpa using hc))
  · generalize hs : (a (single ((1 : G) : G ⧸ J) 1)).support = s
    induction s using Finset.strongInduction generalizing a with | H s ih =>
    subst hs
    by_cases h0 : a (single ((1 : G) : G ⧸ J) 1) = 0
    · rw [eqv_ext (b := 0) h1 (fun _ _ => by simp) h0]; exact zero_mem _
    obtain ⟨c, hc⟩ := support_nonempty_iff.2 h0
    induction c using QuotientGroup.induction_on with | H c =>
    let n := a (single ((1 : G) : G ⧸ J) 1) c
    have key (x : G) : (a + -n • hk ℤ J J c) (single ((1 : G) : G ⧸ J) 1) x =
        if ∃ u ∈ J, ∃ v ∈ J, x = u * c * v then 0 else a (single ((1 : G) : G ⧸ J) 1) x := by
      simp only [LinearMap.add_apply, LinearMap.smul_apply, Finsupp.add_apply, Finsupp.smul_apply, hecke_single_one_apply (fin _), inv_one, one_mul]
      split_ifs with h
      · obtain ⟨u, hu, v, hv, rfl⟩ := h
        have := h1.single u (1 : G) c
        rw [show u • ((1 : G) : G ⧸ J) = (1 : G) from QuotientGroup.eq.2 (by simpa using hu)] at this
        rw [QuotientGroup.mk_mul_of_mem _ hv, smul_eq_mul, mul_one, add_neg_eq_zero]
        exact this
      · simp
    have sub (x : G) (h : (a + -n • hk ℤ J J c) (single ((1 : G) : G ⧸ J) 1) x ≠ 0) : a (single ((1 : G) : G ⧸ J) 1) x ≠ 0 :=
      fun e => h (by rw [key, e, ite_self])
    have m : hk ℤ J J c ∈ (fun t : G => hk ℤ J J t⁻¹) '' Δ := ⟨_, h2 c (mem_support_iff.1 hc), by simp⟩
    refine (add_mem_cancel_right (zsmul_mem (Subring.subset_closure m) (-n))).1
      (ih _ ?_ (add h1 (smul (hecke_equivariant J J c) (-n))) (fun x hx => h2 x (sub x hx)) rfl)
    refine ⟨fun x => QuotientGroup.induction_on x fun x hx => mem_support_iff.2 (sub x (mem_support_iff.1 hx)), fun h => mem_support_iff.1 (h hc) ?_⟩
    rw [key, if_pos ⟨1, one_mem _, 1, one_mem _, by simp⟩]
end ArtinAllFields.EF.An.IwAux
