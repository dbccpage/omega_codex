import Gln.GaussianModel.AllRanks.HodgeSign.ClassRing
import Gln.GaussianModel.AllRanks.HodgeSign.NegativeSignClass

namespace Grand.Sign
open Finset Filter Nullity
variable {U : Type} [AddCommGroup U] {N : Nullity U} {ρ ρ' : ℝ} {ξ ξ' : N.Ring} {ι : Type}

structure IsString [Fintype ι] (ρ : ℝ) (ξ : N.Ring) (H : Val U → ℝ) (Y : ι → Val U → ℝ) (ψ : ι → N.Ring) : Prop where
  polytope : IsPolytope H
  effective (j) : IsEffective (Y j)
  sum : ∀ᶠ G in N.places, ∑ j, Y j G = H G
  prim : N.cl H * ξ = 0
  null (j) : N.cl H * ψ j - ξ ∈ N.nullOn {G | Y j G ≠ 0}
  ratio : ∑ j, N.cl (Y j) * ψ j = ρ • ξ

def HasString (ρ : ℝ) (ξ : N.Ring) : Prop := ∃ (ι : Type) (_ : Fintype ι) (H : Val U → ℝ) (Y : ι → Val U → ℝ) (ψ : ι → N.Ring), IsString ρ ξ H Y ψ

theorem HasString.mul (a : HasString ρ ξ) (b : HasString ρ' ξ') : HasString (ρ + ρ') (ξ * ξ') := by
  obtain ⟨ι, _, H, Y, ψ, a⟩ := a
  obtain ⟨ι', _, H', Y', ψ', b⟩ := b
  have e := cl_add (N := N) a.polytope.toric b.polytope.toric
  refine ⟨ι ⊕ ι', inferInstance, H + H', Sum.elim Y Y', Sum.elim (ψ · * ξ') (ψ' · * ξ), a.polytope.add b.polytope,
    Sum.forall.2 ⟨a.effective, b.effective⟩, (a.sum.and b.sum).mono fun G e => by simp [e], ?_, Sum.forall.2 ⟨fun j => ?_, fun j => ?_⟩, ?_⟩
  · linear_combination ξ * ξ' * e + ξ' * a.prim + ξ * b.prim
  · exact Ideal.mem_of_dvd _ ⟨ξ', by rw [e, Sum.elim_inl]; linear_combination ψ j * b.prim⟩ (a.null j)
  · exact Ideal.mem_of_dvd _ ⟨ξ, by rw [e, Sum.elim_inr]; linear_combination ψ' j * a.prim⟩ (b.null j)
  · simp [← mul_assoc, ← sum_mul, a.ratio, b.ratio, add_smul, mul_comm ξ' ξ]

theorem HasString.prod {ξ : ι → N.Ring} (h : ∀ i, HasString ρ (ξ i)) (s : Finset ι) : HasString (#s * ρ) (∏ i ∈ s, ξ i) := by
  induction s using cons_induction with
  | empty => exact ⟨Empty, inferInstance, 0, 0, 0, by constructor <;> simp⟩
  | cons i s _ ih => simpa [add_mul, mul_comm (ξ i)] using ih.mul (h i)

theorem exists_riesz {Y : ι → Val U → ℝ} (e : ∀ j, IsEffective (Y j)) {S} (h : IsEffective S) (s : Finset ι) :
    ∃ F : ι → Val U → ℝ, (∀ j, IsEffective (F j) ∧ F j ≤ Y j) ∧ ∀ G, ∑ j ∈ s, F j G = min (S G) (∑ j ∈ s, Y j G) := by
  classical
  induction s using Finset.induction with
  | empty => exact ⟨Y, fun j => ⟨e j, le_rfl⟩, fun G => by simpa using h.nonneg G⟩
  | insert j s n ih =>
    obtain ⟨F, a, b⟩ := ih
    refine ⟨Function.update F j ((S - ∑ j ∈ s, Y j)⁺ ⊓ Y j), (Function.forall_update_iff F fun j F => IsEffective F ∧ F ≤ Y j).2
      ⟨⟨.inf (.posPart (h.toric.sub (.sum fun j _ => (e j).toric))) (e j), inf_le_right⟩, fun j _ => a j⟩, fun G => ?_⟩
    have : 0 ≤ Y j G := (e j).nonneg G
    rw [sum_insert n, sum_insert n, sum_congr rfl fun i m => congrFun (Function.update_of_ne (ne_of_mem_of_not_mem m n) _ F) G, b]
    simp only [Function.update_self, posPart_def, Pi.inf_apply, Pi.sup_apply, Pi.sub_apply, Pi.zero_apply, Finset.sum_apply]
    grind

theorem HasString.mem_kernel (h : HasString 2 ξ) (rich : N.HasGenericMembers) (z : U) : N.cl (poles z) * ξ ^ 2 ∈ N.kernel := by
  obtain ⟨ι, _, H, Y, ψ, h⟩ := h
  obtain ⟨F, f, sum⟩ := exists_riesz h.effective (isEffective_poles (-z)) univ
  have p := h.polytope.sup (isPolytope_poles (-z))
  have t := p.toric.sub h.polytope.toric
  have tF (j) := (f j).1.toric
  have e₀ := cl_sub (N := N) p.toric h.polytope.toric
  have e₁ : N.cl (H ⊔ poles (-z) - H) + ∑ j, N.cl (F j) = N.cl (poles z) := by
    rw [← cl_sum tF, ← cl_add t (.sum fun j _ => tF j)]
    refine (cl_congr (t.add (.sum fun j _ => tF j)) (isToric_poles (-z)) (h.sum.mono fun G e => ?_)).trans (congrArg N.proj (fibre_neg z))
    simp only [Pi.add_apply, Pi.sub_apply, Pi.sup_apply, Finset.sum_apply, sum, e]
    grind
  have e₂ (j) : N.cl (F j) * (N.cl H * ψ j - ξ) = 0 :=
    cl_mul (nullOn_subset (h.null j) (.of_forall fun G n e => n (le_antisymm (((f j).2 G).trans_eq e) ((f j).1.nonneg G))))
  have e₃ (j) : N.cl (H ⊔ poles (-z) - H) * (N.cl (F j) - N.cl (Y j)) = 0 := by
    rw [← cl_sub (tF j) (h.effective j).toric]
    refine cl_mul_cl t (h.sum.mono fun G e n => sub_eq_zero.2 ((sum_eq_sum_iff_of_le fun j _ => (f j).2 G).1 ?_ j (mem_univ j)))
    simp only [Pi.sub_apply, Pi.sup_apply, sum, e] at n ⊢
    grind
  have e₄ (j) : N.cl (poles z) * N.cl (F j) = 0 := by
    refine cl_mul_cl (isToric_poles z) (.of_forall fun G n => (sum_eq_zero_iff_of_nonneg (f := (F · G)) fun j _ => (f j).1.nonneg G).1 ?_ j (mem_univ j))
    rw [sum, show poles (-z) G = 0 by simp only [poles, map_neg] at n ⊢; grind]
    exact min_eq_left (sum_nonneg fun j _ => (h.effective j).nonneg G)
  have e₅ : (N.cl (H ⊔ poles (-z)) + N.cl (poles z)) * ∑ j, N.cl (F j) * ψ j =
      (∑ j, N.cl (F j)) * ξ + N.cl (H ⊔ poles (-z) - H) * ∑ j, N.cl (Y j) * ψ j := by
    simp only [mul_sum, sum_mul, ← sum_add_distrib]
    exact sum_congr rfl fun j _ => by linear_combination e₂ j + ψ j * (e₃ j + e₄ j - N.cl (F j) * e₀)
  rw [h.ratio, two_smul] at e₅
  have e₆ : N.cl (poles z) * ∑ j, N.cl (F j) * ψ j = 0 := by simp [mul_sum, ← mul_assoc, e₄]
  convert rich.lefschetz' (φ := ξ - ∑ j, N.cl (F j) * ψ j) (q := ξ) p z (by linear_combination h.prim - e₅ - ξ * (e₀ + e₁))
    (Ideal.mem_of_dvd _ ⟨ξ, by linear_combination h.prim - ξ * e₀⟩ (cl_mem (D := H ⊔ poles (-z) - H) (.lt .fun_zero (isToric_poles z)) ?_)) using 1
  · linear_combination ξ * e₆
  · refine h.sum.mono fun G e => ?_
    have : 0 ≤ H G := e ▸ sum_nonneg fun j _ => (h.effective j).nonneg G
    simp only [Pi.sub_apply, Pi.sup_apply, poles, map_neg, Set.mem_ofPred_eq]
    grind

theorem exists_divided {A : Type*} [CommRing A] (H : A) (L : ι → A) (s : Finset ι) : ∃ p, ∏ i ∈ s, (L i - H) = ∏ i ∈ s, L i - H * p ∧
    ∀ E, ∃ w, ∏ i ∈ s, (L i - E) = ∏ i ∈ s, L i - E * (p + (H - E) * w) := by
  induction s using cons_induction with
  | empty => exact ⟨0, by simp, fun _ => ⟨0, by simp⟩⟩
  | cons i s _ ih =>
    obtain ⟨p, a, b⟩ := ih
    simp only [prod_cons]
    exact ⟨∏ i ∈ s, L i + (L i - H) * p, by rw [a]; ring, fun E => let ⟨w, b⟩ := b E; ⟨p + (L i - E) * w, by rw [b]; ring⟩⟩

theorem hasString_of_dvd [Fintype ι] (rich : N.HasGenericMembers) {H} {Y : ι → Val U → ℝ} {ψ : ι → N.Ring} (p : IsPolytope H) (t : ∀ j, IsToric (Y j))
    (pos : ∀ᶠ G in N.places, ∀ j, 0 ≤ Y j G) (rest : IsPolytope (H - ∑ j, Y j)) (prim : N.cl H * ξ = 0)
    (null : ∀ j, N.cl H * ψ j - ξ ∈ N.nullOn {G | Y j G ≠ 0}) (dvd : N.cl H - ∑ j, N.cl (Y j) ∣ ρ • ξ - ∑ j, N.cl (Y j) * ψ j) : HasString ρ ξ := by
  obtain ⟨ψ₀, q⟩ := dvd
  have e : N.cl (H - ∑ j, Y j) = N.cl H - ∑ j, N.cl (Y j) := by rw [cl_sub p.toric (.sum fun j _ => t j), cl_sum t]
  have s : N.cl H * ∑ j, N.cl (Y j) * ψ j = (∑ j, N.cl (Y j)) * ξ := by
    rw [mul_sum, sum_mul]
    exact sum_congr rfl fun j _ => by linear_combination cl_mul (null j)
  obtain ⟨l, _, a, b⟩ := rich.members' fun _ : Unit => rest
  obtain ⟨c, a, b⟩ := (a.and (b id Function.injective_id (x := N.cl H * ψ₀ - ξ) .univ (mem_nullOn_univ.2 (by
    rw [Fintype.prod_unique, e]; rw [Algebra.smul_def] at q; linear_combination (algebraMap ℝ _ ρ - 1) * prim - N.cl H * q - s)))).exists
  have t₀ := (rest.sub_unit (c ())).toric
  refine ⟨Option ι, inferInstance, _, fun j => (j.elim (fun G : Val U => (H - ∑ j, Y j) G - G (c ())) Y)⁺, (·.elim ψ₀ ψ), p.sub_unit (c ()),
    Option.forall.2 ⟨.posPart t₀, fun j => .posPart (t j)⟩, (a.and pos).mono fun G h => ?_, by rwa [cl_sub_unit p.toric], ?_, ?_⟩
  · simp only [Fintype.sum_option, Option.elim, Pi.posPart_apply, posPart_eq_self.2 (h.1 _), posPart_eq_self.2 (h.2 _)]
    simp only [Pi.sub_apply, Finset.sum_apply]
    ring
  · rw [cl_sub_unit p.toric]
    exact Option.forall.2 ⟨nullOn_subset b (.of_forall fun G n => ⟨trivial, fun _ => not_le.1 (mt posPart_eq_zero.2 n)⟩),
      fun j => nullOn_subset (null j) (.of_forall fun G n e => n (posPart_eq_zero.2 e.le))⟩
  · simp only [Fintype.sum_option, Option.elim, cl_congr t₀.posPart t₀ (a.mono fun G h => posPart_eq_self.2 (h ())),
      fun j => cl_congr (t j).posPart (t j) (pos.mono fun G h => posPart_eq_self.2 (h j)), cl_sub_unit rest.toric, e]
    linear_combination -q

theorem HasSeed.hasString (h : HasSeed N.cone ρ ξ) (rich : N.HasGenericMembers) : HasString ρ ξ := by
  obtain ⟨ι, _, k, c, H, L, p, rest, s⟩ : ∃ (ι : Type) (_ : Fintype ι) (k : ℕ) (c : ι → ℝ) (H : Val U → ℝ) (L : ι → Fin (k + 1) → Val U → ℝ),
      (∀ a i, IsPolytope (L a i)) ∧ IsPolytope (H - ∑ a, ∑ i, L a i) ∧ Seed N.cone ρ ξ (N.cl H) (fun a i => N.cl (L a i)) c := by
    obtain ⟨H, ι, _, k, L, c, s⟩ := h
    obtain ⟨n, ⟨Q, q, eQ⟩, h⟩ := (Eventually.and s.rest (eventually_all.2 fun a => eventually_all.2 (s.free a))).exists
    choose P p eP using h
    have pP := IsPolytope.sum (s := univ) fun a _ => .sum (s := univ) fun i _ => p a i
    have eH : N.cl (Q + ∑ a, ∑ i, P a i) = (n.factorial : ℝ) • H := by
      rw [cl_add q.toric pP.toric, cl_sum fun a => .sum fun i _ => (p a i).toric]
      simp [cl_sum fun i => (p _ i).toric, eP, eQ, smul_sub, smul_sum]
    have ne : (n.factorial : ℝ) ^ (k + 1) ≠ 0 := by positivity
    refine ⟨ι, ‹_›, k, fun a => c a / n.factorial ^ (k + 1), Q + ∑ a, ∑ i, P a i, P, p, by simpa, fun a i => cl_mem_cone (p a i), ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp only [eH, eP, ← smul_sum, ← smul_sub, prod_smul, prod_const, card_fin, smul_smul, div_mul_cancel₀ _ ne, smul_mul_assoc, mul_smul_comm, s.prim, s.apart, s.key,
        smul_zero, implies_true]
    · exact eQ ▸ cl_mem_cone q
    · exact dvd_trans (b := H) ⟨(n.factorial : ℝ)⁻¹ • 1, by simp [n.factorial_ne_zero]⟩ s.sum
  obtain ⟨γ, eγ⟩ := s.sum
  choose P eP w ew using fun a => exists_divided (N.cl H) (fun i => N.cl (L a i)) univ
  have zz (a b) : (∏ i, N.cl (L a i)) * ∏ i, N.cl (L b i) = 0 := by rw [Fin.prod_univ_succ, Fin.prod_univ_succ, mul_mul_mul_comm, s.apart, zero_mul]
  obtain ⟨l, _, pos, null⟩ := rich.members' fun j : ι × Fin (k + 1) => p j.1 j.2
  have one (a) := null (a, ·) (Prod.mk_right_injective a) (x := N.cl H * (c a • P a + γ) - ξ) .univ (mem_nullOn_univ.2 (by
    have z : (∏ i, N.cl (L a i)) * ∑ b, c b • ∏ i, N.cl (L b i) = 0 := by simp [mul_sum, zz]
    have key := s.key a
    simp only [Algebra.smul_def, map_sub, map_one, eP] at z key eγ ⊢
    linear_combination algebraMap ℝ _ (c a) * zz a a - key - z - (∏ i, N.cl (L a i)) * eγ))
  have two (j : {j : ι × ι // j.1 ≠ j.2}) := null (fun s => (bif s then j.1.1 else j.1.2, 0)) (by simp [Function.Injective, j.2, j.2.symm]) (x := 1) .univ
    (by simp [s.apart])
  obtain ⟨u, pos, one, two⟩ := (pos.and ((eventually_all.2 one).and (eventually_all.2 two))).exists
  have t (a i) := ((p a i).sub_unit (u (a, i))).toric
  let E (a) := least fun i (G : Val U) => L a i G - G (u (a, i))
  replace pos := pos.mono fun G h a => least_pos (D := fun i (G : Val U) => L a i G - G (u (a, i))) (G := G) fun i => h (a, i)
  have free (a) : IsPolytope (∑ i, L a i - E a) := isPolytope_sub_least fun i => by
    convert (IsPolytope.sum (s := univ.erase i) fun i _ => p a i).add (isPolytope_unit (u (a, i))) using 1
    ext G
    simp only [sum_erase_eq_sub (mem_univ i), Pi.sub_apply, Pi.add_apply]
    ring
  refine hasString_of_dvd (Y := E) rich (by simpa using rest.add (.sum (s := univ) fun a _ => .sum (s := univ) fun i _ => p a i))
    (fun a => isToric_least (t a)) (pos.mono fun G h a => (h a).1) (by simpa using rest.add (.sum (s := univ) fun a _ => free a)) s.prim
    (fun a => nullOn_subset (one a) (pos.mono fun G h n => ⟨trivial, (h a).2 n⟩)) ⟨γ + ∑ a, c a • (N.cl (E a) * w a (N.cl (E a))), ?_⟩
  · have (a : ι) : (N.cl H - ∑ b, N.cl (E b)) * c a • (N.cl (E a) * w a (N.cl (E a))) = c a • ∏ i, N.cl (L a i) - N.cl (E a) * c a • P a := by
      have o : N.cl (E a) * ∑ b, N.cl (E b) = N.cl (E a) * N.cl (E a) := by
        rw [mul_sum]
        exact Fintype.sum_eq_single a fun b n => cl_mul_cl (isToric_least (t a)) (((one_mem_nullOn.1 (two ⟨(b, a), n⟩)).and pos).mono fun G h x =>
          by_contra fun y => h.1 ⟨trivial, Bool.forall_bool.2 ⟨(h.2 a).2 x 0, (h.2 b).2 y 0⟩⟩)
      have r := prod_sub_least (N := N) (t a)
      simp only [cl_sub_unit (p a _).toric, ew, Algebra.smul_def] at r ⊢
      linear_combination -algebraMap ℝ _ (c a) * (r + w a (N.cl (E a)) * o)
    simp only [mul_add, mul_sum, this, sum_add_distrib, sum_sub_distrib, ← sum_mul]
    linear_combination eγ

end Grand.Sign
