import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.EisensteinKronecker.Staircases.Action
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.EisensteinKronecker.Evaluation
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.EisensteinKronecker.Value

open Matrix Filter Topology
namespace ArtinSoluble.C.Zeta.EisensteinKronecker
open Z.K
variable {k : Type} [Field k] [NumberField k] {p : ℕ} [Fact p.Prime] {X : CMTypeData k p} {n : Type} [Fintype n] [DecidableEq n]
  {r : ℕ} (o : Fin (r + 1) ≃ n × X.Φ)

set_option maxHeartbeats 800000 in
open scoped StaircaseComplexes in
theorem exists_cochain : ∃ (c : ℕ) (s : ℤˣ), ∀ N, ∃ C : ℝ, ∀ (G Y D : Type) [CommGroup G] [Fintype Y] [MulAction G Y] [AddCommGroup D]
    [DistribMulAction G D] (I : Input X n (r + 1) c N G Y D), ∃ E : (Fin r → G) → D →+ ℂ_[p], (∀ g a, ‖E g a‖ ≤ C) ∧
    (∀ (g : Fin (r + 1) → G) a, X.ι (basisDeterminant o I.v) * ∑ i : Fin (r + 1), (-1) ^ i.1 * E (g ∘ i.succAbove) (g i • a - a) =
      I.at0 a * ((s : ℤ) * X.ι (∑ i, I.φ i I.one 0) * (Matrix.of fun i σ => P.padicLogarithm (X.ι (eig I.v (X.gl (I.ρ (g i ^ I.m))) σ))).det /
        I.m ^ (r + 1))) ∧
    (∀ g (π : Equiv.Perm (Fin r)), E (g ∘ π) = (π.sign : ℤ) • E g) ∧
    ∀ u : Fin r → G, IsTorus X I.v (fun j => I.ρ (u j ^ I.m)) → ∃ s' : ℤˣ, ∀ a, I.at0 a = 0 → (∀ j, u j • a = a) →
      ∀ (w : ℕ) (δ : ℝ), 3 ≤ w → Even w → (∀ j, (X.gl (I.ρ (u j ^ I.m))).val.det ^ w = 1) → ‖(w : ℂ_[p])‖ ≤ δ →
        (∀ i σ, ‖(∑ b : n × X.Φ, X.Ω b.2 * X.ι (Z.K.emb X.Φ (I.y i) b * I.v σ b)) ^ w - 1‖ ≤ δ) →
        ‖X.ι (∑ i, series X I.v (fun j => I.ρ (u j ^ I.m)) (I.φ i a) w) - (s' : ℤ) * I.m ^ r * X.ι (basisDeterminant o I.v) * E u a‖ ≤
          ‖X.ι (basisDeterminant o I.v)‖ * C * δ := by
  obtain ⟨s, hs⟩ := prim_stair o
  obtain ⟨c, ev, ps, jp⟩ := (hs.and ((prim_spec X n (r + 1)).and (norm_jet_sub_prim X n (r + 1)))).exists
  refine ⟨c, (-1) ^ r * s, fun N => ?_⟩
  obtain ⟨K, K0, gex⟩ := glob_exact N o
  obtain ⟨P, P0, pol⟩ := exists_poles N o
  have Kj := fun j : ℕ => pow_ne_zero j K0
  have P1 : (P : ℂ_[p]) ≠ 0 := Nat.cast_ne_zero.2 P0
  have pos : 0 < ‖(K : ℂ_[p]) ^ (r + 1) * P‖ := norm_pos_iff.2 (by simp [K0, P0])
  refine ⟨‖(K : ℂ_[p]) ^ (r + 1) * P‖⁻¹, fun G Y D _ _ _ _ _ I => ?_⟩
  have := I.proj
  let A := fun j => StaircaseComplexes.dv (K ^ (r + 1 - j)) fun i => glob X N (I.y i) j
  let B := fun j => StaircaseComplexes.dv (K ^ (r + 1 - j)) fun i => loc X N (I.y i) j
  have pw : ∀ j ≤ r, ∀ x : Cx X n N, K ^ (r + 1 - j) • x = K • K ^ (r + 1 - (j + 1)) • x := fun j h x => by
    rw [← mul_nsmul, ← pow_succ, show r + 1 - (j + 1) + 1 = r + 1 - j by omega]
  have cl : ∀ {v : Y → Cx X n N}, StaircaseComplexes.dV v = 0 → ∀ (m : ℕ) i, dC (m • v i) = 0 := fun {v} h m i => by rw [StaircaseComplexes.cochainDifferential_nsmul, show dC (v i) = 0 from congrFun h i, nsmul_zero]
  have hA : StaircaseComplexes.Exact StaircaseComplexes.dV (StaircaseComplexes.L I) r A := ⟨fun j g v h i => (congrArg (· ∈ glob X N (I.y i) j) (StaircaseComplexes.act_nsmul I g _ _)).mp (act_glob (I.aut g) (I.y_smul g i) (h _)),
    fun j lt v h z => StaircaseComplexes.mem_map (Kj _) fun i => by rw [pw j lt.le]; exact gex _ (I.int i) (I.ne i) j (by omega) _ (h i) (cl z _ i) fun e => by omega⟩
  have hB : StaircaseComplexes.Exact StaircaseComplexes.dV (StaircaseComplexes.L I) r B := ⟨fun j g v h i => (congrArg (· ∈ loc X N (I.y i) j) (StaircaseComplexes.act_nsmul I g _ _)).mp (act_loc (I.aut g) (I.y_smul g i) (h _)),
    fun j lt v h z => StaircaseComplexes.mem_map (Kj _) fun i => loc_exact o (by omega) (by rw [pw j lt.le]; exact nsmul_mem (h i) K) (cl z _ i)⟩
  have dL : ∀ g v, StaircaseComplexes.dV (StaircaseComplexes.L I g v) = StaircaseComplexes.L I g (StaircaseComplexes.dV v) := fun g v => funext fun i => cechDifferential_act (I.aut g)
  have inv : ∀ g, ∀ v ∈ B 0, StaircaseComplexes.eps I (StaircaseComplexes.L I g v) = StaircaseComplexes.eps I v := fun g v h => Fintype.sum_bijective _ (MulAction.bijective g) _ _ fun i => by
    refine nsmul_right_injective (Kj (r + 1)) (?_ : _ • StaircaseComplexes.pr I (act (I.ρ g) (v (g • i))) = _ • StaircaseComplexes.pr I (v (g • i)))
    rw [← map_nsmul, ← map_nsmul, ← StaircaseComplexes.act_nsmul]
    exact (congrArg (prim I.v X.ι) (atNil_act (I.aut g))).trans ((ps N _ _ (I.frame _) _ (atNil_mem (h (g • i)))).2 _ (I.aut g) (I.diag g))
  choose z hz using fun i => StaircaseComplexes.lift (StaircaseComplexes.poles o N (I.y i)) (P • I.φ i) fun a => pol _ (I.int i) (I.ne i) _ (I.mem i a)
  obtain ⟨E, b, bd, alt, b0, bs, kz, es⟩ := StaircaseComplexes.double (StaircaseComplexes.L I) (fun v => funext fun i => cechDifferential_cechDifferential) dL hA hB (fun j v h i => glob_le (h i))
    (fun v h => funext fun i => (nsmul_eq_zero_iff_right (Kj _)).1 ((glob_zero (I.ne i)).le (h i)))
    (fun v h e => funext fun i => (nsmul_eq_zero_iff_right (Kj _)).1 (loc_inj (h i) (cl e _ i) ⟨(o 0).1⟩)) (StaircaseComplexes.eps I) inv I.at0 I.at0_smul I.at0_one (AddMonoidHom.pi z)
    (fun a i => nsmul_mem (hz i a).1 _) (fun a => funext fun i => (hz i a).2.1) (fun g a => StaircaseComplexes.mem_map (Kj _) fun i => by
      have h := hz (g • i) a
      have : (P • I.φ i (g • a), act (I.ρ g) (z (g • i) a)) ∈ StaircaseComplexes.poles o N (I.y i) := ⟨act_glob (I.aut g) (I.y_smul g i) h.1,
        (cechDifferential_act (I.aut g)).trans ((congrArg _ h.2.1).trans (congrFun (map_zero (StaircaseComplexes.L I g)) i)), by rw [funext (I.φ_smul g i a)]; exact h.2.2.act (I.aut g)⟩
      have := sub_mem this (hz i (g • a))
      rw [Prod.mk_sub_mk, AddMonoidHom.nsmul_apply, sub_self] at this
      rw [Nat.add_sub_cancel_left, pow_one]
      exact gex _ (I.int i) (I.ne i) r r.lt_succ_self _ this.1 this.2.1 fun _ => this.2.2)
    fun a e => StaircaseComplexes.mem_map (Kj _) fun i => by
      have h := hz i (K ^ (r + 1 - r) • a)
      rw [map_nsmul (z i), AddMonoidHom.nsmul_apply, ← map_nsmul (I.φ i)] at h
      exact loc_top o rfl h.1 h.2.1 h.2.2 (I.vanishes i _ (by simp [e]))
  refine ⟨fun g => (P : ℂ_[p])⁻¹ • E g, fun g a => ?_, fun g a => ?_, fun g π => by rw [smul_comm, ← alt], fun u hu => ?_⟩
  · obtain ⟨v, h, e⟩ := bd g a
    have : ‖StaircaseComplexes.eps I (K ^ (r + 1) • v)‖ ≤ 1 := IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun i _ => (ps N _ _ (I.frame i) _ (atNil_mem (h i))).1
    rw [← one_div ‖_‖, le_div_iff₀' pos, ← norm_mul]
    rw [map_nsmul, e] at this
    simpa [mul_assoc, P0] using this
  · obtain ⟨e, st, e0, ee⟩ := StaircaseComplexes.power (StaircaseComplexes.L I) dL (A := ⊥) (fun _ g v (h : v = 0) => by rw [h, map_zero]; rfl) hB.1 (StaircaseComplexes.eps I) inv (bs g) I.m
    have key := fun i => ev N _ _ (I.frame i) (fun j => I.ρ (g j ^ I.m)) (fun j => ⟨I.aut _, I.diag _, StaircaseComplexes.fixes I _ i⟩) _ (P • I.φ i I.one)
      (StaircaseComplexes.component I st i 1 (fun _ v (h : v = 0) => congrFun h i) fun _ v h => ⟨_, Kj _, h i⟩) (by rw [one_nsmul, e0, List.map_nil, b0]; exact (hz i _).2.2)
    have key := Fintype.sum_congr _ _ key
    simp only [one_nsmul] at key
    rw [← Finset.mul_sum, ← Finset.sum_mul, ← Finset.mul_sum] at key
    change _ * StaircaseComplexes.eps I (e _) = (_ * ∑ i, X.ι (P • I.φ i I.one 0)) * _ at key
    rw [ee, ← map_sum, ← Finset.smul_sum, map_nsmul, ← List.ofFn_eq_map, List.length_finRange, nsmul_eq_mul, nsmul_eq_mul] at key
    simp only [AddMonoidHom.smul_apply, smul_eq_mul, mul_left_comm _ (P : ℂ_[p])⁻¹, ← Finset.mul_sum, kz]
    rw [inv_mul_eq_iff_eq_mul₀ P1, ← mul_div_assoc, ← mul_div_assoc, eq_div_iff (by simp [I.m_ne])]
    rw [Nat.cast_pow] at key
    rw [show (((-1) ^ r * s : ℤˣ) : ℤ) = ((-1) ^ r * (s : ℤ) : ℂ_[p]) by simp]
    linear_combination (-1) ^ r * I.at0 a * key
  obtain ⟨s', js⟩ := jet_stair o I.v hu fun _ => ⟨I.aut _, I.diag _⟩
  refine ⟨s', fun a a0 ua w δ w3 even det wδ near => ?_⟩
  obtain ⟨f, sf, f0, fe⟩ := es u a a0 ua
  obtain ⟨e, st, e0, ee⟩ := StaircaseComplexes.power (StaircaseComplexes.L I) dL hA.1 hB.1 (StaircaseComplexes.eps I) inv sf I.m
  have last : e (List.finRange r) ∈ B 0 := Nat.sub_self _ ▸ (st _ (.refl _)).1
  have key : ∀ i, ‖(s' : ℤ) * ((K : ℂ_[p]) ^ (r + 1) * P) * X.ι (series X I.v (fun j => I.ρ (u j ^ I.m)) (I.φ i a) w) -
      X.ι (basisDeterminant o I.v) * StaircaseComplexes.pr I (K ^ (r + 1) • e (List.finRange r) i)‖ ≤ ‖X.ι (basisDeterminant o I.v)‖ * δ := fun i => by
    obtain ⟨F, an, eF, val⟩ := js N _ (I.int i) (I.ne i) (fun _ => StaircaseComplexes.fixes I _ i) (K ^ (r + 1) • P • I.φ i a) (nsmul_mem (nsmul_mem (I.mem i a) _) _) 
      (fun M => (I.vanishes i a a0 M).mono fun _ h => by simp [h])
      (fun j x => by
        have := I.φ_smul (u j ^ I.m) i a x
        rw [I.pow_smul, show u j ^ I.m • a = a from (MulAction.stabilizer G a).pow_mem (ua j) _] at this
        simp only [Pi.smul_apply, this]) _
      (StaircaseComplexes.component I st i (K ^ (r + 1)) (fun _ v h => ⟨_, Kj _, h i⟩) fun _ v h => ⟨_, Kj _, h i⟩)
      (by rw [StaircaseComplexes.cochainDifferential_nsmul, e0, show dC (f [] i) = z i a from congrFun f0 i]; exact (nsmul_mem (hz i a) (K ^ (r + 1))).2.2)
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (jp N _ _ (I.frame i) F an (by rw [eF]; exact atNil_mem (last i)) w δ (by omega) wδ (near i)) (norm_nonneg _))
    have lin : ∀ (u : Fin r → GL n k) φ (m : ℕ), series X I.v u (m • φ) w = m * series X I.v u φ w := fun u φ m => by
      simp only [series, Pi.smul_apply]; simp only [nsmul_eq_mul, mul_div_assoc, tsum_mul_left]; ring
    rw [← norm_mul, mul_sub, ← map_mul, val w w3 even det, eF, lin, lin]
    refine congrArg _ (congrArg₂ _ ?_ rfl)
    simp only [map_mul, map_natCast, map_intCast]; rw [Nat.cast_pow]; ring
  have := IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (s := .univ) (mul_nonneg (norm_nonneg _) ((norm_nonneg _).trans wδ)) fun i _ => key i
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← map_sum X.ι] at this
  change ‖_ - _ * StaircaseComplexes.eps I (K ^ (r + 1) • e _)‖ ≤ _ at this
  rw [map_nsmul, ee, fe, List.length_finRange] at this
  rw [mul_right_comm _ _ δ, le_mul_inv_iff₀ pos, ← norm_mul]
  refine le_trans (le_of_eq ?_) this
  generalize X.ι (∑ i, series X I.v _ (I.φ i a) w) = S
  simp only [AddMonoidHom.smul_apply, smul_eq_mul, nsmul_eq_mul]
  rcases Int.units_eq_one_or s' with rfl | rfl
  on_goal 2 => rw [← norm_neg]
  all_goals refine congrArg _ ?_; push_cast; field_simp <;> ring

end ArtinSoluble.C.Zeta.EisensteinKronecker
