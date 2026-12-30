import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.SectionOne.Part05

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions
open Multiplicative PadicInt Function ProPGrothendieck.CuspidalExtension
open ProPGrothendieck.MeasureValuedCocycles (Pf)
variable {p : ℕ} [Fact p.Prime] {D : Type} [Group D] [TopologicalSpace D] {Λ : D →* Multiplicative ℤ_[p]}
omit [TopologicalSpace D] in
theorem character_conj_eq_self (a b : D) : Λ (a * b * a⁻¹) = Λ b := by rw [map_mul, map_mul, map_inv, mul_inv_cancel_comm]
theorem l3_cm (φ : Multiplicative ℤ_[p] →ₜ* D) (x : D) (m : ℕ) (t) : (x * φ (ofAdd 1) ^ m) * φ t * (x * φ (ofAdd 1) ^ m)⁻¹ = x * φ t * x⁻¹ := by
  have : φ (ofAdd 1) ^ m * φ t * (φ (ofAdd 1) ^ m)⁻¹ = φ t := by rw [← map_pow, ← map_mul, mul_comm, map_mul, mul_inv_cancel_right]
  calc _ = x * (φ (ofAdd 1) ^ m * φ t * (φ (ofAdd 1) ^ m)⁻¹) * x⁻¹ := by group
    _ = _ := by rw [this]
theorem preimage_conj_mark_eq_range_of_pow (φ : Multiplicative ℤ_[p] →ₜ* D) (hφ : ∀ t : ℤ_[p], (p : ℤ_[p]) ∣ toAdd (Λ (φ (ofAdd t))) → (p : ℤ_[p]) ∣ t) (c : Multiplicative ℤ_[p] → l3_N Λ) (g : D)
    (hc : ∀ t, (c t : D) = g * φ (ofAdd (p * toAdd t)) * g⁻¹) (d : l3_N Λ) :
    (l3_N Λ).subtype ⁻¹' (Set.range fun t => (d.1 * g) * φ t * (d.1 * g)⁻¹) = Set.range fun t => d * c t * d⁻¹ := by
  ext x
  constructor
  · rintro ⟨t, ht⟩
    have ht' : (d.1 * g) * φ t * (d.1 * g)⁻¹ = x.1 := ht
    have h := x.2
    rw [l3_mem, ← ht', character_conj_eq_self] at h
    obtain ⟨s, hs⟩ := hφ (toAdd t) h
    refine ⟨ofAdd s, Subtype.ext ?_⟩
    show d.1 * (c (ofAdd s) : D) * d.1⁻¹ = x.1
    rw [hc, toAdd_ofAdd, ← hs, ofAdd_toAdd, ← ht']
    group
  · rintro ⟨t, rfl⟩
    refine ⟨ofAdd (p * toAdd t), ?_⟩
    show _ = d.1 * (c t : D) * d.1⁻¹
    rw [hc]
    group
theorem preimage_conj_mark_eq_range_of_mem_ker (φ : Multiplicative ℤ_[p] →ₜ* D) (c : Multiplicative ℤ_[p] → l3_N Λ) (g : D) (hc : ∀ t, (c t : D) = g * φ t * g⁻¹) (d : l3_N Λ) :
    (l3_N Λ).subtype ⁻¹' (Set.range fun t => (d.1 * g) * φ t * (d.1 * g)⁻¹) = Set.range fun t => d * c t * d⁻¹ := by
  ext x
  constructor
  · rintro ⟨t, ht⟩
    have ht' : (d.1 * g) * φ t * (d.1 * g)⁻¹ = x.1 := ht
    refine ⟨t, Subtype.ext ?_⟩
    show d.1 * (c t : D) * d.1⁻¹ = x.1
    rw [hc, ← ht']
    group
  · rintro ⟨t, rfl⟩
    refine ⟨t, ?_⟩
    show _ = d.1 * (c t : D) * d.1⁻¹
    rw [hc]
    group
theorem character_values_on_three_marks (T : CuspidalExtension.ProPSurfaceGroup p 0 3 D) (z : Fin 3) (c : Continuous Λ) (hA : Λ (T.c (z.succAbove 0) (ofAdd 1)) = ofAdd 1) (hB : Λ (T.c (z.succAbove 1) (ofAdd 1)) = 1) {g : D}
    (R : T.c (z.succAbove 1) (ofAdd 1) * T.c (z.succAbove 0) (ofAdd 1) = g * (T.c z (ofAdd 1))⁻¹ * g⁻¹) :
    (∀ t, toAdd (Λ (T.c (z.succAbove 0) (ofAdd t))) = t) ∧ (∀ t, toAdd (Λ (T.c (z.succAbove 1) (ofAdd t))) = 0) ∧ ∀ t, toAdd (Λ (T.c z (ofAdd t))) = -t := by
  refine ⟨fun t => by rw [l3_val c, hA, toAdd_ofAdd, mul_one], fun t => by rw [l3_val c, hB, toAdd_one, mul_zero], fun t => ?_⟩
  have := congrArg Λ R
  rw [character_conj_eq_self, map_mul, hA, hB, map_inv, one_mul] at this
  rw [l3_val c, ← inv_eq_iff_eq_inv.2 this, toAdd_inv, toAdd_ofAdd]
  ring
theorem l3_cov [Pf D] (T : CuspidalExtension.ProPSurfaceGroup p 0 3 D) (z : Fin 3) (c : Continuous Λ) (hA : Λ (T.c (z.succAbove 0) (ofAdd 1)) = ofAdd 1) (hB : Λ (T.c (z.succAbove 1) (ofAdd 1)) = 1) {l : ℕ} (hp : p = l + 2) :
    ∃ T' : CuspidalExtension.ProPSurfaceGroup p 0 (l + 3 + 1) (l3_N Λ), (∀ k : Fin (l + 3 + 1), k.1 < p → ∀ t, (T'.c k t : D) = T.c (z.succAbove 0) (ofAdd 1) ^ k.1 * T.c (z.succAbove 1) t * (T.c (z.succAbove 0) (ofAdd 1) ^ k.1)⁻¹) ∧
      (∀ k : Fin (l + 3 + 1), k.1 = p → ∀ t, (T'.c k t : D) = T.c (z.succAbove 0) (ofAdd (p * toAdd t))) ∧ CuspGroups₄ T' = ((l3_N Λ).subtype ⁻¹' ·) '' CuspGroups₄ T := by
  obtain ⟨g, R⟩ := l3_rot (fun i => T.c i (ofAdd 1)) (by have := T.one; rwa [AbsoluteGenusZero.l0_rel] at this) z
  obtain ⟨vA, vB, vZ⟩ := character_values_on_three_marks T z c hA hB R
  obtain ⟨T', s1, s2, s3⟩ := exists_surfaceGroup_on_open_kernel (l3_open c) T.pro (T.c (z.succAbove 0)) (T.c (z.succAbove 1)) (T.c z) g (l3_fN T z c hA hB) R (fun t => by rw [l3_mem, vA]; exact dvd_mul_right _ _)
    (fun k t => by rw [l3_mem, character_conj_eq_self, vB]; exact dvd_zero _) (fun t => by rw [l3_mem, character_conj_eq_self, vZ]; exact (dvd_mul_right _ _).neg_right) hp
  refine ⟨T', s1, s2, ?_⟩
  have e0 : (l3_N Λ).subtype ⁻¹' {1} = {1} := by ext x; simp
  have eA := fun (i : Fin (l + 3 + 1)) (h : i.1 = p) => preimage_conj_mark_eq_range_of_pow (Λ := Λ) (T.c (z.succAbove 0)) (fun t h => by rwa [vA] at h) (T'.c i) 1 (fun t => by rw [s2 i h, one_mul, inv_one, mul_one])
  have eZ := fun (i : Fin (l + 3 + 1)) (h : i.1 = p + 1) => preimage_conj_mark_eq_range_of_pow (Λ := Λ) (T.c z) (fun t h => by rwa [vZ, dvd_neg] at h) (T'.c i) g (s3 i h)
  have eB := fun (i : Fin (l + 3 + 1)) (h : i.1 < p) => preimage_conj_mark_eq_range_of_mem_ker (Λ := Λ) (T.c (z.succAbove 1)) (T'.c i) _ (s1 i h)
  apply Set.Subset.antisymm
  · rintro H (rfl | ⟨i, q, rfl⟩)
    · exact ⟨{1}, Or.inl rfl, e0⟩
    rcases lt_trichotomy i.1 p with h | h | h
    · exact ⟨_, Or.inr ⟨_, _, rfl⟩, eB i h q⟩
    · exact ⟨_, Or.inr ⟨_, _, rfl⟩, eA i h q⟩
    · exact ⟨_, Or.inr ⟨_, _, rfl⟩, eZ i (by have := i.2; omega) q⟩
  rintro _ ⟨H, rfl | ⟨j, q, rfl⟩, rfl⟩
  · exact Or.inl e0
  right
  by_cases hj : j = z
  · obtain ⟨m, -, hm⟩ := l3_dec (toAdd (Λ g) - toAdd (Λ q))
    obtain ⟨d, hd, rfl⟩ : ∃ d ∈ l3_N Λ, q = d * g * T.c z (ofAdd 1) ^ m := ⟨q * (T.c z (ofAdd 1) ^ m)⁻¹ * g⁻¹, by
      rw [l3_mem, ← padicLine_natCast_eq_pow, map_mul Λ, map_mul Λ, map_inv Λ, map_inv Λ, toAdd_mul, toAdd_mul, toAdd_inv, toAdd_inv, vZ]
      convert hm.neg_right using 1
      ring, by group⟩
    refine ⟨⟨p + 1, by omega⟩, ⟨d, hd⟩, Eq.trans ?_ (eZ _ rfl ⟨d, hd⟩)⟩
    simp only [hj, l3_cm]
  obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hj
  obtain ⟨m, lt, hm⟩ := l3_dec (toAdd (Λ q))
  obtain ⟨d, hd, rfl⟩ : ∃ d ∈ l3_N Λ, q = d * T.c (z.succAbove 0) (ofAdd 1) ^ m := ⟨q * (T.c (z.succAbove 0) (ofAdd 1) ^ m)⁻¹, by
    rwa [l3_mem, ← padicLine_natCast_eq_pow, map_mul, map_inv, toAdd_mul, toAdd_inv, vA, ← sub_eq_add_neg], by group⟩
  obtain rfl | rfl : k = 0 ∨ k = 1 := by fin_cases k <;> simp
  · refine ⟨⟨p, by omega⟩, ⟨d, hd⟩, Eq.trans ?_ (eA _ rfl ⟨d, hd⟩)⟩
    simp only [l3_cm, mul_one]
  · exact ⟨⟨m, by omega⟩, ⟨d, hd⟩, eB ⟨m, by omega⟩ lt ⟨d, hd⟩⟩
theorem l3_holds : L3 := by
  intro p _ n P _ _ _ S l D _ _ _ Y O H
  obtain _ | l := l
  swap
  · exact ⟨l, D, _, _, ‹_›, Y, O, MonoidHom.id D, H, Topology.IsOpenEmbedding.id, rfl, by simp, exists_not_commute_of_genus_zero_surfaceGroup (n := l + 1) Y.T⟩
  obtain ⟨ly, mi, ga, inj, c, o, co, hc, ho⟩ := H
  have k := (AbsoluteGenusZero.layersGenusZero_holds p n P S O ly).2.1
  have t : ¬ AbsoluteGenusZero.SameCuspClass O (Y.a 0) o := fun h => ho 0 h.symm
  have tp : AbsoluteGenusZero.ThreeDistinctCuspClasses O (Y.a 0) o (Y.a 1) := ⟨t, fun h => absurd (inj _ _ h) (by decide), fun h => ho 1 h.symm⟩
  have q := k.ps (Y.a 0) o
  let Λ₀ : D →* Multiplicative ℤ_[p] := MonoidHom.mk' (fun d => ofAdd (AbsoluteGenusZero.ps O (Y.a 0) o (Y.i d))) fun x y => by rw [map_mul, q.2.1 _ (mi x) _ (mi y), ofAdd_add]
  let Λ : D →* Multiplicative ℤ_[p] := MonoidHom.mk' (fun d => ofAdd (Y.u.1 * AbsoluteGenusZero.ps O (Y.a 0) o (Y.i d))) fun x y => by rw [map_mul Y.i, q.2.1 _ (mi x) _ (mi y), mul_add, ofAdd_add]
  have c0 := q.1.comp_continuous Y.i.continuous_toFun mi
  have cΛ : Continuous Λ := continuous_ofAdd.comp (continuous_const.mul c0)
  have v : ∀ j, Λ (Y.T.c (Y.z.succAbove j) (ofAdd 1)) = ofAdd (AbsoluteGenusZero.dv O (Y.a 0) o (Y.a j)) := fun j => by
    rw [← q.2.2, ga]
    exact congrArg ofAdd (l3_val (Λ := Λ₀) (continuous_ofAdd.comp c0) _ _).symm
  have hA : Λ (Y.T.c (Y.z.succAbove 0) (ofAdd 1)) = ofAdd 1 := by rw [v]; simp [AbsoluteGenusZero.dv, t, AbsoluteGenusZero.SameCuspClass.rfl]
  obtain ⟨l, hp⟩ : ∃ l, p = l + 2 := ⟨p - 2, by have := (Fact.out : p.Prime).two_le; omega⟩
  obtain ⟨T', s1, s2, ik⟩ := l3_cov Y.T Y.z cΛ hA (by rw [v, tp.dv]; rfl) hp
  have op := l3_open (p := p) cΛ
  have pf : Pf (l3_N Λ) := have := isCompact_iff_compactSpace.1 ((l3_N Λ).isClosed_of_isOpen op).isCompact; {}
  have mm : ∀ d, d ∈ l3_N Λ ↔ (p : ℤ_[p]) ^ 1 ∣ AbsoluteGenusZero.ps O (Y.a 0) o (Y.i d) := fun d => by rw [pow_one]; exact Units.dvd_mul_left
  obtain ⟨A, eA⟩ : ∃ A, A = Y.T.c (Y.z.succAbove 0) (ofAdd 1) := ⟨_, rfl⟩
  obtain ⟨a, a1, a0⟩ : ∃ a : Fin (l + 3) → AbsoluteGenusZero.Cusp₂ S, (∀ j, j.1 < p → a j = Y.i (A ^ j.1) • Y.a 1) ∧ ∀ j, ¬ j.1 < p → a j = Y.a 0 :=
    ⟨fun j => if j.1 < p then Y.i (A ^ j.1) • Y.a 1 else Y.a 0, fun j h => if_pos h, fun j h => if_neg h⟩
  have cl : ∀ d, AbsoluteGenusZero.SameCuspClass O (Y.i d • Y.a 1) (Y.a 1) := fun d => ⟨_, mi d, rfl⟩
  have off : ∀ x, Y.IsLeafCusp O x → ∀ j, ¬ AbsoluteGenusZero.SameCuspClass (AbsoluteGenusZero.sb O (Y.a 0) o 1) x (a j) := fun x hx j h => by
    have h := h.mono (AbsoluteGenusZero.coveringSubgroup_le 1)
    by_cases w : j.1 < p
    · rw [a1 j w] at h; exact hx 1 (h.trans (cl _))
    · rw [a0 j w] at h; exact hx 0 h
  refine ⟨l, l3_N Λ, _, _, pf, ⟨T', Y.i.comp ⟨(l3_N Λ).subtype, continuous_subtype_val⟩, Y.inj.comp Subtype.val_injective, Fin.last _, a, Y.u⟩, AbsoluteGenusZero.sb O (Y.a 0) o 1, (l3_N Λ).subtype,
    ⟨ly.step 1 t, fun d => (k.mem _ _ _ _).2 ⟨mi _, (mm _).1 d.2⟩, fun j => ?_, fun i j h => ?_, c, o, fun h => co (h.mono (AbsoluteGenusZero.coveringSubgroup_le 1)), off c hc, off o ho⟩,
    op.isOpenEmbedding_subtypeVal, rfl, ik, exists_not_commute_of_genus_zero_surfaceGroup (n := l + 1) T'⟩
  · show AbsoluteGenusZero.gn _ (a j) = Y.i (T'.c ((Fin.last _).succAbove j) (ofAdd Y.u.1) : D)
    rw [Fin.succAbove_last]
    by_cases w : j.1 < p
    · rw [a1 j w, (k.ram _ _ 1 t _).1 (tp.cl (cl _)), AbsoluteGenusZero.cuspGenerator_smul_eq_conj (mi _), ga, s1 j.castSucc w, eA, map_mul Y.i, map_mul Y.i, map_inv Y.i]
      rfl
    · rw [a0 j w, ((k.ram _ _ 1 t _).2 fun x => x.2.1 .rfl).1, ga, s2 j.castSucc (by have := j.2; simp only [Fin.val_castSucc]; omega), pow_one, ← map_pow, ← map_pow, ← ofAdd_nsmul, nsmul_eq_mul]
      rfl
  have h : AbsoluteGenusZero.SameCuspClass (AbsoluteGenusZero.sb O (Y.a 0) o 1) (a i) (a j) := h
  have h' := h.mono (AbsoluteGenusZero.coveringSubgroup_le 1)
  by_cases w : i.1 < p <;> by_cases w' : j.1 < p
  · rw [a1 i w, a1 j w', show Y.i (A ^ i.1) • Y.a 1 = Y.i (A ^ i.1 * (A ^ j.1)⁻¹) • Y.i (A ^ j.1) • Y.a 1 by rw [← mul_smul, ← map_mul, inv_mul_cancel_right], k.sameCuspClass_smul_iff_pow_dvd (tp.cl (cl _)) 1 (mi _), ← mm, l3_mem,
      map_mul Λ, map_inv Λ, map_pow Λ, map_pow Λ, eA, hA] at h
    have e : (p : ℤ_[p]) ^ 1 ∣ ((i.1 - j.1 : ℤ) : ℤ_[p]) := by simpa [sub_eq_add_neg] using h
    rw [pow_p_dvd_int_iff] at e
    exact Fin.ext (Nat.ModEq.eq_of_lt_of_lt (Nat.modEq_iff_dvd.2 (by simpa using e)) w' w).symm
  · rw [a1 i w, a0 j w'] at h'; exact absurd ((cl _).symm.trans h') tp.2.1
  · rw [a0 i w, a1 j w'] at h'; exact absurd ((cl _).symm.trans h'.symm) tp.2.1
  · exact Fin.ext (by have := i.2; have := j.2; omega)
theorem l3_of : L3 := l3_holds
end ProPGrothendieck.MotivicMarkedExtensions
