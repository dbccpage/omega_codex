import Gln.AnabelianGeometry.ProPGrothendieckConjecture.OrbifoldSurfaceGroups.StatementsCurveGroup
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.SurfaceGroups.UnitriangularGroup
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.SurfaceGroups.DenseGenerators

noncomputable section
namespace ProPGrothendieck.OrbifoldSurfaceGroup
open Multiplicative ProPGrothendieck.CuspidalExtension ProPGrothendieck.MeasureValuedCocycles
variable {p : ℕ} [hp : Fact p.Prime] {g n : ℕ} {P D : Type} [Group P] [TopologicalSpace P] [Pf P] [Group D] [TopologicalSpace D] [Pf D]

theorem to_sep (H : Subgroup D) (K : Set D) (hH : IsCompact (H : Set D)) (hK : IsCompact K) (h : ∀ x ∈ H, x ∉ K) :
    ∃ V : OpenSubgroup D, (∀ x ∈ H, x ∈ V) ∧ ∀ x ∈ V, x ∉ K := by
  have hc : IsCompact ((fun z : D × D => z.1⁻¹ * z.2) '' (H : Set D) ×ˢ K) := (hH.prod hK).image (by fun_prop)
  obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one hc.isClosed.isOpen_compl (by
    rintro ⟨⟨x, y⟩, ⟨hx, hy⟩, e⟩
    obtain rfl : x = y := inv_mul_eq_one.1 e
    exact h _ hx hy)
  refine ⟨⟨H ⊔ N.toSubgroup, Subgroup.isOpen_mono le_sup_right N.isOpen⟩, fun x hx => Subgroup.mem_sup_left hx, fun x hx hk => ?_⟩
  have : x ∈ ((H ⊔ N.toSubgroup : Subgroup D) : Set D) := hx
  rw [Subgroup.mul_normal] at this
  obtain ⟨y, hy, z, hz, rfl⟩ := this
  exact hN hz ⟨(y, y * z), ⟨hy, hk⟩, by simp⟩

theorem to_mem {G : Type} [Group G] (C : Subgroup G) : ∀ {n : ℕ} (f : Fin n → G) (j : Fin n), (List.ofFn f).prod ∈ C → (∀ d, d ≠ j → f d ∈ C) → f j ∈ C
  | 0, _, j, _, _ => j.elim0
  | n + 1, f, j, h, h' => by
    rw [List.ofFn_succ, List.prod_cons] at h
    cases j using Fin.cases with
    | zero => exact (C.mul_mem_cancel_right (C.list_prod_mem fun x hx => by
        obtain ⟨d, rfl⟩ := List.mem_ofFn.1 hx
        exact h' _ (Fin.succ_ne_zero d))).1 h
    | succ j =>
      exact to_mem C (fun d => f d.succ) j ((C.mul_mem_cancel_left (h' 0 (Fin.succ_ne_zero j).symm)).1 h)
        fun d hd => h' _ fun e => hd (Fin.succ_injective _ e)

theorem to_cm (S : ProPGrothendieck.CuspidalExtension.ProPSurfaceGroup p g n P) (φ : P →ₜ* D) (hφ : Function.Surjective φ)
    (h : ∀ x ∈ Set.range S.a ∪ Set.range S.b ∪ Set.range fun i => S.c i (ofAdd 1), ∀ y ∈ Set.range S.a ∪ Set.range S.b ∪ Set.range fun i => S.c i (ofAdd 1),
      Commute (φ x) (φ y)) (x y : D) : Commute x y := by
  have k : ∀ y : D, (∀ x ∈ Set.range S.a ∪ Set.range S.b ∪ Set.range fun i => S.c i (ofAdd 1), Commute (φ x) y) → ∀ x, Commute x y := by
    intro y hy x
    obtain ⟨x, rfl⟩ := hφ x
    have := DFunLike.congr_fun (continuous_hom_ext_of_topological_generators S.dense ((MulAut.conj y).toMonoidHom.comp φ.toMonoidHom) φ.toMonoidHom
      (show Continuous fun x => y * φ x * y⁻¹ by fun_prop) φ.continuous fun a ha =>
        show y * φ a * y⁻¹ = φ a by rw [← (hy a ha).eq]; simp) x
    exact (mul_inv_eq_iff_eq_mul.1 (show y * φ x * y⁻¹ = φ x from this)).symm
  exact k y (fun a ha => (k (φ a) (fun b hb => h b hb a ha) y).symm) x

theorem commute_of_genus_zero_of_two_cusps (S : ProPGrothendieck.CuspidalExtension.ProPSurfaceGroup p 0 n P) (φ : P →ₜ* D) (hφ : Function.Surjective φ)
    (h : ∀ c c' d, c ≠ c' → d ≠ c → d ≠ c' → φ (S.c c (ofAdd 1)) ≠ 1 → φ (S.c c' (ofAdd 1)) ≠ 1 → φ (S.c d (ofAdd 1)) = 1) (x y : D) : Commute x y := by
  refine to_cm S φ hφ ?_ x y
  rintro _ ((⟨i, -⟩ | ⟨i, -⟩) | ⟨c, rfl⟩) _ ((⟨j, -⟩ | ⟨j, -⟩) | ⟨c', rfl⟩) <;> try (first | exact i.elim0 | exact j.elim0)
  by_cases e : c = c'
  · rw [e]
  by_cases e1 : φ (S.c c (ofAdd 1)) = 1
  · simp only [e1, Commute.one_left]
  by_cases e2 : φ (S.c c' (ofAdd 1)) = 1
  · simp only [e2, Commute.one_right]
  have o := congrArg φ S.one
  rw [CuspidalExtension.rel, List.ofFn_zero, List.prod_nil, one_mul, map_list_prod, List.map_ofFn, map_one φ] at o
  refine (Subgroup.mem_centralizer_singleton_iff.1 (to_mem (Subgroup.centralizer {φ (S.c c' (ofAdd 1))}) _ c (o ▸ one_mem _) fun d hd => ?_))
  by_cases e3 : d = c'
  · exact Subgroup.mem_centralizer_singleton_iff.2 (by rw [e3]; rfl)
  · rw [Function.comp_apply, h c c' d e hd e3 e1 e2]; exact one_mem _

theorem to_hyp (S : ProPGrothendieck.CuspidalExtension.ProPSurfaceGroup p g n P) (φ : P →ₜ* D) (hφ : Function.Surjective φ) (h : ∃ x y : D, ¬ Commute x y) : 2 < 2 * g + n := by
  obtain ⟨x, y, h⟩ := h
  by_contra k
  refine h ?_
  obtain rfl | ⟨rfl, rfl⟩ : g = 0 ∨ g = 1 ∧ n = 0 := by omega
  · exact commute_of_genus_zero_of_two_cusps S φ hφ (fun c c' d _ _ _ => by omega) x y
  have o : Commute (S.a 0) (S.b 0) := by
    have o := S.one
    simp only [CuspidalExtension.rel, List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one] at o
    exact commutatorElement_eq_one_iff_commute.1 o
  refine to_cm S φ hφ ?_ x y
  rintro _ ((⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨c, -⟩) _ ((⟨j, rfl⟩ | ⟨j, rfl⟩) | ⟨c', -⟩) <;> try (first | exact c.elim0 | exact c'.elim0)
  all_goals
    rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
    try first | exact o.map φ | exact o.symm.map φ

omit [Pf P] in
theorem to_one (c : Multiplicative ℤ_[p] →ₜ* P) (φ : P →ₜ* D) {s t : ℤ_[p]} (h : φ (c (ofAdd s)) = 1) (d : s ∣ t) : φ (c (ofAdd t)) = 1 := by
  obtain ⟨r, rfl⟩ := d
  have := map_apply_ofAdd_eq_conj_of_one c (φ.comp c) 1 continuous_const s 1 (by simpa using h.symm) r
  simpa using this.symm

omit [Pf P] [Pf D] in
theorem to_kill {S : ProPGrothendieck.CuspidalExtension.ProPSurfaceGroup p g n P} {φ : P →ₜ* D} {a : Fin n → ℤ_[p]} (h : IsCuspPowerQuotient S φ a) (i : Fin n) : φ (S.c i (ofAdd (a i))) = 1 := by
  have : S.c i (ofAdd (a i)) ∈ (φ.toMonoidHom.ker : Set P) := h.2 ▸ subset_closure (Subgroup.subset_normalClosure ⟨i, rfl⟩)
  exact this

private def heisenbergCentreHom {R : Type} [CommRing R] : Multiplicative R →* czH R := ⟨⟨fun r => ⟨0, 0, toAdd r⟩, rfl⟩, fun a b => by ext <;> simp [unitriangular_mul_def]⟩

omit [Pf P] in
theorem to_wt {S : ProPGrothendieck.CuspidalExtension.ProPSurfaceGroup p g n P} {φ : P →ₜ* D} {a : Fin n → ℤ_[p]} (h : IsCuspPowerQuotient S φ a) (e : Fin n → ℤ_[p]) (he : ∀ d, φ (S.c d (ofAdd 1)) = 1 → e d = 0)
    (hg : g = 0 → ∑ d, e d = 0) {b b' : Fin n} {s s' : ℤ_[p]} (hc : IsConj (φ (S.c b (ofAdd s))) (φ (S.c b' (ofAdd s')))) :
    PadicInt.toZModPow 1 (e b * s) = PadicInt.toZModPow 1 (e b' * s') := by
  have : NeZero (p ^ 1) := ⟨pow_ne_zero _ hp.out.ne_zero⟩
  have : Finite (czH (ZMod (p ^ 1))) := Finite.of_equiv _ (tripleCoordinateEquiv _).symm
  have hP : IsPGroup p (czH (ZMod (p ^ 1))) := IsPGroup.of_card (n := 1 + (1 + 1)) (by
    rw [Nat.card_congr (tripleCoordinateEquiv _), Nat.card_prod, Nat.card_prod, Nat.card_zmod, pow_add, pow_add])
  let : TopologicalSpace (czH (ZMod (p ^ 1))) := ⊥
  have : DiscreteTopology (czH (ZMod (p ^ 1))) := ⟨rfl⟩
  let Z : Multiplicative ℤ_[p] →ₜ* czH (ZMod (p ^ 1)) := ⟨heisenbergCentreHom.comp (PadicInt.toZModPow 1).toAddMonoidHom.toMultiplicative,
    (((isLocallyConstant_toZModPow₉ 1).comp_continuous continuous_toAdd).comp fun c : ZMod (p ^ 1) => heisenbergCentreHom (ofAdd c)).continuous⟩
  have hZ : ∀ r, Z (ofAdd r) = ⟨0, 0, PadicInt.toZModPow 1 r⟩ := fun _ => rfl
  have pr : (List.ofFn fun d => Z (ofAdd (e d))).prod = Z (ofAdd (∑ d, e d)) := by
    rw [ofAdd_sum, ← List.prod_ofFn, map_list_prod, List.map_ofFn]; rfl
  obtain ⟨t, ht, tc⟩ : ∃ t : P →* czH (ZMod (p ^ 1)), IsLocallyConstant t ∧ ∀ d, t (S.c d (ofAdd 1)) = Z (ofAdd (e d)) := by
    cases g with
    | zero =>
      obtain ⟨t, ⟨h1, -, -, h4⟩, -⟩ := S.univ _ hP 1 1 (fun d => Z (ofAdd (e d))) (by rw [CuspidalExtension.rel, pr, hg rfl]; simp)
      exact ⟨t, h1, h4⟩
    | succ g =>
      obtain ⟨t, ⟨h1, -, -, h4⟩, -⟩ := S.univ _ hP (fun _ => ⟨0, 1, 0⟩)
        (Fin.cons (α := fun _ => czH (ZMod (p ^ 1))) ⟨PadicInt.toZModPow 1 (∑ d, e d), 0, 0⟩ 1) (fun d => Z (ofAdd (e d))) (by
        rw [CuspidalExtension.rel, pr, hZ, List.ofFn_succ]
        simp only [Fin.cons_succ, Fin.cons_zero, Pi.one_apply, mul_one, mul_inv_cancel, inv_one, List.ofFn_const, List.prod_cons, List.prod_replicate, one_pow]
        simp [unitriangular_mul_def, unitriangular_inv_def, unitriangular_one_def])
      exact ⟨t, h1, h4⟩
  have tp : ∀ d r, t (S.c d (ofAdd r)) = Z (ofAdd (e d * r)) := fun d r => by
    simpa using map_apply_ofAdd_eq_conj_of_one (S.c d) Z t ht.continuous (e d) 1 (by simpa using tc d) r
  have kt : ∀ x, φ x = 1 → t x = 1 := fun x hx => by
    have : x ∈ (φ.toMonoidHom.ker : Set P) := hx
    rw [h.2] at this
    refine closure_minimal (t := t.ker) (Subgroup.normalClosure_le_normal ?_) (ht.isClosed_fiber 1) this
    rintro _ ⟨d, rfl⟩
    change t _ = 1
    rw [tp]
    by_cases hu : IsUnit (a d)
    · rw [he d (to_one _ _ (to_kill h d) hu.dvd)]; simp
    · obtain ⟨r, hr⟩ := (PadicInt.norm_lt_one_iff_dvd _).1 (PadicInt.mem_nonunits.1 hu)
      have h0 : ((p ^ 1 : ℕ) : ZMod (p ^ 1)) = 0 := ZMod.natCast_self _
      rw [Nat.cast_pow, pow_one (p : ZMod (p ^ 1))] at h0
      rw [hZ, hr, map_mul, map_mul, map_natCast, h0]; simp [unitriangular_one_def]
  obtain ⟨y, hy⟩ := isConj_iff.1 hc
  obtain ⟨y, rfl⟩ := h.1 y
  have := kt (y * S.c b (ofAdd s) * y⁻¹ * (S.c b' (ofAdd s'))⁻¹) (by simp only [map_mul, map_inv, hy, mul_inv_cancel])
  simp only [map_mul, map_inv, tp, hZ, unitriangular_mul_def, unitriangular_inv_def, unitriangular_one_def] at this
  have := congrArg czH.z this
  simp only [map_mul]
  linear_combination this

theorem to_two {S : ProPGrothendieck.CuspidalExtension.ProPSurfaceGroup p g n P} {φ : P →ₜ* D} {a : Fin n → ℤ_[p]} (h : IsCuspPowerQuotient S φ a) (hn : ∃ x y : D, ¬ Commute x y) {b b' : Fin n} {s s' : ℤ_[p]}
    (hs : IsUnit s) (h1 : φ (S.c b (ofAdd 1)) ≠ 1) (hc : IsConj (φ (S.c b (ofAdd s))) (φ (S.c b' (ofAdd s')))) : b = b' := by
  by_contra hb
  have k : PadicInt.toZModPow 1 s ≠ 0 := by
    have : Fact (1 < p ^ 1) := ⟨by simpa using hp.out.one_lt⟩
    exact (hs.map _).ne_zero
  cases g with
  | succ g =>
    have := to_wt h (Pi.single b 1) (fun d hd => Pi.single_eq_of_ne (by rintro rfl; exact h1 hd) _) (by simp) hc
    exact k (by simpa [Ne.symm hb] using this)
  | zero =>
    obtain ⟨d, d1, d2, d3⟩ : ∃ d, d ≠ b ∧ d ≠ b' ∧ φ (S.c d (ofAdd 1)) ≠ 1 := by
      by_contra! H
      obtain ⟨x, y, hn⟩ := hn
      refine hn (commute_of_genus_zero_of_two_cusps S φ h.1 (fun c c' d e1 e2 e3 e4 e5 => ?_) x y)
      have := H c; have := H c'; have := H d
      grind
    have := to_wt h (Pi.single b 1 - Pi.single d 1) (fun c hd => by
      rw [Pi.sub_apply, Pi.single_eq_of_ne (by rintro rfl; exact h1 hd), Pi.single_eq_of_ne (by rintro rfl; exact d3 hd), sub_zero]) (by simp) hc
    exact k (by simpa [Ne.symm hb, d1.symm, d2.symm] using this)
end ProPGrothendieck.OrbifoldSurfaceGroup
