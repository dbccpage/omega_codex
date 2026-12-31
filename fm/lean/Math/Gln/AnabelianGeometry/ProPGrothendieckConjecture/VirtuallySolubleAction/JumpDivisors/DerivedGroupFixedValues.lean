import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.Logarithms.SolubleDerivedLength

noncomputable section
namespace ProPGrothendieck.VirtuallySolubleAction
open Module Polynomial Filter Topology
section
variable {K Γ H H' : Type} [Field K] [Group Γ] [AddCommGroup H] [Module K H] [AddCommGroup H'] [Module K H'] (ρ : Representation K Γ H) {Y : Submodule K H}
theorem asAlgebraHom_sub_augmentation_smul_mem {v : H} (h : ∀ g, ρ g v - v ∈ Y) (a : MonoidAlgebra K Γ) : ρ.asAlgebraHom a v - MonoidAlgebra.lift K K Γ 1 a • v ∈ Y := by
  induction a using MonoidAlgebra.induction_on with
  | of g => simpa using h g
  | add a b s t => convert add_mem s t using 1; simp only [map_add, LinearMap.add_apply, add_smul]; abel
  | smul r a s => convert Y.smul_mem r s using 1; simp [smul_sub, mul_smul]
theorem exists_augmentation_zero_asAlgebraHom_fixes (st : ∀ g v, ρ g v - v ∈ Y) (h : ∀ S ≤ Y, (∀ g, ∀ v ∈ S, ρ g v ∈ S) → S ≤ .span K {d | ∃ g, ∃ c ∈ S, d = ρ g c - c}) (T : Finset H) (m : ∀ w ∈ T, w ∈ Y) :
    ∃ b, MonoidAlgebra.lift K K Γ 1 b = 0 ∧ ∀ w ∈ T, ρ.asAlgebraHom b w = w := by
  classical
  induction T using Finset.induction with
  | empty => exact ⟨0, by simp⟩
  | insert w T _ ih =>
    rw [Finset.forall_mem_insert] at m
    obtain ⟨b, b0, b1⟩ := ih m.2
    let ev (w : H) : MonoidAlgebra K Γ →ₗ[K] H := (LinearMap.applyₗ w).comp ρ.asAlgebraHom.toLinearMap
    let L := ⨅ u ∈ T, LinearMap.ker (ev u)
    have mL : ∀ a, a ∈ L ↔ ∀ u ∈ T, ρ.asAlgebraHom a u = 0 := fun a => by simp [L, ev]
    have lm : ∀ c, ∀ a ∈ L, c * a ∈ L := fun c a o => (mL _).2 fun u k => by rw [map_mul, End.mul_apply, (mL a).1 o u k, map_zero]
    obtain ⟨c, ⟨c1, c2⟩, c3⟩ : ev w (1 - b) ∈ (L ⊓ LinearMap.ker (MonoidAlgebra.lift K K Γ 1).toLinearMap).map (ev w) := by
      refine (h (L.map (ev w)) ?_ ?_).trans (Submodule.span_le.2 ?_) (Submodule.mem_map_of_mem ((mL _).2 fun u k => by simp [b1 u k]))
      · rintro _ ⟨a, -, rfl⟩
        simpa [ev] using add_mem (asAlgebraHom_sub_augmentation_smul_mem ρ (fun g => st g w) a) (Y.smul_mem (MonoidAlgebra.lift K K Γ 1 a) m.1)
      · rintro g _ ⟨a, o, rfl⟩
        exact ⟨_, lm (.single g 1) a o, by simp [ev]⟩
      · rintro _ ⟨g, _, ⟨a, o, rfl⟩, rfl⟩
        exact ⟨_, ⟨lm (.single g 1 - 1) a o, by simp⟩, by simp [ev]⟩
    refine ⟨b + c, by rw [map_add, b0, zero_add]; exact c2, Finset.forall_mem_insert .. |>.2 ⟨?_, fun u k => by simp [b1 u k, (mL c).1 c1 u k]⟩⟩
    simpa [ev, eq_sub_iff_add_eq'] using c3
theorem fixed_vector_eq_zero_of_character_eq [CharZero K] [FiniteDimensional K H] [FiniteDimensional K H'] (ρ' : Representation K Γ H') {Y' : Submodule K H'} (tr : ∀ g, LinearMap.trace K _ (ρ g) = LinearMap.trace K _ (ρ' g))
    (st : ∀ g v, ρ g v - v ∈ Y) (st' : ∀ g v, ρ' g v - v ∈ Y') (r : finrank K Y = finrank K Y') (h : ∀ S ≤ Y, (∀ g, ∀ v ∈ S, ρ g v ∈ S) → S ≤ .span K {d | ∃ g, ∃ c ∈ S, d = ρ g c - c})
    {v} (m : v ∈ Y') (f : ∀ g, ρ' g v = v) : v = 0 := by
  obtain ⟨T, t⟩ := IsNoetherian.noetherian Y
  obtain ⟨b, b0, b1⟩ := exists_augmentation_zero_asAlgebraHom_fixes ρ st h T fun w o => t ▸ Submodule.subset_span o
  have t1 : ∀ a, LinearMap.trace K _ (ρ.asAlgebraHom a) = LinearMap.trace K _ (ρ'.asAlgebraHom a) := fun a => by
    induction a using MonoidAlgebra.induction_on with
    | of g => simpa using tr g
    | add a b s t => simp [s, t]
    | smul r a s => simp [s]
  have P : LinearMap.IsProj Y (ρ.asAlgebraHom b) := ⟨fun u => by simpa [b0] using asAlgebraHom_sub_augmentation_smul_mem ρ (st · u) b, fun u o => LinearMap.eqOn_span (g := .id) b1 (t ▸ o)⟩
  have i1 : ∀ u, ρ'.asAlgebraHom b u ∈ Y' := fun u => by simpa [b0] using asAlgebraHom_sub_augmentation_smul_mem ρ' (st' · u) b
  have i2 : ρ'.asAlgebraHom b v = 0 := by simpa [b0] using asAlgebraHom_sub_augmentation_smul_mem ρ' (Y := ⊥) (fun g => by simp [f]) b
  obtain ⟨ν, n1, n2⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd _ (ρ'.asAlgebraHom b).charpoly_monic.ne_zero 1
  generalize rootMultiplicity (1 : K) _ = k at n1
  obtain ⟨u, w, e⟩ : IsCoprime (X * ν) ((X - C 1) ^ (k + 1)) := (IsCoprime.mul_left ⟨1, -1, by simp⟩ ((irreducible_X_sub_C 1).coprime_iff_not_dvd.2 n2).symm).pow_right
  have e1 : (u * ν).eval 1 = 1 := by simpa using congrArg (eval 1) e
  have q : ∀ s : K[X], aeval (ρ.asAlgebraHom b) (X * s) = s.eval 1 • ρ.asAlgebraHom b := fun s => by
    induction s using Polynomial.induction_on' with
    | add _ _ s t => simp only [mul_add, map_add, s, t, eval_add, add_smul]
    | monomial n a => rw [X_mul_monomial, aeval_monomial, P.isIdempotentElem.pow_succ_eq, eval_monomial, Algebra.smul_def]; simp
  set E := aeval (ρ'.asAlgebraHom b) (X * (u * ν)) with hE
  have id : IsIdempotentElem E := by
    rw [IsIdempotentElem, hE, ← map_mul, show X * (u * ν) * (X * (u * ν)) = X * (u * ν) - u * w * X * (X - C 1) * (ρ'.asAlgebraHom b).charpoly by rw [n1]; linear_combination (X * (u * ν)) * e,
      map_sub, map_mul _ _ (LinearMap.charpoly _), LinearMap.aeval_self_charpoly, mul_zero, sub_zero]
  have t2 := t1 (aeval b (X * (u * ν)))
  rw [← aeval_algHom_apply ρ.asAlgebraHom, ← aeval_algHom_apply ρ'.asAlgebraHom, q, e1, one_smul, P.trace, ← hE, (LinearMap.IsIdempotentElem.isProj_range _ id).trace, Nat.cast_inj, r] at t2
  obtain ⟨z, rfl⟩ := (Submodule.eq_of_le_of_finrank_eq (by rintro _ ⟨z, rfl⟩; rw [hE, map_mul, aeval_X]; exact i1 _) t2.symm).ge m
  rw [← id.eq, End.mul_apply]
  nth_rewrite 1 [hE, mul_comm, map_mul, aeval_X, End.mul_apply, i2, map_zero]
  rfl
end
variable {p : ℕ} [hp : Fact p.Prime]
omit hp in
theorem derivedSeries_fixes_of_finiteIndex_fixes (r : ℕ) : ∃ d, ∀ (p : ℕ) [Fact p.Prime] (Γ X : Type) [Group Γ] (a : Γ →* Equiv.Perm X) (W : Submodule ℂ_[p] (X → ℂ_[p])) [FiniteDimensional ℂ_[p] W] (D : Subgroup Γ) [D.Normal] [D.FiniteIndex], finrank ℂ_[p] W ≤ r →
    (∀ k, ∀ c ∈ W, c ∘ a k ∈ W ∧ ∀ y, Tendsto (fun n => c (a (k ^ p ^ n) y)) atTop (𝓝 (c y))) → ∀ y, (∀ k ∈ D, ∀ c ∈ W, c (a k y) = c y) → ∀ k ∈ derivedSeries Γ d, ∀ c ∈ W, c (a k y) = c y := by
  obtain ⟨d, hd⟩ := soluble_linear_derived_length_bounded r
  refine ⟨d, fun p _ Γ X _ a W _ D n _ fr st y hy k m c o => ?_⟩
  let A := {y | ∀ k ∈ D, ∀ c ∈ W, c (a k y) = c y}
  let σ : Representation ℂ_[p] Γ W := ⟨⟨fun k => (LinearMap.funLeft _ _ (a k⁻¹)).restrict fun φ m => (st _ φ m).1, by ext; simp [LinearMap.funLeft]⟩, fun x y => by ext; simp [LinearMap.funLeft]⟩
  let Z : Submodule ℂ_[p] W := ⨅ y ∈ A, LinearMap.ker ((LinearMap.proj y).comp W.subtype)
  have mZ : ∀ c, c ∈ Z ↔ ∀ y ∈ A, c.1 y = 0 := fun c => by simp [Z]
  let ρ := σ.quotient Z fun g c o => (mZ _).2 fun y u => (mZ c).1 o (a g⁻¹ y) fun k v e w => by
    simpa using u _ (n.conj_mem k v g) _ (st g⁻¹ e w).1
  have e : ∀ k k', ρ k = ρ k' ↔ ∀ c ∈ W, ∀ y ∈ A, c (a k⁻¹ y) = c (a k'⁻¹ y) := fun k k' => by
    rw [LinearMap.ext_iff, Z.mkQ_surjective.forall, Subtype.forall]
    exact forall₂_congr fun c o => (Submodule.Quotient.eq Z).trans ((mZ _).trans (forall₂_congr fun y _ => sub_eq_zero))
  have : ρ.ker.FiniteIndex := Subgroup.finiteIndex_of_le (H := D) fun k v => ((e k 1).2 fun c o y u => by simpa using u _ (inv_mem v) c o).trans ρ.map_one
  have : IsPGroup p (Γ ⧸ ρ.ker) := QuotientGroup.mk_surjective.forall.2 fun k => by
    obtain ⟨γ, i⟩ := Finite.exists_infinite_fiber fun n : ℕ => ((k ^ p ^ n : Γ) : Γ ⧸ ρ.ker)
    have f := Nat.frequently_atTop_iff_infinite.2 (Set.infinite_coe_iff.1 i)
    obtain ⟨j, rfl⟩ := f.exists
    refine ⟨j, (QuotientGroup.eq_one_iff (k ^ p ^ j)).2 (((e _ 1).2 fun c o y u => ?_).trans ρ.map_one)⟩
    rw [inv_one, map_one]
    exact tendsto_nhds_unique_of_frequently_eq tendsto_const_nhds ((st k⁻¹ c o).2 y) (f.mono fun i v => by
      rw [inv_pow]; exact (e _ _).1 (congrArg (QuotientGroup.lift _ ρ fun _ => id) v).symm c o y u)
  have := this.isNilpotent
  simpa using (e k⁻¹ 1).1 ((hd _ _ (Γ ⧸ ρ.ker) (QuotientGroup.lift _ ρ fun _ => id) ((Z.finrank_quotient_le).trans fr) _
    (map_derivedSeries_le_derivedSeries (QuotientGroup.mk' _) d ⟨_, inv_mem m, rfl⟩)).trans ρ.map_one.symm) c o y hy
open Matrix in
theorem mulVec_eq_of_pow_mulVec_eq_of_toZModPow_two {I : Type} [Fintype I] [DecidableEq I] {t : I → ℤ_[p]} (n : ℕ) : n ≠ 0 → ∀ A : Matrix I I ℤ_[p], (PadicInt.toZModPow 2).mapMatrix A = 1 → A ^ n *ᵥ t = t → A *ᵥ t = t := by
  induction n using induction_on_primes with
  | zero => simp
  | one => simp
  | prime_mul q n pq ih =>
    intro o A h e
    replace e := ih (right_ne_zero_of_mul o) (A ^ q) (by rw [map_pow, h, one_pow]) (by rwa [← pow_mul])
    obtain ⟨w, hw⟩ : (q : ℤ_[p]) ∣ p := (eq_or_ne p q).elim (fun o => o ▸ dvd_rfl) fun o =>
      (PadicInt.isUnit_iff.2 (PadicInt.norm_natCast_eq_one_iff.2 ((Nat.coprime_primes hp.out pq).2 o))).dvd
    have z : (PadicInt.toZModPow 2).mapMatrix (∑ i ∈ Finset.range q, A ^ i - (q : Matrix I I ℤ_[p])) = 0 := by simp only [map_sub, map_sum, map_pow, h, map_natCast]; simp
    choose B hB using fun i j => Ideal.mem_span_singleton.1 ((PadicInt.ker_toZModPow 2).le (congrFun (congrFun z i) j))
    have g : ∑ i ∈ Finset.range q, A ^ i = (q : ℤ_[p]) • (1 + (p * w) • of B) := by
      rw [smul_add, smul_smul, ← sub_eq_iff_eq_add', Nat.cast_smul_eq_nsmul, nsmul_one]
      ext i j
      refine (hB i j).trans (show _ = q * (p * w) * B i j from ?_)
      linear_combination (p * B i j) * hw
    refine sub_eq_zero.1 (eq_zero_of_mulVec_eq_zero (M := ∑ i ∈ Finset.range q, A ^ i) ?_ ?_)
    · rw [g, det_smul]
      refine mul_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.2 pq.ne_zero)) fun o => ?_
      have := congrArg PadicInt.toZMod o
      rw [RingHom.map_det, show PadicInt.toZMod.mapMatrix (1 + (p * w) • of B) = 1 by rw [map_add, map_one, add_eq_left]; ext; simp] at this
      simp at this
    · rw [show A *ᵥ t - t = (A - 1) *ᵥ t by simp [sub_mulVec], mulVec_mulVec, geom_sum_mul, sub_mulVec, e]; simp
end ProPGrothendieck.VirtuallySolubleAction
