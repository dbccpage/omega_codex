import Gln.GaussianModel.FiniteCovers.Companions.Defs
import Gln.GaussianModel.FiniteCovers.Companions.VirtualSystems.ComplexMultiplicities
import Gln.GaussianModel.FiniteCovers.Companions.VirtualSystems.CharacterCombinations
import Gln.GaussianModel.Foundations.SlidingFunctions.Assembly.Tower
import Gln.GaussianModel.Foundations.SlidingFunctions.Values.Main

namespace FiniteCoverTheory.FrobeniusIntegralMatrices
open GaussianFoundations GaussianFoundations.Motives Filter Polynomial Virtual
open GaussianFoundations.SlidingFunctions.Systems hiding translates
variable {ℓ r a p : ℕ} [hℓ : Fact ℓ.Prime] {χ : GalQ → ℚ_[ℓ]} {Q : ℤ[X]}

namespace Virtual
open GaussianFoundations.SlidingFunctions

instance instRationality : Relations.Rationality ℓ := by
  obtain ⟨L, _, _, _, Θ, F, G⟩ := exists_ground
  obtain ⟨Z, M, h⟩ := G.extension
  obtain ⟨E, -⟩ := h Z M le_rfl
  have := G.readings
  obtain ⟨R, ⟨c⟩⟩ := exists_lead L ℓ
  exact Relations.rationality (G.tower E) c fun _ h B => have := ladder (G.tower E) c h; box_theorem (G.tower E) c B

theorem Integral.mem_span {ι : ℚ_[ℓ] →+* ℂ} (h : Integral χ) (m : along ι χ ∈ Submodule.span ℂ {u | IsIrr ⊤ u}) :
    along ι χ ∈ Submodule.span ℂ {u | IsMotive ι ⊤ u} := by
  obtain ⟨m, irr, e⟩ := Submodule.mem_span_set.1 m
  let S : Parts ι χ m.support :=
    ⟨h, (↑), (m ·), Subtype.val_injective, fun u => irr u.2, fun u => Finsupp.mem_support_iff.1 u.2, e.symm.trans (Finset.sum_coe_sort ..).symm⟩
  exact S.eq ▸ sum_mem fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span (S.isMotive i))

theorem along_unit (ι : ℚ_[ℓ] →+* ℂ) (H : Subgroup GalQ) : along ι (unit H) = unit H := funext fun σ => by by_cases m : σ ∈ H <;> simp [m]

theorem exists_ramified (B : ℕ) : ∃ H : Subgroup GalQ, IsOpen (H : Set GalQ) ∧ ∀ p < B, p.Prime → ¬inertia p ≤ H := by
  induction B with
  | zero => exact ⟨⊤, isOpen_univ, by simp⟩
  | succ p ih
  obtain ⟨H, o, h⟩ := ih
  simp only [Nat.forall_lt_succ_right]
  by_cases q : p.Prime; swap; · exact ⟨H, o, h, (absurd · q)⟩
  have := Fact.mk q
  obtain ⟨ζ, z⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Qbar (p ^ (1 + 1))
  let E := IntermediateField.adjoin ℚ {ζ}
  have : IsCyclotomicExtension {p ^ (1 + 1)} ℚ E := z.intermediateField_adjoin_isCyclotomicExtension ℚ
  have := IsCyclotomicExtension.numberField {p ^ (1 + 1)} ℚ E
  have := IsCyclotomicExtension.isGalois {p ^ (1 + 1)} ℚ E
  refine ⟨H ⊓ E.fixingSubgroup, o.inter E.fixingSubgroup_isOpen, fun p l q k => h p l q (k.trans inf_le_left), fun _ k =>
    (inertia_le_iff_not_dvd E q).1 (k.trans inf_le_right) ?_⟩
  rw [IsCyclotomicExtension.Rat.discr_prime_pow_succ p 1 E]
  exact Dvd.dvd.mul_left (dvd_pow_self _ (mul_ne_zero (NeZero.ne _) (by have := q.two_le; omega))) _

end Virtual

theorem Virtual.not_dvd (h : IsWeilPoly r a p Q) (q : p.Prime) (n : p ≠ ℓ) : ¬(ℓ : ℤ) ∣ Q.coeff 0 := fun d => by
  have e := congrArg (normHom (α := ℂ)) ((IsAlgClosed.splits _).coeff_zero_eq_prod_roots_of_monic (h.monic.map (algebraMap ℤ ℂ)))
  rw [map_mul, map_multiset_prod, Multiset.map_congr rfl (f := normHom) h.norm_root] at e
  replace e : |(Q.coeff 0 : ℝ)| = √p ^ (a * (Q.aroots ℂ).card) := by simpa [pow_mul] using e
  have : (Q.coeff 0 : ℝ) ^ 2 = p ^ (a * (Q.aroots ℂ).card) := by rw [← sq_abs, e, pow_right_comm, Real.sq_sqrt p.cast_nonneg]
  replace d := (d.pow two_ne_zero).trans (dvd_of_eq (mod_cast this : _ = (p : ℤ) ^ (a * (Q.aroots ℂ).card)))
  exact n (Nat.prime_eq_prime_of_dvd_pow hℓ.1 q (mod_cast d : ℓ ∣ p ^ (a * (Q.aroots ℂ).card))).symm

namespace IsVirtual
variable (h : IsVirtual r a χ)
include h

theorem finite' : FiniteDimensional ℚ_[ℓ] (SlidingFunctions.Systems.translates ⊤ χ) := by
  rw [SlidingFunctions.Systems.translates, Subgroup.coe_top, Set.image_univ]; exact h.finite

theorem eventually : ∃ C : ℝ, ∀ᶠ p : ℕ in atTop, p.Prime → IsGood ℓ χ p ∧
    (∀ n > 0, ∃ b : ℤ, |(b : ℝ)| ≤ C * √p ^ (a * n) ∧ ∀ F, IsFrobenius p F → χ (F ^ n) = b) ∧
    ∃ Q, IsWeilPoly r a p Q ∧ ∀ F, IsFrobenius p F → Kills χ F Q := h.int.imp fun C int => eventually_primes_iff.1 <| by
  filter_upwards [h.unramified, int, h.poly, eventually_primes_iff.2 ((eventually_ne_atTop ℓ).mono fun _ n _ => n)] with p u i ⟨Q, w, o⟩ n
  exact ⟨⟨p.2, n, u⟩, i, Q, w, fun F f => kills_iff.2 (o F f)⟩

theorem conj : χ ∈ classes ℚ_[ℓ] ⊤ := mem_classes_top.2 fun g σ => by
  obtain ⟨C, e⟩ := h.eventually
  have := h.continuous
  simpa [mul_assoc] using congrFun (Continuous.ext_on (f := fun σ => χ (g * σ * g⁻¹)) (Densities.chebotarev (usual_of_eventually e)) (by fun_prop) this
    fun F ⟨p, _, k, f⟩ => have ⟨_, _, e⟩ := k.2.1 1 one_pos; by simpa using (e _ (f.conj g)).trans (e _ f).symm) (σ * g)

theorem mem_span (ι : ℚ_[ℓ] →+* ℂ) : along ι χ ∈ Submodule.span ℂ {u | IsIrr ⊤ u} := by
  obtain ⟨C, e⟩ := h.eventually
  have := (finite_along ι).2 h.finite'
  exact mem_span_irr (mem_classes_top.2 fun g σ => congrArg ι (h.conj.2 g trivial σ)) fun y m z =>
    eq_of_adic (mem_adic_of_mem_translates (mem_adic (ι := ι) h.continuous) m) (zero_mem _) <| (usual_of_eventually e).mono fun p ⟨_, _, Q, w, k⟩ F f =>
      z ⟨F, trivial⟩ _ (w.monic.map (algebraMap ℤ ℂ)).ne_zero w.nodup (by rw [aeval_map_algebraMap]; exact (k F f).along ι)

theorem exists_integral : ∃ (H : Subgroup GalQ) (n : ℕ), H.Normal ∧ IsOpen (H : Set GalQ) ∧ Integral (χ + n • unit H) := by
  obtain ⟨C, e⟩ := h.eventually
  obtain ⟨B, big⟩ := eventually_atTop.1 e
  obtain ⟨H, normal, o, ram⟩ : ∃ H : Subgroup GalQ, H.Normal ∧ IsOpen (H : Set GalQ) ∧ ∀ p < B, p.Prime → ¬inertia p ≤ H := by
    obtain ⟨H, o, ram⟩ := exists_ramified B
    have := finiteIndex_of_isOpen o
    exact ⟨H.normalCore, inferInstance, Subgroup.isOpen_of_isClosed_of_finiteIndex _ (H.normalCore_isClosed (H.isClosed_of_isOpen o)),
      fun p l q k => ram p l q (k.trans H.normalCore_le)⟩
  have := finiteIndex_of_isOpen o
  have ne (z : ℚ_[ℓ]) : ∀ᶠ n : ℕ in cofinite, n ≠ z := Nat.cast_injective.tendsto_cofinite.eventually (eventually_cofinite_ne z)
  choose! τ mem out using fun p l q => SetLike.not_le_iff_exists.1 (ram p l q)
  obtain ⟨n, n0, hn⟩ := ((ne (-χ 1)).and ((Set.finite_Iio B).eventually_all.2 fun p _ => ne (χ (τ p) - χ 1))).exists
  have good {p} (g : IsGood ℓ (χ + n • unit H) p) := big p (not_lt.1 fun l => hn p l <| eq_sub_of_add_eq' <| by
    simpa [out p l g.prime] using (g.le (mem p l g.prime) 1).symm) g.prime
  have val (σ) : ∃ k ≤ n, (χ + n • unit H : GalQ → ℚ_[ℓ]) σ = χ σ + k := by by_cases m : σ ∈ H <;> simp [m]
  have sqrt {p : ℕ} (q : p.Prime) : √p ≤ p := Real.sqrt_le_iff.2 ⟨by simp, le_self_pow₀ (mod_cast q.pos) two_ne_zero⟩
  refine ⟨H, n, normal, o, fun z => n0 (eq_neg_of_add_eq_zero_right (by simpa using congrFun z 1)), h.continuous.add ((continuous_unit o).nsmul n), ?_,
    add_mem h.conj (nsmul_mem (mem_classes_top.2 fun g σ => by by_cases m : σ * g ∈ H <;> simp [m, normal.mem_comm_iff (a := g)]) n), ?_, ?_,
    small_of_le (|C| + n) a fun p F g f => ?_, r + H.index + a, fun p g => ?_⟩
  · have := h.finite'
    obtain ⟨ι⟩ : Nonempty (ℚ_[ℓ] →+* ℂ) := inferInstance
    have := (finite_along ι (x := unit H)).1 (along_unit ι H ▸ (Characters.finrank_translates (isChar_unit (H := H)) le_top (relIndex_ne_zero _ _)).1)
    exact Submodule.finiteDimensional_of_le (S₂ := SlidingFunctions.Systems.translates ⊤ χ ⊔ SlidingFunctions.Systems.translates ⊤ (unit H))
      (translates_le.2 fun g m => Submodule.add_mem_sup (translate_mem χ m) (nsmul_mem (translate_mem (unit H) m) n))
  · filter_upwards [e, (IsTrace.unit (ℓ := ℓ) o).good] with p a b q using (a q).1.add ((b q).comp (n • ·))
  · rintro _ ⟨p, F, j, g, f, rfl⟩
    obtain ⟨k, -, e⟩ := val (F ^ j)
    obtain ⟨-, int, Q, w, kill⟩ := good g
    suffices ∃ q : ℚ, q = χ (F ^ j) from have ⟨q, h⟩ := this; ⟨q + k, by rw [e, ← h]; simp⟩
    choose b _ int using fun j : ℕ => int (j + 1) j.succ_pos
    obtain _ | j := j; swap; · exact ⟨b j, by simp [int j F f]⟩
    have z : (Q.coeff 0 : ℚ_[ℓ]) ≠ 0 := Int.cast_ne_zero.2 fun z => Virtual.not_dvd w g.1 g.2 (z ▸ dvd_zero _)
    have := kills_iff.1 (kill F f) 1
    simp only [Finset.sum_range_succ', one_mul, int _ F f] at this
    exact ⟨-(∑ i ∈ .range Q.natDegree, Q.coeff (i + 1) * b i) / Q.coeff 0, by push_cast; rw [div_eq_iff z]; linear_combination -this⟩
  · obtain ⟨k, l, e⟩ := val F
    obtain ⟨b, le, int⟩ := (good g).2.1 1 one_pos
    refine ⟨b + k, by rw [e, Int.cast_add, ← int F f]; simp, ?_⟩
    have : (1 : ℝ) ≤ p ^ a := one_le_pow₀ (mod_cast g.prime.pos)
    grw [Int.cast_add, abs_add_le, le, add_mul, mul_one]
    exact add_le_add (by grw [← sqrt g.prime, ← le_abs_self]) (by grw [← this]; simpa)
  · obtain ⟨-, -, Q, w, kill⟩ := good g
    have i0 : H.index ≠ 0 := Subgroup.FiniteIndex.index_ne_zero
    have m : (X ^ H.index - 1 : ℤ[X]).Monic := monic_X_pow_sub_C 1 i0
    have one : (1 : ℝ) ≤ p := mod_cast g.prime.pos
    refine ⟨Q * (X ^ H.index - 1), ⟨w.monic.mul m, ?_, by simpa [i0.symm] using Virtual.not_dvd w g.1 g.2, fun z k => ?_⟩,
      fun F f => (kill F f).add (funext fun σ => by by_cases m : σ ∈ H <;> simp [m, H.mul_mem_cancel_right (H.pow_index_mem F)])⟩
    · rw [w.monic.natDegree_mul m, ← C_1, natDegree_X_pow_sub_C]; have := w.2; omega
    rw [aroots_mul (w.monic.mul m).ne_zero, Multiset.mem_add] at k
    obtain k | k := k
    · grw [w.norm_root z k, sqrt g.prime]; exact pow_le_pow_right₀ one le_add_self
    · rw [Complex.norm_eq_one_of_pow_eq_one (by simpa [sub_eq_zero] using (mem_aroots.1 k).2) i0]; exact one_le_pow₀ one

theorem mem_motives (ι : ℚ_[ℓ] →+* ℂ) : ι ∘ χ ∈ motives ι := by
  obtain ⟨H, n, _, o, int⟩ := h.exists_integral
  have := finiteIndex_of_isOpen o
  have u : along ι (n • unit H) ∈ Submodule.span ℂ {u | IsMotive ι ⊤ u} := by
    have s := (IsSystem.unit (ι := ι) o).induce le_top
    rw [map_nsmul, along_unit]
    refine nsmul_mem ((Submodule.smul_mem_iff _ (Nat.cast_ne_zero (R := ℂ) |>.2 (relIndex_ne_zero H ⊤))).1 ?_) n
    rw [Nat.cast_smul_eq_nsmul, ← induce_unit, ← s.isChar.sum_pieces]
    exact multiset_sum_mem _ fun u m => Submodule.subset_span ⟨_, s, m⟩
  have := sub_mem (int.mem_span (ι := ι) (map_add (along ι) χ _ ▸ add_mem (h.mem_span ι) (Submodule.span_mono (fun _ => IsMotive.isIrr) u))) u
  rw [map_add, add_sub_cancel_right] at this
  refine Submodule.span_mono ?_ this
  rintro u ⟨f, s, m⟩
  obtain ⟨S, rfl⟩ := s.exists_rational
  obtain ⟨U, rfl⟩ := (Links.mem_pieces (S := S) (ι := ι) (u := u)).1 (by rwa [IntermediateField.fixingSubgroup_bot])
  exact ⟨S, U, fun σ => (char_coe ..).symm⟩

end FiniteCoverTheory.FrobeniusIntegralMatrices.IsVirtual
