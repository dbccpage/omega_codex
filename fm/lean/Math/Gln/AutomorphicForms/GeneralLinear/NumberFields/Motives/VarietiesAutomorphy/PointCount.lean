import Gln.AutomorphicForms.GeneralLinear.NumberFields.Motives.VarietiesAutomorphy.Steps
import Gln.AutomorphicForms.GeneralLinear.NumberFields.Motives.VarietiesOverRationals.PointCountsUniqueness
import Gln.AutomorphicForms.GeneralLinear.NumberFields.Motives.VarietiesOverNumberFields.RestrictionAlgebra

open MvPolynomial NumberField GaussianCohomology.Weil

namespace GeneralLinearForms.Link.VarietiesAutomorphy

theorem weights {Q : ℝ} (hQ : 1 < Q) {D : ℕ} {α β : ℕ → Multiset ℂ} (w : ∀ j, ∀ a ∈ α j, ‖a‖ ^ 2 = Q ^ j) (w' : ∀ j, ∀ a ∈ β j, ‖a‖ ^ 2 = Q ^ j)
    (e : ∀ n > 0, ∑ j ∈ .range D, (-1 : ℂ) ^ j * ((α j).map (· ^ n)).sum = ∑ j ∈ .range D, (-1 : ℂ) ^ j * ((β j).map (· ^ n)).sum) : ∀ j < D, α j = β j := by
  classical
  intro j hj
  replace e (m : ℕ) : ∑ i ∈ .range D, (-1 : ℂ) ^ i * powerSum (α i) (m + 1) = ∑ i ∈ .range D, (-1 : ℂ) ^ i * powerSum (β i) (m + 1) := e _ m.succ_pos
  ext a
  by_cases ha : ‖a‖ ^ 2 = Q ^ j
  swap
  · rw [Multiset.count_eq_zero.2 fun x => ha (w j a x), Multiset.count_eq_zero.2 fun x => ha (w' j a x)]
  have a0 : a ≠ 0 := by
    rintro rfl
    have : (0 : ℝ) < Q ^ j := pow_pos (one_pos.trans hQ) _
    simp [← ha] at this
  obtain ⟨n, f, hf⟩ := exists_isolate (∑ i ∈ .range D, (α i + β i)) a
  have key (γ : ℕ → Multiset ℂ) (u : ∀ i, ∀ a ∈ γ i, ‖a‖ ^ 2 = Q ^ i) (s : ∀ i, γ i ≤ α i + β i) :
      (-1 : ℂ) ^ j * ((γ j).count a * a) = ∑ t ∈ .range n, (∑ i ∈ .range D, (-1 : ℂ) ^ i * powerSum (γ i) (t + 1)) * f t := by
    simp only [Finset.sum_mul, mul_assoc]
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum]
    rw [Finset.sum_eq_single_of_mem j (Finset.mem_range.2 hj) fun i hi ne => ?_, ← hf, pow_one]
    · exact Multiset.subset_of_le ((s j).trans (Finset.single_le_sum (f := fun i => α i + β i) (fun _ _ => zero_le) (Finset.mem_range.2 hj)))
    · rw [← hf _ (Multiset.subset_of_le ((s i).trans (Finset.single_le_sum (f := fun i => α i + β i) (fun _ _ => zero_le) hi))),
        Multiset.count_eq_zero.2 fun x => ne (pow_right_injective₀ (one_pos.trans hQ) hQ.ne' ((u i a x).symm.trans ha))]
      simp
  have := (key α w fun _ => Multiset.le_add_right ..).trans ((Finset.sum_congr rfl fun t _ => by rw [e]).trans (key β w' fun _ => Multiset.le_add_left ..).symm)
  exact_mod_cast mul_right_cancel₀ a0 (mul_left_cancel₀ (pow_ne_zero _ (by norm_num)) this)

variable {ι A E F : Type} [CommRing A] [Field E] [Field F] {S : Set (MvPolynomial ι A)}

theorem mk_mem_solutions (hom : ∀ f ∈ S, ∃ n, f.IsHomogeneous n) (φ : A →+* E) {x : ι → E} (z : x ≠ 0) : .mk E x z ∈ solutions S φ ↔ ∀ f ∈ S, eval₂ φ x f = 0 :=
  forall₂_congr fun f m => by
    obtain ⟨⟨n, h⟩, a, e⟩ := And.intro (hom f m) (Projectivization.exists_smul_eq_mk_rep E x z)
    simp [← e, Units.smul_def, W.Res.eval_smul h]

theorem exists_extend [Finite E] [IsAlgClosed F] {φ : A →+* F} {φ' : A →+* E} (h : RingHom.ker φ = RingHom.ker φ') : ∃ e : E →+* F, e.comp φ' = φ := by
  have := RingHom.ker_isPrime φ'
  let _ := (RingHom.kerLift φ').toAlgebra
  let _ := (Ideal.Quotient.lift (RingHom.ker φ') φ fun _ m => h.ge m).toAlgebra
  have : FaithfulSMul (A ⧸ RingHom.ker φ') E := (faithfulSMul_iff_algebraMap_injective ..).2 φ'.kerLift_injective
  have : FaithfulSMul (A ⧸ RingHom.ker φ') F := (faithfulSMul_iff_algebraMap_injective ..).2 (RingHom.lift_injective_of_ker_le_ideal _ _ h.le)
  let e : E →ₐ[A ⧸ RingHom.ker φ'] F := IsAlgClosed.lift
  exact ⟨e, RingHom.ext fun a => e.commutes (Ideal.Quotient.mk _ a)⟩

theorem ncard_fixed_eq [Finite E] (hom : ∀ f ∈ S, ∃ n, f.IsHomogeneous n) (e : E →+* F) (φ : A →+* E) :
    {x ∈ solutions S (e.comp φ) | ∃ c, ∀ i, x.rep i ^ Nat.card E = c * x.rep i}.ncard = (solutions S φ).ncard := by
  have := Fintype.ofFinite E
  rw [Nat.card_eq_fintype_card]
  have ne {v : ι → E} (h : v ≠ 0) : e ∘ v ≠ 0 := by simpa [funext_iff] using h
  have ev (v : ι → E) (f) : eval₂ (e.comp φ) (e ∘ v) f = 0 ↔ eval₂ φ v f = 0 := by rw [← eval₂_comp_left, map_eq_zero]
  symm
  refine Set.ncard_congr (fun x _ => .mk F _ (ne x.rep_nonzero)) (fun x m => ⟨(mk_mem_solutions hom ..).2 fun f k => (ev ..).2 (m f k), ?_⟩) (fun x y _ _ h => ?_) fun x ⟨m, c, h⟩ => ?_
  · obtain ⟨a, k⟩ := Projectivization.exists_smul_eq_mk_rep F _ (ne x.rep_nonzero)
    exact ⟨a ^ Fintype.card E * (a : F)⁻¹, fun i => by simp [← k, Units.smul_def, mul_pow, ← map_pow, FiniteField.pow_card, mul_assoc]⟩
  · obtain ⟨a, k⟩ := (Projectivization.mk_eq_mk_iff' ..).1 h
    obtain ⟨i, n⟩ : ∃ i, y.rep i ≠ 0 := Function.ne_iff.1 y.rep_nonzero
    replace k (j) : e (x.rep j) = a * e (y.rep j) := (congrFun k j).symm
    rw [← x.mk_rep, ← y.mk_rep]
    exact (Projectivization.mk_eq_mk_iff' ..).2 ⟨x.rep i / y.rep i, funext fun j => e.injective (by simp [k, n])⟩
  obtain ⟨i, i0⟩ : ∃ i, x.rep i ≠ 0 := Function.ne_iff.1 x.rep_nonzero
  choose v hv using fun j => exists_of_pow_card e (c := (x.rep i)⁻¹ * x.rep j) <| by
    rw [inv_mul_eq_div, div_pow, h, h, mul_div_mul_left _ _ (left_ne_zero_of_mul (h i ▸ pow_ne_zero _ i0))]
  have v0 : v ≠ 0 := by rintro rfl; simpa [i0] using hv i
  have mk : Projectivization.mk F _ (ne v0) = x := ((Projectivization.mk_eq_mk_iff' ..).2 ⟨_, (funext hv).symm⟩).trans x.mk_rep
  obtain ⟨a, k⟩ := Projectivization.exists_smul_eq_mk_rep E v v0
  refine ⟨.mk _ v v0, (mk_mem_solutions hom ..).2 fun f k => (ev ..).1 ((mk_mem_solutions hom _ (ne v0)).1 (mk ▸ m) f k), .trans ?_ mk⟩
  exact (Projectivization.mk_eq_mk_iff' ..).2 ⟨e a, funext fun j => by simp [← k, Units.smul_def]⟩

theorem s_count : St_count := fun K ι _ _ _ S => by
  refine ⟨fun hom p E _ _ φ φ' h => ?_, fun d v α β ⟨w, a⟩ ⟨w', b⟩ j l => weights ?_ w w' (fun n pos => ?_) j (Nat.lt_succ_of_le l)⟩
  · obtain ⟨e, rfl⟩ := exists_extend h
    exact ncard_fixed_eq hom e φ'
  · exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm v
  have := v.isMaximal
  let _ := Ideal.Quotient.field v.asIdeal
  have : Finite (𝓞 K ⧸ v.asIdeal) := v.asIdeal.finiteQuotientOfFreeOfNeBot v.ne_bot
  obtain ⟨p, _⟩ := CharP.exists (𝓞 K ⧸ v.asIdeal)
  have := Fact.mk (CharP.char_is_prime (𝓞 K ⧸ v.asIdeal) p)
  have := NeZero.of_pos pos
  let φ := (algebraMap _ (FiniteField.Extension (𝓞 K ⧸ v.asIdeal) p n)).comp (Ideal.Quotient.mk v.asIdeal)
  have k : RingHom.ker φ = v.asIdeal := by rw [RingHom.ker_comp_of_injective _ (RingHom.injective _), Ideal.mk_ker]
  have c := FiniteField.natCard_extension (𝓞 K ⧸ v.asIdeal) p n
  exact (a _ φ n k c).symm.trans (b _ φ n k c)

end GeneralLinearForms.Link.VarietiesAutomorphy
