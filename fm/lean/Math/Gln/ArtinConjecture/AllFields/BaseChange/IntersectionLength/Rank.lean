import Gln.ArtinConjecture.AllFields.BaseChange.IntersectionLength.Main
import Gln.ArtinConjecture.AllFields.Monodromy.CharacterPoints
import Gln.ArtinConjecture.AllFields.RigidSpaces.CohenMacaulay
import Gln.ArtinConjecture.SolubleLayers.Algebra.CompleteLocalRings.Completeness
noncomputable section
namespace ArtinAllFields.BaseChange₃
open ArtinSoluble Iwasawa IsLocalRing CutAux RingTheory.Sequence

theorem mem_of_param_mul {A ι : Type} [CommRing A] [IsLocalRing A] [IsNoetherianRing A] [Fintype ι] {T : Ideal A} (cm : IsCM (A ⧸ T))
    (dim : ringKrullDim (A ⧸ T) = (Fintype.card ι + 1 : ℕ)) {e : ι → A} (he : ∀ i, e i ∈ maximalIdeal A) {z : A} (hz : z ∈ maximalIdeal A)
    (h : maximalIdeal A ≤ (T ⊔ Ideal.span (Set.range e) ⊔ Ideal.span {z}).radical) {a : A} (ha : z * a ∈ T ⊔ Ideal.span (Set.range e)) :
    a ∈ T ⊔ Ideal.span (Set.range e) := by
  by_cases hT : T = ⊤
  · simp [hT]
  have : Nontrivial (A ⧸ T) := Ideal.Quotient.nontrivial_iff.2 hT
  set q := Ideal.Quotient.mk T
  have hq : Function.Surjective q := Ideal.Quotient.mk_surjective
  have : IsLocalRing (A ⧸ T) := .of_surjective' q hq
  have hm : (maximalIdeal A).map q = maximalIdeal _ := map_maximalIdeal_of_surjective q hq
  let l := (Finset.univ : Finset ι).toList.map fun i => q (e i)
  have hl : Ideal.ofList l = (T ⊔ Ideal.span (Set.range e)).map q := by
    rw [Ideal.map_sup, Ideal.map_quotient_self, bot_sup_eq, CA.map_span_range]
    exact congrArg Ideal.span (by ext; simp [l])
  have reg := IsCM.isRegular (l := l ++ [q z]) (by
    simp only [l, List.mem_append, List.mem_map, List.mem_singleton, ← hm]
    rintro _ (⟨i, -, rfl⟩ | rfl)
    exacts [Ideal.mem_map_of_mem _ (he i), Ideal.mem_map_of_mem _ hz]) (by
    have : maximalIdeal _ ≤ (Ideal.ofList (l ++ [q z])).radical := by
      rw [← hm, Ideal.ofList_append, hl, Ideal.ofList_singleton, ← Set.image_singleton, ← Ideal.map_span, ← Ideal.map_sup]
      exact (Ideal.map_mono h).trans (Ideal.map_radical_le _)
    rw [Ideal.height_eq_inf_minimalPrimes]
    refine le_iInf₂ fun P hP => le_trans ?_ (Ideal.height_mono (this.trans (hP.1.1.radical_le_iff.2 hP.1.2)))
    rw [← WithBot.coe_le_coe, maximalIdeal_height_eq_ringKrullDim, dim]
    simp [l])
  have r := (isWeaklyRegular_singleton_iff _ _).1 ((isWeaklyRegular_append_iff _ _ _).1 reg.1).2
  have := (isSMulRegular_quotient_iff_mem_of_smul_mem _ _).1 r (q a)
  simp only [smul_eq_mul, Ideal.mul_top, hl, ← map_mul] at this
  exact (Ideal.mem_quotient_iff_mem le_sup_left).1 (this (Ideal.mem_map_of_mem _ ha))

theorem exists_gens_of_coheight {W A : Type} [CommRing W] [CommRing A] [IsLocalRing A] [Algebra W A]
    (res : ∀ a : A, ∃ w, a - algebraMap W A w ∈ maximalIdeal A) (I : Ideal A) (n : ℕ) (h : Order.coheight I ≤ n) :
    ∃ v : Fin n → A, ∀ a, ∃ c : Fin n → W, a - ∑ i, c i • v i ∈ I := by
  refine coheight_induction (P := fun I n => ∃ v : Fin n → A, ∀ a, ∃ c : Fin n → W, a - ∑ i, c i • v i ∈ I)
    (fun n => ⟨0, fun _ => ⟨0, trivial⟩⟩) (fun n hn => ⟨1, fun a => ?_⟩) ?_ I n h
  · obtain ⟨w, hw⟩ := res a
    exact ⟨Pi.single ⟨0, hn⟩ w, by simpa [Pi.single_apply, Algebra.algebraMap_eq_smul_one] using hw⟩
  · rintro I x a b ⟨u, hu⟩ ⟨v, hv⟩
    refine ⟨Fin.append (fun i => u i * x) v, fun y => ?_⟩
    obtain ⟨d, hd⟩ := hv y
    obtain ⟨z, i, hi, e⟩ := Ideal.mem_span_singleton_sup.1 (sup_comm I _ ▸ hd)
    obtain ⟨c, hc⟩ := hu z
    refine ⟨Fin.append c d, ?_⟩
    convert I.add_mem hi (Submodule.mem_colon_singleton.1 hc) using 1
    simp only [Fin.sum_univ_add, Fin.append_left, Fin.append_right, smul_eq_mul, sub_mul, Finset.sum_mul, smul_mul_assoc]
    linear_combination -e

variable {p : ℕ} [Fact p.Prime] {W : Type} [CommRing W] [IsCoef p W]

variable (W) in
theorem isDiscreteValuationRing_of_isCoef : IsDiscreteValuationRing W := by
  have h : ¬ IsField W := by
    rw [isField_iff_maximalIdeal_eq, IsCoef.maximalIdeal_eq, Ideal.span_singleton_eq_bot]
    exact Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  exact (IsDiscreteValuationRing.TFAE W h _ (by simp) (maximalIdeal W).IsPrincipal (by simp)).2 ⟨_, IsCoef.maximalIdeal_eq⟩

theorem exists_dvd_pow {a : W} (h : a ≠ 0) : ∃ n : ℕ, a ∣ (p : W) ^ n :=
  have := isDiscreteValuationRing_of_isCoef W
  (IsDiscreteValuationRing.associated_pow_irreducible h
    ((IsDiscreteValuationRing.irreducible_iff_uniformizer _).2 IsCoef.maximalIdeal_eq)).imp fun _ => Associated.dvd

theorem pow_le_of_cast_dvd {k m : ℕ} (hm : m ≠ 0) (h : (p : W) ^ k ∣ m) : p ^ k ≤ m := by
  have hp : p.Prime := Fact.out
  obtain ⟨e, n, hn, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hm p hp.ne_one
  have c : IsCoprime ((p : W) ^ k) n := (Nat.Coprime.cast (hp.coprime_iff_not_dvd.2 hn)).pow_left
  push_cast at h
  have := (pow_dvd_pow_iff (Nat.cast_ne_zero.2 hp.ne_zero) (PComplete.mem_maximalIdeal p W)).1 (c.dvd_of_dvd_mul_right h)
  exact Nat.le_of_dvd (Nat.pos_of_ne_zero hm) ((pow_dvd_pow p this).mul_right _)

theorem exists_rank {A ι Φ : Type} [CommRing A] [IsLocalRing A] [IsNoetherianRing A] [Algebra W A] [Fintype ι] [CommGroup Φ] [Fintype Φ]
    (hp : (p : A) ∈ maximalIdeal A) (res : ∀ a : A, ∃ w, a - algebraMap W A w ∈ maximalIdeal A) (δ : Φ →* A) {T C J : Ideal A}
    (hJ : J = Ideal.span (Set.range fun x => δ x - 1)) (cm : IsCM (A ⧸ T)) (dim : ringKrullDim (A ⧸ T) = (Fintype.card ι + 1 : ℕ))
    (dimX : ¬ ringKrullDim (A ⧸ T ⊔ J) ≤ Fintype.card ι) {e : ι → A} (he : ∀ i, e i ∈ maximalIdeal A) (hC : C = T ⊔ Ideal.span (Set.range e))
    {R : ℕ} (h : Order.coheight (C ⊔ Ideal.span {(p : A)}) ≤ R) :
    ∃ ρ : ℕ, ρ ≠ 0 ∧ ρ ≤ R ∧ Algebra.trace W _ (Ideal.Quotient.mk C (∑ x, δ x)) = Fintype.card Φ * ρ := by
  have := isDiscreteValuationRing_of_isCoef W
  have rad : maximalIdeal A ≤ (C ⊔ Ideal.span {(p : A)}).radical := fun a ha => ⟨R, pow_le_of_coheight h (Ideal.pow_mem_pow ha R)⟩
  have reg : ∀ (n : ℕ) a, (p : A) ^ n * a ∈ C → a ∈ C := fun n => by
    induction n with
    | zero => simp
    | succ n ih => subst hC; exact fun a ha => mem_of_param_mul cm dim he hp rad (ih _ (by rwa [← mul_assoc, ← pow_succ]))
  have dv : ∀ w : W, w ≠ 0 → ∃ n : ℕ, algebraMap W A w ∣ (p : A) ^ n := fun w hw =>
    (exists_dvd_pow hw).imp fun n hn => by simpa using map_dvd (algebraMap W A) hn
  obtain ⟨v, hv⟩ := exists_gens_of_coheight res _ _ h
  let L : (Fin R → W) →ₗ[W] A ⧸ C := (Ideal.Quotient.mkₐ W C).toLinearMap ∘ₗ Fintype.linearCombination W v
  have : IsHausdorff (maximalIdeal W) (A ⧸ C) := .of_map (J := maximalIdeal A) (by
    rw [IsCoef.maximalIdeal_eq (O := W), Ideal.map_le_iff_le_comap, Ideal.span_singleton_le_iff_mem]; simpa using hp)
  have : IsAdicComplete (maximalIdeal W) (Fin R → W) := CA.isAdicComplete_of_finite _
  have hL : Function.Surjective L := surjective_of_mkQ_comp_surjective (I := maximalIdeal W) fun b => by
    obtain ⟨b, rfl⟩ := Submodule.mkQ_surjective _ b
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective b
    obtain ⟨c, hc⟩ := hv a
    obtain ⟨z, i, hi, e⟩ := Ideal.mem_span_singleton_sup.1 (sup_comm C _ ▸ hc)
    refine ⟨c, ((Submodule.Quotient.eq _).2 ?_).symm⟩
    have : Ideal.Quotient.mk C a - L c = (p : W) • Ideal.Quotient.mk C z := by
      change Ideal.Quotient.mk C (a - ∑ i, c i • v i) = _
      rw [← e]
      simp [Ideal.Quotient.eq_zero_iff_mem.2 hi, Algebra.smul_def, mul_comm]
    exact this ▸ Submodule.smul_mem_smul (PComplete.mem_maximalIdeal p W) trivial
  have : Module.Finite W (A ⧸ C) := .of_surjective L hL
  have : Module.IsTorsionFree W (A ⧸ C) := .of_smul_eq_zero fun w b hb => or_iff_not_imp_left.2 fun hw => by
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective b
    obtain ⟨n, hn⟩ := dv w hw
    have : w • a ∈ C := Ideal.Quotient.eq_zero_iff_mem.1 hb
    rw [Algebra.smul_def] at this
    exact Ideal.Quotient.eq_zero_iff_mem.2 (reg n a (C.mem_of_dvd (mul_dvd_mul_right hn a) this))
  have tr := trace_sum_group (W := W) ((Ideal.Quotient.mk C).toMonoidHom.comp δ)
  rw [show Ideal.span (Set.range fun x => (Ideal.Quotient.mk C).toMonoidHom.comp δ x - 1) = J.map (Ideal.Quotient.mk C) by
    rw [hJ, CA.map_span_range]; rfl] at tr
  refine ⟨_, fun h0 => dimX (CA.dim_quot_le_card he ?_), ?_, by rw [map_sum (Ideal.Quotient.mk C)]; exact tr⟩
  · obtain ⟨w, hw, h1⟩ := Module.finrank_eq_zero_iff.1 h0 1
    obtain ⟨n, hn⟩ := dv w hw
    rw [← Algebra.algebraMap_eq_smul_one] at h1
    have : algebraMap W A w ∈ J ⊔ C := Ideal.mem_quotient_iff_mem_sup.1 (Ideal.Quotient.eq_zero_iff_mem.1 h1)
    rw [sup_comm T, sup_assoc, ← hC]
    exact rad.trans (Ideal.radical_le_radical_iff.2 (sup_le (le_sup_right.trans Ideal.le_radical)
      ((Ideal.span_singleton_le_iff_mem _).2 ⟨n, Ideal.mem_of_dvd _ hn this⟩)))
  · simpa using LinearMap.finrank_le_finrank_of_surjective (f := (Ideal.Quotient.mkₐ W (J.map (Ideal.Quotient.mk C))).toLinearMap ∘ₗ L)
      (Ideal.Quotient.mk_surjective.comp hL)

end ArtinAllFields.BaseChange₃
