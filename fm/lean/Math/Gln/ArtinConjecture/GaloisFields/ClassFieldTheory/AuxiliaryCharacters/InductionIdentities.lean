import Gln.ArtinConjecture.GaloisFields.ClassFieldTheory.AuxiliaryCharacters.SplitPrimes
set_option autoImplicit false
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false
set_option warn.classDefReducibility false
open NumberField IsDedekindDomain Filter
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.e_chars
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.LocalGlobalCompatibilityInputs ArtinGalois.E ArtinGalois.BaseChangeIntermediate ArtinGalois.ConverseMainTheoremsReduction ArtinGalois.EL ArtinGalois.InducedDatumApproximation

instance decNF {F K₁ K₂ : Type} [Field F] [Field K₁] [Field K₂] [Algebra F K₁] [Algebra F K₂]
    (D : Dec F K₁ K₂) (i : Fin D.r) : NumberField (D.M i) := D.nf i

section ind
variable {F K M : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K]

theorem ind_star (b : Dat K) : star (ind F b) = ind F (star b) := by
  funext v m
  simp only [Pi.star_apply, ind, finsum_mem_eq_finite_toFinset_sum _ (RamanujanSelberg.CuspFormVectorClauses.finite_setOf_under_eq₂ (K := K) v), star_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  split_ifs <;> simp

theorem ind_sum' {ι : Type} [Fintype ι] (b : ι → Dat K) :
    ind F (fun w m => ∑ i, b i w m) = fun v m => ∑ i, ind F (b i) v m := by
  funext v m
  simp only [ind, finsum_mem_eq_finite_toFinset_sum _ (RamanujanSelberg.CuspFormVectorClauses.finite_setOf_under_eq₂ (K := K) v)]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun w _ => ?_
  split_ifs
  · rw [Finset.mul_sum]
  · simp

theorem ind_sub (b b' : Dat K) : ind F (b - b') = ind F b - ind F b' := by
  funext v m
  simp only [Pi.sub_apply, ind, finsum_mem_eq_finite_toFinset_sum _ (RamanujanSelberg.CuspFormVectorClauses.finite_setOf_under_eq₂ (K := K) v),
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun w _ => ?_
  split_ifs
  · rw [mul_sub]
  · simp

variable [Field M] [NumberField M] [Algebra K M] [Algebra F M] [IsScalarTower F K M]

theorem deg_mul_tower (w : RamanujanSelberg.Pl M) :
    (w.under (𝓞 K)).asIdeal.inertiaDeg (𝓞 F) * w.asIdeal.inertiaDeg (𝓞 K) = w.asIdeal.inertiaDeg (𝓞 F) := by
  haveI : w.asIdeal.LiesOver (w.under (𝓞 K)).asIdeal := ⟨rfl⟩
  exact (Ideal.inertiaDeg_tower (R := 𝓞 F) (w.under (𝓞 K)).asIdeal w.asIdeal).symm

theorem ind_ind (b : Dat M) : ind F (ind K b) = ind F b := by
  funext v m
  simp only [ind, finsum_mem_eq_finite_toFinset_sum _ (RamanujanSelberg.CuspFormVectorClauses.finite_setOf_under_eq₂ (K := K) v),
    finsum_mem_eq_finite_toFinset_sum _ (RamanujanSelberg.CuspFormVectorClauses.finite_setOf_under_eq₂ (K := M) v)]
  have hmap : ∀ w ∈ (RamanujanSelberg.CuspFormVectorClauses.finite_setOf_under_eq₂ (K := M) v).toFinset, w.under (𝓞 K) ∈ (RamanujanSelberg.CuspFormVectorClauses.finite_setOf_under_eq₂ (K := K) v).toFinset := by
    intro w hw
    rw [Set.Finite.mem_toFinset] at hw ⊢
    exact (HeightOneSpectrum.ext (Ideal.under_under (A := 𝓞 F) (B := 𝓞 K) w.asIdeal)).trans hw
  rw [← Finset.sum_fiberwise_of_maps_to hmap]
  refine Finset.sum_congr rfl fun u hu => ?_
  rw [Set.Finite.mem_toFinset] at hu
  have he : (RamanujanSelberg.CuspFormVectorClauses.finite_setOf_under_eq₂ (K := M) u).toFinset =
      (RamanujanSelberg.CuspFormVectorClauses.finite_setOf_under_eq₂ (K := M) v).toFinset.filter (fun w => w.under (𝓞 K) = u) := by
    ext w
    simp only [Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
    exact ⟨fun h => ⟨(HeightOneSpectrum.ext (Ideal.under_under (A := 𝓞 F) (B := 𝓞 K) w.asIdeal)).symm.trans (h ▸ hu), h⟩,
      fun h => h.2⟩
  rw [finsum_mem_eq_finite_toFinset_sum _ (RamanujanSelberg.CuspFormVectorClauses.finite_setOf_under_eq₂ (K := M) u), he]
  split_ifs with hd
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun w hw => ?_
    obtain ⟨-, rfl⟩ := Finset.mem_filter.1 hw
    rw [← deg_mul_tower (F := F) (K := K) w]
    obtain ⟨c, rfl⟩ := hd
    have hp := ArtinGaloisProofs.WeakTransferDataEquality.deg_pos (F := F) (w.under (𝓞 K))
    simp only [Nat.mul_div_cancel_left _ hp, Nat.mul_dvd_mul_iff_left hp, Nat.mul_div_mul_left _ _ hp]
    split_ifs
    · rw [Nat.cast_mul, mul_assoc]
    · rw [mul_zero]
  · refine (Finset.sum_eq_zero fun w hw => ?_).symm
    obtain ⟨-, rfl⟩ := Finset.mem_filter.1 hw
    rw [if_neg fun h => hd ((Dvd.intro _ (deg_mul_tower (F := F) (K := K) w)).trans h)]
end ind

section iso
variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]

theorem ind_one_iso (hb : Function.Bijective (algebraMap K M)) (v : RamanujanSelberg.Pl K) (m : ℕ) :
    ind K (1 : Dat M) v m = 1 := by
  have hr : Module.finrank K M = 1 :=
    (AlgEquiv.ofBijective (Algebra.ofId K M) hb).toLinearEquiv.finrank_eq.symm.trans (Module.finrank_self K)
  have hs := ArtinGaloisProofs.e_adj.sum_ramificationIdx_mul_inertiaDeg_over (F := K) (K := M) v
  rw [hr] at hs
  set s := (RamanujanSelberg.CuspFormVectorClauses.finite_setOf_under_eq₂ (K := M) v).toFinset
  have hpos : ∀ w ∈ s, 1 ≤ w.asIdeal.ramificationIdx (𝓞 K) * ArtinGaloisProofs.e_adj.fd K w := fun w _ =>
    Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (Ideal.ramificationIdx_pos _ _).ne' (ArtinGaloisProofs.WeakTransferDataEquality.deg_pos (F := K) w).ne')
  have hcard : s.card ≤ 1 := by
    have := Finset.card_nsmul_le_sum s _ 1 hpos
    simpa [hs] using this
  obtain ⟨w₀, hw₀⟩ := exists_over (K := M) v
  have hmem : w₀ ∈ s := (Set.Finite.mem_toFinset _).2 hw₀
  have hsing : s = {w₀} := Finset.eq_singleton_iff_unique_mem.2
    ⟨hmem, fun w hw => Finset.card_le_one.1 hcard w hw w₀ hmem⟩
  rw [hsing, Finset.sum_singleton] at hs
  have hf : w₀.asIdeal.inertiaDeg (𝓞 K) = 1 := Nat.eq_one_of_mul_eq_one_left hs
  simp only [ind, finsum_mem_eq_finite_toFinset_sum _ (RamanujanSelberg.CuspFormVectorClauses.finite_setOf_under_eq₂ (K := M) v)]
  rw [show (RamanujanSelberg.CuspFormVectorClauses.finite_setOf_under_eq₂ (K := M) v).toFinset = {w₀} from hsing, Finset.sum_singleton, hf]
  simp
end iso

section dec
variable {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K]

def R1 (D : Dec F K K) (c : Fin D.r) (x : Dat K) : Dat (D.M c) := letI := D.a₁ c; res (D.M c) x
def R2 (D : Dec F K K) (c : Fin D.r) (x : Dat K) : Dat (D.M c) := letI := D.a₂ c; res (D.M c) x
def I2 (D : Dec F K K) (c : Fin D.r) (y : Dat (D.M c)) : Dat K := letI := D.a₂ c; ind K y
def algF (D : Dec F K K) (c : Fin D.r) : Algebra F (D.M c) := ((A2 D c).comp (algebraMap F K)).toAlgebra
def InducedComponentDatum (D : Dec F K K) (c : Fin D.r) (y : Dat (D.M c)) : Dat F := letI := algF D c; ind F y

theorem tower (D : Dec F K K) (c : Fin D.r) :
    letI := D.a₂ c; letI := algF D c; IsScalarTower F K (D.M c) := by
  letI := D.a₂ c; letI := algF D c
  exact IsScalarTower.of_algebraMap_eq fun x => rfl

theorem ind_I2 (D : Dec F K K) (c : Fin D.r) (y : Dat (D.M c)) : ind F (I2 D c y) = InducedComponentDatum D c y := by
  letI := D.a₂ c; letI := algF D c; haveI := tower D c
  exact ind_ind (F := F) (K := K) (M := D.M c) y

theorem mackey_res_ind_ae_eq_sum (hB : Base) (D : Dec F K K) (C : Dat K) :
    EqAtAlmostAllPlaces (res K (ind F C)) (∑ c, I2 D c (R1 D c C)) := (hB.mackey F K K).2 D C

theorem dec_prod (hB : Base) (D : Dec F K K) (A C : Dat K) :
    EqAtAlmostAllPlaces (ind F A * ind F C) (fun v m => ∑ c, InducedComponentDatum D c (R1 D c C * R2 D c A) v m) := by
  have hmk := mackey_res_ind_ae_eq_sum hB D C
  have h1 : EqAtAlmostAllPlaces (A * res K (ind F C)) (fun w m => ∑ c, I2 D c (R1 D c C * R2 D c A) w m) := by
    filter_upwards [hmk] with w hw m hm
    simp only [Pi.mul_apply]
    rw [hw m hm, Finset.sum_apply, Finset.sum_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    letI := D.a₂ c
    have := (adj_holds K (D.M c)).2.2.2.1 (R1 D c C) A w m hm
    rw [mul_comm]
    exact this.symm
  have h2 := ArtinGaloisProofs.AutomorphicInductionCharacters.ind_ae (F := F) h1
  filter_upwards [h2] with v hv m hm
  simp only [Pi.mul_apply]
  rw [← (adj_holds F K).2.2.2.1 A (ind F C) v m hm, hv m hm, ind_sum']
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [ind_I2]

theorem diag_term (D : Dec F K K) (c₀ : Fin D.r) (hA : A1 D c₀ = A2 D c₀) (hb : Function.Bijective (A1 D c₀))
    (A C : Dat K) (v : RamanujanSelberg.Pl F) (m : ℕ) (hm : 0 < m) :
    InducedComponentDatum D c₀ (R1 D c₀ C * R2 D c₀ A) v m = ind F (C * A) v m := by
  have hinst : D.a₁ c₀ = D.a₂ c₀ := Algebra.algebra_ext _ _ fun x => RingHom.congr_fun hA x
  have e1 : R1 D c₀ C = R2 D c₀ C := by unfold R1 R2; rw [hinst]
  rw [e1, ← ind_I2]
  have key : ∀ w (n : ℕ), 0 < n → I2 D c₀ (R2 D c₀ C * R2 D c₀ A) w n = (C * A) w n := by
    intro w n hn
    letI := D.a₂ c₀
    have h1 := (adj_holds K (D.M c₀)).2.2.2.1 (1 : Dat (D.M c₀)) (C * A) w n hn
    rw [one_mul] at h1
    have hb2 : Function.Bijective (A2 D c₀) := hA ▸ hb
    rw [ind_one_iso hb2, one_mul] at h1
    exact h1
  simp only [ind]
  refine finsum_mem_congr rfl fun w _ => ?_
  split_ifs with hd
  · rw [key w _ (Nat.div_pos (Nat.le_of_dvd hm hd) (Ideal.inertiaDeg_pos _ _))]
  · rfl
end dec

end ArtinGaloisProofs.e_chars
