import Gln.ArtinConjecture.AllFields.EveryField.Compressions.LinkedModules.RigidFaces.CyclotomicTwist
import Gln.ArtinConjecture.AllFields.EveryField.BlockStep.FormalDisc.SimpleZeroStability
import Gln.ArtinConjecture.AllFields.PatchedComplexes.Words.Polar
noncomputable section
namespace ArtinAllFields.EF.Rat.LinkedModules.RigidFaces
open ArtinSoluble Iwasawa BlockStep₂
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {S : F.Lev} {O O' : Type} [CommRing O] [CommRing O']

variable (O) in
theorem exists_forms [IsDomain O] (N : Type) [AddCommGroup N] [Module O N] [Module.Finite O N] [Module.IsTorsionFree O N] :
    ∃ (ι : Type) (_ : Finite ι) (ψ : ι → N →ₗ[O] O), ∀ a b, (∀ i, ψ i a = ψ i b) → a = b := by
  obtain ⟨r, v, top⟩ := Module.Finite.exists_fin (R := O) (M := N)
  obtain ⟨s, li, mx⟩ := exists_maximal_linearIndepOn O v
  rw [Set.image_eq_range] at mx
  have ex (i) : ∃ a ≠ (0 : O), a • v i ∈ Submodule.span O (.range fun i : s => v i) :=
    (em (i ∈ s)).elim (fun h => ⟨1, one_ne_zero, Submodule.subset_span ⟨⟨i, h⟩, (one_smul ..).symm⟩⟩) (mx i)
  choose c c0 hc using ex
  have mem : ⊤ ≤ (Submodule.span O (.range fun i : s => v i)).comap (LinearMap.lsmul O N (∏ i, c i)) := top.ge.trans <| Submodule.span_le.2 <| Set.range_subset_iff.2 fun i => by
    rw [SetLike.mem_coe, Submodule.mem_comap, LinearMap.lsmul_apply, ← Finset.prod_erase_mul _ _ (Finset.mem_univ i), mul_smul]; exact Submodule.smul_mem _ _ (hc i)
  let B := Module.Basis.span li
  exact ⟨s, inferInstance, fun i => B.coord i ∘ₗ .codRestrict _ (LinearMap.lsmul O N (∏ i, c i)) fun _ => mem trivial, fun a b h =>
    smul_right_injective N (r := ∏ i, c i) (Finset.prod_ne_zero_iff.2 fun i _ => c0 i) (congrArg Subtype.val (B.ext_elem h))⟩

theorem exists_sat (𝔭 : Ideal O) [q : 𝔭.IsPrime] {R : Type} [Ring R] [Algebra O R] (I : Ideal R) [I.IsTwoSided] : ∃ (B : Type) (_ : Ring B) (_ : Algebra O B) (π : R →ₐ[O] B),
    Function.Surjective π ∧ (∀ z, π z = 0 ↔ ∃ c ∉ 𝔭, c • z ∈ I) ∧ ∀ c ∉ 𝔭, ∀ b : B, c • b = 0 → b = 0 := by
  let J : Ideal R := ⟨⟨⟨{z | ∃ c ∉ 𝔭, c • z ∈ I}, fun ⟨c, s, a⟩ ⟨d, t, b⟩ => ⟨c * d, q.mul_notMem s t, by
    rw [smul_add, mul_smul, smul_comm, mul_smul]; exact add_mem (I.smul_of_tower_mem _ a) (I.smul_of_tower_mem _ b)⟩⟩, 1, 𝔭.one_notMem, by simp⟩,
    fun a _ ⟨c, s, h⟩ => ⟨c, s, by simpa using I.mul_mem_left a h⟩⟩
  have : J.IsTwoSided := ⟨fun a ⟨c, s, h⟩ => ⟨c, s, by simpa using I.mul_mem_right a h⟩⟩
  refine ⟨R ⧸ J, inferInstance, inferInstance, Ideal.Quotient.mkₐ O J, Ideal.Quotient.mk_surjective, fun _ => Ideal.Quotient.eq_zero_iff_mem, fun c s =>
    Ideal.Quotient.mk_surjective.forall.2 fun z h => ?_⟩
  obtain ⟨d, t, h⟩ : c • z ∈ J := Ideal.Quotient.eq_zero_iff_mem.1 h
  exact Ideal.Quotient.eq_zero_iff_mem.2 ⟨d * c, q.mul_notMem t s, by rwa [mul_smul]⟩

open MvPowerSeries in
theorem zeta_order [Nontrivial O] [PComplete p O] (hS : S.Large) (f : ℤ_[p] →+* O) :
    mapCoeff _ f (push _ (ClassGroupModTorsion.mk S) S.zeta) ∉ augIdeal O .univ ^ (S.primes.card - 1) := fun m => hS.l2 <| by
  obtain ⟨n, ⟨c⟩⟩ := IsFiniteZpModule.exists_basis (ClassGroupModTorsion S)
  generalize S.primes.card - 1 = t at m ⊢
  generalize S.zeta = ζ at m ⊢
  replace m := Ideal.le_comap_pow _ t (Ideal.pow_right_mono (J := (RingHom.ker constantCoeff).comap (coords O c)) (fun x h => (constantCoeff_coords c x).trans (ker_aug.ge h)) t m)
  rw [Ideal.mem_comap, coords_mapCoeff, CyclicPatchedModules.PolarWords.mem_ker_pow] at m
  let ρ := (coords ℤ_[p] c).toAlgHom.comp (push ℤ_[p] (ClassGroupModTorsion.mk S))
  have sr : Function.Surjective ρ := (coords ℤ_[p] c).surjective.comp (push_surjective (QuotientGroup.mk'_surjective (tor S)))
  have ex (d) (l : d.degree < t) : (p : ℤ_[p]) ∣ coeff d (ρ ζ) := Ideal.mem_span_singleton.1 (PadicInt.maximalIdeal_eq_span_p.le fun u => (u.map f).ne_zero (m d l))
  choose! a ha using ex
  obtain ⟨b, rfl⟩ := sr a
  have le : RingHom.ker constantCoeff ≤ (augIdeal ℤ_[p] Set.univ).map ρ := sr.forall.2 fun x m =>
    Ideal.mem_map_of_mem _ (ker_aug.le (((constantCoeff_coords c _).trans (aug_push (ClassGroupModTorsion.mk S) x)).symm.trans m))
  have := Ideal.pow_right_mono le t ((CyclicPatchedModules.PolarWords.mem_ker_pow (f := ρ (ζ - p • b))).2 fun d l => by
    simp only [map_sub, map_nsmul]; rw [ha d l, nsmul_eq_mul]; exact sub_self _)
  rw [← Ideal.map_pow, Ideal.mem_map_iff_of_surjective _ sr] at this
  obtain ⟨d, hd, e⟩ := this
  rw [show ζ = p * b + (ζ - p • b - d) + d by simp only [nsmul_eq_mul]; ring]
  refine Submodule.add_mem_sup (Submodule.add_mem_sup (Ideal.mem_span_singleton.2 ⟨b, rfl⟩) ?_) hd
  have t : {g | ClassGroupModTorsion.mk S g = 1} = CommGroup.torsion S.LevelClassGroup :=
    .trans (Set.ext (QuotientGroup.eq_one_iff (N := tor S))) (IsFiniteZpModule.isClosed_torsion (G := S.LevelClassGroup)).closure_eq
  rw [tors, ← t, ← ker_push, RingHom.sub_mem_ker_iff]
  exact (coords ℤ_[p] c).injective e.symm

variable [CA.IsCNL O] {χ : F.G →* Oˣ}

theorem polar_mul (lev : ∀ g, toG S g = 1 → χ g = 1) {φ : ClassGroupModTorsion S → ℤ}
    (h : ∀ (x : ClassGroupModTorsion S) (a : S.primes → ClassGroupModTorsion S), (p : ℤ) ∣ ∑ J : Finset S.primes, (-1) ^ J.card * φ (x * ∏ v ∈ J, a v)) (m l) :
    DeepModulusLetter.Polar (S := S) ⟨S, m, fun g => (φ g : O) * χ⁻¹ g.out, l⟩ χ := by
  obtain ⟨c, e⟩ := Dv.exists_hom χ lev
  have k (g) : χ g = c (toG S g) := by rw [← e, ← div_eq_one, ← map_div]; exact lev _ (by simp)
  refine ⟨rfl, fun g a => ?_⟩
  have := (map_dvd (Int.castRingHom O) (h (toG S g) fun v => toG S (a v))).mul_right ((c (toG S g))⁻¹).1
  rw [map_natCast, map_sum, Finset.sum_mul] at this
  convert this using 2 with J
  simp only [MonoidHom.inv_apply, k, Dv.toG_out, Finset.prod_neg, ← Units.coe_prod, map_mul, map_prod]
  generalize ∏ v ∈ J, c (toG S (a v)) = u
  rw [mul_mul_mul_comm]; simp

variable [PComplete p O]

theorem letter_out (h : (∀ g, ¬ IsUnit ((χ g : O) - 1)) ∧ ∀ g, toG S g = 1 → χ g = 1) :
    CyclicPatchedModules.IsLetter (fun g : ClassGroupModTorsion S => (χ g.out : O)) ∧ CyclicPatchedModules.IsLetter fun g : ClassGroupModTorsion S => (χ⁻¹ g.out : O) := by
  obtain ⟨c, e⟩ := Dv.exists_hom χ h.2
  have : AdicCont (IsLocalRing.maximalIdeal O) c := .of_sub_one_mem (PComplete.mem_maximalIdeal p O) fun g => e g ▸ h.1 _
  simp only [MonoidHom.inv_apply, e]
  exact ⟨CyclicPatchedModules.LetterLinearForms.of_adicCont this, CyclicPatchedModules.LetterLinearForms.of_adicCont this.inv⟩

theorem order_xi {n : ℕ} {ρ : MatRep F.G (Fin n) O} (hS : S.Large) (pair : IsPair S ρ χ) {𝒰} (simple : Simple S ρ χ 𝒰) {L} (h : IsShift χ (xi S ρ) L) :
    L ∉ augIdeal O .univ ^ 2 := fun m => by
  obtain ⟨a, ha, -, c⟩ := Dv.exists_case pair hS simple
  have k := Dv.cls_kum_of_large hS ha
  have l := k.lc.letter (O := O)
  have := Dv.charP pair
  have z {μ : Iwasawa O (ClassGroupModTorsion S)} (h : μ ∈ augIdeal O .univ) : CyclicPatchedModules.integ μ 1 = 0 := (Dv.integ_one μ).trans (ker_aug.ge h)
  refine (c ((h _ Dv.lc_one.letter).symm.trans (by rw [Dv.cs_one]; exact z (Ideal.pow_le_self two_ne_zero m)))).1 ((h _ l).symm.trans ?_)
  rw [sq] at m
  refine Submodule.mul_induction_on m (fun μ s ν t => ?_) fun _ _ s t => by rw [l.integ_linear.map_add, s, t, add_zero]
  rw [Dv.integ_mul μ ![1, Dv.cs S O (S.kummerClass a)] ![Dv.cs S O (S.kummerClass a), 1] l (Fin.forall_fin_two.2 ⟨CyclicPatchedModules.isLetter_const 1, l⟩) (Fin.forall_fin_two.2 ⟨l, CyclicPatchedModules.isLetter_const 1⟩)]
  · simp [z s, z t]
  · simp [Dv.cs, k.out]

end ArtinAllFields.EF.Rat.LinkedModules.RigidFaces
