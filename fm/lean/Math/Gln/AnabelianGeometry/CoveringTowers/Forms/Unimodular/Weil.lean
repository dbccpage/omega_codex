import Gln.AnabelianGeometry.CoveringTowers.Forms.TypeSteps
import Gln.AnabelianGeometry.CoveringTowers.Forms.Unimodular.Adams
import Gln.AnabelianGeometry.CoveringTowers.Forms.Unimodular.Determinant
import Gln.AnabelianGeometry.CoveringTowers.Forms.Unimodular.Kronecker

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.Tower.Forms.Unimodular

open Iwasawa
open Polynomial (aeval)

variable {p g k : ℕ} [hp : Fact p.Prime]

section Characters

variable {T : Type} [CommGroup T] [TopologicalSpace T] {χ : T →* PadicAlgCl p}

theorem isOpen_ker_pow [IsTopologicalGroup T] (hχ : IsOpen (χ.ker : Set T)) (j : ℕ) :
    IsOpen ((χ ^ j).ker : Set T) :=
  Subgroup.isOpen_mono (fun x (hx : χ x = 1) => by simp [hx]) hχ

theorem character_pow_ne_one [IsFree p T] (hχ : IsOpen (χ.ker : Set T)) (hχ₁ : χ ≠ 1) {j : ℕ}
    (hj : p.Coprime j) : χ ^ j ≠ 1 := fun h => by
  obtain ⟨n, hn⟩ := exists_character_pow_eq_one hχ
  exact hχ₁ ((pow_eq_one_iff_of_coprime (hj.pow_left n)).1 ⟨MonoidHom.ext hn, h⟩)

end Characters

section Eigenspaces

variable {E : Type} [Group E] {N U : Subgroup E} [(N.subgroupOf U).FiniteIndex]

theorem exists_eigenspaceTrace_eq_trace {n : ℕ} {t : E → PadicAlgCl p}
    (r : E →* Matrix (Fin n) (Fin n) (PadicAlgCl p)) (ht : ∀ e, t e = (r e).trace)
    (χ : U →* PadicAlgCl p) :
    ∃ M : Matrix (Fin n) (Fin n) (PadicAlgCl p), ∀ e, eigenspaceTrace t N χ e = (M * r e).trace := by
  have := Fintype.ofFinite (U ⧸ N.subgroupOf U)
  exact ⟨(N.relIndex U : PadicAlgCl p)⁻¹ • ∑ u : U ⧸ N.subgroupOf U, χ u.out⁻¹ • r u.out, fun e => by
    simp [eigenspaceTrace, finsum_eq_sum_of_fintype, Finset.sum_mul, ht]⟩

theorem exists_eigenspaceTrace_eq_aeval {t : E → PadicAlgCl p} {e : E}
    (ht : ∀ x : U, ∃ m : ℤ, t (x * e) = m) {χ : U →* PadicAlgCl p} {ζ : PadicAlgCl p}
    (hχ : ∀ x, ∃ a : ℕ, ζ ^ a = χ x) :
    ∃ F : Polynomial ℚ, ∀ i : ℕ, eigenspaceTrace t N (χ ^ i) e = aeval (ζ ^ i) F := by
  have := Fintype.ofFinite (U ⧸ N.subgroupOf U)
  choose m hm using ht
  choose a ha using hχ
  refine ⟨.C (N.relIndex U : ℚ)⁻¹ * ∑ u : U ⧸ N.subgroupOf U, .X ^ a u.out⁻¹ * (m u.out : Polynomial ℚ),
    fun i => ?_⟩
  simp [eigenspaceTrace, finsum_eq_sum_of_fintype, hm, pow_right_comm ζ i, ha]

end Eigenspaces

variable {G : ProfiniteGrp.{0}} {ρ : FullRepresentation p g G} {X : Level p g k G}
  {V : Family p X.group} {χ : Layer X.kernel →* PadicAlgCl p} {e : X.group} {q : ℕ}

theorem coprime_of_multiplier {γ : G} (hq : ρ.multiplier γ = q) : p.Coprime q :=
  isUnit_natCast_iff.1 (hq ▸ (Group.isUnit γ).map _)

theorem coprime_of_le_three (h : Standing ρ X) {n : ℕ} (h₀ : n ≠ 0) (hn : n ≤ 3) : p.Coprime n :=
  Nat.coprime_of_lt_prime h₀ (by have := h.genus; have := h.prime; omega) hp.out

variable (hV : IsIntegralFamily ρ X V) (hW : HasIntegerTraces ρ X V)
include hV hW

section Member

variable (hχ : IsOpen (χ.ker : Set (Layer X.kernel))) (hχ₁ : χ ≠ 1)
include hχ hχ₁

theorem dense_hasWeilValues {m : ℕ} [NeZero m] (hm : ∀ x, χ x ^ m = 1) {ζ : PadicAlgCl p}
    (hζ : IsPrimitiveRoot ζ m) : Dense {e | e ∈ stabilizer χ → ∃ (q : ℕ) (F : Polynomial ℚ),
      IsPrimePow q ∧ ρ.multiplier (X.proj e) = q ∧ HasWeilValues m q (g - 1) F ∧
        ∀ i : ℕ, memberDet V (χ ^ i) e = aeval (ζ ^ i) F} := by
  let ψ := χ.comp (Layer.mk X.kernel).toMonoidHom
  obtain ⟨N, _, hN, hle⟩ : ∃ N : Subgroup X.group, N.Normal ∧ IsOpenIn N X.kernel ∧
      N ≤ ψ.ker.map X.kernel.subtype := ⟨_, Subgroup.normalCore_normal _,
    (IsOpenIn.map_subtype (isOpen_ker_comp hχ _)).normalCore, Subgroup.normalCore_le _⟩
  have := hN.finiteIndex X.isClosed_kernel
  have hmem (i : ℕ) :
      V.member ((χ ^ i).comp (Layer.mk X.kernel).toMonoidHom) = eigenspaceTrace (V N) N (ψ ^ i) :=
    hV.member_eq_eigenspaceTrace (χ := ψ ^ i) le_rfl hN
      (hle.trans (Subgroup.map_mono fun x (hx : ψ x = 1) => by simp [hx]))
  refine (hW N hN (2 * g - 2)).mono ?_
  rintro e ⟨q, s, hq, hc, hs, hweil, hint⟩ he
  obtain ⟨F, hF⟩ : ∃ F : Polynomial ℚ, ∀ i : ℕ, memberDet V (χ ^ i) e = aeval (ζ ^ i) F := by
    choose! F hF using fun j hj => exists_eigenspaceTrace_eq_aeval (N := N) (χ := ψ)
      (fun x => hint x x.2 j hj) fun x => (hζ.eq_pow_of_pow_eq_one (hm _)).imp fun _ => And.right
    refine ⟨.C ((2 * g - 2).factorial : ℚ)⁻¹ * newton (2 * g - 2) F, fun i => ?_⟩
    rw [memberDet, hmem, newton_congr fun j hj => hF j hj i]
    simp [map_newton]
  refine ⟨q, F, hq, hc, fun ξ hξ => ?_, hF⟩
  obtain ⟨ι⟩ := (nonempty_ringEquiv_complex p).map RingEquiv.toRingHom
  obtain ⟨i, -, hi, rfl⟩ := (hζ.map_of_injective ι.injective).isPrimitiveRoot_iff.1 hξ
  obtain ⟨t, hcard, hprod, ht⟩ := exists_eigenvalues hV (isOpen_ker_pow hχ i)
    (fun h => hχ₁ ((pow_eq_one_iff_of_coprime hi).1 ⟨h, MonoidHom.ext hm⟩)) (mem_stabilizer_pow he i)
  obtain ⟨n, r, -, hr⟩ := hV.character N hN
  obtain ⟨M, hM⟩ := exists_eigenspaceTrace_eq_trace (N := N) r.toMonoidHom hr (ψ ^ i)
  have hts : t ⊆ s := subset_of_sum_pow (A := r e) (M := M) (fun j => by rw [← hs, hr, map_pow])
    fun j => by rw [← ht, hmem, hM, map_pow]; rfl
  rw [← map_pow, ← map_aeval_rat, ← hF, hprod]
  refine ⟨(IsIntegral.multiset_prod fun a ha => (hweil a (hts ha)).1).map ι.toIntAlgHom, ?_⟩
  rw [← normHom_apply, map_multiset_prod, map_multiset_prod, Multiset.map_map,
    Multiset.map_congr (f := normHom ∘ ι) rfl fun a ha => (hweil a (hts ha)).2 ι]
  simp [hcard, ← Nat.mul_sub_one, pow_mul]

variable (h : Standing ρ X)
include h

theorem memberDet_mul_inv {χ' : Layer X.kernel →* PadicAlgCl p} (hχ' : ∀ x, χ' x = (χ x)⁻¹)
    (he : e ∈ stabilizer χ) : memberDet V χ e * memberDet V χ' e =
      (algebraMap ℤ_[p] _ (ρ.multiplier (X.proj e)) ^ (g - 1)) ^ 2 := by
  have := isFree_layer h
  have := continuousSMul_padicAlgCl p
  obtain ⟨n, hn⟩ := exists_character_pow_eq_one hχ
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (PadicAlgCl p) (p ^ n)
  have hinv {a : PadicAlgCl p} (ha : a ^ p ^ n = 1) : a ^ (p ^ n - 1) = a⁻¹ :=
    eq_inv_of_mul_eq_one_left ((pow_sub_one_mul (NeZero.ne _) a).trans ha)
  obtain rfl : χ' = χ ^ (p ^ n - 1) := MonoidHom.ext fun x => (hχ' x).trans (hinv (hn x)).symm
  have hclosed : IsClosed {e | memberDet V χ e * memberDet V (χ ^ (p ^ n - 1)) e =
      (algebraMap ℤ_[p] _ (ρ.multiplier (X.proj e)) ^ (g - 1)) ^ 2} := isClosed_eq
    ((continuous_memberDet hV hχ).mul (continuous_memberDet hV (isOpen_ker_pow hχ _))) (by fun_prop)
  refine closure_minimal ?_ hclosed ((dense_hasWeilValues hV hW hχ hχ₁ hn hζ).open_subset_closure_inter
    (isOpen_characterStabilizer (.refl _) (isOpen_ker_comp hχ _)) he)
  rintro e ⟨he, H⟩
  obtain ⟨q, F, -, hc, hweil, hF⟩ := H he
  obtain ⟨ι⟩ := (nonempty_ringEquiv_complex p).map RingEquiv.toRingHom
  have h₁ : memberDet V χ e = aeval ζ F := by simpa using hF 1
  refine ι.injective ?_
  simp [h₁, hF, hinv hζ.pow_eq_one, hc, map_aeval_rat, hweil.mul_conj (hζ.map_of_injective ι.injective)]

theorem memberDet_cube (he : e ∈ stabilizer χ) (hq : ρ.multiplier (X.proj e) = q) :
    memberDet V (χ ^ (3 * q)) e * memberDet V (χ ^ 1) e ^ 3 =
      memberDet V (χ ^ q) e ^ 3 * memberDet V (χ ^ 3) e := by
  have := isFree_layer h
  obtain ⟨n, hn⟩ := exists_character_pow_eq_one hχ
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (PadicAlgCl p) (p ^ n)
  have hc (j : ℕ) := continuous_memberDet hV (isOpen_ker_pow hχ j)
  have hopen : IsOpen {e | ‖ρ.multiplier (X.proj e) - q‖ < (p : ℝ) ^ (-n : ℤ)} :=
    isOpen_lt (by fun_prop) continuous_const
  refine closure_minimal ?_ (isClosed_eq ((hc (3 * q)).fun_mul ((hc 1).fun_pow 3))
    (((hc q).fun_pow 3).fun_mul (hc 3))) ((dense_hasWeilValues hV hW hχ hχ₁ hn hζ).open_subset_closure_inter
      ((isOpen_characterStabilizer (.refl _) (isOpen_ker_comp hχ _)).inter hopen)
      ⟨he, by simp [hq, hp.out.pos]⟩)
  rintro e ⟨⟨he, hlt⟩, H⟩
  obtain ⟨q', F, hq', hc, hweil, hF⟩ := H he
  have hqq : ζ ^ q = ζ ^ q' := pow_eq_pow_of_modEq (Nat.modEq_iff_dvd.2 <| by
    rw [Nat.cast_pow, ← PadicInt.norm_int_le_pow_iff_dvd]
    simpa [hc] using hlt.out.le) hζ.pow_eq_one
  refine Set.mem_ofPred.2 ?_
  rw [hF, hF, hF, hF, pow_one, pow_mul', hqq, ← pow_mul']
  exact hweil.cube hq' ((coprime_of_multiplier hc).symm.pow_right n)
    (Nat.coprime_two_right.1 (coprime_of_le_three h two_ne_zero (by norm_num))).pow
    ((coprime_of_le_three h three_ne_zero le_rfl).symm.pow_right n) hζ

end Member

theorem detMeasure_eq_one (h : Standing ρ X) (he : ρ.hom (X.proj e) = 1)
    (hI : detMeasure V e - 1 ∈ augmentationIdeal p (Layer X.kernel) ^ 2) : detMeasure V e = 1 := by
  have := isFree_layer h
  have := nontrivial_layer h
  have descentField1 := mem_layerCentralizer_of_eq_one h he
  obtain ⟨a, q, -, hq, hc, -⟩ := (hW X.kernel (.refl _) 0).nonempty
  refine eq_one_of_adams hq.two_le hI (ext_eval_ne_one fun χ hχ hχ₁ => ?_)
  obtain ⟨f, hf, hfq⟩ := exists_mem_stabilizer h hχ (X.proj a)
  have heχ := layerCentralizer_le_characterStabilizer χ descentField1
  have key {j : ℕ} (hj : p.Coprime j) : eval p χ hχ (map p (IsFree.powerMap (j : ℤ_[p])) (detMeasure V e)) =
      memberDet V (χ ^ j) (e * f) / memberDet V (χ ^ j) f := by
    have ho := isOpen_ker_pow hχ j
    have h₁ := character_pow_ne_one hχ hχ₁ hj
    rw [eval_map_of_eq hχ ho (by simp), eval_detMeasure hV ho h₁ h descentField1,
      memberDet_mul hV ho h₁ (mem_stabilizer_pow heχ j) (mem_stabilizer_pow hf j),
      mul_div_cancel_right₀ _ (memberDet_ne_zero hV ho h₁ (mem_stabilizer_pow hf j))]
  have h₁ := key p.coprime_one_right
  rw [map_eq_self (by simp)] at h₁
  have h₃ := coprime_of_le_three h three_ne_zero le_rfl
  have hpq := coprime_of_multiplier hc
  simp only [map_mul, map_pow, h₁, key h₃, key hpq, key (h₃.mul_right hpq), div_pow, div_mul_div_comm]
  rw [memberDet_cube hV hW hχ hχ₁ h hf (hfq.trans hc), memberDet_cube hV hW hχ hχ₁ h (mul_mem heχ hf)]
  rw [map_mul, map_mul, hfq, hc, multiplier_eq_one ρ (two_pos.trans_le h.genus) (he ▸ one_mem _), one_mul]

end MainClauses.AnabelianReciprocity.Tower.Forms.Unimodular
