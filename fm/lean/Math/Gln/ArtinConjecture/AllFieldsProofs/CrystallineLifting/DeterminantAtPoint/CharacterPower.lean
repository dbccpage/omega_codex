import Gln.ArtinConjecture.AllFieldsProofs.CrystallineLifting.DeterminantAtPoint.Determinant
import Gln.ArtinConjecture.AllFields.EveryField.Analysis.WeightCharacter.Basic
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.LocalLemmas
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace ArtinAllFieldsProofs.DeterminantAtPoint
open ArtinSoluble ArtinSoluble.L ArtinSoluble.L.Blk ArtinAllFieldsProofs.CrystallinePath ArtinAllFields.EF ArtinAllFields.EF.EveryFieldAutomorphy ArtinAllFields.Gal
open Classical
variable {p : ℕ} [Fact p.Prime] (C : Const p) {𝒦 : PField p} [FiniteDimensional ℚ_[p] 𝒦]

theorem norm_emb (σ : Emb p 𝒦) (x : 𝒦) : ‖σ x‖ = ‖(x : PadicAlgCl p)‖ := by
  obtain ⟨g, hg⟩ := exists_extend 𝒦 σ
  rw [← hg]
  exact (spectralNorm_eq_of_equiv g (x : PadicAlgCl p)).symm

omit [FiniteDimensional ℚ_[p] 𝒦] in
theorem p_ne_two (C : Const p) : p ≠ 2 := C.B.odd

theorem root_sq' : (C.B.j C.B.root) ^ 2 = ((-(C.B.d₀ : ℤ) : ℤ) : PadicAlgCl p) := by
  simp [← map_pow, C.B.root_sq]

theorem quad' (g : PadicAbsoluteGaloisGroup₂ p) : g (C.B.j C.B.root) = C.B.j C.B.root ↔ ∀ z, z ^ p ^ 2 = z → g z = z :=
  BaseAux.quad (p_ne_two C) (root_sq' C) (by simpa using C.B.inert) g

theorem hasQuad (hR : C.B.j C.B.root ∈ 𝒦) : HasQuad 𝒦 :=
  ⟨fun x hx => ClassFieldTheory₃.mem_of_fix fun g hg => (quad' C g).1 (hg ⟨_, hR⟩) x hx⟩

def Fix (σ : Emb p 𝒦) : Prop := ∀ x : 𝒦, (x : PadicAlgCl p) = C.B.j C.B.root → σ x = x

variable {C} (hR : C.B.j C.B.root ∈ 𝒦)
include hR

theorem fix_iff {σ : Emb p 𝒦} {g : PadicAbsoluteGaloisGroup₂ p} (h : ∀ x : 𝒦, g (x : PadicAlgCl p) = σ x) :
    Fix C σ ↔ g (C.B.j C.B.root) = C.B.j C.B.root := by
  refine ⟨fun f => (h ⟨_, hR⟩).trans (f ⟨_, hR⟩ rfl), fun f x hx => ?_⟩
  rw [← h, hx, f]

theorem cmType_eq : cmType 𝒦 true = Finset.univ.filter fun σ : Emb p 𝒦 => Fix C σ := by
  have := hasQuad C hR
  ext σ
  obtain ⟨g, hg⟩ := exists_extend 𝒦 σ
  simp only [cmType, side, Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq, fix_iff hR hg, quad' C g]
  refine ⟨fun h z hz => ?_, fun h x hx => ?_⟩
  · have m := HasQuad.mem (K := 𝒦) z hz
    exact (hg ⟨z, m⟩).trans (h ⟨z, m⟩ (Subtype.ext hz))
  · rw [← hg]; exact h _ (by exact_mod_cast congrArg Subtype.val hx)

theorem card_fix : (Finset.univ.filter fun σ : Emb p 𝒦 => Fix C σ).card * 2 = Module.finrank ℚ_[p] 𝒦 := by
  obtain ⟨g₀, hg₀⟩ := BaseAux.exists_moves (root_sq' C) (show ¬IsSquare ((-(C.B.d₀ : ℤ) : ℤ) : ZMod p) by simpa using C.B.inert)
  have flip : ∀ σ : Emb p 𝒦, Fix C ((g₀ : PadicAlgCl p →ₐ[ℚ_[p]] PadicAlgCl p).comp σ) ↔ ¬ Fix C σ := fun σ => by
    obtain ⟨g, hg⟩ := exists_extend 𝒦 σ
    rw [fix_iff hR (g := g₀ * g) (σ := (g₀ : PadicAlgCl p →ₐ[ℚ_[p]] PadicAlgCl p).comp σ) fun x => congrArg g₀ (hg x), fix_iff hR hg, AlgEquiv.mul_apply]
    have sq : ∀ s : PadicAbsoluteGaloisGroup₂ p, s (C.B.j C.B.root) = C.B.j C.B.root ∨ s (C.B.j C.B.root) = -C.B.j C.B.root := fun s =>
      sq_eq_sq_iff_eq_or_eq_neg.1 (by rw [← map_pow, root_sq', map_intCast])
    refine ⟨fun h e => hg₀ (by rwa [e] at h), fun h => ?_⟩
    rw [(sq g).resolve_left h, map_neg, (sq g₀).resolve_left hg₀, neg_neg]
  have := Finset.card_equiv (s := Finset.univ.filter fun σ : Emb p 𝒦 => ¬ Fix C σ) (t := Finset.univ.filter fun σ : Emb p 𝒦 => Fix C σ)
    (AlgEquiv.arrowCongr (AlgEquiv.refl : 𝒦 ≃ₐ[ℚ_[p]] 𝒦) g₀) (fun σ => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [show AlgEquiv.arrowCongr (AlgEquiv.refl : 𝒦 ≃ₐ[ℚ_[p]] 𝒦) g₀ σ = (g₀ : PadicAlgCl p →ₐ[ℚ_[p]] PadicAlgCl p).comp σ from AlgHom.ext fun x => rfl, flip])
  have tot := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Emb p 𝒦))) (Fix C)
  rw [Finset.card_univ, AlgHom.card] at tot
  simp only [Finset.card_def] at *
  convert tot using 1
  rw [mul_two]; congr 1
  convert this.symm

theorem chi_small (s : weil 𝒦) : ‖chi C s ^ (p ^ 2 - 1) - 1‖ ≤ (p : ℝ)⁻¹ := by
  have := hasQuad C hR
  let a := ∏ σ ∈ cmType 𝒦 true, σ (recip s : 𝒦)
  have hm : chi C s = a * (p : PadicAlgCl p) ^ (-(deg s.1 / 2)) := by
    simp only [chi, mono, a, cmType_eq hR, Finset.prod_filter]
    congr 1
    exact Finset.prod_congr rfl fun σ _ => by by_cases h : Fix C σ <;> simp [Fix] at h ⊢ <;> simp [h, Fix]
  have a0 : a ≠ 0 := Finset.prod_ne_zero_iff.2 fun σ _ => by simp
  obtain ⟨k, hk⟩ := ArtinAllFields.EF.An.WeightCharacter.exists_unit (ArtinAllFields.EF.An.WeightCharacter.prod_mem _ _) a0
  have hk1 : ‖(a * (p : PadicAlgCl p) ^ k) ^ (p ^ 2 - 1)‖ = 1 := by
    have p1 : (1 : ℝ) < p := Nat.one_lt_cast.2 (Fact.out : p.Prime).one_lt
    have : ‖(a * (p : PadicAlgCl p) ^ k) ^ (p ^ 2 - 1) - 1‖ < 1 := hk.trans_lt (inv_lt_one_of_one_lt₀ p1)
    have := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (x := (a * (p : PadicAlgCl p) ^ k) ^ (p ^ 2 - 1) - 1) (y := 1)
      (by rw [norm_one]; exact this.ne)
    rwa [sub_add_cancel, norm_one, max_eq_right (by linarith)] at this
  rw [norm_pow, pow_eq_one_iff_of_nonneg (norm_nonneg _) ArtinAllFields.EF.An.WeightCharacter.sq_ne, norm_mul, norm_zpow] at hk1
  obtain ⟨e, he⟩ := even_deg s
  have na : ‖a‖ = (p : ℝ) ^ (-e) := by
    refine (pow_left_inj₀ (norm_nonneg _) (by positivity) two_ne_zero).1 ?_
    simp only [a, norm_prod, norm_emb, Finset.prod_const]
    rw [← pow_mul, cmType_eq hR, card_fix hR]
    refine Eq.trans (WeilDegreesDigits.spec s).2 ?_
    rw [he, ← zpow_natCast, ← zpow_mul]
    congr 1; push_cast; ring
  have np : ‖(p : PadicAlgCl p)‖ = (p : ℝ)⁻¹ := by
    rw [← map_natCast (algebraMap ℚ_[p] (PadicAlgCl p)), norm_algebraMap', Padic.norm_p]
  have ke : k = -(deg s.1 / 2) := by
    rw [na, np, inv_zpow', ← zpow_add₀ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero), zpow_eq_one_iff_right₀ (Nat.cast_nonneg _)
      (Nat.one_lt_cast.2 (Fact.out : p.Prime).one_lt).ne'] at hk1
    omega
  rwa [hm, ← ke]

omit hR in
theorem pow_eq {E : PField p} {B : Dom E} {w : B.R} {X : 𝒦.fixingSubgroup → B.R} (hX : IsPow C w X) (hR : C.B.j C.B.root ∈ 𝒦)
    (b : B.Pt) {w' : ℕ} (hw : b.f w = w') (hd : p ^ 2 - 1 ∣ w') (s : weil 𝒦) : b.f (X (weilToGalois s)) = chi C s ^ w' := by
  have p2 : 2 < p := by have := C.B.seven_le; omega
  set U : ℂ_[p] := (chi C s : ℂ_[p]) ^ (p ^ 2 - 1) with hU
  have u1 : ‖U - 1‖ ≤ (p : ℝ)⁻¹ := by
    have e : U - 1 = ((chi C s ^ (p ^ 2 - 1) - 1 : PadicAlgCl p) : ℂ_[p]) := by
      simp only [hU, PadicComplex.coe_eq, map_sub, map_pow, map_one]
    rw [e, PadicComplex.norm_extends]
    exact chi_small hR s
  set N : ℂ_[p] := ((p ^ 2 - 1 : ℕ) : ℂ_[p])
  have N0 : N ≠ 0 := Nat.cast_ne_zero.2 ArtinAllFields.EF.An.WeightCharacter.sq_ne
  let l := ArtinSoluble.P.padicLogarithm U / N
  have ln : ‖l‖ ≤ (p : ℝ)⁻¹ := by
    rw [norm_div, ArtinAllFields.EF.An.WeightCharacter.norm_sq_sub, div_one, ArtinAllFields.EF.An.WeightCharacter.norm_log p2 u1]; exact u1
  have lU : NormedSpace.exp l ^ (p ^ 2 - 1) = U := by
    rw [← ArtinAllFields.EF.An.WeightCharacter.exp_nat p2 ln, show N * l = ArtinSoluble.P.padicLogarithm U from mul_div_cancel₀ _ N0, ArtinAllFields.EF.An.WeightCharacter.exp_log p2 u1]
  have h := hX.2 b s l (by rw [ArtinAllFields.EF.An.WeightCharacter.norm_p]; exact ln) lU
  obtain ⟨q, rfl⟩ := hd
  refine isometry_coe.injective ?_
  rw [h, hw]
  simp only [PadicComplex.coe_eq, map_natCast, map_pow]
  rw [ArtinAllFields.EF.An.WeightCharacter.exp_nat p2 ln, pow_mul, lU, hU, pow_mul]
  rfl

end ArtinAllFieldsProofs.DeterminantAtPoint
