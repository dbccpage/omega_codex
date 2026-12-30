import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.BasePointConstruction.Points.SolutionFrame
import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.BasePointConstruction.Induction.FirstDefs
section
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.GrowthAtP
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.LocalAtP ArtinSoluble ArtinSoluble.CA ArtinAllFields.Gal ArtinAllFields.EF.RankInduction₂ Filter IsLocalRing
open scoped Classical Matrix
variable {p : ℕ} [Fact p.Prime] {D : Setting p}

theorem iter_disc {R : Type} [CommRing R] {n : ℕ} (t : Fin n → R) (A : Mat n R) (i : ℕ) :
    (∀ x, ((scaledMul (disc n) t (fun _ => 0) A)^[i] 1) x x = A x x ^ i) ∧
    ∀ x y, x ≠ y → (A x x - A y y) * ((scaledMul (disc n) t (fun _ => 0) A)^[i] 1) x y = A x y * (A x x ^ i - A y y ^ i) := by
  induction i with
  | zero => exact ⟨fun x => by simp, fun x y h => by simp [Matrix.one_apply_ne h]⟩
  | succ i ih =>
    refine ⟨fun x => ?_, fun x y h => ?_⟩
    · rw [Function.iterate_succ_apply', dmul_disc_apply, if_pos rfl, ih.1 x, pow_succ]; ring
    · rw [Function.iterate_succ_apply', dmul_disc_apply, if_neg h, ih.1 y]
      linear_combination (A x x) * ih.2 x y h

theorem mkR_chart {R : Type} [CommRing R] [IsDomain R] {n : ℕ} (S : D.K.Lev) (χ : Fin (n + 1) → 𝔾 p → R)
    (E : Fin (n + 1) → Fin (n + 1) → 𝔾 p → R) (η : TamePrime D.K → Fin (n + 1) → R) (t : Fin n → R)
    (mul : ∀ x, ∀ g ∈ D.F ⊓ D.E.E, ∀ h ∈ D.F ⊓ D.E.E, χ x (g * h) = χ x g * χ x h)
    (unr : ∀ g ∈ inertiaOff D.K.G S.set, mkR D χ E g = 1)
    (chartD : ∀ (v : TamePrime D.K) x, χ x (tau v.1) = 1 + ∑ i, η v i * (χ x (frob v.1) - 1) ^ i.1)
    (comm : ∀ v : TamePrime D.K, v.1 ∈ S.primes → scaledMul (disc n) t (fun _ => 0) (mkR D χ E (tau v.1)) (mkR D χ E (frob v.1)) =
      scaledMul (disc n) t (fun _ => 0) (mkR D χ E (frob v.1)) (mkR D χ E (tau v.1)))
    (sep : ∀ v : TamePrime D.K, v.1 ∈ S.primes → ∀ x y, x ≠ y → χ x (frob v.1) ≠ χ y (frob v.1))
    (ηz : ∀ v : TamePrime D.K, v.1 ∉ S.primes → η v = 0) :
    ∀ v : TamePrime D.K, mkR D χ E (tau v.1) =
      1 + ∑ i, η v i • (scaledMul (disc n) t (fun _ => 0) (mkR D χ E (frob v.1) - 1))^[i] 1 := by
  intro v
  by_cases hv : v.1 ∈ S.primes
  swap
  · rw [ηz v hv]
    simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero, add_zero]
    exact unr (tau v.1) ⟨v.1.place, fun h => hv (S.mem_primes.2 h), (isTau_tau v.2).1.1.1⟩
  have cmF := comm v hv
  set M := mkR D χ E (frob v.1)
  set N := mkR D χ E (tau v.1)
  have Mxx : ∀ x, M x x = χ x (frob v.1) := fun x => mkR_diag χ E (mem_inf_subgroups _) x
  have Nxx : ∀ x, N x x = χ x (tau v.1) := fun x => mkR_diag χ E (mem_inf_subgroups _) x
  ext x y
  by_cases hxy : x = y
  · subst hxy
    rw [Nxx, chartD, Matrix.add_apply, Matrix.one_apply_eq, Matrix.sum_apply]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.smul_apply, smul_eq_mul, (iter_disc t (M - 1) i.1).1 x, Matrix.sub_apply, Matrix.one_apply_eq, Mxx]
  · have hne : χ x (frob v.1) - χ y (frob v.1) ≠ 0 := sub_ne_zero.2 (sep v hv x y hxy)
    have cm := congrFun (congrFun cmF x) y
    simp only [dmul_disc_apply, hxy, if_false, Mxx, Nxx] at cm
    have key : ∀ i : ℕ, (χ x (frob v.1) - χ y (frob v.1)) * ((scaledMul (disc n) t (fun _ => 0) (M - 1))^[i] 1) x y =
        M x y * ((χ x (frob v.1) - 1) ^ i - (χ y (frob v.1) - 1) ^ i) := fun i => by
      have := (iter_disc t (M - 1) i).2 x y hxy
      simp only [Matrix.sub_apply, Matrix.one_apply_eq, Matrix.one_apply_ne hxy, sub_zero, Mxx] at this
      rw [← this]; ring
    refine mul_left_cancel₀ hne ?_
    rw [Matrix.add_apply, Matrix.one_apply_ne hxy, zero_add, Matrix.sum_apply, Finset.mul_sum]
    have cx := chartD v x
    have cy := chartD v y
    have hs : ∑ i : Fin (n + 1), (χ x (frob v.1) - χ y (frob v.1)) * (η v i • (scaledMul (disc n) t (fun _ => 0) (M - 1))^[i.1] 1) x y =
        M x y * (∑ i : Fin (n + 1), η v i * (χ x (frob v.1) - 1) ^ i.1 - ∑ i : Fin (n + 1), η v i * (χ y (frob v.1) - 1) ^ i.1) := by
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Matrix.smul_apply, smul_eq_mul]
      linear_combination (η v i) * key i.1
    rw [hs]
    linear_combination -cm + (M x y) * (cx - cy)

end ArtinAllFieldsProofs.GrowthAtP
end
end

section
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.GrowthAtP
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.LocalAtP ArtinSoluble ArtinSoluble.CA ArtinAllFields.Gal ArtinAllFields.EF.RankInduction₂ Filter IsLocalRing
open scoped Classical Matrix
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] {D : Setting p} {A : D.Cls}

theorem isPl_mkPt {R : Type} [CommRing R] [IsDomain R] {n : ℕ} (S : D.K.Lev) (χ : Fin (n + 1) → 𝔾 p → R)
    (E : Fin (n + 1) → Fin (n + 1) → 𝔾 p → R) (η : TamePrime D.K → Fin (n + 1) → R) (z : WildPrime D.K → Fin (n + 1) → Fin (n + 1) → R)
    (t : Fin n → R) (one : ∀ x, χ x 1 = 1) (e1 : ∀ x y, E x y 1 = 0)
    (mul : ∀ x, ∀ g ∈ D.F ⊓ D.E.E, ∀ h ∈ D.F ⊓ D.E.E, χ x (g * h) = χ x g * χ x h)
    (anti : ∀ x, ∀ g ∈ D.F ⊓ D.E.E, χ x (complexConjugation p * g * (complexConjugation p)⁻¹) * χ x g = 1)
    (coc : ∀ x y, x < y → ∀ g ∈ D.F ⊓ D.E.E, ∀ h ∈ D.F ⊓ D.E.E, E x y (g * h) = χ x g * E x y h + E x y g * χ y h)
    (cont : ∀ x y, IsCont R fun g : D.F.toSubgroup => mkR D χ E g.1 x y)
    (contD : ∀ (v : WildPrime D.K) x, IsCont R fun g : Dec v.1 => χ x g.1.1)
    (tors : ∀ (v : WildPrime D.K) (g : Dec v.1) x, ↑g ∈ Tors v.1 → χ x g.1.1 = 1)
    (unr : ∀ g ∈ inertiaOff D.K.G S.set, mkR D χ E g = 1)
    (triv : ∀ v : WildPrime D.K, base D v = v → ∀ (g : Dec v.1) x y, x ≠ y → mkR D χ E g.1.1 x y = z v x y * (χ y g.1.1 - χ x g.1.1))
    (chartD : ∀ (v : TamePrime D.K) x, χ x (tau v.1) = 1 + ∑ i, η v i * (χ x (frob v.1) - 1) ^ i.1)
    (comm : ∀ v : TamePrime D.K, v.1 ∈ S.primes → scaledMul (disc n) t (fun _ => 0) (mkR D χ E (tau v.1)) (mkR D χ E (frob v.1)) =
      scaledMul (disc n) t (fun _ => 0) (mkR D χ E (frob v.1)) (mkR D χ E (tau v.1)))
    (sep : ∀ v : TamePrime D.K, v.1 ∈ S.primes → ∀ x y, x ≠ y → χ x (frob v.1) ≠ χ y (frob v.1))
    (ηz : ∀ v : TamePrime D.K, v.1 ∉ S.primes → η v = 0) :
    IsPlainSolution (disc n) D.F R S (mkPt D χ E η z t) where
  toIsPlainLocalData := mkPt_loc χ E η z t one mul contD tors (mkPt_link χ E t one e1 mul anti η z)
  junk := mkR_eq_one_of_notMem_or_eq χ E one e1
  mul := mkR_mul χ E t one e1 mul anti coc
  cont := cont
  x _ := rfl
  unr := unr
  chart := mkR_chart S χ E η t mul unr chartD comm sep ηz
  η_zero := ηz
  j_e _ := rfl
  frame := mkPt_frame χ E t one e1 mul anti coc η z triv
  j_link := mkPt_j_link χ E η z t one e1

end ArtinAllFieldsProofs.GrowthAtP
end
end
