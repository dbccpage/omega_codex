import Gln.ArtinConjecture.GaloisFields.LieTheory.WeylIntegrationSpecialUnitary.CasimirRadial
import Mathlib.Data.Fin.Tuple.Sort
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open AddMonoidAlgebra Equiv
noncomputable section
namespace ArtinGaloisProofs.SpecialUnitaryWeylMoments
variable {N : ℕ}

theorem Qv_comp_perm (w : Fin N → ℤ) (σ : Perm (Fin N)) : DifferenceQuadraticForm (w ∘ σ) = DifferenceQuadraticForm w := by
  simp only [DifferenceQuadraticForm, Function.comp]
  rw [Equiv.sum_comp σ (fun i => ∑ j, (w i - w (σ j)) ^ 2)]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact Equiv.sum_comp σ (fun j => (w i - w j) ^ 2)

theorem gap (u : Fin N → ℤ) (hu : StrictMono u) (a b : Fin N) (h : a ≤ b) : ((b : ℕ) : ℤ) - a ≤ u b - u a := by
  obtain ⟨a, ha⟩ := a; obtain ⟨b, hb⟩ := b
  simp only [Fin.mk_le_mk] at h
  induction b, h using Nat.le_induction with
  | base => simp
  | succ b hab ih =>
    have h1 := ih (by omega)
    have h2 : u ⟨b, by omega⟩ < u ⟨b + 1, hb⟩ := hu (by simp [Fin.lt_def])
    push_cast at h1 ⊢; omega

theorem shape (w : Fin N → ℤ) (hinj : Function.Injective w) (hQ : DifferenceQuadraticForm w ≤ QuadraticFormRho N) :
    ∃ (σ : Perm (Fin N)) (j : ℤ), ∀ a, w a = rho N (σ a) + j := by
  set τ := Tuple.sort w
  set u := w ∘ τ
  have hmono : Monotone u := Tuple.monotone_sort w
  have hsm : StrictMono u := hmono.strictMono_of_injective (hinj.comp τ.injective)
  have hQu : DifferenceQuadraticForm u = DifferenceQuadraticForm w := Qv_comp_perm w τ
  have hterm : ∀ a b : Fin N, (((a : ℕ) : ℤ) - b) ^ 2 ≤ (u a - u b) ^ 2 := fun a b => by
    rcases le_total a b with h | h
    · have := gap u hsm a b h
      have h0 : (0:ℤ) ≤ ((b:ℕ):ℤ) - a := by have := Fin.le_def.1 h; omega
      nlinarith [mul_nonneg (sub_nonneg.2 this) (show (0:ℤ) ≤ (u b - u a) + (((b:ℕ):ℤ) - a) by linarith)]
    · have := gap u hsm b a h
      have h0 : (0:ℤ) ≤ ((a:ℕ):ℤ) - b := by have := Fin.le_def.1 h; omega
      nlinarith [mul_nonneg (sub_nonneg.2 this) (show (0:ℤ) ≤ (u a - u b) + (((a:ℕ):ℤ) - b) by linarith)]
  have hsum : DifferenceQuadraticForm u = QuadraticFormRho N := by
    apply le_antisymm (hQu ▸ hQ)
    simp only [QuadraticFormRho, DifferenceQuadraticForm, rho]
    exact Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => hterm a b
  have heq : ∀ a b : Fin N, (u a - u b) ^ 2 = (((a : ℕ) : ℤ) - b) ^ 2 := by
    have h0 : ∑ a : Fin N, ∑ b : Fin N, ((u a - u b) ^ 2 - (((a : ℕ) : ℤ) - b) ^ 2) = 0 := by
      simp only [Finset.sum_sub_distrib]; rw [show ∑ a : Fin N, ∑ b : Fin N, (u a - u b) ^ 2 = DifferenceQuadraticForm u from rfl, hsum]
      simp [QuadraticFormRho, DifferenceQuadraticForm, rho]
    have hnn : ∀ a ∈ (Finset.univ : Finset (Fin N)), 0 ≤ ∑ b : Fin N, ((u a - u b) ^ 2 - (((a : ℕ) : ℤ) - b) ^ 2) :=
      fun a _ => Finset.sum_nonneg fun b _ => by have := hterm a b; linarith
    intro a b
    have h1 := (Finset.sum_eq_zero_iff_of_nonneg hnn).1 h0 a (Finset.mem_univ a)
    have h2 := (Finset.sum_eq_zero_iff_of_nonneg (fun b _ => by have := hterm a b; linarith)).1 h1 b (Finset.mem_univ b)
    linarith
  rcases Nat.eq_zero_or_pos N with hN | hN
  · subst hN; exact ⟨1, 0, fun a => a.elim0⟩
  set z : Fin N := ⟨0, hN⟩
  refine ⟨τ.symm, u z, fun a => ?_⟩
  have key : ∀ b : Fin N, u b = (b : ℕ) + u z := fun b => by
    have h1 := heq b z
    have h2 := gap u hsm z b (Fin.le_def.2 (Nat.zero_le _))
    simp only [z] at h1 h2; push_cast at h1 h2 ⊢
    have h3 : (u b - u ⟨0, hN⟩ - ((b : ℕ) : ℤ)) * (u b - u ⟨0, hN⟩ + ((b : ℕ) : ℤ)) = 0 := by
      simp only [sub_zero] at h1 h2; nlinarith
    rcases mul_eq_zero.1 h3 with h | h
    · linarith
    · have : (0:ℤ) ≤ ((b : ℕ) : ℤ) := by positivity
      simp only [sub_zero] at h2; nlinarith
  have := key (τ.symm a)
  simp only [u, Function.comp, Equiv.apply_symm_apply] at this
  rw [this]; simp [rho]; rfl

def permWeightAddEquiv (σ : Perm (Fin N)) : (Fin N → ℤ) ≃+ (Fin N → ℤ) where
  toFun v := v ∘ σ.symm
  invFun v := v ∘ σ
  left_inv v := by ext; simp
  right_inv v := by ext; simp
  map_add' v w := rfl
def pa (σ : Perm (Fin N)) : LL N ≃+* LL N := AddMonoidAlgebra.mapDomainRingEquiv ℂ (permWeightAddEquiv σ)

theorem coeff_pa_eq_coeff_comp (σ : Perm (Fin N)) (x : LL N) (w : Fin N → ℤ) : (pa σ x).coeff w = x.coeff (w ∘ σ) := by
  simp [pa, Finsupp.equivMapDomain_apply, permWeightAddEquiv]

theorem pa_mo_eq_mo_comp_symm (σ : Perm (Fin N)) (v : Fin N → ℤ) : pa σ (mo v) = mo (v ∘ σ.symm) := by
  simp [pa, mo, permWeightAddEquiv]

theorem pa_Tp_eq_Tp_apply (σ : Perm (Fin N)) (i : Fin N) (z : ℤ) : pa σ (TorusCoordinatePower i z) = TorusCoordinatePower (σ i) z := by
  rw [TorusCoordinatePower, pa_mo_eq_mo_comp_symm, TorusCoordinatePower]; congr 1; ext a; simp [Pi.single_apply, Equiv.symm_apply_eq]

theorem pa_pk_eq_pk (σ : Perm (Fin N)) (k : ℤ) : pa σ (pk k) = pk k := by
  simp only [pk, map_sum]
  rw [show ∑ i, pa σ (mo (Pi.single i k)) = ∑ i, TorusCoordinatePower (σ i) k from Finset.sum_congr rfl fun i _ => pa_Tp_eq_Tp_apply σ i k]
  exact Equiv.sum_comp σ (fun i => TorusCoordinatePower i k)

theorem pa_evT_eq_evT (σ : Perm (Fin N)) (Q : TracePolynomial) : pa σ (evT N Q) = evT N Q := by
  induction Q using MvPolynomial.induction_on with
  | C c =>
    simp only [evT, MvPolynomial.aeval_C, Algebra.algebraMap_eq_smul_one]
    ext w; rw [coeff_pa_eq_coeff_comp]
    have h : (w ∘ σ = 0) ↔ (w = 0) := ⟨fun h => by
      ext a; have := congrFun h (σ.symm a); simpa using this, fun h => by subst h; rfl⟩
    simp only [AddMonoidAlgebra.one_def, AddMonoidAlgebra.smul_single', mul_one, AddMonoidAlgebra.coeff_single,
      Finsupp.single_apply]
    by_cases hw : w = 0
    · rw [if_pos (h.2 hw).symm, if_pos hw.symm]
    · rw [if_neg (fun e => hw (h.1 e.symm)), if_neg (Ne.symm hw)]
  | add p q hp hq => rw [map_add, map_add, hp, hq]
  | mul_X p k hp => rw [map_mul, map_mul, hp]; simp [evT, pa_pk_eq_pk]

theorem pa_Av_eq_sign_mul (σ : Perm (Fin N)) : pa σ (LaurentVandermonde N) = ((σ.sign : ℤ) : LL N) * LaurentVandermonde N := by
  rw [Av_eq_det_vandermonde]
  have := RingHom.map_det (pa σ).toRingHom (Matrix.vandermonde fun i : Fin N => TorusCoordinatePower i 1)
  simp only [RingEquiv.toRingHom_eq_coe, RingHom.coe_coe] at this
  rw [this]
  have hM : (pa σ).toRingHom.mapMatrix (Matrix.vandermonde fun i : Fin N => TorusCoordinatePower i 1) =
      (Matrix.vandermonde fun i : Fin N => TorusCoordinatePower i 1).submatrix σ id := by
    ext a b; simp [Matrix.vandermonde_apply, pa_Tp_eq_Tp_apply]
  simp only [RingEquiv.toRingHom_eq_coe] at hM
  rw [hM, Matrix.det_permute]

theorem alt_coeff (f : LL N) (hf : ∀ σ : Perm (Fin N), pa σ f = f) (σ : Perm (Fin N)) (w : Fin N → ℤ) :
    (LaurentVandermonde N * f).coeff (w ∘ σ) = (σ.sign : ℤ) * (LaurentVandermonde N * f).coeff w := by
  have h := congrArg (fun x => x.coeff w) (show pa σ (LaurentVandermonde N * f) = ((σ.sign : ℤ) : LL N) * (LaurentVandermonde N * f) by
    rw [map_mul, pa_Av_eq_sign_mul, hf, mul_assoc])
  simp only [coeff_pa_eq_coeff_comp] at h
  rw [h, show ((σ.sign : ℤ) : LL N) = ((σ.sign : ℤ) : ℂ) • (1 : LL N) by rw [Int.cast_smul_eq_zsmul, zsmul_one], smul_mul_assoc, one_mul,
    AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul]

def cst (j : ℤ) : Fin N → ℤ := fun _ => j
def vs (σ : Perm (Fin N)) : Fin N → ℤ := fun a => ((σ.symm a : ℕ) : ℤ)

theorem vs_eq_rho_comp_symm (σ : Perm (Fin N)) : vs σ = rho N ∘ σ.symm := rfl

theorem coeff_laurentMonomial₂ (v w : Fin N → ℤ) : (mo v).coeff w = if v = w then 1 else 0 := by
  simp [mo, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]

theorem coeff_Av_eq_sum_sign (w : Fin N → ℤ) : (LaurentVandermonde N).coeff w = ∑ σ : Perm (Fin N), if vs σ = w then ((σ.sign : ℤ) : ℂ) else 0 := by
  rw [Av_eq_sum_sign_smul_mo]
  simp only [AddMonoidAlgebra.coeff_sum, Finsupp.coe_finset_sum, Finset.sum_apply, AddMonoidAlgebra.coeff_smul_apply,
    smul_eq_mul]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [show (fun a => ((σ.symm a : ℕ) : ℤ)) = vs σ from rfl, coeff_laurentMonomial₂]; split_ifs <;> simp

theorem sum_vs_eq_sum_rho (σ : Perm (Fin N)) : ∑ a, vs σ a = ∑ a, rho N a := by
  simp only [vs, rho]; exact Equiv.sum_comp σ.symm (fun a => ((a : ℕ) : ℤ))

theorem eq_of_vs_add_cst_eq (hN : 0 < N) (σ π : Perm (Fin N)) (j j' : ℤ) (h : vs σ + cst j = vs π + cst j') : σ = π ∧ j = j' := by
  have hs := congrArg (fun v => ∑ a, v a) h
  simp only [Pi.add_apply, Finset.sum_add_distrib, sum_vs_eq_sum_rho, cst, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul] at hs
  have hj : j = j' := by
    have : (N : ℤ) * j = N * j' := by linarith
    exact mul_left_cancel₀ (by exact_mod_cast hN.ne') this
  subst hj
  refine ⟨?_, rfl⟩
  have h2 : vs σ = vs π := by simpa using h
  have h3 : σ.symm = π.symm := by
    ext a; have := congrFun h2 a; simp only [vs] at this; exact_mod_cast this
  simpa using congrArg Equiv.symm h3

theorem laurentVandermonde_ne_zero : LaurentVandermonde N ≠ 0 := by
  intro h
  have := congrArg (fun x => x.coeff (vs (1 : Perm (Fin N)))) h
  simp only [coeff_Av_eq_sum_sign, AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply] at this
  rw [Finset.sum_eq_single (1 : Perm (Fin N))] at this
  · simp at this
  · intro π _ hπ; rw [if_neg]; intro e
    apply hπ
    have h3 : π.symm = (1 : Perm (Fin N)).symm := by
      ext a; have := congrFun e a; simp only [vs] at this; exact_mod_cast this
    simpa using congrArg Equiv.symm h3
  · simp

theorem kernel (hN : 0 < N) (f : LL N) (hf : ∀ σ, pa σ f = f) (hs : ∀ w, (LaurentVandermonde N * f).coeff w ≠ 0 → DifferenceQuadraticForm w = QuadraticFormRho N) :
    ∀ w, f.coeff w ≠ 0 → ∃ j : ℤ, w = cst j := by
  set a := LaurentVandermonde N * f with ha_def
  have hrep : ∀ u, a.coeff u ≠ 0 → ∃ (σ : Perm (Fin N)) (j : ℤ), u = vs σ + cst j := by
    intro u hu
    have hinj : Function.Injective u := by
      intro x y hxy; by_contra hne
      have h1 := alt_coeff f hf (Equiv.swap x y) u
      have hfix : u ∘ Equiv.swap x y = u := by
        ext z; simp only [Function.comp, Equiv.swap_apply_def]; split_ifs with h1 h2 <;> simp_all
      rw [hfix, Equiv.Perm.sign_swap hne] at h1; push_cast at h1
      exact hu (by linear_combination h1 / 2)
    obtain ⟨σ, j, h⟩ := shape u hinj (le_of_eq (hs u hu))
    exact ⟨σ.symm, j, by ext x; simp [h, vs, cst, rho]⟩
  have halt : ∀ (σ : Perm (Fin N)) j, a.coeff (vs σ + cst j) = ((σ.sign : ℤ) : ℂ) * a.coeff (rho N + cst j) := by
    intro σ j
    have : vs σ + cst j = (rho N + cst j) ∘ σ.symm := by ext x; simp [vs, cst, rho]
    rw [this, alt_coeff f hf σ.symm, Equiv.Perm.sign_symm]
  have hinjJ : Set.InjOn (fun j : ℤ => rho N + cst j) ((fun j => rho N + cst j) ⁻¹' (a.coeff.support : Set _)) := by
    intro x _ y _ h
    have := congrFun h ⟨0, hN⟩; simpa [cst] using this
  set J : Finset ℤ := (a.coeff.support).preimage (fun j => rho N + cst j) hinjJ
  have hJ : ∀ j, j ∈ J ↔ a.coeff (rho N + cst j) ≠ 0 := fun j => by simp [J]
  set c : LL N := ∑ j ∈ J, a.coeff (rho N + cst j) • mo (cst j)
  have hc : ∀ u, (c * LaurentVandermonde N).coeff u = ∑ j ∈ J, a.coeff (rho N + cst j) * (LaurentVandermonde N).coeff (-cst j + u) := by
    intro u
    simp only [c, Finset.sum_mul, AddMonoidAlgebra.coeff_sum, Finsupp.coe_finset_sum, Finset.sum_apply, smul_mul_assoc,
      AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul, mo, AddMonoidAlgebra.coeff_single_mul_apply, one_mul]
  have hsg : ∀ σ : Perm (Fin N), ((σ.sign : ℤ) : ℂ) ≠ 0 := fun σ => by
    rcases Int.units_eq_one_or σ.sign with h | h <;> simp [h]
  have heq : a = c * LaurentVandermonde N := by
    ext u; rw [hc]
    by_cases hu : a.coeff u = 0
    · rw [hu]; symm; refine Finset.sum_eq_zero fun j hj => ?_
      by_cases hA : (LaurentVandermonde N).coeff (-cst j + u) = 0
      · rw [hA, mul_zero]
      · exfalso
        rw [coeff_Av_eq_sum_sign] at hA
        obtain ⟨π, _, hπ⟩ := Finset.exists_ne_zero_of_sum_ne_zero hA
        have e : vs π = -cst j + u := by by_contra h; exact hπ (if_neg h)
        have hu' : u = vs π + cst j := by rw [e]; abel
        rw [hu', halt] at hu
        exact ((hJ j).1 hj) ((mul_eq_zero.1 hu).resolve_left (hsg π))
    · obtain ⟨σ, j0, rfl⟩ := hrep u hu
      have hj0 : j0 ∈ J := (hJ j0).2 (by intro h; apply hu; rw [halt, h, mul_zero])
      rw [Finset.sum_eq_single j0]
      · rw [coeff_Av_eq_sum_sign, Finset.sum_eq_single σ, if_pos (by abel), halt]
        · ring
        · intro π _ hπ; rw [if_neg]; intro e; apply hπ
          exact (eq_of_vs_add_cst_eq hN π σ j0 j0 (by rw [e]; abel)).1
        · simp
      · intro j _ hne; rw [coeff_Av_eq_sum_sign, Finset.sum_eq_zero, mul_zero]; intro π _; rw [if_neg]; intro e
        apply hne; exact (eq_of_vs_add_cst_eq hN π σ j j0 (by rw [e]; abel)).2
      · intro h; exact absurd hj0 h
  have hfc : f = c := by
    apply mul_left_cancel₀ (laurentVandermonde_ne_zero (N := N))
    rw [← ha_def, heq, mul_comm]
  intro w hw
  rw [hfc] at hw
  simp only [c, AddMonoidAlgebra.coeff_sum, Finsupp.coe_finset_sum, Finset.sum_apply, AddMonoidAlgebra.coeff_smul_apply,
    smul_eq_mul, coeff_laurentMonomial₂] at hw
  obtain ⟨j, _, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero hw
  by_cases h : cst j = w
  · exact ⟨j, h.symm⟩
  · exact absurd (by rw [if_neg h, mul_zero]) hj
end ArtinGaloisProofs.SpecialUnitaryWeylMoments
