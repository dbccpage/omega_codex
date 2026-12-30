import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Bundles.Signs.LagrangianBlocks
noncomputable section
namespace ArtinSoluble.L.LagrangianBundles.Tr
open Charts Function Matrix Module LagrangianSigns
variable {ι G C κ : Type} [Fintype ι] [DecidableEq ι] [Group G] [Fintype G] [DecidableEq G] [CommRing C] [Field κ] [Algebra κ C]

variable (κ) in
structure Taut (χ : G →* C) where
  b : Basis G κ C
  eq : ∀ g, b g = χ g⁻¹
  univ : ∀ (A : Type) [CommRing A] [Algebra κ A] (η : G →* A), ∃ f : C →ₐ[κ] A, ∀ g, f (χ g) = η g

namespace Taut
variable {χ : G →* C} (T : Taut κ χ) (u v : ι × G ⊕ ι × G → κ)

theorem proj_eq (k) : proj χ v k = ∑ g, v (k.map (·, g) (·, g)) • T.b g := by simp only [proj_apply, T.eq, Algebra.smul_def, mul_comm]
theorem repr_proj (k g) : T.b.repr (proj χ v k) g = v (k.map (·, g) (·, g)) := by rw [T.proj_eq, Basis.repr_sum_self]

theorem repr_mul (g h) (a : C) : T.b.repr (χ g * a) h = T.b.repr a (g * h) :=
  LinearMap.congr_fun (T.b.ext (f₁ := T.b.coord h ∘ₗ .mulLeft κ (χ g)) (f₂ := T.b.coord (g * h)) fun x => by
    have : χ g * T.b x = T.b (g⁻¹ * x) := by simp [T.eq, mul_comm]
    simp [this, Finsupp.single_apply, inv_mul_eq_iff_eq_mul]) a

theorem coord_emb : T.b.coord 1 ∘ emb χ (proj χ v) = v := by ext (k | k) <;> simp [T.repr_mul, T.repr_proj]

theorem coord_form : T.b.coord 1 (form id (proj χ u) (proj χ v)) = form (Prod.map id (·⁻¹)) u v := by
  simp [form, T.proj_eq u, Finset.sum_mul, T.eq, T.repr_mul, T.repr_proj, Fintype.sum_prod_type, Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => Fintype.sum_equiv (.inv G) _ _ (by simp)

include T in
theorem exists_frame (N : Matrix (ι ⊕ ι) ι C) : ∃ F : Matrix (ι × G ⊕ ι × G) (ι × G) κ, (∀ v, v ∈ colSpan F ↔ proj χ v ∈ colSpan N) ∧
    (∀ (g : G) a, pluckerVector₂ F (Sum.map (Prod.map id (g * ·)) (Prod.map id (g * ·)) ∘ a ∘ Prod.map id (g⁻¹ * ·)) = pluckerVector₂ F a) ∧
    ∀ x, phi (pluckerVector₂ F) (x ∘ Prod.fst) = Algebra.norm κ (phi (pluckerVector₂ N) (algebraMap κ C ∘ x)) := by
  let F : Matrix (ι × G ⊕ ι × G) (ι × G) κ := of fun k j => T.b.repr (N (k.map (·.1) (·.1)) j.1 * T.b j.2) (k.elim (·.2) (·.2))
  have mul y : proj χ (F *ᵥ y) = N *ᵥ fun j => ∑ g, y (j, g) • T.b g := funext fun k => T.b.ext_elem fun g => by
    rw [T.repr_proj]; cases k <;> simp [F, mulVec, dotProduct, Fintype.sum_prod_type, Finset.mul_sum, mul_comm (y _)]
  refine ⟨F, fun v => ⟨fun ⟨y, e⟩ => e ▸ ⟨_, (mul y).symm⟩, fun ⟨y, e⟩ => ⟨fun j => T.b.repr (y j.1) j.2, ?_⟩⟩, fun g a => ?_, fun x => ?_⟩
  · rw [← T.coord_emb v, ← e, mulVecLin_apply, ← T.coord_emb (F *ᵥ _), mul]; simp only [Basis.sum_repr]; rfl
  · rw [pluckerVector₂, ← det_submatrix_equiv_self ((Equiv.refl ι).prodCongr (.mulLeft g))]
    refine congrArg det (Matrix.ext fun ⟨i, x⟩ ⟨j, y⟩ => ?_)
    have : χ g * T.b (g * y) = T.b y := by rw [T.eq, T.eq, mul_comm, ← map_mul]; simp
    cases e : a (i, x) <;> simp [F, e, ← T.repr_mul g, mul_left_comm (χ g), this]
  · rw [phi_pluck, phi_pluck, Algebra.norm_eq_matrix_det T.b]
    refine .trans (congrArg det (Matrix.ext fun i j => ?_)) (det_det _ (Algebra.leftMulMatrix T.b).toRingHom).symm
    simp [slM, F, ← Algebra.smul_def, Algebra.leftMulMatrix_eq_repr_mul, add_mul]

end Taut

variable {p k : ℕ} [hp : Fact p.Prime] [CharP κ p] {ω : G →* ℤˣ} (pow : ∀ g, ω g = 1 → g ^ p ^ k = 1)
include pow

theorem char_eq (η : G →* κ) : ∃ b, ∀ g, η g = ((cond b ω 1 : G →* ℤˣ) g : ℤ) := by
  have one g (h : ω g = 1) : η g = 1 := (iterateFrobenius κ p k).injective (by simp [iterateFrobenius_def, ← map_pow, pow g h])
  by_cases! h : ∀ g, η g = 1
  · exact ⟨false, by simpa⟩
  obtain ⟨s, h⟩ := h
  have a := (Int.units_eq_one_or _).resolve_left (mt (one s) h)
  have b := (mul_self_eq_one_iff.1 (η.map_mul s s ▸ one _ (by simp))).resolve_left h
  refine ⟨true, fun g => (Int.units_eq_one_or (ω g)).elim (fun e => by simp [e, one g e]) fun e => ?_⟩
  simpa [e, b, neg_eq_iff_eq_neg] using one (g * s) (by simp [a, e])

variable (κ) in
theorem exists_taut (odd : p ≠ 2) (comm : ∀ g h : G, g * h = h * g) (surj : Surjective ω) :
    ∃ (A : Type) (_ : CommRing A) (_ : IsLocalRing A) (_ : Algebra κ A) (_ : Module.Finite κ A) (η : G →* A) (χ : G →* Bool → A) (_ : Taut κ χ),
      (∀ g, g ^ 2 = 1 → η g = 1) ∧ (∀ g b, χ g b = ((cond b ω 1 : G →* ℤˣ) g : ℤ) * η g) ∧
      (∀ (A' : Type) [CommRing A'] [Algebra κ A'] (η' : G →* A'), (∀ g, g ^ 2 = 1 → η' g = 1) → ∃ f : A →ₐ[κ] A', ∀ g, f (η g) = η' g) ∧
      ∃ m, Fintype.card G = 2 * m ∧ ∀ (π : A →ₐ[κ] κ) (a : Bool → A), Algebra.norm κ a = (∏ b, π (a b)) ^ m := by
  classical
  let _ : CommGroup G := { mul_comm := comm }
  obtain ⟨n, hn⟩ := ((hp.out.odd_of_ne_two odd).pow (n := k)).add_one.two_dvd
  let ν : G →* ω.ker := (powMonoidHom (p ^ k + 1)).codRestrict _ fun g => by simp [hn, pow_mul]
  have ν1 g (h : g ^ 2 = 1) : ν g = 1 := Subtype.ext (by simp [ν, hn, pow_mul, h])
  have ν2 (g : ω.ker) : ν g = g := Subtype.ext (by simp [ν, pow_succ, pow _ g.2])
  have sq (g : G) : (g ^ p ^ k) ^ 2 = 1 := by rw [pow_right_comm, pow]; simp
  obtain ⟨σ, σ1, σ2⟩ : ∃ σ, ν σ = 1 ∧ ω σ = -1 :=
    (surj (-1)).elim fun g e => ⟨_, ν1 _ (sq g), by rw [map_pow, e]; exact (hp.out.odd_of_ne_two odd).pow.neg_one_pow⟩
  let A := MonoidAlgebra κ ω.ker
  let η : G →* A := (MonoidAlgebra.of _ _).comp ν
  obtain ⟨χ, hχ⟩ : ∃ χ : G →* Bool → A, ∀ g b, χ g b = ((cond b ω 1 : G →* ℤˣ) g : ℤ) * MonoidAlgebra.of κ _ (ν g) :=
    ⟨MonoidHom.pi fun b => (Int.castRingHom A).toMonoidHom.comp ((Units.coeHom ℤ).comp (cond b ω 1)) * η, fun _ _ => rfl⟩
  have card : Fintype.card G = 2 * finrank κ A := by
    rw [finrank_eq_nat_card_basis (MonoidAlgebra.basis _ κ), ← Nat.card_eq_fintype_card, ← ω.ker.index_mul_card, Subgroup.index_ker,
      ω.range_eq_top.2 surj, Subgroup.card_top]; simp
  have ind (P : A → Prop) := @MonoidAlgebra.induction_on κ ω.ker _ _ P
  let E := MonoidAlgebra.lift κ _ G χ
  have onto : Surjective E := fun a => by
    have of g : χ g ∈ E.range := ⟨_, MonoidAlgebra.lift_of _ _⟩
    have c (a : A) : (fun _ => a) ∈ E.range := ind (fun a => (fun _ => a) ∈ E.range) a (fun g => by convert of g; rw [hχ, ν2]; cases ‹Bool› <;> simp [show ω g = 1 from g.2])
      (fun _ _ => E.range.add_mem) fun r _ h => E.range.smul_mem h r
    change a ∈ E.range
    convert E.range.smul_mem (add_mem (c (a false + a true)) (mul_mem (of σ) (c (a false - a true)))) 2⁻¹
    rw [eq_inv_smul_iff₀ (Ring.two_ne_zero (by rwa [ringChar.eq κ p])), two_smul]
    funext b
    simp only [Pi.add_apply, Pi.mul_apply, hχ, σ1, map_one]
    cases b <;> simp [σ2] <;> ring
  let e := AlgEquiv.ofBijective E ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := E.toLinearMap) (by
    rw [finrank_eq_card_basis (MonoidAlgebra.basis G κ), card, finrank_pi_fintype]; simp)).2 onto, onto⟩
  have he g : e (.of _ _ g) = χ g := MonoidAlgebra.lift_of _ _
  have := charP_of_injective_algebraMap (algebraMap κ A).injective p
  have frob (π : A →ₐ[κ] κ) (a : A) : a ^ p ^ k = algebraMap κ A (π (a ^ p ^ k)) := ind (fun a => a ^ p ^ k = algebraMap κ A (π (a ^ p ^ k))) a
    (fun g => by rw [← map_pow, show g ^ p ^ k = 1 from Subtype.ext (pow _ g.2), map_one, map_one, map_one])
    (fun a b h l => by rw [add_pow_char_pow, map_add, map_add, ← h, ← l]) fun r a h => by rw [smul_pow, map_smul, smul_eq_mul, map_mul, ← h, Algebra.smul_def]
  refine ⟨A, inferInstance, .of_isUnit_or_isUnit_one_sub_self fun a => ?_, inferInstance, inferInstance, η, χ,
    ⟨((MonoidAlgebra.basis G κ).map e.toLinearEquiv).reindex (.inv G), fun g => by simp [← he], fun A _ _ η =>
      ⟨(MonoidAlgebra.lift κ _ G η).comp e.symm, fun g => by simp [← he]⟩⟩, fun g h => (congrArg _ (ν1 g h)).trans (map_one (MonoidAlgebra.of κ _)), hχ,
    fun A' _ _ η' h => ⟨MonoidAlgebra.lift κ _ _ (η'.comp ω.ker.subtype), fun g => (MonoidAlgebra.lift_of _ _).trans ?_⟩, _, card, fun π a => ?_⟩
  · have π : A →ₐ[κ] κ := MonoidAlgebra.lift κ _ _ 1
    have u a (h : π a ≠ 0) : IsUnit a := by rw [← isUnit_pow_iff (NeZero.ne (p ^ k)), frob π, map_pow]; exact (h.isUnit.pow _).map _
    exact (ne_or_eq (π a) 0).imp (u a) fun h => u _ (by simp [h])
  · change η' (g ^ (p ^ k + 1)) = _
    rw [pow_succ, map_mul, h _ (sq g), one_mul]
  · rw [← Finset.prod_pow]
    refine (LinearMap.det_pi fun b => Algebra.lmul κ A (a b)).trans (Finset.prod_congr rfl fun b _ => (iterateFrobenius κ p k).injective ?_)
    rw [← Algebra.norm_apply, iterateFrobenius_def, iterateFrobenius_def, ← map_pow, frob π, Algebra.norm_algebraMap, map_pow, pow_right_comm]

end ArtinSoluble.L.LagrangianBundles.Tr
