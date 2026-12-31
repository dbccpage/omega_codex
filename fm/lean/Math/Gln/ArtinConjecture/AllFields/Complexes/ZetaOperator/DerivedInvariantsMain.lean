import Gln.ArtinConjecture.AllFields.Complexes.ZetaOperator.DerivedInvariants.Bockstein
noncomputable section
namespace ArtinAllFields.Zeta
open Ch
variable {A M M' T T' P : Type} [CommRing A] {q k : ℕ} {e n : ℤ} [AddCommGroup M] [DifferentialGrading M] [Module (Cyc A q) M]
  [AddCommGroup M'] [DifferentialGrading M'] [Module (Cyc A q) M'] [AddCommGroup T] [DifferentialGrading T] [Module A T] [AddCommGroup T'] [DifferentialGrading T'] [Module A T']
  [AddCommGroup P] [DifferentialGrading P] [Module A P] {red : M → T} {red' : M' → T'} {F F' : M →ₗ[Cyc A q] M'} {κ : T → T} {κ' : T' → T'}

theorem IsCyc.aug_per (c : IsCyc A q) (k : ℕ) : Cyc.aug A q (per A q k) = 0 := DerivedInvariants.aug_per c k
theorem IsCyc.per_mul (c : IsCyc A q) (k : ℕ) : per A q k * per A q (k + 1) = 0 := DerivedInvariants.per_mul c k
omit [DifferentialGrading M] in
theorem IsCyc.exact (c : IsCyc A q) [Module.Projective (Cyc A q) M] {x : M} (h : per A q k • x = 0) : ∃ y, x = per A q (k + 1) • y := DerivedInvariants.per_exact c h

namespace Fix
variable {y : Fix A q M}
theorem mem_iff : y ∈ DifferentialGrading.X n ↔ ∀ k : ℕ, y k ∈ DifferentialGrading.X (n + k) := DerivedInvariants.mem_iff
theorem d_zero (y : Fix A q M) : d y 0 = d (y 0) := DerivedInvariants.d_zero y
theorem d_succ (y : Fix A q M) (k : ℕ) : d y (k + 1) = (-1 : ℤ) ^ (k + 1) • d (y (k + 1)) + per A q k • y k := DerivedInvariants.d_succ y k
theorem isHom_map (h : IsHom e F) : IsHom e (map F) := DerivedInvariants.isHom_map h
theorem htpy_map (h : Htpy (Cyc A q) e F F') : Htpy A e (map F) (map F') := DerivedInvariants.htpy_map h

variable (h : IsDifferentialGraded (Cyc A q) M)
include h
theorem d_smul (a : A) (y : Fix A q M) : d (a • y) = a • d y := DerivedInvariants.d_smul h a y
theorem smul_mem (a : A) (m : y ∈ DifferentialGrading.X n) : a • y ∈ DifferentialGrading.X n := DerivedInvariants.smul_mem h a m
theorem d_mem (m : y ∈ DifferentialGrading.X n) : d y ∈ DifferentialGrading.X (n - 1) := DerivedInvariants.d_mem h m
theorem exists_homog (m : y ∈ DifferentialGrading.X n) : (∃ z, d z = y) → ∃ z ∈ DifferentialGrading.X (n + 1), d z = y := DerivedInvariants.exists_homog h m
theorem map_act (h' : IsDifferentialGraded (Cyc A q) M') (hF : Deg e F) (k : ℕ) (y) : map F (act k y) = (e.negOnePow : ℤ) ^ k • act k (map F y) := DerivedInvariants.map_act h h' hF k y
theorem act_zero : act 0 y = y := DerivedInvariants.act_zero
theorem act_add_two : act (k + 2) y = act 2 (act k y) := DerivedInvariants.act_add_two h

variable (c : IsCyc A q)
include c
theorem dd (y : Fix A q M) : d (d y) = 0 := DerivedInvariants.dd h c y
theorem isHom_act (k : ℕ) : IsHom (-k) (act k : Fix A q M → _) := DerivedInvariants.isHom_act h c k

theorem top_surj (ex : ∀ m > n, ExactAt M m) {x : M} (m : x ∈ DifferentialGrading.X n) (cy : d x = 0) (inv : ∃ z, d z = per A q 0 • x) :
    ∃ y : Fix A q M, y ∈ DifferentialGrading.X n ∧ d y = 0 ∧ y 0 = x := DerivedInvariants.top_surj h c ex m cy inv
theorem top_inj (ex : ∀ m > n, ExactAt M m) (m : y ∈ DifferentialGrading.X n) (cy : d y = 0) (b : ∃ z, d z = y 0) : ∃ z, d z = y := DerivedInvariants.top_inj h c ex m cy b

theorem expand {J : Type} [Fintype J] {n : J → ℤ} (hT : IsDifferentialGraded A T) (hP : IsDifferentialGraded A P) [Module.Projective A P]
    {i : J → T →ₗ[A] Fix A q M} (hi : ∀ j, IsHom (n j) (i j)) {φ : J → M →ₛₗ[(Cyc.aug A q).toRingHom] T} (hφ : ∀ j, IsHom (-n j) (φ j))
    {H : M →+ M} (deg : Deg 1 H) (lin : ∀ (a : A) x, H (algebraMap A (Cyc A q) a • x) = algebraMap A (Cyc A q) a • H x)
    (split : ∀ x, x - ∑ j, i j (φ j x) 0 = d (H x) + H (d x)) {B : ℕ} (ex : ∀ j, ∀ m ≥ e - n j + B, ExactAt T m)
    {f : P →ₗ[A] Fix A q M} (hf : IsHom e f) : ∃ g : ℕ → J → P →ₗ[A] T, (∀ (k : ℕ) j, IsHom (e - n j + k) (g k j)) ∧
      Htpy A e f fun x => ∑ k ∈ Finset.range B, ∑ j, act k (i j (g k j x)) := DerivedInvariants.expand h c hT hP hi hφ deg lin split ex hf
end Fix

namespace IsRed
variable (h : IsRed A q red) (c : IsCyc A q)
include h c

theorem projective : Module.Projective A T := DerivedInvariants.projective h c
theorem norm_red (x : M) : norm A q red (red x) = .of (per A q 1 • x) := DerivedInvariants.norm_red h c x
theorem linear_norm : IsLinearMap A (norm A q red) := (DerivedInvariants.lin_norm h c).map.isLinear
theorem isHom_norm : IsHom 0 (norm A q red) := ⟨(DerivedInvariants.lin_norm h c).deg, DerivedInvariants.d_norm h c⟩
theorem map_norm (h' : IsRed A q red') {f : T → T'} (eq : ∀ x, red' (F x) = f (red x)) (x) :
    Fix.map F (norm A q red x) = norm A q red' (f x) := by
  obtain ⟨x, rfl⟩ := h.surj x; rw [DerivedInvariants.map_norm h c h', eq]
theorem map_norm_htpy (h' : IsRed A q red') {f : T → T'}
    (eq : ∃ H : M →ₛₗ[(Cyc.aug A q).toRingHom] T', Deg (e + 1) H ∧ ∀ x, red' (F x) - f (red x) = d (H x) + H (d x)) :
    Htpy A e (Fix.map F ∘ norm A q red) (norm A q red' ∘ f) := DerivedInvariants.map_norm_htpy h c h' eq

theorem norm_lift (ex : ∀ m > n, ExactAt T m) (hP : IsDifferentialGraded A P) [Module.Projective A P] {f : P →ₗ[A] Fix A q M} (hf : IsHom e f) :
    ∃ g : P →ₗ[A] T, IsHom e g ∧ Htpy A e (norm A q red ∘ g) f := DerivedInvariants.norm_lift h c ex hP hf
theorem norm_cancel (ex : ∀ m > n, ExactAt T m) (hP : IsDifferentialGraded A P) [Module.Projective A P] {f g : P →ₗ[A] T} (hf : IsHom e f) (hg : IsHom e g)
    (eq : Htpy A e (norm A q red ∘ f) (norm A q red ∘ g)) : Htpy A e f g := DerivedInvariants.norm_cancel h c ex hP hf hg eq

theorem exists_isIteratedBockstein (k : ℕ) : ∃ κ : Module.End A T, IsIteratedBockstein A q red k κ := DerivedInvariants.exists_iteratedBockstein h c k
theorem isHom_of_isIteratedBockstein (b : IsIteratedBockstein A q red k κ) : IsHom (-k) κ := DerivedInvariants.isHom_iteratedBockstein h c b
theorem bockstein_eq_of_zigzag (b : IsIteratedBockstein A q red k κ) {x : ℕ → M} (m : ∀ i : ℕ, x i ∈ DifferentialGrading.X (n - i))
    (z : ∀ i, d (x i) = (n.negOnePow : ℤ) • per A q i • x (i + 1)) : ∃ y, κ (red (x 0)) = red (x k) + d y := DerivedInvariants.iteratedBockstein_zigzag h c b m z

theorem bockstein_naturality {A' M' T' : Type} [CommRing A'] [AddCommGroup M'] [DifferentialGrading M'] [Module (Cyc A' q) M'] [AddCommGroup T'] [DifferentialGrading T'] [Module A' T']
    {red' : M' → T'} {κ' : T' → T'} (h' : IsRed A' q red') (b : IsIteratedBockstein A q red k κ) (b' : IsIteratedBockstein A' q red' k κ') {φ : A →+* A'}
    {Φ : Cyc A q →+* Cyc A' q} (hΦ : ∀ g a, Φ (.single g a) = .single g (φ a)) {F : M →ₛₗ[Φ] M'} (hF : IsHom e F) {f : T → T'}
    (eq : ∀ x, red' (F x) = f (red x)) :
    ∃ H : T →ₛₗ[φ] T', Deg (e - k + 1) H ∧ ∀ x, f (κ x) - (e.negOnePow : ℤ) ^ k • κ' (f x) = d (H x) + H (d x) := DerivedInvariants.iteratedBockstein_naturality h c h' b b' hΦ hF eq
theorem iteratedBockstein_natural_up_to_homotopy (h' : IsRed A q red') (b : IsIteratedBockstein A q red k κ) (b' : IsIteratedBockstein A q red' k κ') (hF : IsHom e F) (ev : Even e) {f : T → T'}
    (eq : ∀ x, red' (F x) = f (red x)) : Htpy A (e - k) (f ∘ κ) (κ' ∘ f) := by
  simpa [Htpy, Int.negOnePow_even _ ev] using h.bockstein_naturality c h' b b' (φ := .id A) (fun _ _ => rfl) hF eq
theorem iteratedBockstein_unique_up_to_homotopy {κ'} (b : IsIteratedBockstein A q red k κ) (b' : IsIteratedBockstein A q red k κ') : Htpy A (-k) κ κ' := 
  (h.iteratedBockstein_natural_up_to_homotopy c h b b' (F := .id) (f := id) .id .zero fun _ => rfl).cast (zero_sub _)

theorem norm_comp_bockstein_homotopic (b : IsIteratedBockstein A q red k κ) (hk : k = 1 ∨ k = 2) : Htpy A (-k) (norm A q red ∘ κ) fun x => -Fix.act k (norm A q red x) := DerivedInvariants.htpy_norm_comp_iteratedBockstein h c b hk

end ArtinAllFields.Zeta.IsRed
