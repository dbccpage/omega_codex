import Gln.ArtinConjecture.AllFieldsProofs.DeformationComponents.AuxiliaryFields.UnitriangularFlag
import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.DomainFamilies
import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.PotentialDiagonalisabilityDefs
set_option autoImplicit false
noncomputable section
namespace ArtinAllFieldsProofs.CrystallinePath.PGroupStableFlag
open ArtinAllFields.EF.EveryFieldAutomorphy ArtinSoluble ArtinSoluble.L Matrix IsLocalRing

variable {p : ℕ} [hp : Fact p.Prime] {E : PField p} [FiniteDimensional ℚ_[p] E]

omit [FiniteDimensional ℚ_[p] E] in
theorem ints_norm_le_one (x : IntegerSubring₂ E) : ‖(x : PadicAlgCl p)‖ ≤ 1 := x.2.2
omit [FiniteDimensional ℚ_[p] E] in
theorem coe_ints_mem₂ (x : IntegerSubring₂ E) : (x : PadicAlgCl p) ∈ E := x.2.1

omit [FiniteDimensional ℚ_[p] E] in
theorem ints_isUnit_iff_norm_eq_one (x : IntegerSubring₂ E) : IsUnit x ↔ ‖(x : PadicAlgCl p)‖ = 1 := by
  rw [isUnit_iff_dvd_one, DomainFamilyAlgebra.dvd_iff]
  simp only [OneMemClass.coe_one, norm_one]
  exact ⟨fun h => le_antisymm (ints_norm_le_one x) h, fun h => h.ge⟩

omit [FiniteDimensional ℚ_[p] E] in
theorem ints_mem_maximalIdeal_iff (x : IntegerSubring₂ E) : x ∈ maximalIdeal (IntegerSubring₂ E) ↔ ‖(x : PadicAlgCl p)‖ < 1 := by
  rw [mem_maximalIdeal, mem_nonunits_iff, ints_isUnit_iff_norm_eq_one]
  exact ⟨fun h => lt_of_le_of_ne (ints_norm_le_one x) h, fun h => h.ne⟩

omit [FiniteDimensional ℚ_[p] E] in
theorem integers_residue_eq_iff_norm_sub_lt_one₂ (x y : IntegerSubring₂ E) : residue (IntegerSubring₂ E) x = residue (IntegerSubring₂ E) y ↔ ‖(x : PadicAlgCl p) - y‖ < 1 := by
  rw [← sub_eq_zero, ← map_sub, residue_eq_zero_iff, ints_mem_maximalIdeal_iff]
  simp

theorem exists_unif : ∃ ϖ : IntegerSubring₂ E, 0 < ‖(ϖ : PadicAlgCl p)‖ ∧ ‖(ϖ : PadicAlgCl p)‖ < 1 ∧
    ∀ x : IntegerSubring₂ E, ‖(x : PadicAlgCl p)‖ < 1 → ‖(x : PadicAlgCl p)‖ ≤ ‖(ϖ : PadicAlgCl p)‖ := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible (IntegerSubring₂ E)
  have hmax := (IsDiscreteValuationRing.irreducible_iff_uniformizer ϖ).1 hϖ
  refine ⟨ϖ, norm_pos_iff.2 fun h => hϖ.ne_zero (Subtype.ext h), ?_, fun x hx => ?_⟩
  · exact lt_of_le_of_ne (ints_norm_le_one ϖ) fun h => hϖ.not_isUnit ((ints_isUnit_iff_norm_eq_one ϖ).2 h)
  · have : x ∈ maximalIdeal (IntegerSubring₂ E) := (ints_mem_maximalIdeal_iff x).2 hx
    rw [hmax, Ideal.mem_span_singleton] at this
    exact DomainFamilyAlgebra.dvd_iff.1 this

theorem card_residue_le (hres : ∀ x ∈ E, ‖x‖ ≤ 1 → ‖x ^ p ^ 2 - x‖ < 1) :
    Nat.card (ResidueField (IntegerSubring₂ E)) ≤ p ^ 2 := by
  classical
  let k := ResidueField (IntegerSubring₂ E)
  haveI : Fintype k := Fintype.ofFinite k
  have h1 : 1 < p ^ 2 := Nat.one_lt_pow two_ne_zero hp.out.one_lt
  have hroot : ∀ y : k, y ∈ (Polynomial.X ^ (p ^ 2) - Polynomial.X : Polynomial k).roots := by
    intro y
    rw [Polynomial.mem_roots (FiniteField.X_pow_card_sub_X_ne_zero k h1)]
    obtain ⟨x, rfl⟩ := residue_surjective y
    simp only [Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X]
    rw [← map_pow, sub_eq_zero, integers_residue_eq_iff_norm_sub_lt_one₂]
    simpa using hres x (coe_ints_mem₂ x) (ints_norm_le_one x)
  rw [Nat.card_eq_fintype_card]
  calc Fintype.card k = (Finset.univ : Finset k).card := rfl
    _ ≤ (Polynomial.X ^ (p ^ 2) - Polynomial.X : Polynomial k).roots.toFinset.card :=
        Finset.card_le_card fun y _ => Multiset.mem_toFinset.2 (hroot y)
    _ ≤ (Polynomial.X ^ (p ^ 2) - Polynomial.X : Polynomial k).roots.card := Multiset.toFinset_card_le _
    _ ≤ _ := Polynomial.card_roots' _
    _ = p ^ 2 := FiniteField.X_pow_card_sub_X_natDegree_eq k h1

section lattice
variable {N : ℕ} (H : Subgroup (PadicHodge.Γ p)) (ρ : PadicHodge.Γ p → GL (Fin N) (PadicAlgCl p))

omit [FiniteDimensional ℚ_[p] E] in
theorem exists_bound (hc : IsCompact (H : Set (PadicHodge.Γ p))) (hρ : ContinuousOn (fun g => (ρ g).val) H) :
    ∃ c : ℕ, ∀ g ∈ H, ∀ i j, ‖(p : PadicAlgCl p) ^ c * (ρ g).val i j‖ ≤ 1 := by
  have hb : ∀ i j, ∃ C : ℝ, ∀ g ∈ H, ‖(ρ g).val i j‖ ≤ C := fun i j =>
    hc.exists_bound_of_continuousOn ((show Continuous (fun M : Matrix (Fin N) (Fin N) (PadicAlgCl p) => M i j) from
      (continuous_apply j).comp (continuous_apply i)).comp_continuousOn hρ)
  choose C hC using hb
  set C0 : ℝ := ∑ i, ∑ j, |C i j| with hC0
  have hC0' : ∀ i j, C i j ≤ C0 := fun i j =>
    (le_abs_self _).trans ((Finset.single_le_sum (f := fun j => |C i j|) (fun _ _ => abs_nonneg _) (Finset.mem_univ j)).trans
      (Finset.single_le_sum (f := fun i => ∑ j, |C i j|) (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ i)))
  have hC0n : 0 ≤ C0 := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  obtain ⟨c, hc'⟩ := exists_pow_lt_of_lt_one (show (0 : ℝ) < 1 / (C0 + 1) by positivity) (DomainFamilyAlgebra.norm_p (p := p))
  refine ⟨c, fun g hg i j => ?_⟩
  rw [norm_mul, norm_pow]
  have h1 : ‖(ρ g).val i j‖ ≤ C0 + 1 := (hC i j g hg).trans ((hC0' i j).trans (by linarith))
  calc ‖(p : PadicAlgCl p)‖ ^ c * ‖(ρ g).val i j‖ ≤ 1 / (C0 + 1) * (C0 + 1) :=
        mul_le_mul hc'.le h1 (norm_nonneg _) (by positivity)
    _ = 1 := by field_simp

omit [FiniteDimensional ℚ_[p] E] in
def lat : Submodule (IntegerSubring₂ E) (Fin N → IntegerSubring₂ E) where
  carrier := {v | ∀ g ∈ H, ∀ i, ‖∑ j, (ρ g).val i j * (v j : PadicAlgCl p)‖ ≤ 1}
  add_mem' := by
    intro a b ha hb g hg i
    simp only [Set.mem_ofPred_eq, Pi.add_apply, Subring.coe_add, mul_add, Finset.sum_add_distrib] at ha hb ⊢
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (ha g hg i) (hb g hg i))
  zero_mem' := by
    intro g hg i
    simp
  smul_mem' := by
    intro c v hv g hg i
    simp only [Set.mem_ofPred_eq, Pi.smul_apply, smul_eq_mul, Subring.coe_mul] at hv ⊢
    have : ∑ j, (ρ g).val i j * ((c : PadicAlgCl p) * (v j : PadicAlgCl p)) =
        (c : PadicAlgCl p) * ∑ j, (ρ g).val i j * (v j : PadicAlgCl p) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
    rw [this, norm_mul]
    exact mul_le_one₀ (ints_norm_le_one c) (norm_nonneg _) (hv g hg i)

omit [FiniteDimensional ℚ_[p] E] in
theorem mem_lat {v : Fin N → IntegerSubring₂ E} : v ∈ lat (E := E) H ρ ↔
    ∀ g ∈ H, ∀ i, ‖∑ j, (ρ g).val i j * (v j : PadicAlgCl p)‖ ≤ 1 := Iff.rfl

variable {H ρ}

omit [FiniteDimensional ℚ_[p] E] in
theorem prime_pow_mul_mem_lattice₂ {c : ℕ} (hc : ∀ g ∈ H, ∀ i j, ‖(p : PadicAlgCl p) ^ c * (ρ g).val i j‖ ≤ 1) (u : Fin N → IntegerSubring₂ E) :
    (fun j => (p : IntegerSubring₂ E) ^ c * u j) ∈ lat H ρ := by
  intro g hg i
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun j _ => ?_
  have e : (ρ g).val i j * (((p : IntegerSubring₂ E) ^ c * u j : IntegerSubring₂ E) : PadicAlgCl p) =
      ((p : PadicAlgCl p) ^ c * (ρ g).val i j) * (u j : PadicAlgCl p) := by
    simp only [Subring.coe_mul]; push_cast; ring
  rw [e, norm_mul]
  exact mul_le_one₀ (hc g hg i j) (norm_nonneg _) (ints_norm_le_one _)

def act (hval : ∀ g ∈ H, ∀ i j, (ρ g).val i j ∈ E) {g : PadicHodge.Γ p} (hg : g ∈ H) (v : lat (E := E) H ρ) : Fin N → IntegerSubring₂ E :=
  fun i => ⟨∑ j, (ρ g).val i j * (v.1 j : PadicAlgCl p),
    ⟨sum_mem fun j _ => mul_mem (hval g hg i j) (coe_ints_mem₂ _), v.2 g hg i⟩⟩

omit [FiniteDimensional ℚ_[p] E] in
theorem act_coe (hval : ∀ g ∈ H, ∀ i j, (ρ g).val i j ∈ E) {g : PadicHodge.Γ p} (hg : g ∈ H) (v : lat (E := E) H ρ) (i : Fin N) :
    ((act hval hg v i : IntegerSubring₂ E) : PadicAlgCl p) = ∑ j, (ρ g).val i j * (v.1 j : PadicAlgCl p) := rfl

omit [FiniteDimensional ℚ_[p] E] in
theorem act_mem (hval : ∀ g ∈ H, ∀ i j, (ρ g).val i j ∈ E) (hmul : ∀ a ∈ H, ∀ b ∈ H, ρ (a * b) = ρ a * ρ b)
    {g : PadicHodge.Γ p} (hg : g ∈ H) (v : lat (E := E) H ρ) : act hval hg v ∈ lat H ρ := by
  intro g' hg' i
  have e : ∑ j, (ρ g').val i j * ((act hval hg v j : IntegerSubring₂ E) : PadicAlgCl p) =
      ∑ l, (ρ (g' * g)).val i l * (v.1 l : PadicAlgCl p) := by
    simp only [act_coe, hmul g' hg' g hg, Units.val_mul, Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  rw [e]
  exact v.2 _ (H.mul_mem hg' hg) i

theorem exists_lat_basis {c : ℕ} (hc : ∀ g ∈ H, ∀ i j, ‖(p : PadicAlgCl p) ^ c * (ρ g).val i j‖ ≤ 1) :
    Nonempty (Module.Basis (Fin N) (IntegerSubring₂ E) (lat (E := E) H ρ)) := by
  classical
  obtain ⟨n, b⟩ := Submodule.basisOfPid (Pi.basisFun (IntegerSubring₂ E) (Fin N)) (lat (E := E) H ρ)
  haveI : Module.Finite (IntegerSubring₂ E) (lat (E := E) H ρ) := Module.Finite.of_basis b
  have h1 : n ≤ N := by
    have := (b.linearIndependent.map' (lat (E := E) H ρ).subtype (lat (E := E) H ρ).ker_subtype).fintype_card_le_finrank
    simpa using this
  have h2 : N ≤ n := by
    let e : Fin N → lat (E := E) H ρ := fun l => ⟨fun j => (p : IntegerSubring₂ E) ^ c * (Pi.single l (1 : IntegerSubring₂ E) : Fin N → IntegerSubring₂ E) j, prime_pow_mul_mem_lattice₂ hc _⟩
    have hp0 : ((p : IntegerSubring₂ E) ^ c) ≠ 0 := pow_ne_zero _ fun h => by
      have := congrArg (fun x : IntegerSubring₂ E => (x : PadicAlgCl p)) h
      simp only [SubringClass.coe_natCast, ZeroMemClass.coe_zero, Nat.cast_eq_zero] at this
      exact hp.out.ne_zero this
    have li : LinearIndependent (IntegerSubring₂ E) e := by
      rw [Fintype.linearIndependent_iff]
      intro g hg l
      have := congrArg (fun w : lat (E := E) H ρ => (w : Fin N → IntegerSubring₂ E) l) hg
      simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, e,
        ZeroMemClass.coe_zero, Pi.zero_apply, Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
        Finset.mem_univ, if_true] at this
      exact (mul_eq_zero.1 this).resolve_right hp0
    simpa [Module.finrank_eq_card_basis b] using li.fintype_card_le_finrank
  exact ⟨b.reindex (finCongr (le_antisymm h1 h2))⟩
end lattice

section IntegralForm₂
variable {N : ℕ} {H : Subgroup (PadicHodge.Γ p)} {ρ : PadicHodge.Γ p → GL (Fin N) (PadicAlgCl p)}

omit [FiniteDimensional ℚ_[p] E] in
theorem basis_coord (b : Module.Basis (Fin N) (IntegerSubring₂ E) (lat (E := E) H ρ)) (w : lat (E := E) H ρ) (i : Fin N) :
    ∑ m, ((b m).1 i : PadicAlgCl p) * (b.repr w m : PadicAlgCl p) = (w.1 i : PadicAlgCl p) := by
  have h := congrArg (fun u : lat (E := E) H ρ => ((u.1 i : IntegerSubring₂ E) : PadicAlgCl p)) (b.sum_repr w)
  simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h
  rw [← h]
  push_cast
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

theorem exists_int_form (hc : IsCompact (H : Set (PadicHodge.Γ p))) (hρ : PadicHodge.IsRepL H ρ)
    (hval : ∀ g ∈ H, ∀ i j, (ρ g).val i j ∈ E) :
    ∃ X₀ : GL (Fin N) (PadicAlgCl p), (∀ i j, X₀.val i j ∈ E) ∧ ∀ g ∈ H, ∀ i j,
      (X₀⁻¹ * ρ g * X₀).val i j ∈ E ∧ ‖(X₀⁻¹ * ρ g * X₀).val i j‖ ≤ 1 := by
  classical
  obtain ⟨c, hcb⟩ := exists_bound H ρ hc hρ.2.2
  obtain ⟨b⟩ := exists_lat_basis (E := E) hcb
  have hmul : ∀ a ∈ H, ∀ b ∈ H, ρ (a * b) = ρ a * ρ b := hρ.2.1
  let X : Matrix (Fin N) (Fin N) (PadicAlgCl p) := Matrix.of fun i j => ((b j).1 i : PadicAlgCl p)
  let C : ∀ g, g ∈ H → Matrix (Fin N) (Fin N) (IntegerSubring₂ E) := fun g hg => Matrix.of fun i j =>
    b.repr ⟨act hval hg (b j), act_mem hval hmul hg (b j)⟩ i
  have hkey : ∀ g (hg : g ∈ H), (ρ g).val * X = X * (C g hg).map (fun x : IntegerSubring₂ E => (x : PadicAlgCl p)) := by
    intro g hg
    ext i j
    rw [Matrix.mul_apply, Matrix.mul_apply]
    simp only [Matrix.map_apply, X, C, Matrix.of_apply]
    rw [basis_coord b ⟨act hval hg (b j), act_mem hval hmul hg (b j)⟩ i]
    rfl
  let w : Fin N → lat (E := E) H ρ := fun l => ⟨fun j => (p : IntegerSubring₂ E) ^ c * (Pi.single l (1 : IntegerSubring₂ E) : Fin N → IntegerSubring₂ E) j,
    prime_pow_mul_mem_lattice₂ hcb _⟩
  let Z : Matrix (Fin N) (Fin N) (PadicAlgCl p) := Matrix.of fun m l => (b.repr (w l) m : PadicAlgCl p)
  have hXZ : X * Z = ((p : PadicAlgCl p) ^ c) • (1 : Matrix (Fin N) (Fin N) (PadicAlgCl p)) := by
    ext i l
    rw [Matrix.mul_apply]
    simp only [X, Z, Matrix.of_apply]
    rw [basis_coord b (w l) i]
    simp only [w, Matrix.smul_apply, Matrix.one_apply, Pi.single_apply, smul_eq_mul]
    by_cases h : i = l
    · subst h; simp
    · simp [h]
  have hdet : X.det ≠ 0 := by
    intro h0
    have := congrArg Matrix.det hXZ
    rw [Matrix.det_mul, h0, zero_mul, Matrix.det_smul, Matrix.det_one, mul_one] at this
    exact pow_ne_zero _ (pow_ne_zero _ (Nat.cast_ne_zero.2 hp.out.ne_zero)) this.symm
  refine ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero X hdet, fun i j => coe_ints_mem₂ _, fun g hg i j => ?_⟩
  have hX : ((Matrix.GeneralLinearGroup.mkOfDetNeZero X hdet : GL (Fin N) (PadicAlgCl p)) : Matrix (Fin N) (Fin N) _) = X := rfl
  have e : ((Matrix.GeneralLinearGroup.mkOfDetNeZero X hdet)⁻¹ * ρ g * Matrix.GeneralLinearGroup.mkOfDetNeZero X hdet).val =
      (C g hg).map (fun x : IntegerSubring₂ E => (x : PadicAlgCl p)) := by
    have hinv : (((Matrix.GeneralLinearGroup.mkOfDetNeZero X hdet)⁻¹ : GL (Fin N) (PadicAlgCl p)) :
        Matrix (Fin N) (Fin N) (PadicAlgCl p)) * X = 1 := Units.inv_mul _
    rw [Units.val_mul, Units.val_mul, Matrix.mul_assoc, hX, hkey g hg, ← Matrix.mul_assoc, hinv, Matrix.one_mul]
  rw [e, Matrix.map_apply]
  exact ⟨coe_ints_mem₂ _, ints_norm_le_one _⟩
end IntegralForm₂

section residual
variable {N : ℕ} {H₁ H₂ : Subgroup (PadicHodge.Γ p)} {ρ : PadicHodge.Γ p → GL (Fin N) (PadicAlgCl p)}

theorem exists_res_unitri (hres : ∀ x ∈ E, ‖x‖ ≤ 1 → ‖x ^ p ^ 2 - x‖ < 1)
    (hc : IsCompact (H₁ : Set (PadicHodge.Γ p))) (hle : H₂ ≤ H₁) (hρ : PadicHodge.IsRepL H₁ ρ)
    (hval : ∀ g ∈ H₁, ∀ i j, (ρ g).val i j ∈ E)
    (hkill : ∀ (Q : Type) [Group Q] [Finite Q], Nat.card Q ≤ (p ^ 2) ^ (N * N) → ∀ f : H₁ →* Q,
      IsOpen (f.ker : Set H₁) → ∀ s : H₁, s.1 ∈ H₂ → ∃ k : ℕ, f s ^ p ^ k = 1) :
    ∃ ϖ : PadicAlgCl p, ϖ ∈ E ∧ 0 < ‖ϖ‖ ∧ ‖ϖ‖ < 1 ∧ ∃ X₁ : GL (Fin N) (PadicAlgCl p), (∀ i j, X₁.val i j ∈ E) ∧
      ∀ s ∈ H₂, ∀ i j,
      ‖((X₁⁻¹ * ρ s * X₁).val - 1) i j‖ ≤ 1 ∧ (j ≤ i → ‖((X₁⁻¹ * ρ s * X₁).val - 1) i j‖ ≤ ‖ϖ‖) := by
  classical
  obtain ⟨X₀, hX₀E, hX₀⟩ := exists_int_form (E := E) hc hρ hval
  obtain ⟨ϖ, hϖ0, hϖ1, hϖ⟩ := exists_unif (E := E)
  refine ⟨ϖ, coe_ints_mem₂ ϖ, hϖ0, hϖ1, ?_⟩
  have hmul : ∀ a ∈ H₁, ∀ b ∈ H₁, ρ (a * b) = ρ a * ρ b := hρ.2.1
  have hρ1 : ρ 1 = 1 := by
    have := hmul 1 H₁.one_mem 1 H₁.one_mem
    rw [one_mul] at this
    exact (mul_eq_left.1 this.symm)
  let σ : PadicHodge.Γ p → GL (Fin N) (PadicAlgCl p) := fun g => X₀⁻¹ * ρ g * X₀
  have hσmul : ∀ a ∈ H₁, ∀ b ∈ H₁, σ (a * b) = σ a * σ b := fun a ha b hb => by
    simp only [σ, hmul a ha b hb]; group
  have hσ1 : σ 1 = 1 := by simp [σ, hρ1]
  let O := IntegerSubring₂ E
  let ι : O →+* PadicAlgCl p := (IntegerSubring₂ E).subtype
  have hι : Function.Injective ι := Subtype.val_injective
  let Cm : H₁ → Matrix (Fin N) (Fin N) O := fun g => Matrix.of fun i j => ⟨(σ g.1).val i j, hX₀ g.1 g.2 i j⟩
  have hCm : ∀ g, ι.mapMatrix (Cm g) = (σ g.1).val := fun g => by ext i j; rfl
  have hCinj : Function.Injective (ι.mapMatrix : Matrix (Fin N) (Fin N) O → Matrix (Fin N) (Fin N) (PadicAlgCl p)) :=
    fun a b h => by ext i j; exact congrFun (congrFun h i) j
  let CmH : H₁ →* Matrix (Fin N) (Fin N) O :=
    { toFun := Cm
      map_one' := hCinj (by rw [hCm, map_one]; simp [hσ1])
      map_mul' := fun a b => hCinj (by rw [map_mul, hCm, hCm, hCm]; simp [hσmul a.1 a.2 b.1 b.2]) }
  let k := ResidueField O
  haveI : CharP k p := (CharP.charP_iff_prime_eq_zero hp.out).2 (by
    rw [show ((p : ℕ) : k) = residue O (p : O) by simp, residue_eq_zero_iff, ints_mem_maximalIdeal_iff]
    simpa using DomainFamilyAlgebra.norm_p (p := p))
  let R : Matrix (Fin N) (Fin N) O →+* Matrix (Fin N) (Fin N) k := (residue O).mapMatrix
  let F : H₁ →* GL (Fin N) k := (R.toMonoidHom.comp CmH).toHomUnits
  have hFval : ∀ g, (F g).val = R (Cm g) := fun g => rfl
  have hcont : ∀ i j, Continuous fun g : H₁ => (σ g.1).val i j := by
    intro i j
    have h1 : Continuous fun g : H₁ => (ρ g.1).val := continuousOn_iff_continuous_domRestrict.1 hρ.2.2
    have h2 : Continuous fun g : H₁ => (X₀⁻¹ : GL (Fin N) (PadicAlgCl p)).val * (ρ g.1).val * X₀.val :=
      (continuous_const.matrix_mul h1).matrix_mul continuous_const
    exact ((continuous_apply j).comp (continuous_apply i)).comp h2
  have key : ∀ (x : O) (i j : Fin N), residue O x = (1 : Matrix (Fin N) (Fin N) k) i j ↔
      ‖(x : PadicAlgCl p) - (1 : Matrix (Fin N) (Fin N) (PadicAlgCl p)) i j‖ < 1 := by
    intro x i j
    rw [Matrix.one_apply, Matrix.one_apply]
    split_ifs
    · rw [← map_one (residue O), integers_residue_eq_iff_norm_sub_lt_one₂]; simp
    · rw [← map_zero (residue O), integers_residue_eq_iff_norm_sub_lt_one₂]; simp
  have hker : (F.ker : Set H₁) = {g | ∀ i j, ‖(σ g.1).val i j - (1 : Matrix (Fin N) (Fin N) (PadicAlgCl p)) i j‖ < 1} := by
    ext g
    simp only [SetLike.mem_coe, MonoidHom.mem_ker, Set.mem_ofPred_eq]
    rw [← Units.val_eq_one, hFval]
    constructor
    · intro h i j
      have := congrFun (congrFun h i) j
      exact (key (Cm g i j) i j).1 this
    · intro h
      ext i j
      exact (key (Cm g i j) i j).2 (h i j)
  have hopen : IsOpen (F.ker : Set H₁) := by
    rw [hker, Set.ofPred_forall]
    refine isOpen_iInter_of_finite fun i => ?_
    rw [Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun j => isOpen_lt ((hcont i j).sub continuous_const).norm continuous_const
  have hcard : Nat.card (GL (Fin N) k) ≤ (p ^ 2) ^ (N * N) := by
    calc Nat.card (GL (Fin N) k) ≤ Nat.card (Matrix (Fin N) (Fin N) k) :=
          Nat.card_le_card_of_injective (fun u => u.val) fun a b h => Units.ext h
      _ = Nat.card k ^ (N * N) := by
          change Nat.card (Fin N → Fin N → k) = _
          rw [Nat.card_fun, Nat.card_fun, Nat.card_fin, ← pow_mul, mul_comm]
      _ ≤ (p ^ 2) ^ (N * N) := Nat.pow_le_pow_left (card_residue_le hres) _
  have hpg := hkill (GL (Fin N) k) hcard F hopen
  let P : Subgroup (GL (Fin N) k) := (H₂.subgroupOf H₁).map F
  have hP : IsPGroup p P := by
    rintro ⟨x, hx⟩
    obtain ⟨s, hs, rfl⟩ := Subgroup.mem_map.1 hx
    obtain ⟨m, hm⟩ := hpg s (Subgroup.mem_subgroupOf.1 hs)
    exact ⟨m, Subtype.ext (by simpa using hm)⟩
  obtain ⟨Y, hY⟩ := exists_unitri P hP
  choose lift hlift using fun y : k => residue_surjective (R := O) y
  let Yh : Matrix (Fin N) (Fin N) O := Matrix.of fun i j => lift ((Y : Matrix (Fin N) (Fin N) k) i j)
  have hRY : R Yh = Y := by ext i j; exact hlift _
  have hYu : IsUnit Yh := by
    rw [Matrix.isUnit_iff_isUnit_det, ← residue_ne_zero_iff_isUnit]
    have : residue O Yh.det = (Y : Matrix (Fin N) (Fin N) k).det := by
      rw [← hRY]; exact (RingHom.map_det (residue O) Yh)
    rw [this]
    exact (Y.isUnit.map Matrix.detMonoidHom).ne_zero
  let U : GL (Fin N) O := hYu.unit
  have hRU : Units.map R.toMonoidHom U = Y := Units.ext hRY
  let X₁ : GL (Fin N) (PadicAlgCl p) := X₀ * Units.map ι.mapMatrix.toMonoidHom U
  refine ⟨X₁, fun i j => ?_, fun s hs i j => ?_⟩
  · change (X₀.val * ι.mapMatrix U.val) i j ∈ E
    rw [Matrix.mul_apply]
    exact sum_mem fun l _ => mul_mem (hX₀E i l) (coe_ints_mem₂ (U.val l j))
  let sH : H₁ := ⟨s, hle hs⟩
  let Ms : Matrix (Fin N) (Fin N) O := (U⁻¹ : GL (Fin N) O).val * Cm sH * U.val
  have hMs : (X₁⁻¹ * ρ s * X₁).val = ι.mapMatrix Ms := by
    have e : X₁⁻¹ * ρ s * X₁ = (Units.map ι.mapMatrix.toMonoidHom U)⁻¹ * σ s * Units.map ι.mapMatrix.toMonoidHom U := by
      simp only [X₁, σ]; group
    rw [e, Units.val_mul, Units.val_mul, ← hCm sH]
    simp only [Ms, map_mul, Units.coe_map_inv, Units.coe_map, MonoidHom.coe_coe, RingHom.toMonoidHom_eq_coe]
  have hRMs : R Ms = (Y⁻¹ : GL (Fin N) k).val * (F sH).val * Y.val := by
    simp only [Ms, map_mul, hFval]
    rw [← hRU]
    simp
  have hFP : F sH ∈ P := Subgroup.mem_map.2 ⟨sH, Subgroup.mem_subgroupOf.2 hs, rfl⟩
  have hentry : ((X₁⁻¹ * ρ s * X₁).val - 1) i j = (((Ms - 1 : Matrix (Fin N) (Fin N) O) i j : O) : PadicAlgCl p) := by
    rw [hMs, Matrix.sub_apply, Matrix.sub_apply, Matrix.one_apply, Matrix.one_apply]
    split_ifs <;> simp [ι]
  rw [hentry]
  refine ⟨ints_norm_le_one _, fun hji => hϖ _ ?_⟩
  have h1 := hY (F sH) hFP i j hji
  rw [← hRMs] at h1
  rw [← ints_mem_maximalIdeal_iff, ← residue_eq_zero_iff, Matrix.sub_apply, map_sub]
  have h3 : residue O (Ms i j) = if i = j then 1 else 0 := by
    rw [← h1]; rfl
  rw [h3, Matrix.one_apply]
  split_ifs <;> simp
end residual

section rescale
variable {N : ℕ}

def dg (t : PadicAlgCl p) (ht : t ≠ 0) : GL (Fin N) (PadicAlgCl p) :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero (diagonal fun i : Fin N => t ^ (i : ℕ))
    (by rw [Matrix.det_diagonal]; exact Finset.prod_ne_zero_iff.2 fun i _ => pow_ne_zero _ ht)

omit [FiniteDimensional ℚ_[p] E] in
theorem diagonal_powers_conj_apply (t : PadicAlgCl p) (ht : t ≠ 0) (M : Matrix (Fin N) (Fin N) (PadicAlgCl p)) (i j : Fin N) :
    ((((dg t ht)⁻¹ : GL (Fin N) (PadicAlgCl p)).val * M * (dg t ht).val : Matrix (Fin N) (Fin N) (PadicAlgCl p))) i j =
      (t ^ (i : ℕ))⁻¹ * M i j * t ^ (j : ℕ) := by
  have hinv : ((dg t ht)⁻¹ : GL (Fin N) (PadicAlgCl p)).val = diagonal fun i : Fin N => (t ^ (i : ℕ))⁻¹ := by
    have e : (dg t ht).val * diagonal (fun i : Fin N => (t ^ (i : ℕ))⁻¹) = 1 := by
      change diagonal _ * diagonal _ = 1
      rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
      congr 1; funext i; exact mul_inv_cancel₀ (pow_ne_zero _ ht)
    calc ((dg t ht)⁻¹ : GL (Fin N) (PadicAlgCl p)).val
        = ((dg t ht)⁻¹ : GL (Fin N) (PadicAlgCl p)).val * ((dg t ht).val * diagonal fun i : Fin N => (t ^ (i : ℕ))⁻¹) := by
          rw [e, Matrix.mul_one]
      _ = _ := by rw [← Matrix.mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mul]
  rw [hinv]
  change ((diagonal (fun i : Fin N => (t ^ (i : ℕ))⁻¹) * M * diagonal (fun i : Fin N => t ^ (i : ℕ)) :
    Matrix (Fin N) (Fin N) (PadicAlgCl p))) i j = _
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul]

theorem rescale_real {τ x : ℝ} (h0 : 0 < τ) (h1 : τ < 1) {n i j : ℕ} (hi : i ≤ n)
    (hx : x ≤ 1) (hx' : j ≤ i → x ≤ τ ^ (n + 1)) : τ ^ j * x / τ ^ i < 1 := by
  rw [div_lt_one (pow_pos h0 _)]
  rcases le_or_gt j i with h | h
  · calc τ ^ j * x ≤ τ ^ j * τ ^ (n + 1) := mul_le_mul_of_nonneg_left (hx' h) (pow_pos h0 _).le
      _ = τ ^ (j + (n + 1)) := (pow_add _ _ _).symm
      _ < τ ^ i := pow_lt_pow_right_of_lt_one₀ h0 h1 (by omega)
  · calc τ ^ j * x ≤ τ ^ j := mul_le_of_le_one_right (pow_pos h0 _).le hx
      _ < τ ^ i := pow_lt_pow_right_of_lt_one₀ h0 h1 h

theorem inv_entries_mem (K : IntermediateField ℚ_[p] (PadicAlgCl p)) (X : GL (Fin N) (PadicAlgCl p))
    (h : ∀ i j, X.val i j ∈ K) : ∀ i j, (X⁻¹).val i j ∈ K := by
  classical
  let M : Matrix (Fin N) (Fin N) K := Matrix.of fun i j => ⟨X.val i j, h i j⟩
  let f : K →+* PadicAlgCl p := algebraMap K (PadicAlgCl p)
  have hM : f.mapMatrix M = X.val := by ext i j; rfl
  have hXdet : X.val.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det _).1 X.isUnit).ne_zero
  have hdet : M.det ≠ 0 := by
    intro h0
    apply hXdet
    rw [← hM, ← RingHom.map_det, h0, map_zero]
  have hinv : X.val * f.mapMatrix M⁻¹ = 1 := by
    rw [← hM, ← map_mul, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hdet), map_one]
  have e : (X⁻¹).val = f.mapMatrix M⁻¹ := by
    calc (X⁻¹).val = (X⁻¹).val * (X.val * f.mapMatrix M⁻¹) := by rw [hinv, Matrix.mul_one]
      _ = _ := by rw [← Matrix.mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mul]
  intro i j
  rw [e]
  exact (M⁻¹ i j).2

omit [FiniteDimensional ℚ_[p] E] in
theorem mul_entries_mem (K : IntermediateField ℚ_[p] (PadicAlgCl p)) {A B : Matrix (Fin N) (Fin N) (PadicAlgCl p)}
    (hA : ∀ i j, A i j ∈ K) (hB : ∀ i j, B i j ∈ K) (i j : Fin N) : (A * B) i j ∈ K := by
  rw [Matrix.mul_apply]
  exact sum_mem fun l _ => mul_mem (hA i l) (hB l j)

theorem conj_small2 {n : ℕ} {H₁ H₂ : Subgroup (PadicHodge.Γ p)} {ρ : PadicHodge.Γ p → GL (Fin (n + 1)) (PadicAlgCl p)}
    (hres : ∀ x ∈ E, ‖x‖ ≤ 1 → ‖x ^ p ^ 2 - x‖ < 1)
    (hc : IsCompact (H₁ : Set (PadicHodge.Γ p))) (hle : H₂ ≤ H₁) (hρ : PadicHodge.IsRepL H₁ ρ)
    (hval : ∀ g ∈ H₁, ∀ i j, (ρ g).val i j ∈ E)
    (hkill : ∀ (Q : Type) [Group Q] [Finite Q], Nat.card Q ≤ (p ^ 2) ^ ((n + 1) * (n + 1)) → ∀ f : H₁ →* Q,
      IsOpen (f.ker : Set H₁) → ∀ s : H₁, s.1 ∈ H₂ → ∃ k : ℕ, f s ^ p ^ k = 1) :
    ∃ (t : PadicAlgCl p) (k : ℕ) (X : GL (Fin (n + 1)) (PadicAlgCl p)), t ^ 2 ^ k ∈ E ∧
      (∀ i j, X.val i j ∈ E ⊔ IntermediateField.adjoin ℚ_[p] {t} ∧
        (X⁻¹).val i j ∈ E ⊔ IntermediateField.adjoin ℚ_[p] {t}) ∧
      ∀ s ∈ H₂, ∀ i j, ‖((X⁻¹ * ρ s * X).val - 1) i j‖ < 1 := by
  obtain ⟨ϖ, hϖE, h0, h1, X₁, hX₁E, hX₁⟩ := exists_res_unitri (E := E) hres hc hle hρ hval hkill
  obtain ⟨t, ht⟩ := IsAlgClosed.exists_pow_nat_eq ϖ (pow_pos two_pos n : 0 < 2 ^ n)
  have hτ : ‖t‖ ^ (2 ^ n) = ‖ϖ‖ := by rw [← norm_pow, ht]
  have ht0 : t ≠ 0 := by rintro rfl; rw [zero_pow (pow_ne_zero n two_ne_zero)] at ht; simp [← ht] at h0
  have hτ0 : 0 < ‖t‖ := norm_pos_iff.2 ht0
  have hτ1 : ‖t‖ < 1 := by
    by_contra h
    have := one_le_pow₀ (n := 2 ^ n) (not_lt.1 h)
    linarith
  have hle' : ‖ϖ‖ ≤ ‖t‖ ^ (n + 1) := by
    rw [← hτ]
    exact pow_le_pow_of_le_one hτ0.le hτ1.le (by have := Nat.lt_two_pow_self (n := n); omega)
  let K : IntermediateField ℚ_[p] (PadicAlgCl p) := E ⊔ IntermediateField.adjoin ℚ_[p] {t}
  have hEK : E ≤ K := le_sup_left
  have htK : t ∈ K :=
    (le_sup_right : IntermediateField.adjoin ℚ_[p] {t} ≤ K) (IntermediateField.mem_adjoin_simple_self ℚ_[p] t)
  have hXK : ∀ i j, (X₁ * dg t ht0).val i j ∈ K := by
    intro i j
    rw [Units.val_mul]
    refine mul_entries_mem K (fun a b => hEK (hX₁E a b)) (fun a b => ?_) i j
    change (diagonal fun i : Fin (n + 1) => t ^ (i : ℕ)) a b ∈ K
    rw [Matrix.diagonal_apply]
    split_ifs
    · exact pow_mem htK _
    · exact zero_mem _
  refine ⟨t, n, X₁ * dg t ht0, by rw [ht]; exact hϖE, fun i j => ⟨hXK i j, inv_entries_mem K _ hXK i j⟩,
    fun s hs i j => ?_⟩
  have e : (X₁ * dg t ht0)⁻¹ * ρ s * (X₁ * dg t ht0) = (dg t ht0)⁻¹ * (X₁⁻¹ * ρ s * X₁) * dg t ht0 := by group
  rw [e, Units.val_mul, Units.val_mul]
  set M := (X₁⁻¹ * ρ s * X₁).val with hM
  have hentry : (((((dg t ht0)⁻¹ : GL (Fin (n + 1)) (PadicAlgCl p)).val * M * (dg t ht0).val) - 1 :
      Matrix (Fin (n + 1)) (Fin (n + 1)) (PadicAlgCl p))) i j =
      (t ^ (i : ℕ))⁻¹ * (M - 1) i j * t ^ (j : ℕ) := by
    rw [Matrix.sub_apply, diagonal_powers_conj_apply, Matrix.sub_apply, Matrix.one_apply]
    split_ifs with h
    · subst h; field_simp
    · ring
  rw [hentry, norm_mul, norm_mul, norm_inv, norm_pow, norm_pow]
  obtain ⟨hb1, hb2⟩ := hX₁ s hs i j
  have := rescale_real (x := ‖(M - 1) i j‖) hτ0 hτ1 (n := n) (i := i) (j := j) (Nat.lt_succ_iff.1 i.2) hb1
    (fun h => (hb2 (Fin.le_iff_val_le_val.2 h)).trans hle')
  calc (‖t‖ ^ (i : ℕ))⁻¹ * ‖(M - 1) i j‖ * ‖t‖ ^ (j : ℕ) = ‖t‖ ^ (j : ℕ) * ‖(M - 1) i j‖ / ‖t‖ ^ (i : ℕ) := by ring
    _ < 1 := this

end rescale

end ArtinAllFieldsProofs.CrystallinePath.PGroupStableFlag
