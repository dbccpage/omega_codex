import Gln.ArtinConjecture.GaloisFields.Families.LevelChange.UProductFactorisation
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain CategoryTheory
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.LevelInclusionWeight
open ArtinGalois.Fam ArtinGaloisProofs.PositiveMonoidSymmetry ArtinGaloisProofs.OperatorSupportExpansion

variable {B : Base} {D : Datum B} {R M : Type} [CommRing R] [AddCommGroup M] [Module R M] {n cc : ℕ}

def Restr (ρ : Representation R (LevelSubgroup D n cc) M) (ρ' : Representation R (LevelSubgroup D n (cc + 1)) M) : Prop :=
  ∀ u : LevelSubgroup D n (cc + 1), ρ' u = ρ ⟨u.1, ArtinGaloisProofs.LevelInclusion.levelSubgroup_le₂ n cc u.2⟩

variable {ρ : Representation R (LevelSubgroup D n cc) M} {ρ' : Representation R (LevelSubgroup D n (cc + 1)) M}

def weightLevelInclusionLinear (hr : Restr ρ ρ') : Fu D (LevelSubgroup D n cc) ρ →ₗ[R] Fu D (LevelSubgroup D n (cc + 1)) ρ' where
  toFun f := ⟨f.1, fun u g => by
    rw [hr u⁻¹]
    exact f.2 ⟨u.1, ArtinGaloisProofs.LevelInclusion.levelSubgroup_le₂ n cc u.2⟩ g⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def incl (hr : Restr ρ ρ') : FuR D (LevelSubgroup D n cc) ρ ⟶ FuR D (LevelSubgroup D n (cc + 1)) ρ' :=
  Rep.ofHom
    { toLinearMap := weightLevelInclusionLinear hr
      isIntertwining' := fun γ => by
        apply LinearMap.ext; intro f; apply Subtype.ext; funext g; rfl }

lemma incl_cancel (hr : Restr ρ ρ') {X : Rep R (GL (Fin D.N) D.K)}
    {φ φ' : X ⟶ FuR D (LevelSubgroup D n cc) ρ} (h : φ ≫ incl hr = φ' ≫ incl hr) : φ = φ' := by
  apply Rep.hom_ext
  ext f g
  have := congrArg (fun ψ : X ⟶ FuR D (LevelSubgroup D n (cc + 1)) ρ' => (ψ.hom.toLinearMap f).1 g) h
  exact this

theorem doubleCosetOp_comm₂ (hr : Restr ρ ρ') {t : FiniteAdelicGL₁₁ D} {A : M →ₗ[R] M}
    {ψ : FuR D (LevelSubgroup D n cc) ρ ⟶ FuR D (LevelSubgroup D n cc) ρ}
    {ψ' : FuR D (LevelSubgroup D n (cc + 1)) ρ' ⟶ FuR D (LevelSubgroup D n (cc + 1)) ρ'} {Rs : Finset (FiniteAdelicGL₁₁ D)}
    (hR : IsReps D (LevelSubgroup D n cc) t Rs) (hR' : IsReps D (LevelSubgroup D n (cc + 1)) t Rs)
    (hRt : ∀ x ∈ Rs, x * t⁻¹ ∈ LevelSubgroup D n (cc + 1))
    (hψ : IsDoubleCosetOperatorOnReps D (LevelSubgroup D n cc) ρ t A ψ)
    (hψ' : IsDoubleCosetOperatorOnReps D (LevelSubgroup D n (cc + 1)) ρ' t A ψ') :
    ψ ≫ incl hr = incl hr ≫ ψ' := by
  apply Rep.hom_ext
  ext f g
  change (Rep.fn D ψ f).1 g = (Rep.fn D ψ' ((incl hr).hom.toLinearMap f)).1 g
  rw [hψ Rs hR (fun x hx => ArtinGaloisProofs.LevelInclusion.levelSubgroup_le₂ n cc (hRt x hx)) f g, hψ' Rs hR' hRt _ g]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [dif_pos (ArtinGaloisProofs.LevelInclusion.levelSubgroup_le₂ n cc (hRt x hx)), dif_pos (hRt x hx), hr]
  rfl

theorem U_comm (hr : Restr ρ ρ') (hcc : 1 ≤ cc) {w : RamanujanSelberg.Pl D.K} (hP : D.LiesAbovePlaceSet₂ D.P w) {π : w.adicCompletion D.K}
    {A : M →ₗ[R] M} {ψ : FuR D (LevelSubgroup D n cc) ρ ⟶ FuR D (LevelSubgroup D n cc) ρ}
    {ψ' : FuR D (LevelSubgroup D n (cc + 1)) ρ' ⟶ FuR D (LevelSubgroup D n (cc + 1)) ρ'}
    (h : IsUpOperator D (LevelSubgroup D n cc) ρ w π A ψ) (h' : IsUpOperator D (LevelSubgroup D n (cc + 1)) ρ' w π A ψ') :
    ψ ≫ incl hr = incl hr ≫ ψ' := by
  have ht := isLocAt_diagonal_loc w (ArtinGaloisProofs.UOperatorCommutation.zd w π) (ArtinGaloisProofs.UOperatorCommutation.zd_ne (ArtinGaloisProofs.DoubleCosetSumOperator.unif_ne h.1))
  obtain ⟨Rs, hR, hR', hRt⟩ := ArtinGaloisProofs.LevelInclusion.reps_on (n := n) hcc hP h.1 ht
  exact doubleCosetOp_comm₂ hr hR hR' hRt (h.2 _ ht) (h'.2 _ ht)

theorem T_comm (hr : Restr ρ ρ') (hcc : 1 ≤ cc) {w : RamanujanSelberg.Pl D.K}
    (hw : ¬ D.LiesAbovePlaceSet₂ (↑D.S0 ∪ D.AuxiliaryPlaceSet₂ n) w) (k : ℕ) {ψ : FuR D (LevelSubgroup D n cc) ρ ⟶ FuR D (LevelSubgroup D n cc) ρ}
    {ψ' : FuR D (LevelSubgroup D n (cc + 1)) ρ' ⟶ FuR D (LevelSubgroup D n (cc + 1)) ρ'}
    (h : IsTop D (LevelSubgroup D n cc) ρ w k ψ) (h' : IsTop D (LevelSubgroup D n (cc + 1)) ρ' w k ψ') :
    ψ ≫ incl hr = incl hr ≫ ψ' := by
  obtain ⟨π, hπ⟩ := ArtinGaloisProofs.DoubleCosetLeftReps.exists_unif (D := D) w
  have hπ0 : π ≠ 0 := ArtinGaloisProofs.DoubleCosetSumOperator.unif_ne hπ
  have he : ∀ j : Fin D.N, (if j.val < k then π else 1) ≠ 0 := fun j => by
    split_ifs
    · exact hπ0
    · exact one_ne_zero
  have ht := isLocAt_diagonal_loc w _ he
  obtain ⟨Rs, hR, hR', hRt⟩ := ArtinGaloisProofs.LevelInclusion.reps_off (n := n) hcc (ArtinGaloisProofs.LevelInclusion.notP_of_G hw) ht.2
  exact doubleCosetOp_comm₂ hr hR hR' hRt (h π hπ _ ht) (h' π hπ _ ht)

theorem K_inv (hr : Restr ρ ρ') (hcc : 1 ≤ cc) {w : RamanujanSelberg.Pl D.K} (hP : D.LiesAbovePlaceSet₂ D.P w)
    {π : w.adicCompletion D.K} (hπ : IsUnif (D := D) π) {t : FiniteAdelicGL₁₁ D}
    (ht : IsLocAt D w (Matrix.diagonal (ArtinGaloisProofs.UOperatorCommutation.zd w π)) t) {A : M →ₗ[R] M}
    (hA : ArtinGaloisProofs.UOperatorCommutation.Comm D (LevelSubgroup D n cc) ρ t A)
    {ψ' : FuR D (LevelSubgroup D n (cc + 1)) ρ' ⟶ FuR D (LevelSubgroup D n (cc + 1)) ρ'}
    (hψ' : IsDoubleCosetOperatorOnReps D (LevelSubgroup D n (cc + 1)) ρ' t A ψ')
    (G : Fu D (LevelSubgroup D n (cc + 1)) ρ') {v : FiniteAdelicGL₁₁ D} (hv : v ∈ LevelSubgroup D n cc)
    (hvs : IsSupportedOnPlaces (· = w) v) (g : FiniteAdelicGL₁₁ D) :
    (Rep.fn D ψ' G).1 (g * v) = ρ (⟨v, hv⟩⁻¹) ((Rep.fn D ψ' G).1 g) := by
  have hle := ArtinGaloisProofs.LevelInclusion.levelSubgroup_le₂ (D := D) n cc
  obtain ⟨Rs, hR, hRt, hRs⟩ := loc_reps (n := n) (Nat.le_succ_of_le hcc) (· = w) ht.2
  have memVX : ∀ v0 ∈ LevelSubgroup D n cc, IsSupportedOnPlaces (· = w) v0 → ∀ x ∈ Rs,
      ∃ a ∈ LevelSubgroup D n (cc + 1), ∃ a' ∈ LevelSubgroup D n (cc + 1), v0 * x = a * t * a' := by
    intro v0 hv0 hv0s x hx
    have h1 : v0 * (x * t⁻¹) ∈ LevelSubgroup D n cc := (LevelSubgroup D n cc).mul_mem hv0 (hle (hRt x hx))
    have h1s : IsSupportedOnPlaces (· = w) (v0 * (x * t⁻¹)) := isSupportedOnPlaces_mul hv0s (isSupportedOnPlaces_mul (hRs x hx) (isSupportedOnPlaces_inv ht.2))
    obtain ⟨b, hb, b', hb', e⟩ := ArtinGaloisProofs.LevelInclusion.F_glob hcc hP hπ ht h1 h1s
    exact ⟨b, hb, b', hb', by rw [← e]; group⟩
  have ex : ∀ x ∈ Rs, ∃ y, y ∈ Rs ∧ y⁻¹ * (v * x) ∈ LevelSubgroup D n (cc + 1) :=
    fun x hx => (hR.2 _ (memVX v hv hvs x hx)).exists
  rw [hψ' Rs hR hRt G (g * v), hψ' Rs hR hRt G g, map_sum]
  refine Finset.sum_bij (fun x hx => (ex x hx).choose) (fun x hx => (ex x hx).choose_spec.1) ?_ ?_ ?_
  · intro x1 hx1 x2 hx2 h12
    have s1 := (ex x1 hx1).choose_spec
    have s2 := (ex x2 hx2).choose_spec
    rw [h12] at s1
    have h : x1⁻¹ * x2 ∈ LevelSubgroup D n (cc + 1) := by
      have := (LevelSubgroup D n (cc + 1)).mul_mem ((LevelSubgroup D n (cc + 1)).inv_mem s1.2) s2.2
      convert this using 1; group
    exact (hR.2 x2 (hR.1 x2 hx2)).unique ⟨hx1, h⟩ ⟨hx2, by simp [(LevelSubgroup D n (cc + 1)).one_mem]⟩
  · intro y hy
    obtain ⟨x, hx, hxu⟩ := (hR.2 _ (memVX v⁻¹ ((LevelSubgroup D n cc).inv_mem hv) (isSupportedOnPlaces_inv hvs) y hy)).exists
    refine ⟨x, hx, ?_⟩
    have s := (ex x hx).choose_spec
    have hyv : y⁻¹ * (v * x) ∈ LevelSubgroup D n (cc + 1) := by
      have := (LevelSubgroup D n (cc + 1)).inv_mem hxu
      convert this using 1; group
    exact (hR.2 _ (memVX v hv hvs x hx)).unique s ⟨hy, hyv⟩
  · intro x hx
    have s := (ex x hx).choose_spec
    generalize (ex x hx).choose = y at s ⊢
    have hk := s.2
    rw [dif_pos (hRt x hx), dif_pos (hRt y s.1)]
    simp only [LinearMap.comp_apply]
    have eg : g * v * x = g * y * (y⁻¹ * (v * x)) := by group
    rw [eg, G.2 ⟨_, hk⟩ (g * y), hr, hr, hr]
    have h1 : t * (y⁻¹ * (v * x))⁻¹ * t⁻¹ ∈ LevelSubgroup D n cc := by
      have e : t * (y⁻¹ * (v * x))⁻¹ * t⁻¹ = (x * t⁻¹)⁻¹ * v⁻¹ * (y * t⁻¹) := by group
      rw [e]
      exact (LevelSubgroup D n cc).mul_mem ((LevelSubgroup D n cc).mul_mem ((LevelSubgroup D n cc).inv_mem (hle (hRt x hx)))
        ((LevelSubgroup D n cc).inv_mem hv)) (hle (hRt y s.1))
    have key : ∀ m, ρ ⟨x * t⁻¹, hle (hRt x hx)⟩ (A (ρ ⟨(y⁻¹ * (v * x))⁻¹, hle ((LevelSubgroup D n (cc + 1)).inv_mem hk)⟩ m)) =
        ρ (⟨v, hv⟩⁻¹) (ρ ⟨y * t⁻¹, hle (hRt y s.1)⟩ (A m)) := by
      intro m
      rw [hA ⟨_, hle ((LevelSubgroup D n (cc + 1)).inv_mem hk)⟩ h1, ArtinGaloisProofs.UOperatorCommutation.rho_mul, ArtinGaloisProofs.UOperatorCommutation.rho_mul]
      congr 1
      congr 1
      apply Subtype.ext
      simp only [Subgroup.coe_mul, Subgroup.coe_inv]
      group
    exact key _

end ArtinGaloisProofs.LevelInclusionWeight
