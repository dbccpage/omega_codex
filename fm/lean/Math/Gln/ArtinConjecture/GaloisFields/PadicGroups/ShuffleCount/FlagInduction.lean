import Gln.ArtinConjecture.GaloisFields.PadicGroups.ShuffleCount.Flag
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain Filter MeasureTheory
open scoped Classical Pointwise Matrix ENNReal
noncomputable section
namespace ArtinGaloisProofs.ShuffleOrbitFiltration
open ArtinGalois.CyclicBaseChangeInputs ArtinGalois.PrincipalSeriesJacquet Equiv ArtinGaloisProofs.f43
open ArtinGalois.ParahoricJacquetModule (ParahoricCongruenceSubgroup)
open ArtinGaloisProofs.JacquetOperatorsCommute (Lev LeviIntegralPoints₃ LeviDoubleCoset hfn)
open ArtinGaloisProofs.GenEigenPartAdditive (gs mem_jointGenEigenspace_iff finrank_jointGenEigenspace_add pow_semiconj opE heckeOnEigenspace_comm)

variable {x : LocalCorrespondence.LF} {n i c : ℕ} {C : Fin n → (x.Kˣ →* ℂˣ)} {ϖ : x.Kˣ} {χ : x.K →*₀ ℂ}

theorem finrank_jointGenEigenspace_of_equiv {ι E F : Type} [Fintype ι] [AddCommGroup E] [Module ℂ E] [AddCommGroup F] [Module ℂ F]
    (f : ι → Module.End ℂ E) (g : ι → Module.End ℂ F) (e : ι → ℂ) (T : E ≃ₗ[ℂ] F) (hT : ∀ j z, T (f j z) = g j (T z)) :
    Module.finrank ℂ (gs f e Finset.univ) = Module.finrank ℂ (gs g e Finset.univ) := by
  refine LinearEquiv.finrank_eq (T.ofSubmodules _ _ ?_)
  have h1 : ∀ j (m : ℕ) (z : E), T (((f j - e j • 1) ^ m) z) = ((g j - e j • 1) ^ m) (T z) := fun j m z =>
    pow_semiconj (p := T.toLinearMap) (fun z => by simp [hT]) m z
  ext y
  constructor
  · rintro ⟨z, hz, rfl⟩
    refine mem_jointGenEigenspace_iff.2 fun j hj => ?_
    obtain ⟨m, hm⟩ := mem_jointGenEigenspace_iff.1 hz j hj
    exact ⟨m, by show ((g j - e j • 1) ^ m) (T z) = 0; rw [← h1, hm, map_zero]⟩
  · intro hy
    refine ⟨T.symm y, mem_jointGenEigenspace_iff.2 fun j hj => ?_, T.apply_symm_apply y⟩
    obtain ⟨m, hm⟩ := mem_jointGenEigenspace_iff.1 hy j hj
    exact ⟨m, T.injective (by rw [h1, T.apply_symm_apply, hm, map_zero])⟩

theorem card_step {W : Type} [Fintype W] (P : W → Prop) (w : W → ℕ) (r : ℕ) :
    Nat.card {a : W // P a ∧ r + 1 ≤ w a} + Nat.card {a : W // P a ∧ w a = r} = Nat.card {a : W // P a ∧ r ≤ w a} := by
  simp only [Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [← Finset.card_union_of_disjoint]
  · congr 1
    ext a
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> exact ⟨h1, by omega⟩
    · rintro ⟨h1, h2⟩
      rcases eq_or_lt_of_le h2 with h3 | h3
      · exact Or.inr ⟨h1, h3.symm⟩
      · exact Or.inl ⟨h1, h3⟩
  · rw [Finset.disjoint_filter]
    intro a _ h1 h2
    have := h1.2; have := h2.2; omega

theorem key {ι : Type} [Fintype ι] (h : Stab (PS C)) (hχ : IsChi c ϖ χ) (hc : 1 ≤ c)
    [FiniteDimensional ℂ (JacquetEigenspaceOfRep (restrictedRightTranslation (PS C) h) i χ)] (L : ι → Lev x n i) (e : ι → ℂ) (R : ℕ)
    (hR : ∀ w : Shuffle₂ n i, wt w < R) : ∀ d r, R ≤ r + d →
      Module.finrank ℂ (gs (E1 := OrbitFlag h χ i r) (fun j => opF (χ := χ) h r (L j)) e Finset.univ) =
      Nat.card {w : Shuffle₂ n i // (Adm C χ w ∧ ∀ j, nu C χ w (L j) = e j) ∧ r ≤ wt w} := by
  intro d
  induction d with
  | zero =>
    intro r hr
    have : IsEmpty {w : Shuffle₂ n i // (Adm C χ w ∧ ∀ j, nu C χ w (L j) = e j) ∧ r ≤ wt w} :=
      ⟨fun w => absurd (hR w.1) (by have := w.2.2; omega)⟩
    have : Subsingleton (OrbitFlag h χ i r) := by
      rw [flag_eq_bot_of_wt_lt h (r := r) fun w => lt_of_lt_of_le (hR w) (show R ≤ r by omega)]; infer_instance
    rw [Nat.card_of_isEmpty, Module.finrank_zero_of_subsingleton]
  | succ d ih =>
    intro r hr
    have comm : ∀ j k (z : OrbitFlag h χ i r), opF h r (L j) (opF h r (L k) z) = opF h r (L k) (opF h r (L j) z) :=
      fun j k z => Subtype.ext (heckeOnEigenspace_comm (L j) (L k) z.1)
    have H := finrank_jointGenEigenspace_add (E1 := OrbitFlag h χ i (r + 1)) (E2 := OrbitFlag h χ i r) (c := e) (e := fun j => opF (χ := χ) h (r + 1) (L j)) (f := fun j => opF (χ := χ) h r (L j))
      (g := fun j => diagonalOperator fun w : AdmissibleShuffle C χ i r => nu C χ w.1 (L j))
      (Submodule.inclusion_injective (flag_succ_le h r)) (phi_surj h hχ hc r) (phi_ker h r)
      (fun j z => Subtype.ext rfl) (fun j z => phi_op h r (L j) z) comm Finset.univ
    rw [H, ih (r + 1) (by omega), finrank_jointGenEigenspace_diagonal,
      ← card_step (fun w : Shuffle₂ n i => Adm C χ w ∧ ∀ j, nu C χ w (L j) = e j) wt r]
    congr 1
    exact Nat.card_congr ((Equiv.subtypeSubtypeEquivSubtypeInter (fun w : Shuffle₂ n i => wt w = r ∧ Adm C χ w)
      fun w => ∀ j, nu C χ w (L j) = e j).trans (Equiv.subtypeEquivRight fun w => by tauto))

theorem count {ι : Type} [Fintype ι] (h : Stab (PS C)) (hχ : IsChi c ϖ χ) (hc : 1 ≤ c)
    [FiniteDimensional ℂ (JacquetEigenspaceOfRep (restrictedRightTranslation (PS C) h) i χ)] (L : ι → Lev x n i) (e : ι → ℂ) :
    Module.finrank ℂ (gs (fun j => opE (restrictedRightTranslation (PS C) h) χ (L j)) e Finset.univ) =
      Nat.card {w : Shuffle₂ n i // Adm C χ w ∧ ∀ j, nu C χ w (L j) = e j} := by
  have k0 := key h hχ hc L e ((Finset.univ.sup fun w : Shuffle₂ n i => wt w) + 1)
    (fun w => Nat.lt_succ_of_le (Finset.le_sup (f := fun w : Shuffle₂ n i => wt w) (Finset.mem_univ w))) _ 0 (Nat.le_add_left _ 0)
  rw [← finrank_jointGenEigenspace_of_equiv (E := OrbitFlag h χ i 0) (fun j => opF (χ := χ) h 0 (L j)) (fun j => opE (restrictedRightTranslation (PS C) h) χ (L j)) e
    (LinearEquiv.ofTop _ (orbitFlag_zero h)) (fun j z => rfl), k0]
  exact Nat.card_congr (Equiv.subtypeEquivRight fun w => and_iff_left (Nat.zero_le _))

end ArtinGaloisProofs.ShuffleOrbitFiltration
