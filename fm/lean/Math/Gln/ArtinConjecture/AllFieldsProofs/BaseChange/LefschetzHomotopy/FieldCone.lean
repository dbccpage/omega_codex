import Mathlib
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSimpArgs false
noncomputable section
namespace ArtinAllFieldsProofs.LefschetzHomotopyBaseChange
open CategoryTheory Limits Opposite IsLocalRing TensorProduct

section FieldCone
variable {k : Type} [Field k]

private lemma exists_sect {A B : Type} [AddCommGroup A] [Module k A] [AddCommGroup B] [Module k B]
    (d : A →ₗ[k] B) : ∃ σ : B →ₗ[k] A, ∀ b ∈ LinearMap.range d, d (σ b) = b := by
  obtain ⟨g, hg⟩ := d.rangeRestrict.exists_rightInverse_of_surjective d.range_rangeRestrict
  obtain ⟨σ, hσ⟩ := LinearMap.exists_extend g
  refine ⟨σ, fun b hb => ?_⟩
  have h1 : d.rangeRestrict (g ⟨b, hb⟩) = ⟨b, hb⟩ := congrArg (fun F => F ⟨b, hb⟩) hg
  have h2 : σ b = g ⟨b, hb⟩ := congrArg (fun F => F ⟨b, hb⟩) hσ
  rw [h2]
  exact congrArg Subtype.val h1

private lemma contractible_of_exact (Z : ChainComplex (ModuleCat.{0} k) ℕ)
    (h0 : ∀ z : Z.X 0, ∃ w : Z.X 1, (Z.d 1 0).hom w = z)
    (hs : ∀ n (z : Z.X (n + 1)), (Z.d (n + 1) n).hom z = 0 → ∃ w : Z.X (n + 2), (Z.d (n + 2) (n + 1)).hom w = z) :
    Nonempty (Homotopy (𝟙 Z) 0) := by
  have hσ : ∀ n, ∃ σ : Z.X n →ₗ[k] Z.X (n + 1),
      ∀ b : Z.X n, (∃ w : Z.X (n + 1), (Z.d (n + 1) n).hom w = b) → (Z.d (n + 1) n).hom (σ b) = b := by
    intro n
    obtain ⟨σ, hσ⟩ := exists_sect (Z.d (n + 1) n).hom
    exact ⟨σ, fun b ⟨w, hw⟩ => hσ b ⟨w, hw⟩⟩
  choose σ hσ using hσ
  have dd : ∀ n (x : Z.X (n + 2)), (Z.d (n + 1) n).hom ((Z.d (n + 2) (n + 1)).hom x) = 0 := by
    intro n x
    rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, Z.d_comp_d]
    rfl
  refine ⟨Homotopy.mkInductive (𝟙 Z) (ModuleCat.ofHom (σ 0)) ?_
    (ModuleCat.ofHom (σ 1 ∘ₗ (LinearMap.id - σ 0 ∘ₗ (Z.d 1 0).hom))) ?_ ?_⟩
  · ext z
    simp only [HomologicalComplex.id_f, ModuleCat.id_apply, ModuleCat.hom_comp, ModuleCat.hom_ofHom,
      LinearMap.comp_apply]
    exact (hσ 0 z (h0 z)).symm
  · ext z
    simp only [HomologicalComplex.id_f, ModuleCat.id_apply, ModuleCat.hom_add, ModuleCat.hom_comp,
      ModuleCat.hom_ofHom, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply]
    have hc : (Z.d 1 0).hom (z - σ 0 ((Z.d 1 0).hom z)) = 0 := by
      rw [map_sub, hσ 0 _ (h0 _), sub_self]
    rw [hσ 1 _ (hs 0 _ hc)]
    abel
  · rintro n ⟨f, f', hf⟩
    refine ⟨ModuleCat.ofHom (σ (n + 2) ∘ₗ (LinearMap.id - f'.hom ∘ₗ (Z.d (n + 2) (n + 1)).hom)), ?_⟩
    ext z
    simp only [HomologicalComplex.id_f, ModuleCat.id_apply, ModuleCat.hom_add, ModuleCat.hom_comp,
      ModuleCat.hom_ofHom, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply]
    have key : (Z.d (n + 2) (n + 1)).hom z = (Z.d (n + 2) (n + 1)).hom (f'.hom ((Z.d (n + 2) (n + 1)).hom z)) := by
      have := congrArg (fun m => m.hom ((Z.d (n + 2) (n + 1)).hom z)) hf
      simp only [HomologicalComplex.id_f, ModuleCat.id_apply, ModuleCat.hom_add, ModuleCat.hom_comp,
        LinearMap.add_apply, LinearMap.comp_apply, dd, map_zero, zero_add] at this
      exact this
    have hc : (Z.d (n + 2) (n + 1)).hom (z - f'.hom ((Z.d (n + 2) (n + 1)).hom z)) = 0 := by
      rw [map_sub, ← key, sub_self]
    rw [hσ (n + 2) _ (hs (n + 1) _ hc)]
    abel

end FieldCone

open HomologicalComplex in
theorem cofiber_contractible_of_quasiIso {k : Type} [Field k] {K L : ChainComplex (ModuleCat.{0} k) ℕ}
    (φ : K ⟶ L) [QuasiIso φ] : Nonempty (Homotopy (𝟙 (HomologicalComplex.homotopyCofiber φ)) 0) := by
  have hpK : ∀ n, Projective (K.X n) := fun n => ModuleCat.projective_of_free (Module.Free.chooseBasis k (K.X n))
  have hpL : ∀ n, Projective (L.X n) := fun n => ModuleCat.projective_of_free (Module.Free.chooseBasis k (L.X n))
  obtain ⟨e, he⟩ := (ChainComplex.quasiIso_iff_of_projective φ).1 inferInstance
  set ψ := e.inv
  have H1 : Homotopy (φ ≫ ψ) (𝟙 K) := he ▸ e.homotopyHomInvId
  have H2 : Homotopy (ψ ≫ φ) (𝟙 L) := he ▸ e.homotopyInvHomId
  have hK0 : ∀ x : K.X 0, (ψ.f 0).hom ((φ.f 0).hom x) = (K.d 1 0).hom ((H1.hom 0 1).hom x) + x := by
    intro x
    have h := H1.comm 0
    rw [Homotopy.dNext_zero_chainComplex, Homotopy.prevD_chainComplex] at h
    have := congrArg (fun m => m.hom x) h
    simp only [HomologicalComplex.comp_f, HomologicalComplex.id_f, ModuleCat.hom_add, ModuleCat.hom_comp, ModuleCat.hom_zero, ModuleCat.id_apply, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.zero_apply, zero_add] at this
    exact this
  have hKs : ∀ m (x : K.X (m + 1)), (ψ.f (m + 1)).hom ((φ.f (m + 1)).hom x) =
      (H1.hom m (m + 1)).hom ((K.d (m + 1) m).hom x) + (K.d (m + 2) (m + 1)).hom ((H1.hom (m + 1) (m + 2)).hom x) + x := by
    intro m x
    have h := H1.comm (m + 1)
    rw [Homotopy.dNext_succ_chainComplex, Homotopy.prevD_chainComplex] at h
    have := congrArg (fun m => m.hom x) h
    simp only [HomologicalComplex.comp_f, HomologicalComplex.id_f, ModuleCat.hom_add, ModuleCat.hom_comp, ModuleCat.hom_zero, ModuleCat.id_apply, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.zero_apply, zero_add] at this
    exact this
  have hL0 : ∀ y : L.X 0, (φ.f 0).hom ((ψ.f 0).hom y) = (L.d 1 0).hom ((H2.hom 0 1).hom y) + y := by
    intro y
    have h := H2.comm 0
    rw [Homotopy.dNext_zero_chainComplex, Homotopy.prevD_chainComplex] at h
    have := congrArg (fun m => m.hom y) h
    simp only [HomologicalComplex.comp_f, HomologicalComplex.id_f, ModuleCat.hom_add, ModuleCat.hom_comp, ModuleCat.hom_zero, ModuleCat.id_apply, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.zero_apply, zero_add] at this
    exact this
  have hLs : ∀ m (y : L.X (m + 1)), (φ.f (m + 1)).hom ((ψ.f (m + 1)).hom y) =
      (H2.hom m (m + 1)).hom ((L.d (m + 1) m).hom y) + (L.d (m + 2) (m + 1)).hom ((H2.hom (m + 1) (m + 2)).hom y) + y := by
    intro m y
    have h := H2.comm (m + 1)
    rw [Homotopy.dNext_succ_chainComplex, Homotopy.prevD_chainComplex] at h
    have := congrArg (fun m => m.hom y) h
    simp only [HomologicalComplex.comp_f, HomologicalComplex.id_f, ModuleCat.hom_add, ModuleCat.hom_comp, ModuleCat.hom_zero, ModuleCat.id_apply, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.zero_apply, zero_add] at this
    exact this
  have cφ : ∀ i j (x : K.X i), (L.d i j).hom ((φ.f i).hom x) = (φ.f j).hom ((K.d i j).hom x) := by
    intro i j x
    have := congrArg (fun m => m.hom x) (φ.comm i j)
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at this
    exact this
  have cψ : ∀ i j (y : L.X i), (K.d i j).hom ((ψ.f i).hom y) = (ψ.f j).hom ((L.d i j).hom y) := by
    intro i j y
    have := congrArg (fun m => m.hom y) (ψ.comm i j)
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at this
    exact this

  have hr : ∀ n : ℕ, (ComplexShape.down ℕ).Rel (n + 1) n := fun n => rfl
  let X := HomologicalComplex.homotopyCofiber φ
  have e1 : ∀ n (a : K.X n), (homotopyCofiber.fstX φ (n + 1) n (hr n)).hom ((homotopyCofiber.inlX φ n (n + 1) (hr n)).hom a) = a := by
    intro n a
    rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, homotopyCofiber.inlX_fstX]; rfl
  have e2 : ∀ n (a : K.X n), (homotopyCofiber.sndX φ (n + 1)).hom ((homotopyCofiber.inlX φ n (n + 1) (hr n)).hom a) = 0 := by
    intro n a
    rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, homotopyCofiber.inlX_sndX]; rfl
  have e3 : ∀ n (b : L.X (n + 1)), (homotopyCofiber.fstX φ (n + 1) n (hr n)).hom ((homotopyCofiber.inrX φ (n + 1)).hom b) = 0 := by
    intro n b
    rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, homotopyCofiber.inrX_fstX]; rfl
  have e4 : ∀ i (b : L.X i), (homotopyCofiber.sndX φ i).hom ((homotopyCofiber.inrX φ i).hom b) = b := by
    intro i b
    rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, homotopyCofiber.inrX_sndX]; rfl
  have decomp : ∀ n (z : X.X (n + 1)), z = (homotopyCofiber.inlX φ n (n + 1) (hr n)).hom ((homotopyCofiber.fstX φ (n + 1) n (hr n)).hom z) +
      (homotopyCofiber.inrX φ (n + 1)).hom ((homotopyCofiber.sndX φ (n + 1)).hom z) := by
    intro n z
    have e : homotopyCofiber.fstX φ (n + 1) n (hr n) ≫ homotopyCofiber.inlX φ n (n + 1) (hr n) +
        homotopyCofiber.sndX φ (n + 1) ≫ homotopyCofiber.inrX φ (n + 1) = 𝟙 _ := by
      apply homotopyCofiber.ext_to_X φ (n + 1) n (hr n) <;> simp
    have := congrArg (fun m => m.hom z) e
    simp only [ModuleCat.hom_add, ModuleCat.hom_comp, LinearMap.add_apply, LinearMap.comp_apply, ModuleCat.id_apply] at this
    exact this.symm
  have inj0 : ∀ z z' : X.X 0, (homotopyCofiber.sndX φ 0).hom z = (homotopyCofiber.sndX φ 0).hom z' → z = z' := by
    intro z z' h
    have e := homotopyCofiber.sndX_inrX φ 0 (by simp)
    have hz := congrArg (fun m => m.hom z) e
    have hz' := congrArg (fun m => m.hom z') e
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.id_apply] at hz hz'
    rw [← hz, ← hz', h]
  have dsnd : ∀ n (z : X.X (n + 1)), (homotopyCofiber.sndX φ n).hom ((X.d (n + 1) n).hom z) =
      (φ.f n).hom ((homotopyCofiber.fstX φ (n + 1) n (hr n)).hom z) + (L.d (n + 1) n).hom ((homotopyCofiber.sndX φ (n + 1)).hom z) := by
    intro n z
    have := congrArg (fun m => m.hom z) (homotopyCofiber.d_sndX φ (n + 1) n (hr n))
    simp only [ModuleCat.hom_add, ModuleCat.hom_comp, LinearMap.add_apply, LinearMap.comp_apply] at this
    exact this
  have dfst : ∀ n (z : X.X (n + 2)), (homotopyCofiber.fstX φ (n + 1) n (hr n)).hom ((X.d (n + 2) (n + 1)).hom z) =
      -(K.d (n + 1) n).hom ((homotopyCofiber.fstX φ (n + 2) (n + 1) (hr (n + 1))).hom z) := by
    intro n z
    have := congrArg (fun m => m.hom z) (homotopyCofiber.d_fstX φ (n + 2) (n + 1) n (hr (n + 1)) (hr n))
    simp only [ModuleCat.hom_neg, ModuleCat.hom_comp, LinearMap.neg_apply, LinearMap.comp_apply] at this
    exact this
  apply contractible_of_exact X
  · intro z
    set y := (homotopyCofiber.sndX φ 0).hom z
    refine ⟨(homotopyCofiber.inlX φ 0 1 (hr 0)).hom ((ψ.f 0).hom y) + (homotopyCofiber.inrX φ 1).hom (-(H2.hom 0 1).hom y), ?_⟩
    apply inj0
    rw [dsnd 0]
    simp only [map_add, map_neg, map_zero, e1, e2, e3, e4, add_zero, zero_add]
    have hL0' : (φ.f 0).hom ((ψ.f 0).hom y) = (L.d (0 + 1) 0).hom ((H2.hom 0 1).hom y) + y := hL0 y
    rw [hL0']
    abel
  · intro n z hz
    set a := (homotopyCofiber.fstX φ (n + 1) n (hr n)).hom z
    set b := (homotopyCofiber.sndX φ (n + 1)).hom z
    have hb : (φ.f n).hom a + (L.d (n + 1) n).hom b = 0 := by
      have := dsnd n z
      rw [hz, map_zero] at this
      exact this.symm
    set x' : K.X (n + 1) := -(ψ.f (n + 1)).hom b - (H1.hom n (n + 1)).hom a
    have hx' : (K.d (n + 1) n).hom x' = a := by
      have hψb : (K.d (n + 1) n).hom ((ψ.f (n + 1)).hom b) = -(ψ.f n).hom ((φ.f n).hom a) := by
        rw [cψ, ← map_neg, eq_neg_of_add_eq_zero_right hb]
      cases n with
      | zero =>
        have := hK0 a
        simp only [x', map_sub, map_neg, hψb]
        rw [this]; abel
      | succ m =>
        have hda : (K.d (m + 1) m).hom a = 0 := by
          have := dfst m z
          rw [hz, map_zero] at this
          exact neg_eq_zero.mp this.symm
        have := hKs m a
        rw [hda, map_zero, zero_add] at this
        simp only [x', map_sub, map_neg, hψb]
        rw [this]; abel
    set y0 : L.X (n + 1) := b + (φ.f (n + 1)).hom x'
    have hy0 : (L.d (n + 1) n).hom y0 = 0 := by
      simp only [y0, map_add, cφ, hx']
      rw [add_comm]; exact hb
    set c := (ψ.f (n + 1)).hom y0
    have hc : (K.d (n + 1) n).hom c = 0 := by
      simp only [c, cψ, hy0, map_zero]
    have hφc : (φ.f (n + 1)).hom c = (L.d (n + 2) (n + 1)).hom ((H2.hom (n + 1) (n + 2)).hom y0) + y0 := by
      have := hLs n y0
      rw [hy0, map_zero, zero_add] at this
      exact this
    refine ⟨(homotopyCofiber.inlX φ (n + 1) (n + 2) (hr (n + 1))).hom (c - x') +
      (homotopyCofiber.inrX φ (n + 2)).hom (-(H2.hom (n + 1) (n + 2)).hom y0), ?_⟩
    rw [decomp n ((X.d (n + 2) (n + 1)).hom _), decomp n z]
    congr 2
    · rw [dfst n]
      simp only [map_add, map_zero, e1, e3, add_zero, map_sub, hc, hx', zero_sub, neg_neg]
      rfl
    · rw [dsnd (n + 1)]
      simp only [map_add, map_neg, map_zero, e1, e2, e3, e4, add_zero, zero_add, map_sub]
      have hφc' : (φ.f (n + 1)).hom c = (L.d (n + 1 + 1) (n + 1)).hom ((H2.hom (n + 1) (n + 2)).hom y0) + y0 := hφc
      rw [hφc']
      simp only [y0]
      abel


end ArtinAllFieldsProofs.LefschetzHomotopyBaseChange
