import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.TwistConjugateDual.ChangeOfVariable
import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.Topology
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.Satake.InverseParameter

set_option autoImplicit false
open NumberField IsDedekindDomain Filter Matrix MeasureTheory
open scoped Classical Topology Pointwise
noncomputable section
namespace ArtinGaloisProofs.F8B_tw

variable {A B : Type} [CommRing A] [CommRing B] {n : ℕ}

def th : GL (Fin n) A →* GL (Fin n) A where
  toFun := SymplecticTransfer.starGL
  map_one' := SymplecticTransfer.starGL_one
  map_mul' := SymplecticTransfer.starGL_mul

theorem th_apply (g : GL (Fin n) A) : th g = SymplecticTransfer.starGL g := rfl

theorem th_th (g : GL (Fin n) A) : th (th g) = g := SymplecticTransfer.starGL_starGL g

theorem th_val (g : GL (Fin n) A) (a b : Fin n) : (th g).val a b = (g⁻¹).val b.rev a.rev := rfl

theorem th_map (f : A →+* B) (g : GL (Fin n) A) :
    th (GeneralLinearGroup.map f g) = GeneralLinearGroup.map f (th g) :=
  Units.ext <| Matrix.ext fun a b => by rw [th_val, ← map_inv]; rfl

theorem th_emb (ι : A →ₙ+* B) (g : GL (Fin n) A) : th (RamanujanSelberg.emb ι g) = RamanujanSelberg.emb ι (th g) := by
  refine Units.ext <| Matrix.ext fun a b => ?_
  rw [th_val, ← map_inv]
  show (1 : Matrix (Fin n) (Fin n) B) b.rev a.rev + ι (((g⁻¹).val - 1) b.rev a.rev) =
    (1 : Matrix (Fin n) (Fin n) B) a b + ι (((th g).val - 1) a b)
  simp only [Matrix.sub_apply, th_val, Matrix.one_apply, Fin.rev_inj, eq_comm (a := a) (b := b)]

theorem invTranspose_scalarGL (z : Aˣ) : th (RamanujanSelberg.blockScalarDiagonal (n := n) n z) = RamanujanSelberg.blockScalarDiagonal n z⁻¹ := by
  refine Units.ext <| Matrix.ext fun a b => ?_
  rw [th_val]
  show Matrix.diagonal _ b.rev a.rev = Matrix.diagonal _ a b
  simp [Matrix.diagonal_apply, Fin.rev_inj, eq_comm (a := a) (b := b)]

theorem inverseTranspose_dia_mul {i : ℕ} (hi : i ≤ n) (z : Aˣ) :
    th (RamanujanSelberg.blockScalarDiagonal (n := n) i z) = RamanujanSelberg.blockScalarDiagonal n z⁻¹ * RamanujanSelberg.blockScalarDiagonal (n - i) z := by
  refine Units.ext <| Matrix.ext fun a b => ?_
  rw [th_val, Units.val_mul]
  show Matrix.diagonal _ b.rev a.rev = (Matrix.diagonal (fun c : Fin n => if c.val < n then (z⁻¹ : Aˣ).val else 1) *
    Matrix.diagonal (fun c : Fin n => if c.val < n - i then (z : A) else 1)) a b
  rw [Matrix.diagonal_mul_diagonal]
  by_cases e : a = b
  · subst e
    rw [Matrix.diagonal_apply_eq, Matrix.diagonal_apply_eq, if_pos a.isLt]
    by_cases h : a.val < n - i
    · rw [if_pos h, if_neg (by rw [Fin.val_rev]; omega), Units.inv_mul]
    · rw [if_neg h, if_pos (by rw [Fin.val_rev]; omega), mul_one]
  · rw [Matrix.diagonal_apply_ne _ e, Matrix.diagonal_apply_ne _ (fun h => e (Fin.rev_inj.1 h).symm)]

theorem th_uni {i : ℕ} (x : RamanujanSelberg.Blk n i → A) : th (RamanujanSelberg.uni x) = RamanujanSelberg.uni (fun p : RamanujanSelberg.Blk n (n - i) =>
    -x ⟨(p.1.2.rev, p.1.1.rev), by rw [Fin.val_rev]; have := p.2; omega, by rw [Fin.val_rev]; have := p.2; omega⟩) := by
  refine Units.ext <| Matrix.ext fun a b => ?_
  rw [th_val]
  show (1 : Matrix (Fin n) (Fin n) A) b.rev a.rev - RamanujanSelberg.blk x b.rev a.rev = (1 : Matrix (Fin n) (Fin n) A) a b + RamanujanSelberg.blk _ a b
  rw [show (1 : Matrix (Fin n) (Fin n) A) b.rev a.rev = (1 : Matrix (Fin n) (Fin n) A) a b by
    simp [Matrix.one_apply, Fin.rev_inj, eq_comm (a := a) (b := b)]]
  by_cases h : a.val < n - i ∧ n - i ≤ b.val
  · simp only [RamanujanSelberg.blk, Matrix.of_apply, dif_pos h]
    rw [dif_pos ⟨by rw [Fin.val_rev]; omega, by rw [Fin.val_rev]; omega⟩]
    rw [sub_eq_add_neg]
  · simp only [RamanujanSelberg.blk, Matrix.of_apply, dif_neg h]
    rw [dif_neg (by rw [Fin.val_rev, Fin.val_rev]; omega), sub_zero, add_zero]

variable {F : Type} [Field F] [NumberField F] {v : RamanujanSelberg.Pl F}

theorem invTranspose_mem_maximalCompact {k : GL (Fin n) (v.adicCompletion F)} (hk : k ∈ RamanujanSelberg.KO v n) : th k ∈ RamanujanSelberg.KO v n := by
  obtain ⟨k, rfl⟩ := hk
  exact ⟨th k, (th_map _ _).symm⟩

theorem th_jFin (g : GL (Fin n) (v.adicCompletion F)) : th (RamanujanSelberg.finitePlaceEmbedding v g) = RamanujanSelberg.finitePlaceEmbedding v (th g) := th_emb _ _

abbrev du (φ : RamanujanSelberg.G F n → ℂ) : RamanujanSelberg.G F n → ℂ := mv th 1 φ

theorem dualForm_apply (φ : RamanujanSelberg.G F n → ℂ) (g : RamanujanSelberg.G F n) : du φ g = φ (th g) := mul_one _

theorem isCuspForm_dualForm {φ : RamanujanSelberg.G F n → ℂ} (h : RamanujanSelberg.IsCuspForm φ) : RamanujanSelberg.IsCuspForm (du φ) where
  cont := by
    rw [funext (dualForm_apply φ)]
    exact h.cont.comp SymplecticTransfer.starGL_cont
  inv γ g := by rw [dualForm_apply, dualForm_apply, map_mul, th_map, h.inv]
  cen z := by
    obtain ⟨c, hc⟩ := h.cen z⁻¹
    exact ⟨c, fun g => by rw [dualForm_apply, dualForm_apply, map_mul, invTranspose_scalarGL, hc]⟩
  bdd := by
    obtain ⟨C, hC⟩ := h.bdd
    exact ⟨C, fun g => dualForm_apply φ g ▸ hC _⟩
  cusp i h0 h1 μ _ D hD g := by
    let L : (RamanujanSelberg.Blk n i → RamanujanSelberg.Ad F) ≃ₜ+ (RamanujanSelberg.Blk n (n - i) → RamanujanSelberg.Ad F) :=
      { toFun := fun x p => -x ⟨(p.1.2.rev, p.1.1.rev), by rw [Fin.val_rev]; have := p.2; omega, by rw [Fin.val_rev]; have := p.2; omega⟩
        invFun := fun y p => -y ⟨(p.1.2.rev, p.1.1.rev), by rw [Fin.val_rev]; have := p.2; omega, by rw [Fin.val_rev]; have := p.2; omega⟩
        left_inv := fun x => funext fun p => by simp
        right_inv := fun x => funext fun p => by simp
        map_add' := fun x y => funext fun p => neg_add _ _
        continuous_toFun := continuous_pi fun p => (continuous_apply _).neg
        continuous_invFun := continuous_pi fun p => (continuous_apply _).neg }
    haveI : BorelSpace (RamanujanSelberg.Blk n i → RamanujanSelberg.Ad F) := ⟨rfl⟩
    haveI : BorelSpace (RamanujanSelberg.Blk n (n - i) → RamanujanSelberg.Ad F) := ⟨rfl⟩
    let M : (RamanujanSelberg.Blk n i → RamanujanSelberg.Ad F) ≃ᵐ (RamanujanSelberg.Blk n (n - i) → RamanujanSelberg.Ad F) := L.toHomeomorph.toMeasurableEquiv
    haveI : (μ.map M).IsAddHaarMeasure := ContinuousAddEquiv.isAddHaarMeasure_map μ L
    let Γ := fun k : ℕ => AddSubgroup.pi Set.univ fun _ : RamanujanSelberg.Blk n k => AdeleRing.principalSubgroup (𝓞 F) F
    let e : Γ (n - i) ≃ Γ i :=
      { toFun := fun y => ⟨L.symm y.1, fun p _ => (AdeleRing.principalSubgroup (𝓞 F) F).neg_mem (y.2 _ trivial)⟩
        invFun := fun x => ⟨L x.1, fun p _ => (AdeleRing.principalSubgroup (𝓞 F) F).neg_mem (x.2 _ trivial)⟩
        left_inv := fun y => Subtype.ext (L.apply_symm_apply _)
        right_inv := fun x => Subtype.ext (L.symm_apply_apply _) }
    have hD' := hD.image_of_equiv (ν := μ.map M) M.toEquiv
      (MeasurePreserving.quasiMeasurePreserving ⟨M.symm.measurable, M.map_symm_map⟩) e
      (fun y x => show L (L.symm y.1 + x) = y.1 + L x by rw [map_add, L.apply_symm_apply])
    have := h.cusp (n - i) (by omega) (by omega) (μ.map M) _ hD' (th g)
    rw [setIntegral_map_equiv] at this
    rw [show M ⁻¹' (M.toEquiv '' D) = D from M.toEquiv.preimage_image D] at this
    refine Eq.trans (integral_congr_ae (Eventually.of_forall fun x => ?_)) this
    show du φ (RamanujanSelberg.uni x * g) = φ (RamanujanSelberg.uni (L x) * th g)
    rw [dualForm_apply, map_mul, th_uni]
    rfl
  ne e := h.ne (funext fun g => by simpa [dualForm_apply, th_th] using congrFun e (th g))

end ArtinGaloisProofs.F8B_tw
