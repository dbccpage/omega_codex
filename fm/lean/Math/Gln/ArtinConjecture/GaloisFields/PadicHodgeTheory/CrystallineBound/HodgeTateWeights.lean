import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.CrystallineBound.DualNumberCoefficients
import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.SlopesInExtensions.HodgeTateSubadditive
set_option autoImplicit false
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing ArtinGalois.Loc ArtinGalois.Lift ArtinGalois.Newton ArtinGalois.Data ArtinGalois.B8 ArtinGalois.BImp ArtinGalois.BNodes
noncomputable section
namespace ArtinGaloisProofs.CrystallineCocycleBound
variable {p : ℕ} [Fact p.Prime]

def r1 (E : Cf p) (j : Qb →+* Ql p) (r₀ : Rep p (OE E)) (z : G → Matrix (Fin p) (Fin p) (OE E)) :
    PadicHodge.Γ p → GL (Fin (p * 2)) (PadicHodge.OE E) := fun γ =>
  Units.map (regularRepBlock p (dB (PadicHodge.OE E))).toMonoidHom (rZ E j r₀ z γ)

theorem fst_rZ_val (E : Cf p) (j : Qb →+* Ql p) (r₀ : Rep p (OE E)) (z : G → Matrix (Fin p) (Fin p) (OE E))
    (γ : PadicHodge.Γ p) (a b : Fin p) :
    TrivSqZeroExt.fst ((rZ E j r₀ z γ).val a b) = eO E ((r₀ (PadicHodge.res j γ)).val a b) :=
  congrArg (fun u : GL (Fin p) (PadicHodge.OE E) => u.val a b) (congrFun (psh_yD_rZ_eq_rL E j r₀ z) γ)

theorem r1_apply (E : Cf p) (j : Qb →+* Ql p) (r₀ : Rep p (OE E)) (z : G → Matrix (Fin p) (Fin p) (OE E))
    (γ : PadicHodge.Γ p) (i k : Fin p) (a c : Fin 2) :
    (r1 E j r₀ z γ).val (finProdFinEquiv (i, a)) (finProdFinEquiv (k, c)) =
      !![TrivSqZeroExt.fst ((rZ E j r₀ z γ).val i k), TrivSqZeroExt.snd ((rZ E j r₀ z γ).val i k);
        0, TrivSqZeroExt.fst ((rZ E j r₀ z γ).val i k)] a c := by
  exact (regularRepBlock_apply p (dB (PadicHodge.OE E)) (show Matrix (Fin p) (Fin p) (DualNumber (PadicHodge.OE E)) from
    (rZ E j r₀ z γ).val) i k a c).trans (leftMulMatrix_dB _ _ a c)

theorem bd_apply {R : Type} [CommRing R] {k n : ℕ} (A : Matrix (Fin k) (Fin k) R) (B : Matrix (Fin k) (Fin n) R)
    (C : Matrix (Fin n) (Fin k) R) (D : Matrix (Fin n) (Fin n) R) (x y : Fin k ⊕ Fin n) :
    ArtinGaloisProofs.SlopesInExtensions.bd A B C D (finSumFinEquiv x) (finSumFinEquiv y) = Matrix.fromBlocks A B C D x y := by
  simp [ArtinGaloisProofs.SlopesInExtensions.bd, Matrix.reindex_apply]

theorem toL_twist_apply {E : PadicHodge.PadicCoeffField p} {n : ℕ} (a : ℤ) (ρ : PadicHodge.Γ p → GL (Fin n) (PadicHodge.OE E)) (g : PadicHodge.Γ p) (I J : Fin n) :
    (PadicHodge.toL (BreuilKisin.tw a ρ) g).val I J = (PadicHodge.epsL g ^ a : (PadicHodge.Qp p)ˣ) * ((ρ g).val I J : PadicHodge.Qp p) := by
  rw [BreuilKisin.PointClosedness.toL_tw_val]; rfl

theorem hodgeTate_weights_tw_r1_bounds (F : Fld) (E : Cf p) (r₀ : Rep p (OE E)) (P : Ideal Zb) (b κ : ℕ) [FiniteDimensional ℚ F]
    (hκ : 0 < κ) (cris : CrysAt F P (push (toPadicAlgClosure E) r₀))
    (ht : ∀ j, DworkFamily.St.Ind j P → ∀ γ, DworkFamily.St.HasHodgeTateWeightMultiset (DworkFamily.St.localGaloisSubgroup j F P) (DworkFamily.St.pullbackToLocalGalois j (push (toPadicAlgClosure E) r₀)) γ (stepWeights b κ))
    (j : Qb →+* Ql p) (hj : PadicHodge.Ind j P) (K : PadicHodge.PadicCoeffField p) (eK : K.fixingSubgroup = PadicHodge.localGaloisComap j F P)
    (z : G → Matrix (Fin p) (Fin p) (OE E)) (γ : PadicHodge.Γ p) (i : ℤ)
    (hi : Module.finrank (PadicHodge.Qp p) (PadicHodge.HodgeTateSpace K.fixingSubgroup
      (PadicHodge.toL (BreuilKisin.tw (-((b * κ : ℕ) : ℤ)) (r1 E j r₀ z))) γ i) ≠ 0) :
    0 ≤ i ∧ i ≤ ((2 * b * κ : ℕ) : ℤ) := by
  set a : ℤ := ((b * κ : ℕ) : ℤ)
  set τ := PadicHodge.toL (BreuilKisin.tw (-a) (r1 E j r₀ z))
  set U := PadicHodge.toL (rT E j r₀ b κ)
  let V : PadicHodge.LRep p (p + p) := fun g =>
    Units.map (Matrix.reindexAlgEquiv (PadicHodge.Qp p) (PadicHodge.Qp p) (e3 p)).toMonoidHom (τ g)
  have hV0 : ∀ g x y, (V g).val (finSumFinEquiv x) (finSumFinEquiv y) =
      (τ g).val ((e3 p).symm (finSumFinEquiv x)) ((e3 p).symm (finSumFinEquiv y)) := fun g x y => rfl
  have hV : ∀ g ∈ K.fixingSubgroup, ∃ c, (V g).val = ArtinGaloisProofs.SlopesInExtensions.bd (U g).val c 0 (U g).val := fun g _ => by
    refine ⟨fun x y => (V g).val (finSumFinEquiv (Sum.inl x)) (finSumFinEquiv (Sum.inr y)), ?_⟩
    refine Matrix.ext fun I J => ?_
    obtain ⟨x, rfl⟩ := finSumFinEquiv.surjective I
    obtain ⟨y, rfl⟩ := finSumFinEquiv.surjective J
    erw [bd_apply, hV0]
    rcases x with x | x <;> rcases y with y | y
    · erw [Matrix.fromBlocks_apply₁₁, e3_symm_inl, e3_symm_inl, toL_twist_apply, r1_apply]
      simp only [U, rT, toL_twist_apply, fst_rZ_val]; rfl
    · erw [Matrix.fromBlocks_apply₁₂]
      exact (hV0 g _ _).symm
    · erw [Matrix.fromBlocks_apply₂₁, e3_symm_inr, e3_symm_inl, toL_twist_apply, r1_apply]
      simp
    · erw [Matrix.fromBlocks_apply₂₂, e3_symm_inr, e3_symm_inr, toL_twist_apply, r1_apply]
      simp only [U, rT, toL_twist_apply, fst_rZ_val]; rfl
  have hop : IsOpen (K.fixingSubgroup : Set (PadicHodge.Γ p)) := by rw [eK]; exact LarsenPink.isOpen_localGaloisSubgroup hj F
  have h1 := ht_reindex (e3 p) (H := K.fixingSubgroup) (ρ := τ) (ρ' := V) (fun g _ => rfl) γ i
  have h2 := ArtinGaloisProofs.SlopesInExtensions.ht_le hop hV γ i
  refine (hodgeTate_weights_rT_bounds F E r₀ P b κ hκ cris ht j hj K eK).2.2 γ i fun h0 => hi ?_
  have h0' : Module.finrank (PadicHodge.Qp p) (PadicHodge.HodgeTateSpace K.fixingSubgroup U γ i) = 0 := h0
  omega

end ArtinGaloisProofs.CrystallineCocycleBound
