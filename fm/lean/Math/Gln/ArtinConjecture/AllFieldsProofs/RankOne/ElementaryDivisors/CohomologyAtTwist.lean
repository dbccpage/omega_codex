import Gln.ArtinConjecture.AllFieldsProofs.RankOne.ContinuationAlongCurve.Defs
import Gln.ArtinConjecture.AllFields.EveryField.Companions.RigidExponentials
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Pole.Banach
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.Rank.TateGaloisCohomology
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical Matrix PowerSeries
namespace ArtinAllFieldsProofs.MinorOrders
open ArtinAllFieldsProofs.RankOneLaplace
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.Companions₂ ArtinAllFields.EF.MC ArtinSoluble ArtinSoluble.L ArtinSoluble.CA Filter Topology IsLocalRing
open ArtinSoluble.L.Loc (Z2 Curve)
open ArtinSoluble.L.Blk (weilToGalois recip primeUnit₂)
open ArtinSoluble.C.Rec (CompletedUnramifiedIntegers)
open ArtinAllFields.EF.An (HolOn IsPt)
open ArtinAllFields.EF.LocalAtP (OfType IsOrd V2)
open scoped ArtinAllFields.EF.An
variable {p N : ℕ} [Fact p.Prime] [Fact (7 ≤ p)] [NeZero N] {𝔈 : Curve p} {E : ImagQuad p} {B : Base p} {F : Fld E} [B.Over F.G] {u : B.PrimesAboveP F.K} {𝒯 : Torus u.K}
  {t : Bool} {C : CompleteFieldOverPadicComplex p} {R : Type} [CommRing R] [IsCNL R] [PComplete p R] {X S T : F.Lev} {j : CompletedUnramifiedIntegers p u.K →+* R}
set_option linter.unusedSimpArgs false
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false

theorem val_map {G ι A A' : Type} [CommRing A] [CommRing A'] (f : A →+* A') (c : Form G ι A) (z : G → ι → A) :
    (c.map f).val (fun g i => f (z g i)) = f (c.val z) := by
  simp only [Form.val, Form.map]
  rw [Finsupp.sum_mapRange_index (fun _ => zero_mul _), map_finsuppSum]
  simp only [map_mul]

theorem val_eq_sum {G ι A : Type} [CommRing A] (c : Form G ι A) (z : G → ι → A) :
    c.val z = ∑ x ∈ c.support, c x * z x.1 x.2 := rfl

theorem tw_ev {χ : F.G →* Rˣ} {ι : 𝕆 R →+* C} (pt : IsPoint ι) {V : MatRep u.K.fixingSubgroup Unit C}
    (hV : ∀ g, V g () () = restrictToBase ι (χ (B.loc F.K u.emb g))) (χ' : Chars 𝒯.G C) (g : u.K.fixingSubgroup) :
    ev pt χ' (atU (RingHom.id _) ((locTw 𝒯.π (cpt (MatRep.ofChar χ) u)) g () ())) = (χ' (𝒯.π g) : C) * V g () () := by
  letI : NormedAlgebra ℚ_[p] C := NormedAlgebra.restrictScalars ℚ_[p] (PadicAlgCl p) C
  simp only [locTw, cpt, MatRep.twist, MatRep.base, MatRep.map, MatRep.pull, MatRep.ofChar, MonoidHom.coe_mk, OneHom.coe_mk,
    MonoidHom.comp_apply, RingHom.mapMatrix_apply, Matrix.smul_apply, Matrix.map_apply, Matrix.one_apply_eq,
    Iwasawa.univChar, MonoidHom.coe_comp, Function.comp_apply, MonoidHom.coe_toHomUnits, smul_eq_mul, mul_one, map_mul, hV]
  simp only [RankOneLaplace.ev, IsPoint.evHom_apply, atU, RingHom.comp_apply, RingHom.id_apply, ev_mapCoeff, ev_of, ev_algebraMap,
    Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one, RingHom.mapMatrix_apply, Matrix.map_apply, Algebra.algebraMap_self,
    RingHom.id_apply, ContinuousMonoidHom.coe_toMonoidHom, restrictToBase, map_mul]
  rw [ev_mapCoeff, ev_mapCoeff, ev_of]
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.smul_apply, MonoidHom.one_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one,
    ev_algebraMap, RingHom.comp_apply, Algebra.algebraMap_self, RingHom.id_apply]
  congr 1
  refine (ev_algebraMap (ι.comp (algebraMap R (𝕆 R))) (((χ (B.loc F.K u.emb g) : R) • (1 : Matrix Unit Unit R)) () ()) χ').trans ?_
  simp
theorem key_point {K : PField p} [FiniteDimensional ℚ_[p] K] [HasQuad K] (φ : K.fixingSubgroup →ₜ* C.C) (hφ : φ ≠ Blk.BlockBundleRank.EulerCharacteristicDuality.cyclotomicCharacterHom₂ K C.C)
    {n : ℕ} (hn : Module.finrank ℚ_[p] K = 2 * n) (L : (K.fixingSubgroup → Unit → C.C) →ₗ[C.C] (Fin (2 * n) → C.C))
    (z : Fin (2 * n) → K.fixingSubgroup → Unit → C.C) (hz : ∀ l, z l ∈ Blk.cocycles ⇑(Blk.BlockBundleRank.EulerCharacteristicDuality.mat φ))
    (hD : IsUnit (Matrix.of fun i l => L (z l) i).det)
    {y b : K.fixingSubgroup → Unit → C.C} (hy : y ∈ Blk.cocycles ⇑(Blk.BlockBundleRank.EulerCharacteristicDuality.mat φ)) (hb : b ∈ Blk.cocycles ⇑(Blk.BlockBundleRank.EulerCharacteristicDuality.mat φ))
    (Ly : L y = 0) (Lb : L b = 0) (g g₀ : K.fixingSubgroup) : y g () * b g₀ () = y g₀ () * b g () := by
  set Z := Blk.cocycles ⇑(Blk.BlockBundleRank.EulerCharacteristicDuality.mat φ)
  haveI : FiniteDimensional C.C Z := Blk.BlockBundleRank.EulerCharacteristicDuality.finite_cocycles φ
  have hZ : Module.finrank C.C Z = 2 * n + 1 := by
    rw [Blk.BlockBundleRank.EulerCharacteristicDuality.finrank_char, if_neg hφ, hn]
  set L' : Z →ₗ[C.C] (Fin (2 * n) → C.C) := L.comp Z.subtype
  have hsurj : LinearMap.range L' = ⊤ := by
    refine LinearMap.range_eq_top.2 fun v => ?_
    set D : Matrix (Fin (2 * n)) (Fin (2 * n)) C.C := Matrix.of fun i l => L (z l) i
    refine ⟨∑ l, (D⁻¹ *ᵥ v) l • ⟨z l, hz l⟩, ?_⟩
    have e : L' (∑ l, (D⁻¹ *ᵥ v) l • ⟨z l, hz l⟩) = D *ᵥ (D⁻¹ *ᵥ v) := by
      funext i
      simp only [map_sum, map_smul, L', LinearMap.comp_apply, Submodule.subtype_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        Matrix.mulVec, dotProduct, D, Matrix.of_apply]
      exact Finset.sum_congr rfl fun l _ => mul_comm _ _
    rw [e, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hD,
      Matrix.one_mulVec]
  have hker : Module.finrank C.C (LinearMap.ker L') ≤ 1 := by
    have := L'.finrank_range_add_finrank_ker
    rw [hsurj, finrank_top, Module.finrank_fin_fun, hZ] at this
    omega
  obtain ⟨w, hw⟩ := finrank_le_one_iff.1 hker
  obtain ⟨cy, hcy⟩ := hw ⟨⟨y, hy⟩, by simpa [L'] using Ly⟩
  obtain ⟨cb, hcb⟩ := hw ⟨⟨b, hb⟩, by simpa [L'] using Lb⟩
  have ey : y = cy • (w : Z).1 := by
    have := congrArg (fun x : LinearMap.ker L' => ((x : Z) : K.fixingSubgroup → Unit → C.C)) hcy
    simpa using this.symm
  have eb : b = cb • (w : Z).1 := by
    have := congrArg (fun x : LinearMap.ker L' => ((x : Z) : K.fixingSubgroup → Unit → C.C)) hcb
    simpa using this.symm
  rw [ey, eb]
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

def phi {V : MatRep u.K.fixingSubgroup Unit C.C} (hc : Continuous V) (χ' : Chars 𝒯.G C.C) : u.K.fixingSubgroup →ₜ* C.C where
  toFun g := (χ' (𝒯.π g) : C.C) * V g () ()
  map_one' := by simp
  map_mul' a b := by simp [Matrix.mul_apply]; ring
  continuous_toFun := (RigidExponentials.cont χ').mul (hc.matrix_elem () ())

theorem phi_apply {V : MatRep u.K.fixingSubgroup Unit C.C} (hc : Continuous V) (χ' : Chars 𝒯.G C.C) (g) :
    phi (𝒯 := 𝒯) hc χ' g = (χ' (𝒯.π g) : C.C) * V g () () := rfl

theorem phi_ne {k : ℤ} {m : Emb p u.K → ℤ} (hi : High t m ![k]) {V : MatRep u.K.fixingSubgroup Unit C.C} (o : IsOrd V (fun _ => k))
    {χ' : Chars 𝒯.G C.C} (h : χ' ∈ 𝒯.hyp t C m) :
    phi (𝒯 := 𝒯) o.cont χ' ≠ Blk.BlockBundleRank.EulerCharacteristicDuality.cyclotomicCharacterHom₂ u.K C.C ∧ ∃ g₀, phi (𝒯 := 𝒯) o.cont χ' g₀ ≠ 1 := by
  have := Blk.Sen.char0 p C.C
  set δ : u.Kˣ →ₜ* C.Cˣ := LocalAtP.CriticalPoints₂.ch o () * χ'.comp 𝒯.S.π with hδ
  have hfδ : ∀ s, phi (𝒯 := 𝒯) o.cont χ' (weilToGalois s) = (δ (recip s) : C.C) := by
    intro s
    have e1 : (δ (recip s) : C.C) = (LocalAtP.CriticalPoints₂.ch o () (recip s) : C.C) * (χ' (𝒯.S.π (recip s)) : C.C) := rfl
    rw [e1, 𝒯.π_recip, ← LocalAtP.CriticalPoints₂.diag_galK_eq_ch o s (), phi_apply]
    exact mul_comm _ _
  obtain ⟨σ⟩ := RigidExponentials.rigid u.K t
  obtain ⟨pos, hw⟩ := RigidExponentials.wt_hyp (𝒯 := 𝒯) (RigidExponentials.weight_ordinary_character o () σ.1) (by simpa using hi σ σ.2 0) h
  have two : 2 ≤ (m σ + k).toNat := by have := hi σ σ.2 0; simp at this; omega
  refine ⟨fun e => ?_, ?_⟩
  · have hδ' : δ = Blk.BlockBundleRank.X C.C 1 * Blk.BlockBundleRank.Abs u.K C.C := by
      refine DFunLike.ext _ _ fun x => Units.ext ?_
      obtain ⟨s, rfl⟩ := Blk.recip_surjective x
      rw [← hfδ, e, Blk.BlockBundleRank.EulerCharacteristicDuality.cyclotomic_galK_eq_recip, Blk.BlockBundleRank.mul_val, Blk.BlockBundleRank.X_val, Blk.BlockBundleRank.Abs_val, Pi.mul_apply, map_mul]
    rw [← hδ, hδ', Blk.BlockBundleRank.wt_mul', Blk.BlockBundleRank.wt_X, Blk.BlockBundleRank.wt_Abs] at hw
    have : ((m σ + k).toNat : C.C) = 1 := by rw [← hw]; simp
    exact absurd (Nat.cast_injective (R := C.C) (this.trans Nat.cast_one.symm)) (by omega)
  · by_contra hne
    push Not at hne
    have hδ' : δ = 1 := by
      refine DFunLike.ext _ _ fun x => Units.ext ?_
      obtain ⟨s, rfl⟩ := Blk.recip_surjective x
      rw [← hfδ, hne]; rfl
    rw [← hδ, hδ', wt_one] at hw
    have : ((m σ + k).toNat : C.C) = 0 := hw.symm
    exact absurd (Nat.cast_eq_zero.1 this) (by omega)

end ArtinAllFieldsProofs.MinorOrders
