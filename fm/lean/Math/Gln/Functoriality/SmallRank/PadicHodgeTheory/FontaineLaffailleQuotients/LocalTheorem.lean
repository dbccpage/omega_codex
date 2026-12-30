import Gln.Functoriality.SmallRank.PadicHodgeTheory.FontaineLaffailleQuotients.FilteredComplement
import Gln.Functoriality.SmallRank.PadicHodgeTheory.FontaineLaffaille.LangTheoremOverTilt
import Mathlib.RingTheory.DualNumber
section

open PadicHodge PadicHodge.Z TameTaylorWilesSystems TameTaylorWilesSystems.AinfFrobeniusEquations
open scoped Matrix

noncomputable section
namespace LocalGlobalTorsion.FontaineLaffailleDualNumbers₂.FontaineLaffailleFiniteAlgebras
variable {p : ℕ} [Fact p.Prime]

theorem fieldQ (h2 : FiniteSubquotientIsQuotient p) (h3 : FontaineLaffailleFiniteFieldQuotient p) {h n : ℕ} {E : PadicCoeffField p} {K : Type} [Field K] [Algebra ℤ_[p] K]
    [Algebra (OE E) K] [IsScalarTower ℤ_[p] (OE E) K] (ρ : Γ p → GL (Fin n) K)
    (fd : FiniteDimensional ℚ_[p] E) (hp : 4 * h + 7 ≤ p) (fin : Finite K)
    (H : IsFontaineLaffailleSubquotient h E (Fin n → K) (colAct ρ)) : IsFontaineLaffailleRep h ρ := by
  obtain ⟨m, σ, π, hσ, hπ, eq⟩ := h2 h E _ (colAct ρ) fd hp inferInstance H
  let f : OE E →ₐ[ℤ_[p]] K := IsScalarTower.toAlgHom ℤ_[p] (OE E) K
  let c : Matrix (Fin n) (Fin m) K := Matrix.of fun i j => π (Pi.single j 1) i
  have hc : ∀ v, π v = c *ᵥ (fun j => f (v j)) := fun v => by
    funext i
    rw [LinearMap.pi_apply_eq_sum_univ π v]
    simp only [Finset.sum_apply, Pi.smul_apply, Matrix.mulVec, dotProduct, Matrix.of_apply, c]
    refine Finset.sum_congr rfl fun j _ => ?_
    have e0 : (fun k => if j = k then (1 : OE E) else 0) = Pi.single j 1 := by
      funext k
      simp [Pi.single_apply, eq_comm]
    rw [Algebra.smul_def, mul_comm, e0]
    rfl
  obtain ⟨X, μ, Y, F⟩ := hσ
  refine h3 h m n K (BreuilKisin.psh f.toRingHom σ) ρ c fin hp ⟨_, _, _, IsFontaineLaffaille.map f F⟩ ?_ ?_
  · intro w
    obtain ⟨v, rfl⟩ := hπ w
    exact ⟨fun j => f (v j), (hc v).symm⟩
  · intro g
    have key : ∀ v : Fin m → OE E, (ρ g).val *ᵥ (c *ᵥ fun j => f (v j)) =
        c *ᵥ ((BreuilKisin.psh f.toRingHom σ g).val *ᵥ fun j => f (v j)) := fun v => by
      rw [← hc, show (ρ g).val *ᵥ π v = colAct ρ g (π v) from rfl, ← eq, hc]
      congr 1
      funext i
      exact RingHom.map_mulVec f.toRingHom (σ g).val v i
    refine Matrix.ext fun i j => ?_
    have := congrFun (key (Pi.single j 1)) i
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec] at this
    have e : (fun k => f ((Pi.single j 1 : Fin m → OE E) k)) = Pi.single j 1 := by
      funext k
      by_cases hk : k = j
      · subst hk; simp
      · simp [hk]
    rw [e, Matrix.mulVec_single_one, Matrix.mulVec_single_one] at this
    exact this

def mm {K : Type} [Field K] {m n : ℕ} (e : (Fin m → K) ≃ₗ[K] (Fin n → DualNumber K)) :
    Matrix (Fin n) (Fin n) (DualNumber K) →* Matrix (Fin m) (Fin m) K where
  toFun T := LinearMap.toMatrix' (e.symm.toLinearMap ∘ₗ (T.mulVecLin.restrictScalars K) ∘ₗ e.toLinearMap)
  map_one' := by
    refine LinearMap.toMatrix'.symm.injective ?_
    ext v
    simp
  map_mul' S T := by
    refine Matrix.toLin'.injective (LinearMap.ext fun v => ?_)
    simp [Matrix.toLin'_mul]

theorem equiv_transportMatrix_mulVec {K : Type} [Field K] {m n : ℕ} (e : (Fin m → K) ≃ₗ[K] (Fin n → DualNumber K))
    (T : Matrix (Fin n) (Fin n) (DualNumber K)) (v : Fin m → K) : e (mm e T *ᵥ v) = T *ᵥ e v := by
  simp [mm, LinearMap.toMatrix'_mulVec]

theorem isFontaineLaffailleRep_dualNumber_of_subquotient (h1 : SubquotientClosure p) (h2 : FiniteSubquotientIsQuotient p) (h3 : FontaineLaffailleFiniteFieldQuotient p) (h4 : FontaineLaffailleDualNumbers p) {h n : ℕ} {E : PadicCoeffField p} {K : Type} [Field K]
    [Algebra ℤ_[p] K] [Algebra (OE E) K] [IsScalarTower ℤ_[p] (OE E) K] (V : Γ p → GL (Fin n) (DualNumber K))
    (fd : FiniteDimensional ℚ_[p] E) (hp : 4 * h + 7 ≤ p) (fin : Finite K)
    (H : IsFontaineLaffailleSubquotient h E (Fin n → DualNumber K) (colAct V)) : IsFontaineLaffailleRep h V := by
  haveI : Finite (DualNumber K) := inferInstanceAs (Finite (K × K))
  haveI : Module.Finite K (Fin n → DualNumber K) := Module.Finite.of_finite
  let e : (Fin (Module.finrank K (Fin n → DualNumber K)) → K) ≃ₗ[K] (Fin n → DualNumber K) :=
    (Module.finBasis K (Fin n → DualNumber K)).equivFun.symm
  let σ : Γ p → GL (Fin _) K := fun g => Units.map (mm e) (V g)
  have cm : ∀ g v, e ((σ g).val *ᵥ v) = (V g).val *ᵥ e v := fun g v => equiv_transportMatrix_mulVec e _ v
  have Hσ : IsFontaineLaffailleSubquotient h E _ (colAct σ) := ((h1 h E).2.1 _ _ (colAct V) (colAct σ)
    (e.toLinearMap.restrictScalars (OE E)) cm).1 e.injective H
  exact h4 h _ n K σ V e fin hp (fieldQ h2 h3 σ fd hp fin Hσ) cm
end LocalGlobalTorsion.FontaineLaffailleDualNumbers₂.FontaineLaffailleFiniteAlgebras
end
end
section

open PadicHodge PadicHodge.Z TameTaylorWilesSystems TameTaylorWilesSystems.AinfFrobeniusEquations
open scoped Matrix

noncomputable section
namespace LocalGlobalTorsion.FontaineLaffailleDualNumbers₂.FontaineLaffailleFiniteAlgebras
variable {p : ℕ} [Fact p.Prime]

theorem mapRc {n : ℕ} {A B C : Type} [CommRing A] [Algebra ℤ_[p] A] [CommRing B] [Algebra ℤ_[p] B] [CommRing C]
    [Algebra ℤ_[p] C] (f : A →ₐ[ℤ_[p]] B) (g : B →ₐ[ℤ_[p]] C) (M : Matrix (Fin n) (Fin n) (AinfWithCoefficients p A)) :
    (M.map (mx f).R).map (mx g).R = M.map (mx (g.comp f)).R := Matrix.ext fun _ _ => mx_R_mx_R_eq_comp _ _ _

theorem glue (h5 : Rebase p) {h n : ℕ} {B K D : Type} [CommRing B] [Algebra ℤ_[p] B] [Nontrivial B] [Field K]
    [Algebra ℤ_[p] K] [CommRing D] [Algebra ℤ_[p] D] (hp : 4 * h + 7 ≤ p) (fin : Finite K) (hD : IsFiniteLocalPadicAlgebra p D)
    (r : B →ₐ[ℤ_[p]] K) (f : D →ₐ[ℤ_[p]] B) (g : D →ₐ[ℤ_[p]] DualNumber K)
    (comm : ∀ d, TrivSqZeroExt.fst (g d) = r (f d)) (fsur : Function.Surjective f)
    (inj : ∀ d d', f d = f d' → g d = g d' → d = d')
    (lift : ∀ (x : GL (Fin n) B) (y : GL (Fin n) (DualNumber K)),
      (∀ i j, r (x.val i j) = TrivSqZeroExt.fst (y.val i j)) →
      ∃ z : GL (Fin n) D, Matrix.GeneralLinearGroup.map f.toRingHom z = x ∧
        Matrix.GeneralLinearGroup.map g.toRingHom z = y)
    (ρD : Γ p → GL (Fin n) D) {X' : GL (Fin n) B} {μ : Fin n → ℕ} {Y' : Matrix (Fin n) (Fin n) (AinfWithCoefficients p B)}
    (F : IsFontaineLaffaille (p := p) h X' μ (BreuilKisin.psh f.toRingHom ρD) Y')
    (HV : IsFontaineLaffailleRep h (BreuilKisin.psh g.toRingHom ρD)) : IsFontaineLaffailleRep h ρD := by
  have : Finite (DualNumber K) := inferInstanceAs (Finite (K × K))
  have : Module.Finite ℤ_[p] (DualNumber K) := Module.Finite.of_finite
  have : Module.Finite ℤ_[p] K := Module.Finite.of_finite
  have hh : h + 2 ≤ p := by omega
  let φ : DualNumber K →ₐ[ℤ_[p]] K := TrivSqZeroExt.fstHom ℤ_[p] K K
  have cm : φ.comp g = r.comp f := AlgHom.ext comm
  have F0 := IsFontaineLaffaille.map r F
  have e1 : BreuilKisin.psh φ.toRingHom (BreuilKisin.psh g.toRingHom ρD) = BreuilKisin.psh r.toRingHom (BreuilKisin.psh f.toRingHom ρD) :=
    funext fun a => Units.ext (Matrix.ext fun i j => comm _)
  rw [← e1] at F0
  obtain ⟨Xe, Ye, Fe, eX, eY⟩ := h5 h n _ K φ (BreuilKisin.psh g.toRingHom ρD) _ μ _ ⟨inferInstance, inferInstance⟩ fin hp
    (fun k => ⟨TrivSqZeroExt.inl k, rfl⟩) HV F0
  obtain ⟨XD, hX1, hX2⟩ := lift X' Xe fun i j => (congrArg (fun z => z.val i j) eX).symm
  have F' : IsFontaineLaffaille (p := p) h (Matrix.GeneralLinearGroup.map f.toRingHom XD) μ (BreuilKisin.psh f.toRingHom ρD) Y' := by
    rw [hX1]; exact F
  obtain ⟨ρ1, Y1, F1, e2, e3⟩ := (((TameTaylorWilesSystems.fLex p) n h D XD μ hD hh F.le).2.2 B f).2 fsur inferInstance _ Y' F'
  have F2 := IsFontaineLaffaille.map g F1
  rw [hX2] at F2
  obtain ⟨c, hc1, hc2⟩ := IsFontaineLaffaille.uq hh F2 Fe
  have y1 : (Y1.map (mx g).R).map (mx φ).R = Y'.map (mx r).R := by
    rw [mapRc, cm, ← mapRc, e3]
  have y2 : (c.val.map φ.toRingHom).map (aR p K) * Y'.map (mx r).R = Y'.map (mx r).R := by
    have := congrArg (fun M => M.map (mx φ).R) hc1
    beta_reduce at this
    rw [eY, Matrix.map_mul, y1] at this
    have a1 : (c.val.map (aR p (DualNumber K))).map (mx φ).R = (c.val.map φ.toRingHom).map (aR p K) :=
      Matrix.ext fun _ _ => Mor.morphism_map_coeff (mx φ) _
    rw [← a1]
    exact this.symm
  obtain ⟨Q, hQ⟩ := F0.inv
  have c1 : c.val.map φ.toRingHom = 1 := FontaineLaffailleLifts.eq_one_of (FB.p_zero (p := p)) hQ y2
  obtain ⟨cD, hc3, hc4⟩ := lift 1 c fun i j => by
    have := congrFun (congrFun c1 i) j
    rw [Units.val_one, Matrix.one_apply]
    rw [Matrix.one_apply] at this
    refine Eq.trans ?_ this.symm
    split_ifs <;> simp
  have hinj : ∀ x y : GL (Fin n) D, Matrix.GeneralLinearGroup.map f.toRingHom x =
      Matrix.GeneralLinearGroup.map f.toRingHom y → Matrix.GeneralLinearGroup.map g.toRingHom x =
      Matrix.GeneralLinearGroup.map g.toRingHom y → x = y := fun x y a b =>
    Units.ext (Matrix.ext fun i j => inj _ _ (congrArg (fun z => z.val i j) a) (congrArg (fun z => z.val i j) b))
  have e4 : (fun a => cD * ρ1 a * cD⁻¹) = ρD := funext fun a => by
    refine hinj _ _ ?_ ?_
    · rw [map_mul, map_mul, map_inv, hc3, one_mul, inv_one, mul_one]
      exact congrFun e2 a
    · rw [map_mul, map_mul, map_inv, hc4]
      exact (hc2 a).symm
  have F3 := IsFontaineLaffaille.conj F1 cD
  rw [e4] at F3
  exact ⟨_, _, _, F3⟩
end LocalGlobalTorsion.FontaineLaffailleDualNumbers₂.FontaineLaffailleFiniteAlgebras
end
end
section

open PadicHodge PadicHodge.Z TameTaylorWilesSystems TameTaylorWilesSystems.AinfFrobeniusEquations
open scoped Matrix

noncomputable section
namespace LocalGlobalTorsion.FontaineLaffailleDualNumbers₂.FontaineLaffailleFiniteAlgebras
variable {p : ℕ} [Fact p.Prime] {E : PadicCoeffField p} {B K : Type} [CommRing B] [Algebra ℤ_[p] B] [Algebra (OE E) B]
  [IsScalarTower ℤ_[p] (OE E) B] [Field K] [Algebra ℤ_[p] K] [Algebra (OE E) K] [IsScalarTower ℤ_[p] (OE E) K]

def DD (r : B →ₐ[OE E] K) : Subalgebra (OE E) (B × DualNumber K) :=
  AlgHom.equalizer (r.comp (AlgHom.fst _ _ _)) ((TrivSqZeroExt.fstHom (OE E) K K).comp (AlgHom.snd _ _ _))

theorem mem_dualFibreProduct (r : B →ₐ[OE E] K) {d : B × DualNumber K} : d ∈ DD r ↔ r d.1 = TrivSqZeroExt.fst d.2 := Iff.rfl

def dF (r : B →ₐ[OE E] K) : DD r →ₐ[OE E] B := (AlgHom.fst _ _ _).comp (DD r).val
def dG (r : B →ₐ[OE E] K) : DD r →ₐ[OE E] DualNumber K := (AlgHom.snd _ _ _).comp (DD r).val
def dP (r : B →ₐ[OE E] K) (ι : K →+ B) (h1 : ∀ a k, ι (r a * k) = a * ι k) (h2 : ∀ k l, ι k * ι l = 0) :
    DD r →ₐ[OE E] B where
  toFun d := d.1.1 + ι (TrivSqZeroExt.snd d.1.2)
  map_one' := by
    show (1 : B) + ι (TrivSqZeroExt.snd (1 : DualNumber K)) = 1
    simp
  map_zero' := by
    show (0 : B) + ι (TrivSqZeroExt.snd (0 : DualNumber K)) = 0
    simp
  map_add' x y := by
    show x.1.1 + y.1.1 + ι (TrivSqZeroExt.snd (x.1.2 + y.1.2)) = _
    rw [TrivSqZeroExt.snd_add, map_add]
    ring
  map_mul' x y := by
    show x.1.1 * y.1.1 + ι (TrivSqZeroExt.snd (x.1.2 * y.1.2)) = _
    have hx : r x.1.1 = TrivSqZeroExt.fst x.1.2 := x.2
    have hy : r y.1.1 = TrivSqZeroExt.fst y.1.2 := y.2
    rw [TrivSqZeroExt.snd_mul, smul_eq_mul, op_smul_eq_mul, ← hx, ← hy, map_add, h1,
      mul_comm (TrivSqZeroExt.snd x.1.2), h1]
    linear_combination -h2 (TrivSqZeroExt.snd x.1.2) (TrivSqZeroExt.snd y.1.2)
  commutes' o := by
    show algebraMap _ B o + ι (TrivSqZeroExt.snd (algebraMap _ (DualNumber K) o)) = _
    simp [TrivSqZeroExt.algebraMap_eq_inl']

theorem dP_apply (r : B →ₐ[OE E] K) (ι : K →+ B) (h1 h2) (d : DD r) :
    dP r ι h1 h2 d = d.1.1 + ι (TrivSqZeroExt.snd d.1.2) := rfl

theorem dualFibreProductFst_apply (r : B →ₐ[OE E] K) (d : DD r) : dF r d = d.1.1 := rfl
theorem dualFibreProductSnd_apply (r : B →ₐ[OE E] K) (d : DD r) : dG r d = d.1.2 := rfl

instance localF (r : B →ₐ[OE E] K) : IsLocalHom (dF r).toRingHom := ⟨fun d hd => by
  obtain ⟨b, hb⟩ := hd.exists_right_inv
  have e : d.1.1 * b = 1 := hb
  have hx : r d.1.1 = TrivSqZeroExt.fst d.1.2 := d.2
  have u : IsUnit d.1.2 := TrivSqZeroExt.isUnit_iff_isUnit_fst.2
    (by rw [← hx]; exact IsUnit.of_mul_eq_one (r b) (by rw [← map_mul, e, map_one]))
  obtain ⟨v, hv⟩ := u.exists_right_inv
  have f1 : TrivSqZeroExt.fst d.1.2 * TrivSqZeroExt.fst v = 1 := by
    rw [← TrivSqZeroExt.fst_mul, hv, TrivSqZeroExt.fst_one]
  have f2 : r d.1.1 * r b = 1 := by rw [← map_mul, e, map_one]
  have f3 : r d.1.1 ≠ 0 := fun h0 => by simp [h0] at f2
  have m : (b, v) ∈ DD r := by
    show r b = TrivSqZeroExt.fst v
    rw [← hx] at f1
    exact mul_left_cancel₀ f3 (f2.trans f1.symm)
  exact IsUnit.of_mul_eq_one (⟨_, m⟩ : DD r) (Subtype.ext (Prod.ext e hv))⟩

theorem isLocalRing_dualFibreProduct (hB : IsLocalRing B) (r : B →ₐ[OE E] K) : IsLocalRing (DD r) :=
  RingHom.domain_isLocalRing (dF r).toRingHom

theorem gl_of {D A : Type} [CommRing D] [CommRing A] {n : ℕ} (f : D →+* A) [IsLocalHom f]
    (M : Matrix (Fin n) (Fin n) D) (x : GL (Fin n) A) (e : M.map f = x.val) : ∃ z : GL (Fin n) D, z.val = M := by
  have : IsUnit M := by
    rw [Matrix.isUnit_iff_isUnit_det]
    refine isUnit_of_map_unit f _ ?_
    rw [RingHom.map_det, RingHom.mapMatrix_apply, e, ← Matrix.isUnit_iff_isUnit_det]
    exact x.isUnit
  exact ⟨this.unit, rfl⟩

theorem exists_generalLinear_dualFibreProduct_lift (r : B →ₐ[OE E] K) {n : ℕ} (x : GL (Fin n) B) (y : GL (Fin n) (DualNumber K))
    (e : ∀ i j, r (x.val i j) = TrivSqZeroExt.fst (y.val i j)) : ∃ z : GL (Fin n) (DD r),
    Matrix.GeneralLinearGroup.map (R := DD r) (dF r).toRingHom z = x ∧ Matrix.GeneralLinearGroup.map (R := DD r) (dG r).toRingHom z = y := by
  obtain ⟨z, hz⟩ := gl_of (dF r).toRingHom (Matrix.of fun i j => (⟨(x.val i j, y.val i j), e i j⟩ : DD r)) x rfl
  refine ⟨z, Units.ext (Matrix.ext fun i j => ?_), Units.ext (Matrix.ext fun i j => ?_)⟩
  · show dF r (z.val i j) = x.val i j
    rw [hz]
    rfl
  · show dG r (z.val i j) = y.val i j
    rw [hz]
    rfl
end LocalGlobalTorsion.FontaineLaffailleDualNumbers₂.FontaineLaffailleFiniteAlgebras
end
end
section

open PadicHodge PadicHodge.Z TameTaylorWilesSystems TameTaylorWilesSystems.AinfFrobeniusEquations
open scoped Matrix

noncomputable section
namespace LocalGlobalTorsion.FontaineLaffailleDualNumbers₂.FontaineLaffailleFiniteAlgebras
variable {p : ℕ} [Fact p.Prime] {E : PadicCoeffField p} {B K : Type} [CommRing B] [Algebra ℤ_[p] B] [Algebra (OE E) B]
  [IsScalarTower ℤ_[p] (OE E) B] [Field K] [Algebra ℤ_[p] K] [Algebra (OE E) K] [IsScalarTower ℤ_[p] (OE E) K]

theorem compLeft_mulVec_eq_map_mulVec {D C : Type} [CommRing D] [Algebra (OE E) D] [CommRing C] [Algebra (OE E) C] {n : ℕ}
    (φ : D →ₐ[OE E] C) (M : Matrix (Fin n) (Fin n) D) (v : Fin n → D) :
    φ.toLinearMap.compLeft (Fin n) (M *ᵥ v) = M.map φ.toRingHom *ᵥ φ.toLinearMap.compLeft (Fin n) v :=
  funext fun i => RingHom.map_mulVec φ.toRingHom M v i

set_option maxHeartbeats 1000000 in
theorem assemble (h1 : SubquotientClosure p) (h2 : FiniteSubquotientIsQuotient p) (h3 : FontaineLaffailleFiniteFieldQuotient p) (h4 : FontaineLaffailleDualNumbers p) (h5 : Rebase p) {h n : ℕ}
    (fd : FiniteDimensional ℚ_[p] E) (hp : 4 * h + 7 ≤ p) (hB : IsFiniteLocalResidueAlgebra E B) (r : B →ₐ[OE E] K)
    (rs : Function.Surjective r) (ι : K →+ B) (i1 : ∀ a k, ι (r a * k) = a * ι k) (i2 : ∀ k l, ι k * ι l = 0)
    (i3 : Function.Injective ι) {ρ ρ' : Γ p → GL (Fin n) B}
    (dif : ∀ g i j, ∃ k, ι k = (ρ g).val i j - (ρ' g).val i j) {X' : GL (Fin n) B} {μ : Fin n → ℕ}
    {Y' : Matrix (Fin n) (Fin n) (AinfWithCoefficients p B)} (F : IsFontaineLaffaille (p := p) h X' μ ρ' Y')
    (H : IsFontaineLaffailleSubquotient h E (Fin n → B) (colAct ρ)) (H' : IsFontaineLaffailleSubquotient h E (Fin n → B) (colAct ρ')) : IsFontaineLaffailleRep h ρ := by
  obtain ⟨finB, locB, -⟩ := hB
  have finK : Finite K := Finite.of_surjective r rs
  have finE : Finite (DualNumber K) := inferInstanceAs (Finite (K × K))
  have locD := isLocalRing_dualFibreProduct locB r
  have finD : Finite (DD r) := inferInstance
  let crD : CommRing (DD r) := inferInstance
  let ψ := dP r ι i1 i2
  choose k hk using dif
  have ex : ∀ g, ∃ z : GL (Fin n) (DD r), Matrix.GeneralLinearGroup.map (dF r).toRingHom z = ρ' g ∧
      Matrix.GeneralLinearGroup.map ψ.toRingHom z = ρ g := fun g => by
    obtain ⟨z, hz⟩ := gl_of (dF r).toRingHom (Matrix.of fun i j => (⟨((ρ' g).val i j,
      TrivSqZeroExt.inl (r ((ρ' g).val i j)) + TrivSqZeroExt.inr (k g i j)), by simp [mem_dualFibreProduct]⟩ : DD r)) (ρ' g) rfl
    refine ⟨z, Units.ext (Matrix.ext fun i j => ?_), Units.ext (Matrix.ext fun i j => ?_)⟩
    · show dF r (z.val i j) = _
      rw [hz]
      rfl
    · show ψ (z.val i j) = _
      rw [hz, dP_apply]
      simp [hk]
  choose ρD e1 e2 using ex
  let a : Bool → Γ p → (Fin n → B) → Fin n → B := fun i => colAct (cond i ρ' ρ)
  have Hpi := (h1 h E).2.2 Bool (fun _ => Fin n → B) a (by rintro (_ | _); exacts [H, H'])
  let L : (Fin n → DD r) →ₗ[OE E] (Bool → Fin n → B) :=
    LinearMap.pi fun i => (cond i (dF r) ψ).toLinearMap.compLeft (Fin n)
  have Lc : ∀ g v, L ((ρD g).val *ᵥ v) = fun i => a i g (L v i) := fun g v => by
    funext i
    cases i
    · show ψ.toLinearMap.compLeft _ _ = (ρ g).val *ᵥ _
      rw [compLeft_mulVec_eq_map_mulVec, ← e2 g]
      rfl
    · show (dF r).toLinearMap.compLeft _ _ = (ρ' g).val *ᵥ _
      rw [compLeft_mulVec_eq_map_mulVec, ← e1 g]
      rfl
  have Linj : Function.Injective L := fun v w e => funext fun j => by
    have a1 : (v j).1.1 = (w j).1.1 := congrFun (congrFun e true) j
    have a2 : (v j).1.1 + ι (TrivSqZeroExt.snd (v j).1.2) = (w j).1.1 + ι (TrivSqZeroExt.snd (w j).1.2) :=
      congrFun (congrFun e false) j
    rw [a1] at a2
    have a3 := i3 (add_left_cancel a2)
    have a4 : TrivSqZeroExt.fst (v j).1.2 = TrivSqZeroExt.fst (w j).1.2 := by
      rw [← (mem_dualFibreProduct r).1 (v j).2, ← (mem_dualFibreProduct r).1 (w j).2, a1]
    exact Subtype.ext (Prod.ext a1 (TrivSqZeroExt.ext a4 a3))
  have HD : IsFontaineLaffailleSubquotient h E (Fin n → DD r) (colAct ρD) := ((h1 h E).2.1 _ _ _ _ L Lc).1 Linj Hpi
  have Gs : Function.Surjective ((dG r).toLinearMap.compLeft (Fin n)) := fun w => by
    choose b hb using fun j => rs (TrivSqZeroExt.fst (w j))
    exact ⟨fun j => ⟨(b j, w j), hb j⟩, rfl⟩
  have HV : IsFontaineLaffailleSubquotient h E (Fin n → DualNumber K) (colAct (BreuilKisin.psh (dG r).toRingHom ρD)) :=
    ((h1 h E).2.1 _ _ _ (colAct ρD) ((dG r).toLinearMap.compLeft (Fin n)) (fun g v => compLeft_mulVec_eq_map_mulVec _ _ _)).2 Gs HD
  have HF := isFontaineLaffailleRep_dualNumber_of_subquotient h1 h2 h3 h4 _ fd hp finK HV
  have F' : IsFontaineLaffaille (p := p) h X' μ (BreuilKisin.psh ((dF r).restrictScalars ℤ_[p]).toRingHom ρD) Y' := by
    have : BreuilKisin.psh ((dF r).restrictScalars ℤ_[p]).toRingHom ρD = ρ' := funext e1
    rw [this]
    exact F
  obtain ⟨X, ν, Y, G⟩ := glue h5 hp finK ⟨Module.Finite.of_finite, locD⟩ (r.restrictScalars ℤ_[p])
    ((dF r).restrictScalars ℤ_[p]) ((dG r).restrictScalars ℤ_[p]) (fun d => d.2.symm)
    (fun b => ⟨⟨(b, TrivSqZeroExt.inl (r b)), by simp [mem_dualFibreProduct]⟩, rfl⟩)
    (fun d d' a b => Subtype.ext (Prod.ext a b)) (fun x y e => exists_generalLinear_dualFibreProduct_lift r x y e) ρD F' HF
  have G' := IsFontaineLaffaille.map (ψ.restrictScalars ℤ_[p]) G
  have e3 : BreuilKisin.psh (ψ.restrictScalars ℤ_[p]).toRingHom ρD = ρ := funext e2
  rw [e3] at G'
  exact ⟨_, _, _, G'⟩

theorem step (h1 : SubquotientClosure p) (h2 : FiniteSubquotientIsQuotient p) (h3 : FontaineLaffailleFiniteFieldQuotient p) (h4 : FontaineLaffailleDualNumbers p) (h5 : Rebase p) (h6 : FiniteFontaineLaffailleIsSubquotient p) {h n : ℕ}
    (fd : FiniteDimensional ℚ_[p] E) (hp : 4 * h + 7 ≤ p) (hB : IsFiniteLocalResidueAlgebra E B) (r : B →ₐ[OE E] K)
    (rs : Function.Surjective r) (rk : ∀ x, r x = 0 ↔ ¬ IsUnit x) (t : B) (t0 : t ≠ 0) (tm : ¬ IsUnit t)
    (ann : ∀ u, ¬ IsUnit u → u * t = 0) (ρ : Γ p → GL (Fin n) B)
    (IH : IsFontaineLaffailleRep h (BreuilKisin.psh (Ideal.Quotient.mkₐ ℤ_[p] (Ideal.span {t})).toRingHom ρ))
    (H : IsFontaineLaffailleSubquotient h E (Fin n → B) (colAct ρ)) : IsFontaineLaffailleRep h ρ := by
  have loc := hB.2.1
  have fin := hB.1
  have hh : h + 2 ≤ p := by omega
  obtain ⟨X₀, μ, Y₀, F₀⟩ := IH
  have nt : Nontrivial (B ⧸ Ideal.span {t}) :=
    Ideal.Quotient.nontrivial_iff.2 fun e => tm (Ideal.span_singleton_eq_top.1 e)
  let q := Ideal.Quotient.mkₐ ℤ_[p] (Ideal.span {t})
  have qs : Function.Surjective q := Ideal.Quotient.mkₐ_surjective _ _
  obtain ⟨X', eX⟩ := lift_GL q.toRingHom qs X₀
  have hL : IsFiniteLocalPadicAlgebra p B := ⟨Module.Finite.of_finite, loc⟩
  have F₀' : IsFontaineLaffaille (p := p) h (Matrix.GeneralLinearGroup.map q.toRingHom X') μ (BreuilKisin.psh q.toRingHom ρ) Y₀ := by
    rw [eX]
    exact F₀
  obtain ⟨ρ', Y', F, e2, -⟩ := (((TameTaylorWilesSystems.fLex p) n h B X' μ hL hh F₀.le).2.2 _ q).2 qs nt _ Y₀ F₀'
  have H' := h6 h n E B ρ' fd hh hB ⟨_, _, _, F⟩
  have key : ∀ x y, r x = r y → x * t = y * t := fun x y e => by
    have := ann (x - y) ((rk _).1 (by rw [map_sub, e, sub_self]))
    rwa [sub_mul, sub_eq_zero] at this
  let s := Function.surjInv rs
  have hs : ∀ k, r (s k) = k := Function.surjInv_eq rs
  let ι : K →+ B :=
    { toFun := fun k => s k * t
      map_zero' := (key _ 0 (by rw [hs, map_zero])).trans (zero_mul _)
      map_add' := fun k l => (key _ (s k + s l) (by rw [hs, map_add, hs, hs])).trans (add_mul _ _ _) }
  have ιv : ∀ k, ι k = s k * t := fun _ => rfl
  have ιr : ∀ a, ι (r a) = a * t := fun a => key _ _ (hs _)
  have tt : t * t = 0 := ann t tm
  refine assemble h1 h2 h3 h4 h5 fd hp hB r rs ι (fun a k => ?_) (fun k l => ?_) (fun k l e => ?_)
    (fun g i j => ?_) F H H'
  · rw [ιv, ιv, key _ (a * s k) (by rw [hs, map_mul, hs]), mul_assoc]
  · rw [ιv, ιv]
    linear_combination s k * s l * tt
  · have : (s k - s l) * t = 0 := by rw [sub_mul]; exact sub_eq_zero.2 e
    have v : r (s k - s l) = 0 := by
      refine (rk _).2 fun u => t0 ?_
      exact (u.mul_right_eq_zero).1 this
    rw [map_sub, hs, hs] at v
    exact sub_eq_zero.1 v
  · have a := congrArg (fun z => z.val i j) (congrFun e2 g)
    have b : (ρ g).val i j - (ρ' g).val i j ∈ Ideal.span {t} := by
      refine Ideal.Quotient.eq.1 (a.symm)
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 b
    exact ⟨r c, by rw [ιr, hc]⟩
end LocalGlobalTorsion.FontaineLaffailleDualNumbers₂.FontaineLaffailleFiniteAlgebras
end
end
section

open PadicHodge PadicHodge.Z TameTaylorWilesSystems TameTaylorWilesSystems.AinfFrobeniusEquations IsLocalRing
open scoped Matrix

noncomputable section
namespace LocalGlobalTorsion.FontaineLaffailleDualNumbers₂.FontaineLaffailleFiniteAlgebras
variable {p : ℕ} [Fact p.Prime] {E : PadicCoeffField p}

theorem socle {B : Type} [CommRing B] [Finite B] [IsLocalRing B] (hm : maximalIdeal B ≠ ⊥) :
    ∃ t : B, t ≠ 0 ∧ ¬ IsUnit t ∧ ∀ u, ¬ IsUnit u → u * t = 0 := by
  have nil : IsNilpotent (maximalIdeal B) := by
    have := IsArtinianRing.isNilpotent_jacobson_bot (R := B)
    rwa [IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top] at this
  classical
  have hk : (maximalIdeal B) ^ Nat.find nil = 0 := Nat.find_spec nil
  have k0 : Nat.find nil ≠ 0 := fun e => by
    rw [e, pow_zero] at hk
    exact (Ideal.one_eq_top (R := B) ▸ top_ne_bot) hk
  obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero k0
  have j1 : (maximalIdeal B) ^ j ≠ 0 := Nat.find_min nil (by omega)
  have j0 : j ≠ 0 := fun e => by
    rw [hj, e] at hk
    exact hm (by simpa using hk)
  obtain ⟨t, ht, t0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot j1
  have tm : t ∈ maximalIdeal B := Ideal.pow_le_self j0 ht
  refine ⟨t, t0, (mem_maximalIdeal _).1 tm, fun u hu => ?_⟩
  have : u * t ∈ (maximalIdeal B) ^ (j + 1) := by
    rw [pow_succ']
    exact Ideal.mul_mem_mul ((mem_maximalIdeal _).2 hu) ht
  rw [← Nat.succ_eq_add_one, ← hj, hk] at this
  exact this

theorem isFiniteLocalResidueAlgebra_quotient {B : Type} [CommRing B] [Algebra (OE E) B] (hB : IsFiniteLocalResidueAlgebra E B) (I : Ideal B) (hI : I ≠ ⊤) :
    IsFiniteLocalResidueAlgebra E (B ⧸ I) := by
  have fin := hB.1
  have loc := hB.2.1
  have nt : Nontrivial (B ⧸ I) := Ideal.Quotient.nontrivial_iff.2 hI
  have s := Ideal.Quotient.mk_surjective (I := I)
  have := IsLocalHom.of_surjective (Ideal.Quotient.mk I) s
  refine ⟨Finite.of_surjective _ s, IsLocalRing.of_surjective' (Ideal.Quotient.mk I) s, fun b => ?_⟩
  obtain ⟨b, rfl⟩ := s b
  obtain ⟨o, ho⟩ := hB.2.2 b
  exact ⟨o, fun u => ho (isUnit_of_map_unit (Ideal.Quotient.mk I) _ (by rw [map_sub]; exact u))⟩

theorem main (h1 : SubquotientClosure p) (h2 : FiniteSubquotientIsQuotient p) (h3 : FontaineLaffailleFiniteFieldQuotient p) (h4 : FontaineLaffailleDualNumbers p) (h5 : Rebase p) (h6 : FiniteFontaineLaffailleIsSubquotient p) {h n : ℕ}
    (fd : FiniteDimensional ℚ_[p] E) (hp : 4 * h + 7 ≤ p) : ∀ (N : ℕ) (B : Type) [CommRing B] [Algebra ℤ_[p] B]
    [Algebra (OE E) B] [IsScalarTower ℤ_[p] (OE E) B] (ρ : Γ p → GL (Fin n) B), Nat.card B = N → IsFiniteLocalResidueAlgebra E B →
    IsFontaineLaffailleSubquotient h E (Fin n → B) (colAct ρ) → IsFontaineLaffailleRep h ρ := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro B _ _ _ _ ρ hc hB H
  have fin := hB.1
  have loc := hB.2.1
  by_cases hm : maximalIdeal B = ⊥
  · have hF : IsField B := (IsLocalRing.isField_iff_maximalIdeal_eq).2 hm
    letI := hF.toField
    exact fieldQ h2 h3 ρ fd hp fin H
  · obtain ⟨t, t0, tm, ann⟩ := socle hm
    have hI : Ideal.span {t} ≠ ⊤ := fun e => tm (Ideal.span_singleton_eq_top.1 e)
    refine step h1 h2 h3 h4 h5 h6 fd hp hB (IsScalarTower.toAlgHom (OE E) B (ResidueField B))
      (residue_surjective) (fun x => ?_) t t0 tm ann ρ ?_ H
    · show residue B x = 0 ↔ _
      rw [residue_eq_zero_iff, mem_maximalIdeal]
      rfl
    · have s := Ideal.Quotient.mk_surjective (I := Ideal.span {t})
      refine ih _ ?_ (B ⧸ Ideal.span {t}) _ rfl (isFiniteLocalResidueAlgebra_quotient hB _ hI) ?_
      · by_contra hl
        have bj := Function.Surjective.bijective_of_nat_card_le s (by omega)
        exact t0 (bj.1 (by
          rw [map_zero]
          exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self t)))
      · refine ((h1 h E).2.1 _ _ _ _ ((Ideal.Quotient.mkₐ (OE E) (Ideal.span {t})).toLinearMap.compLeft (Fin n))
          (fun g v => funext fun i => RingHom.map_mulVec (Ideal.Quotient.mk (Ideal.span {t})) (ρ g).val v i)).2
          (fun w => ?_) H
        choose b hb using fun j => s (w j)
        exact ⟨b, funext hb⟩
end LocalGlobalTorsion.FontaineLaffailleDualNumbers₂.FontaineLaffailleFiniteAlgebras

namespace LocalGlobalTorsion.FontaineLaffailleDualNumbers₂
theorem subquotientIsFontaineLaffaille_of_quoK_of_rebase (p : ℕ) [Fact p.Prime] (h1 : SubquotientClosure p) (h2 : FiniteSubquotientIsQuotient p) (h3 : FontaineLaffailleFiniteFieldQuotient p) (h4 : FontaineLaffailleDualNumbers p) (h5 : Rebase p)
    (h6 : FiniteFontaineLaffailleIsSubquotient p) : SubquotientIsFontaineLaffaille p := fun _ _ _ B _ _ _ _ ρ fd hp hB H =>
  FontaineLaffailleFiniteAlgebras.main h1 h2 h3 h4 h5 h6 fd hp _ B ρ rfl hB H
end LocalGlobalTorsion.FontaineLaffailleDualNumbers₂
end

end
