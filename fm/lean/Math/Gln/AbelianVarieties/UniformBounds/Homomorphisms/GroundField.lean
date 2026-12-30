import Gln.AbelianVarieties.UniformBounds.VarietiesToLattices
import Gln.AbelianVarieties.UniformBounds.Homomorphisms.AlgebraicPoints

set_option autoImplicit false
noncomputable section
namespace AbelianUniformBounds.P.HomOverGroundField
open AbelianTheorem CategoryTheory AlgebraicGeometry MonObj Module Matrix Multiplicative
open ThetaBound (PeriodFrame Rank IsAlgebraicMap)

section
variable {α β κ : Type}

theorem reduceMod_matrix_mul [Fintype β] (n : ℕ+) (x : Matrix α β ProfiniteIntegerRing) (y : Matrix β κ ProfiniteIntegerRing) : rd n (x * y) = rd n x * rd n y :=
  Matrix.map_mul (f := (Pi.evalRingHom (fun N : ℕ+ => ZMod N) n).comp ProfiniteIntegerRing.subtype)

theorem reduceMod_intCastMatrix (n : ℕ+) (a : Matrix α β ℤ) : rd n (zc ProfiniteIntegerRing a) = zc (ZMod n) a := by
  ext i j
  exact map_intCast ((Pi.evalRingHom (fun N : ℕ+ => ZMod N) n).comp ProfiniteIntegerRing.subtype) _

theorem eq_of_reduceMod_mulVec_eq [Fintype β] [DecidableEq β] {x y : Matrix α β ProfiniteIntegerRing} (h : ∀ n p, rd n x *ᵥ p = rd n y *ᵥ p) : x = y := by
  ext i j n
  exact congrFun (congrFun (Matrix.ext_iff_mulVec.2 (h n)) i) j

theorem cast_mulVec (R : Type) [Ring R] [Fintype β] (a : Matrix α β ℤ) (m : β → ℤ) :
    (zc R a *ᵥ fun i => (m i : R)) = fun i => ((a *ᵥ m) i : R) := by
  funext i
  simp [mulVec, dotProduct]

theorem smul_eq [Fintype α] [Fintype β] [DecidableEq β] {a : Matrix α β ℤ} {a' : Matrix β α ℤ} {δ : ℕ} (h : a' * a = δ • 1)
    {x : β → ℝ} {m : α → ℤ} (k : zc ℝ a *ᵥ x = fun i => (m i : ℝ)) : δ • x = fun i => ((a' *ᵥ m) i : ℝ) := by
  have o : zc ℝ (δ • (1 : Matrix β β ℤ)) = δ • (1 : Matrix β β ℝ) :=
    (map_nsmul (Int.castRingHom ℝ).mapMatrix δ 1).trans (congrArg (δ • ·) (map_one (Int.castRingHom ℝ).mapMatrix))
  rw [← cast_mulVec, ← k, mulVec_mulVec, ← intCastMatrix_mul₃, h, o, smul_mulVec, one_mulVec]

theorem cast_div [Fintype β] (a : Matrix α β ℤ) (m : β → ℤ) (n : ℕ+) :
    (fun i => (((zc ℝ a *ᵥ fun i => (((m i / n : ℚ)) : ℝ)) i : ℝ) : ℂ)) = fun i => ((((a *ᵥ m) i / n : ℚ)) : ℂ) := by
  funext i
  simp [mulVec, dotProduct, Finset.sum_div, mul_div_assoc]

end

variable {K : Ground} {A B : AbelianVariety K} {g g' : ℕ} {e : Algebraic →+* ℂ}

def ad (P : Geo A) : AbelianVarietyPoints.Geo (av A) := Additive.ofMul P

def onPts (f : A.toGrp ⟶ B.toGrp) : AbelianVarietyPoints.Geo (av A) →+ AbelianVarietyPoints.Geo (av B) :=
  AddMonoidHom.mk' (fun P => ad (A := B) (P.hom ≫ f.hom.hom)) fun P Q => mul_hom f P.hom Q.hom

theorem alg_onPts (f : A.toGrp ⟶ B.toGrp) : IsAlgebraicMap (onPts f) :=
  ⟨Limits.pullback.fst _ _ ≫ f.hom.hom.left, ((Category.assoc _ _ _).trans
    (congrArg (_ ≫ ·) (CategoryTheory.Over.w f.hom.hom))).trans Limits.pullback.condition, fun P s h _ => by
      rw [← Category.assoc, h]
      rfl⟩

theorem onPts_smul (f : A.toGrp ⟶ B.toGrp) (s : AbelianVarietyPoints.Gal K) (P : AbelianVarietyPoints.Geo (av A)) :
    onPts f (s • P) = s • onPts f P :=
  Category.assoc (AbelianVarietyPoints.specHom _ (AbelianVarietyPoints.fix_comp s)) P.hom f.hom.hom

theorem inj : Function.Injective (AbelianVarietyPoints.AdditivePoints₂.map (av A) e rfl : AbelianVarietyPoints.Geo (av A) →+ _) :=
  ThetaGeometricPoints.ptMap_injective (ThetaUniformization.UniformizationLemmas.cv (av A)) e rfl

variable {Φ : Fr A g} {Φ' : Fr B g'} {F : PeriodFrame (av A) e g} {F' : PeriodFrame (av B) e g'}
  {φ ψ : AbelianVarietyPoints.Geo (av A) →+ AbelianVarietyPoints.Geo (av B)} {a : Matrix (Rank g') (Rank g) ℤ}

variable (Φ Φ' φ a) in
def IsTorsionMatrixOf : Prop := ∀ n p, φ (ad (Φ.t n (ofAdd p))) = ad (Φ'.t n (ofAdd (zc (ZMod n) a *ᵥ p)))

theorem isTorsionMatrixOf_of_frames (h : IsRationalRepresentationMatrix F F' φ a)
    (t : ∀ (n : ℕ+) (m : Rank g → ℤ), Φ.t n (ofAdd fun i => (m i : ZMod n)) = (F.torsion fun i => m i / n).hom)
    (t' : ∀ (n : ℕ+) (m : Rank g' → ℤ), Φ'.t n (ofAdd fun i => (m i : ZMod n)) = (F'.torsion fun i => m i / n).hom) :
    IsTorsionMatrixOf Φ Φ' φ a := fun n p => by
  choose m hm using fun i => ZMod.intCast_surjective (p i)
  obtain rfl : (fun i => (m i : ZMod n)) = p := funext hm
  have k : φ (F.torsion fun i => m i / n) = F'.torsion fun i => (a *ᵥ m) i / n := inj (e := e) (by
    rw [h _ (fun i => ((m i / n : ℚ) : ℝ)) ((F.map_torsion _).trans (by simp only [Complex.ofReal_ratCast])),
      F'.map_torsion, cast_div])
  exact (congrArg (fun P => φ (ad P)) (t n m)).trans (k.trans (congrArg ad ((congrArg (fun q => Φ'.t n (ofAdd q))
    (cast_mulVec (ZMod n) a m)).trans (t' n _))).symm)

theorem law (Φ : Fr A g) (s : Gal K) (n : ℕ+) (p) :
    gal s • ad (Φ.t n (ofAdd p)) = ad (Φ.t n (ofAdd (rd n (Φ.L.ρ s) *ᵥ p))) := Φ.law s n p

theorem comm_of (h : IsTorsionMatrixOf Φ Φ' φ a) (s : Gal K) (k : ∀ P, φ (gal s • P) = gal s • φ P) :
    zc ProfiniteIntegerRing a * Φ.L.ρ s = Φ'.L.ρ s * zc ProfiniteIntegerRing a := eq_of_reduceMod_mulVec_eq fun n p => by
  have := k (ad (Φ.t n (ofAdd p)))
  rw [law, h, h, law] at this
  have : zc (ZMod n) a *ᵥ rd n (Φ.L.ρ s) *ᵥ p = rd n (Φ'.L.ρ s) *ᵥ zc (ZMod n) a *ᵥ p := (Φ'.tors n).1 this
  rw [reduceMod_matrix_mul, reduceMod_matrix_mul, reduceMod_intCastMatrix, ← mulVec_mulVec, ← mulVec_mulVec, this]

theorem ext_tors (Φ : Fr A g) (h : IsAlgebraicMap φ) (k : IsAlgebraicMap ψ)
    (z : ∀ n p, φ (ad (Φ.t n (ofAdd p))) = ψ (ad (Φ.t n (ofAdd p)))) : φ = ψ :=
  ThetaBound.ext_of_isAlg h k fun P t => by
    obtain ⟨n, n₀, hn⟩ := t.exists_nsmul_eq_zero
    obtain ⟨p, hp⟩ := ((Φ.tors ⟨n, n₀⟩).2 P).2 hn
    have := z ⟨n, n₀⟩ p.toAdd
    rw [ofAdd_toAdd, hp] at this
    exact this

theorem smul_of (p : IsAlgebraicMap φ) (h : IsTorsionMatrixOf Φ Φ' φ a) (c : ∀ s, zc ProfiniteIntegerRing a * Φ.L.ρ s = Φ'.L.ρ s * zc ProfiniteIntegerRing a)
    (s : AbelianVarietyPoints.Gal K) (P : AbelianVarietyPoints.Geo (av A)) : φ (s • P) = s • φ P := by
  obtain ⟨s, rfl⟩ : ∃ s', gal s' = s := ⟨{ s.1 with commutes' := fun z => s.2 z z.2 }, rfl⟩
  have := ext_tors Φ (ThetaGeometricPoints.MorphismStabilizer.isAlg_conj p (gal s)⁻¹) p fun n q => by
    change (gal s)⁻¹ • φ ((gal s)⁻¹⁻¹ • _) = φ _
    rw [inv_inv, inv_smul_eq_iff, law, h, h, law, mulVec_mulVec, mulVec_mulVec, ← reduceMod_intCastMatrix, ← reduceMod_matrix_mul, ← reduceMod_matrix_mul, c]
  have : (gal s)⁻¹ • φ ((gal s)⁻¹⁻¹ • P) = φ P := DFunLike.congr_fun this P
  rw [← this, inv_inv, smul_inv_smul]

theorem ker_of (h : IsRationalRepresentationMatrix F F' φ a) {δ : ℕ} (i : Inj a δ) {P : AbelianVarietyPoints.Geo (av A)} (z : φ P = 0) : δ • P = 0 := by
  obtain ⟨-, a', ha⟩ := i
  obtain ⟨w, hw⟩ := F.isExp.surj (AbelianVarietyPoints.AdditivePoints₂.map (av A) e rfl P)
  obtain ⟨x, rfl⟩ := F.isPeriod.2.2 w
  have k := h P x hw.symm
  rw [z, map_zero] at k
  obtain ⟨m, hm⟩ := (F'.kernel _).1 k.symm
  have hx : zc ℝ a *ᵥ x = fun i => (m i : ℝ) := F'.isPeriod.2.1 (hm.trans (by simp only [Complex.ofReal_intCast]))
  refine inj (e := e) ?_
  rw [map_nsmul, ← hw, ← map_nsmul, map_zero]
  refine (F.kernel _).2 ⟨a' *ᵥ m, ?_⟩
  beta_reduce
  rw [← mulVec_smul]
  congr 1
  funext l
  have := congrArg Complex.ofReal (congrFun (smul_eq ha hx) l)
  simpa only [Pi.smul_apply, nsmul_eq_mul, Complex.ofReal_mul, Complex.ofReal_natCast, Complex.ofReal_intCast] using this

end AbelianUniformBounds.P.HomOverGroundField

open AbelianUniformBounds.P.HomOverGroundField CategoryTheory in
theorem AbelianUniformBounds.P.auxiliary_property_holds (_ : AbelianUniformBounds.CoherentResidueProperties) (lin : AbelianUniformBounds.ComplexLinearityOfHoms) : AbelianUniformBounds.HomOverGroundFieldDual := by
  intro K _ A B e g g' Φ Φ' ⟨F, j, _, t⟩ ⟨F', j', _, t'⟩
  have := A.proper
  have := A.integral
  have := B.proper
  have := B.integral
  obtain ⟨l₁, l₂⟩ := lin K A B e g g' F F'
  refine ⟨fun f => ?_, fun a ha => ?_, fun f f' a h h' => ?_, exists_add AbelianTheorem.Algebraic⟩
  · obtain ⟨a, c, r⟩ := l₂ _ (alg_onPts f)
    have m := isTorsionMatrixOf_of_frames r t t'
    refine ⟨a, ⟨by rw [j, j']; exact c, fun s _ => comm_of m s (onPts_smul f _)⟩, m, fun δ i P hP => ?_⟩
    exact ker_of r i (P := ad P) hP
  · obtain ⟨φ, p, r⟩ := l₁ a (by rw [← j, ← j']; exact ha.1)
    have m := isTorsionMatrixOf_of_frames r t t'
    obtain ⟨f, hf⟩ := ThetaGeometricPoints.MorphismImage.exists_mor (A := ThetaUniformization.UniformizationLemmas.cv (av A)) (B := ThetaUniformization.UniformizationLemmas.cv (av B)) (φ := φ)
      ⟨p, smul_of p m fun s => ha.2 s trivial⟩
    obtain ⟨u, hu⟩ := exists_hom AbelianTheorem.Algebraic (G := A.toGrp) (H := B.toGrp) f fun P Q =>
      (hf (ad P + ad Q : AbelianVarietyPoints.Geo (av A))).symm.trans ((congrArg AbelianVarietyPoints.AdditivePoints₂.hom (φ.map_add (ad P) (ad Q))).trans
        (congrArg₂ (fun x y : AbelianVarietyPoints.Geo (av B) => (x + y).hom) (hf (ad P)) (hf (ad Q))))
    refine ⟨u, fun n q => ?_⟩
    rw [hu]
    exact (hf (ad _)).symm.trans (m n q)
  · have := ext_tors Φ (alg_onPts f) (alg_onPts f') fun n q => (h n q).trans (h' n q).symm
    exact grp_ext (ThetaGeometricPoints.MorphismImage.hom_ext (A := ThetaUniformization.UniformizationLemmas.cv (av A)) (B := ThetaUniformization.UniformizationLemmas.cv (av B)) fun P => DFunLike.congr_fun this P)
