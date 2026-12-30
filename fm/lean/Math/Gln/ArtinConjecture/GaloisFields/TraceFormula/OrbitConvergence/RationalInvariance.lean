import Gln.ArtinConjecture.GaloisFields.TraceFormula.RelativeTraceFormula.GeometricSide
set_option autoImplicit false
open NumberField Matrix
open scoped ENNReal
noncomputable section
namespace ArtinGaloisProofs.OrbitalConvergence
open ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.SliceCentralCharacter DworkFamily.St

variable {k : Fld} [NumberField k] [IsCMField k] (g : GlobalChoices k) {N : ℕ}

theorem bar_mul (x y : RamanujanSelberg.G k N) : g.bar (x * y) = g.bar x * g.bar y := map_mul _ x y
theorem bar_inv (x : RamanujanSelberg.G k N) : g.bar x⁻¹ = (g.bar x)⁻¹ := map_inv _ x

theorem act_mul (s a b : RamanujanSelberg.G k N) : g.act s (a * b) = g.act (g.act s a) b := by
  simp only [GlobalChoices.act, bar_mul, _root_.mul_inv_rev, mul_assoc]

theorem act_one (s : RamanujanSelberg.G k N) : g.act s 1 = s := by
  simp [GlobalChoices.act, GlobalChoices.bar]

theorem bar_bar (hc : ∀ x, g.c (g.c x) = x) (x : RamanujanSelberg.G k N) : g.bar (g.bar x) = x := by
  ext i j; simp [GlobalChoices.bar, hc]

theorem act_mem_symmetricSpace_of_involutive₂ (hc : ∀ x, g.c (g.c x) = x) {s : RamanujanSelberg.G k N} (hs : g.InAdelicSymmetricSpace s) (a : RamanujanSelberg.G k N) :
    g.InAdelicSymmetricSpace (g.act s a) := by
  unfold GlobalChoices.InAdelicSymmetricSpace GlobalChoices.act at *
  rw [bar_mul, bar_mul, bar_inv, bar_bar g hc]
  calc a⁻¹ * s * g.bar a * ((g.bar a)⁻¹ * g.bar s * a) = a⁻¹ * (s * g.bar s) * a := by group
    _ = 1 := by rw [hs, mul_one, inv_mul_cancel]

theorem conj_mem_rationalGL (hconj : ArtinGalois.AutomorphicAnalyticInputs.IsConj g.c) {γ : RamanujanSelberg.G k N} (hγ : γ ∈ RationalGeneralLinear k N) : g.bar γ ∈ RationalGeneralLinear k N := by
  obtain ⟨γ0, rfl⟩ := hγ
  refine ⟨GeneralLinearGroup.map (IsCMField.complexConj k : k →+* k) γ0, ?_⟩
  ext i j; simp [GlobalChoices.bar, hconj.2]

theorem act_mem_rationalGL (hconj : ArtinGalois.AutomorphicAnalyticInputs.IsConj g.c) {s γ : RamanujanSelberg.G k N} (hs : s ∈ RationalGeneralLinear k N) (hγ : γ ∈ RationalGeneralLinear k N) :
    g.act s γ ∈ RationalGeneralLinear k N :=
  (RationalGeneralLinear k N).mul_mem ((RationalGeneralLinear k N).mul_mem ((RationalGeneralLinear k N).inv_mem hγ) hs) (conj_mem_rationalGL g hconj hγ)

theorem adelicScalar_comm_orbit (z : (RamanujanSelberg.Ad k)ˣ) (x : RamanujanSelberg.G k N) : RamanujanSelberg.blockScalarDiagonal N z * x = x * RamanujanSelberg.blockScalarDiagonal N z := by
  ext i j; simp [RamanujanSelberg.blockScalarDiagonal, Matrix.diagonal_mul, Matrix.mul_diagonal, mul_comm]

theorem act_adelicScalar_mul_eq (z : (RamanujanSelberg.Ad k)ˣ) (s y : RamanujanSelberg.G k N) : g.act (RamanujanSelberg.blockScalarDiagonal N z * s) y = RamanujanSelberg.blockScalarDiagonal N z * g.act s y := by
  simp only [GlobalChoices.act, mul_assoc]
  rw [← mul_assoc y⁻¹, ← adelicScalar_comm_orbit z y⁻¹, mul_assoc]

def CentralEquivalence (g : GlobalChoices k) (N : ℕ) (s s' : {s : RationalGeneralLinear k N // g.InAdelicSymmetricSpace s.1}) : Prop :=
  ∃ z : kˣ, s'.1.1 = RamanujanSelberg.blockScalarDiagonal N (Units.map (algebraMap k (RamanujanSelberg.Ad k)).toMonoidHom z) * s.1.1

theorem eqv_map {α : Type*} {r : α → α → Prop} (f : α → α) (hf : ∀ a b, r a b → r (f a) (f b)) {a b : α}
    (h : Relation.EqvGen r a b) : Relation.EqvGen r (f a) (f b) := by
  induction h with
  | rel x y hxy => exact .rel _ _ (hf x y hxy)
  | refl x => exact .refl _
  | symm x y _ ih => exact .symm _ _ ih
  | trans x y z _ _ ih1 ih2 => exact .trans _ _ _ ih1 ih2

theorem adelicScalar_mul_adelicScalar (w w' : (RamanujanSelberg.Ad k)ˣ) : (RamanujanSelberg.blockScalarDiagonal N w : RamanujanSelberg.G k N) * RamanujanSelberg.blockScalarDiagonal N w' = RamanujanSelberg.blockScalarDiagonal N (w * w') := by
  ext i j; simp [RamanujanSelberg.blockScalarDiagonal, Matrix.diagonal_apply]

theorem conj_adelicScalar_eq_map (w : (RamanujanSelberg.Ad k)ˣ) :
    g.bar (RamanujanSelberg.blockScalarDiagonal N w : RamanujanSelberg.G k N) = RamanujanSelberg.blockScalarDiagonal N (Units.map g.c.toRingHom.toMonoidHom w) := by
  ext i j; simp [RamanujanSelberg.blockScalarDiagonal, GlobalChoices.bar, Matrix.diagonal_apply]; split_ifs <;> simp

theorem z_norm (hconj : ArtinGalois.AutomorphicAnalyticInputs.IsConj g.c) (hN : 0 < N)
    {a b : RamanujanSelberg.G k N} (ha : g.InAdelicSymmetricSpace a) (hb : g.InAdelicSymmetricSpace b) (z : kˣ)
    (h : b = RamanujanSelberg.blockScalarDiagonal N (Units.map (algebraMap k (RamanujanSelberg.Ad k)).toMonoidHom z) * a) :
    z.val * IsCMField.complexConj k z.val = 1 := by
  unfold GlobalChoices.InAdelicSymmetricSpace at ha hb
  rw [h, bar_mul, conj_adelicScalar_eq_map, mul_assoc, ← mul_assoc a, ← adelicScalar_comm_orbit _ a, mul_assoc, ha, mul_one, adelicScalar_mul_adelicScalar] at hb
  have e := congrArg (fun M : RamanujanSelberg.G k N => M.val ⟨0, hN⟩ ⟨0, hN⟩) hb
  haveI : Nontrivial (RamanujanSelberg.Ad k) := by
    obtain ⟨w⟩ := (inferInstance : Nonempty (NumberField.InfinitePlace k))
    exact ((Pi.evalRingHom (fun v : NumberField.InfinitePlace k => v.Completion) w).comp
      (RingHom.fst (NumberField.InfiniteAdeleRing k) _)).domain_nontrivial
  simp [RamanujanSelberg.blockScalarDiagonal, hconj.2] at e
  apply (algebraMap k (RamanujanSelberg.Ad k)).injective
  simpa using e

theorem rel_val (hconj : ArtinGalois.AutomorphicAnalyticInputs.IsConj g.c) (hN : 0 < N) {Φ : RamanujanSelberg.G k N → ℂ}
    (descentField1 : ∀ s (z : kˣ), g.InAdelicSymmetricSpace s → z.val * IsCMField.complexConj k z.val = 1 →
      Φ (RamanujanSelberg.blockScalarDiagonal N (Units.map (algebraMap k (RamanujanSelberg.Ad k)).toMonoidHom z) * s) = Φ s)
    (hc : ∀ x, g.c (g.c x) = x) {a b : {s : RationalGeneralLinear k N // g.InAdelicSymmetricSpace s.1}} (h : Relation.EqvGen (CentralEquivalence g N) a b)
    (y : RamanujanSelberg.G k N) : Φ (g.act a.1.1 y) = Φ (g.act b.1.1 y) := by
  induction h with
  | rel x x' hxx =>
    obtain ⟨z, hz⟩ := hxx
    rw [hz, act_adelicScalar_mul_eq, descentField1 _ z (act_mem_symmetricSpace_of_involutive₂ g hc x.2 y) (z_norm g hconj hN x.2 x'.2 z hz)]
  | refl x => rfl
  | symm x x' _ ih => exact ih.symm
  | trans x x' x'' _ _ ih1 ih2 => exact ih1.trans ih2

def tw (hc : ∀ x, g.c (g.c x) = x) (hconj : ArtinGalois.AutomorphicAnalyticInputs.IsConj g.c) {γ : RamanujanSelberg.G k N} (hγ : γ ∈ RationalGeneralLinear k N)
    (s : {s : RationalGeneralLinear k N // g.InAdelicSymmetricSpace s.1}) : {s : RationalGeneralLinear k N // g.InAdelicSymmetricSpace s.1} :=
  ⟨⟨g.act s.1.1 γ, act_mem_rationalGL g hconj s.1.2 hγ⟩, act_mem_symmetricSpace_of_involutive₂ g hc s.2 γ⟩

def sig (hc : ∀ x, g.c (g.c x) = x) (hconj : ArtinGalois.AutomorphicAnalyticInputs.IsConj g.c) {γ : RamanujanSelberg.G k N} (hγ : γ ∈ RationalGeneralLinear k N)
    (q : g.RationalSymmetricSpaceModCenter N) : g.RationalSymmetricSpaceModCenter N :=
  (Quot.mk (CentralEquivalence g N) (tw g hc hconj hγ q.out) : g.RationalSymmetricSpaceModCenter N)

theorem tw_rel (hc : ∀ x, g.c (g.c x) = x) (hconj : ArtinGalois.AutomorphicAnalyticInputs.IsConj g.c) {γ : RamanujanSelberg.G k N} (hγ : γ ∈ RationalGeneralLinear k N)
    (a b : {s : RationalGeneralLinear k N // g.InAdelicSymmetricSpace s.1}) (h : CentralEquivalence g N a b) : CentralEquivalence g N (tw g hc hconj hγ a) (tw g hc hconj hγ b) := by
  obtain ⟨z, hz⟩ := h
  exact ⟨z, by simp only [tw]; rw [hz, act_adelicScalar_mul_eq]⟩

theorem tw_tw (hc : ∀ x, g.c (g.c x) = x) (hconj : ArtinGalois.AutomorphicAnalyticInputs.IsConj g.c) {γ : RamanujanSelberg.G k N} (hγ : γ ∈ RationalGeneralLinear k N)
    (a : {s : RationalGeneralLinear k N // g.InAdelicSymmetricSpace s.1}) :
    tw g hc hconj ((RationalGeneralLinear k N).inv_mem hγ) (tw g hc hconj hγ a) = a := by
  apply Subtype.ext; apply Subtype.ext
  simp only [tw]; rw [← act_mul, mul_inv_cancel, act_one]

theorem sig_inj (hc : ∀ x, g.c (g.c x) = x) (hconj : ArtinGalois.AutomorphicAnalyticInputs.IsConj g.c) {γ : RamanujanSelberg.G k N} (hγ : γ ∈ RationalGeneralLinear k N) :
    Function.Injective (sig g hc hconj hγ) := by
  intro q q' h
  have h1 := Quot.eqvGen_exact (r := CentralEquivalence g N) h
  have h2 := eqv_map (tw g hc hconj ((RationalGeneralLinear k N).inv_mem hγ)) (tw_rel g hc hconj _) h1
  rw [tw_tw, tw_tw] at h2
  rw [← Quot.out_eq q, ← Quot.out_eq q']
  exact Quot.eqvGen_sound h2

def AbsoluteOrbitSum (Φ : RamanujanSelberg.G k N → ℂ) (y : RamanujanSelberg.G k N) : ℝ≥0∞ := ∑' q : g.RationalSymmetricSpaceModCenter N, ENNReal.ofReal ‖Φ (g.act q.out.1.1 y)‖

theorem Fe_rational_mul_le (hconj : ArtinGalois.AutomorphicAnalyticInputs.IsConj g.c) (hN : 0 < N) {Φ : RamanujanSelberg.G k N → ℂ}
    (descentField1 : ∀ s (z : kˣ), g.InAdelicSymmetricSpace s → z.val * IsCMField.complexConj k z.val = 1 →
      Φ (RamanujanSelberg.blockScalarDiagonal N (Units.map (algebraMap k (RamanujanSelberg.Ad k)).toMonoidHom z) * s) = Φ s)
    (hc : ∀ x, g.c (g.c x) = x) {γ : RamanujanSelberg.G k N} (hγ : γ ∈ RationalGeneralLinear k N) (y : RamanujanSelberg.G k N) :
    AbsoluteOrbitSum g Φ (γ * y) ≤ AbsoluteOrbitSum g Φ y := by
  unfold AbsoluteOrbitSum
  calc ∑' q : g.RationalSymmetricSpaceModCenter N, ENNReal.ofReal ‖Φ (g.act q.out.1.1 (γ * y))‖
      = ∑' q : g.RationalSymmetricSpaceModCenter N, ENNReal.ofReal ‖Φ (g.act (sig g hc hconj hγ q).out.1.1 y)‖ := by
        refine tsum_congr fun q => ?_
        have h := Quot.eqvGen_exact (r := CentralEquivalence g N) (Quot.out_eq (sig g hc hconj hγ q))
        rw [act_mul, rel_val g hconj hN descentField1 hc h y]
        rfl
    _ ≤ _ := ENNReal.tsum_comp_le_tsum_of_injective (sig_inj g hc hconj hγ)
        (fun q : g.RationalSymmetricSpaceModCenter N => ENNReal.ofReal ‖Φ (g.act q.out.1.1 y)‖)

theorem Fe_rational_mul_eq (hconj : ArtinGalois.AutomorphicAnalyticInputs.IsConj g.c) (hN : 0 < N) {Φ : RamanujanSelberg.G k N → ℂ}
    (descentField1 : ∀ s (z : kˣ), g.InAdelicSymmetricSpace s → z.val * IsCMField.complexConj k z.val = 1 →
      Φ (RamanujanSelberg.blockScalarDiagonal N (Units.map (algebraMap k (RamanujanSelberg.Ad k)).toMonoidHom z) * s) = Φ s)
    (hc : ∀ x, g.c (g.c x) = x) {γ : RamanujanSelberg.G k N} (hγ : γ ∈ RationalGeneralLinear k N) (y : RamanujanSelberg.G k N) :
    AbsoluteOrbitSum g Φ (γ * y) = AbsoluteOrbitSum g Φ y := by
  refine le_antisymm (Fe_rational_mul_le g hconj hN descentField1 hc hγ y) ?_
  have := Fe_rational_mul_le g hconj hN descentField1 hc ((RationalGeneralLinear k N).inv_mem hγ) (γ * y)
  rwa [inv_mul_cancel_left] at this

end ArtinGaloisProofs.OrbitalConvergence
