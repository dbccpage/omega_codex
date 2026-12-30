import Gln.Functoriality.SmallRank.GaloisRepresentations.AbelianSurfaces.Defs
import Gln.Functoriality.SmallRank.EllipticCurves.TotallyRealModularity.UnitaryHeckeCharacter
import Gln.Functoriality.SmallRank.EtaleCohomology.DworkFamily.DiagonalHypersurfaceVanishing
import Gln.Functoriality.SmallRank.EllipticCurves.ComplexMultiplication.UnitaryHalfTwist
import Gln.Functoriality.SmallRank.EllipticCurves.ComplexMultiplication.FieldTransport
import Gln.Functoriality.SmallRank.HeckeAlgebras.Congruences.InducedPrime
section
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField
open EllipticTateModule (IsOpenKernelHom ez)
open scoped Classical Pointwise
noncomputable section
namespace AbelianSurfaceModularity
namespace GaloisCharacterHeckeWeights
open EllipticTateModule.UnitaryHeckeCharacterCM.UnitaryHeckeCharacter
set_option linter.unusedSectionVars false
variable {l : ℕ} [Fact l.Prime] {k : Fld}

lemma r1v (χ : G → (Ql l)ˣ) (g : G) : (WeilDeligneTheory.r1 χ g).val 0 0 = (χ g : Ql l) := by simp [WeilDeligneTheory.r1, TensorProductLifting.dg]

lemma hom1 {χ : G → (Ql l)ˣ} (h : IsHom (Gal k) (WeilDeligneTheory.r1 χ)) : IsHom (Gal k) χ := fun a ha b hb => Units.ext <| by
  have := congrArg (fun x : GL (Fin 1) (Ql l) => x.val 0 0) (h a ha b hb)
  simpa [r1v, Matrix.mul_apply] using this

lemma continuousOn_character_gal_of_rankOne {χ : G → (Ql l)ˣ} (h : ContinuousOn (fun g => (WeilDeligneTheory.r1 χ g).val) (Gal k)) :
    ContinuousOn (fun g => (χ g : Ql l)) (Gal k) := by
  have := continuousOn_pi.1 (continuousOn_pi.1 h 0) 0
  simpa only [r1v] using this

lemma nrm {χ : G → (Ql l)ˣ} (hh : IsHom (Gal k) χ) (hc : ContinuousOn (fun g => (χ g : Ql l)) (Gal k)) :
    ∀ g ∈ Gal k, ‖(χ g : Ql l)‖ ≤ 1 := by
  intro g hg
  obtain ⟨C, hC⟩ := (isClosed_Gal k).isCompact.exists_bound_of_continuousOn hc
  have pw : ∀ n : ℕ, ∃ h ∈ Gal k, ‖(χ h : Ql l)‖ = ‖(χ g : Ql l)‖ ^ (n + 1) := fun n => by
    induction n with
    | zero => exact ⟨g, hg, by simp⟩
    | succ n ih =>
      obtain ⟨h, m, e⟩ := ih
      exact ⟨h * g, mul_mem m hg, by rw [hh _ m _ hg, Units.val_mul, norm_mul, e, ← pow_succ]⟩
  by_contra c
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt C (not_le.1 c)
  obtain ⟨h, m, e⟩ := pw n
  have := hC h m
  rw [e, pow_succ] at this
  have p : 0 ≤ ‖(χ g : Ql l)‖ ^ n := by positivity
  nlinarith [not_le.1 c]

lemma inv1 {χ : G → (Ql l)ˣ} (hh : IsHom (Gal k) χ) {g : G} (hg : g ∈ Gal k) : χ g⁻¹ = (χ g)⁻¹ := by
  have h1 : χ 1 = 1 := by simpa using hh 1 (one_mem _) 1 (one_mem _)
  exact eq_inv_of_mul_eq_one_left (by rw [← hh _ (inv_mem hg) _ hg, inv_mul_cancel, h1])

def tt (k : Fld) (χ : G → (Ql l)ˣ) (g : G) : (Ol l)ˣ :=
  if h : g ∈ Gal k ∧ ‖(χ g : Ql l)‖ ≤ 1 ∧ ‖((χ g)⁻¹ : (Ql l)ˣ).val‖ ≤ 1 then
    ⟨⟨((χ g)⁻¹ : (Ql l)ˣ).val, (DworkFamily.G.DworkRationalTraces.mem_integers_iff_norm_le_one₁₅ l _).2 h.2.2⟩, ⟨(χ g : Ql l), (DworkFamily.G.DworkRationalTraces.mem_integers_iff_norm_le_one₁₅ l _).2 h.2.1⟩,
      Subtype.ext (by simp), Subtype.ext (by simp)⟩ else 1

lemma tt_val {χ : G → (Ql l)ˣ} (hh : IsHom (Gal k) χ) (hc : ContinuousOn (fun g => (χ g : Ql l)) (Gal k)) {g : G}
    (hg : g ∈ Gal k) : ((tt k χ g : Ol l) : Ql l) = ((χ g)⁻¹ : (Ql l)ˣ).val := by
  have b : ‖((χ g)⁻¹ : (Ql l)ˣ).val‖ ≤ 1 := by
    rw [← inv1 hh hg]; exact nrm hh hc _ (inv_mem hg)
  rw [tt, dif_pos ⟨hg, nrm hh hc g hg, b⟩]

lemma tt_hom {χ : G → (Ql l)ˣ} (hh : IsHom (Gal k) χ) (hc : ContinuousOn (fun g => (χ g : Ql l)) (Gal k)) :
    IsHom (Gal k) (tt k χ) := fun a ha b hb => Units.ext <| Subtype.ext <| by
  rw [tt_val hh hc (mul_mem ha hb), Units.val_mul, Subring.coe_mul, tt_val hh hc ha, tt_val hh hc hb, hh a ha b hb, mul_inv,
    Units.val_mul, mul_comm]

lemma tt_rep {χ : G → (Ql l)ˣ} (h : IsContinuousFinitelyRamified k (WeilDeligneTheory.r1 χ)) : IsRep (Gal k) (PolarisedDeformation.c1 (tt k χ)) :=
  have hh := hom1 h.hom
  have hc := continuousOn_character_gal_of_rankOne h.cont
  PolarisedDeformation.hf.c1_rep (tt_hom hh hc) <| by
    refine ContinuousOn.congr (f := fun g => ((χ g : Ql l))⁻¹) (hc.inv₀ fun g _ => (χ g).ne_zero) fun g hg => ?_
    simpa using tt_val hh hc hg

end GaloisCharacterHeckeWeights
end AbelianSurfaceModularity
end
end
section
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField
open EllipticTateModule (IsOpenKernelHom ez normOfPlaceUnder)
open scoped Classical Pointwise
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace AbelianSurfaceModularity
namespace GaloisCharacterHeckeWeights
open EllipticTateModule.UnitaryHeckeCharacterCM.UnitaryHeckeCharacter
set_option linter.unusedSectionVars false
variable {l : ℕ} [Fact l.Prime] {k : Fld} {χ : G → (Ql l)ˣ} {m : Ideal Zb → ℤ} {w : ℕ}

def wm (m : Ideal Zb → ℤ) (j : Qb →+* Ql l) : ℤ := m (Classical.choose (exI j))

lemma weight_eq_of_induces {j : Qb →+* Ql l} {P : Ideal Zb} (h : LocalLiftingRing.Induces j P) : wm m j = m P := by
  rw [wm, PolarisedDeformation.th2.induces_uniq (Classical.choose_spec (exI j)).2.2 h]

lemma uz (u : (Ol l)ˣ) (n : ℤ) : (((u ^ n : (Ol l)ˣ) : Ol l) : Ql l) = ((u : Ol l) : Ql l) ^ n := by
  have e : Units.map ((Ol l).subtype : Ol l →+* Ql l).toMonoidHom (u ^ n) =
      (Units.map ((Ol l).subtype : Ol l →+* Ql l).toMonoidHom u) ^ n := map_zpow _ u n
  have := congrArg Units.val e
  rw [Units.val_zpow_eq_zpow_val] at this
  exact this

lemma dRm (fd : FiniteDimensional ℚ k) (h : IsContinuousFinitelyRamified k (WeilDeligneTheory.r1 χ)) (ht : HasInertiaType k χ m) :
    ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → PadicHodge.deRhamWithHodgeTateWeights 1 l k P (PolarisedDeformation.c1 (tt k χ)) fun j => {wm m j} := by
  intro P hP hl
  have he : ∀ g, eps l g ^ (m P) * (((th (ez l) g ^ (m P) : (Ol l)ˣ) : Ol l) : Ql l) = 1 := fun g => by
    rw [uz, ← mul_zpow, eps_th, one_zpow]
  refine PolarisedDeformation.hf.deRham_congr_weights₂ (character_crystalline_and_deRham fd hP hl (tt_rep h) (b := fun g => th (ez l) g ^ (m P)) (c := m P) he fun g hg =>
    Units.ext (Subtype.ext ?_)).2 fun j hj => by rw [weight_eq_of_induces hj]
  show ((tt k χ g : Ol l) : Ql l) = _
  rw [tt_val (hom1 h.hom) (continuousOn_character_gal_of_rankOne h.cont) hg.2, Units.val_inv_eq_inv_val, ht P hP hl g hg]
  exact (eq_inv_of_mul_eq_one_right (he g)).symm ▸ rfl

lemma hke [NumberField k] (ι : Ql l ≃+* ℂ) (h : IsContinuousFinitelyRamified k (WeilDeligneTheory.r1 χ)) (ht : HasInertiaType k χ m) :
    ∃ (η : AutomorphicRepresentationsGL.Hecke k) (a : (k →+* ℂ) → ℤ), LocalCoefficients.Alg η a ∧ AutomorphicRepresentationsGL.IsGaloisCharacterOfHecke ι η (fun g => ((tt k χ g : Ol l) : Ql l)) ∧
      ∀ j : Qb →+* Ql l, a (ι.toRingHom.comp (j.comp (algebraMap k Qb))) = wm m j := by
  obtain ⟨η, a, ν, hc', hwt, hν, he⟩ := PolarisedDeformation.quotientKrullDim.setup ι (tt k χ) (tt_rep h) fun P hP hl =>
    ⟨_, dRm inferInstance h ht P hP hl⟩
  exact ⟨η, a, LocalCoefficients.alg_of_wt hwt, hc', fun j => PolarisedDeformation.quotientKrullDim.ht_eq hν he (dRm inferInstance h ht) j⟩

lemma frb [NumberField k] {ι : Ql l ≃+* ℂ} {η : AutomorphicRepresentationsGL.Hecke k} (hc : AutomorphicRepresentationsGL.IsGaloisCharacterOfHecke ι η fun g => ((tt k χ g : Ol l) : Ql l))
    (h : IsContinuousFinitelyRamified k (WeilDeligneTheory.r1 χ)) {P : Ideal Zb} (hP : P.IsMaximal) (hl : (l : Zb) ∉ P) (un : Unram k P (WeilDeligneTheory.r1 χ))
    {φ : G} (hφ : IsFrob k P φ) : η.Unr (AutomorphicRepresentationsGL.ptk k P hP).v ∧
      ((η.loc (AutomorphicRepresentationsGL.ptk k P hP).v (SymplecticTransfer.unif _) : ℂˣ) : ℂ) = ι (χ φ : Ql l) := by
  have hh := hom1 h.hom
  have hc' := continuousOn_character_gal_of_rankOne h.cont
  have u := TotallyRealModularity.Ch.unr_off hc hP hl fun g hg => by
    have e : χ g = 1 := Units.ext (by simpa [r1v] using congrArg (fun x : GL (Fin 1) (Ql l) => x.val 0 0) (un g hg))
    exact Units.ext (Subtype.ext (by rw [tt_val hh hc' hg.2, e]; simp))
  refine ⟨u, ?_⟩
  rw [← TotallyRealModularity.Ch.frob_eta hc hP hl u hφ, tt_val hh hc' (inv_mem hφ.1), inv1 hh hφ.1, inv_inv]

lemma good (l : ℕ) [Fact l.Prime] (B : Finset ℕ) : ∃ P : Ideal Zb, P.IsMaximal ∧ Off B P := by
  obtain ⟨p, hp1, hp⟩ := Nat.exists_infinite_primes (B.sup id + 1)
  obtain ⟨P, hP, hpP⟩ := exists_over hp
  refine ⟨P, hP, fun q hq hq' hqP => ?_⟩
  have ne : q ≠ p := by
    have : q ≤ B.sup id := Finset.le_sup (f := id) hq
    omega
  obtain ⟨u, v, e⟩ : IsCoprime (q : ℤ) (p : ℤ) := Nat.isCoprime_iff_coprime.2 ((Nat.coprime_primes hq' hp).2 ne)
  refine hP.ne_top ((Ideal.eq_top_iff_one _).2 ?_)
  have e2 := congrArg (Int.cast : ℤ → Zb) e
  push_cast at e2
  rw [← e2]
  exact P.add_mem (P.mul_mem_left _ hqP) (P.mul_mem_left _ hpP)

lemma roots_charpoly_rankOne_character (χ : G → (Ql l)ˣ) (g : G) : (WeilDeligneTheory.r1 χ g).val.charpoly.roots = {(χ g : Ql l)} := by
  rw [PolarisedDeformation.quotientKrullDim.charpoly1, r1v, Polynomial.roots_X_sub_C]

lemma gd (h : IsContinuousFinitelyRamified k (WeilDeligneTheory.r1 χ)) (hw : IsPureOfWeight₅ w k (WeilDeligneTheory.r1 χ)) : ∃ B : Finset ℕ, ∀ P : Ideal Zb, P.IsMaximal → Off B P →
    (l : Zb) ∉ P ∧ Unram k P (WeilDeligneTheory.r1 χ) ∧ ∀ φ, IsFrob k P φ → ∀ ι : Ql l ≃+* ℂ, ‖ι (χ φ : Ql l)‖ = √(normOfPlaceUnder k P) ^ w := by
  obtain ⟨B₁, h₁⟩ := h.fin
  obtain ⟨B₂, h₂⟩ := hw
  refine ⟨B₁ ∪ B₂ ∪ {l}, fun P hP o => ⟨o l (by simp) Fact.out, h₁ P hP fun p m => o p (by simp [m]),
    fun φ hφ ι => h₂ P hP (fun p m => o p (by simp [m])) φ hφ (χ φ : Ql l) (by simp [roots_charpoly_rankOne_character]) ι⟩⟩

lemma abr [NumberField k] {ι : Ql l ≃+* ℂ} {η : AutomorphicRepresentationsGL.Hecke k} (hc : AutomorphicRepresentationsGL.IsGaloisCharacterOfHecke ι η fun g => ((tt k χ g : Ol l) : Ql l))
    (h : IsContinuousFinitelyRamified k (WeilDeligneTheory.r1 χ)) (hw : IsPureOfWeight₅ w k (WeilDeligneTheory.r1 χ)) : ∃ r : ℝ, (∀ x, ‖(η.χ x : ℂ)‖ = AutomorphicRepresentationsGL.abI x ^ r) ∧ -2 * r = w := by
  obtain ⟨⟨r, hr⟩, -⟩ := (AutomorphicRepresentationsGL.heckeAbs k).2 η
  obtain ⟨B, hB⟩ := gd h hw
  obtain ⟨P, hP, o⟩ := good l B
  obtain ⟨hl, un, fr⟩ := hB P hP o
  obtain ⟨φ, hφ⟩ := EllipticTateModule.UnitaryHeckeCharacterCM.CyclicExtensionFrobenius.ex_frob (M := k) P hP
  have hn := (congrArg norm (frb hc h hP hl un hφ).2).trans (fr φ hφ ι)
  refine ⟨r, hr, ?_⟩
  have q1 : ((GaloisComparison.qq k P : ℕ) : ℝ) = SymplecticTransfer.qv (AutomorphicRepresentationsGL.ptk k P hP).v := ClassFieldsTheory.H.residueCard_cast_eq (AutomorphicRepresentationsGL.ptk k P hP)
  have q3 : (normOfPlaceUnder k P : ℝ) = SymplecticTransfer.qv (AutomorphicRepresentationsGL.ptk k P hP).v := (EllipticTateModule.UnitaryHeckeCharacterCM.CyclicExtensionFrobenius.qv_pt_eq_qP P hP).symm
  have q2 : (1 : ℝ) < GaloisComparison.qq k P := by
    have : 2 ≤ GaloisComparison.qq k P := GaloisComparison.two_le_residueCard₄ inferInstance hP
    exact_mod_cast this
  have q0 : (0 : ℝ) < GaloisComparison.qq k P := by linarith
  have h3 := hr (AutomorphicRepresentationsGL.localIdeleEmbedding₂ _ (SymplecticTransfer.unif (AutomorphicRepresentationsGL.ptk k P hP).v))
  rw [AutomorphicRepresentationsGL.ideleNorm_localIdeleInclusion, SymplecticTransfer.norm_unif, ← q1, Real.inv_rpow q0.le, ← Real.rpow_neg q0.le] at h3
  rw [AutomorphicRepresentationsGL.Hecke.loc_apply, h3, q3, ← q1, Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul q0.le] at hn
  have h4 := (Real.rpow_right_inj q0 q2.ne').1 hn
  linarith

end GaloisCharacterHeckeWeights
end AbelianSurfaceModularity
end
end
section
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField IsDedekindDomain
open EllipticTateModule (IsOpenKernelHom ez normOfPlaceUnder)
open AutomorphicRepresentationsGL (Hecke)
open scoped Classical Pointwise
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace AbelianSurfaceModularity
namespace GaloisCharacterHeckeWeights
set_option linter.unusedSectionVars false
variable {l : ℕ} [Fact l.Prime] {k : Fld} [NumberField k]

lemma exIota (j : Qb →+* Ql l) (φ : Qb →+* ℂ) : ∃ ι : Ql l ≃+* ℂ, ∀ x, ι (j x) = φ x := by
  obtain ⟨ι₀⟩ := CellEstimates.HeckeCongruences.exists_iota l
  obtain ⟨σ, hσ⟩ := CellEstimates.HeckeCongruences.exists_aut (A := Zb) ((ι₀ : Ql l →+* ℂ).comp (j.comp (algebraMap Zb Qb)))
    (φ.comp (algebraMap Zb Qb))
  refine ⟨ι₀.trans σ, fun x => ?_⟩
  obtain ⟨y, y0, hy⟩ := ((IsFractionRing.isAlgebraic_iff ℤ ℚ Qb).2
    (Algebra.IsAlgebraic.isAlgebraic x)).exists_integral_multiple
  have e := hσ ⟨y • x, hy⟩
  have e' : σ (ι₀ (j ((y : Qb) * x))) = φ ((y : Qb) * x) := by simpa [zsmul_eq_mul] using e
  simp only [map_mul, map_intCast] at e'
  exact mul_left_cancel₀ (by exact_mod_cast y0) e'

def tw (w : ℕ) (η : Hecke k) : Hecke k := η.mul (Hecke.abs k ((w : ℂ) / 2))

theorem hecke_abs_loc_uniformizer (w : ℕ) (v : AutomorphicTensorProduct.Pl k) : (((Hecke.abs k ((w : ℂ) / 2)).loc v (SymplecticTransfer.unif v) : ℂˣ) : ℂ) =
    (((√(SymplecticTransfer.qv v : ℝ))⁻¹ ^ w : ℝ) : ℂ) := by
  rw [Hecke.loc_apply]
  show ((AutomorphicRepresentationsGL.abI (AutomorphicRepresentationsGL.localIdeleEmbedding₂ v _) : ℝ) : ℂ) ^ ((w : ℂ) / 2) = _
  rw [AutomorphicRepresentationsGL.ideleNorm_localIdeleInclusion, SymplecticTransfer.norm_unif, show (w : ℂ) / 2 = (((w : ℝ) / 2 : ℝ) : ℂ) by push_cast; ring,
    ← Complex.ofReal_cpow (inv_nonneg.2 (SymplecticTransfer.residueCard_pos₃ v).le)]
  congr 1
  rw [Real.inv_rpow (SymplecticTransfer.residueCard_pos₃ v).le, Real.sqrt_eq_rpow, inv_pow, ← Real.rpow_natCast, ← Real.rpow_mul (SymplecticTransfer.residueCard_pos₃ v).le]
  congr 2
  ring

theorem tw_unif (w : ℕ) (χ : Hecke k) (v : AutomorphicTensorProduct.Pl k) : (((tw w χ).loc v (SymplecticTransfer.unif v) : ℂˣ) : ℂ) =
    (((√(SymplecticTransfer.qv v : ℝ))⁻¹ ^ w : ℝ) : ℂ) * ((χ.loc v (SymplecticTransfer.unif v) : ℂˣ) : ℂ) := by
  rw [tw, LocalCoefficients.Lift.mul_loc, Units.val_mul, hecke_abs_loc_uniformizer, mul_comm]

theorem tw_unr (w : ℕ) {χ : Hecke k} {v : AutomorphicTensorProduct.Pl k} (u : χ.Unr v) : (tw w χ).Unr v := fun x hx => by
  rw [tw, LocalCoefficients.Lift.mul_loc, u x hx, one_mul, Hecke.loc_apply]
  apply Units.ext
  simp [Hecke.abs, Hecke.mk', AutomorphicRepresentationsGL.ideleNorm_localIdeleInclusion, hx]

theorem tw_norm {w : ℕ} {η : Hecke k} {r : ℝ} (hr : ∀ x, ‖(η.χ x : ℂ)‖ = AutomorphicRepresentationsGL.abI x ^ r) (e : -2 * r = w) (x) :
    ‖((tw w η).χ x : ℂ)‖ = 1 := by
  show ‖(η.χ x : ℂ) * ((AutomorphicRepresentationsGL.abI x : ℝ) : ℂ) ^ ((w : ℂ) / 2)‖ = 1
  rw [norm_mul, hr, Complex.norm_cpow_eq_rpow_re_of_pos (AutomorphicRepresentationsGL.ideleNorm_pos₂ x), ← Real.rpow_add (AutomorphicRepresentationsGL.ideleNorm_pos₂ x)]
  have : r + ((w : ℂ) / 2).re = 0 := by
    have : ((w : ℂ) / 2).re = (w : ℝ) / 2 := by simp
    rw [this]; linarith
  rw [this, Real.rpow_zero]

end GaloisCharacterHeckeWeights
open GaloisCharacterHeckeWeights

theorem wt : T.CharacterTypesAndWeights := by
  intro l _ k χ m w fd h ht hw c hc P hP hl
  have : NumberField k := { to_charZero := inferInstance, to_finiteDimensional := fd }
  obtain ⟨φ, hφ⟩ := hc
  obtain ⟨j, hj'⟩ := TameTaylorWilesSystems.FontaineLaffailleLifts.ex_j (k := ⊥) (l := l) ⟨inferInstance, hP, hl⟩
  have hj : LocalLiftingRing.Induces j P := hj'
  obtain ⟨ι, hι⟩ := exIota j φ
  obtain ⟨η, a, al, rc, H⟩ := hke ι h ht
  obtain ⟨r, hr, e⟩ := abr rc h hw
  have hi : c⁻¹ = c := inv_eq_of_mul_eq_one_left (AlgEquiv.ext fun z => φ.injective (by
    show φ (c (c z)) = φ z
    rw [hφ, hφ, star_star]))
  have s := LocalCoefficients.Gal.alg_abs η al hr (ι.toRingHom.comp (j.comp (algebraMap k Qb)))
  have cj : ComplexEmbedding.conjugate (ι.toRingHom.comp (j.comp (algebraMap k Qb))) =
      ι.toRingHom.comp ((j.comp (c : Qb →+* Qb)).comp (algebraMap k Qb)) := RingHom.ext fun x => by
    show star (ι (j _)) = ι (j (c _))
    rw [hι, hι, hφ]
  rw [cj, H, H, weight_eq_of_induces hj, weight_eq_of_induces (PolarisedDeformation.th2.induces_smul (g := c) (fun _ => rfl) hj), hi, e] at s
  exact_mod_cast s

theorem m1 : T.M1 := by
  intro l _ ι k _ χ m w h ht hw
  obtain ⟨η, a, al, rc, -⟩ := hke ι h ht
  obtain ⟨r, hr, e⟩ := abr rc h hw
  have uη : (tw w η).cusp.Unitary := Hecke.unitary_of _ (tw_norm hr e _)
  let A : AutomorphicTensorProduct.Isob k := {AutomorphicTensorProduct.cf (tw w η).cusp one_pos}
  have uA : AutomorphicTensorProduct.Unit A := fun π hπ => by rw [Multiset.mem_singleton.1 hπ]; exact uη
  obtain ⟨pl, hpl, S, hSU, hSS, -⟩ := EllipticTateModule.UnitaryHeckeCharacterCM.CMInductionSatakeRank.trans (RingEquiv.refl k) A uA
  have pe : ∀ v, pl v = v := fun v => HeightOneSpectrum.ext (Ideal.ext fun x => hpl v x)
  obtain ⟨B, hB⟩ := gd h hw
  have key : ∀ P hP, Off B P → ∀ φ, IsFrob k P φ →
      S.HasIsobaricSatakeParameters (TotallyRealModularity.pl k P hP) {(((√(normOfPlaceUnder k P : ℝ))⁻¹ ^ w : ℝ) : ℂ) * ι (χ φ : Ql l)} := fun P hP o φ hφ => by
    obtain ⟨hl, un, -⟩ := hB P hP o
    obtain ⟨u, x⟩ := frb rc h hP hl un hφ
    have u' := tw_unr w u
    have s := hSS (PolarisedDeformation.pt k P hP).v fun π hπ => by
      rw [Multiset.mem_singleton.1 hπ]; exact EllipticTateModule.UnitaryHeckeCharacterCM.CyclicExtensionFrobenius.sph_hf u'
    rw [pe] at s
    have s1 := PolarisedDeformation.quotientKrullDim.satake_heckeChar_eq_singleton (tw w η) u'
    rw [tw_unif, x, EllipticTateModule.UnitaryHeckeCharacterCM.CyclicExtensionFrobenius.qv_pt_eq_qP] at s1
    have : AutomorphicTensorProduct.satI A (PolarisedDeformation.pt k P hP).v = _ := (Multiset.singleton_bind _ _).trans s1
    rw [this] at s
    exact s
  refine ⟨S, hSU, ?_, B, fun P hP o φ hφ => ⟨_, key P hP o φ hφ, ?_⟩⟩
  · obtain ⟨P, hP, o⟩ := good l B
    obtain ⟨φ, hφ⟩ := EllipticTateModule.UnitaryHeckeCharacterCM.CyclicExtensionFrobenius.ex_frob (M := k) P hP
    simpa using EllipticTateModule.UnitaryHeckeCharacterCM.CMInductionSatakeRank.rank_of_sat (key P hP o φ hφ)
  · have q0 : (√(normOfPlaceUnder k P : ℝ)) ≠ 0 := (Real.sqrt_pos.2 (by exact_mod_cast EllipticTateModule.UnitaryHeckeCharacterCM.CyclicExtensionFrobenius.q_pos k P hP)).ne'
    rw [PolarisedDeformation.quotientKrullDim.charpoly1, r1v, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, Polynomial.roots_X_sub_C,
      Multiset.map_singleton]
    congr 1
    push_cast
    rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ (by exact_mod_cast q0), one_pow, one_mul]
    rfl

end AbelianSurfaceModularity
end
end
