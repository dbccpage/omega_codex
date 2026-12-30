import Gln.ArtinConjecture.GaloisFields.LFunctions.SplitLocalConstants.AdditiveCharacterContinuity
import Gln.ArtinConjecture.GaloisFields.LFunctions.SplitLocalConstants.AdelicCharacterNontrivial
import Gln.ArtinConjecture.GaloisFields.LFunctions.SplitLocalConstants.IsometryInvariance
import Gln.ArtinConjecture.GaloisFields.LFunctions.LocalComparison.RamifiedTwists
import Gln.ArtinConjecture.GaloisFields.LFunctions.EpsilonGammaBounds.UnramifiedTwist
import Gln.ArtinConjecture.GaloisFields.Assembly.MainTheorems.LocalUniquenessLemmas
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.StrongMultiplicityOne.FiniteComponents
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
open scoped Classical Topology Matrix
open NumberField IsDedekindDomain LocalCorrespondence LocalCorrespondence.LF ArtinGalois.AutZ ArtinGalois.OddCardinalityValueVanishing
noncomputable section
namespace ArtinGaloisProofs.SplitTateLocalConstantDuality
variable {K : Type} [Field K] [NumberField K]

theorem scalar_gl_one_mul {A : Type} [CommRing A] (y z : Aˣ) : (RamanujanSelberg.blockScalarDiagonal 1 (y * z) : GL (Fin 1) A) = RamanujanSelberg.blockScalarDiagonal 1 y * RamanujanSelberg.blockScalarDiagonal 1 z := by
  refine Units.ext (Matrix.ext fun i j => ?_)
  rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
  simp [RamanujanSelberg.blockScalarDiagonal]

theorem locId_mul (w : RamanujanSelberg.Pl K) (y z : (w.adicCompletion K)ˣ) : locId w (y * z) = locId w y * locId w z := by
  unfold ArtinGalois.AutZ.locId
  rw [scalar_gl_one_mul, map_mul, map_mul]

def heckeCharacterLocalComponent (β : HeckeCharacter₂ K) (w : RamanujanSelberg.Pl K) : (lf w).Kˣ →* ℂˣ :=
  MonoidHom.mk' (fun y => β.χ (locId w y)) fun y z => by rw [locId_mul, map_mul]

theorem continuous_adeleSingle₂ (w : RamanujanSelberg.Pl K) : Continuous fun y : (lf w).K => adeleSingle₂ w y := by
  simp only [adeleSingle_eq_update]
  exact Continuous.prodMk continuous_const (AutomorphicRepresentationsGL.continuous_update_finiteAdele w (zero_mem _))

theorem continuous_heckeCharacterLocalComponent (β : HeckeCharacter₂ K) (w : RamanujanSelberg.Pl K) : Continuous (heckeCharacterLocalComponent β w) := by
  show Continuous (β.χ ∘ locId w)
  refine β.cont.comp (Units.continuous_iff.2 ⟨?_, ?_⟩)
  · show Continuous fun y => ((locId w y : (RamanujanSelberg.Ad K)ˣ) : RamanujanSelberg.Ad K)
    simp only [locId_eq]
    exact continuous_const.add ((continuous_adeleSingle₂ w).comp (Units.continuous_val.sub continuous_const))
  · show Continuous fun y => (((locId w y)⁻¹ : (RamanujanSelberg.Ad K)ˣ) : RamanujanSelberg.Ad K)
    have e : ∀ y, (locId w y)⁻¹ = locId w y⁻¹ := fun y => (map_inv (MonoidHom.mk' (locId w) (locId_mul w)) y).symm
    simp only [e, locId_eq]
    exact continuous_const.add ((continuous_adeleSingle₂ w).comp (Units.continuous_coe_inv.sub continuous_const))

variable {a : ArtinMapFamily} {ε : EpsilonFactorFunction} {r : Rec}

def twA (hL : IsLocalLanglandsData a ε r) {x : LF} {n : ℕ} (V : WD x n) (χ : x.Kˣ →* ℂˣ) (hχ : Continuous χ) : WD x n :=
  e_e22.tw V (χ.comp (a x)) (e_e22.open_ker hL x χ hχ)

theorem eps_shift {x : LF} {n : ℕ} (A B : WD x n) (hN : A.N = B.N)
    (hρ : ∀ w, A.ρ w = nrm 1 w • B.ρ w) {Φ : x.W} (hd : deg Φ = -1) (ψ : AddChar x.K Circle) :
    A.eps ε Φ ψ 0 = B.eps ε Φ ψ 1 := by
  have e0 : A.tr * nrm 0 = B.tr * nrm 1 := by
    funext w
    show (A.ρ w).trace * _ = (B.ρ w).trace * _
    rw [hρ, Matrix.trace_smul]
    simp [nrm, mul_comm]
  have e1 : A.inv = B.inv := by
    unfold WD.inv
    refine iInf_congr fun w => iInf_congr fun hw => ?_
    rw [hρ]; simp [nrm, hw]
  have e2 : A.inertiaInvariantsKerMonodromy = B.inertiaInvariantsKerMonodromy := by unfold WD.inertiaInvariantsKerMonodromy; rw [e1, hN]
  have e3 : -(x.q : ℂ) ^ (-(0 : ℂ)) • A.ρ Φ = -(x.q : ℂ) ^ (-(1 : ℂ)) • B.ρ Φ := by
    rw [hρ, smul_smul]
    simp [nrm, hd]
  rw [WD.eps, WD.eps, e0, e1, e2, e3]

theorem par_eq {L : LL} {π : Form K} {β : HeckeCharacter₂ K} {w : RamanujanSelberg.Pl K} {σ : Irr (lf w) π.f.n}
    (hs : ArtinGalois.Aut.Loc w π.f.φ σ) (hx : π.x = 0) :
    (twA L.h (L.r _ _ σ) (heckeCharacterLocalComponent β w) (continuous_heckeCharacterLocalComponent β w)).Iso (par L π β w) := by
  have key : ∀ w', nrm (π.x : ℂ) (w' : (lf w).W) = 1 := fun w' => by simp [nrm, hx]
  have hex : ∃ V, IsPar L π β w V :=
    ⟨twA L.h (L.r _ _ σ) (heckeCharacterLocalComponent β w) (continuous_heckeCharacterLocalComponent β w), L.r _ _ σ,
      ⟨σ, hs, 1, by simp, fun w' => by simp⟩, rfl, fun g => by
        show _ = (nrm (π.x : ℂ) g * _) • _
        rw [key, one_mul]; rfl⟩
  obtain ⟨U, ⟨σ', hs', hiso⟩, hN, hρ⟩ : IsPar L π β w (par L π β w) := Classical.epsilon_spec hex
  have hi : σ.Iso σ' := LocalComponentUniqueness.localComponent_unique π.f.pos hs hs'
  obtain ⟨X, hXN, hXρ⟩ := StrongMultiplicityOneSatake₂.wdIso_trans ((L.h.2.2.inj _ _ σ σ').1 hi) hiso
  refine ⟨X, ?_, fun g => ?_⟩
  · rw [hN]; exact hXN
  · rw [hρ, key, one_mul, Matrix.smul_mul, hXρ g]
    show _ = X.val * ((heckeCharacterLocalComponent β w (L.a _ g) : ℂ) • (L.r _ _ σ).ρ g)
    rw [Matrix.mul_smul]; rfl

theorem locSplit_core (hc : ∀ v : InfinitePlace K, v.IsComplex) (L : LL) (c : K ≃+* K) (c2 : ∀ z, c (c z) = z)
    (π : Form K) (β : HeckeCharacter₂ K) (hb : NormNu c β) (ψ' : ∀ w : RamanujanSelberg.Pl K, AddChar (lf w).K Circle)
    (hp : IsPsiAnti c ψ') {w w' : RamanujanSelberg.Pl K} (h : Carries c.toRingHom w w') (hx : π.x = 0)
    (σ τ : Irr (lf w) π.f.n) (σ' : Irr (lf w') π.f.n) (hs : ArtinGalois.Aut.Loc w π.f.φ σ)
    (hs' : ArtinGalois.Aut.Loc w' π.f.φ σ') (hd : σ.IsDual τ)
    (hj : ∀ φ : (lf w).K ≃+* (lf w').K, (∀ z : K, φ (algebraMap K _ z) = algebraMap K _ (c z)) → Continuous φ →
      ∃ j : τ.V ≃ₗ[ℂ] σ'.V, ∀ g b, j (τ.π g b) = σ'.π (Matrix.GeneralLinearGroup.map φ.toRingHom g) (j b)) :
    ArtinGalois.OddCardinalityValueVanishing.epsAt L π β w (ψ' w) * ArtinGalois.OddCardinalityValueVanishing.epsAt L π β w' (ψ' w') = 1 := by
  obtain ⟨i, φ₀, hi, h2, hφc, hφn, hφe, hφi⟩ := place_map hc c c2 h
  let φ : (lf w).K ≃+* (lf w').K := φ₀
  have hφc' : Continuous φ.symm := by
    refine continuous_of_continuousAt_zero φ.symm.toRingHom.toAddMonoidHom ?_
    rw [ContinuousAt, map_zero, tendsto_zero_iff_norm_tendsto_zero]
    have : ∀ z, ‖φ.symm z‖ = ‖z‖ := fun z => (hφn _).symm.trans (by rw [show φ₀ (φ.symm z) = z from φ.apply_symm_apply z])
    show Filter.Tendsto (fun z => ‖φ.symm z‖) _ _
    simp only [this]
    exact tendsto_norm_zero
  have hq : (lf w).q = (lf w').q := by
    show Ideal.absNorm w.asIdeal = Ideal.absNorm w'.asIdeal
    let cO : 𝓞 K ≃+* 𝓞 K := RingOfIntegers.mapRingEquiv c
    have e : w'.asIdeal = w.asIdeal.map (cO : 𝓞 K →+* 𝓞 K) := by
      ext z
      refine Iff.trans ?_ (Ideal.mem_map_iff_of_surjective (cO : 𝓞 K →+* 𝓞 K) cO.surjective).symm
      constructor
      · intro hz
        refine ⟨cO.symm z, (h _).2 ?_, cO.apply_symm_apply z⟩
        show cO (cO.symm z) ∈ w'.asIdeal
        rwa [cO.apply_symm_apply]
      · rintro ⟨u, hu, rfl⟩
        exact (h u).1 hu
    rw [Ideal.absNorm_apply, Ideal.absNorm_apply, Submodule.cardQuot_apply, Submodule.cardQuot_apply]
    exact Nat.card_congr (Ideal.quotientEquiv _ _ cO e).toEquiv
  obtain ⟨j, hjeq⟩ := hj φ hφe hφc
  have hN : Natural L.a L.ε L.r := (RegularReciprocity.LocalGlobal₂.locSan.1.2.2.2.2.2.2 _ _ _ L.h).2
  have hres : WD.IsRes (extIso φ hφc) (L.r _ _ τ) (L.r _ _ σ') :=
    ((hN _ _ (extIso φ hφc)).2 (extIso_deg φ hφc)).2 _ τ σ' j hjeq
  let ν := heckeCharacterLocalComponent β w
  have hν : Continuous ν := continuous_heckeCharacterLocalComponent β w
  let χ'' : (lf w').Kˣ →* ℂˣ := (ν.comp (Units.map φ.symm.toRingHom.toMonoidHom))⁻¹
  have hχ'' : Continuous χ'' := by
    show Continuous fun z => (ν (Units.map φ.symm.toRingHom.toMonoidHom z))⁻¹
    exact (hν.comp (Units.continuous_map (f := φ.symm.toRingHom.toMonoidHom) hφc')).inv
  let U := twA L.h (L.r _ _ τ) ν⁻¹ hν.inv
  let B := twA L.h (L.r _ _ σ') χ'' hχ''
  have hart : ∀ g' g, (extIso φ hφc).Im g' g →
      L.a (lf w) g = Units.map φ.symm.toRingHom.toMonoidHom (L.a (lf w') g') := by
    intro g' g hg
    refine Units.ext ?_
    have h1 := (hN _ _ (extIso φ hφc)).1 g' g hg
    rw [h1]
    let := φ.toRingHom.toAlgebra
    have hf : Module.finrank (lf w).K (lf w').K = 1 := extIso_deg φ hφc
    show Algebra.norm (lf w).K (L.a (lf w') g' : (lf w').K) = φ.symm _
    conv_lhs => rw [show (L.a (lf w') g' : (lf w').K) = algebraMap (lf w).K (lf w').K (φ.symm (L.a (lf w') g' : (lf w').K))
      from (φ.apply_symm_apply _).symm]
    rw [Algebra.norm_algebraMap, hf, pow_one]
  have hresU : WD.IsRes (extIso φ hφc) U B := by
    obtain ⟨X, hXN, hXρ⟩ := hres
    refine ⟨X, hXN, fun g' g hg => ?_⟩
    show ((χ'' (L.a _ g') : ℂˣ) : ℂ) • (L.r _ _ σ').ρ g' * X.val = X.val * (((ν⁻¹ (L.a _ g) : ℂˣ) : ℂ) • (L.r _ _ τ).ρ g)
    rw [smul_mul_assoc, hXρ g' g hg, mul_smul_comm]
    show ((ν (Units.map φ.symm.toRingHom.toMonoidHom (L.a _ g')))⁻¹ : ℂˣ).val • _ = _
    rw [← hart g' g hg]; rfl
  have hdual : (twA L.h (L.r _ _ σ) ν hν).IsDual U :=
    e_e22.tw_dual (L.h.2.2.dual _ _ σ τ hd) _ _ _ _ fun g => by simp
  have hfrob : ∀ x : LF, deg (frob x : x.W) = -1 := fun x => Classical.epsilon_spec (RegularReciprocity.LocalGlobal₂.locSan.1.2.1.1 x).2.2
  have hW : ArtinGalois.OddCardinalityValueVanishing.epsAt L π β w (ψ' w) =
      (twA L.h (L.r _ _ σ) ν hν).eps L.ε (frob (lf w)) (ψ' w) 0 :=
    ((EpsilonGammaBounds.iso_facts (par_eq (L := L) (β := β) hs hx) _).2 _ _ _).symm
  have hψi : ∀ b, (ψ' w)⁻¹ b = ψ' w' (φ b) := fun b => by
    rw [psi_rel hp hi (φ := φ₀) hφi h2 b, AddChar.inv_apply, AddChar.map_neg_eq_inv]
  have hW' : ArtinGalois.OddCardinalityValueVanishing.epsAt L π β w' (ψ' w') = U.eps L.ε (frob (lf w)) (ψ' w)⁻¹ 1 := by
    rw [eps_res (ε := L.ε) L.h φ hφc hφc' hφn hq hresU (ψ' w)⁻¹ (ψ' w')
      (by
        have : (⇑(ψ' w)⁻¹ : (lf w).K → Circle) = fun y => ψ' w (-y) := funext fun y => AddChar.inv_apply _ y
        rw [this]; exact (psi_cont hp w).comp continuous_neg)
      (fun e => psi_ne hp w (inv_eq_one.1 e)) hψi (Φ' := frob (lf w')) ((hfrob _).trans (hfrob _).symm) 1]
    refine ((EpsilonGammaBounds.iso_facts (par_eq (L := L) (β := β) hs' hx) _).2 _ _ _).symm.trans
      (eps_shift (twA L.h (L.r _ _ σ') (heckeCharacterLocalComponent β w') (continuous_heckeCharacterLocalComponent β w')) B rfl (fun g' => ?_) (hfrob _) _)
    show ((heckeCharacterLocalComponent β w' (L.a _ g') : ℂˣ) : ℂ) • (L.r _ _ σ').ρ g' = nrm 1 g' • (((χ'' (L.a _ g') : ℂˣ) : ℂ) • (L.r _ _ σ').ρ g')
    rw [smul_smul]
    congr 1
    set z := L.a (lf w') g' with hz
    have hb' := beta_rel hc hb hi (φ := φ₀) hφi (Units.map φ.symm.toRingHom.toMonoidHom z)
    have ez : Units.map φ₀.toRingHom.toMonoidHom (Units.map φ.symm.toRingHom.toMonoidHom z) = z :=
      Units.ext (φ.apply_symm_apply _)
    rw [ez] at hb'
    have hnz : ((‖(φ.symm (z : (lf w').K))‖ : ℝ) : ℂ) = nrm 1 g' := by
      rw [← hφn, show φ₀ (φ.symm (z : (lf w').K)) = z from φ.apply_symm_apply _, hz, (L.h.1 _).2.1 g']
      simp [nrm]
    rw [← hnz]
    show (β.χ (locId w' z) : ℂ) = _ * (((β.χ (locId w (Units.map φ.symm.toRingHom.toMonoidHom z)))⁻¹ : ℂˣ) : ℂ)
    rw [show ((‖(φ.symm (z : (lf w').K))‖ : ℝ) : ℂ) = _ from hb'.symm, mul_comm (β.χ _ : ℂ) (β.χ (locId w' z) : ℂ),
      mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, mul_one]
  rw [hW, hW']
  have := wdEpsDual L.h hdual (hfrob (lf w)) (ψ' w) (psi_cont hp w) (psi_ne hp w) 0
  rwa [sub_zero] at this

end ArtinGaloisProofs.SplitTateLocalConstantDuality
