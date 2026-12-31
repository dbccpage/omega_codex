import Gln.Functoriality.SmallRank.GaloisRepresentations.HarrisTrick.InducedTraces
import Gln.Functoriality.SmallRank.AutomorphicForms.AutomorphicInduction.Main
import Gln.Functoriality.SmallRank.GaloisRepresentations.AttachedRepresentations.SupercuspidalBaseChange
import Gln.Functoriality.SmallRank.GaloisRepresentations.AttachedRepresentations.CrystallineTensorProducts
import Gln.Functoriality.SmallRank.GaloisRepresentations.HarrisTrick.Statement
section
open scoped Classical Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField Filter Polynomial
open AutomorphicRepresentationsGL (Cusp Hecke CycExt incl)
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm)
open AutomorphicTensorProduct (Isob WBC IsWeakAutomorphicInduction isobaricSupport satI SphI und fd cf localComponentClass)
open BaseChangeAndInduction (cjI orb pull tw IsSplitCompletionIso nu ov isobaricInfinitesimalCharacter ch lch cN ipI)
open WeilDeligneTheory (ptV chQ)
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace PolarisedDeformation.hv
open AutomorphicRepresentationsGL.PotentialAutomorphyCyclicTowers (hcj)
variable {K K' Mt L₂ : Fld} [NumberField K] [NumberField K'] [NumberField Mt] [NumberField L₂] {n c : ℕ} {σ : Fin c → G}
variable {l : ℕ} [Fact l.Prime]

lemma hasFrobenius_conj (gl : BaseChangeAndInduction.Glob) {s : G} (N : da.Nor L₂ Mt) (hs : s ∈ Gal L₂) {ι : Ql l ≃+* ℂ} {m : ℕ} {R : Rep m (Ql l)}
    (hn : 0 < m) (rR : AutomorphicRepresentationsGL.IsRepQ (Gal Mt) R) {π : Cusp Mt (Fin m)} {e : ℤ} (f : AutomorphicRepresentationsGL.HasFr Mt ι R (ka.tF π e)) :
    AutomorphicRepresentationsGL.HasFr Mt ι (fun g => R (s * g * s⁻¹)) (ka.tF (π.cj (da.rs Mt s)) e) := by
  have hsk := N.tr hs
  have F := AutomorphicRepresentationsGL.GaloisRepresentationBasics.frOps m l Mt ι R _ inferInstance rR f
  have f2 := F.2.2.2.2.2.1 s hsk
  have rR' : AutomorphicRepresentationsGL.IsRepQ (Gal Mt) (fun g => R (s * g * s⁻¹)) := by
    refine ⟨fun a ha b hb => ?_, rR.2.comp ?_ fun g hg => (hsk g).1 hg⟩
    · have := rR.1 _ ((hsk a).1 ha) _ ((hsk b).1 hb)
      rw [← this]; simp [mul_assoc]
    · exact (continuous_const.mul continuous_id).mul continuous_const |>.continuousOn
  have F2 := AutomorphicRepresentationsGL.GaloisRepresentationBasics.frOps m l Mt ι _ _ inferInstance rR' f2
  refine F2.2.1 _ ?_
  have ev := AutomorphicRepresentationsGL.GaloisRepresentationBasics.ae_smul (AutomorphicRepresentationsGL.GaloisRepresentationBasics.cof_ae inferInstance (BaseChangeAndInduction.eventually_isobaricSatake_conj gl {AutomorphicTensorProduct.cf π hn} (da.rs Mt s))) s
  refine AutomorphicRepresentationsGL.GaloisRepresentationBasics.ae_mono ev fun P m' h => ?_
  have hq := hsk.qq P
  have key : ∀ v w : AutomorphicTensorProduct.Pl Mt, AutomorphicTensorProduct.below (da.rs Mt s).toRingHom w = v →
      AutomorphicTensorProduct.satI (BaseChangeAndInduction.cjI (da.rs Mt s) {AutomorphicTensorProduct.cf π hn}) (AutomorphicTensorProduct.below (da.rs Mt s).toRingHom w) = AutomorphicTensorProduct.satI {AutomorphicTensorProduct.cf π hn} w →
      AutomorphicTensorProduct.sat ((π.cj (da.rs Mt s)).loc v) = AutomorphicTensorProduct.sat (π.loc w) := by
    rintro v w rfl h
    simpa [AutomorphicTensorProduct.satI, BaseChangeAndInduction.cjI] using h
  simp only [ka.tF, m', WeilDeligneTheory.smul_max m' s, dite_true, hq]
  exact congrArg (Multiset.map _) (key _ _ (ka.below_pt (fun a => da.coe_rs_apply N hs a) P m') (h (WeilDeligneTheory.smul_max m' s))).symm

def kj (κ : Hecke Mt) (σ : Fin c → G) (j : Fin c) : Hecke Mt := hcj κ (da.rs Mt (σ j)⁻¹)

lemma frobeniusEigenvalues_isobaric_sum {I : Type} (s : Finset I) (A : I → Isob K) (e : ℤ) {P : Ideal Zb} (hP : P.IsMaximal) :
    tI (∑ i ∈ s, A i) e P = ∑ i ∈ s, tI (A i) e P := by
  simp only [tI, dif_pos hP, da.satake_isobaric_sum₂, da.multiset_map_finset_sum₂₃]

lemma sat_tens (gl : BaseChangeAndInduction.Glob) (A : Isob K) (κ : Hecke K) :
    ∀ᶠ v in cofinite, satI (AutomorphicTensorProduct.twI κ A) v = AutomorphicTensorProduct.tens (satI A v) (satI {cf κ.cusp one_pos} v) := by
  filter_upwards [BaseChangeAndInduction.ae_tw gl A κ, BaseChangeAndInduction.eta_unr_ae κ] with v e u
  rw [e, ka.satake_isobaric_singleton, quotientKrullDim.satake_heckeChar_eq_singleton κ u]
  simp [AutomorphicTensorProduct.tens, Multiset.bind_singleton]

theorem dec (S : da.Sp) (N : da.Nor L₂ Mt) (h1 : ∀ j, σ j ∈ Gal L₂) (h2 : ∀ g ∈ Gal L₂, ∃! j, (σ j)⁻¹ * g ∈ Gal Mt)
    {θ : G → (Ol l)ˣ} {W : Rep c (Ol l)} {R : Rep n (Ol l)} (I : TensorProductLifting.IsInd L₂ Mt σ θ W) (le : L₂ ≤ Mt)
    (rR : IsRep (Gal Mt) R) (rW : IsRep (Gal Mt) W) {κ : Hecke Mt} (uκ : BaseChangeAndInduction.UH κ) {ι : Ql l ≃+* ℂ} {e e' : ℤ} (aκ : IsAttachedIntegerExponent κ.cusp ι e' (c1 θ))
    {A₀ C₀ : Isob Mt} (uA : AutomorphicTensorProduct.Unit A₀) (uC : AutomorphicTensorProduct.Unit C₀) (fA : AutomorphicRepresentationsGL.HasFr Mt ι (gen R) (tI A₀ e))
    (fC : AutomorphicRepresentationsGL.HasFr Mt ι (gen (tn R W)) (tI C₀ (e + e'))) : C₀ = ∑ j, AutomorphicTensorProduct.twI (kj κ σ j) A₀ := by
  obtain ⟨r1, -, f1⟩ := ka.isAttachedIntegerExponent_iff.1 aκ
  have uj : ∀ j, BaseChangeAndInduction.UH (kj κ σ j) := fun j x => uκ _
  have uB : AutomorphicTensorProduct.Unit (∑ j, AutomorphicTensorProduct.twI (kj κ σ j) A₀) := da.unit_sum _ fun j _ => BaseChangeAndInduction.CuspFormLocalComponents₂.unitary_isobaricTwist (uj j) uA
  have rq := AutomorphicRepresentationsGL.isRep_genericFibre r1
  have fj : ∀ j, AutomorphicRepresentationsGL.HasFr Mt ι (fun g => gen (c1 θ) ((σ j)⁻¹ * g * ((σ j)⁻¹)⁻¹)) (ka.tF (kj κ σ j).cusp e') := fun j => by
    have := hasFrobenius_conj S.glob N (inv_mem (h1 j)) one_pos rq f1
    rwa [LocalCoefficients.BaseChangeRankOne.cusp_conj_eq_cjH_cusp] at this
  have key : AutomorphicRepresentationsGL.ForAlmostAllPrimes₂ fun P => ∀ hP : P.IsMaximal, tI C₀ (e + e') P = tI (∑ j, AutomorphicTensorProduct.twI (kj κ σ j) A₀) (e + e') P := by
    refine (((AutomorphicRepresentationsGL.ForAlmostAllPrimes₂.and fA fC).and (AutomorphicRepresentationsGL.ForAlmostAllPrimes₂.all Finset.univ fun j => fj j)).and (AutomorphicRepresentationsGL.GaloisRepresentationBasics.cof_ae inferInstance
      (eventually_all.2 fun j => sat_tens S.glob A₀ (kj κ σ j)))).mono fun P hP' H hP => ?_
    obtain ⟨⟨⟨a1, a2⟩, a3⟩, a4⟩ := H
    have := hP
    obtain ⟨φ, hφ⟩ := WeilDeligneTheory.ex_frob Mt P
    have a4 : ∀ j, satI _ (pt Mt P hP).v = AutomorphicTensorProduct.tens (satI A₀ (pt Mt P hP).v) (satI {cf (kj κ σ j).cusp one_pos} (pt Mt P hP).v) := a4 hP
    have e1 : tI (∑ j, AutomorphicTensorProduct.twI (kj κ σ j) A₀) (e + e') P = ∑ j, AutomorphicTensorProduct.tens (tI A₀ e P) (ka.tF (kj κ σ j).cusp e' P) := by
      rw [frobeniusEigenvalues_isobaric_sum _ _ _ hP]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [tI, tI, ka.tF, dif_pos hP, dif_pos hP, dif_pos hP, a4 j, ka.tens_map, ka.satake_isobaric_singleton,
        zpow_add₀ (by exact_mod_cast (zero_lt_one.trans (WeilDeligneTheory.one_lt_residueCard₁₃ Mt P)).ne')]
    rw [e1]
    refine AutomorphicRepresentationsGL.psum_inj fun m => ?_
    have hφ' := inv_mem hφ.1
    have hg : φ⁻¹ ^ m ∈ Gal Mt := pow_mem hφ' m
    have rT := AutomorphicRepresentationsGL.isRep_genericFibre (ka.isRep_tensorRep rR rW)
    have t1 := ka.trace_pow_eq_sum_of_charpoly ι.toRingHom (a2.2 φ hφ) m
    have t2 := ka.trace_pow_eq_sum_of_charpoly ι.toRingHom (a1.2 φ hφ) m
    rw [← Units.val_pow_eq_pow_val, ← rT.1.pow hφ'] at t1
    rw [← Units.val_pow_eq_pow_val, ← (AutomorphicRepresentationsGL.isRep_genericFibre rR).1.pow hφ'] at t2
    rw [← t1, da.multiset_map_finset_sum₂₃, Multiset.sum_sum]
    simp only [ka.psum_tens, ← t2]
    have t3 : ∀ j, ((ka.tF (kj κ σ j).cusp e' P).map (· ^ m)).sum = ι ((θ ((σ j)⁻¹ * φ⁻¹ ^ m * σ j) : Ol l) : Ql l) := fun j => by
      have y : (σ j)⁻¹ * φ⁻¹ * ((σ j)⁻¹)⁻¹ ∈ Gal Mt := N _ (inv_mem (h1 j)) _ hφ'
      have t := ka.trace_pow_eq_sum_of_charpoly ι.toRingHom ((a3 j (Finset.mem_univ _)).2 φ hφ) m
      rw [← Units.val_pow_eq_pow_val, ← rq.1.pow y, conj_pow, inv_inv] at t
      rw [← t, Matrix.trace_fin_one, quotientKrullDim.c1_val]
      rfl
    simp only [t3]
    have t4 : (gen (tn R W) (φ⁻¹ ^ m)).val.trace = (gen R (φ⁻¹ ^ m)).val.trace * (gen W (φ⁻¹ ^ m)).val.trace := by
      rw [kf.generic_tensorRep, ka.tensorRep_val₃, ka.trace_kr₂]
    rw [t4, da.ind_diag N le h1 h2 I hg, Matrix.trace_diagonal, map_mul, map_sum, Finset.mul_sum]
    rfl
  refine S.smo _ _ _ uC uB ?_
  filter_upwards [AutomorphicRepresentationsGL.GaloisRepresentationBasics.ae_cof (k := Mt) key] with v H
  have H' := H (ptV Mt v).max
  rw [tI, tI, dif_pos (ptV Mt v).max, dif_pos (ptV Mt v).max, ka.place_point_of_place] at H'
  exact Multiset.map_injective (mul_right_injective₀ (ka.q0 Mt (ptV Mt v).max (e + e'))) H'
end PolarisedDeformation.hv
end
end
section
open scoped Classical Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField Filter Polynomial
open AutomorphicRepresentationsGL (Cusp Hecke CycExt incl)
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm)
open AutomorphicTensorProduct (Isob WBC IsWeakAutomorphicInduction isobaricSupport satI SphI und fd cf localComponentClass)
open BaseChangeAndInduction (cjI orb pull tw IsSplitCompletionIso nu ov isobaricInfinitesimalCharacter ch lch cN ipI)
open WeilDeligneTheory (ptV chQ)
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace PolarisedDeformation.hv
open AutomorphicRepresentationsGL.PotentialAutomorphyCyclicTowers (hcj)
variable {c : ℕ} {L M Mt L₂ : Fld} {σ : Fin c → G} {l : ℕ} [Fact l.Prime]

structure Cx (l n c e : ℕ) [Fact l.Prime] (L M Mt L₂ : Fld) [NumberField L] [NumberField M] [NumberField Mt] (σ : Fin c → G)
    (ι : Ql l ≃+* ℂ) (e' : ℕ) (w : Fin c → ℤ) (D X : Set (Ideal Zb)) (θ : G → (Ol l)ˣ) (W : Rep c (Ol l)) (χ : Cusp M (Fin 1))
    (B B' : Cusp L (Fin (n * c))) (A' : Cusp L (Fin n)) (ρ ρ' : Rep n (Ol l)) (W' : Rep c (Ol l)) (θ' : G → (Ol l)ˣ)
    (χ' : Cusp M (Fin 1)) (w' : Fin c → ℤ) : Prop where
  har : HarrisFields c L M Mt L₂ σ
  fil : Fil L M Mt L₂ σ ι e' w D θ W χ
  odd : Odd n
  one : 1 < n
  dv : IsSplitPlaceSetAwayFromEll l L D
  two : Two D X
  ell : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → Spl L P
  ee : (e + e' : ℤ) = hf (n * c)
  w0 : W0 B
  gd : Gd B
  att : IsAttachedIntegerExponent B ι (hf (n * c)) (tn ρ W)
  rep : IsRep (Gal L) ρ
  pol : IsPolarisedOnTraces₂ (2 * e) (kp L) L (eps l) (gen ρ)
  uA' : A'.Unitary
  uB' : B'.Unitary
  attA' : IsAttachedIntegerExponent A' ι e ρ'
  fil' : Fil L M Mt L₂ σ ι e' w' D θ' W' χ'
  attachedTensor : IsAttachedIntegerExponent B' ι (hf (n * c)) (tn ρ' W')
  eqθ : ∀ P ∈ D, ∀ s ∈ Gal L, ∀ g ∈ Ine (s • P) ⊓ Gal Mt, θ g = θ' g
  ty : ∀ P ∈ D, TyM A' l Mt P
  irr : ∀ P ∈ D, Irr (loc Mt P) (gen ρ)
  irrW : ∀ P ∈ D, Irr (loc L P) (gen (tn ρ W))
  ut : ∀ P ∈ D, P ∉ X → IsUnramifiedTwistAt B B' P

variable {θ : G → (Ol l)ˣ}

lemma harrisFields_mem_gal_maximalReal (har : HarrisFields c L M Mt L₂ σ) {g : G} (hg : g ∈ Gal L) : g ∈ Gal (kp L) := Gal_anti inf_le_left hg
lemma harrisField_normal_over_quadratic (har : HarrisFields c L M Mt L₂ σ) : da.Nor L₂ Mt := fun g hg h hh => har.nor g (harrisFields_mem_gal_maximalReal har (Gal_anti (hi.le2 har) hg)) h hh
lemma harrisField_normal_over_base (har : HarrisFields c L M Mt L₂ σ) : da.Nor L Mt := fun g hg h hh => har.nor g (harrisFields_mem_gal_maximalReal har hg) h hh
lemma harrisFields_middle_le_top (har : HarrisFields c L M Mt L₂ σ) : M ≤ Mt := hu.le_of_fieldTower₂ (hi.tower_of_harrisField₂ har)
lemma gal_le (har : HarrisFields c L M Mt L₂ σ) : Gal Mt ≤ Gal M := Gal_anti (harrisFields_middle_le_top har)

theorem exists_decomposition_rep_conj_char_eq (har : HarrisFields c L M Mt L₂ σ) (hθ : IsHom (Gal M) θ) {P : Ideal Zb} (hw : Wild L M Mt L₂ σ θ P) (j : Fin c) :
    ∃ γ ∈ loc L P, (σ j)⁻¹ * γ ∈ Gal M ∧ ∀ g ∈ Gal Mt, θ ((σ j)⁻¹ * g * σ j) = θ (γ⁻¹ * g * γ) := by
  obtain ⟨γ, hγ, m⟩ := hw.2.1 j
  refine ⟨γ, hγ, m, fun g hg => ?_⟩
  have y : γ⁻¹ * g * γ ∈ Gal M := by
    have := har.nor γ⁻¹ (harrisFields_mem_gal_maximalReal har (inv_mem (Subgroup.mem_inf.1 hγ).2)) g hg
    simpa using gal_le har this
  have e : (σ j)⁻¹ * g * σ j = ((σ j)⁻¹ * γ) * (γ⁻¹ * g * γ) * ((σ j)⁻¹ * γ)⁻¹ := by group
  rw [e, hθ _ (mul_mem m y) _ (inv_mem m), hθ _ m _ y, hθ.inv m, mul_right_comm, mul_inv_cancel, one_mul]

theorem wild_inj (har : HarrisFields c L M Mt L₂ σ) (hθ : IsHom (Gal M) θ) {P : Ideal Zb} (hw : Wild L M Mt L₂ σ θ P) {i j : Fin c}
    (h : ∀ g ∈ Ine P ⊓ Gal Mt, θ ((σ i)⁻¹ * g * σ i) = θ ((σ j)⁻¹ * g * σ j)) : i = j := by
  obtain ⟨γ, hγ, m, e⟩ := exists_decomposition_rep_conj_char_eq har hθ hw i
  obtain ⟨γ', hγ', m', e'⟩ := exists_decomposition_rep_conj_char_eq har hθ hw j
  obtain ⟨p, hp, hpP, cop, hθp, hθw⟩ := hw.2.2
  by_contra ne
  have hz : γ⁻¹ * γ' ∈ loc L P := mul_mem (inv_mem hγ) hγ'
  have nz : γ⁻¹ * γ' ∉ Gal M := fun q => ne ((har.rep _ (mul_mem (har.mem i).1 (inv_mem (har.mem i).1) |> fun _ =>
    Gal_anti (hi.le2 har) (har.mem j).1)).unique (y₁ := i) (by
      have := mul_mem (mul_mem m q) (inv_mem m')
      simpa [mul_assoc] using this) (by simp))
  obtain ⟨y, hy, ny⟩ := hθw _ hz nz
  refine ny ?_
  have hy' := Subgroup.mem_inf.1 hy
  have g1 : γ' * y * γ'⁻¹ ∈ Ine P ⊓ Gal Mt := Subgroup.mem_inf.2
    ⟨LocalLiftingRing.B.conj_mem_inertia₅ (P := P) (Subgroup.mem_inf.1 hγ').1 hy'.1, har.nor _ (harrisFields_mem_gal_maximalReal har (Subgroup.mem_inf.1 hγ').2) _ hy'.2⟩
  have t := h _ g1
  rw [e _ (Subgroup.mem_inf.1 g1).2, e' _ (Subgroup.mem_inf.1 g1).2] at t
  have x1 : γ⁻¹ * (γ' * y * γ'⁻¹) * γ = γ⁻¹ * γ' * y * (γ⁻¹ * γ')⁻¹ := by group
  have x2 : γ'⁻¹ * (γ' * y * γ'⁻¹) * γ' = y := by group
  rw [x1, x2] at t
  exact t

lemma frobeniusEigenvalues_isobaric_singleton {K : Fld} [NumberField K] {n : ℕ} (π : Cusp K (Fin n)) (hn : 0 < n) (e : ℤ) : tI {cf π hn} e = ka.tF π e := by
  funext P
  by_cases hP : P.IsMaximal
  · rw [tI, ka.tF, dif_pos hP, dif_pos hP, ka.satake_isobaric_singleton]
  · rw [tI, ka.tF, dif_neg hP, dif_neg hP]

lemma hasFrobenius_of_isAttachedIntegerExponent {K : Fld} [NumberField K] {n : ℕ} {π : Cusp K (Fin n)} (hn : 0 < n) {ι : Ql l ≃+* ℂ} {e : ℤ} {R : Rep n (Ol l)}
    (h : IsAttachedIntegerExponent π ι e R) : AutomorphicRepresentationsGL.HasFr K ι (gen R) (tI {cf π hn} e) := by
  rw [frobeniusEigenvalues_isobaric_singleton]; exact (ka.isAttachedIntegerExponent_iff.1 h).2.2

theorem ex_kappa (hBc : K.BaseChangeExistsAlongTower) (hAt : K.At) (hUp : K.Up) [NumberField M] [NumberField Mt] {ι : Ql l ≃+* ℂ} {e' : ℕ} {w D}
    {W : Rep c (Ol l)} {χ : Cusp M (Fin 1)} (har : HarrisFields c L M Mt L₂ σ) (fil : Fil L M Mt L₂ σ ι e' w D θ W χ) :
    ∃ κ : Hecke Mt, BaseChangeAndInduction.UH κ ∧ IsAttachedIntegerExponent κ.cusp ι e' (c1 θ) ∧ IsWeakBaseChangeOf χ κ.cusp := by
  obtain ⟨χ₁, hu, hb⟩ := hBc l 1 M Mt ι χ e' (c1 θ) one_pos (hi.tower_of_harrisField₂ har) fil.conjSelfDual₂.1 fil.att (hi.irr_one _ _)
  have at₁ := ((hAt l 1 M ι χ e' (c1 θ) one_pos fil.conjSelfDual₂.1 fil.att).1 Mt χ₁ (harrisFields_middle_le_top har)).1 hb
  obtain ⟨κ, rfl⟩ := AutomorphicRepresentationsGL.exists_hecke χ₁
  exact ⟨κ, κ.unitary_iff.1 hu, at₁, hb⟩
end PolarisedDeformation.hv
end
end
