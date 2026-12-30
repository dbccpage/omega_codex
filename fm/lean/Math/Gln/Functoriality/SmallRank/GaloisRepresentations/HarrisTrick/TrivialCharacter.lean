import Gln.Functoriality.SmallRank.NumberFields.Towers.CMFields
import Gln.Functoriality.SmallRank.AutomorphicForms.LocalComponents.UnramifiedCharacters
import Gln.Functoriality.SmallRank.GaloisRepresentations.AttachedRepresentations.Frobenius
import Gln.Functoriality.SmallRank.GaloisRepresentations.HarrisTrick.TensorPolarisation
import Gln.Functoriality.SmallRank.GaloisRepresentations.HarrisTrick.Induction
import Gln.Functoriality.SmallRank.GaloisRepresentations.HarrisTrick.Statement
import Gln.Functoriality.SmallRank.GaloisRepresentations.AttachedRepresentations.MonomialIrreducibility
import Gln.Functoriality.SmallRank.AutomorphicForms.LocalComponents.UnlinkedPrincipalSeries
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp Fixes Hecke)

noncomputable section
namespace PolarisedDeformation
namespace hi
variable {l : ℕ} [Fact l.Prime]

theorem isRep_one (H : Subgroup G) : IsRep H (c1 fun _ => (1 : (Ol l)ˣ)) := by
  have e : ∀ g, (c1 fun _ => (1 : (Ol l)ˣ)) g = 1 := fun g => Units.ext (by
    ext i j; simp [c1, TensorProductLifting.dg, Matrix.one_apply])
  refine ⟨fun a _ b _ => by rw [e, e, e, one_mul], ?_⟩
  have : (fun g => ((gen (c1 fun _ => (1 : (Ol l)ˣ)) g).val)) = fun _ => 1 := funext fun g => by
    simp [gen, e g]
  rw [this]; exact continuousOn_const

theorem sc_one (hGl : BaseChangeAndInduction.Glob) {K : Fld} [NumberField K] (π : Cusp K (Fin 1)) {P : Ideal Zb} (hP : P.IsMaximal) :
    IsSupercuspidalAt₂ π P :=
  ⟨hP, LocalHarmonicAnalysis.LinkedSegments.isSupercuspidalClass_of_supercuspidal ⟨0⟩ (hGl K 1 π _ one_pos).1 fun c ⟨b, hb⟩ => absurd hb (by
    rw [Subsingleton.elim c b]; exact lt_irrefl b)⟩

theorem psi_congr {K₁ : Fld} [NumberField K₁] {A : AutomorphicTensorProduct.Isob K₁} {P : Ideal Zb} {X X' : Multiset (G → ℂ)}
    (h : IsUnlinkedPrincipalSeriesIsobaric A P X) (hr : Multiset.Rel (fun ξ ξ' => ∀ g ∈ Ine P ⊓ Gal K₁, ξ g = ξ' g) X X') : IsUnlinkedPrincipalSeriesIsobaric A P X' := by
  obtain ⟨hP, Y, h1, h2, h3⟩ := h
  exact ⟨hP, Y, h1, h2, kb.rel_comp (fun a b c h h' g hg => (h g hg).trans (h' g hg)) h3 hr⟩

theorem sum_single {c : ℕ} (x : Fin c → ℂ) : ∑ j, ({x j} : Multiset ℂ) = Finset.univ.val.map x := by
  rw [Finset.sum_eq_multiset_sum, show (fun j => ({x j} : Multiset ℂ)) = (fun a => {a}) ∘ x from rfl,
    ← Multiset.map_map, Multiset.sum_map_singleton]

theorem ring_symm (ι : Ql l ≃+* ℂ) (φ : Qb →+* ℂ) : ι.toRingHom.comp (ι.symm.toRingHom.comp φ) = φ :=
  RingHom.ext fun x => by simp

theorem triv_form (hCh : K.Ch) (hSim : K.Sim) (hLo : K.Lo) (K : Fld) [NumberField K] (ι : Ql l ≃+* ℂ)
    (hK : Fd K) : ∃ A₀ : Cusp K (Fin 1), IsUnitaryConjSelfDual A₀ ∧ IsAttachedIntegerExponent A₀ ι 0 (c1 fun _ => 1) ∧
      (∀ φ : Qb →+* ℂ, A₀.inf (rsC K φ) = {0}) ∧
      ∀ P : Ideal Zb, P.IsMaximal → Sph A₀ P ∧ IsUnlinkedPrincipalSeries A₀ P {fun _ => 1} := by
  have sim : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P →
      PadicHodge.D.cris 1 l K P (c1 fun _ => 1) ∧ PadicHodge.D.dR 1 l K P (c1 fun _ => 1) fun _ => {(0 : ℤ)} := fun P hP hl =>
    ((hSim l 1 1 K P (c1 fun _ => 1) (c1 fun _ => 1) ⟨hK.1.fd, hP, hl⟩ (isRep_one _) (isRep_one _)).2.2.2.2.2.1
      0 (fun _ => 1) (fun g => by simp)).2
  obtain ⟨A₀, hcsd, hatt, hinf, hloc, -⟩ := hCh l K ι 0 (fun _ => 1) (fun _ => 0) hK (isRep_one _)
    (fun s _ _ g _ => by simp) (fun P hP hl => (sim P hP hl).2)
  have hlo := fun P => hLo 1 K A₀ P one_pos hK hcsd.1
  refine ⟨A₀, hcsd, hatt, fun φ => by
    have := hinf (ι.symm.toRingHom.comp φ)
    rw [ring_symm] at this
    simpa using this, fun P hP => ?_⟩
  have e1 : (Multiset.replicate 1 (1 : G → ℂ)) = {fun _ => 1} := rfl
  by_cases hl : (l : Zb) ∈ P
  · have hs := ((hloc P hP).2 hl).2 (sim P hP hl).1
    exact ⟨hs, e1 ▸ (hlo P).2.2.2.1.1 hs⟩
  · have hp : IsUnlinkedPrincipalSeries A₀ P {fun _ => 1} := by simpa using (hloc P hP).1 hl
    exact ⟨(hlo P).2.2.2.1.2 (e1 ▸ hp), hp⟩

end hi
end PolarisedDeformation
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial

noncomputable section
namespace PolarisedDeformation
namespace hi

def repCastRank {A : Type} [CommRing A] {m N : ℕ} (h : m = N) (R : Rep m A) : Rep N A := fun g =>
  Units.map (Matrix.reindexAlgEquiv A A (finCongr h)).toMulEquiv.toMonoidHom (R g)

theorem repCastRank_val {A : Type} [CommRing A] {m N : ℕ} (h : m = N) (R : Rep m A) (g : G) (i j : Fin N) :
    (repCastRank h R g).val i j = (R g).val (Fin.cast h.symm i) (Fin.cast h.symm j) := by
  simp [repCastRank]

theorem repCastRank_rfl {A : Type} [CommRing A] {m : ℕ} (R : Rep m A) : repCastRank rfl R = R := by
  funext g; apply Units.ext; ext i j; rw [repCastRank_val]; rfl

theorem tensor_trivial_eq_repCastRank {A : Type} [CommRing A] {m : ℕ} (W : Rep m A) :
    tn (c1 fun _ => (1 : Aˣ)) W = repCastRank (one_mul m).symm W := by
  funext g; apply Units.ext; ext a b
  rw [repCastRank_val]
  have k2 : ∀ a : Fin (1 * m), (finProdFinEquiv.symm a).2 = Fin.cast (one_mul m) a := fun a =>
    Fin.ext (by simp [Nat.mod_eq_of_lt (show (a : ℕ) < m by simpa using a.2)])
  have k1 : ∀ a : Fin (1 * m), (finProdFinEquiv.symm a).1 = 0 := fun a => Subsingleton.elim _ _
  rw [ka.tensorRep_val₃, ka.kr, Matrix.coe_reindexAlgEquiv, Matrix.reindex_apply, Matrix.submatrix_apply,
    Matrix.kronecker_apply, k1, k1, k2, k2]
  simp [c1, TensorProductLifting.dg]

end hi
end PolarisedDeformation
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp Fixes Hecke)

noncomputable section
namespace PolarisedDeformation
namespace hi

theorem nat_smul_mem {P : Ideal Zb} (g : G) (n : ℕ) : (n : Zb) ∈ g • P ↔ (n : Zb) ∈ P := by
  rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem]
  have : g⁻¹ • (n : Zb) = (n : Zb) := map_natCast (MulSemiringAction.toRingHom G Zb g⁻¹) n
  rw [this]

theorem exists_cusp_induced_character (hAiT : da.AiT) (hBc : K.BaseChangeExistsAlongTower) (hUp : K.Up) (hCh : K.Ch) (hSim : K.Sim) (hLo : K.Lo)
    (hGl : BaseChangeAndInduction.Glob) {l m : ℕ} [Fact l.Prime] {K M : Fld} [NumberField K] [NumberField M] (ι : Ql l ≃+* ℂ)
    {σ : Fin m → G} {θ : G → (Ol l)ˣ} {e : ℤ} (hs : Step m K M) (hmem : ∀ j, σ j ∈ Gal K)
    (hcos : ∀ g ∈ Gal K, ∃! j, (σ j)⁻¹ * g ∈ Gal M) (hθ : IsRep (Gal M) (c1 θ)) {χ : Cusp M (Fin 1)}
    (hχc : IsUnitaryConjSelfDual χ) (hχa : IsAttachedIntegerExponent χ ι e (c1 θ))
    (hPSU : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∉ P → IsUnlinkedPrincipalSeries χ P {fun g => ι ((θ g : Ol l) : Ql l)})
    {P₀ : Ideal Zb} (hP₀ : P₀.IsMaximal) (hl₀ : (l : Zb) ∉ P₀) (hn₀ : da.Nsp K M P₀)
    (hd₀ : ∀ g ∈ loc K P₀, g ∉ Gal M → ∃ h ∈ Ine P₀ ⊓ Gal M, θ (g⁻¹ * h * g) ≠ θ h)
    {W : Rep m (Ol l)} (hW : TensorProductLifting.IsInd K M σ θ W) (hWr : IsRep (Gal K) W) :
    ∃ π : Cusp K (Fin m), π.Unitary ∧ IsUnitaryConjSelfDual π ∧ IsAttachedIntegerExponent π ι e W ∧
      (∀ φ : Qb →+* ℂ, π.inf (rsC K φ) = ∑ j, χ.inf (rsC M (φ.comp (σ j : Qb →+* Qb)))) ∧
      (∀ P : Ideal Zb, P.IsMaximal → (Ine P ⊓ Gal K ≤ Gal M → (∀ g ∈ Gal K, Sph χ (g • P)) → Sph π P) ∧
        (Sph π P → Ine P ⊓ Gal K ≤ Gal M ∧ ∀ g ∈ Gal K, Sph χ (g • P))) ∧
      ∃ (h : K ≤ M) (hB : 0 < m) (B' : AutomorphicTensorProduct.Isob M), AutomorphicTensorProduct.Unit B' ∧ AutomorphicTensorProduct.WBC h {AutomorphicTensorProduct.cf π hB} B' ∧
        ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∉ P →
          IsUnlinkedPrincipalSeriesIsobaric B' P (∑ j, {fun g => ι ((θ ((σ j)⁻¹ * g * σ j) : Ol l) : Ql l)}) := by
  have hK := hs.1
  have hM := hs.2.1
  have tKM : FieldTower₃ K M := .single ⟨m, hs⟩
  obtain ⟨A₀, hA₀c, hA₀a, hA₀i, hA₀l⟩ := triv_form hCh hSim hLo K ι hK
  obtain ⟨A, hAu, hbc⟩ := hBc l 1 K M ι A₀ 0 (c1 fun _ => 1) one_pos tKM hA₀c.1 hA₀a (irr_one _ _)
  have UA := hUp 1 K M A₀ A hK tKM hA₀c.1 hAu hbc
  have hLocalExponentialFactor : ∀ P : Ideal Zb, P.IsMaximal → Sph A P ∧ IsUnlinkedPrincipalSeries A P {fun _ => 1} := fun P hP =>
    ⟨(UA.2.2.2.2.2.2 P).2.1 (hA₀l P hP).1, (UA.2.2.2.2.2.2 P).2.2.2.1 _ (hA₀l P hP).2⟩
  let t : G → ℂ := fun g => ι ((θ g : Ol l) : Ql l)
  let tU : G → ℂˣ := fun g => Units.map (ι.toRingHom.comp (algebraMap (Ol l) (Ql l))).toMonoidHom (θ g)
  have htU : IsHom (Gal M) tU := fun a ha b hb => by
    simp only [tU]; rw [c1_hom hθ a ha b hb, map_mul]
  have ns : da.SupercuspidalAtNonSplitPlace K A χ t P₀ := by
    refine ⟨hn₀, sc_one hGl A hP₀, hPSU P₀ hP₀ hl₀, {fun _ => 1},
      ((hLo 1 M A P₀ one_pos hM hAu).2.2.2.2.2.2.2.1 _ (hLocalExponentialFactor P₀ hP₀).2).1, fun g hg hgM => ?_⟩
    obtain ⟨h, hh, hne⟩ := hd₀ g hg hgM
    refine ⟨_, Multiset.mem_singleton_self _, fun ξ' hξ' => ⟨h, hh, ?_⟩⟩
    rw [Multiset.mem_singleton.1 hξ']
    simp only [one_mul, t]
    exact fun e => hne (Units.ext (Subtype.ext (ι.injective e)))
  obtain ⟨B, hBu, hBc', hBatt, hBinf, hBloc, hBpsi⟩ := hAiT 1 m K M σ A₀ A χ hK tKM (step_normal hs) hmem hcos
    hA₀c.1 hAu hχc.1 hbc ⟨P₀, t, ns⟩
  have key : ∃ π : Cusp K (Fin (1 * m)), π.Unitary ∧ IsUnitaryConjSelfDual π ∧ (∀ hN : m = 1 * m, IsAttachedIntegerExponent π ι e (repCastRank hN W)) ∧
      (∀ φ : Qb →+* ℂ, π.inf (rsC K φ) = ∑ j, χ.inf (rsC M (φ.comp (σ j : Qb →+* Qb)))) ∧
      (∀ P : Ideal Zb, P.IsMaximal → (Ine P ⊓ Gal K ≤ Gal M → (∀ g ∈ Gal K, Sph χ (g • P)) → Sph π P) ∧
        (Sph π P → Ine P ⊓ Gal K ≤ Gal M ∧ ∀ g ∈ Gal K, Sph χ (g • P))) ∧
      ∃ (h : K ≤ M) (hB : 0 < 1 * m) (B' : AutomorphicTensorProduct.Isob M), AutomorphicTensorProduct.Unit B' ∧ AutomorphicTensorProduct.WBC h {AutomorphicTensorProduct.cf π hB} B' ∧
        ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∉ P →
          IsUnlinkedPrincipalSeriesIsobaric B' P (∑ j, {fun g => ι ((θ ((σ j)⁻¹ * g * σ j) : Ol l) : Ql l)}) := by
    refine ⟨B, hBu, hBc' (UA.2.1 hA₀c) hχc, fun hN => ?_, fun φ => ?_, fun P hP => ⟨fun hI hχs => ?_,
      fun hsB => (hBloc P hP).2.2.2 hsB (hA₀l P hP).1⟩, ?_⟩
    · have := (hBatt l ι e θ W hχa hW hWr).2 0 (c1 fun _ => 1) hA₀a
      rwa [zero_add, tensor_trivial_eq_repCastRank] at this
    · rw [hBinf φ, hA₀i φ]
      simp [multisetSumset]
    · exact (hBloc P hP).1 hI fun g hg => ⟨(hLocalExponentialFactor _ (WeilDeligneTheory.max_smul g hP)).1, hχs g hg⟩
    · obtain ⟨h, hB, B', hB'u, hwbc, hpsi⟩ := hBpsi
      refine ⟨h, hB, B', hB'u, hwbc, fun P hP hl => ?_⟩
      have := hpsi P tU {fun _ => 1} htU (.inr fun g hg =>
        hPSU (g • P) (WeilDeligneTheory.max_smul g hP) (fun h' => hl ((nat_smul_mem g l).1 h'))) (hLocalExponentialFactor P hP).2
      simpa [tU] using this
  rw [one_mul] at key
  obtain ⟨π, hu, hc, ha, hi, hl, hp⟩ := key
  exact ⟨π, hu, hc, by simpa [repCastRank_rfl] using ha rfl, hi, hl, hp⟩

end hi
end PolarisedDeformation
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp Fixes Hecke)

noncomputable section
namespace PolarisedDeformation
namespace hi

theorem tens_comm (s t : Multiset ℂ) : AutomorphicTensorProduct.tens s t = AutomorphicTensorProduct.tens t s := by
  induction s using Multiset.induction_on with
  | empty => simp [AutomorphicTensorProduct.tens]
  | cons a s ih =>
    unfold AutomorphicTensorProduct.tens at ih ⊢
    rw [Multiset.cons_bind, ih]
    simp_rw [Multiset.map_cons]
    rw [Multiset.bind_cons]
    congr 1
    exact Multiset.map_congr rfl fun x _ => mul_comm a x

theorem multisetSumset_comm₂ (s t : Multiset ℂ) : multisetSumset s t = multisetSumset t s := by
  induction s using Multiset.induction_on with
  | empty => simp [multisetSumset]
  | cons a s ih =>
    unfold multisetSumset at ih ⊢
    rw [Multiset.cons_bind, ih]
    simp_rw [Multiset.map_cons]
    rw [Multiset.bind_cons]
    congr 1
    exact Multiset.map_congr rfl fun x _ => add_comm a x

theorem weakTensor_comm {K : Fld} [NumberField K] {A B C : AutomorphicTensorProduct.Isob K} (h : AutomorphicTensorProduct.IsWeakTensorProduct₂ A B C) : AutomorphicTensorProduct.IsWeakTensorProduct₂ B A C :=
  h.mono fun v hv => by rw [hv, tens_comm]

theorem sum_multisetSumset (S : Multiset ℂ) {c : ℕ} (T : Fin c → Multiset ℂ) :
    ∑ j, multisetSumset S (T j) = multisetSumset S (∑ j, T j) := by
  let f : Multiset ℂ →+ Multiset ℂ := ⟨⟨multisetSumset S, by simp [multisetSumset]⟩, fun t t' => by
    simp [multisetSumset, Multiset.map_add, Multiset.bind_add]⟩
  exact (map_sum f _ _).symm

theorem tame_congr_of_inertia_eq {K K' : Fld} {P : Ideal Zb} {e : ℕ} {ϑ : G → ℂˣ} (h : Ine P ⊓ Gal K = Ine P ⊓ Gal K')
    (ht : Tm K P e ϑ) : Tm K' P e ϑ := by
  unfold Tm at *; rw [← h]; exact ht

theorem frob_up {K K' : Fld} [FiniteDimensional ℚ K] [FiniteDimensional ℚ K'] (hle : K ≤ K') {P : Ideal Zb}
    [P.IsMaximal] (h : loc K P ≤ Gal K') {φ : G} (hφ : IsFrob K P φ) : IsFrob K' P φ := by
  refine ⟨h (WeilDeligneTheory.frob_loc hφ), ?_⟩
  show ∀ x : Zb, φ • x - x ^ GaloisComparison.qq K' P ∈ P
  rw [qq_eq_of_loc_le_gal hle h]
  exact hφ.2

theorem sum_single' {c : ℕ} {α : Type} (x : Fin c → α) : ∑ j, ({x j} : Multiset α) = Finset.univ.val.map x := by
  rw [Finset.sum_eq_multiset_sum, show (fun j => ({x j} : Multiset α)) = (fun a => {a}) ∘ x from rfl,
    ← Multiset.map_map, Multiset.sum_map_singleton]

end hi
end PolarisedDeformation
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp Fixes Hecke)

noncomputable section
namespace PolarisedDeformation
namespace hi

theorem exists_form_of_induced_character (hAiT : da.AiT) (hBc : K.BaseChangeExistsAlongTower) (hAt : K.At) (hUp : K.Up) (hCh : K.Ch) (hSim : K.Sim) (hLo : K.Lo)
    (hGl : BaseChangeAndInduction.Glob) (hBcC : CoprimeCyclicCuspidalBaseChange) {l m : ℕ} [Fact l.Prime] {K M : Fld} [NumberField K] [NumberField M]
    (ι : Ql l ≃+* ℂ) {σ : Fin m → G} {θ : G → (Ol l)ˣ} {ew : ℤ} (hs : Step m K M) (hmem : ∀ j, σ j ∈ Gal K)
    (hcos : ∀ g ∈ Gal K, ∃! j, (σ j)⁻¹ * g ∈ Gal M) (hθ : IsRep (Gal M) (c1 θ)) {χ : Cusp M (Fin 1)}
    (hχc : IsUnitaryConjSelfDual χ) (hχa : IsAttachedIntegerExponent χ ι ew (c1 θ))
    (hPSU : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∉ P → IsUnlinkedPrincipalSeries χ P {fun g => ι ((θ g : Ol l) : Ql l)})
    {W : Rep m (Ol l)} (hW : TensorProductLifting.IsInd K M σ θ W) {π₀ : Cusp K (Fin m)} (hπ₀u : π₀.Unitary) (hπ₀a : IsAttachedIntegerExponent π₀ ι ew W)
    {P : Ideal Zb} (hP : P.IsMaximal) (hl : (l : Zb) ∉ P) (hn : da.Nsp K M P) (hI : Ine P ⊓ Gal K ≤ Gal M)
    {φ : G} (hφ : IsFrob K P φ) (hφM : φ ∉ Gal M) {s : ℕ} (hsp : s.Prime)
    (hts : ∀ h ∈ Ine P ⊓ Gal M, θ h ^ s = 1) (hord : orderOf (GaloisComparison.qq K P : ZMod s) = m)
    (hd : ∀ g ∈ loc K P, g ∉ Gal M → ∃ h ∈ Ine P ⊓ Gal M, θ (g⁻¹ * h * g) ≠ θ h) : PSeed π₀ P := by
  intro K' _ m' π π' e' ϑ hT hloc hπu hbc hπ'c hcop he hty
  have hK : Fd K := hs.1
  have hle : K ≤ M := hs.2.2.2.1
  have hm0 : 0 < m := hs.2.2.1.pos
  obtain ⟨hK', hKK'⟩ := ke.fieldTower_isUnramifiedCMField_and_le hT hK
  have hφK' : φ ∈ Gal K' := hloc (WeilDeligneTheory.frob_loc hφ)
  have hs' : Step m K' (K' ⊔ M) := step_sup hs hK' hKK' hφK' hφM
  have : NumberField (K' ⊔ M : Fld) := hu.nf hs'.2.1
  obtain ⟨σ', hσ'1, hσ'2⟩ := cos_loc hmem hn
  have hσ'3 : ∀ j, σ' j ∈ Gal K' := fun j => hloc (hσ'1 j)
  have hcos' := cos_sup hKK' hcos hσ'2 hσ'3
  have tM : FieldTower₃ M (K' ⊔ M) := by rw [sup_comm]; exact ke.fieldTower_sup_of_towers hK hT (.single ⟨m, hs⟩)
  obtain ⟨χ', hχ'u, hbcχ⟩ := hBc l 1 M (K' ⊔ M) ι χ ew (c1 θ) one_pos tM hχc.1 hχa (irr_one _ _)
  have attχ' : IsAttachedIntegerExponent χ' ι ew (c1 θ) :=
    ((hAt l 1 M ι χ ew (c1 θ) one_pos hχc.1 hχa).1 _ χ' (hu.le_of_fieldTower₂ tM)).1 hbcχ
  have Uχ := hUp 1 M (K' ⊔ M) χ χ' hs.2.1 tM hχc.1 hχ'u hbcχ
  have hχ'c : IsUnitaryConjSelfDual χ' := Uχ.2.1 hχc
  have hPSU' : ∀ Q : Ideal Zb, Q.IsMaximal → (l : Zb) ∉ Q → IsUnlinkedPrincipalSeries χ' Q {fun g => ι ((θ g : Ol l) : Ql l)} :=
    fun Q hQ hlQ => (Uχ.2.2.2.2.2.2 Q).2.2.2.1 _ (hPSU Q hQ hlQ)
  have hθ' : IsRep (Gal (K' ⊔ M)) (c1 θ) := hu.isRep_mono (Gal_anti le_sup_right) hθ
  obtain ⟨W', hW', hW'r⟩ := ind_ex hσ'3 hcos' hθ'
  have hn' : da.Nsp K' (K' ⊔ M) P := fun g hg => by
    obtain ⟨j, hj, -⟩ := hcos' g hg
    refine ⟨σ' j, Subgroup.mem_inf.2 ⟨(Subgroup.mem_inf.1 (hσ'1 j)).1, hσ'3 j⟩, ?_⟩
    simpa using (Gal (K' ⊔ M)).inv_mem hj
  have hd' : ∀ g ∈ loc K' P, g ∉ Gal (K' ⊔ M) → ∃ h ∈ Ine P ⊓ Gal (K' ⊔ M), θ (g⁻¹ * h * g) ≠ θ h := by
    intro g hg hgM
    have hgK' := (Subgroup.mem_inf.1 hg).2
    have hgM0 : g ∉ Gal M := fun h => hgM (mem_Gal_sup.2 ⟨hgK', h⟩)
    obtain ⟨h, hh, hne⟩ := hd g (Subgroup.mem_inf.2 ⟨(Subgroup.mem_inf.1 hg).1, Gal_anti hKK' hgK'⟩) hgM0
    obtain ⟨hi, hm⟩ := Subgroup.mem_inf.1 hh
    have hK'h : h ∈ Gal K' := hloc (Subgroup.mem_inf.2 ⟨Ine_le_Dec P hi, Gal_anti hle hm⟩)
    exact ⟨h, Subgroup.mem_inf.2 ⟨hi, mem_Gal_sup.2 ⟨hK'h, hm⟩⟩, hne⟩
  obtain ⟨π₁, hπ₁u, -, hπ₁a, hπ₁i, hπ₁l, -⟩ := exists_cusp_induced_character hAiT hBc hUp hCh hSim hLo hGl ι hs' hσ'3 hcos' hθ' hχ'c
    attχ' hPSU' hP hl hn' hd' hW' hW'r
  have attπW : IsAttachedIntegerExponent π ι ew W := ((hAt l m K ι π₀ ew W hm0 hπ₀u hπ₀a).1 K' π hKK').1 hbc
  have hW0' : TensorProductLifting.IsInd K' M σ θ W := fun g hg => hW g (Gal_anti hKK' hg)
  have hW'0 : TensorProductLifting.IsInd K' M σ' θ W' := fun g hg i j => by
    rw [hW' g hg i j]
    have : (σ' i)⁻¹ * g * σ' j ∈ Gal K' :=
      (Gal K').mul_mem ((Gal K').mul_mem ((Gal K').inv_mem (hσ'3 i)) hg) (hσ'3 j)
    exact if_congr (by rw [mem_Gal_sup]; exact ⟨fun h => h.2, fun h => ⟨this, h⟩⟩) rfl rfl
  have attπW' : IsAttachedIntegerExponent π ι ew W' := IsAttachedIntegerExponent.iso attπW hW'r (ind_iso (c1_hom hθ) hW0' hW'0 hσ'2 le_rfl)
  have hππ₁ : π = π₁ := (hAt l m K' ι π₁ ew W' hm0 hπ₁u hπ₁a).2.2.2.2.2.1 π hπu attπW'
  subst hππ₁
  have hm'0 : 0 < m' := by
    rcases Nat.eq_zero_or_pos m' with h0 | h0
    · subst h0; exact absurd (Nat.coprime_zero_right m |>.1 hcop) hs.2.2.1.one_lt.ne'
    · exact h0
  obtain ⟨π'', hπ''u, hbc'⟩ := hBcC m' m K' (K' ⊔ M) π' hm'0 hs' hcop.symm hπ'c.1
  have U' := hUp m' K' (K' ⊔ M) π' π'' hK' (.single ⟨m, hs'⟩) hπ'c.1 hπ''u hbc'
  have hI' : Ine P ⊓ Gal K' ≤ Gal (K' ⊔ M) := fun x hx =>
    mem_Gal_sup.2 ⟨hx.2, hI ⟨hx.1, Gal_anti hKK' hx.2⟩⟩
  have hIeq : Ine P ⊓ Gal K' = Ine P ⊓ Gal (K' ⊔ M) :=
    le_antisymm (fun x hx => ⟨hx.1, hI' hx⟩) (fun x hx => ⟨hx.1, (mem_Gal_sup.1 hx.2).1⟩)
  have hφ' : IsFrob K' P φ := frob_up hKK' hloc hφ
  have hq' : GaloisComparison.qq K' P = GaloisComparison.qq K P := qq_eq_of_loc_le_gal hKK' hloc
  have hqM : GaloisComparison.qq (K' ⊔ M) P = GaloisComparison.qq K' P ^ m := qq_eq_pow_of_inert hs' hI' hφ' (fun h => hφM (mem_Gal_sup.1 h).2)
  obtain ⟨htm, hcopq, hordq, hpot⟩ := hty
  have hordM : orderOf (GaloisComparison.qq (K' ⊔ M) P : ZMod e') = m' := by
    rw [hqM, Nat.cast_pow, Nat.Coprime.orderOf_pow (by rw [hordq]; exact hcop.symm), hordq]
  have hty'' : IsDepthZeroSupercuspidalType π'' P e' ϑ := ((U'.2.2.2.2.2.2 P).2.2.2.2.2.2.2.1 e' ϑ ⟨htm, hcopq, hordq, hpot⟩).1
    (tame_congr_of_inertia_eq hIeq htm) hordM
  have hsc'' : IsSupercuspidalAt₂ π'' P := (hLo m' (K' ⊔ M) π'' P hm'0 hs'.2.1 hπ''u).2.2.2.2.2.2.2.2.1 e' ϑ hty''
  have hes : e'.Coprime s := by
    rw [Nat.coprime_primes he hsp]
    rintro rfl
    have hmm : m' = m := by rw [← hordq, hq', hord]
    subst hmm
    exact hs.2.2.1.one_lt.ne' (Nat.coprime_self _ |>.1 hcop)
  have ns : da.SupercuspidalAtNonSplitPlace K' π'' χ' (fun g => ι ((θ g : Ol l) : Ql l)) P := by
    refine ⟨hn', hsc'', hPSU' P hP hl, _, hty''.2.2.2, fun g hg hgM => ?_⟩
    obtain ⟨h₀, hh₀, hne⟩ := hd' g hg hgM
    refine exists_orbit_character_not_conj_stable (t := fun g => ι ((θ g : Ol l) : Ql l)) (q := GaloisComparison.qq (K' ⊔ M) P) (g := g) hes hsp.pos hm'0
      (fun h hh => hty''.1.2.2.1 h hh) ?_ ?_ ⟨h₀, hh₀, fun e => hne (Units.ext (Subtype.ext (ι.injective e)))⟩
    · intro h hh
      have : ((θ h : Ol l) : Ql l) ^ s = 1 := by
        have := congrArg (fun u : (Ol l)ˣ => ((u : Ol l) : Ql l))
          (hts h (Subgroup.mem_inf.2 ⟨(Subgroup.mem_inf.1 hh).1, (mem_Gal_sup.1 (Subgroup.mem_inf.1 hh).2).2⟩))
        simpa using this
      rw [← map_pow, this, map_one]
    · intro h hh
      obtain ⟨hi, hm⟩ := Subgroup.mem_inf.1 hh
      refine Subgroup.mem_inf.2 ⟨?_, ?_⟩
      · simpa using LocalLiftingRing.B.conj_mem_inertia₅ (P := P) ((Dec P).inv_mem (Subgroup.mem_inf.1 hg).1) hi
      · simpa using step_normal hs' g⁻¹ ((Gal K').inv_mem (Subgroup.mem_inf.1 hg).2) h hm
  obtain ⟨B, -, hBc', hBatt, hBinf, hBloc, -⟩ := hAiT m' m K' (K' ⊔ M) σ' π' π'' χ' hK' (.single ⟨m, hs'⟩)
    (step_normal hs') hσ'3 hcos' hπ'c.1 hπ''u hχ'u hbc' ⟨P, _, ns⟩
  have hwt : IsWeakTensorProduct₃ π' π B := (hBatt l ι ew θ W' attχ' hW' hW'r).1 π attπW'
  have key : ∃ A : Cusp K' (Fin (m' * m)), IsUnitaryConjSelfDual A ∧
      (∃ (h : 0 < m) (h' : 0 < m') (h'' : 0 < m' * m), AutomorphicTensorProduct.IsWeakTensorProduct₂ {AutomorphicTensorProduct.cf π h} {AutomorphicTensorProduct.cf π' h'} {AutomorphicTensorProduct.cf A h''}) ∧
      (∀ ψ, A.inf ψ = multisetSumset (π.inf ψ) (π'.inf ψ)) ∧ ∀ Q, Sph π Q → Sph π' Q → Sph A Q := by
    refine ⟨B, hBc' (U'.2.1 hπ'c) hχ'c, ?_, fun ψ => ?_, fun Q hsQ hs'Q => ?_⟩
    · obtain ⟨h, h', h'', hw⟩ := hwt
      exact ⟨h', h, h'', weakTensor_comm hw⟩
    · obtain ⟨Φ, hΦ⟩ := AutomorphicRepresentationsGL.La.ext_emb ψ
      have e1 : rsC K' Φ = ψ := RingHom.ext hΦ
      rw [← e1, hBinf Φ, sum_multisetSumset, hπ₁i Φ, multisetSumset_comm₂]
    · obtain ⟨hIQ, hχQ⟩ := (hπ₁l Q hsQ.1).2 hsQ
      refine (hBloc Q hsQ.1).1 hIQ fun g hg => ⟨?_, hχQ g hg⟩
      exact (U'.2.2.2.2.2.2 (g • Q)).2.1 (((hLo m' K' π' Q hm'0 hK' hπ'c.1).2.2.2.2.2.2.2.2.2.2 g
        (Gal_anti inf_le_left hg) hπ'c).2.1 hs'Q)
  rw [Nat.mul_comm m' m] at key
  obtain ⟨A, hAc, hAw, hAi, hAs⟩ := key
  exact ⟨A, ⟨hAc, hAw, hAi⟩, hAs⟩

end hi
end PolarisedDeformation
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp Fixes Hecke)

noncomputable section
namespace PolarisedDeformation

theorem seed (hSI : hi.SeedIn) (hAiT : da.AiT) (hBc : K.BaseChangeExistsAlongTower) (hAt : K.At) (hUp : K.Up) (hCh : K.Ch)
    (hSim : K.Sim) (hLo : K.Lo) (hGl : BaseChangeAndInduction.Glob) (hBcC : hi.CoprimeCyclicCuspidalBaseChange) (hKI : hi.KillI) : Seed := by
  intro m K _ T s θ hm hm2 hK hR hTne hT
  obtain ⟨M₀, σ, l₀, _, ι₀, θ₀, w, hs, hmem, hcos, hθr, polarization_condition, hl₀, hwts, hTP⟩ :=
    hSI m K T s θ hm hm2 hK hR hTne hT
  have : NumberField M₀ := hu.nf hs.2.1
  obtain ⟨χ₀, hχc, hχa, hχi, hχl, -⟩ :=
    hCh l₀ M₀ ι₀ (hf m) θ₀ w hs.2.1 hθr polarization_condition (fun P hP hl => (hl₀ P hP hl).2.2)
  have hPSU : ∀ P : Ideal Zb, P.IsMaximal → (l₀ : Zb) ∉ P →
      IsUnlinkedPrincipalSeries χ₀ P {fun g => ι₀ ((θ₀ g : Ol l₀) : Ql l₀)} := fun P hP hl => (hχl P hP).1 hl
  obtain ⟨W₀, hW, hWr⟩ := hi.ind_ex hmem hcos hθr
  have hTm : ∀ P ∈ T, P.IsMaximal := hR.1
  obtain ⟨P₀, hP₀⟩ := hTne
  obtain ⟨hn0, -, hl0, -, -, hd0, -⟩ := hTP P₀ hP₀
  obtain ⟨π₀, hu, hc, ha, hinf, hloc, hB⟩ := hi.exists_cusp_induced_character hAiT hBc hUp hCh hSim hLo hGl ι₀ hs hmem hcos hθr hχc hχa
    hPSU (hTm P₀ hP₀) hl0 hn0 hd0 hW hWr
  have tKM : FieldTower₃ K M₀ := .single ⟨m, hs⟩
  obtain ⟨hKM, hBpos, B', hB'u, hwbc, hpsi⟩ := hB
  refine ⟨π₀, ⟨hc, ?_⟩, fun P hP => ⟨?_, ?_⟩, ?_⟩
  · refine (kb.weight_zero_iff_arith_progression_one π₀).2 fun ψ => ?_
    obtain ⟨Φ, hΦ⟩ := AutomorphicRepresentationsGL.La.ext_emb ψ
    have e1 : rsC K Φ = ψ := RingHom.ext hΦ
    have hχi' : ∀ φ : Qb →+* ℂ, χ₀.inf (rsC M₀ φ) = {((hf m - w (ι₀.symm.toRingHom.comp φ) : ℤ) : ℂ)} :=
      fun φ => by have := hχi (ι₀.symm.toRingHom.comp φ); rwa [hi.ring_symm] at this
    rw [← e1, hinf Φ]
    simp_rw [hχi']
    rw [hi.sum_single', hwts Φ]
  · obtain ⟨-, -, htm, hcopP, hordP⟩ := hT P hP
    obtain ⟨-, hI, hl, -, -, -, hrel⟩ := hTP P hP
    refine ⟨htm, hcopP, hordP, M₀, inferInstance, hKM, hBpos, B', tKM, hI, hB'u, hwbc,
      hi.psi_congr (hpsi P (hTm P hP) hl) ?_⟩
    rw [hi.sum_single']
    exact hrel.mono fun a _ b _ h g hg => h g ⟨hg.1, Gal_anti hs.2.2.2.1 hg.2⟩
  · obtain ⟨hn, hI, hl, ⟨φ, hφ, hφM⟩, hts, hd, -⟩ := hTP P hP
    exact hi.exists_form_of_induced_character hAiT hBc hAt hUp hCh hSim hLo hGl hBcC ι₀ hs hmem hcos hθr hχc hχa hPSU hW hu ha
      (hTm P hP) hl hn hI hφ hφM (hT P hP).2.1 hts (hT P hP).2.2.2.2 hd
  · obtain ⟨Bf, hBf⟩ := (hLo m K π₀ P₀ hm.pos hK hu).2.2.1
    let U : Set (Ideal Zb) := {P | P.IsMaximal ∧ ¬ Off Bf P ∧ ¬ Sph π₀ P ∧ (l₀ : Zb) ∉ P}
    obtain ⟨N, hN1, hN2, hN⟩ := hKI m K π₀ U Bf hK hu (fun P hP => hP.2.1)
      (fun P hP => ⟨M₀, inferInstance, hKM, hBpos, B', _, tKM, hB'u, hwbc, hpsi P hP.1 hP.2.2.2⟩)
    refine ⟨N, hN1, hN2, fun K' _ π' hT' hu' hbc P hP hPD hlocN => ?_⟩
    have UP := ((hUp m K K' π₀ π' hK hT' hu hu' hbc).2.2.2.2.2.2 P).2.1
    by_cases hsph : Sph π₀ P
    · exact UP hsph
    by_cases hl : (l₀ : Zb) ∈ P
    · exfalso
      apply hsph
      refine (hloc P hP).1 (fun x hx => (hl₀ P hP hl).1 ⟨Ine_le_Dec P hx.1, hx.2⟩) fun g hg => ?_
      have hgP := WeilDeligneTheory.max_smul g hP
      have hlg : (l₀ : Zb) ∈ g • P := (hi.nat_smul_mem g l₀).2 hl
      exact ((hχl (g • P) hgP).2 hlg).2 (hl₀ (g • P) hgP hlg).2.1
    · exact hN K' π' hT' hu' hbc P ⟨hP, fun hoff => hsph (hBf P hP hoff), hsph, hl⟩ hlocN

end PolarisedDeformation
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp Fixes Hecke)

noncomputable section
namespace PolarisedDeformation
namespace b4
variable {l m : ℕ} [Fact l.Prime]

theorem rep_mono {H H' : Subgroup G} {ρ : Rep m (Ol l)} (h : IsRep H ρ) (le : H' ≤ H) : IsRep H' ρ :=
  ⟨fun a ha b hb => h.1 a (le ha) b (le hb), h.2.mono fun _ a => le a⟩

theorem unlinkedPrincipalSeries_character_eq_on_inertia {M : Fld} [NumberField M] {χ : Cusp M (Fin 1)} {Q : Ideal Zb} {t u : G → ℂ}
    (h : IsUnlinkedPrincipalSeries χ Q {t}) (h' : IsUnlinkedPrincipalSeries χ Q {u}) : ∀ g ∈ Ine Q ⊓ Gal M, t g = u g := by
  obtain ⟨hP, Y, h1, -, r⟩ := h
  obtain ⟨hP', Y', h1', -, r'⟩ := h'
  have e : Y = Y' := Multiset.map_injective BaseChangeAndInduction.charClass_injective (h1.symm.trans h1')
  subst e
  obtain ⟨a, rfl⟩ := Multiset.card_eq_one.1 (by simpa using Multiset.card_eq_card_of_rel r)
  obtain ⟨b, hb, ha⟩ := Multiset.exists_mem_of_rel_of_mem r (Multiset.mem_singleton_self a)
  obtain ⟨b', hb', ha'⟩ := Multiset.exists_mem_of_rel_of_mem r' (Multiset.mem_singleton_self a)
  obtain rfl := Multiset.mem_singleton.1 hb
  obtain rfl := Multiset.mem_singleton.1 hb'
  exact fun g hg => (ha g hg).symm.trans (ha' g hg)

theorem hom_conj {H : Subgroup G} {θ : G → (Ol l)ˣ} (hθ : IsHom H θ) {u z : G} (hu : u ∈ H) (hz : z ∈ H) :
    θ (u⁻¹ * z * u) = θ z := by
  rw [hθ _ (H.mul_mem (H.inv_mem hu) hz) _ hu, hθ _ (H.inv_mem hu) _ hz, hi.hom_inv hθ hu]
  rw [mul_comm (θ u)⁻¹, mul_assoc, inv_mul_cancel, mul_one]

theorem charpoly_of_iso {H : Subgroup G} {r r' : Rep m (Ql l)} (h : Iso H r r') :
    ∀ g ∈ H, (r g).val.charpoly = (r' g).val.charpoly := fun g hg => by
  obtain ⟨X, hX⟩ := h
  rw [hX g hg, Units.val_mul, Units.val_mul, Matrix.coe_units_inv]
  exact (Matrix.charpoly_units_conj X (r g).val).symm

end b4
end PolarisedDeformation
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp Fixes Hecke)

noncomputable section
namespace PolarisedDeformation
namespace b4

structure InitialCharacterData (m : ℕ) (K M₀ : Fld) (T : Finset (Ideal Zb)) (s : Ideal Zb → ℕ) (θ : Ideal Zb → G → ℂˣ)
    (σ : Fin m → G) (l₀ : ℕ) [Fact l₀.Prime] (ι₀ : Ql l₀ ≃+* ℂ) (θ₀ : G → (Ol l₀)ˣ)
    (w : (Qb →+* Ql l₀) → ℤ) : Prop where
  hs : Step m K M₀
  mem : ∀ j, σ j ∈ Gal K
  cos : ∀ g ∈ Gal K, ∃! j, (σ j)⁻¹ * g ∈ Gal M₀
  θr : IsRep (Gal M₀) (c1 θ₀)
  pol : ∀ s' ∈ Gal (kp M₀), s' ∉ Gal M₀ → ∀ g ∈ Gal M₀,
      eps l₀ g ^ (2 * hf m) * (((θ₀ g : Ol l₀) : Ql l₀) * ((θ₀ (s' * g * s'⁻¹) : Ol l₀) : Ql l₀)) = 1
  ell : ∀ P : Ideal Zb, P.IsMaximal → (l₀ : Zb) ∈ P → loc K P ≤ Gal M₀ ∧ PadicHodge.D.cris 1 l₀ M₀ P (c1 θ₀) ∧
      PadicHodge.D.dR 1 l₀ M₀ P (c1 θ₀) fun j => {w j}
  wts : ∀ φ : Qb →+* ℂ, (Finset.univ.val.map fun j =>
      ((hf m - w (ι₀.symm.toRingHom.comp (φ.comp (σ j : Qb →+* Qb))) : ℤ) : ℂ)) = apM m 1
  tp : ∀ P ∈ T, da.Nsp K M₀ P ∧ Ine P ⊓ Gal K ≤ Gal M₀ ∧ (l₀ : Zb) ∉ P ∧ (∃ φ, IsFrob K P φ ∧ φ ∉ Gal M₀) ∧
      (∀ h ∈ Ine P ⊓ Gal M₀, θ₀ h ^ s P = 1) ∧
      (∀ g ∈ loc K P, g ∉ Gal M₀ → ∃ h ∈ Ine P ⊓ Gal M₀, θ₀ (g⁻¹ * h * g) ≠ θ₀ h) ∧
      Multiset.Rel (fun ξ ξ' => ∀ g ∈ Ine P ⊓ Gal K, ξ g = ξ' g)
        (Finset.univ.val.map fun j g => ι₀ ((θ₀ ((σ j)⁻¹ * g * σ j) : Ol l₀) : Ql l₀))
        (charPowerOrbit m (GaloisComparison.qq K P) (θ P))

def IsInductionUnramifiedAt {l₀ : ℕ} [Fact l₀.Prime] (θ₀ : G → (Ol l₀)ˣ) (M₀ F : Fld) (P : Ideal Zb) : Prop :=
  Ine P ⊓ Gal F ≤ Gal M₀ ∧ ∀ g ∈ Gal F, (l₀ : Zb) ∉ P → ∀ h ∈ Ine (g • P) ⊓ Gal F, h ∈ Gal M₀ → θ₀ h = 1

variable {m : ℕ} {K M₀ : Fld} {T : Finset (Ideal Zb)} {s : Ideal Zb → ℕ} {θ : Ideal Zb → G → ℂˣ}
  {σ : Fin m → G} {l₀ : ℕ} [Fact l₀.Prime] {ι₀ : Ql l₀ ≃+* ℂ} {θ₀ : G → (Ol l₀)ˣ}
  {w : (Qb →+* Ql l₀) → ℤ}

theorem rel_conj (d : InitialCharacterData m K M₀ T s θ σ l₀ ι₀ θ₀ w) {Q : Ideal Zb} (hQ : Q ∈ T) {x : G} (hx : x ∈ Gal M₀)
    {N : Fld} (hN : Gal N ≤ Gal M₀) {σ' : Fin m → G} (h2 : ∀ j, (σ j)⁻¹ * σ' j ∈ Gal M₀)
    (hxK : x ∈ Gal K) {q : ℕ} {ϑ : G → ℂˣ} (hq : q = GaloisComparison.qq K Q) (hϑ : ϑ = θ Q) :
    Multiset.Rel (fun ξ ξ' => ∀ g ∈ Ine (x • Q) ⊓ Gal N, ξ g = ξ' g)
      (∑ j, {fun g => ι₀ ((θ₀ ((σ' j)⁻¹ * g * σ' j) : Ol l₀) : Ql l₀)})
      (charPowerOrbit m q fun y => ϑ (x⁻¹ * y * x) ^ (if x ∈ Gal K then 1 else -1 : ℤ)) := by
  subst hq hϑ
  have hrel := (d.tp Q hQ).2.2.2.2.2.2
  have nor := hi.step_normal d.hs
  have le := Gal_anti d.hs.2.2.2.1
  have hθ := hi.c1_hom d.θr
  rw [hi.sum_single']
  have e : charPowerOrbit m (GaloisComparison.qq K Q) (fun y => θ Q (x⁻¹ * y * x) ^ (if x ∈ Gal K then 1 else -1 : ℤ)) =
      (charPowerOrbit m (GaloisComparison.qq K Q) (θ Q)).map fun f g => f (x⁻¹ * g * x) := by
    simp only [charPowerOrbit, Multiset.map_map, if_pos hxK, zpow_one, Function.comp_def]
  rw [e, Multiset.rel_map_right, Multiset.rel_map_left]
  rw [Multiset.rel_map_left] at hrel
  refine hrel.mono fun j _ f _ h g hg => ?_
  have gM := hN hg.2
  have g₀ : x⁻¹ * g * x ∈ Ine Q ⊓ Gal K :=
    Subgroup.mem_inf.2 ⟨mem_Ine_smul.1 hg.1, mul_mem (mul_mem (inv_mem hxK) (le gM)) hxK⟩
  have hj := d.mem j
  beta_reduce
  rw [← h _ g₀]
  beta_reduce
  congr 3
  have zM : (σ j)⁻¹ * g * σ j ∈ Gal M₀ := by simpa using nor _ (inv_mem hj) _ gM
  have vM : (σ j)⁻¹ * x * σ j ∈ Gal M₀ := by simpa using nor _ (inv_mem hj) _ hx
  have e1 : (σ' j)⁻¹ * g * σ' j = ((σ j)⁻¹ * σ' j)⁻¹ * ((σ j)⁻¹ * g * σ j) * ((σ j)⁻¹ * σ' j) := by group
  have e2 : (σ j)⁻¹ * (x⁻¹ * g * x) * σ j = ((σ j)⁻¹ * x * σ j)⁻¹ * ((σ j)⁻¹ * g * σ j) * ((σ j)⁻¹ * x * σ j) := by
    group
  rw [e1, e2, hom_conj hθ (h2 j) zM, hom_conj hθ vM zM]

section
variable {F : Fld}

theorem sph_iff (hLo : PolarisedDeformation.K.Lo) [NumberField (F ⊔ M₀ : Fld)] [NumberField F] (hM : Fd (F ⊔ M₀)) {χ : Cusp (F ⊔ M₀ : Fld) (Fin 1)}
    (cχ : IsUnitaryConjSelfDual χ) (hPSU : ∀ P : Ideal Zb, P.IsMaximal → (l₀ : Zb) ∉ P → IsUnlinkedPrincipalSeries χ P {fun g => ι₀ ((θ₀ g : Ol l₀) : Ql l₀)})
    (hS : ∀ P : Ideal Zb, P.IsMaximal → (l₀ : Zb) ∈ P → Sph χ P) {A : Cusp F (Fin m)}
    (hloc : ∀ P : Ideal Zb, P.IsMaximal → (Ine P ⊓ Gal F ≤ Gal (F ⊔ M₀) → (∀ g ∈ Gal F, Sph χ (g • P)) → Sph A P) ∧
      (Sph A P → Ine P ⊓ Gal F ≤ Gal (F ⊔ M₀) ∧ ∀ g ∈ Gal F, Sph χ (g • P))) :
    ∀ P : Ideal Zb, P.IsMaximal → (Sph A P ↔ IsInductionUnramifiedAt θ₀ M₀ F P) := by
  intro P hP
  have lo := fun Q => (hLo 1 (F ⊔ M₀ : Fld) χ Q one_pos hM cχ.1).2.2.2.1
  constructor
  · intro h
    obtain ⟨hI, hs⟩ := (hloc P hP).2 h
    refine ⟨fun x hx => (mem_Gal_sup.1 (hI hx)).2, fun g hg hl y hy hyM => ?_⟩
    have hgP := WeilDeligneTheory.max_smul g hP
    have a := (lo (g • P)).1 (hs g hg)
    have b := hPSU (g • P) hgP (fun z => hl ((hi.nat_smul_mem g l₀).1 z))
    have c := unlinkedPrincipalSeries_character_eq_on_inertia b (by simpa using a) y ⟨hy.1, mem_Gal_sup.2 ⟨hy.2, hyM⟩⟩
    exact Units.ext (Subtype.ext (ι₀.injective (by simpa using c)))
  · rintro ⟨h1, h2⟩
    refine (hloc P hP).1 (fun x hx => mem_Gal_sup.2 ⟨hx.2, h1 hx⟩) fun g hg => ?_
    have hgP := WeilDeligneTheory.max_smul g hP
    by_cases hl : (l₀ : Zb) ∈ P
    · exact hS _ hgP ((hi.nat_smul_mem g l₀).2 hl)
    · refine (lo _).2 (kb.isUnlinkedPrincipalSeries_of_rel (hPSU _ hgP (fun z => hl ((hi.nat_smul_mem g l₀).1 z))) ?_)
      rw [Multiset.replicate_one]
      refine Multiset.Rel.cons (fun y hy => ?_) .zero
      have := h2 g hg hl y ⟨hy.1, (mem_Gal_sup.1 hy.2).1⟩ (mem_Gal_sup.1 hy.2).2
      simp [this]

theorem inductionUnramified_mono {K' : Fld} (h : K' ≤ F) {P : Ideal Zb} (hu : IsInductionUnramifiedAt θ₀ M₀ K' P) : IsInductionUnramifiedAt θ₀ M₀ F P :=
  ⟨fun _ a => hu.1 ⟨a.1, Gal_anti h a.2⟩, fun g hg hl y hy hyM =>
    hu.2 g (Gal_anti h hg) hl y ⟨hy.1, Gal_anti h hy.2⟩ hyM⟩

end

end b4
end PolarisedDeformation
end
end
