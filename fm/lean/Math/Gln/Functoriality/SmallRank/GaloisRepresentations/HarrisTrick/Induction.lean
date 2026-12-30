import Gln.Functoriality.SmallRank.GaloisRepresentations.HarrisTrick.TensorPolarisation
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalLiftingRings.Statement
import Gln.Functoriality.SmallRank.GaloisRepresentations.PotentialAutomorphy.PolarizationCharacters
import Gln.Functoriality.SmallRank.GaloisRepresentations.Automorphy.LocalGlobalCompatibility
import Gln.Functoriality.SmallRank.GaloisRepresentations.HarrisTrick.Statement
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp Fixes Hecke)

noncomputable section
namespace PolarisedDeformation
namespace hi
variable {c : ℕ} {L M Mt L₂ : Fld} {σ : Fin c → G}

theorem le2 (har : HarrisFields c L M Mt L₂ σ) : L ≤ L₂ :=
  har.two.elim (fun ⟨e, _⟩ => e ▸ le_rfl) (fun ⟨s, _⟩ => hu.step_le s)

theorem tower_of_harrisField (har : HarrisFields c L M Mt L₂ σ) : FieldTower₃ L L₂ :=
  har.two.elim (fun ⟨e, _⟩ => e ▸ .refl) (fun ⟨s, _⟩ => .single ⟨2, s⟩)

theorem tower_of_harrisField₂ (har : HarrisFields c L M Mt L₂ σ) : FieldTower₃ M Mt :=
  har.two.elim (fun ⟨_, e⟩ => e ▸ .refl) (fun ⟨_, s⟩ => .single ⟨2, s⟩)

theorem fd2 (har : HarrisFields c L M Mt L₂ σ) : Fd L₂ :=
  har.two.elim (fun ⟨e, _⟩ => e ▸ har.fdL) (fun ⟨s, _⟩ => s.2.1)

theorem harrisFields_mem_gal_top_iff (har : HarrisFields c L M Mt L₂ σ) {g : G} (hg : g ∈ Gal L₂) : g ∈ Gal Mt ↔ g ∈ Gal M := by
  rw [har.cap]; exact ⟨fun h => (Subgroup.mem_inf.1 h).1, fun h => Subgroup.mem_inf.2 ⟨h, hg⟩⟩

theorem harrisFields_existsUnique_coset (har : HarrisFields c L M Mt L₂ σ) : ∀ g ∈ Gal L₂, ∃! j, (σ j)⁻¹ * g ∈ Gal Mt := by
  intro g hg
  have m2 : ∀ j, (σ j)⁻¹ * g ∈ Gal L₂ := fun j => (Gal L₂).mul_mem ((Gal L₂).inv_mem (har.mem j).1) hg
  obtain ⟨j, hj, hu⟩ := har.rep g (Gal_anti (le2 har) hg)
  exact ⟨j, (harrisFields_mem_gal_top_iff har (m2 j)).2 hj, fun j' hj' => hu j' ((harrisFields_mem_gal_top_iff har (m2 j')).1 hj')⟩

theorem harrisFields_isInduced_intermediate {l : ℕ} [Fact l.Prime] (har : HarrisFields c L M Mt L₂ σ) {θ : G → (Ol l)ˣ} {W : Rep c (Ol l)}
    (hW : TensorProductLifting.IsInd L M σ θ W) : TensorProductLifting.IsInd L₂ Mt σ θ W := by
  intro g hg i j
  rw [hW g (Gal_anti (le2 har) hg) i j]
  have : (σ i)⁻¹ * g * σ j ∈ Gal L₂ :=
    (Gal L₂).mul_mem ((Gal L₂).mul_mem ((Gal L₂).inv_mem (har.mem i).1) hg) (har.mem j).1
  exact if_congr (harrisFields_mem_gal_top_iff har this).symm rfl rfl

theorem nsp {l : ℕ} [Fact l.Prime] (har : HarrisFields c L M Mt L₂ σ) {θ : G → (Ol l)ˣ} {P : Ideal Zb}
    (hw : Wild L M Mt L₂ σ θ P) : da.Nsp L₂ Mt P := by
  intro g hg
  obtain ⟨j, hj, -⟩ := harrisFields_existsUnique_coset har g hg
  obtain ⟨h, hh, hjh⟩ := hw.2.1 j
  have h2 : h ∈ Gal L₂ := hw.1 hh
  have hm : (σ j)⁻¹ * h ∈ Gal Mt :=
    (harrisFields_mem_gal_top_iff har ((Gal L₂).mul_mem ((Gal L₂).inv_mem (har.mem j).1) h2)).2 hjh
  refine ⟨h, Subgroup.mem_inf.2 ⟨(Subgroup.mem_inf.1 hh).1, h2⟩, ?_⟩
  have := (Gal Mt).mul_mem ((Gal Mt).inv_mem hj) hm
  simpa [mul_assoc] using this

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
variable {c : ℕ} {L M Mt L₂ : Fld} {σ : Fin c → G}

theorem dist_core {e₀ p : ℕ} (hcop : e₀.Coprime p) (hp : 0 < p) {u u' a b : ℂ} (hu : u ^ e₀ = 1)
    (hu' : u' ^ e₀ = 1) (ha : a ^ p = 1) (hb : b ^ p = 1) (h : u * a = u' * b) : a = b := by
  have hb0 : b ≠ 0 := fun h0 => by rw [h0, zero_pow hp.ne'] at hb; exact zero_ne_one hb
  have h1 : a ^ e₀ = b ^ e₀ := by
    have := congrArg (· ^ e₀) h
    simp only [mul_pow, hu, hu', one_mul] at this
    exact this
  have x1 : (a * b⁻¹) ^ e₀ = 1 := by rw [mul_pow, inv_pow, h1, mul_inv_cancel₀ (pow_ne_zero _ hb0)]
  have x2 : (a * b⁻¹) ^ p = 1 := by rw [mul_pow, inv_pow, ha, hb, inv_one, one_mul]
  have : (a * b⁻¹) ^ (e₀.gcd p) = 1 := pow_gcd_eq_one.2 ⟨x1, x2⟩
  rw [hcop.gcd_eq_one, pow_one] at this
  exact (mul_inv_eq_one₀ hb0).1 this

theorem exists_orbit_character_not_conj_stable {H : Subgroup G} {e₀ p n q : ℕ} (hcop : e₀.Coprime p) (hp : 0 < p) (hn : 0 < n) {ϑ : G → ℂˣ}
    {t : G → ℂ} (hϑ : ∀ h ∈ H, ϑ h ^ e₀ = 1) (ht : ∀ h ∈ H, t h ^ p = 1) {g : G}
    (hgn : ∀ h ∈ H, g⁻¹ * h * g ∈ H) (hw : ∃ h ∈ H, t (g⁻¹ * h * g) ≠ t h) :
    ∃ ξ ∈ charPowerOrbit n q ϑ, ∀ ξ' ∈ charPowerOrbit n q ϑ, ∃ h ∈ H, ξ h * t (g⁻¹ * h * g) ≠ ξ' h * t h := by
  obtain ⟨h₀, h₀H, hne⟩ := hw
  have key : ∀ j : ℕ, ((ϑ h₀ ^ q ^ j : ℂˣ) : ℂ) ^ e₀ = 1 := fun j => by
    rw [← Units.val_pow_eq_pow_val, ← pow_mul, mul_comm, pow_mul, hϑ h₀ h₀H, one_pow, Units.val_one]
  refine ⟨fun g => ((ϑ g ^ q ^ 0 : ℂˣ) : ℂ), Multiset.mem_map.2 ⟨0, Multiset.mem_range.2 hn, rfl⟩,
    fun ξ' hξ' => ?_⟩
  obtain ⟨j, -, rfl⟩ := Multiset.mem_map.1 hξ'
  exact ⟨h₀, h₀H, fun e => hne (dist_core hcop hp (key 0) (key j) (ht _ (hgn h₀ h₀H)) (ht h₀ h₀H) e)⟩

theorem nonStable_of_isUnlinkedPrincipalSeries {l : ℕ} [Fact l.Prime] (har : HarrisFields c L M Mt L₂ σ) {θ : G → (Ol l)ˣ} {P : Ideal Zb}
    (hP : P.IsMaximal) (hw : Wild L M Mt L₂ σ θ P) [NumberField Mt] {n : ℕ} (hn : 0 < n)
    {A₁ : Cusp Mt (Fin n)} {χ₁ : Cusp Mt (Fin 1)} (ι : Ql l ≃+* ℂ) {e₀ : ℕ} {ϑ : G → ℂˣ}
    (hty : IsDepthZeroSupercuspidalType A₁ P e₀ ϑ) (hsc : IsSupercuspidalAt₂ A₁ P) (hpsu : IsUnlinkedPrincipalSeries χ₁ P {fun g => ι ((θ g : Ol l) : Ql l)}) :
    da.SupercuspidalAtNonSplitPlace L₂ A₁ χ₁ (fun g => ι ((θ g : Ol l) : Ql l)) P := by
  obtain ⟨p, hp, hpP, -, hθp, hθ⟩ := hw.2.2
  refine ⟨nsp har hw, hsc, hpsu, _, hty.2.2.2, fun g hg hgt => ?_⟩
  have hcop : e₀.Coprime p := Nat.Coprime.coprime_dvd_right (prime_dvd_qq₂ hP hp hpP) hty.2.1
  have hgL : g ∈ Gal L := Gal_anti (le2 har) (Subgroup.mem_inf.1 hg).2
  refine exists_orbit_character_not_conj_stable (t := fun g => ι ((θ g : Ol l) : Ql l)) (q := GaloisComparison.qq Mt P) (g := g) hcop hp.pos hn
    (fun h hh => hty.1.2.2.1 h hh) ?_ ?_ ?_
  · intro h hh
    have : ((θ h : Ol l) : Ql l) ^ p = 1 := by
      have := congrArg (fun u : (Ol l)ˣ => ((u : Ol l) : Ql l)) (hθp h hh)
      simpa using this
    rw [← map_pow, this, map_one]
  · intro h hh
    obtain ⟨hi, hm⟩ := Subgroup.mem_inf.1 hh
    refine Subgroup.mem_inf.2 ⟨?_, ?_⟩
    · simpa using LocalLiftingRing.B.conj_mem_inertia₅ (P := P) ((Dec P).inv_mem (Subgroup.mem_inf.1 hg).1) hi
    · simpa using har.nor g⁻¹ ((Gal (kp L)).inv_mem (Gal_anti inf_le_left hgL)) h hm
  · have hg' : g⁻¹ ∈ loc L P :=
      Subgroup.mem_inf.2 ⟨(Dec P).inv_mem (Subgroup.mem_inf.1 hg).1, (Gal L).inv_mem hgL⟩
    have hgM : g⁻¹ ∉ Gal M := fun h => hgt ((harrisFields_mem_gal_top_iff har (Subgroup.mem_inf.1 hg).2).2
      (by simpa using (Gal M).inv_mem h))
    obtain ⟨h, hh, hne⟩ := hθ g⁻¹ hg' hgM
    refine ⟨h, hh, fun e => hne ?_⟩
    simp only [inv_inv]
    exact Units.ext (Subtype.ext (ι.injective e))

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

theorem core (hAiT : da.AiT) (hBc : K.BaseChangeExistsAlongTower) (hAt : K.At) (hUp : K.Up) (hLo : K.Lo)
    {l n c e : ℕ} [Fact l.Prime] {L M Mt L₂ : Fld} [NumberField L] [NumberField M] [NumberField L₂]
    [NumberField Mt] {σ : Fin c → G} {ι : Ql l ≃+* ℂ} {e' : ℕ} {w : Fin c → ℤ} {D U : Set (Ideal Zb)}
    {θ : G → (Ol l)ˣ} {W : Rep c (Ol l)} {χ : Cusp M (Fin 1)} {A : Cusp L (Fin n)} {ρ : Rep n (Ol l)}
    (har : HarrisFields c L M Mt L₂ σ) (fil : Fil L M Mt L₂ σ ι e' w D θ W χ) (hn1 : 1 < n) (hD : IsSplitPlaceSetAwayFromEll l L D)
    (hTwo : Two D ∅) (hcsd : IsUnitaryConjSelfDual A) (hatt : IsAttachedIntegerExponent A ι e ρ) (hee : (e + e' : ℤ) = hf (n * c))
    (hinf : ∀ φ, multisetSumset (A.inf φ) (Finset.univ.val.map fun j => ((e' - w j : ℤ) : ℂ)) = apM (n * c) 1)
    (hU : IsSplitPlaceSetAwayFromEll l L U) (hDU : Disjoint D U) (hU' : ∀ P ∈ U, loc L P ≤ Gal Mt ∧ HasIwahoriFixedVector A P)
    (hsph : ∀ P : Ideal Zb, P.IsMaximal → P ∉ D → P ∉ U → Sph A P)
    (hDp : ∀ P ∈ D, TyM A l Mt P ∧ Irr (loc Mt P) (gen ρ) ∧ Irr (loc L P) (gen (tn ρ W))) :
    ∃ B : Cusp L₂ (Fin (n * c)), B.Unitary ∧ IsUnitaryConjSelfDual B ∧ B.Wt 0 ∧ IsAttachedIntegerExponent B ι (hf (n * c)) (tn ρ W) ∧
      ∀ P : Ideal Zb, P.IsMaximal → (P ∉ D → P ∉ U → Sph B P) ∧ (P ∈ D → IsSupercuspidalAt₂ B P) ∧
        (P ∈ U → ∀ s (b : Fin s → ℕ), HasParahoricFixedVector A P b → HasParahoricFixedVector B P fun j => c * b j) := by
  have hn0 : 0 < n := by omega
  have fdL := har.fdL
  have fd2' := fd2 har
  have finiteDimensional_Mt := hu.harrisFields_isUnramifiedCMField har
  have t12 := tower_of_harrisField har
  have t2 : FieldTower₃ L₂ Mt := hu.tower_of_odd_steps har.twr
  have tLM := hu.harrisFields_fieldTower har
  have tM := tower_of_harrisField₂ har
  have hle2 := le2 har
  have hkp : ∀ g ∈ Gal L₂, g ∈ Gal (kp L) := fun g hg => Gal_anti inf_le_left (Gal_anti hle2 hg)
  obtain ⟨P₁, hP₁, -⟩ := hTwo
  have hAu : A.Unitary := hcsd.1
  have irrMt : Irr (Gal Mt) (gen ρ) := hu.irr_mono inf_le_right (hDp P₁ hP₁).2.1
  have irr2 : Irr (Gal L₂) (gen ρ) := hu.irr_mono (Gal_anti (hu.le_of_fieldTower₂ t2)) irrMt
  obtain ⟨A₀, hA₀u, hbc0⟩ := hBc l n L L₂ ι A e ρ hn0 t12 hAu hatt irr2
  have AtA := hAt l n L ι A e ρ hn0 hAu hatt
  have att0 : IsAttachedIntegerExponent A₀ ι e ρ := (AtA.1 L₂ A₀ hle2).1 hbc0
  obtain ⟨A₁, hA₁u, hbc1⟩ := hBc l n L Mt ι A e ρ hn0 tLM hAu hatt irrMt
  have att1 : IsAttachedIntegerExponent A₁ ι e ρ := (AtA.1 Mt A₁ (hu.le_of_fieldTower₂ tLM)).1 hbc1
  have hbc01 : IsWeakBaseChangeOf A₀ A₁ := ((hAt l n L₂ ι A₀ e ρ hn0 hA₀u att0).1 Mt A₁ (hu.le_of_fieldTower₂ t2)).2 att1
  obtain ⟨χ₁, hχ₁u, hbcχ⟩ := hBc l 1 M Mt ι χ e' (c1 θ) one_pos tM fil.conjSelfDual₂.1 fil.att (irr_one _ _)
  have attχ : IsAttachedIntegerExponent χ₁ ι e' (c1 θ) :=
    ((hAt l 1 M ι χ e' (c1 θ) one_pos fil.conjSelfDual₂.1 fil.att).1 Mt χ₁ (hu.le_of_fieldTower₂ tM)).1 hbcχ
  have UA0 := hUp n L L₂ A A₀ fdL t12 hAu hA₀u hbc0
  have UA1 := hUp n L Mt A A₁ fdL tLM hAu hA₁u hbc1
  have Uχ := hUp 1 M Mt χ χ₁ har.fdM tM fil.conjSelfDual₂.1 hχ₁u hbcχ
  have ns : ∀ P ∈ D, da.SupercuspidalAtNonSplitPlace L₂ A₁ χ₁ (fun g => ι ((θ g : Ol l) : Ql l)) P := by
    intro P hP
    have hPm := hD.max P hP
    obtain ⟨e₀, ϑ, -, hty, htm, hord⟩ := (hDp P hP).1
    have hty1 := ((UA1.2.2.2.2.2.2 P).2.2.2.2.2.2.2.1 e₀ ϑ hty).1 htm hord
    exact nonStable_of_isUnlinkedPrincipalSeries har hPm (fil.wild P hP) hn0 ι hty1
      ((hLo n Mt A₁ P hn0 finiteDimensional_Mt hA₁u).2.2.2.2.2.2.2.2.1 e₀ ϑ hty1)
      ((Uχ.2.2.2.2.2.2 P).2.2.2.1 _ (fil.auxiliary_property P hPm (hD.ne P hP)))
  obtain ⟨B, hBu, hBcsd, hBatt, hBinf, hBloc, -⟩ := hAiT n c L₂ Mt σ A₀ A₁ χ₁ fd2' t2
    (fun g hg h hh => har.nor g (hkp g hg) h hh) (fun j => (har.mem j).1) (harrisFields_existsUnique_coset har) hA₀u hA₁u hχ₁u
    hbc01 ⟨P₁, _, ns P₁ hP₁⟩
  have attB : IsAttachedIntegerExponent B ι (hf (n * c)) (tn ρ W) := by
    have := (hBatt l ι e' θ W attχ (harrisFields_isInduced_intermediate har fil.ind) (hu.isRep_mono (Gal_anti hle2) fil.rep)).2 e ρ att0
    rwa [hee] at this
  have hwt : B.Wt 0 := by
    refine (kb.weight_zero_iff_arith_progression_one B).2 fun φ => ?_
    obtain ⟨Φ, hΦ⟩ := AutomorphicRepresentationsGL.La.ext_emb φ
    have e1 : rsC L₂ Φ = φ := RingHom.ext hΦ
    obtain ⟨bb, hbb⟩ := fil.inf
    have hb1 : ∀ ψ, χ.inf (rsC M ψ) = {bb ψ} := fun ψ => (hbb ψ).1
    rw [← e1, hBinf Φ, UA0.2.2.1 Φ]
    simp_rw [Uχ.2.2.1, hb1]
    rw [sum_multisetSumset_singleton, (hbb Φ).2, hinf]
  refine ⟨B, hBu, hBcsd (UA1.2.1 hcsd) (Uχ.2.1 fil.conjSelfDual₂), hwt, attB, fun P hP =>
    ⟨fun hPD hPU => ?_, fun hPD => (hBloc P hP).2.2.1 _ (ns P hPD), fun hPU s β hβ => ?_⟩⟩
  · have hout := fil.out P hP hPD
    refine (hBloc P hP).1 (le_trans (inf_le_inf_left _ (Gal_anti hle2)) hout.2.1) fun g hg => ?_
    have hgP := WeilDeligneTheory.max_smul g hP
    have nD : g • P ∉ D := fun h => hPD (by simpa using hD.inv _ h g⁻¹ ((Gal (kp L)).inv_mem (hkp g hg)))
    have nU : g • P ∉ U := fun h => hPU (by simpa using hU.inv _ h g⁻¹ ((Gal (kp L)).inv_mem (hkp g hg)))
    exact ⟨(UA1.2.2.2.2.2.2 _).2.1 (hsph _ hgP nD nU), (Uχ.2.2.2.2.2.2 _).2.1 (fil.out _ hgP nD).1⟩
  · obtain ⟨hloc, hiwa⟩ := hU' P hPU
    refine (hBloc P hP).2.1 ((hu.loc_anti hle2 P).trans hloc) s β
      ((((UA0.2.2.2.2.2.2 P).2.2.2.2.1 hiwa).1 s β).1 hβ) fun g hg => ?_
    have hgP := WeilDeligneTheory.max_smul g hP
    have nD : g • P ∉ D := Set.disjoint_right.1 hDU (hU.inv P hPU g (hkp g hg))
    exact (Uχ.2.2.2.2.2.2 _).2.1 (fil.out _ hgP nD).1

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

theorem H.indU (hAiT : da.AiT) (hBc : K.BaseChangeExistsAlongTower) (hAt : K.At) (hUp : K.Up) (hLo : K.Lo) (hDe : K.DescentAlongOneStep)
    (hGt : K.InertialTypeCompatibility) : H.InductionIwahoriLevel := by
  intro l n c e _ L M Mt L₂ _ _ σ ι e' w D U θ W χ A ρ har fil hodd hn1 hD hTwo hcsd hatt polarization_condition hee hinf
    hU hDU hU' hsph hDp
  have fd2' := hi.fd2 har
  have : NumberField L₂ := hu.nf fd2'
  have : NumberField Mt := hu.nf (hu.harrisFields_isUnramifiedCMField har)
  obtain ⟨B₂, hBu, hBcsd, hBwt, hBatt, hBloc⟩ :=
    hi.core hAiT hBc hAt hUp hLo har fil hn1 hD hTwo hcsd hatt hee hinf hU hDU hU' hsph hDp
  have t2 : FieldTower₃ L₂ Mt := hu.tower_of_odd_steps har.twr
  have t12 := hi.tower_of_harrisField har
  have hle2 := hi.le2 har
  rcases har.two with ⟨rfl, -⟩ | ⟨hs, -⟩
  · exact ⟨B₂, ⟨hBcsd, hBwt⟩, hBatt, hBloc⟩
  obtain ⟨P₁, hP₁, P₂, hP₂, far, -, -⟩ := hTwo
  have hc0 : 0 < c := har.odd.pos
  have hpos : 0 < n * c := Nat.mul_pos (by omega) hc0
  have hsp2 : ∀ P, Spl L P → Spl L₂ P := fun P h => hu.spl_mono har.fdL fd2' hle2 h
  have hgd : ∀ P : Ideal Zb, P.IsMaximal → Spl L P ∨ Sph B₂ P := fun P hP => by
    by_cases hPD : P ∈ D
    · exact .inl (hD.spl P hPD)
    by_cases hPU : P ∈ U
    · exact .inl (hU.spl P hPU)
    exact .inr ((hBloc P hP).1 hPD hPU)
  have hrg : Rg B₂ :=
    { odd := Nat.odd_mul.2 ⟨hodd, har.odd⟩, one := by nlinarith, fd := fd2', conjSelfDual₂ := hBcsd, ra := ⟨0, hBwt⟩,
      gd := fun P hP => (hgd P hP).imp (hsp2 P) id }
  have hirrL : Irr (loc L P₁) (gen (tn ρ W)) := (hDp P₁ hP₁).2.2
  have hirr2 : Irr (Gal L₂) (gen (tn ρ W)) := hu.irr_mono (fil.wild P₁ hP₁).1 hirrL
  have hee' : e + e' = (n * c - 1) / 2 := by
    have := hee; simp only [hf] at this; exact_mod_cast this
  have hpolE : IsPolarisedOnTraces₂ (2 * ((n * c - 1) / 2)) (kp L) L (eps l) (gen (tn ρ W)) := by
    rw [show 2 * ((n * c - 1) / 2) = 2 * e + 2 * e' by omega]
    exact hi.polarisation_tensor polarization_condition fil.pol
  have hsc1 := (hBloc P₁ (hD.max _ hP₁)).2.1 hP₁
  obtain ⟨B, hBr, hbc, hBatt'⟩ := hDe l (n * c) 2 ((n * c - 1) / 2) L L₂ ι B₂ (tn ρ W) P₁ hs hrg (.inl hBwt)
    (ka.isRep_tensorRep hatt.1 fil.rep) hpolE hirr2 hBatt (hD.spl P₁ hP₁) hsc1 (hD.ne P₁ hP₁) hgd
  have UB := hUp (n * c) L L₂ B B₂ har.fdL t12 hBr.conjSelfDual₂.1 hBu hbc
  have hss : AutomorphicRepresentationsGL.IsSemisimpleOn₂ (Gal L) (gen (tn ρ W)) := hu.semisimple_of_irreducible₁₀ (hu.irr_mono inf_le_right hirrL)
  have cmp := (hAt l (n * c) L₂ ι B₂ (hf (n * c)) (tn ρ W) hpos hBu hBatt).2.2.2.2.2.2.2 P₁ hrg (.inl hBwt) rfl
    (hsp2 _ (hD.spl P₁ hP₁)) hsc1 (hD.ne P₁ hP₁) (hu.semisimple_of_irreducible₁₀ hirr2)
  refine ⟨B, ⟨hBr.conjSelfDual₂, (kb.weight_zero_iff_arith_progression_one B).2 ((UB.2.2.2.2.2.1 1).2 ((kb.weight_zero_iff_arith_progression_one B₂).1 hBwt))⟩, hBatt', fun P hP =>
    ⟨fun hPD hPU => ?_, fun hPD => (UB.2.2.2.2.2.2 P).2.2.2.2.2.1 ((hBloc P hP).2.1 hPD), fun hPU s b hb => ?_⟩⟩
  · have hsB₂ := (hBloc P hP).1 hPD hPU
    have hout := fil.out P hP hPD
    by_cases hl : (l : Zb) ∈ P
    · exact ((UB.2.2.2.2.2.2 P).2.2.2.2.2.2.2.2 (((fil.ell P hP hl).1).trans (Gal_anti (hu.le_of_fieldTower₂ t2)))).1 hsB₂
    have oth : ∃ P', Spl L P' ∧ P' ∈ D ∧ Far P P' := by
      rcases hu.far_or hP far with h | h
      · exact ⟨P₁, hD.spl P₁ hP₁, hP₁, h⟩
      · exact ⟨P₂, hD.spl P₂ hP₂, hP₂, h⟩
    obtain ⟨P', sP', dP', fP'⟩ := oth
    have scP' := (hBloc P' (hD.max _ dP')).2.1 dP'
    have hunr2 : Unram L₂ P (tn ρ W) :=
      (((cmp.2 P hP ⟨P', hsp2 _ sP', scP', hD.ne P' dP', fP'⟩).1 hl).1 hsB₂).1
    have hunr : Unram L P (tn ρ W) := fun g hg =>
      hunr2 g (Subgroup.mem_inf.2 ⟨(Subgroup.mem_inf.1 hg).1, Gal_anti (hu.le_of_fieldTower₂ t2) (hout.2.1 hg)⟩)
    exact (hGt l (n * c) L ι B (tn ρ W) P P' hBr hBatt' sP' ((UB.2.2.2.2.2.2 P').2.2.2.2.2.1 scP')
      (hD.ne P' dP') fP' hss hP hl).2 L₂ B₂ t12 hBu hbc hsB₂ hunr
  · have hsplit : loc L P ≤ Gal L₂ := (hU' P hPU).1.trans (Gal_anti (hu.le_of_fieldTower₂ t2))
    have S := UB.2.2.2.2.2.2 P
    have hpf := (hBloc P hP).2.2 hPU s b hb
    have iwB := (S.2.2.2.2.2.2.2.2 hsplit).2.2.1 (kb.iwa_of_parF hpf)
    exact ((S.2.2.2.2.1 iwB).1 s _).2 hpf

theorem H.ind (hAiT : da.AiT) (hBc : K.BaseChangeExistsAlongTower) (hAt : K.At) (hUp : K.Up) (hLo : K.Lo) (hDe : K.DescentAlongOneStep)
    (hGt : K.InertialTypeCompatibility) : H.Ind := by
  intro l n c e _ L M Mt L₂ _ _ σ ι e' w D θ W χ A ρ har fil hodd hn1 hD hTwo hcsd hatt polarization_condition hee hinf hsph hDp
  obtain ⟨B, h0, h1, h2⟩ := H.indU hAiT hBc hAt hUp hLo hDe hGt l n c e L M Mt L₂ σ ι e' w D ∅ θ W χ A ρ har fil
    hodd hn1 hD hTwo hcsd hatt polarization_condition hee hinf
    ⟨fun P h => h.elim, fun P h => h.elim, fun P h => h.elim, ⟨∅, fun P h => h.elim⟩, fun P h => h.elim⟩
    (Set.disjoint_empty _) (fun P h => h.elim) (fun P hP hD _ => hsph P hP hD) hDp
  exact ⟨B, h0, h1, fun P hP => ⟨fun hD => (h2 P hP).1 hD (Set.notMem_empty P), (h2 P hP).2.1⟩⟩

end PolarisedDeformation
end
end
