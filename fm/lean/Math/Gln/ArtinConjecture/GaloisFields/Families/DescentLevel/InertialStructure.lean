import Gln.ArtinConjecture.GaloisFields.Families.RamifiedDescent.InertialCharacters
set_option autoImplicit false
set_option linter.all false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 400000
open NumberField IsDedekindDomain Matrix Filter
open scoped Classical Pointwise
noncomputable section
namespace ArtinGaloisProofs.CyclicDescentLevel
open DworkFamily.St (Fld Qb Zb AbsGaloisRat Gal Ine)
open ArtinGalois.Fam
open LocalCorrespondence (lf WD)
open LocalCorrespondence.LF (deg)
open ArtinGaloisProofs.F8T_tower
open ArtinGaloisProofs.TotallyRamifiedTowerDescent

theorem units_root {n : ℤ} (hn : n ≠ 0) (y : ℂˣ) : ∃ x : ℂˣ, x ^ n = y := by
  obtain ⟨r0, hr⟩ := IsAlgClosed.exists_pow_nat_eq (y : ℂ) (Int.natAbs_pos.2 hn)
  have hr0 : r0 ≠ 0 := fun h => y.ne_zero (by rw [← hr, h, zero_pow (Int.natAbs_ne_zero.2 hn)])
  have hu : Units.mk0 r0 hr0 ^ n.natAbs = y := Units.ext (by simpa using hr)
  rcases Int.natAbs_eq n with h | h
  · exact ⟨Units.mk0 r0 hr0, by rw [h, zpow_natCast, hu]⟩
  · exact ⟨(Units.mk0 r0 hr0)⁻¹, by rw [h, _root_.zpow_neg, zpow_natCast, _root_.inv_pow, _root_.inv_inv, hu]⟩

theorem ext_from {G I : Type} [Group G] [Group I] (N : Subgroup G) [N.Normal]
    (hcomm : ∀ a b : G, (a * b)⁻¹ * (b * a) ∈ N) (φ : I →* G) (c : I →* ℂˣ) (hker : ∀ u, φ u ∈ N → c u = 1) :
    ∃ η : G →* ℂˣ, (∀ g ∈ N, η g = 1) ∧ ∀ u, η (φ u) = c u := by
  letI iC : CommGroup (G ⧸ N) := { (inferInstance : Group (G ⧸ N)) with
    mul_comm := by
      rintro ⟨a⟩ ⟨b⟩
      exact QuotientGroup.eq.2 (hcomm a b) }
  let π : G →* G ⧸ N := QuotientGroup.mk' N
  let ψ : I →* G ⧸ N := π.comp φ
  have hk : ψ.ker ≤ c.ker := fun u hu => by
    rw [MonoidHom.mem_ker] at hu ⊢
    exact hker u ((QuotientGroup.eq_one_iff _).1 hu)
  let χ1 : ψ.range →* ℂˣ :=
    (QuotientGroup.lift ψ.ker c hk).comp (QuotientGroup.quotientKerEquivRange ψ).symm.toMonoidHom
  have hχ1 : ∀ u, χ1 ⟨ψ u, u, rfl⟩ = c u := fun u => by
    have e : (QuotientGroup.quotientKerEquivRange ψ).symm ⟨ψ u, u, rfl⟩ = (u : I ⧸ ψ.ker) := by
      rw [MulEquiv.symm_apply_eq]
      rfl
    show QuotientGroup.lift ψ.ker c hk ((QuotientGroup.quotientKerEquivRange ψ).symm ⟨ψ u, u, rfl⟩) = c u
    rw [e]
    rfl
  haveI : DivisibleBy (Additive ℂˣ) ℤ := divisibleByOfSMulRightSurj (Additive ℂˣ) ℤ fun {n} hn y => by
    obtain ⟨x, hx⟩ := units_root hn (Additive.toMul y)
    exact ⟨Additive.ofMul x, by simpa using congrArg Additive.ofMul hx⟩
  obtain ⟨h, hh⟩ := (Module.Baer.of_divisible (Additive ℂˣ)).extension_property_addMonoidHom
    (MonoidHom.toAdditive ψ.range.subtype) Subtype.val_injective (MonoidHom.toAdditive χ1)
  let η0 : G ⧸ N →* ℂˣ := MonoidHom.toAdditive.symm h
  refine ⟨η0.comp π, fun g hg => ?_, fun u => ?_⟩
  · show η0 (π g) = 1
    rw [show π g = 1 from (QuotientGroup.eq_one_iff g).2 hg, map_one]
  · have := DFunLike.congr_fun hh (Additive.ofMul (⟨ψ u, u, rfl⟩ : ψ.range))
    show Additive.toMul (h (Additive.ofMul (ψ u))) = c u
    rw [← hχ1 u]
    exact congrArg Additive.toMul this

variable {f n : ℕ} {K K' : Fld} [NumberField K']

theorem structG (hI : AutomorphicInputs) (hn : 0 < n) (hf : 0 < f) (hc : ArtinGalois.Data.CycExt f K K') [NumberField K] {w' : RamanujanSelberg.Pl K'}
    {φ' : RamanujanSelberg.G K' n → ℂ} (hφ' : IsAlmostSphericalCuspForm φ') (hu : ∃ a, SatAt w' φ' a) {C : Fld} [NumberField C] (hK : K ≤ C) (hC : C ≤ K')
    {φC : RamanujanSelberg.G C n → ℂ} (hQ : Q w' φ' C hC φC) {ar ε r} (hL : LocalCorrespondence.IsLocalLanglandsData ar ε r) (V : WD (lf (pu hC w')) n)
    (hV : ArtinGalois.Aut.HasFiniteLocalParameter r (pu hC w') φC V) :
    ∃ U : Fin n → WD (lf (pu hC w')) 1, WD.IsSum U 0 V ∧ ∀ k, ∃ θ : Gal K →* ℂˣ,
      (∀ g : Gal K, g.1 ∈ Gal K' → θ g = 1) ∧ ∀ (i : Qb →+* (lf (pu hC w')).Kb) u s, RegularReciprocity.St.Over (pu hC w') i →
        deg u = 0 → RegularReciprocity.St.IsWeilGroupImage i u s → (U k).ρ u 0 0 = galoisCharacterValue θ s := by
  obtain ⟨hT, h3⟩ := hQ
  obtain ⟨U, hU⟩ := hT ar ε r hL V hV
  refine ⟨U, hU, fun k => ?_⟩
  obtain ⟨e, he⟩ := exists_over_ext hC w'
  obtain ⟨j, hj⟩ := ArtinGaloisProofs.e_loc3.over_ex w'
  have hi0 := pull_over hC e he hj
  obtain ⟨⟨V2, hV2⟩, -, hsat⟩ := (hI.smo K' n φ' hn hφ').1 ar ε r hL w'
  obtain ⟨a, ha⟩ := hu
  have hur : V2.Unr := ((hsat V2 a hV2).1 ha).1
  obtain ⟨X, -, hr⟩ := (h3 _ w' rfl hT).2 ar ε r hL e he V V2 hV hV2
  have hker : ∀ u, deg u = 0 → (img hi0 u).1 ∈ Gal K' → cval (U k) u = 1 := fun u hu hg => by
    obtain ⟨u', hu', him⟩ := lift_top hI.llc hC e he (liesOverWithResidueDegree_pu hC w').2 (residueDegree_pos₄ hC w') hj (img_spec hi0 u) hg hu
    have h1 := hr u' u him
    rw [ArtinGaloisProofs.DegreeOneTowerBaseChange.rho_one hur.2 hu', one_mul] at h1
    exact Units.ext (sum_one hU (X.isUnit.mul_eq_left.1 h1.symm) k)
  have hgK : Gal C ≤ Gal K := gal_anti hK
  have hKC : Gal K' ≤ Gal C := gal_anti hC
  let N : Subgroup (Gal C) := (Gal K').subgroupOf (Gal C)
  haveI : N.Normal := ⟨fun a ha g => by
    have h1 := gal_norm hc (hgK (g⁻¹).2) ha
    show g.1 * a.1 * g.1⁻¹ ∈ Gal K'
    simpa [mul_assoc] using h1⟩
  have hcomm : ∀ a b : Gal C, (a * b)⁻¹ * (b * a) ∈ N := fun a b => comm_mem hc (hgK a.2) (hgK b.2)
  let I0 : Subgroup (lf (pu hC w')).W :=
    { carrier := {u | deg u = 0}
      mul_mem' := fun {a b} ha hb => by
        simp only [Set.mem_setOf_eq, LocalCorrespondence.LF.deg, Subgroup.coe_mul, Prod.snd_mul, toAdd_mul] at *
        omega
      one_mem' := by simp [LocalCorrespondence.LF.deg]
      inv_mem' := fun {a} ha => by
        simp only [Set.mem_setOf_eq, LocalCorrespondence.LF.deg, Subgroup.coe_inv, Prod.snd_inv, toAdd_inv] at *
        omega }
  obtain ⟨ηC, hηC, hηU⟩ := ext_from N hcomm ((weilToGaloisHom hi0).comp I0.subtype) ((cval (U k)).comp I0.subtype)
    (fun u hu => hker u.1 u.2 hu)
  have hηC' : ∀ g : Gal C, g.1 ∈ Gal K' → ηC g = 1 := fun g hg => hηC g hg
  obtain ⟨θ, hθ1, hθ2⟩ := ext_char hf hc hK hC ηC hηC'
  refine ⟨θ, hθ1, fun i u s hi hu hs => ?_⟩
  obtain ⟨τ, hτ, hτi⟩ := over_conj hi0 hi
  have e1 : (img hi0 u).1 = τ * s * τ⁻¹ := ArtinGaloisProofs.e_loc3.img_uniq (img_spec hi0 u) (img_conj hτi hs)
  have hsC : s ∈ Gal C := by
    rw [← ArtinGaloisProofs.e_loc3.img_uniq (img_spec hi u) hs]
    exact (img hi u).2
  have e2 : cval (U k) u = ηC (img hi0 u) := (hηU ⟨u, hu⟩).symm
  have e3 : ηC (img hi0 u) = θ ⟨s, hgK hsC⟩ := by
    rw [← hθ2 _ (hgK (img hi0 u).2),
      show (⟨(img hi0 u).1, hgK (img hi0 u).2⟩ : Gal K) = ⟨τ, hgK hτ⟩ * ⟨s, hgK hsC⟩ * ⟨τ, hgK hτ⟩⁻¹ from Subtype.ext e1,
      map_mul, map_mul, map_inv, mul_comm (θ ⟨τ, hgK hτ⟩), mul_inv_cancel_right]
  rw [galoisCharacterValue, dif_pos (hgK hsC)]
  exact congrArg Units.val (e2.trans e3)

end ArtinGaloisProofs.CyclicDescentLevel
