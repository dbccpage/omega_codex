import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.BasicWeight.CentralCharacterAtInfinity
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspidalBasics.IdeleClassCompactness
import Gln.Functoriality.SmallRank.AutomorphicForms.PoincareSeries.GaussIntegral
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Topology Filter
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.CentralCharacterValuation
open ArtinGalois.Fam
open ArtinGaloisProofs.F8B_cen (cc principalIdeleHom)
variable {B : Base} {D : Datum B}

open AutomorphicRepresentationsGL in
theorem hecke_fin {F : Type} [Field F] [NumberField F] (ω : AutomorphicRepresentationsGL.Hecke F) (h : ∀ a, ω.χ (a, 1) = 1) :
    ∃ n : ℕ, 0 < n ∧ ∀ x, ω.χ x ^ n = 1 := by
  have c : Continuous fun y : IntegralFiniteAdeleUnits F => (ω.χ (1, y.1) : ℂ) := Units.continuous_val.comp (ω.cont.comp (by fun_prop))
  have : CompactSpace (IntegralFiniteAdeleUnits F) := isCompact_iff_compactSpace.1 isCompact_UO
  have td : TotallyDisconnectedSpace (FiniteAdeles₄ F) := ⟨fun s _ hs a ha b hb => ext_ev fun v =>
    (hs.image _ (ev_cont v).continuousOn).subsingleton ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩⟩
  have : TotallyDisconnectedSpace (FiniteAdeles₄ F)ˣ := ⟨fun s _ hs a ha b hb => Units.ext
    ((hs.image _ Units.continuous_val.continuousOn).subsingleton ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩)⟩
  obtain ⟨U, hU⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
    (G := IntegralFiniteAdeleUnits F) (U := {y | ‖(ω.χ (1, y.1) : ℂ) - 1‖ < 1})
    (isOpen_lt (c.sub continuous_const).norm continuous_const) (by simp [show ((1, 1) : IdeleGroup₃ F) = 1 from rfl])
  have k1 : ∀ y ∈ U, ω.χ (1, y.1) = 1 := fun y hy => Units.ext (AdelicSymplecticBasics.no_small (ω.unit (by
      simp [abI, mem_integralFiniteAdeleUnits_iff.1 y.2])) fun k => by
    have := hU (pow_mem hy k)
    rwa [Set.mem_ofPred_eq, SubmonoidClass.coe_pow, show ((1, y.1 ^ k) : IdeleGroup₃ F) = (1, y.1) ^ k by simp, map_pow,
      Units.val_pow_eq_pow_val] at this)
  have op : IsOpen (ω.χ.ker : Set (IdeleGroup₃ F)) := by
    refine Subgroup.isOpen_of_mem_nhds _ (g := 1) (mem_of_superset ((isOpen_univ.prod
      (isOpen_integralFiniteAdeleUnits.isOpenMap_subtype_val _ U.isOpen)).mem_nhds ⟨trivial, 1, one_mem U, rfl⟩) ?_)
    rintro ⟨a, _⟩ ⟨-, y, hy, rfl⟩
    show ω.χ _ = 1
    rw [show ((a, y.1) : IdeleGroup₃ F) = (a, 1) * (1, y.1) by simp, map_mul, h, k1 y hy, one_mul]
  obtain ⟨C, hC, hx⟩ := idele_cpt (K := F)
  have lc : IsLocallyConstant ω.χ := (IsLocallyConstant.iff_eventually_eq _).2 fun x => by
    filter_upwards [(op.preimage (continuous_const_mul x⁻¹)).mem_nhds (by simp)] with y hy
    have : ω.χ (x⁻¹ * y) = 1 := hy
    rw [map_mul, map_inv, inv_mul_eq_one] at this
    exact this.symm
  have fin : (ω.χ.range : Set ℂˣ).Finite := by
    have : CompactSpace C := isCompact_iff_compactSpace.1 hC
    refine ((lc.comp_continuous (continuous_subtype_val (p := (· ∈ C)))).range_finite).subset ?_
    rintro _ ⟨x, rfl⟩
    obtain ⟨q, t, e⟩ := hx x
    exact ⟨⟨_, e⟩, by simp [ω.triv, show ω.χ (aI t) = 1 from h _]⟩
  have : Finite ω.χ.range := fin
  exact ⟨Nat.card ω.χ.range, Nat.card_pos, fun x =>
    congrArg Subtype.val (pow_card_eq_one' (x := (⟨_, x, rfl⟩ : ω.χ.range)))⟩

def finiteAdeleInclusion₂ : FiniteAdeleRing (𝓞 D.K) D.K →* RamanujanSelberg.Ad D.K where
  toFun x := (1, x)
  map_one' := rfl
  map_mul' _ _ := Prod.ext (one_mul _).symm rfl

def infiniteAdeleInclusion₂ : (∀ w : InfinitePlace D.K, w.Completion) →* RamanujanSelberg.Ad D.K where
  toFun x := (x, 1)
  map_one' := rfl
  map_mul' _ _ := Prod.ext rfl (one_mul _).symm

variable {φ : RamanujanSelberg.G D.K D.N → ℂ}

theorem ccInfI (hc : RamanujanSelberg.IsCuspForm φ) (hs : ArtinGalois.Aut.Sph φ) (h : HasWt (basic D) φ)
    {g0 : RamanujanSelberg.G D.K D.N} (h0 : φ g0 ≠ 0) (x : (∀ w : InfinitePlace D.K, w.Completion)ˣ) :
    cc φ g0 (Units.map infiniteAdeleInclusion₂ x) = 1 := by
  let xw : ∀ w : InfinitePlace D.K, w.Completionˣ :=
    fun w => Units.map (Pi.evalMonoidHom (fun w : InfinitePlace D.K => w.Completion) w) x
  let χ : (RamanujanSelberg.Ad D.K)ˣ →* ℂ :=
    { toFun := cc φ g0
      map_one' := ArtinGaloisProofs.F8B_cen.cc_one h0
      map_mul' := ArtinGaloisProofs.F8B_cen.cc_mul hc h0 }
  have e : Units.map infiniteAdeleInclusion₂ x = ∏ w, Units.map (infinitePlaceIdele₃ w) (xw w) := by
    apply Units.ext
    rw [Units.coe_prod]
    show infiniteAdeleInclusion₂ x.val = ∏ w, infinitePlaceIdele₃ w (x.val w)
    have e1 : ∀ w, infinitePlaceIdele₃ w (x.val w) =
        infiniteAdeleInclusion₂ (Pi.mulSingle (M := fun w : InfinitePlace D.K => w.Completion) w (x.val w)) := fun w => rfl
    simp only [e1]
    rw [← map_prod, Finset.univ_prod_mulSingle]
  show χ (Units.map infiniteAdeleInclusion₂ x) = 1
  rw [e, map_prod]
  exact Finset.prod_eq_one fun w _ => cc_inf hc hs h h0 w (xw w)

theorem cc_fin (hc : RamanujanSelberg.IsCuspForm φ) (hs : ArtinGalois.Aut.Sph φ) (h : HasWt (basic D) φ)
    {g0 : RamanujanSelberg.G D.K D.N} (h0 : φ g0 ≠ 0) :
    ∃ m : ℕ, 0 < m ∧ ∀ x : (FiniteAdeleRing (𝓞 D.K) D.K)ˣ, cc φ g0 (Units.map finiteAdeleInclusion₂ x) ^ m = 1 := by
  let χ : (RamanujanSelberg.Ad D.K)ˣ →* ℂ :=
    { toFun := cc φ g0
      map_one' := ArtinGaloisProofs.F8B_cen.cc_one h0
      map_mul' := ArtinGaloisProofs.F8B_cen.cc_mul hc h0 }
  let ν : AutomorphicRepresentationsGL.IdeleGroup₃ D.K →* ℂˣ := ((χ.comp (Units.map finiteAdeleInclusion₂)).toHomUnits).comp (MonoidHom.snd _ _)
  have hv : ∀ x : AutomorphicRepresentationsGL.IdeleGroup₃ D.K, (ν x : ℂ) = cc φ g0 (Units.map finiteAdeleInclusion₂ x.2) := fun x => rfl
  have hcc : Continuous fun z : (RamanujanSelberg.Ad D.K)ˣ => cc φ g0 z :=
    ((hc.cont.comp (ArtinGaloisProofs.F8B_cen.continuous_scalarGL.mul continuous_const)).div_const _)
  have hfin : Continuous (Units.map (finiteAdeleInclusion₂ (D := D))) :=
    Continuous.units_map _ (continuous_const.prodMk continuous_id)
  have c1 : Continuous fun x : AutomorphicRepresentationsGL.IdeleGroup₃ D.K => (ν x : ℂ) := (hcc.comp hfin).comp continuous_snd
  have c2 : Continuous ν := Units.continuous_iff.2 ⟨c1, by
    simp only [Units.val_inv_eq_inv_val]
    exact c1.inv₀ fun x => (ν x).ne_zero⟩
  let ω : AutomorphicRepresentationsGL.Hecke D.K := ⟨ν, c2, fun a => by
    apply Units.ext
    rw [hv, Units.val_one]
    let xi : (∀ w : InfinitePlace D.K, w.Completion)ˣ :=
      Units.map (algebraMap D.K (InfiniteAdeleRing D.K)).toMonoidHom a
    have e : principalIdeleHom a = Units.map infiniteAdeleInclusion₂ xi * Units.map finiteAdeleInclusion₂ (AutomorphicRepresentationsGL.principalIdele₂ D.K a).2 :=
      Units.ext (Prod.ext (mul_one _).symm (one_mul _).symm)
    have h1 := ArtinGaloisProofs.F8B_cen.centralCharacter_principal_eq_one hc h0 a
    rw [e, ArtinGaloisProofs.F8B_cen.cc_mul hc h0, ccInfI hc hs h h0 xi, one_mul] at h1
    exact h1⟩
  obtain ⟨m, hm, hω⟩ := hecke_fin ω fun a => Units.ext (by
    show (ν (a, 1) : ℂ) = 1
    rw [hv, map_one, ArtinGaloisProofs.F8B_cen.cc_one h0])
  refine ⟨m, hm, fun x => ?_⟩
  have h1 := congrArg Units.val (hω (1, x))
  rw [Units.val_pow_eq_pow_val, Units.val_one] at h1
  exact h1

end ArtinGaloisProofs.CentralCharacterValuation
