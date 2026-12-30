import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSchemes.BaseChange
import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSchemes.WeilPairingCalculus
import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSchemes.IsogenyCriterion
import Gln.Functoriality.SmallRank.ModuliSpaces.PELModuli.Defs02
import Gln.Functoriality.SmallRank.ModuliSpaces.PELModuli.Statements
section
set_option linter.unusedSectionVars false
noncomputable section
namespace MiddleDegreeVanishing
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian
open NumberField
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace SG.HeckeRelationCalculus
open _root_.UnitaryShimuraModels
open _root_.UnitaryShimuraModels.HeckeRelationCalculus
export _root_.UnitaryShimuraModels.HeckeRelationCalculus (IsogCrit app_nsmul_hom hfac hom_ext_app ptDet sameCl_tensorPower_pullback_iff)
open AbS Cl

def SimConst : Prop := ∀ (k : Type) [Field k] [NumberField k] (D : Dat k) (Ω : Type) [Field Ω] [IsAlgClosed Ω]
  [CharZero Ω] (s : 𝓞 k →+* Ω) (δ : D.G) (p p' : InfiniteLevelPoint₃ D s) (m c c' : ℕ) (φ : Hom p.X p'.X) (q : ℚ),
  0 < m → 0 < c → 0 < c' → SameCl p.X (tp (pb (Hom.m φ) p'.L) c') (tp p.L c) →
  (∀ y, Hom.app φ _ (p.μ.η (δ • y)) = p'.μ.η (m • y)) → D.Sim δ q → 0 < q → (c : ℚ) * q = m ^ 2 * c'

variable {k : Type} [Field k] [NumberField k] {D : Dat k} {Ω : Type} [Field Ω] [IsAlgClosed Ω] [CharZero Ω]
  {s : 𝓞 k →+* Ω}

theorem smul_nsmul' (δ : D.G) (n : ℕ) (y : D.V) : δ • (n • y) = n • δ • y :=
  map_nsmul (DistribSMul.toAddMonoidHom D.V δ) n y

theorem rel_rescale (rig : Rigid) (ic : IsogCrit) (isog : IsogOf) (fac : Factor) (cc : ClCalc) (sc : SimConst)
    (δ : D.G) (p p' : InfiniteLevelPoint₃ D s) (m : ℕ) (h : Rel δ p p') (hm : 0 < m) (hΛ : ∀ y ∈ D.Λ, m • δ⁻¹ • y ∈ D.Λ) :
    ∃ φ : Hom p.X p'.X, IsOrderLinearHom p.i p'.i φ ∧ HasQuasiInverse φ ∧ (∀ y, Hom.app φ _ (p.μ.η (δ • y)) = p'.μ.η (m • y)) ∧
      ∀ (c : ℚ) (c₁ c₂ : ℕ), D.Sim δ c → 0 < c → 0 < c₂ → (c₁ : ℚ) * c = m ^ 2 * c₂ →
        SameCl p.X (tp (pb (Hom.m φ) p'.L) c₂) (tp p.L c₁) := by
  obtain ⟨m₀, c, c', φ₀, hm₀, hc, hc', hφ₀, hL, hη⟩ := h
  obtain ⟨φ, hφ, -⟩ := hfac isog fac (m • φ₀) m₀ hm₀ fun x hx => by
    obtain ⟨w, rfl⟩ := p.μ.surj x m₀ hm₀ hx
    rw [← map_nsmul, p.μ.ker] at hx
    rw [← smul_inv_smul δ w, app_nsmul_hom, hη, ← map_nsmul, p'.μ.ker, ← smul_nsmul']
    exact hΛ _ hx
  have e : ∀ {T : SmallScheme₄} (t : T ⟶ Sp Ω) (z : p.X.Pt t), m₀ • Hom.app φ t z = m • Hom.app φ₀ t z := fun t z => by
    rw [← map_nsmul, ← app_nsmul_id, ← Hom.comp_app, hφ, app_nsmul_hom]
  have hηφ : ∀ y, Hom.app φ _ (p.μ.η (δ • y)) = p'.μ.η (m • y) := fun y => by
    rw [← div_nsmul m₀ hm₀ y, smul_nsmul', map_nsmul, map_nsmul, e, hη, div_nsmul m₀ hm₀ y, map_nsmul]
  refine ⟨φ, fun b => ptDet rig _ _ fun x n hn hx => ?_, ?_, hηφ, ?_⟩
  · obtain ⟨y, rfl⟩ := p.μ.surj x n hn hx
    rw [← smul_inv_smul δ y]
    have l1 := p.μ.lin b (δ • δ⁻¹ • y)
    have l2 := p'.μ.lin b (m • δ⁻¹ • y)
    simp only [orderActionOnPoints] at l1 l2
    rw [Hom.comp_app, Hom.comp_app, ← l1, ← D.G_lin, hηφ, hηφ, ← l2, smul_comm]
  · obtain ⟨ψ₀, h1, -⟩ := exists_quasiInverse_of_marking_relation₂ ic isog fac hm₀ hc hL hη
    refine ⟨m₀ • ψ₀, m * c, Nat.mul_pos hm hc, hom_ext_app fun t z => ?_⟩
    rw [Hom.comp_app, app_nsmul_hom, ← map_nsmul, e, map_nsmul, ← Hom.comp_app, h1, app_nsmul_id,
      app_nsmul_id, mul_smul]
  · intro q c₁ c₂ hsim hq hc₂ hc1
    have hsc := sc k D Ω s δ p p' m₀ c c' φ₀ q hm₀ hc hc' hL hη hsim hq
    have hnat : c₂ * m * m * c = m₀ * m₀ * c' * c₁ := by
      have : ((c₂ * m * m * c : ℕ) : ℚ) = ((m₀ * m₀ * c' * c₁ : ℕ) : ℚ) := by
        push_cast
        apply mul_right_cancel₀ hq.ne'
        linear_combination ((c₂ : ℚ) * m * m) * hsc - ((m₀ : ℚ) * m₀ * c') * hc1
      exact_mod_cast this
    rw [sameCl_tensorPower_pullback_iff _ p'.inv p.inv] at hL
    have key : ∀ (T : SmallScheme₄) (t : T ⟶ Sp Ω) (x y : p.X.Pt t), (m₀ * m₀) • bil (cl p'.L p'.inv) (Hom.app φ t x)
        (Hom.app φ t y) = (m * m) • bil (cl p'.L p'.inv) (Hom.app φ₀ t x) (Hom.app φ₀ t y) := by
      intro T t x y
      rw [mul_smul, ← bil_nsmul_right, ← bil_nsmul_left, e, e, bil_nsmul_left, bil_nsmul_right, ← mul_smul]
    have hN : 0 < m₀ * m₀ * c' := by positivity
    refine ((cc Ω D.g D.g p.X p.X).2.2.2.1 _ _ _ (invertible_tensorPower (invertible_pullback _ p'.inv) c₂) (invertible_tensorPower p.inv c₁) hN).1 ?_
    rw [sameCl_iff (invertible_tensorPower (invertible_tensorPower (invertible_pullback _ p'.inv) c₂) _) (invertible_tensorPower (invertible_tensorPower p.inv c₁) _)]
    intro T t x y
    rw [cl_tensorPower (invertible_tensorPower (invertible_pullback _ p'.inv) c₂), cl_tensorPower (invertible_pullback _ p'.inv), cl_tensorPower (invertible_tensorPower p.inv c₁), cl_tensorPower p.inv,
      cl_pullback₂ _ p'.inv]
    simp only [bil_nsmul, bil_picPullback_eq_bil_app, smul_smul]
    rw [show m₀ * m₀ * c' * c₂ = (c' * c₂) * (m₀ * m₀) by ring, mul_smul, key, smul_smul,
      show c' * c₂ * (m * m) = (c₂ * m * m) * c' by ring, mul_smul, hL, smul_smul, hnat]

end SG.HeckeRelationCalculus

end
end
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian
open NumberField
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace SG.HeckeRelationCalculus
open _root_.UnitaryShimuraModels
open _root_.UnitaryShimuraModels.HeckeRelationCalculus
export _root_.UnitaryShimuraModels.HeckeRelationCalculus (specMap_algebraMap_self₄)
open AbS Cl
variable {k : Type} [Field k] [NumberField k] {D : Dat k} {Ω : Type} [Field Ω] [IsAlgClosed Ω] [CharZero Ω]
  {s : 𝓞 k →+* Ω}

theorem aut_id (rc : RosatiCalculus) (i : Lev D) (a : D.G) (haK : a ∈ i.K) (p : InfiniteLevelPoint₃ D s) (θ : Hom p.X p.X)
    (hiso : IsIso (Hom.m θ)) (hli : LocallyIsomorphicOnBase p.X (pb (Hom.m θ) p.L) p.L)
    (hθ : ∀ y, Hom.app θ _ (p.μ.η y) = p.μ.η (a⁻¹ • y)) : Hom.m θ = 𝟙 _ := by
  obtain ⟨u, θ₀, hiso₀, -, hli₀, hP₀, -⟩ := entry_of_rosatiCalculus rc k D Ω s i p
  haveI := hiso₀
  obtain ⟨θ₀', hθ₀'⟩ := Lvc.exists_inv θ₀
  let Θ : Hom u.X u.X := Hom.comp θ₀ (Hom.comp θ θ₀')
  have hΘ : Hom.m Θ = inv (Hom.m θ₀) ≫ Hom.m θ ≫ Hom.m θ₀ := by
    simp only [Θ, Hom.comp_m, hθ₀', Category.assoc]
  have hΘi : IsIso (Hom.m Θ) := by rw [hΘ]; infer_instance
  have he : Hom.m Θ ≫ u.u.f = u.u.f := Hom.over Θ
  have key := PolarisedAbelianScheme.iso_hom_eq_id_of_three_le i.hn
    (Nat.cast_ne_zero.2 (by have := i.hn; omega)).isUnit u.u (@asIso _ _ _ _ (Hom.m Θ) hΘi) he
    (fun {T} t x y => congrArg Subtype.val (Θ.2 t x y)) ?_ ?_
  · have k2 : (Hom.m θ₀' ≫ Hom.m θ) ≫ Hom.m θ₀ = 𝟙 _ := key
    calc Hom.m θ = Hom.m θ₀ ≫ ((Hom.m θ₀' ≫ Hom.m θ) ≫ Hom.m θ₀) ≫ Hom.m θ₀' := by
          rw [hθ₀']; simp only [Category.assoc, IsIso.hom_inv_id, Category.comp_id, IsIso.hom_inv_id_assoc]
      _ = 𝟙 _ := by rw [k2, Category.id_comp, hθ₀', IsIso.hom_inv_id]
  · intro j
    have h1 : (u.u.P j).1 = (p.μ.η ((i.n : ℚ)⁻¹ • D.e j)).1 ≫ Hom.m θ₀ := by
      rw [hP₀ j, specMap_algebraMap_self₄, Category.id_comp]
    rw [asIso_hom, h1]
    show ((p.μ.η ((i.n : ℚ)⁻¹ • D.e j)).1 ≫ Hom.m θ₀) ≫ (Hom.m θ₀' ≫ Hom.m θ) ≫ Hom.m θ₀ = _
    rw [hθ₀']
    simp only [Category.assoc, IsIso.hom_inv_id_assoc]
    rw [← Category.assoc]
    congr 1
    exact (congrArg Subtype.val (hθ _)).trans (congrArg Subtype.val (Lvc.eta_eq p.μ ((i.K.inv_mem haK).2.1 j)))
  · intro q
    refine ⟨⊤, trivial, ?_⟩
    have polarization_condition := u.u.pol_isInvertible
    have c1 := (Lvc.locallyIso_iff_class_eq (invertible_pullback _ polarization_condition) (invertible_tensorPower p.inv i.t)).1 hli₀
    have c2 := (Lvc.locallyIso_iff_class_eq (invertible_pullback _ p.inv) p.inv).1 hli
    rw [cl_tensorPower p.inv] at c1
    obtain ⟨I⟩ := (cl_eq (h := invertible_pullback (Hom.m Θ) polarization_condition) (h' := polarization_condition)).1 (by
      show pbc ((Hom.m θ₀' ≫ Hom.m θ) ≫ Hom.m θ₀) (cl u.u.pol polarization_condition) = cl u.u.pol polarization_condition
      have c1' : pbc (Hom.m θ₀) (cl u.u.pol polarization_condition) = i.t • cl p.L p.inv := c1
      have c2' : pbc (Hom.m θ) (cl p.L p.inv) = cl p.L p.inv := c2
      rw [← picPullback_comp, ← picPullback_comp, c1', map_nsmul, c2', ← c1', picPullback_comp, hθ₀', IsIso.inv_hom_id, picPullback_id]
      rfl)
    exact ⟨(Scheme.Modules.pullback _).mapIso I⟩

end SG.HeckeRelationCalculus

end
end
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian
open NumberField
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace SG.HeckeRelationIntegrality
open _root_.UnitaryShimuraModels
open _root_.UnitaryShimuraModels.HeckeRelationIntegrality
open AbS Cl HeckeRelationCalculus Lvc

variable {k : Type} [Field k] [NumberField k] {D : Dat k} {Ω : Type} [Field Ω] [IsAlgClosed Ω] [CharZero Ω]
  {s : 𝓞 k →+* Ω}

theorem smul_rat (δ : D.G) (r : ℚ) (y : D.V) : δ • (r • y) = r • δ • y :=
  map_rat_smul (DistribSMul.toAddMonoidHom D.V δ) r y

theorem smul_nat (δ : D.G) (n : ℕ) (y : D.V) : δ • (n • y) = n • δ • y :=
  map_nsmul (DistribSMul.toAddMonoidHom D.V δ) n y

theorem pair_eq {δ : D.G} {q : ℚ} (hq : q ≠ 0) {u : RatModInt ≃+ RatModInt}
    (hu : ∀ y y', D.ψ (δ • y) (δ • y') = u (D.ψ (q • y) y')) (n m : ℕ) (w b : D.V) :
    D.ψ (((m : ℚ) ^ 2 / q) • w) (n • b) = u (D.ψ ((1 * n) • m • δ⁻¹ • w) (m • δ⁻¹ • b)) := by
  have h := hu ((q⁻¹ * (m : ℚ) ^ 2) • δ⁻¹ • w) (n • δ⁻¹ • b)
  rw [smul_rat, smul_nat, smul_inv_smul, smul_inv_smul, smul_smul, ← mul_assoc, mul_inv_cancel₀ hq, one_mul,
    show q⁻¹ * (m : ℚ) ^ 2 = (m : ℚ) ^ 2 / q by ring] at h
  rw [h]
  congr 1
  have e : ((m : ℚ) ^ 2) • δ⁻¹ • w = (m ^ 2) • δ⁻¹ • w := by
    rw [← Nat.cast_smul_eq_nsmul ℚ]; push_cast; rfl
  rw [e]
  simp only [map_nsmul, AddMonoidHom.nsmul_apply, smul_smul]
  congr 1
  ring

theorem inK_pullback_iff₂ {δ : D.G} {p p' : InfiniteLevelPoint₃ D s} {m : ℕ} {φ : Hom p.X p'.X} {q : ℚ} (hq : 0 < q)
    (hη : ∀ y, Hom.app φ _ (p.μ.η (δ • y)) = p'.μ.η (m • y)) (hsim : D.Sim δ q) (w : D.V) :
    MemPolarisationKernel p.X (pb (Hom.m φ) p'.L) (p.μ.η w) ↔ ((m : ℚ) ^ 2 / q) • w ∈ D.Λ := by
  obtain ⟨u, hu⟩ := hsim
  obtain ⟨n, hn, hnw⟩ := D.tors w
  obtain ⟨ζ, hζ, hw⟩ := p'.μ.weil
  have ht : ∀ b, n • b ∈ D.Λ → n • p.μ.η b = 0 := fun b hb => by rw [← map_nsmul, p.μ.ker]; exact hb
  have hx := ht w hnw
  have hφ : ∀ b, Hom.app φ _ (p.μ.η b) = p'.μ.η (m • δ⁻¹ • b) := fun b => by rw [← hη, smul_inv_smul]
  have tors' : ∀ b, n • b ∈ D.Λ → n • (m • δ⁻¹ • b) ∈ D.Λ := fun b hb => by
    rw [← p'.μ.ker, map_nsmul, ← hφ, ← map_nsmul, ht b hb, map_zero]
  have key : ∀ b, n • b ∈ D.Λ → (W p.X (pb (Hom.m φ) p'.L) n (p.μ.η w) (p.μ.η b) 1 ↔
      D.ψ (((m : ℚ) ^ 2 / q) • w) (n • b) = 0) := fun b hb => by
    have h1 : W p'.X p'.L n (Hom.app φ _ (p.μ.η w)) (Hom.app φ _ (p.μ.η b))
        (ζ (Multiplicative.ofAdd (D.ψ ((1 * n) • m • δ⁻¹ • w) (m • δ⁻¹ • b))) : Ωˣ) := by
      rw [hφ, hφ]; exact hw n _ _ hn (tors' w hnw) (tors' b hb)
    have h2 := W.pb φ hx h1
    have uq := W.existsUnique_weilPairing_value (invertible_pullback (Hom.m φ) p'.inv) hn hx (ht b hb)
    rw [pair_eq hq.ne' hu, map_eq_zero_iff u u.injective]
    constructor
    · intro h
      have h3 := uq.unique h h2
      have h4 : ζ (Multiplicative.ofAdd (D.ψ ((1 * n) • m • δ⁻¹ • w) (m • δ⁻¹ • b))) = 1 :=
        Units.val_eq_one.1 h3.symm
      have h5 := hζ (h4.trans (map_one ζ).symm)
      exact Multiplicative.ofAdd.injective h5
    · intro h
      rw [h] at h2
      simpa using h2
  rw [mem_polarisationKernel_iff_weilPairing (invertible_pullback (Hom.m φ) p'.inv) hn hx, D.perf]
  constructor
  · intro H z hz
    have hb : n • ((n : ℚ)⁻¹ • z) ∈ D.Λ := by rw [_root_.MiddleDegreeVanishing.SG.HeckeRelationCalculus.div_nsmul n hn]; exact hz
    have := (key _ hb).1 (H _ (ht _ hb))
    rwa [_root_.MiddleDegreeVanishing.SG.HeckeRelationCalculus.div_nsmul n hn] at this
  · intro H x' hx'
    obtain ⟨b, rfl⟩ := p.μ.surj x' n hn hx'
    have hb : n • b ∈ D.Λ := by rw [← p.μ.ker, map_nsmul]; exact hx'
    exact (key b hb).2 (H _ hb)

end SG.HeckeRelationIntegrality
namespace SG
open _root_.UnitaryShimuraModels
export _root_.UnitaryShimuraModels (AbS bcEx_holds clCalc_of_bcEx RatModInt)
open _root_.MiddleDegreeVanishing.SG.HeckeRelationIntegrality
open _root_.UnitaryShimuraModels.HeckeRelationIntegrality hiding inK_pullback_iff pair_eq smul_nat smul_rat
open _root_.MiddleDegreeVanishing.SG.HeckeRelationCalculus
open _root_.UnitaryShimuraModels.HeckeRelationCalculus hiding SimConst div_hom div_nsmul dvd_of_tors eq_of_principal oLinear_quasiInverse exists_quasiInverse_of_marking rel_inv rel_one_iso rel_refl rel_rescale rel_trans smul_nsmul'
open _root_.MiddleDegreeVanishing.SG.Lvc
open _root_.UnitaryShimuraModels.Lvc hiding kernelEq_of_admissible exists_level_of_admissible den_one eta_eq eta_tors mem_polarisationKernel_marking_iff₂ torsion_of_mem_polarisationKernel₂ kottwitzCondition_of_iso₃ admissible_of_level nsmul_inv sim_one t_pos
open AbS Cl

theorem simConst_holds₂ : HeckeRelationCalculus.SimConst := by
  intro k _ _ D Ω _ _ _ s δ p p' m c c' φ q hm hc hc' hL hη hsim hq
  have cc := clCalc_of_bcEx bcEx_holds Ω D.g D.g p.X p.X
  have hc0 : (0 : ℚ) < c := by exact_mod_cast hc
  have hc'0 : (0 : ℚ) < c' := by exact_mod_cast hc'
  have hm0 : (0 : ℚ) < m := by exact_mod_cast hm
  have hR : 0 < (m : ℚ) ^ 2 / q * c' := by positivity
  have step : ∀ w : D.V, (((m : ℚ) ^ 2 / q * c') • w ∈ D.Λ ↔ c • w ∈ D.Λ) := fun w => by
    have a1 := cc.2.2.2.2.2.2.1 _ _ (invertible_tensorPower (invertible_pullback (Hom.m φ) p'.inv) c') (invertible_tensorPower p.inv c) hL Ω (p.μ.η w)
    have a2 := cc.2.2.2.2.2.2.2.1 _ c' (invertible_pullback (Hom.m φ) p'.inv) Ω (p.μ.η w)
    have a3 := cc.2.2.2.2.2.2.2.1 _ c p.inv Ω (p.μ.η w)
    rw [a2, a3, ← map_nsmul, ← map_nsmul, inK_pullback_iff₂ hq hη hsim, p.ker, one_smul, p.μ.ker] at a1
    rwa [mul_smul, Nat.cast_smul_eq_nsmul]
  have fin : (m : ℚ) ^ 2 / q * c' = c := by
    generalize (m : ℚ) ^ 2 / q * c' = R at hR step
    let j : Fin (2 * D.g) := ⟨0, by have := D.g_pos; omega⟩
    have h1 : (R / c) • D.e j ∈ D.Λ := by
      have := (step ((c : ℚ)⁻¹ • D.e j)).2 (by rw [div_nsmul c hc]; exact D.e_mem j)
      rwa [smul_smul] at this
    have h2 : (R / c)⁻¹ • D.e j ∈ D.Λ := by
      have := (step (R⁻¹ • D.e j)).1 (by rw [smul_inv_smul₀ hR.ne']; exact D.e_mem j)
      rwa [← Nat.cast_smul_eq_nsmul ℚ, smul_smul, ← div_eq_mul_inv, ← inv_div] at this
    have hs : 0 < R / c := by positivity
    have d1 := den_one _ j h1
    have d2 := den_one _ j h2
    rw [Rat.den_inv_of_ne_zero hs.ne'] at d2
    have d3 := Rat.num_pos.2 hs
    have : R / c = 1 := Rat.ext (by rw [Rat.num_one]; omega) d1
    rwa [div_eq_one_iff_eq hc0.ne'] at this
  rw [← fin]
  field_simp
end SG

end
end
end MiddleDegreeVanishing
end
end
section
set_option linter.unusedSectionVars false
noncomputable section
namespace MiddleDegreeVanishing
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian
open NumberField
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace SG.HeckeRelationCalculus
open _root_.UnitaryShimuraModels
open _root_.UnitaryShimuraModels.HeckeRelationCalculus
export _root_.UnitaryShimuraModels.HeckeRelationCalculus (IsogCrit)
open AbS Cl
variable {k : Type} [Field k] [NumberField k] {D : Dat k} {Ω : Type} [Field Ω] [IsAlgClosed Ω] [CharZero Ω]
  {s : 𝓞 k →+* Ω}

theorem rel_K (rig : Rigid) (ic : IsogCrit) (isog : IsogOf) (fac : Factor) (cc : ClCalc) (rc : RosatiCalculus)
    (i : Lev D) (a : D.G) (p : InfiniteLevelPoint₃ D s) (haK : a ∈ i.K) (h : Rel a p p) : a = 1 := by
  obtain ⟨μ, hμ⟩ := Lvc.exists_twist p haK.1
  let p₁ : InfiniteLevelPoint₃ D s := { p with μ := μ }
  have h1 : Rel 1 p₁ p := by
    obtain ⟨m, c, c', φ, hm, hc, hc', hφ, hL, hη⟩ := h
    exact ⟨m, c, c', φ, hm, hc, hc', hφ, hL, fun y => by
      show Hom.app φ _ (μ.η (1 • y)) = _
      rw [one_smul, hμ]; exact hη y⟩
  obtain ⟨θ, ⟨hiso, -, hli⟩, hθ⟩ := rel_one_iso rig ic isog fac cc rc h1
  have hθ' : ∀ y, Hom.app θ _ (p.μ.η y) = p.μ.η (a⁻¹ • y) := fun y => by
    have := hθ (a⁻¹ • y)
    rwa [show p₁.μ.η (a⁻¹ • y) = p.μ.η (a • a⁻¹ • y) from hμ _, smul_inv_smul] at this
  have hid := aut_id rc i a haK p θ hiso hli hθ'
  refine D.G_faith a fun y => ?_
  rw [← p.μ.ker, map_sub, sub_eq_zero]
  have e := hθ y
  rw [show p₁.μ.η y = p.μ.η (a • y) from hμ _] at e
  rw [← e]
  exact (Subtype.ext (by rw [Hom.app_val, hid, Category.comp_id]) : Hom.app θ _ (p.μ.η (a • y)) = _).symm

end SG.HeckeRelationCalculus
namespace SG
open _root_.UnitaryShimuraModels
export _root_.UnitaryShimuraModels (AbS ClCalc Factor isogCrit_holds IsogOf Rigid RosatiCalculus)
open _root_.MiddleDegreeVanishing.SG.HeckeRelationCalculus
open _root_.UnitaryShimuraModels.HeckeRelationCalculus hiding SimConst aut_id div_hom div_nsmul dvd_of_tors eq_of_principal oLinear_quasiInverse exists_quasiInverse_of_marking rel_K rel_inv rel_one_iso rel_refl rel_rescale rel_trans smul_nsmul'
theorem RelCalc_of (rig : Rigid) (isog : IsogOf) (fac : Factor) (cc : ClCalc) (rc : RosatiCalculus) (ic : IsogCrit) :
    RelCalc := by
  intro k _ _ D Ω _ _ _ s
  exact ⟨rel_refl, fun δ δ' p p' p'' h1 h2 => rel_trans h1 h2, fun δ p p' h => rel_inv rig ic isog fac h,
    fun p p' h => rel_one_iso rig ic isog fac cc rc h,
    fun δ p p' m h hm hΛ => rel_rescale rig ic isog fac cc simConst_holds₂ δ p p' m h hm hΛ,
    fun i a p ha h => rel_K rig ic isog fac cc rc i a p ha h⟩
theorem relCalc_of_rosatiCalculus (rig : Rigid) (isog : IsogOf) (fac : Factor) (cc : ClCalc) (rc : RosatiCalculus) : RelCalc :=
  RelCalc_of rig isog fac cc rc isogCrit_holds
end SG

end
end
end MiddleDegreeVanishing
end
end
