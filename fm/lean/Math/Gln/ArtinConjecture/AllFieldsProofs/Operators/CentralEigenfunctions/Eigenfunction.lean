import Gln.ArtinConjecture.AllFieldsProofs.Operators.MeasureTwist.CentreAction
import Gln.ArtinConjecture.AllFields.EveryField.Operators.Measure
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.GaloisRepresentations.Systems.ShearAlgebra
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical
open Matrix Filter Topology Function IsLocalRing
namespace ArtinAllFieldsProofs.CentralEigenfunction
open ArtinAllFields.EF.Op ArtinAllFieldsProofs.CentralActionTwist
open ArtinSoluble (PComplete IsFiniteZpModule)
open ArtinSoluble.L ArtinSoluble.L.Loc ArtinSoluble.L.Vec
variable {p : ℕ} [Fact p.Prime] [Fact (7 ≤ p)] {𝔈 : Curve p} {K : PField p} [FiniteDimensional ℚ_[p] K] (F : Model 𝔈 K) {N : ℕ}
  [NeZero N]

theorem exists_nbhd (χ : (Z2 p)ˣ →* (Z2 p)ˣ) (hχ : IsLocallyConstant χ) :
    ∃ W : Set (GL (Fin N) K), IsOpen W ∧ IsCompact W ∧ (1 : GL (Fin N) K) ∈ W ∧ W ⊆ cpt K N ∧
      ∀ (z z' : (Z2 p)ˣ) (g : GL (Fin N) K), cen N F z⁻¹ * g ∈ W → cen N F z'⁻¹ * g ∈ W → χ z = χ z' := by
  have descentField1 : Continuous (cen N F) := ArtinSoluble.L.Vec.CoefficientExtension₂.continuous_cen F
  set C := cen N F '' {z : (Z2 p)ˣ | χ z = 1}ᶜ with hC
  have Ccpt : IsCompact C := (hχ.isOpen_fiber 1).isClosed_compl.isCompact.image descentField1
  have one_notMem_placeIdeal : (1 : GL (Fin N) K) ∉ C := by
    rintro ⟨z, hz, e⟩
    have z1 : z = 1 := act_free F z 1 (by rw [mul_one]; exact e)
    exact hz (by rw [z1]; exact map_one χ)
  have hO : Cᶜ ∈ 𝓝 (1 : GL (Fin N) K) := Ccpt.isClosed.isOpen_compl.mem_nhds one_notMem_placeIdeal
  have t : Tendsto (fun x : GL (Fin N) K × GL (Fin N) K => x.1⁻¹ * x.2) (𝓝 1 ×ˢ 𝓝 1) (𝓝 1) := by
    have c : Continuous (fun x : GL (Fin N) K × GL (Fin N) K => x.1⁻¹ * x.2) :=
      (continuous_fst.inv).mul continuous_snd
    have := c.tendsto ((1 : GL (Fin N) K), (1 : GL (Fin N) K))
    rw [nhds_prod_eq] at this
    simpa using this
  obtain ⟨W₁, hW₁, sub⟩ := Filter.mem_prod_self_iff.1 (t hO)
  obtain ⟨-, -, cptO, -⟩ := ArtinSoluble.L.Vec.exists_subgroup_cpt (K := K) (N := N)
  have one_cpt : (1 : GL (Fin N) K) ∈ cpt K N := (ArtinSoluble.L.Vec.OverconvergentVectorExistence.compactSubgroupGL K N).one_mem
  obtain ⟨W, hWsub, Wo, Wc, W1⟩ := ArtinSoluble.L.Vec.OverconvergentVectorExistence.exists_nhds (Filter.inter_mem hW₁ (cptO.mem_nhds one_cpt))
  refine ⟨W, Wo, Wc, W1, fun g hg => (hWsub hg).2, fun z z' g h h' => ?_⟩
  have m : (cen N F z⁻¹ * g)⁻¹ * (cen N F z'⁻¹ * g) ∈ Cᶜ := sub (Set.mk_mem_prod (hWsub h).1 (hWsub h').1)
  have hc : Commute (cen N F (z * z'⁻¹)) g := ArtinSoluble.L.Vec.OverconvergentVectorExistence.cen_comm F _ g
  have e : (cen N F z⁻¹ * g)⁻¹ * (cen N F z'⁻¹ * g) = cen N F (z * z'⁻¹) := by
    calc (cen N F z⁻¹ * g)⁻¹ * (cen N F z'⁻¹ * g) = g⁻¹ * (cen N F (z * z'⁻¹) * g) := by
          rw [map_mul, map_inv, map_inv, _root_.mul_inv_rev, inv_inv, mul_assoc, mul_assoc]
      _ = cen N F (z * z'⁻¹) := by rw [hc.eq, inv_mul_cancel_left]
  rw [e] at m
  have hm : χ (z * z'⁻¹) = 1 := by
    by_contra hne
    exact m ⟨z * z'⁻¹, hne, rfl⟩
  rwa [map_mul, map_inv, mul_inv_eq_one] at hm

theorem exists_eig (χ : (Z2 p)ˣ →* (Z2 p)ˣ) (hχ : IsLocallyConstant χ) :
    ∃ f₀ : GL (Fin N) K → Z2 p, IsLocallyConstant f₀ ∧ HasCompactSupport f₀ ∧ (∀ g, f₀ g ≠ 0 → g ∈ cpt K N) ∧
      f₀ 1 = 1 ∧ ∀ (z : (Z2 p)ˣ) (g : GL (Fin N) K), f₀ (cen N F z * g) = (χ z : Z2 p) * f₀ g := by
  obtain ⟨W, Wo, Wc, W1, Wsub, key⟩ := exists_nbhd F (N := N) χ hχ
  have descentField1 : Continuous (cen N F) := ArtinSoluble.L.Vec.CoefficientExtension₂.continuous_cen F
  obtain ⟨-, -, -, cptC⟩ := ArtinSoluble.L.Vec.exists_subgroup_cpt (K := K) (N := N)
  set T := {g : GL (Fin N) K | ∃ z : (Z2 p)ˣ, cen N F z⁻¹ * g ∈ W} with hT
  obtain ⟨f₀, hf₀⟩ : ∃ f₀ : GL (Fin N) K → Z2 p, ∀ g, f₀ g =
      if h : ∃ z : (Z2 p)ˣ, cen N F z⁻¹ * g ∈ W then ((χ h.choose : (Z2 p)ˣ) : Z2 p) else 0 := ⟨_, fun _ => rfl⟩
  have f₀_eq : ∀ (z : (Z2 p)ˣ) (g : GL (Fin N) K), cen N F z⁻¹ * g ∈ W → f₀ g = ((χ z : (Z2 p)ˣ) : Z2 p) := by
    intro z g h
    have ex : ∃ z : (Z2 p)ˣ, cen N F z⁻¹ * g ∈ W := ⟨z, h⟩
    rw [hf₀, dif_pos ex, key _ _ _ ex.choose_spec h]
  have f₀_zero : ∀ g : GL (Fin N) K, g ∉ T → f₀ g = 0 := by
    intro g h
    rw [hf₀]
    exact dif_neg h
  have Tc : IsCompact T := by
    have : T = (fun x : (Z2 p)ˣ × GL (Fin N) K => cen N F x.1 * x.2) '' (Set.univ ×ˢ W) := by
      ext g
      constructor
      · rintro ⟨z, h⟩
        refine ⟨(z, cen N F z⁻¹ * g), ⟨Set.mem_univ _, h⟩, ?_⟩
        show cen N F z * (cen N F z⁻¹ * g) = g
        rw [map_inv, mul_inv_cancel_left]
      · rintro ⟨⟨z, w⟩, ⟨-, hw⟩, rfl⟩
        refine ⟨z, ?_⟩
        show cen N F z⁻¹ * (cen N F z * w) ∈ W
        rwa [map_inv, inv_mul_cancel_left]
    rw [this]
    exact (isCompact_univ.prod Wc).image ((descentField1.comp continuous_fst).mul continuous_snd)
  refine ⟨f₀, ?_, ?_, ?_, ?_, ?_⟩
  · rw [IsLocallyConstant.iff_exists_open]
    intro g
    by_cases hg : g ∈ T
    · obtain ⟨z, hz⟩ := hg
      refine ⟨(fun x => cen N F z⁻¹ * x) ⁻¹' W, Wo.preimage (continuous_const.mul continuous_id), hz, fun x hx => ?_⟩
      rw [f₀_eq z x hx, f₀_eq z g hz]
    · refine ⟨Tᶜ, Tc.isClosed.isOpen_compl, hg, fun x hx => ?_⟩
      rw [f₀_zero x hx, f₀_zero g hg]
  · refine HasCompactSupport.intro Tc fun x hx => f₀_zero x hx
  · intro g hg
    by_cases h : g ∈ T
    · obtain ⟨z, hz⟩ := h
      exact ArtinSoluble.L.Vec.GroupRingFactorisation.cen_mul_mem.1 (Wsub hz)
    · exact absurd (f₀_zero g h) hg
  · rw [f₀_eq 1 1 (by rw [inv_one, map_one, one_mul]; exact W1), map_one, Units.val_one]
  · intro z g
    by_cases h : g ∈ T
    · obtain ⟨w, hw⟩ := h
      have e : cen N F (z * w)⁻¹ * (cen N F z * g) = cen N F w⁻¹ * g := by
        rw [_root_.mul_inv_rev, map_mul, mul_assoc, map_inv (cen N F) z, inv_mul_cancel_left]
      have hw' : cen N F (z * w)⁻¹ * (cen N F z * g) ∈ W := by rw [e]; exact hw
      rw [f₀_eq (z * w) _ hw', f₀_eq w g hw, map_mul, Units.val_mul]
    · have h' : cen N F z * g ∉ T := by
        rintro ⟨w, hw⟩
        refine h ⟨z⁻¹ * w, ?_⟩
        have e : cen N F (z⁻¹ * w)⁻¹ * g = cen N F w⁻¹ * (cen N F z * g) := by
          rw [_root_.mul_inv_rev, inv_inv, map_mul, mul_assoc]
        rw [e]; exact hw
      rw [f₀_zero _ h', f₀_zero g h, mul_zero]


theorem lc_inv {q : ℕ} {G : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule q G] {Λ : Type} [CommRing Λ]
    [IsLocalRing Λ] [PComplete q Λ] (η : G →* Λˣ) (hη : ∀ g, (η g : Λ) - 1 ∈ maximalIdeal Λ) (e : ℕ) :
    IsLocallyConstant fun x : G => Ideal.Quotient.mk (maximalIdeal Λ ^ e) (((η x)⁻¹ : Λˣ) : Λ) := by
  have hinv : ∀ x : G, (((η⁻¹) x : Λˣ) : Λ) - 1 ∈ maximalIdeal Λ := by
    intro x
    rw [MonoidHom.inv_apply]
    have d : (((η x)⁻¹ : Λˣ) : Λ) - 1 = -((((η x)⁻¹ : Λˣ) : Λ) * ((η x : Λ) - 1)) := by
      rw [mul_sub, Units.inv_mul, mul_one]; ring
    rw [d]
    exact neg_mem (Ideal.mul_mem_left _ _ (hη x))
  obtain ⟨U, hU⟩ := ArtinSoluble.Iwasawa.AdicCont.of_sub_one_mem (p := q) (J := maximalIdeal Λ)
    (PComplete.mem_maximalIdeal q Λ) (χ := η⁻¹) hinv e
  rw [IsLocallyConstant.iff_exists_open]
  intro x
  refine ⟨(fun y => x⁻¹ * y) ⁻¹' (U : Set G), U.isOpen.preimage (continuous_const.mul continuous_id), ?_, fun y hy => ?_⟩
  · show x⁻¹ * x ∈ (U : Set G)
    rw [inv_mul_cancel]; exact U.one_mem
  · rw [Ideal.Quotient.eq]
    have d : (((η y)⁻¹ : Λˣ) : Λ) - (((η x)⁻¹ : Λˣ) : Λ) =
        (((η x)⁻¹ : Λˣ) : Λ) * ((((η⁻¹) (x⁻¹ * y)) : Λˣ) - 1) := by
      rw [MonoidHom.inv_apply, mul_sub, mul_one, ← Units.val_mul, ← mul_inv, ← map_mul, mul_inv_cancel_left]
    rw [d]
    exact Ideal.mul_mem_left _ _ (hU _ hy)

end ArtinAllFieldsProofs.CentralEigenfunction
