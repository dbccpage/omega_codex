import Gln.ArtinConjecture.AllFieldsProofs.PotentialDiagonalizability.ElementaryDivisors.DeRhamComponents
import Gln.ArtinConjecture.AllFieldsProofs.PotentialDiagonalizability.ElementaryDivisors.Uniqueness
set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace ArtinAllFieldsProofs.GaloisActionBdRComponents
open PadicHodge ArtinAllFieldsProofs.PotentialDiagonalisability
open scoped TensorProduct Matrix Classical

variable {p : ℕ} [Fact p.Prime] {n : ℕ}

theorem lamOfK_anti {𝒦 E : PadicCoeffField p} {N : ℕ} (st : Fin N → SgK 𝒦 E × ℕ) (τ : SgK 𝒦 E) :
    Antitone (lamOfK n st τ) := fun l l' hl => by
  unfold lamOfK
  refine Finset.card_le_card fun i hi => ?_
  simp only [Finset.mem_filter] at hi ⊢
  exact ⟨hi.1, hi.2.1, lt_of_le_of_lt (Fin.le_def.1 hl) hi.2.2⟩

theorem liftLam_anti {𝒦 E : PadicCoeffField p} (lam : SgK 𝒦 E → Fin n → ℕ) (hl : ∀ τ, Antitone (lam τ)) (σ : Sg E) :
    Antitone (liftLam lam σ) := fun l l' h => by
  simp only [liftLam]
  split_ifs with e
  · exact hl _ h
  · exact le_rfl

theorem liftWeight_galoisSmulEmbedding {𝒦 E : PadicCoeffField p} (lam : SgK 𝒦 E → Fin n → ℕ) {g : Γ p} (hg : g ∈ 𝒦.fixingSubgroup) (σ : Sg E) :
    liftLam lam (gS g σ) = liftLam lam σ := by
  have hfix : ∀ b : 𝒦, g (b : Qp p) = b := fun b => (IntermediateField.mem_fixingSubgroup_iff _ _).1 hg _ b.2
  have e : (Lies (𝒦 := 𝒦) (gS g σ)) = Lies (𝒦 := 𝒦) σ := by
    funext τ
    refine propext ⟨fun h b => ?_, fun h b => ?_⟩
    · have := h b
      rw [galoisSmulEmbedding_apply, ← hfix b] at this
      exact g.injective this
    · rw [galoisSmulEmbedding_apply, h b, hfix b]
  unfold liftLam
  rw [e]

variable {E : PadicCoeffField p} [FiniteDimensional ℚ_[p] E]

theorem mat_ext (hC : T.Cmp p) {X Y : Matrix (Fin n) (Fin n) (BdRPlusWithCoefficients p (OE E))}
    (h : ∀ σ, X.map (cS hC σ) = Y.map (cS hC σ)) : X = Y :=
  Matrix.ext fun i j => (cmp E hC).symm.injective (funext fun σ => congrFun (congrFun (h σ) i) j)

theorem glue (hC : T.Cmp p) (H : Sg E → GL (Fin n) (BdRPlus p)) :
    ∃ G : GL (Fin n) (BdRPlusWithCoefficients p (OE E)), ∀ σ, G.val.map (cS hC σ) = (H σ).val :=
  ⟨Matrix.GeneralLinearGroup.map (cmp E hC).toRingHom
    ⟨Matrix.of fun i j σ => (H σ).val i j, Matrix.of fun i j σ => (H σ)⁻¹.val i j,
      by ext i j σ; simpa [Matrix.mul_apply, Matrix.one_apply, ite_apply] using
        congrFun (congrFun (H σ).mul_inv i) j,
      by ext i j σ; simpa [Matrix.mul_apply, Matrix.one_apply, ite_apply] using
        congrFun (congrFun (H σ).inv_mul i) j⟩, fun σ => Matrix.ext fun i j => cS_cmp hC σ _⟩

theorem galoisEmbeddingAction_mul (g h : Γ p) (σ : Sg E) : gS (g * h) σ = gS g (gS h σ) := by ext a; rfl

set_option maxHeartbeats 1000000 in
theorem l8core' (B : Base p) (ϖ : OE E) (hE : IsSplittingCoefficientField B E ϖ) {N : ℕ}
    (st : Fin N → SgK B.𝒦 E × ℕ) (𝒜 : Matrix (Fin n) (Fin n) (AinfWithCoefficients p (OE E)))
    (δ : Dat (liftLam (lamOfK n st)) (inc (le_refl E))) (ρV : Γ p → GL (Fin n) (OE E)) (hD : IsDatOf 𝒜 δ)
    (hinv : ∀ g ∈ B.𝒦.fixingSubgroup, (ρV g).val.map ((rB p _).comp (aR p _)) * δ.P.map (mσ _ g).B = δ.P) :
    ∃ δ' : Dat (liftLam (lamOfK n st)) (inc (le_refl E)), δ'.P = δ.P ∧ δ'.A0 = δ.A0 ∧ IsDatOf 𝒜 δ' ∧
      ∀ g ∈ B.𝒦.fixingSubgroup, δ'.γ.val.map (gD _ g) = δ'.γ.val := by
  classical
  set G := B.𝒦.fixingSubgroup with hG
  have hB := bdRPlusProperties_holds p
  have hC : T.Cmp p := deRham_component_decomposition
  have hDR : T.DeRhamRingEmbedding p (OE E) := (bas p).D _ (integers_isCoefficientRing E)
  obtain ⟨f, -, hf⟩ := hB.alg
  obtain ⟨_, _, hξ⟩ := hB.dom
  set ξ : BdRPlus p := aD p (xi p) with hξdef
  have hu : ∀ g : Γ p, ∃ u : (BdRPlus p)ˣ, σDp g ξ = u * ξ := by
    intro g
    obtain ⟨t, ht, htσ, -⟩ := hB.t
    have hε : IsUnit (algClosureToBdRPlus p (epsL g : Qp p)) := isUnit_algebraMap_deRham hB (epsL g).ne_zero
    have a2 : Associated (algClosureToBdRPlus p (epsL g : Qp p) * t) (σDp g ξ) := by
      rw [← htσ g]; exact ht.map (σDp g)
    have a1 : Associated ξ (σDp g ξ) :=
      ht.symm.trans ((associated_unit_mul_left t _ hε).symm.trans a2)
    obtain ⟨u, hu⟩ := a1
    exact ⟨u, by rw [← hu, mul_comm]⟩
  choose uu huu using hu
  set PT : Matrix (Fin n) (Fin n) (BdRPlusWithCoefficients p (OE E)) := δ.P.map (ιH hDR) with hPT
  have lat : PT * δ.γ.val = δ.M.val * Del (liftLam (lamOfK n st)) (inc (le_refl E)) := by rw [hPT, ιH_eq]; exact δ.lat
  have hinc : inc (le_refl E) = AlgHom.id ℤ_[p] (OE E) := by ext x; rfl
  have hDelS : ∀ σ, (Del (liftLam (lamOfK n st)) (inc (le_refl E))).map (cS hC σ) = Matrix.diagonal fun l => ξ ^ liftLam (lamOfK n st) σ l := by
    intro σ; rw [hinc, Del_cmp hC, Matrix.diagonal_map (map_zero _)]; simp only [cS_cmp]; rfl
  have latS : ∀ σ, PT.map (cS hC σ) * (δ.γ.val.map (cS hC σ)) =
      (δ.M.val.map (cS hC σ)) * Matrix.diagonal (fun l => ξ ^ liftLam (lamOfK n st) σ l) := by
    intro σ; rw [← Matrix.map_mul, lat, Matrix.map_mul, hDelS]
  let RT : Γ p → GL (Fin n) (BdRPlusWithCoefficients p (OE E)) := fun g =>
    Matrix.GeneralLinearGroup.map ((ιH hDR).comp ((rB p _).comp (aR p _))) (ρV g)
  have hRT : ∀ g ∈ G, (RT g).val * PT.map (gD _ g) = PT := by
    intro g hg
    have k := congrArg (·.map (ιH hDR)) (hinv g hg)
    simp only [Matrix.map_mul] at k
    convert k using 2
    · ext i j; simp [RT, Matrix.GeneralLinearGroup.map_apply]
    · ext i j; simp [hPT, ιH_eq, hDR.iota_σ]
  have hRTS : ∀ g ∈ G, ∀ σ, ((RT g).val.map (cS hC σ)) * (PT.map (cS hC ((gS g).symm σ))).map (σDp g) =
      PT.map (cS hC σ) := by
    intro g hg σ
    conv_rhs => rw [← hRT g hg]
    rw [Matrix.map_mul]; congr 1
    ext i j; simp [Matrix.map_apply, component_deRhamGalois hB hC]
  have eqv : Equivalence (fun σ τ : Sg E => ∃ h ∈ G, gS h σ = τ) :=
    ⟨fun σ => ⟨1, G.one_mem, by ext a; rfl⟩,
     fun ⟨h, hh, e⟩ => ⟨h⁻¹, G.inv_mem hh, by rw [← e]; ext a; exact h.symm_apply_apply _⟩,
     fun ⟨h, hh, e⟩ ⟨h', hh', e'⟩ => ⟨h' * h, G.mul_mem hh' hh, by rw [← e', ← e]; ext a; rfl⟩⟩
  letI SE : Setoid (Sg E) := ⟨_, eqv⟩
  let rep : Sg E → Sg E := fun σ => (Quotient.mk SE σ).out
  have hrep : ∀ σ, ∃ h ∈ G, gS h (rep σ) = σ := fun σ => Quotient.mk_out σ
  have rep_gS : ∀ g ∈ G, ∀ σ, rep (gS g σ) = rep σ := fun g hg σ => by
    simp only [rep]; rw [Quotient.sound (show σ ≈ gS g σ from ⟨g, hg, rfl⟩)]
  choose hh hhG hhσ using hrep
  let S : Sg E → Subgroup (Γ p) := fun σ0 => G ⊓ (σ0.fieldRange).fixingSubgroup
  have memS : ∀ σ0 g, g ∈ S σ0 ↔ g ∈ G ∧ ∀ a, g (σ0 a) = σ0 a := by
    intro σ0 g
    simp only [S, Subgroup.mem_inf, IntermediateField.mem_fixingSubgroup_iff, AlgHom.mem_fieldRange]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨h1, fun a => h2 _ ⟨a, rfl⟩⟩
    · rintro ⟨h1, h2⟩; exact ⟨h1, fun x ⟨a, ha⟩ => ha ▸ h2 a⟩
  have Sopen : ∀ σ0, IsOpen (S σ0 : Set (Γ p)) := by
    intro σ0
    obtain ⟨U, hU, hU'⟩ := exists_open_subgroup_fix_embeddings E
    obtain ⟨V, hV, hV'⟩ := exists_open_subgroup_fix_embeddings B.𝒦
    refine Subgroup.isOpen_mono (H₁ := U ⊓ V) (fun g hg => (memS σ0 g).2 ⟨?_, fun a => hU' g hg.1 σ0 a⟩)
      (by rw [Subgroup.coe_inf]; exact hU.inter hV)
    exact (IntermediateField.mem_fixingSubgroup_iff _ _).2 fun x hx => hV' g hg.2 B.𝒦.val ⟨x, hx⟩
  have hcore : ∀ σ0 : Sg E, ∃ (γ0 : GL (Fin n) (Qp p)) (M0 : GL (Fin n) (BdRPlus p)),
      (∀ g ∈ S σ0, γ0.val.map g = γ0.val) ∧
      PT.map (cS hC σ0) * γ0.val.map (algClosureToBdRPlus p) = M0.val * Matrix.diagonal (fun l => ξ ^ liftLam (lamOfK n st) σ0 l) := by
    intro σ0
    set Pσ := PT.map (cS hC σ0) with hPσ
    let γσ := Matrix.GeneralLinearGroup.map (cS hC σ0) δ.γ
    let Mσ := Matrix.GeneralLinearGroup.map (cS hC σ0) δ.M
    have lσ : Pσ * γσ.val = Mσ.val * Matrix.diagonal (fun l => ξ ^ liftLam (lamOfK n st) σ0 l) := latS σ0
    set c := ∑ l, liftLam (lamOfK n st) σ0 l with hc
    have hle : ∀ l, liftLam (lamOfK n st) σ0 l ≤ c := fun l =>
      Finset.single_le_sum (f := fun l => liftLam (lamOfK n st) σ0 l) (fun _ _ => Nat.zero_le _) (Finset.mem_univ l)
    let Qσ := γσ.val * Matrix.diagonal (fun l => ξ ^ (c - liftLam (lamOfK n st) σ0 l)) * (Mσ⁻¹).val
    have hdd : Matrix.diagonal (fun l => ξ ^ liftLam (lamOfK n st) σ0 l) * Matrix.diagonal (fun l => ξ ^ (c - liftLam (lamOfK n st) σ0 l)) =
        ξ ^ c • (1 : Matrix (Fin n) (Fin n) (BdRPlus p)) := by
      rw [Matrix.diagonal_mul_diagonal, Matrix.smul_one_eq_diagonal]
      congr 1; funext l; rw [← pow_add, Nat.add_sub_cancel' (hle l)]
    have hPQ : Pσ * Qσ = ξ ^ c • (1 : Matrix (Fin n) (Fin n) (BdRPlus p)) := by
      calc Pσ * Qσ = (Pσ * γσ.val) * Matrix.diagonal (fun l => ξ ^ (c - liftLam (lamOfK n st) σ0 l)) * (Mσ⁻¹).val := by
            simp only [Qσ, Matrix.mul_assoc]
        _ = Mσ.val * (ξ ^ c • (1 : Matrix _ _ _)) * (Mσ⁻¹).val := by
            rw [lσ, Matrix.mul_assoc Mσ.val, hdd]
        _ = ξ ^ c • (1 : Matrix _ _ _) := by
            rw [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one]
    have hstab : ∀ g ∈ S σ0, ∃ r : GL (Fin n) (BdRPlus p), r.val * Pσ.map (σDp g) = Pσ := by
      intro g hg
      obtain ⟨hgG, hgf⟩ := (memS σ0 g).1 hg
      have hs : (gS g).symm σ0 = σ0 := by
        rw [Equiv.symm_apply_eq]; ext a; exact (hgf a).symm
      refine ⟨Matrix.GeneralLinearGroup.map (cS hC σ0) (RT g), ?_⟩
      have := hRTS g hgG σ0
      rw [hs] at this
      exact this
    obtain ⟨γ0, M0, μ, hμ, hfix, heq⟩ := core hB n c (S σ0) Pσ Qσ (Sopen σ0) hPQ hstab
    have hμe : liftLam (lamOfK n st) σ0 = μ := by
      let γ0' := Matrix.GeneralLinearGroup.map f γ0
      have hγ0' : γ0'.val = γ0.val.map (algClosureToBdRPlus p) := by rw [← hf]; rfl
      refine elementaryDivisor_exponent_unique hξ (liftLam_anti _ (lamOfK_anti st) σ0) hμ (γσ⁻¹ * γ0') (Mσ⁻¹ * M0) ?_
      have e1 : Matrix.diagonal (fun l => ξ ^ liftLam (lamOfK n st) σ0 l) = (Mσ⁻¹).val * Pσ * γσ.val := by
        rw [Matrix.mul_assoc, lσ, ← Matrix.mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one,
          Matrix.one_mul]
      rw [e1, Units.val_mul, Units.val_mul]
      calc (Mσ⁻¹).val * Pσ * γσ.val * ((γσ⁻¹).val * γ0'.val) = (Mσ⁻¹).val * (Pσ * γ0'.val) := by
            rw [Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc γσ.val, ← Units.val_mul, mul_inv_cancel,
              Units.val_one, Matrix.one_mul]
        _ = (Mσ⁻¹).val * M0.val * Matrix.diagonal (fun l => ξ ^ μ l) := by rw [hγ0', heq, Matrix.mul_assoc]
    refine ⟨γ0, M0, hfix, ?_⟩
    rw [hμe]; exact heq
  choose γ0 M0 hfix0 heq0 using hcore
  have wd : ∀ σ0 (k1 k2 : Γ p), k1 ∈ G → k2 ∈ G → gS k1 σ0 = gS k2 σ0 →
      (γ0 σ0).val.map k1 = (γ0 σ0).val.map k2 := by
    intro σ0 k1 k2 h1 h2 e
    have hk : k2⁻¹ * k1 ∈ S σ0 := (memS σ0 _).2 ⟨G.mul_mem (G.inv_mem h2) h1, fun a => by
      have := congrArg (fun τ : Sg E => τ a) e
      simp only [galoisSmulEmbedding_apply] at this
      show k2.symm (k1 (σ0 a)) = σ0 a
      rw [this, AlgEquiv.symm_apply_apply]⟩
    have := congrArg (fun X => X.map k2) (hfix0 σ0 _ hk)
    simp only [Matrix.map_map] at this
    rw [← this]
    congr 1; funext x; show k1 x = k2 (k2.symm (k1 x)); exact (AlgEquiv.apply_symm_apply _ _).symm
  let Γc : Sg E → GL (Fin n) (BdRPlus p) := fun σ =>
    Matrix.GeneralLinearGroup.map (f.comp (hh σ).toAlgHom.toRingHom) (γ0 (rep σ))
  have hΓc : ∀ σ, (Γc σ).val = ((γ0 (rep σ)).val.map (hh σ)).map (algClosureToBdRPlus p) := by
    intro σ; rw [← hf, Matrix.map_map]; rfl
  let Ud : Sg E → GL (Fin n) (BdRPlus p) := fun σ =>
    ⟨Matrix.diagonal fun l => ((uu (hh σ) : BdRPlus p)) ^ liftLam (lamOfK n st) σ l,
      Matrix.diagonal fun l => (((uu (hh σ))⁻¹ : (BdRPlus p)ˣ) : BdRPlus p) ^ liftLam (lamOfK n st) σ l,
      by simp [Matrix.diagonal_mul_diagonal, ← mul_pow], by simp [Matrix.diagonal_mul_diagonal, ← mul_pow]⟩
  let Mc : Sg E → GL (Fin n) (BdRPlus p) := fun σ =>
    Matrix.GeneralLinearGroup.map (cS hC σ) (RT (hh σ)) *
      Matrix.GeneralLinearGroup.map (σDp (hh σ)) (M0 (rep σ)) * Ud σ
  have hcomp : ∀ σ, PT.map (cS hC σ) * (Γc σ).val =
      (Mc σ).val * Matrix.diagonal (fun l => ξ ^ liftLam (lamOfK n st) σ l) := by
    intro σ
    have hσ : (gS (hh σ)).symm σ = rep σ := by rw [Equiv.symm_apply_eq]; exact (hhσ σ).symm
    have hl : liftLam (lamOfK n st) (rep σ) = liftLam (lamOfK n st) σ := by
      conv_rhs => rw [← hhσ σ]
      exact (liftWeight_galoisSmulEmbedding _ (hhG σ) _).symm
    have k := congrArg (fun X => X.map (σDp (hh σ))) (heq0 (rep σ))
    simp only [Matrix.map_mul] at k
    have k1 : ((γ0 (rep σ)).val.map (algClosureToBdRPlus p)).map (σDp (hh σ)) = (Γc σ).val := by
      rw [hΓc]; ext i j; simp [hB.alg_σ]
    have k2 : (Matrix.diagonal (fun l => ξ ^ liftLam (lamOfK n st) (rep σ) l)).map (σDp (hh σ)) =
        (Ud σ).val * Matrix.diagonal (fun l => ξ ^ liftLam (lamOfK n st) σ l) := by
      rw [Matrix.diagonal_map (map_zero _), hl]
      show _ = Matrix.diagonal (fun l => ((uu (hh σ) : BdRPlus p)) ^ liftLam (lamOfK n st) σ l) * _
      rw [Matrix.diagonal_mul_diagonal]
      congr 1; funext l; rw [map_pow, huu, mul_pow]
    have k3 := hRTS (hh σ) (hhG σ) σ
    rw [hσ] at k3
    rw [k1, k2] at k
    rw [← k3, Matrix.mul_assoc, k]
    simp only [Mc, Units.val_mul, Matrix.mul_assoc]
    rfl
  obtain ⟨γ', hγ'⟩ := glue hC Γc
  obtain ⟨M', hM'⟩ := glue hC Mc
  have lat' : PT * γ'.val = M'.val * Del (liftLam (lamOfK n st)) (inc (le_refl E)) := by
    refine mat_ext hC fun σ => ?_
    rw [Matrix.map_mul, Matrix.map_mul, hγ', hM', hDelS]; exact hcomp σ
  have fix' : ∀ g ∈ G, γ'.val.map (gD _ g) = γ'.val := by
    intro g hg
    refine mat_ext hC fun σ => ?_
    rw [Matrix.map_map, hγ']
    have hτ : gS g ((gS g).symm σ) = σ := Equiv.apply_symm_apply _ _
    have hr : rep σ = rep ((gS g).symm σ) := by
      conv_lhs => rw [← hτ]
      exact rep_gS g hg _
    ext i j
    simp only [Matrix.map_apply, Function.comp_apply]
    rw [component_deRhamGalois hB hC]
    have a0 := congrFun (congrFun (hγ' ((gS g).symm σ)) i) j
    simp only [Matrix.map_apply] at a0
    rw [a0, congrFun (congrFun (hΓc _) i) j, congrFun (congrFun (hΓc σ) i) j]
    simp only [Matrix.map_apply]
    rw [hB.alg_σ]
    congr 1
    have w := wd (rep σ) (g * hh ((gS g).symm σ)) (hh σ) (G.mul_mem hg (hhG _)) (hhG σ) (by rw [galoisEmbeddingAction_mul, hr, hhσ ((gS g).symm σ), hτ, ← hr, hhσ σ])
    rw [← hr]
    exact congrFun (congrFun w i) j
  refine ⟨⟨δ.P, δ.Q, δ.c, δ.PQ, δ.A0, δ.phi, δ.sm, γ', M', by rw [← ιH_eq hDR]; exact lat'⟩, rfl, rfl, ?_,
    fix'⟩
  unfold IsDatOf at hD ⊢
  obtain ⟨X, H, hX, hA, hH⟩ := hD
  refine ⟨X, H * δ.M⁻¹ * M', hX, hA, ?_⟩
  have e2 : Del (liftLam (lamOfK n st)) (inc (le_refl E)) * (δ.γ⁻¹).val = (δ.M⁻¹).val * PT := by
    calc Del (liftLam (lamOfK n st)) (inc (le_refl E)) * (δ.γ⁻¹).val
        = (δ.M⁻¹).val * (δ.M.val * Del (liftLam (lamOfK n st)) (inc (le_refl E))) * (δ.γ⁻¹).val := by
          rw [← Matrix.mul_assoc (δ.M⁻¹).val, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mul]
      _ = (δ.M⁻¹).val * PT := by
          rw [← lat, Matrix.mul_assoc, Matrix.mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one,
            Matrix.mul_one]
  show _ = (H * δ.M⁻¹ * M').val * Del (liftLam (lamOfK n st)) (inc (le_refl E))
  calc 𝒜.map (coeffAinfToBdRPlus p _) * X.val.map (iota p _) * γ'.val
      = (𝒜.map (coeffAinfToBdRPlus p _) * X.val.map (iota p _) * δ.γ.val) * ((δ.γ⁻¹).val * γ'.val) := by
        rw [Matrix.mul_assoc (𝒜.map (coeffAinfToBdRPlus p _) * X.val.map (iota p _)), ← Matrix.mul_assoc δ.γ.val,
          ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.one_mul]
    _ = H.val * (Del (liftLam (lamOfK n st)) (inc (le_refl E)) * (δ.γ⁻¹).val) * γ'.val := by
        rw [hH]; simp only [Matrix.mul_assoc]
    _ = H.val * (δ.M⁻¹).val * (PT * γ'.val) := by rw [e2]; simp only [Matrix.mul_assoc]
    _ = (H * δ.M⁻¹ * M').val * Del (liftLam (lamOfK n st)) (inc (le_refl E)) := by
        rw [lat']; simp only [Units.val_mul, Matrix.mul_assoc]

end ArtinAllFieldsProofs.GaloisActionBdRComponents
