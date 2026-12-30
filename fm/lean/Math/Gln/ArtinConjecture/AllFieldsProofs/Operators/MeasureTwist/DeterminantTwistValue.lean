import Gln.ArtinConjecture.AllFieldsProofs.Operators.MeasureTwist.IsotypicSum
import Gln.ArtinConjecture.AllFieldsProofs.Operators.DeterminantTwistValue.Basic
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical
open Matrix Filter Topology Function IsLocalRing
namespace ArtinAllFieldsProofs.CentralActionTwist
open ArtinAllFields.EF.Op
open ArtinSoluble (PComplete IsFiniteZpModule)
open ArtinSoluble.L ArtinSoluble.L.Loc ArtinSoluble.L.Vec
open ArtinSoluble.C.Rec (Pole)
open ArtinAllFields.Kron (IsTest IsDist)
variable {p : ℕ} [Fact p.Prime] [Fact (7 ≤ p)] {𝔈 : Curve p} {K : PField p} [FiniteDimensional ℚ_[p] K] (F : Model 𝔈 K) (s : Bool) {N : ℕ}
  [NeZero N] {G : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] {E : Edge p G} (S : Site K E)


variable (N) in
theorem val_E (hS : S.IsUniv) (O : Type) [CommRing O] [IsLocalRing O] [IsNoetherianRing O] [IsAdicComplete (maximalIdeal O) O] [PComplete p O]
    [Algebra (Z2 p) O] [Module.Finite (Z2 p) O] (η : G →* Oˣ) (hη : ∀ g, (η g : O) - 1 ∈ maximalIdeal O)
    (hfin : ∃ n, 0 < n ∧ ∀ g, η g ^ n = 1) (ι : O →+* ℂ_[p]) (hi : Function.Injective ι) (hι : IsPoint ι)
    (hz : ∀ z : Z2 p, ι (algebraMap _ O z) = ((z : PadicAlgCl p) : ℂ_[p])) (θ : Chars G ℂ_[p]) (hθ : ∀ g, (θ g : ℂ_[p]) = ι (η g)) (hlc : IsLocallyConstant θ) (hθ1 : ∀ g, ‖(θ g : ℂ_[p]) - 1‖ < 1) (Z' : OpenSubgroup (Z2 p)ˣ) (χ : (Z2 p)ˣ →* ℂ_[p]ˣ) (hZ' : (Z' : Subgroup (Z2 p)ˣ) ≤ χ.ker) :
    ∃ uE : Pt K × Chars G ℂ_[p] → ℂ_[p], ∀ V : Set (GL (Fin N) K), IsTest .univ V → V ⊆ cpt K N → (∀ z ∈ Z', ∀ x, cen N F z * x ∈ V ↔ x ∈ V) →
      ∀ᶠ y in S.far 𝔈 ℂ_[p], F.PosOn s (triv N) y.1.χ → uE y ≠ 0 ∧ ∀ α,
        dilate (y.1.n / 2 : ℕ) (tf F (triv N) s y.1.χ (fun k => (((θ.comp S.π) k.det)⁻¹ : ℂ_[p]ˣ).val • isotypicSum F N Z' χ V k)) α =
          uE y * ∑ᶠ c : (Z2 p)ˣ ⧸ (Z' : Subgroup (Z2 p)ˣ), ((χ (Quotient.out c))⁻¹ : ℂ_[p]ˣ).val * E.val ι (mE F s N S O η hη (fun x => if cen N F (Quotient.out c) * x ∈ V then (1 : E.𝔸 O) else 0) α) y.2 := by
  classical
  have hQfin : Finite ((Z2 p)ˣ ⧸ (Z' : Subgroup (Z2 p)ˣ)) := Subgroup.quotient_finite_of_isOpen _ Z'.isOpen
  let _ : Fintype ((Z2 p)ˣ ⧸ (Z' : Subgroup (Z2 p)ˣ)) := Fintype.ofFinite _
  let ϰ : (Z2 p)ˣ →* ℂ_[p]ˣ := χ⁻¹ * ((θ.comp S.π).toMonoidHom.comp (Matrix.GeneralLinearGroup.det.comp (cen N F)))
  have hχn : ∀ z, χ z ^ Fintype.card ((Z2 p)ˣ ⧸ (Z' : Subgroup (Z2 p)ˣ)) = 1 := by
    intro z
    have h1 : ((z ^ Fintype.card ((Z2 p)ˣ ⧸ (Z' : Subgroup (Z2 p)ˣ)) : (Z2 p)ˣ) : (Z2 p)ˣ ⧸ (Z' : Subgroup (Z2 p)ˣ)) = 1 := by
      rw [QuotientGroup.mk_pow, pow_card_eq_one]
    have h2 := hZ' ((QuotientGroup.eq_one_iff _).1 h1)
    rw [MonoidHom.mem_ker, map_pow] at h2
    exact h2
  have hθn : ∃ n, 0 < n ∧ ∀ g, θ g ^ n = 1 := by
    obtain ⟨n, hn, he⟩ := hfin
    refine ⟨n, hn, fun g => Units.ext ?_⟩
    rw [Units.val_pow_eq_pow_val, hθ, ← map_pow, ← Units.val_pow_eq_pow_val, he, Units.val_one, map_one, Units.val_one]
  have hϰ : IsOfFinOrder ϰ := by
    obtain ⟨n, hn, hθn⟩ := hθn
    refine isOfFinOrder_iff_pow_eq_one.2 ⟨Fintype.card ((Z2 p)ˣ ⧸ (Z' : Subgroup (Z2 p)ˣ)) * n, Nat.mul_pos Fintype.card_pos hn, MonoidHom.ext fun z => ?_⟩
    have e : (ϰ ^ (Fintype.card ((Z2 p)ˣ ⧸ (Z' : Subgroup (Z2 p)ˣ)) * n)) z = ϰ z ^ (Fintype.card ((Z2 p)ˣ ⧸ (Z' : Subgroup (Z2 p)ˣ)) * n) := by
      simp
    rw [e, MonoidHom.one_apply]
    show ((χ z)⁻¹ * θ (S.π (Matrix.GeneralLinearGroup.det (cen N F z)))) ^ _ = 1
    rw [mul_pow, inv_pow, pow_mul, hχn, pow_mul', hθn, one_pow, one_pow, inv_one, one_mul]
  refine ⟨fun y => (vecs F N).u s ϰ y.1.n y.1.χ, ?_⟩
  intro V hV hVc hVZ
  let Φ : GL (Fin N) K → (triv N).End K ℂ_[p] := fun k => (((θ.comp S.π) k.det)⁻¹ : ℂ_[p]ˣ).val • isotypicSum F N Z' χ V k
  let h : (Z2 p)ˣ ⧸ (Z' : Subgroup (Z2 p)ˣ) → GL (Fin N) K → O := fun c g =>
    ((η (S.π g.det))⁻¹ : Oˣ).val * (if cen N F (Quotient.out c) * g ∈ V then 1 else 0)
  let w : (Z2 p)ˣ ⧸ (Z' : Subgroup (Z2 p)ˣ) → ℂ_[p] := fun c => ((χ (Quotient.out c))⁻¹ : ℂ_[p]ˣ).val
  have hdet : Continuous (fun g : GL (Fin N) K => Matrix.GeneralLinearGroup.det g) := by
    refine Units.continuous_iff.2 ⟨?_, ?_⟩
    · simp only [Function.comp_def, Matrix.GeneralLinearGroup.val_det_apply]
      exact Units.continuous_val.matrix_det
    · have e : (fun g : GL (Fin N) K => (((Matrix.GeneralLinearGroup.det g)⁻¹ : Kˣ) : K)) = fun g => ((g⁻¹ : GL (Fin N) K) : Matrix (Fin N) (Fin N) K).det := by
        funext g; rw [← map_inv, Matrix.GeneralLinearGroup.val_det_apply]
      rw [e]; exact Units.continuous_coe_inv.matrix_det
  have hηlc : IsLocallyConstant (fun g : GL (Fin N) K => ((η (S.π g.det))⁻¹ : Oˣ).val) := by
    have h1 : IsLocallyConstant (fun g : G => (η g : O)) := by
      refine IsLocallyConstant.desc _ ι ?_ hi
      have e : (ι ∘ fun g : G => (η g : O)) = fun g => (θ g : ℂ_[p]) := funext fun g => (hθ g).symm
      rw [e]; exact hlc.comp (fun u : ℂ_[p]ˣ => (u : ℂ_[p]))
    have e : (fun g : GL (Fin N) K => ((η (S.π g.det))⁻¹ : Oˣ).val) = (Ring.inverse ∘ (fun g : G => (η g : O))) ∘ (fun g : GL (Fin N) K => S.π g.det) :=
      funext fun g => (Ring.inverse_unit (η (S.π g.det))).symm
    rw [e]; exact (h1.comp _).comp_continuous (S.π.continuous.comp hdet)
  have hVcl : IsClosed V := hV.compact.isClosed
  have hind : ∀ c : (Z2 p)ˣ ⧸ (Z' : Subgroup (Z2 p)ˣ), IsLocallyConstant (fun g : GL (Fin N) K => if cen N F (Quotient.out c) * g ∈ V then (1 : O) else 0) := by
    intro c
    have hm : Continuous (fun g : GL (Fin N) K => cen N F (Quotient.out c) * g) := continuous_const.mul continuous_id
    refine (IsLocallyConstant.iff_exists_open _).2 fun g => ?_
    by_cases hg : cen N F (Quotient.out c) * g ∈ V
    · exact ⟨_, hV.isOpen.preimage hm, hg, fun x hx => by simp only [Set.mem_preimage] at hx; simp [hx, hg]⟩
    · exact ⟨_, hVcl.isOpen_compl.preimage hm, hg, fun x hx => by
        simp only [Set.mem_preimage, Set.mem_compl_iff] at hx; simp [hx, hg]⟩
  have hh : ∀ c, IsCc (h c) := by
    intro c
    refine ⟨hηlc.mul (hind c), ?_⟩
    refine HasCompactSupport.intro (hV.compact.image (continuous_const.mul continuous_id : Continuous (fun g : GL (Fin N) K => (cen N F (Quotient.out c))⁻¹ * g))) fun x hx => ?_
    have hnV : cen N F (Quotient.out c) * x ∉ V := fun hm => hx ⟨_, hm, by simp⟩
    simp only [h, if_neg hnV, mul_zero]
  have hs : ∀ c, support (h c) ⊆ cpt K N := by
    intro c g hg
    by_contra hn
    apply hg
    have hnV : cen N F (Quotient.out c) * g ∉ V := fun hm => hn ((GroupRingFactorisation.cen_mul_mem (F := F)).1 (hVc hm))
    simp only [h, if_neg hnV, mul_zero]
  have hw : ∀ c, ∃ n, 0 < n ∧ w c ^ n = 1 := fun c =>
    ⟨Fintype.card ((Z2 p)ˣ ⧸ (Z' : Subgroup (Z2 p)ˣ)), Fintype.card_pos, by
      simp only [w]; rw [← Units.val_pow_eq_pow_val, inv_pow, hχn, inv_one, Units.val_one]⟩
  have hind' : ∀ c : (Z2 p)ˣ ⧸ (Z' : Subgroup (Z2 p)ˣ), IsLocallyConstant (fun g : GL (Fin N) K => if cen N F (Quotient.out c) * g ∈ V then (1 : ℂ_[p]) else 0) := by
    intro c
    have hm : Continuous (fun g : GL (Fin N) K => cen N F (Quotient.out c) * g) := continuous_const.mul continuous_id
    refine (IsLocallyConstant.iff_exists_open _).2 fun g => ?_
    by_cases hg : cen N F (Quotient.out c) * g ∈ V
    · exact ⟨_, hV.isOpen.preimage hm, hg, fun x hx => by simp only [Set.mem_preimage] at hx; simp [hx, hg]⟩
    · exact ⟨_, hVcl.isOpen_compl.preimage hm, hg, fun x hx => by
        simp only [Set.mem_preimage, Set.mem_compl_iff] at hx; simp [hx, hg]⟩
  have hsum : ∀ (t : Finset ((Z2 p)ˣ ⧸ (Z' : Subgroup (Z2 p)ˣ))) (f : (Z2 p)ˣ ⧸ (Z' : Subgroup (Z2 p)ˣ) → GL (Fin N) K → ℂ_[p]), (∀ c, IsLocallyConstant (f c)) →
      IsLocallyConstant (fun k => ∑ c ∈ t, f c k) := by
    intro t f hf
    induction t using Finset.induction_on with
    | empty => simp only [Finset.sum_empty]; exact IsLocallyConstant.const (0 : ℂ_[p])
    | insert a t ha ih => simp only [Finset.sum_insert ha]; exact (hf a).add ih
  have hθlc : IsLocallyConstant (fun k : GL (Fin N) K => (((θ.comp S.π) k.det)⁻¹ : ℂ_[p]ˣ).val) :=
    (hlc.comp (fun u : ℂ_[p]ˣ => (u⁻¹ : ℂ_[p]ˣ).val)).comp_continuous (S.π.continuous.comp hdet)
  have hΦ : IsCc Φ := by
    have hb : IsLocallyConstant (fun k : GL (Fin N) K => ∑ c : (Z2 p)ˣ ⧸ (Z' : Subgroup (Z2 p)ˣ), ((χ (Quotient.out c))⁻¹ : ℂ_[p]ˣ).val * (if cen N F (Quotient.out c) * k ∈ V then (1 : ℂ_[p]) else 0)) :=
      hsum _ _ fun c => (IsLocallyConstant.const _).mul (hind' c)
    have eΦ : Φ = fun k => ((((θ.comp S.π) k.det)⁻¹ : ℂ_[p]ˣ).val * ∑ c : (Z2 p)ˣ ⧸ (Z' : Subgroup (Z2 p)ˣ), ((χ (Quotient.out c))⁻¹ : ℂ_[p]ˣ).val * (if cen N F (Quotient.out c) * k ∈ V then (1 : ℂ_[p]) else 0)) • (1 : (triv N).End K ℂ_[p]) := by
      funext k; simp only [Φ, isotypicSum, finsum_eq_sum_of_fintype, smul_smul]
    rw [eΦ]
    refine ⟨(hθlc.mul hb).comp (fun a : ℂ_[p] => a • (1 : (triv N).End K ℂ_[p])), ?_⟩
    refine HasCompactSupport.intro (isCompact_iUnion fun c : (Z2 p)ˣ ⧸ (Z' : Subgroup (Z2 p)ˣ) => hV.compact.image (continuous_const.mul continuous_id : Continuous (fun g : GL (Fin N) K => (cen N F (Quotient.out c))⁻¹ * g))) fun x hx => ?_
    have hnV : ∀ c : (Z2 p)ˣ ⧸ (Z' : Subgroup (Z2 p)ˣ), cen N F (Quotient.out c) * x ∉ V := fun c hm => hx (Set.mem_iUnion.2 ⟨c, _, hm, by simp⟩)
    simp [hnV]
  have hφ : ∀ z k, (∑ c : (Z2 p)ˣ ⧸ (Z' : Subgroup (Z2 p)ˣ), ((χ (Quotient.out c))⁻¹ : ℂ_[p]ˣ).val * (if cen N F (Quotient.out c) * (cen N F z * k) ∈ V then (1 : ℂ_[p]) else 0)) =
      (χ z : ℂ_[p]) * ∑ c : (Z2 p)ˣ ⧸ (Z' : Subgroup (Z2 p)ˣ), ((χ (Quotient.out c))⁻¹ : ℂ_[p]ˣ).val * (if cen N F (Quotient.out c) * k ∈ V then (1 : ℂ_[p]) else 0) := by
    intro z k
    have key : ∀ c : (Z2 p)ˣ ⧸ (Z' : Subgroup (Z2 p)ˣ), ((χ (Quotient.out (c * (QuotientGroup.mk z : (Z2 p)ˣ ⧸ (Z' : Subgroup (Z2 p)ˣ)))))⁻¹ : ℂ_[p]ˣ).val * (if cen N F (Quotient.out (c * (QuotientGroup.mk z : (Z2 p)ˣ ⧸ (Z' : Subgroup (Z2 p)ˣ)))) * k ∈ V then (1 : ℂ_[p]) else 0) =
        ((χ z)⁻¹ : ℂ_[p]ˣ).val * (((χ (Quotient.out c))⁻¹ : ℂ_[p]ˣ).val * (if cen N F (Quotient.out c) * (cen N F z * k) ∈ V then (1 : ℂ_[p]) else 0)) := by
      intro c
      obtain ⟨⟨t, ht⟩, he⟩ := QuotientGroup.mk_out_eq_mul (Z' : Subgroup (Z2 p)ˣ) (Quotient.out c * z)
      have hcz : c * (QuotientGroup.mk z : (Z2 p)ˣ ⧸ (Z' : Subgroup (Z2 p)ˣ)) = QuotientGroup.mk (Quotient.out c * z) := by
        rw [QuotientGroup.mk_mul, QuotientGroup.out_eq']
      have hc' : Quotient.out (c * (QuotientGroup.mk z : (Z2 p)ˣ ⧸ (Z' : Subgroup (Z2 p)ˣ))) = Quotient.out c * z * t := by
        rw [hcz]; exact he
      have hχt : χ t = 1 := hZ' ht
      have hV' : cen N F (Quotient.out c * z * t) * k ∈ V ↔ cen N F (Quotient.out c) * (cen N F z * k) ∈ V := by
        rw [mul_comm (Quotient.out c * z) t, map_mul, mul_assoc, hVZ t ht, map_mul, mul_assoc]
      rw [hc', map_mul, hχt, mul_one, map_mul]
      by_cases hm : cen N F (Quotient.out c) * (cen N F z * k) ∈ V
      · rw [if_pos (hV'.2 hm), if_pos hm, mul_inv, Units.val_mul]; ring
      · rw [if_neg (fun h' => hm (hV'.1 h')), if_neg hm]; simp
    have hsum2 : (∑ c : (Z2 p)ˣ ⧸ (Z' : Subgroup (Z2 p)ˣ), ((χ (Quotient.out c))⁻¹ : ℂ_[p]ˣ).val * (if cen N F (Quotient.out c) * k ∈ V then (1 : ℂ_[p]) else 0)) =
        ((χ z)⁻¹ : ℂ_[p]ˣ).val * ∑ c : (Z2 p)ˣ ⧸ (Z' : Subgroup (Z2 p)ˣ), ((χ (Quotient.out c))⁻¹ : ℂ_[p]ˣ).val * (if cen N F (Quotient.out c) * (cen N F z * k) ∈ V then (1 : ℂ_[p]) else 0) := by
      rw [← Fintype.sum_equiv (Equiv.mulRight (QuotientGroup.mk z : (Z2 p)ˣ ⧸ (Z' : Subgroup (Z2 p)ˣ)))
        (fun c => ((χ (Quotient.out (c * (QuotientGroup.mk z : (Z2 p)ˣ ⧸ (Z' : Subgroup (Z2 p)ˣ)))))⁻¹ : ℂ_[p]ˣ).val * (if cen N F (Quotient.out (c * (QuotientGroup.mk z : (Z2 p)ˣ ⧸ (Z' : Subgroup (Z2 p)ˣ)))) * k ∈ V then (1 : ℂ_[p]) else 0)) _ (fun c => rfl), Finset.mul_sum]
      exact Finset.sum_congr rfl fun c _ => key c
    rw [hsum2, ← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul]
  have hneb : ∀ z k, (ϰ z : ℂ_[p]) • Φ (cen N F z * k) = Φ k := by
    intro z k
    simp only [Φ, isotypicSum, finsum_eq_sum_of_fintype, smul_smul]
    rw [hφ z k]
    congr 1
    have eϰ : (ϰ z : ℂ_[p]) = ((χ z)⁻¹ : ℂ_[p]ˣ).val * (θ (S.π (cen N F z).det) : ℂ_[p]) := rfl
    have eθ : (θ.comp S.π) (cen N F z * k).det = θ (S.π (cen N F z).det) * (θ.comp S.π) k.det := by
      show θ (S.π (Matrix.GeneralLinearGroup.det (cen N F z * k))) = _
      rw [map_mul, map_mul, map_mul]; rfl
    rw [eϰ, eθ]
    simp only [mul_inv, Units.val_mul, Units.val_inv_eq_inv_val]
    have h1 := (θ (S.π (cen N F z).det)).ne_zero
    have h2 := (χ z).ne_zero
    have h3 := ((θ.comp S.π) k.det).ne_zero
    field_simp
  have hιη : ∀ x : G, ι ((η x)⁻¹ : Oˣ).val = ((θ x)⁻¹ : ℂ_[p]ˣ).val := by
    intro x
    rw [map_units_inv ι (η x), ← hθ, Units.val_inv_eq_inv_val]
  have hc : ∀ k, ∑ c, w c * ι (h c k) = coef (triv N) Φ k := by
    intro k
    have a0 : (triv N).shift = 0 := by simp [Weight.shift, triv]
    have hsd : Subsingleton (triv N).d := inferInstanceAs (Subsingleton Unit)
    have hl : (triv N).loc (1 : Kˣ →ₜ* ℂ_[p]ˣ) k⁻¹ = 1 := by
      simp only [Weight.loc, Weight.twist, Weight.rep, Weight.tens, a0, MonoidHom.coe_mk, OneHom.coe_mk, zpow_zero,
        Units.val_one, one_smul]
      ext u v
      have huv : u = v := Subsingleton.elim u v
      subst huv
      have hρ : ∀ M : Matrix (Fin N) (Fin N) ℂ_[p], (triv N).ρ M = 1 := by
        intro M
        first | (simp [Weight.ρ, triv]; done) | (simp [Weight.ρ, triv]; rfl)
      have h1 : ((ContinuousMonoidHom.toMonoidHom (1 : Kˣ →ₜ* ℂ_[p]ˣ)) (Matrix.GeneralLinearGroup.det k⁻¹) : ℂ_[p]) = 1 := by
        rfl
      simp only [Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
      rw [h1, one_mul]
      simp only [hρ, Matrix.one_apply_eq, Finset.prod_const_one]
    have hnd : Nonempty (triv N).d := inferInstanceAs (Nonempty Unit)
    have htr : ∀ a : ℂ_[p], Matrix.trace (a • (1 : (triv N).End K ℂ_[p])) = a := by
      intro a
      rw [Matrix.trace_smul, Matrix.trace_one, Fintype.card_eq_one_iff.2 ⟨fun _ => Classical.arbitrary _, fun x => Subsingleton.elim _ _⟩]
      simp
    have eΦk : Φ k = ((((θ.comp S.π) k.det)⁻¹ : ℂ_[p]ˣ).val * ∑ c : (Z2 p)ˣ ⧸ (Z' : Subgroup (Z2 p)ˣ), ((χ (Quotient.out c))⁻¹ : ℂ_[p]ˣ).val * (if cen N F (Quotient.out c) * k ∈ V then (1 : ℂ_[p]) else 0)) • (1 : (triv N).End K ℂ_[p]) := by
      simp only [Φ, isotypicSum, finsum_eq_sum_of_fintype, smul_smul]
    show ∑ c, w c * ι (h c k) = (Φ k * (triv N).loc (1 : Kˣ →ₜ* ℂ_[p]ˣ) k⁻¹).trace
    rw [hl, mul_one, eΦk, htr, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    simp only [w, h, map_mul, hιη]
    split_ifs <;> simp [mul_comm]
  have key := val_K F s N S O ι hi hι hz ϰ h hh hs w hw Φ hΦ hneb hc
  have hfst : Tendsto (fun y : Pt K × Chars G ℂ_[p] => y.1) (S.far 𝔈 ℂ_[p]) (far 𝔈 K) :=
    Filter.tendsto_fst.mono_left (by unfold Site.far; exact inf_le_left)
  have hne := hfst.eventually ((vecs F N).isScalars.ne_zero s ϰ hϰ)
  filter_upwards [key, hne] with y h1 h2 hpos
  refine ⟨h2 hpos, fun α => ?_⟩
  rw [h1 hpos α, finsum_eq_sum_of_fintype]
  congr 1
  refine Finset.sum_congr rfl fun c _ => ?_
  congr 2
  unfold mE
  congr 1
  funext g
  simp only [h]
  by_cases hg : cen N F (Quotient.out c) * g ∈ V <;> simp [hg, Algebra.smul_def]

end ArtinAllFieldsProofs.CentralActionTwist
