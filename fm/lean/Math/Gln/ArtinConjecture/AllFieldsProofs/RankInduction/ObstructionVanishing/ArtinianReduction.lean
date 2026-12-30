import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.ObstructionVanishing.TwistedRing
import Gln.ArtinConjecture.AllFields.GaloisPoints.DualCocycles.AlgebraRepresentations
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.ArtinianLimit.MittagLeffler
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.ArtinianLimit.Generators
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.CoefficientSubring.Existence
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.BasePointObstruction
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.RankInduction₂ ArtinAllFields.Gal ArtinAllFields.Gal.Det ArtinSoluble ArtinSoluble.CA Filter IsLocalRing

variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] {D : Setting p} {A : D.Cls} {n : ℕ} {𝔶 : Ideal (𝒰 O D.K n)}

abbrev xbar (𝔶 : Ideal (𝒰 O D.K n)) : Sol D.K n (𝒰 O D.K n ⧸ 𝔶) := (uS O D.K n).map (Ideal.Quotient.mk 𝔶)

theorem exists_base (h : IsBase A 𝔶) : ∃ (R₀ : Type) (_ : CommRing R₀) (_ : IsCNL R₀) (_ : Algebra ℤ_[p] R₀) (_ : Finite (ResidueField R₀))
    (φ : R₀ →+* 𝒰 O D.K n ⧸ 𝔶) (X : D.K.G →* MatrixVectorAlgebra n R₀) (l₀ : R₀) (lam₀ : 𝒰 O D.K n),
    Function.Injective φ ∧ IsLocalHom φ ∧ lam₀ ∉ 𝔶 ∧ φ l₀ = Ideal.Quotient.mk 𝔶 lam₀ ∧
    (∀ g, (X g).map φ = MatrixVectorAlgebra.mk ((xbar 𝔶).x g).y fun j => ((xbar 𝔶).x g).e j * tail j ((xbar 𝔶).x g⁻¹).y) ∧
    (∀ Y : Mat n R₀, ∃ b ∈ Submodule.span R₀ (Set.range fun g : D.K.ε.ker => X g), b.y = l₀ • Y) ∧
    (∀ S₀ : A.Level, core O n D S₀.1 ≤ 𝔶 → ∀ x : D.K.G, (x : 𝔾 p) ∈ EisensteinLadder.pKer S₀.1 → X x = 1) ∧
    (∀ k : ℕ, ∃ U : OpenNormalSubgroup (𝔾 p), ∀ g u : D.K.G, (u : 𝔾 p) ∈ U →
      X (g * u) - X g ∈ (maximalIdeal R₀ ^ k) • (⊤ : Submodule R₀ (MatrixVectorAlgebra n R₀))) := by
  classical
  obtain ⟨S₀, hS₀⟩ := h.level
  have hpr := h.prime
  have lesols : ∀ S : A.Level, core O n D S.1 ≤ 𝔶 → sols O n S.1 ≤ 𝔶 := fun S hS =>
    le_trans (le_trans le_sup_left le_sup_left) hS
  have : Nontrivial (𝒰 O D.K n ⧸ 𝔶) := Ideal.Quotient.nontrivial_iff.2 hpr.ne_top
  have cB : IsCNL (𝒰 O D.K n ⧸ 𝔶) := by
    have c0 : IsCNL (𝒰 O D.K n ⧸ sols O n S₀.1) := inferInstance
    have := c0.isLocalRing; have := c0.isNoetherianRing; have := c0.isAdicComplete
    exact isCNL_of_surjective_of_nontrivial (Ideal.Quotient.factor (lesols S₀ hS₀)) (Ideal.Quotient.factor_surjective (lesols S₀ hS₀))
  have := cB.isLocalRing
  have := cB.isAdicComplete
  have lk : IsLocalHom (Ideal.Quotient.mk 𝔶) := .of_surjective _ Ideal.Quotient.mk_surjective
  have lka : IsLocalHom (Ideal.Quotient.mkₐ O 𝔶) := ⟨fun a u => lk.map_nonunit a u⟩
  have sol : ∀ S : A.Level, core O n D S.1 ≤ 𝔶 → IsSol S.1 (xbar 𝔶) := fun S hS =>
    (sols_le_ker (Ideal.Quotient.mkₐ O 𝔶)).1 fun x hx => RingHom.mem_ker.2 (Ideal.Quotient.eq_zero_iff_mem.2 (lesols S hS hx))
  have hm : ∀ a, (xbar 𝔶).co a ∈ maximalIdeal (𝒰 O D.K n ⧸ 𝔶) := fun a => by
    rw [xbar, Rep.sol_co_map]; exact map_nonunit _ _ (Rep.universalSolution_coord_mem_maximalIdeal a)
  have nu : ¬ IsUnit (p : O) := fun u => (IsScal.p_mem (p := p) (O := O)) u
  have hp0 : ((p : 𝒰 O D.K n ⧸ 𝔶)) = 0 := by
    rw [← map_natCast (Ideal.Quotient.mk 𝔶), Ideal.Quotient.eq_zero_iff_mem, ← map_natCast (algebraMap O (𝒰 O D.K n))]
    exact hS₀ (Ideal.mem_sup_left (Ideal.mem_sup_right (Ideal.subset_span (Cond.Eqn.modp (p : O) trivial nu))))
  have : CharP (𝒰 O D.K n ⧸ 𝔶) p := (CharP.charP_iff_prime_eq_zero Fact.out).2 hp0
  have hpm : ((p : 𝒰 O D.K n ⧸ 𝔶)) ∈ maximalIdeal (𝒰 O D.K n ⧸ 𝔶) := hp0 ▸ zero_mem _
  have ht : (xbar 𝔶).t = 0 := funext fun j => by
    show Ideal.Quotient.mk 𝔶 ((uS O D.K n).t j) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem]
    exact hS₀ (Ideal.mem_sup_left (Ideal.mem_sup_right (Ideal.subset_span (Cond.Eqn.zero j (Set.mem_univ _)))))
  have hs₀ := sol S₀ hS₀
  let XB : D.K.G →* MatrixVectorAlgebra n (𝒰 O D.K n ⧸ 𝔶) :=
    ⟨⟨ArtinAllFieldsProofs.CompleteLocalBaseSubring.solutionToMatrixAlgebra (xbar 𝔶), ArtinAllFieldsProofs.CompleteLocalBaseSubring.lgOf_map_one hs₀.rep ht⟩, ArtinAllFieldsProofs.CompleteLocalBaseSubring.lgOf_map_mul hs₀.rep ht⟩
  have XBa : ∀ g, XB g = ArtinAllFieldsProofs.CompleteLocalBaseSubring.solutionToMatrixAlgebra (xbar 𝔶) g := fun _ => rfl
  have one_of : ∀ g, (xbar 𝔶).x g = 1 → XB g = 1 := fun g e =>
    eq_of_toEl_eq_of_isUnit_tail (fun j => by simp [tail]) (by rw [XBa, ArtinAllFieldsProofs.CompleteLocalBaseSubring.toEl_lgOf_eq hs₀.rep ht, e, toEl_one_eq_one])
  have ym : ∀ g i l, (XB g).y i l - (1 : Mat n (𝒰 O D.K n ⧸ 𝔶)) i l ∈ maximalIdeal (𝒰 O D.K n ⧸ 𝔶) := fun g i l => by
    have := hm (.x g (.y i l))
    simpa [Sol.co, ElementCoordinate.val, XBa, ArtinAllFieldsProofs.CompleteLocalBaseSubring.solutionToMatrixAlgebra] using this
  have um : ∀ g j, (XB g).u j ∈ maximalIdeal (𝒰 O D.K n ⧸ 𝔶) := fun g j => by
    have := hm (.x g (.e j))
    simp only [Sol.co, ElementCoordinate.val] at this
    simpa [XBa, ArtinAllFieldsProofs.CompleteLocalBaseSubring.solutionToMatrixAlgebra] using Ideal.mul_mem_right _ _ this
  obtain ⟨r, a, ha⟩ := EisensteinLadder.exists_gens S₀.1
  let el : Fin r × Bool → D.K.G := fun q => if q.2 then a q.1 else (a q.1)⁻¹
  let b : (Fin r × Bool) × ((Fin (n + 1) × Fin (n + 1)) ⊕ Fin n) → 𝒰 O D.K n ⧸ 𝔶 := fun q =>
    match q.2 with
    | .inl c => (XB (el q.1)).y c.1 c.2 - (1 : Mat n (𝒰 O D.K n ⧸ 𝔶)) c.1 c.2
    | .inr j => (XB (el q.1)).u j
  have hb : ∀ q, b q ∈ maximalIdeal (𝒰 O D.K n ⧸ 𝔶) := by
    rintro ⟨q, c | j⟩
    · exact ym _ _ _
    · exact um _ _
  obtain ⟨R₀, iR, cR, alg, fin, φ, φinj, φl, hbR, hclosed⟩ := ArtinAllFieldsProofs.CompleteLocalBaseSubring.exists_sub (p := p) b hb
  let InR : MatrixVectorAlgebra n (𝒰 O D.K n ⧸ 𝔶) → Prop := fun x => (∀ i l, x.y i l ∈ φ.range) ∧ ∀ j, x.u j ∈ φ.range
  have oneR : ∀ i l, (1 : Mat n (𝒰 O D.K n ⧸ 𝔶)) i l ∈ φ.range := fun i l => by
    rw [Matrix.one_apply]; split_ifs
    · exact one_mem _
    · exact zero_mem _
  have InR_one : InR 1 := ⟨fun i l => by simpa using oneR i l, fun j => by simp [zero_mem]⟩
  have InR_mul : ∀ x y, InR x → InR y → InR (x * y) := fun x y hx hy => by
    refine ⟨fun i l => ?_, fun j => ?_⟩
    · rw [MatrixVectorAlgebra.mul_y, orderMul_apply]
      refine Subring.sum_mem _ fun m _ => Subring.mul_mem _ (Subring.mul_mem _ ?_ (hx.1 _ _)) (hy.1 _ _)
      rw [cst_zero]; split_ifs
      · exact one_mem _
      · exact zero_mem _
    · rw [MatrixVectorAlgebra.mul_u]
      exact add_mem (add_mem (mul_mem (hx.1 _ _) (hy.1 _ _)) (mul_mem (hx.1 _ _) (hy.2 _))) (mul_mem (hx.2 _) (hy.1 _ _))
  let H : Subgroup D.K.G :=
    { carrier := {g | InR (XB g) ∧ InR (XB g⁻¹)}
      mul_mem' := fun {g g'} hg hg' => ⟨by rw [map_mul]; exact InR_mul _ _ hg.1 hg'.1,
        by rw [mul_inv_rev, map_mul]; exact InR_mul _ _ hg'.2 hg.2⟩
      one_mem' := ⟨by rw [map_one]; exact InR_one, by rw [inv_one, map_one]; exact InR_one⟩
      inv_mem' := fun {g} hg => ⟨hg.2, by rw [inv_inv]; exact hg.1⟩ }
  have genR : ∀ q : Fin r × Bool, InR (XB (el q)) := fun q =>
    ⟨fun i l => by simpa [b] using add_mem (hbR (q, .inl (i, l))) (oneR i l), fun j => hbR (q, .inr j)⟩
  have KH : Subgroup.closure (Set.range a) ⊔ (EisensteinLadder.pKer S₀.1).subgroupOf D.K.G ≤ H := by
    refine sup_le ((Subgroup.closure_le _).2 (Set.range_subset_iff.2 fun i => ⟨genR (i, true), genR (i, false)⟩)) ?_
    intro g hg
    rw [Subgroup.mem_subgroupOf] at hg
    have hg' : ((g⁻¹ : D.K.G) : 𝔾 p) ∈ EisensteinLadder.pKer S₀.1 := by simpa using inv_mem hg
    refine ⟨?_, ?_⟩
    · rw [one_of g (hs₀.pKer hpm hm hg)]; exact InR_one
    · rw [one_of _ (hs₀.pKer hpm hm hg')]; exact InR_one
  have hR : ∀ c, (∀ k : ℕ, ∃ r ∈ φ.range, c - r ∈ maximalIdeal (𝒰 O D.K n ⧸ 𝔶) ^ k) → c ∈ φ.range := fun c hc =>
    hclosed c fun k => by obtain ⟨_, ⟨r₀, rfl⟩, e⟩ := hc k; exact ⟨r₀, e⟩
  have allR : ∀ g, InR (XB g) := fun g => by
    have mg : g ∈ closure ((Subgroup.closure (Set.range a) ⊔ (EisensteinLadder.pKer S₀.1).subgroupOf D.K.G : Subgroup D.K.G) : Set D.K.G) := by
      rw [← Subgroup.topologicalClosure_coe, ha]; exact Subgroup.mem_top g
    refine ⟨fun i l => ArtinAllFieldsProofs.CompleteLocalBaseSubring.mem_of_cont φ.range hR _ (ArtinAllFieldsProofs.CompleteLocalBaseSubring.isCont_lgOf_y hs₀.rep i l) (fun g' m => (KH m).1.1 i l) mg,
      fun j => ArtinAllFieldsProofs.CompleteLocalBaseSubring.mem_of_cont φ.range hR _ (ArtinAllFieldsProofs.CompleteLocalBaseSubring.isCont_lgOf_u hs₀.rep j) (fun g' m => (KH m).1.2 j) mg⟩
  have : Nonempty R₀ := ⟨0⟩
  let ψ := Function.invFun φ
  have back : ∀ g, ((XB g).map ψ).map φ = XB g := fun g => by
    ext1
    · ext i l; simpa [ψ] using Function.invFun_eq ((allR g).1 i l)
    · rename_i j; simpa [ψ] using Function.invFun_eq ((allR g).2 j)
  let X : D.K.G →* MatrixVectorAlgebra n R₀ :=
    { toFun := fun g => (XB g).map ψ
      map_one' := ArtinAllFieldsProofs.CompleteLocalBaseSubring.eq_of_map_eq_of_injective_coeff φinj (by rw [back, ArtinAllFieldsProofs.CompleteLocalBaseSubring.map_one_ringHom_coeff, map_one])
      map_mul' := fun g g' => ArtinAllFieldsProofs.CompleteLocalBaseSubring.eq_of_map_eq_of_injective_coeff φinj (by rw [ArtinAllFieldsProofs.CompleteLocalBaseSubring.map_mul_ringHom_coeff, back, back, back, map_mul]) }
  have Xφ : ∀ g, (X g).map φ = XB g := back
  have Xone : ∀ S : A.Level, core O n D S.1 ≤ 𝔶 → ∀ x : D.K.G, (x : 𝔾 p) ∈ EisensteinLadder.pKer S.1 → X x = 1 := fun S hS x hx =>
    ArtinAllFieldsProofs.CompleteLocalBaseSubring.eq_of_map_eq_of_injective_coeff φinj (by rw [Xφ, ArtinAllFieldsProofs.CompleteLocalBaseSubring.map_one_ringHom_coeff, one_of x ((sol S hS).pKer hpm hm hx)])
  obtain ⟨u, hu𝔶, hu⟩ := h.spans
  have hspan : ∀ Y : Mat n (𝒰 O D.K n ⧸ 𝔶), Ideal.Quotient.mk 𝔶 u • Y ∈
      Submodule.span (𝒰 O D.K n ⧸ 𝔶) (Set.range fun g : D.K.ε.ker => (X g).y.map φ) := by
    intro Y
    obtain ⟨Y', rfl⟩ : ∃ Y' : Mat n (𝒰 O D.K n), Y'.map (Ideal.Quotient.mk 𝔶) = Y :=
      ⟨fun i l => (Ideal.Quotient.mk_surjective (Y i l)).choose, by ext i l; exact (Ideal.Quotient.mk_surjective (Y i l)).choose_spec⟩
    have h1 := hu Y' trivial
    let Lm : Mat n (𝒰 O D.K n) →ₗ[𝒰 O D.K n] Mat n (𝒰 O D.K n ⧸ 𝔶) := (Ideal.Quotient.mkₐ (𝒰 O D.K n) 𝔶).toLinearMap.mapMatrix
    have h2 := Submodule.mem_map_of_mem (f := Lm) h1
    rw [Submodule.map_sup, Submodule.map_span] at h2
    have kill : Submodule.map Lm (𝔶 • ⊤) = ⊥ := by
      rw [eq_bot_iff, Submodule.map_le_iff_le_comap]
      intro z hz
      refine Submodule.smul_induction_on hz (fun c hc y _ => ?_) (fun y z hy hz => add_mem hy hz)
      rw [Submodule.mem_comap, map_smul, Submodule.mem_bot]
      ext i l
      simp [Algebra.smul_def, Ideal.Quotient.eq_zero_iff_mem.2 hc]
    rw [kill, sup_bot_eq] at h2
    have e1 : Lm (u • Y') = Ideal.Quotient.mk 𝔶 u • Y'.map (Ideal.Quotient.mk 𝔶) := by
      ext i l; simp [Lm, Matrix.smul_apply]; rw [Algebra.smul_def, Ideal.Quotient.algebraMap_eq]
    rw [e1] at h2
    refine (Submodule.span_le (p := (Submodule.span (𝒰 O D.K n ⧸ 𝔶) _).restrictScalars (𝒰 O D.K n))).2 ?_ h2
    rintro _ ⟨_, ⟨g, rfl⟩, rfl⟩
    refine Submodule.subset_span ⟨g, ?_⟩
    show (X g).y.map φ = Lm _
    rw [← MatrixVectorAlgebra.map_y, Xφ, XBa]
    ext i l; simp [Lm, ArtinAllFieldsProofs.CompleteLocalBaseSubring.solutionToMatrixAlgebra, xbar]
  have hu0 : Ideal.Quotient.mk 𝔶 u ≠ 0 := fun e => hu𝔶 (Ideal.Quotient.eq_zero_iff_mem.1 e)
  obtain ⟨l₀, hl₀, hl⟩ := ArtinAllFieldsProofs.CompleteLocalBaseSubring.exists_det φ (fun g : D.K.ε.ker => (X g).y) _ hu0 hspan
  obtain ⟨lam₀, hlam⟩ := Ideal.Quotient.mk_surjective (φ l₀)
  have hl𝔶 : lam₀ ∉ 𝔶 := fun m => hl₀ (by rw [← hlam]; exact Ideal.Quotient.eq_zero_iff_mem.2 m)
  have hpR : (p : R₀) ∈ maximalIdeal R₀ := by
    have e : (p : R₀) = 0 := φinj (by rw [map_natCast, hp0, map_zero])
    rw [e]; exact zero_mem _
  have hd : ∀ g i, (X g).y i i - 1 ∈ maximalIdeal R₀ := fun g i hu => by
    apply ym g i i
    rw [← Xφ g, MatrixVectorAlgebra.map_y, Matrix.map_apply, Matrix.one_apply_eq, ← map_one φ, ← map_sub]
    exact hu.map φ
  refine ⟨R₀, iR, cR, alg, fin, φ, X, l₀, lam₀, φinj, φl, hl𝔶, hlam.symm, fun g => Xφ g, fun Y => ?_, Xone,
    fun k => ArtinAllFieldsProofs.CompleteLocalBaseSubring.exists_open X (ArtinAllFieldsProofs.CompleteLocalBaseSubring.isCont_of_diag_sub_one_mem (S := S₀.1) hpR X (Xone S₀ hS₀) hd) k⟩
  have hY := hl Y
  rw [show (fun g : D.K.ε.ker => (X g).y) = ⇑MatrixVectorAlgebra.yL ∘ (fun g : D.K.ε.ker => X g) from rfl, Set.range_comp,
    Submodule.span_image] at hY
  obtain ⟨b, hb, e⟩ := hY
  exact ⟨b, hb, e⟩

end ArtinAllFieldsProofs.BasePointObstruction
