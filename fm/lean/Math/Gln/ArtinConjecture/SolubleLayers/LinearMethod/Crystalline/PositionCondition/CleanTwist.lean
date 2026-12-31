import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Crystalline.PositionCondition.UniversalCocycles

noncomputable section
open Function

namespace ArtinSoluble.L.Crys.PositionCondition
open Matrix Tate Lines

theorem of_forms {p : ℕ} [Fact p.Prime] {K : LimitField p} {Λ R ν n : Type} [CommRing Λ] [CommRing R] [Algebra Λ R] [Fintype ν] [DecidableEq ν]
    [Fintype n] [DecidableEq n] {W : MatRep K.toSubgroup ν R} {T} (hT : IsLevel K T) {Q : n → _} {ℓ θ J} (m : θ ∈ Rep.forms Λ W T Q ℓ) (un : IsUnit (θ J)) :
    ∃ F : (K.toSubgroup → ν → R) →ₗ[R] Fin (Rep.half K ν) ⊕ n → R, (∀ h ∈ trivialOn W.lin (pPlaces p), F h ∘ .inl = 0) ∧
      ∃ h : _ → _, (∀ t, h t ∈ W.cocycles Λ (T ∪ primes K Q) ∧ F (h t) = t) ∧ (∀ h, F h ∘ .inr = sf K.toSubgroup Q ℓ h ∘ Charts.sel J) ∧
        θ = θ J • minors (K := K) Q ℓ fun i => h (Pi.single (.inr i) 1) := by
  obtain ⟨M, c, cy, rfl⟩ := m
  obtain ⟨E, hE⟩ : ∃ E : Rep.Chain K R ν →ₗ[R] (K.toSubgroup → ν → R) →ₗ[R] R, ∀ c h, E c h = c.sum fun g a => a ⬝ᵥ h g :=
    ⟨Finsupp.lsum R fun g => (dotProductBilin R R).compl₂ (.proj g), by simp⟩
  let F := fun J => LinearMap.pi (Sum.elim (fun k => E (c k)) fun i => LinearMap.proj (Charts.sel J i) ∘ₗ sf K.toSubgroup Q ℓ)
  have : ∀ J, ∃ X : Matrix _ _ R, M.num Q ℓ c J = X.det ∧ ∀ x, X *ᵥ x = Sum.elim (M.B *ᵥ x) (F J fun g => M.u (M.z, g • M.z) *ᵥ x) := fun J =>
    ⟨_, rfl, fun x => by
      have mv : ∀ (f : Fin (Rep.half K ν) ⊕ n → _ → R) i, (of f *ᵥ x) i = f i ⬝ᵥ x := fun _ _ => rfl
      ext (i | i | i)
      · rfl
      · simp [mv, F, hE, Finsupp.sum, sum_dotProduct, dotProduct_mulVec]
      · by_cases h : i ∈ J <;> simp [mv, F, Charts.sel, h, dotProduct_mulVec]⟩
  choose X e hX using this
  rw [e] at un
  have k : ∀ t, X J *ᵥ (X J)⁻¹ *ᵥ t = t := by simp [un]
  simp only [hX] at k
  refine ⟨F J, fun h t => funext fun k => (Submodule.span_le (p := LinearMap.ker (E.flip h))).2 ?_ (cy k),
    fun t g => M.u (M.z, g • M.z) *ᵥ (X J)⁻¹ *ᵥ Sum.elim 0 t, fun t => (Sum.elim_eq_iff.1 (k (Sum.elim 0 t))).imp_left fun b =>
      IsSymbol.cocycle ((M.presents R).1 b) (fun g => (hT.toIsPrimeSet.diff (isLevel_pPlaces _).stable).stable g g.2) M.mem, fun _ => rfl, funext fun I => ?_⟩
  · rintro c ⟨v, m, cy⟩
    obtain ⟨x, hx⟩ := t v m
    refine (hE c h).trans ?_
    rw [← zero_dotProduct x, ← cy.zero, Finsupp.sum, Finsupp.sum, sum_dotProduct]
    exact Finset.sum_congr rfl fun g m => by rw [hx g (cy.mem g m), ← dotProduct_mulVec, sub_mulVec, one_mulVec]; rfl
  rw [Pi.smul_apply, e, e, ← nonsing_inv_mul_cancel_right _ (X I) un, det_mul, mul_comm, ← det_submatrix_equiv_self (.sumAssoc _ _ _) (_ * _)]
  have en : ∀ i j, (X I * (X J)⁻¹) i j = (X I *ᵥ (X J)⁻¹ *ᵥ Pi.single j 1) i := fun i j => by rw [mulVec_mulVec, mulVec_single_one]; rfl
  simp only [hX] at en
  set Y := (X I * (X J)⁻¹).submatrix (Equiv.sumAssoc _ _ _) (Equiv.sumAssoc _ _ _)
  have top : ∀ i j, Y (.inl i) j = if .inl i = j then 1 else 0 := fun i j => (en _ _).trans (.trans (by cases i <;> rfl)
    ((congrFun (k (Pi.single (Equiv.sumAssoc _ _ _ j) 1)) (Equiv.sumAssoc _ _ _ (.inl i))).trans (by simp [Pi.single_apply])))
  rw [← Y.fromBlocks_toBlocks, show Y.toBlocks₁₂ = 0 by ext; simp [toBlocks₁₂, top], show Y.toBlocks₁₁ = 1 by ext; simp [toBlocks₁₁, top, one_apply],
    det_fromBlocks_zero₁₂, det_one, one_mul]
  simp only [Sum.elim_zero_single]
  exact congrArg ((X J).det * det ·) (Matrix.ext fun i j => en _ _)

theorem exists_ker {R V ι κ : Type} (σ : Type) [CommRing R] [IsLocalRing R] [AddCommGroup V] [Module R V] [Fintype ι] [Fintype κ] [Fintype σ]
    (L : V →ₗ[R] ι → R) (F : V →ₗ[R] κ → R) (l : Surjective L) (f : Surjective F) (k : ∀ x, L x = 0 → F x = 0)
    (e : Fintype.card ι = Fintype.card σ + Fintype.card κ) : ∃ y : σ → V, ∀ x, F x = 0 → L x ∈ Submodule.span R (.range fun i => L (y i)) := by
  obtain ⟨s, hs⟩ := L.exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 l)
  replace hs : ∀ c, L (s c) = c := LinearMap.congr_fun hs
  obtain ⟨G, rfl⟩ : ∃ G, G ∘ₗ L = F := ⟨F ∘ₗ s, LinearMap.ext fun x => by simpa [hs, sub_eq_zero] using k (s (L x) - x)⟩
  obtain ⟨t, ht⟩ := G.exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 (.of_comp (g := L) f))
  obtain ⟨q, -⟩ := G.exact_subtype_ker_map.splitSurjectiveEquiv Subtype.val_injective ⟨t, ht⟩
  have := Module.Finite.of_surjective (.fst _ _ _ ∘ₗ q.toLinearMap) (Prod.fst_surjective.comp q.surjective)
  have := Module.Projective.of_split (q.symm.toLinearMap ∘ₗ .inl _ _ _) (.fst _ _ _ ∘ₗ q.toLinearMap) (by ext1; simp)
  have : Module.Free R (LinearMap.ker G) := Module.free_of_flat_of_isLocalRing
  have b := (Module.finBasis R (LinearMap.ker G)).reindex (Fintype.equivFinOfCardEq (α := σ) (by simpa [e] using q.finrank_eq)).symm
  exact ⟨fun i => s (b i), fun x z => (Submodule.mem_span_range_iff_exists_fun R).2 ⟨b.repr ⟨L x, z⟩, by
    simpa only [hs, Submodule.coe_sum, Submodule.coe_smul] using congrArg Subtype.val (b.sum_repr ⟨L x, z⟩)⟩⟩

theorem exists_matrix {Λ G ν N ι : Type} [CommRing Λ] [Fintype N] (u : G → Matrix ν N Λ) (F : ∀ (R : Type) [CommRing R], (Λ →+* R) → (G → ν → R) →ₗ[R] ι → R)
    (nat : ∀ (R : Type) [CommRing R] (ψ : Λ →+* R) h i, ψ (F Λ (.id Λ) h i) = F R ψ (fun g j => ψ (h g j)) i) :
    ∃ M : Matrix ι N Λ, ∀ {R : Type} [CommRing R] (ψ : Λ →+* R) x, M.map ψ *ᵥ x = F R ψ (param ψ u x) := by
  classical
  refine ⟨of fun i j => F Λ (.id Λ) (u · · j) i, fun ψ => LinearMap.congr_fun (f := mulVecLin _) (g := F _ ψ ∘ₗ param ψ u) ?_⟩
  ext j i; simp [nat]; refine congrArg (F _ ψ · i) ?_; ext; simp [param]

variable {p : ℕ} [Fact p.Prime] {C A ν n : Type} [NormedField C] [NormedAlgebra ℚ_[p] C] [NormedAlgebra (PadicAlgCl p) C]
  [IsUltrametricDist C] [CompleteSpace C] [IsAlgClosed C] [NormedCommRing A] [NormedAlgebra C A] [IsJet C A]
  [Fintype ν] [DecidableEq ν] [Fintype n] [DecidableEq n] {S : Site p C A ν}
  [NormedAlgebra (PadicAlgCl p) A] [IsScalarTower (PadicAlgCl p) C A] [NormOneClass A] [IsUltrametricDist A] [CompleteSpace A]
  (X : Geo S) {R ι : Type} [CommRing R] [Fintype ι] [DecidableEq ι] {χ : S.X} (ψ : Λ' X →+* R) (Q : n → Marked p) (e : ι → Ω S)

def Has (y : S.Slot → Ω S → R) (h : X.K.toSubgroup → ν → R) : Prop := h ∈ Coc X ψ Q ∧ ∃ z ∈ Submodule.span R (.range y), Cls X ψ (decs X h) z

def IsMultipleOfMinors (y : S.Slot → Ω S → R) (d : Finset n → R) : Prop := ∃ (u : R) (h : n → _), (∀ i, Has X ψ Q y (h i)) ∧ d = u • minors (K := X.K) Q (rws X ψ Q) h

structure Test where
  f : Λ' X
  δ : Finset n → (S.Slot → ι) → Λ' X
  Ψ : Matrix (S.Slot → Ω S) (Finset n) (Λ' X)
  lines : X.AreLines Q
  inv : ∀ {R : Type} [CommRing R] (ψ : Λ' X →+* R) (y : S.Slot → _), (∀ k, y k ∈ LocalCohomologyAboveP X ψ) → Ψ.map ψ *ᵥ form δ ψ (y · ∘ e) = ψ f • pl y
  spec : ∀ {R : Type} [CommRing R] (ψ : Λ' X →+* R), IsUnit (ψ f) → ∀ y : S.Slot → _, (∀ k, y k ∈ LocalCohomologyAboveP X ψ) →
    (∀ d, IsMultipleOfMinors X ψ Q y d → ∃ u : R, d = u • form δ ψ (y · ∘ e)) ∧
    ∀ J h, IsUnit (form δ ψ (y · ∘ e) J) → Has X ψ Q y h → co X ψ Q J h = 0 → ∃ t, h = bd X ψ t
  full : Fintype.card ι = 2 * Fintype.card S.Slot → ∀ {R : Type} [CommRing R] [IsLocalRing R] (ψ : Λ' X →+* R), Injective ψ → IsUnit (ψ f) →
    ∀ θ ∈ (letI := ψ.toAlgebra; Rep.forms (K := X.K) (Λ' X) (X.univ.map ψ) X.T Q (rws X ψ Q)), ∀ J, IsUnit (θ J) →
      (∃ (u : R) (y : S.Slot → _), (∀ k, y k ∈ LocalCohomologyAboveP X ψ) ∧ θ = u • form δ ψ (y · ∘ e)) ∧ ∀ {R : Type} [CommRing R] (ψ : Λ' X →+* R), IsUnit (ψ f) →
        (∀ c, ∃ y ∈ LocalCohomologyAboveP X ψ, y ∘ e = c) ∧ ∀ y : S.Slot → _, (∀ k, y k ∈ LocalCohomologyAboveP X ψ) → IsMultipleOfMinors X ψ Q y (form δ ψ (y · ∘ e))

variable {Q e}

theorem span_comp {y : S.Slot → Ω S → R} {c} : c ∈ Submodule.span R (.range (y · ∘ e)) ↔ ∃ z ∈ Submodule.span R (.range y), z ∘ e = c := by
  change c ∈ Submodule.span R (.range (LinearMap.funLeft R R e ∘ y)) ↔ _
  rw [Set.range_comp, ← Submodule.map_span]; rfl

theorem nor_decs_mem_of_cocycle {h} (m : h ∈ Coc X ψ Q) : scaledNormalisedCochain X ψ (decs X h) ∈ LocalCohomologyAboveP X ψ := nor_mem_localCohomologyAboveP X ψ fun u => comp_mem_cocycles_pullback (ρ := X.univ) ψ (X.dec u) (fun _ => rfl) m

set_option maxHeartbeats 800000 in
theorem exists_test (h : χ ∈ S.clean) (he : Coords X χ e) (hQ : X.AreLines Q) (lg : Large X χ e Q) : ∃ T : Test X Q e, evC X χ T.f ≠ 0 := by
  have := S.charZero
  obtain ⟨m, N, D, u, -, P, -⟩ := ((univ_rep X).mono Set.subset_union_left).exists_presents_Z1 X.complex (Bundle.level X.level Q)
  have B := fun {R : Type} [CommRing R] (ψ : Λ' X →+* R) => bijOn_param ψ P X.τ
  generalize fromRows D (u X.τ) = D at B
  obtain ⟨L, hL⟩ := exists_matrix u (fun R _ ψ => LinearMap.funLeft R R e ∘ₗ scaledNormalisedCochain X ψ ∘ₗ decs X) fun R _ ψ h i => by
    simp [scaledNormalisedCochain, whole, decs, mulVec, dotProduct, -mulVec_mulVec]
  obtain ⟨M, hM⟩ : ∃ M : Finset n → Matrix n _ (Λ' X), ∀ {R : Type} [CommRing R] (ψ : Λ' X →+* R) J x, (M J).map ψ *ᵥ x = co X ψ Q J (param ψ u x) := by
    obtain ⟨M, hM⟩ := exists_matrix u (fun R _ ψ => sf X.K.toSubgroup Q (rws X ψ Q)) fun R _ ψ h i => by cases i <;> exact ψ.map_dotProduct _ _
    exact ⟨fun J => M.submatrix (Charts.sel J) id, fun ψ J x => congrArg (· ∘ Charts.sel J) (hM ψ x)⟩
  obtain ⟨δ, f₁, f₂, Ψ, n₁, n₂, H⟩ := exists_form (σ := S.Slot) D L M (evC X χ) (by
    have := lg (param (evC X χ) u ∘ₗ (LinearMap.ker (D.map (evC X χ)).mulVecLin).subtype) (B _).2.1.injective
      (by rw [LinearMap.range_comp, Submodule.range_subtype]; exact SetLike.ext' (B _).image_eq)
    convert this using 1
    exacts [LinearMap.ext fun x => hL _ x.1, funext fun J => LinearMap.ext fun x => hM _ J x.1])
  obtain ⟨f₃, E, n₃, hE⟩ := exists_ext X _ e he.1
  obtain ⟨f, f0, ⟨g, eg⟩, U⟩ : ∃ f, evC X χ f ≠ 0 ∧ f₂ * f₃ ^ Fintype.card S.Slot ∣ f ∧ ∀ {R : Type} [CommRing R] {ψ : Λ' X →+* R}, IsUnit (ψ f) →
      IsUnit (ψ f₁) ∧ IsUnit (ψ f₃) ∧ IsUnit (ψ (den X)) ∧ IsUnit (p : R) ∧ IsUnit (ψ (.of _ (X.tor X.τ)) - 1) := by
    refine ⟨_, ?_, dvd_mul_right _ (f₁ * f₃ * den X * p * (.of _ (X.tor X.τ) - 1)), by simp +contextual⟩
    simpa [n₁, n₂, n₃, den_ne X h, NeZero.ne p, evC_of, sub_eq_zero] using fun e : χ (X.tor X.τ) = 1 => X.clean_τ χ h (e ▸ .one)
  choose u₁ u₃ ud up uτ using @U
  have par : ∀ {R : Type} [CommRing R] {ψ : Λ' X →+* R}, IsUnit (ψ f) → ∀ h ∈ Coc X ψ Q, ∃ t x, D.map ψ *ᵥ x = 0 ∧ param ψ u x = h - bd X ψ t := by
    intro R _ ψ un h m
    obtain ⟨v, hv⟩ := (uτ un).exists_left_inv
    refine ⟨v • h X.τ, (B ψ).surjOn ⟨Submodule.sub_mem _ m (bd_mem X ψ Set.subset_union_left _), ?_⟩⟩
    rw [Pi.sub_apply, cobd_apply, MatRep.lin_apply, univ_τ, smul_mulVec, one_mulVec]; linear_combination (norm := module) -hv • h X.τ
  have cls : ∀ {R : Type} [CommRing R] {ψ : Λ' X →+* R}, IsUnit (ψ f) → ∀ {x}, D.map ψ *ᵥ x = 0 → ∀ z ∈ LocalCohomologyAboveP X ψ,
      (Cls X ψ (decs X (param ψ u x)) z ↔ L.map ψ *ᵥ x = (ψ (den X) • z) ∘ e) := by
    intro R _ ψ un x d z hz
    rw [cls_iff X ψ (ud un) hz, hL]
    refine ⟨congrArg (· ∘ e), fun k => (u₃ un).smul_left_cancel.1 ?_⟩
    rw [← hE ψ _ (nor_decs_mem_of_cocycle X ψ ((B ψ).1 d).1), ← hE ψ _ (Submodule.smul_mem _ _ hz), ← k]; rfl
  have mi : ∀ {R : Type} [CommRing R] {ψ : Λ' X →+* R}, IsUnit (ψ f) → ∀ {x h t}, param ψ u x = h - bd X ψ t → ∀ J, (M J).map ψ *ᵥ x = co X ψ Q J h :=
    fun un _ _ _ e J => by rw [hM, e, map_sub, co_bd X _ (up un) hQ, sub_zero]
  refine ⟨⟨f, δ, of (fun (I : S.Slot → Ω S) (J : S.Slot → ι) => g * ∏ l, E (I l) (J l)) * Ψ, hQ, fun ψ y hy => ?_, fun ψ un y hy => ?_,
    fun card R _ _ ψ inj un θ fm J uJ => ?_⟩, f0⟩
  · rw [Matrix.map_mul, ← mulVec_mulVec, (H ψ).1, mulVec_smul]
    ext I
    have := plucker_mulVec (y := (y · ∘ e)) (E.map ψ) I
    simp only [hE ψ _ (hy _), plucker_smul₂, map_apply] at this
    simp only [Pi.smul_apply, smul_eq_mul, mulVec, dotProduct, map_apply, of_apply, map_mul, map_prod, mul_assoc, ← Finset.mul_sum, ← this, eg, map_pow]; ring
  · have sel : ∀ h, Has X ψ Q y h → ∃ t x, IsMatrixSelmerVector D L ψ (y · ∘ e) x ∧ param ψ u x = h - bd X ψ t := fun h ⟨m, z, s, c⟩ => by
      obtain ⟨t, x, d, k⟩ := par un h m
      refine ⟨t, x, ⟨d, span_comp.2 ⟨_, Submodule.smul_mem _ (ψ (den X)) s, ((cls un d z (Submodule.span_le.2 (Set.range_subset_iff.2 hy) s)).1 fun v => ?_).symm⟩⟩, k⟩
      obtain ⟨t', c⟩ := c v
      exact ⟨t' - t, fun g => by rw [map_sub, Pi.sub_apply, add_sub, ← c, k]; rfl⟩
    refine ⟨fun d ⟨a, h, s, ed⟩ => ?_, fun J h uJ s z => ?_⟩
    · choose t x s k using fun i => sel _ (s i)
      obtain ⟨b, hb⟩ := ((H ψ).2 (u₁ un)).minors _ x s
      simp only [mi un (k _)] at hb
      exact ⟨a * b, by rw [ed, mul_smul]; exact congrArg (a • ·) (funext hb)⟩
    obtain ⟨t, x, s, k⟩ := sel h s
    exact ⟨t, by rw [← sub_eq_zero, ← k, ((H ψ).2 (u₁ un)).acyclic _ J x uJ s ((mi un k J).trans z), map_zero]⟩
  let _ := ψ.toAlgebra
  obtain ⟨F, tv, h, hh, Fr, eθ⟩ := of_forms X.level fm uJ
  have half : Fintype.card S.Slot = Rep.half X.K ν := by rw [card_slot, Rep.half, index_eq, Nat.mul_div_cancel_left _ two_pos, mul_comm]
  choose t x d k using fun c => par un _ (hh c).1
  have Fx : ∀ c, F (param ψ u (x c)) = c := fun c => by
    rw [k, map_sub, (hh c).2, sub_eq_self, ← Sum.elim_comp_inl_inr (F _), tv (bd X ψ _) fun _ _ => ⟨_, fun _ _ => rfl⟩, (Fr _).trans (co_bd X ψ (up un) hQ J _),
      Sum.elim_zero_zero]
  have q := LinearEquiv.funCongrLeft R R ((Fintype.equivFinOfCardEq half).sumCongr (.refl n))
  have full := @((H ψ).2 (u₁ un)).full inj card (q.toLinearMap ∘ₗ F ∘ₗ param ψ u) fun c => ⟨_, d (q.symm c), (congrArg q (Fx _)).trans (by simp)⟩
  refine ⟨?_, fun ψ un => ⟨fun c => ?_, fun y hy => ?_⟩⟩
  · obtain ⟨y, hy⟩ := exists_ker S.Slot ((L.map ψ).mulVecLin ∘ₗ (LinearMap.ker (D.map ψ).mulVecLin).subtype)
      (LinearMap.funLeft R R Sum.inl ∘ₗ F ∘ₗ param ψ u ∘ₗ Submodule.subtype _) (fun c => let ⟨x, a, b⟩ := (full ψ (u₁ un)).1 c; ⟨⟨x, a⟩, b⟩)
      (fun c => ⟨⟨_, d (Sum.elim c 0)⟩, congrArg (· ∘ Sum.inl) (Fx (Sum.elim c 0))⟩) (fun x z => tv _ ((mem_trivialOn_iff (A := Λ' X) ((B ψ).1 x.2).1 X.reps).2
        fun v => ((cls un x.2 0 (zero_mem _)).2 (by rwa [smul_zero]) v).imp fun t k => funext ((de X v).surjective.forall.2 fun g => by
          change bd X ψ t (toK _) = param ψ u x.1 (toK _)
          rw [toK_decompositionElement]; exact ((k g).trans (zero_add _)).symm))) (by rw [Fintype.card_fin]; omega)
    obtain ⟨b, hb⟩ := ((H ψ).2 (u₁ un)).minors (fun k => L.map ψ *ᵥ (y k).1) (fun i => x (Pi.single (.inr i) 1)) fun i => ⟨d _, hy ⟨_, d _⟩ (by ext; simp [Fx])⟩
    simp only [mi un (k _), hL] at hb
    exact ⟨θ J * b, _, fun k => nor_decs_mem_of_cocycle X ψ ((B ψ).1 (y k).2).1, eθ.trans (by rw [mul_smul]; exact congrArg (θ J • ·) (funext hb))⟩
  · obtain ⟨x, d, rfl⟩ := (full ψ (u₁ un)).1 c
    exact ⟨_, nor_decs_mem_of_cocycle X ψ ((B ψ).1 d).1, (hL ψ x).symm⟩
  obtain ⟨a, x, s, k⟩ := (full ψ (u₁ un)).2 (y · ∘ e)
  simp only [hM] at k
  refine ⟨a, fun i => param ψ u (x i), fun i => ⟨((B ψ).1 (s i).1).1, ?_⟩, funext k⟩
  obtain ⟨z, m, ez⟩ := span_comp.1 (s i).2
  replace m := Submodule.smul_mem _ (ud un).unit⁻¹.1 m
  exact ⟨_, m, (cls un (s i).1 _ (Submodule.span_le.2 (Set.range_subset_iff.2 hy) m)).2 (by rw [smul_smul, (ud un).mul_val_inv, one_smul, ez])⟩

variable {X ψ} in
theorem IsMultipleOfMinors.sub {y d} (t : IsMultipleOfMinors X ψ Q y d) (up : IsUnit (p : R)) (hQ : X.AreLines Q) (e : ι ↪ n) {J : Finset ι} (un : IsUnit (d (J.map e))) :
    IsMultipleOfMinors X ψ (Q ∘ e) y fun J => d (J.map e) := by
  let _ := ψ.toAlgebra
  obtain ⟨u, h, s, rfl⟩ := t
  let M := fun J => of fun i j => co X ψ Q J (h j) i
  have un : IsUnit (M (J.map e)).det := isUnit_of_mul_isUnit_right un
  obtain ⟨g, s, k⟩ : ∃ g : n → _, (∀ j, Has X ψ Q y (g j)) ∧ ∀ I i j, co X ψ Q I (g j) i = (M I * (M (J.map e))⁻¹) i j := by
    generalize (M (J.map e))⁻¹ = c
    choose m z sp t k using s
    exact ⟨fun j => ∑ i, c i j • h i, fun j => ⟨sum_mem fun i _ => Submodule.smul_mem _ _ (m i), ∑ i, c i j • z i,
      sum_mem fun i _ => Submodule.smul_mem _ _ (sp i), fun v => ⟨∑ i, c i j • t i v, fun g => by simp [k, Finset.sum_add_distrib, -cobd_apply]⟩⟩,
      fun I i j => by simp [M, Matrix.mul_apply, mul_comm]⟩
  have z : ∀ (I : Finset ι) j, ∀ i ∉ Set.range e, co X ψ Q (I.map e) (g j) i = (1 : Matrix n n R) i j := fun I j i n => by
    rw [← mul_nonsing_inv _ un, ← k]; simp at n; simp [co, Charts.sel, n]
  refine ⟨u * (M (J.map e)).det, g ∘ e, fun j => ⟨(mem_sub ((univ_rep X).base R) hQ.1 (fun i => line X ψ up (hQ.frob i)) e).2
    ⟨(s _).1, fun i n => (z ∅ (e j) i n).trans (one_apply_ne' fun h => n ⟨j, h⟩)⟩, (s _).2⟩, funext fun I => ?_⟩
  change u * (M _).det = _ * (of fun i j => co X ψ (Q ∘ e) I (g (e j)) i).det
  rw [← nonsing_inv_mul_cancel_right _ (M (I.map e)) un, det_mul, ← mul_assoc, mul_right_comm,
    twoBlockTriangular_det (_ * _) (· ∈ Set.range e) fun i n j m => by rw [← k, z _ _ _ n, one_apply_ne' (ne_of_mem_of_not_mem m n)],
    show toSquareBlockProp (M (I.map e) * (M (J.map e))⁻¹) (· ∉ Set.range e) = 1 from Matrix.ext fun i j => (k (I.map e) i j).symm.trans (by simp [z _ _ _ i.2, one_apply, Subtype.ext_iff]),
    det_one, mul_one]
  congr 1
  convert (det_submatrix_equiv_self (Equiv.ofInjective e e.injective) _).symm
  ext i j; by_cases h : i ∈ I <;> simp [toSquareBlockProp, ← k, co, Charts.sel, h] <;> rfl

end ArtinSoluble.L.Crys.PositionCondition
