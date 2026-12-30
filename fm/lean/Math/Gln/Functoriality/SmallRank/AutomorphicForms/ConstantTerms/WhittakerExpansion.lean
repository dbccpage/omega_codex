import Gln.Functoriality.SmallRank.AutomorphicForms.ConstantTerms.CosetCoefficients
section

namespace CellEstimates.MirabolicSeriesAndConstantTerms
open Matrix MeasureTheory Filter Topology

section alg
variable {n : ℕ} {R Af G X : Type} [CommRing R] [CommRing Af] [Group G] [AddCommGroup X]
  [Module ℂ X] {F : Type} [Field F] [Algebra F R] [Algebra F Af] (o : Obj n R Af G X)

lemma fstComponent_toA (a : GL (Fin (n + 1)) F) : cR (glAlgebraMap (R × Af) a) = glAlgebraMap R a := by ext; rfl
lemma sndComponent_toA (a : GL (Fin (n + 1)) F) : cf (glAlgebraMap (R × Af) a) = glAlgebraMap Af a := by ext; rfl
lemma fstComponent_mem_NN {a} (h : a ∈ NN (n + 1) (R × Af)) : cR a ∈ NN (n + 1) R := map_rowGrp _ h
lemma sndComponent_mem_NN {a} (h : a ∈ NN (n + 1) (R × Af)) : cf a ∈ NN (n + 1) Af := map_rowGrp _ h
lemma glAlgebraMap_mem_unitriangular {a} (h : a ∈ NN n F) : glAlgebraMap R a ∈ NN n R := map_rowGrp _ h
lemma df_mul (a b) : o.detAbsAwayFromPlaces (a * b) = o.detAbsAwayFromPlaces a * o.detAbsAwayFromPlaces b := by simp [Obj.detAbsAwayFromPlaces]
lemma whittaker_auxMap_mul (a b) : o.detAbsPlaces (a * b) = o.detAbsPlaces a * o.detAbsPlaces b := by simp [Obj.detAbsPlaces]
lemma df_eq_one_of_mem_unitriangular {a} (h : a ∈ NN (n + 1) Af) : o.detAbsAwayFromPlaces a = 1 := by simp [Obj.detAbsAwayFromPlaces, det_eq_one_of_mem_unitriangular h]
lemma dR_eq_one_of_mem_NN {a} (h : a ∈ NN (n + 1) R) : o.detAbsPlaces a = 1 := by simp [Obj.detAbsPlaces, det_eq_one_of_mem_unitriangular h]

noncomputable def Obj.V (g : G) (ξ : X) (u : ℝ) (a : GL (Fin (n + 1)) (R × Af)) : ℂ :=
  o.w (o.m (cR a) * g) * ((o.detAbsAwayFromPlaces (cf a) ^ ex n : ℝ) : ℂ) * o.k (u * o.detAbsAwayFromPlaces (cf a)) *
    o.Lam (o.Pi (cf a) ξ)

lemma term_eq (a : GL (Fin (n + 1)) F) (g ξ u) : o.term F a g ξ u = o.V g ξ u (glAlgebraMap _ a) := by
  simp only [Obj.term, Obj.V, fstComponent_toA, sndComponent_toA]

lemma term_eq' (a : GL (Fin (n + 1)) F) (g ξ u) {υ} (h : υ ∈ NN (n + 1) (R × Af)) :
    o.term F a (o.m (cR υ) * g) (o.Pi (cf υ) ξ) u = o.V g ξ u (glAlgebraMap _ a * υ) := by
  simp only [Obj.term, Obj.V, fstComponent_toA, sndComponent_toA, map_mul, df_mul, df_eq_one_of_mem_unitriangular o (sndComponent_mem_NN h),
    mul_one, mul_assoc, Module.End.mul_apply]

lemma V_equiv
    (h1 : ∀ υ ∈ NN (n + 1) Af, ∀ ξ, o.Lam (o.Pi υ ξ) = unipotentGenericCharacter (fun x => o.ψ₀ (0, x)) υ * o.Lam ξ)
    (h2 : ∀ υ ∈ NN (n + 1) R, ∀ g, o.w (o.m υ * g) = unipotentGenericCharacter (fun x => o.ψ₀ (x, 0)) υ * o.w g)
    (g ξ u) : ∀ υ ∈ NN (n + 1) (R × Af), ∀ a, o.V g ξ u (υ * a) = unipotentGenericCharacter o.ψ₀ υ * o.V g ξ u a := by
  intro υ h a
  have e : unipotentGenericCharacter o.ψ₀ υ = unipotentGenericCharacter (fun x => o.ψ₀ (x, 0)) (cR υ) * unipotentGenericCharacter (fun x => o.ψ₀ (0, x)) (cf υ) := by
    unfold unipotentGenericCharacter
    rw [← AddChar.map_add_eq_mul]
    congr 1
    ext <;> simp [cR, cf, Prod.fst_sum, Prod.snd_sum]
  simp only [Obj.V, map_mul, df_mul, df_eq_one_of_mem_unitriangular o (sndComponent_mem_NN h), one_mul, mul_assoc,
    Module.End.mul_apply, h1 _ (sndComponent_mem_NN h), h2 _ (fstComponent_mem_NN h), e]
  ring

lemma whittakerCoefficient_rational_translate (hp : ∀ x, 0 < o.af x) (hF : ∀ x : F, o.ψ₀ (algebraMap F _ x) = 1)
    (hV : ∀ g ξ u, ∀ υ ∈ NN (n + 1) (R × Af), ∀ a, o.V g ξ u (υ * a) = unipotentGenericCharacter o.ψ₀ υ * o.V g ξ u a)
    (r : Fin (n + 1) → F) (g ξ u) (γ : GL (Fin (n + 1)) F) :
    o.c F r g ξ u = ((o.detAbsAwayFromPlaces (glAlgebraMap Af γ) ^ ex n : ℝ) : ℂ) * o.c F (r ᵥ* (γ⁻¹).1)
      (o.m (glAlgebraMap R γ) * g) (o.Pi (glAlgebraMap Af γ) ξ) (u * o.detAbsAwayFromPlaces (glAlgebraMap Af γ)) := by
  have h : (r ᵥ* (γ⁻¹).1) ᵥ* γ.1 = r := by simp [Matrix.vecMul_vecMul]
  unfold Obj.c
  rw [← (cosMul γ h).tsum_eq, ← tsum_mul_left]
  refine tsum_congr fun y => ?_
  obtain ⟨δ, hδ, e⟩ := cosMul_out γ h y
  rw [e, term_eq, map_mul, hV _ _ _ _ (glAlgebraMap_mem_unitriangular hδ), unipotentGenericCharacter_glAlgebraMap hF, one_mul, ← term_eq]
  simp only [Obj.term, map_mul, df_mul, Module.End.mul_apply]
  have hp' : ∀ a, 0 ≤ o.detAbsAwayFromPlaces a := fun a => (hp _).le
  rw [Real.mul_rpow (hp' _) (hp' _), mul_assoc (o.m _), mul_assoc u, mul_comm (o.detAbsAwayFromPlaces (glAlgebraMap Af γ))]
  push_cast; ring
end alg

lemma cont_lc {T X Z : Type} [TopologicalSpace T] [TopologicalSpace Z] {f : T → X → Z} {p : T → X}
    (hf : ∀ ξ, Continuous (f · ξ)) (hp : ∀ t, ∀ᶠ s in 𝓝 t, p s = p t) :
    Continuous fun t => f t (p t) :=
  continuous_iff_continuousAt.mpr fun t =>
    (hf (p t)).continuousAt.congr ((hp t).mono fun s hs => by simp only [hs])

lemma cont_map {A A' : Type} [CommRing A] [CommRing A'] [TopologicalSpace A] [TopologicalSpace A']
    {n : ℕ} (f : A →+* A') (hf : Continuous f) :
    Continuous (GeneralLinearGroup.map (n := Fin n) f) :=
  Continuous.units_map _ (continuous_id.matrix_map hf)

lemma lc_Pi {H X : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [AddCommGroup X]
    [Module ℂ X] (P : H →* Module.End ℂ X) (h : ∀ ξ, IsOpen {h | P h ξ = ξ}) {T : Type}
    [TopologicalSpace T] {a : T → H} (ha : Continuous a) (ξ : X) (t : T) :
    ∀ᶠ s in 𝓝 t, P (a s) ξ = P (a t) ξ := by
  have : Continuous fun s => (a t)⁻¹ * a s := by fun_prop
  filter_upwards [((h ξ).preimage this).mem_nhds (show t ∈ _ by simp)] with s hs
  have hs' : P ((a t)⁻¹ * a s) ξ = ξ := hs
  conv_rhs => rw [← hs', ← Module.End.mul_apply, ← map_mul, mul_inv_cancel_left]

section Rn
variable {ι : Type} {K : ι → Type} [∀ v, Field (K v)] {n : ℕ}

lemma Rn'_mul {x : Fin n → ∀ v, K v} (hx : x ∈ EverywhereNonzeroVectors K n) (a : GL (Fin n) (∀ v, K v)) :
    x ᵥ* a.1 ∈ EverywhereNonzeroVectors K n := by
  intro v
  by_contra h
  push Not at h
  obtain ⟨i, hi⟩ := hx v
  have e : x = (x ᵥ* a.1) ᵥ* (a⁻¹).1 := by simp [Matrix.vecMul_vecMul]
  apply hi
  rw [e]
  generalize x ᵥ* a.1 = z at h
  simp [Matrix.vecMul, dotProduct, Finset.sum_apply, h]

lemma lastBasisRow_mem_everywhereNonzeroVectors : ee n (∀ v, K v) ∈ EverywhereNonzeroVectors K (n + 1) := fun v => ⟨Fin.last n, by simp [ee]⟩

lemma Rn'_open [Fintype ι] [∀ v, TopologicalSpace (K v)] [∀ v, T1Space (K v)] :
    IsOpen (EverywhereNonzeroVectors K n) := by
  simp only [EverywhereNonzeroVectors, Set.ofPred_forall, Set.ofPred_exists]
  exact isOpen_iInter_of_finite fun v => isOpen_iUnion fun i =>
    isOpen_ne.preimage (f := fun x : Fin n → ∀ v, K v => x i v) (by fun_prop)

lemma Rn'_dense [Fintype ι] [Nonempty ι] [∀ v, TopologicalSpace (K v)] [∀ v, T1Space (K v)]
    {F : Type} [Field F] [∀ v, Algebra F (K v)] (hd : DenseRange (algebraMap F (∀ v, K v)))
    {f g : (Fin n → ∀ v, K v) → ℂ} (hf : ContinuousOn f (EverywhereNonzeroVectors K n)) (hg : ContinuousOn g (EverywhereNonzeroVectors K n))
    (h : ∀ r : Fin n → F, r ≠ 0 → f (fun i => algebraMap F _ (r i)) = g (fun i => algebraMap F _ (r i))) :
    Set.EqOn f g (EverywhereNonzeroVectors K n) := by
  have := (DenseRange.piMap fun _ : Fin n => hd).open_subset_closure_inter (Rn'_open (K := K))
  refine Set.EqOn.of_subset_closure ?_ hf hg Set.inter_subset_left this
  rintro _ ⟨hx, r, rfl⟩
  refine h r ?_
  rintro rfl
  obtain ⟨i, hi⟩ := hx (Classical.arbitrary ι)
  simp at hi
end Rn

end CellEstimates.MirabolicSeriesAndConstantTerms
end
section

namespace CellEstimates.MirabolicSeriesAndConstantTerms
open Matrix MeasureTheory Filter Topology

lemma whittaker_aux_of_rational_points_dense (F : Type) [Field F] [Countable F] (R : Type) [CommRing R] [Algebra F R]
    [TopologicalSpace R] [IsTopologicalRing R] [SecondCountableTopology R]
    (Af : Type) [CommRing Af] [Algebra F Af] [TopologicalSpace Af] [IsTopologicalRing Af]
    [SecondCountableTopology Af] (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (X : Type) [AddCommGroup X] [Module ℂ X] (n : ℕ) (o : Obj n R Af G X)
    (X' : Set (Fin (n + 1) → R)) (em : ee n R ∈ X')
    (mu : ∀ x ∈ X', ∀ a : GL (Fin (n + 1)) R, x ᵥ* a.1 ∈ X')
    (dn : ∀ f g : (Fin (n + 1) → R) → ℂ, ContinuousOn f X' → ContinuousOn g X' →
      (∀ r : Fin (n + 1) → F, r ≠ 0 → f (fun i => algebraMap F _ (r i)) =
        g (fun i => algebraMap F _ (r i))) → Set.EqOn f g X') :
    IsPsi F o.ψ₀ → Continuous o.m → Continuous o.w →
    Continuous o.aR → (∀ x, 0 < o.aR x) → (∀ x, 0 < o.af x) →
    (∀ x : Fˣ, o.af (Units.map (algebraMap F Af : F →* Af) x) =
      (o.aR (Units.map (algebraMap F R : F →* R) x))⁻¹) →
    (∀ ξ, IsOpen {h | o.Pi h ξ = ξ}) →
    (∀ υ ∈ NN (n + 1) Af, ∀ ξ, o.Lam (o.Pi υ ξ) = unipotentGenericCharacter (fun x => o.ψ₀ (0, x)) υ * o.Lam ξ) →
    (∀ υ ∈ NN (n + 1) _, ∀ g, o.w (o.m υ * g) = unipotentGenericCharacter (fun x => o.ψ₀ (x, 0)) υ * o.w g) →
    (∀ ξ, ContinuousOn (fun t : (Fin (n + 1) → R) × G × ℝ => o.C t.1 t.2.1 ξ t.2.2)
      (X' ×ˢ Set.univ ×ˢ Set.Ioi 0)) →
    (∀ r ≠ 0, ∀ g ξ, ∀ u > 0, o.C (fun i => algebraMap F _ (r i)) g ξ u = o.c F r g ξ u) →
    (∀ ξ, ∀ u > 0, ∃ S : G → ℝ, TendstoLocallyUniformly
      (fun (s : Finset (Cos n F (ee n F))) g => ∑ y ∈ s, ‖o.term F y.1.out g ξ u‖) S atTop) →
    ∀ [MeasurableSpace (NN (n + 1) (R × Af))] [BorelSpace (NN (n + 1) (R × Af))]
      (ν : Measure (NN (n + 1) (R × Af))) (D : Set _), IsQuot (n + 1) F _ ν D →
    ∀ g₀ u₀, 0 < u₀ → o.w g₀ * o.k u₀ ≠ 0 →
    (∀ x ∈ X', ∀ g ξ, ∀ u > 0, ∀ γ : GL (Fin (n + 1)) F, o.C x g ξ u =
      ((o.detAbsAwayFromPlaces (glAlgebraMap Af γ) ^ ex n : ℝ) : ℂ) * o.C (x ᵥ* ((glAlgebraMap R γ)⁻¹ : GL _ R).1)
        (o.m (glAlgebraMap R γ) * g) (o.Pi (glAlgebraMap Af γ) ξ) (u * o.detAbsAwayFromPlaces (glAlgebraMap Af γ))) ∧
    (∀ ξ, Continuous (o.Psi g₀ u₀ ξ)) ∧
    (∀ ξ a, ∀ γ : GL (Fin (n + 1)) F, o.Psi g₀ u₀ ξ (glAlgebraMap (R × Af) γ * a) = o.Psi g₀ u₀ ξ a) ∧
    (∀ ξ a h, cR h = 1 → o.Psi g₀ u₀ (o.Pi (cf h) ξ) a = o.Psi g₀ u₀ ξ (a * h)) ∧
    (∀ ξ, ∫ υ in D, o.Psi g₀ u₀ ξ υ.1 * (unipotentGenericCharacter o.ψ₀ υ.1)⁻¹ ∂ν = o.w g₀ * o.k u₀ * o.Lam ξ) ∧
    (∀ ξ, o.Lam ξ ≠ 0 → o.Psi g₀ u₀ ξ ≠ 0) := by
  intro hψ cm cw ca pR pf prod sm hL hw cC hC hS _ _ ν D hQ g₀ u₀ hu₀ h0
  have hV := V_equiv o hL hw
  have pR' : ∀ a, 0 < o.detAbsPlaces a := fun a => pR _
  have pf' : ∀ a, 0 < o.detAbsAwayFromPlaces a := fun a => pf _
  have prod' : ∀ γ : GL (Fin (n + 1)) F, o.detAbsAwayFromPlaces (glAlgebraMap Af γ) = (o.detAbsPlaces (glAlgebraMap _ γ))⁻¹ := fun γ => by
    simp only [Obj.detAbsAwayFromPlaces, Obj.detAbsPlaces, glAlgebraMap, GeneralLinearGroup.map_det]; exact prod _
  have cC' : ∀ {T : Type} [TopologicalSpace T] (s : Set T) (x : T → _) (g : T → G) (u : T → ℝ) ξ,
      Continuous x → Continuous g → Continuous u → (∀ t ∈ s, x t ∈ X') → (∀ t, 0 < u t) →
      ContinuousOn (fun t => o.C (x t) (g t) ξ (u t)) s := fun s x g u ξ hx hg hu h1 h2 =>
    (cC ξ).comp (f := fun t => (x t, g t, u t)) (by fun_prop) fun t ht => ⟨h1 t ht, trivial, h2 t⟩
  have e51 : ∀ x ∈ X', ∀ g ξ, ∀ u > 0, ∀ γ : GL (Fin (n + 1)) F, o.C x g ξ u =
      ((o.detAbsAwayFromPlaces (glAlgebraMap Af γ) ^ ex n : ℝ) : ℂ) * o.C (x ᵥ* ((glAlgebraMap R γ)⁻¹ : GL _ R).1)
        (o.m (glAlgebraMap R γ) * g) (o.Pi (glAlgebraMap Af γ) ξ) (u * o.detAbsAwayFromPlaces (glAlgebraMap Af γ)) := by
    intro x hx g ξ u hu γ
    refine dn (fun x => o.C x g ξ u) (fun x => _ * o.C (x ᵥ* _) _ _ _)
      (cC' _ id _ _ _ continuous_id continuous_const continuous_const (fun _ h => h) fun _ => hu)
      (continuousOn_const.mul (cC' _ _ _ _ _ (by fun_prop) continuous_const continuous_const
        (fun _ h => mu _ h _) fun _ => mul_pos hu (pf' _))) (fun r hr => ?_) hx
    have hr' : r ᵥ* (γ⁻¹).1 ≠ 0 := fun h => hr (by
      have := congrArg (· ᵥ* γ.1) h
      simpa [Matrix.vecMul_vecMul] using this)
    rw [hC r hr g ξ u hu, whittakerCoefficient_rational_translate o pf hψ.2.2.2 hV r g ξ u γ, ← hC _ hr' _ _ _ (mul_pos hu (pf' _))]
    congr 2
    ext1 j
    rw [← map_inv]
    simp only [Matrix.vecMul, dotProduct, map_sum, map_mul]; rfl
  have ccR : Continuous (cR : GL (Fin (n + 1)) (R × Af) → _) := cont_map _ continuous_fst
  have ccf : Continuous (cf : GL (Fin (n + 1)) (R × Af) → _) := cont_map _ continuous_snd
  have cd : Continuous o.detAbsPlaces := ca.comp GeneralLinearGroup.continuous_det
  have coef : ∀ ξ, ∫ υ in D, o.Psi g₀ u₀ ξ υ.1 * (unipotentGenericCharacter o.ψ₀ υ.1)⁻¹ ∂ν =
      o.w g₀ * o.k u₀ * o.Lam ξ := by
    intro ξ
    choose S hS using fun ξ => hS ξ u₀ hu₀
    have cT : ∀ a ξ, Continuous fun g => o.term F a g ξ u₀ := fun a ξ => by
      unfold Obj.term; fun_prop
    have cS : ∀ ξ, Continuous (S ξ) := fun ξ => (hS ξ).continuous
      (.of_forall fun s => continuous_finsetSum _ fun y _ => (cT _ _).norm)
    have sS : ∀ ξ g, HasSum (fun y : Cos n F (ee n F) => ‖o.term F y.1.out g ξ u₀‖) (S ξ g) :=
      fun ξ g => (hS ξ).tendstoLocallyUniformlyOn.tendsto_at (Set.mem_univ g)
    have lc := lc_Pi o.Pi sm (T := NN (n + 1) (R × Af)) (a := fun υ => cf υ.1)
      (ccf.comp continuous_subtype_val) ξ
    have cg : Continuous fun υ : NN (n + 1) (R × Af) => o.m (cR υ.1) * g₀ := by fun_prop
    have := lemma51coef F _ o.ψ₀ hψ n ν D hQ (o.V g₀ ξ u₀) (hV _ _ _) (fun a => ?_) (fun υ => ?_) ?_
    · rw [show o.w g₀ * o.k u₀ * o.Lam ξ = o.V g₀ ξ u₀ 1 by simp [Obj.V, Obj.detAbsAwayFromPlaces], ← this]
      congr 1; ext υ; congr 1
      have e : ee n R = fun i => algebraMap F _ (ee n F i) := by
        ext1 i; simp only [ee, Pi.single_apply]; split_ifs <;> simp
      have e0 : ee n F ≠ 0 := fun h => by simpa [ee] using congrFun h (Fin.last n)
      rw [Obj.Psi, dR_eq_one_of_mem_NN o (fstComponent_mem_NN υ.2), mem_last.mpr (unitriangular_le_rowGrp _ (inv_mem (fstComponent_mem_NN υ.2))), e,
        hC _ e0 _ _ _ (by simpa using hu₀), Obj.c]
      simp [term_eq' o _ _ _ _ υ.2]
    · have := cont_lc (T := NN (n + 1) (R × Af)) (f := fun υ ξ => o.term F a (o.m (cR υ.1) * g₀) ξ u₀)
        (p := fun υ => o.Pi (cf υ.1) ξ)
        (fun ξ => Continuous.comp' (g := fun g => o.term F a g ξ u₀) (cT a ξ) cg) lc
      exact this.congr fun υ => term_eq' o a g₀ ξ u₀ υ.2
    · exact (sS _ _).summable.congr fun y => by rw [term_eq' o _ g₀ ξ u₀ υ.2]
    · obtain ⟨Kc, hK, hDK⟩ := hQ.2.2.2.2
      obtain ⟨B, hB⟩ := hK.bddAbove_image (cont_lc (f := fun υ ξ => S ξ (o.m (cR υ.1) * g₀))
        (p := fun υ => o.Pi (cf υ.1) ξ) (fun ξ => Continuous.comp' (g := S ξ) (cS ξ) cg) lc).continuousOn
      refine ⟨B, fun υ hυ => ?_⟩
      rw [← tsum_congr fun y : Cos n F (ee n F) => congrArg norm (term_eq' o y.1.out g₀ ξ u₀ υ.2),
        (sS _ _).tsum_eq]
      exact hB ⟨υ, hDK hυ, rfl⟩
  refine ⟨e51, fun ξ => ?_, fun ξ a γ => ?_, fun ξ a h hh => ?_, coef, fun ξ hξ h => ?_⟩
  · refine Continuous.mul (Complex.continuous_ofReal.comp
      ((cd.comp ccR).rpow_const fun a => .inl (pR' _).ne')) ?_
    refine cont_lc (f := fun a ξ => o.C (ee n _ ᵥ* ((cR a)⁻¹ : GL _ _).1) (o.m (cR a) * g₀) ξ
      (u₀ * (o.detAbsPlaces (cR a))⁻¹)) (fun ξ => continuousOn_univ.mp (cC' _ _ _ _ _ ?_ (by fun_prop) ?_
        (fun _ _ => mu _ em _) fun _ => mul_pos hu₀ (inv_pos.mpr (pR' _))))
      (lc_Pi o.Pi sm ccf ξ)
    · exact continuous_const.matrix_vecMul (Units.continuous_coe_inv.comp ccR)
    · exact continuous_const.mul ((cd.comp ccR).inv₀ fun a => (pR' _).ne')
  · unfold Obj.Psi
    rw [e51 _ (mu _ em (cR a)⁻¹) _ _ _ (mul_pos hu₀ (inv_pos.mpr (pR' _))) γ]
    simp only [map_mul, fstComponent_toA, sndComponent_toA, whittaker_auxMap_mul, prod', _root_.mul_inv_rev, Units.val_mul,
      Matrix.vecMul_vecMul, mul_assoc, Module.End.mul_apply]
    rw [Real.mul_rpow (pR' _).le (pR' _).le, Real.inv_rpow (pR' _).le, ← Real.rpow_neg (pR' _).le]
    push_cast; ring
  · simp only [Obj.Psi, map_mul, hh, mul_one, Module.End.mul_apply]
  · have := coef ξ
    rw [h] at this
    exact mul_ne_zero h0 hξ (by simpa using this.symm)

theorem lemma51 : MirabolicSeriesExpansion := by
  intro F _ _ ι _ K _ _ _ _ _ _ _ Af _ _ _ _ _ G _ _ _ X _ _ n o hd
  exact whittaker_aux_of_rational_points_dense F (∀ v, K v) Af G X n o _ lastBasisRow_mem_everywhereNonzeroVectors (fun _ h a => Rn'_mul h a)
    fun _ _ => Rn'_dense hd

end CellEstimates.MirabolicSeriesAndConstantTerms
end
