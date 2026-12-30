import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.EquationCountObstructions.LocalDataLift
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.ErasingExistence.Surjectivity

set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace ArtinAllFieldsProofs.LocalCocycleObstruction
open ArtinAllFields ArtinAllFields.Gal ArtinAllFields.EF ArtinAllFields.EF.RankInduction₂ ArtinSoluble ArtinSoluble.CA IsLocalRing ArtinAllFieldsProofs.ErasingSubstitution ArtinAllFieldsProofs.LocalErasingSmoothness ArtinAllFieldsProofs.ErasingExistenceDerivation

theorem exists_span {A ι : Type} [CommRing A] [IsLocalRing A] [IsNoetherianRing A] {J : Ideal A}
    (H : ∀ k : ℕ, k ≠ 0 → ∃ e : ι → A, (∀ i, e i ∈ J ⊔ maximalIdeal A ^ k) ∧
      J ≤ (maximalIdeal A * J ⊔ maximalIdeal A ^ k) ⊔ .span (Set.range e)) :
    ∃ e : ι → A, (∀ i, e i ∈ J) ∧ J ≤ .span (Set.range e) := by
  set 𝔪 := maximalIdeal A
  obtain ⟨k, k0, hk⟩ : ∃ k : ℕ, k ≠ 0 ∧ 𝔪 ^ k ⊓ J ≤ 𝔪 * J := by
    obtain ⟨k, hk⟩ := Ideal.exists_pow_inf_eq_pow_smul 𝔪 J
    have := hk (k + 1) (by omega)
    simp only [smul_eq_mul, Ideal.mul_top, add_tsub_cancel_left, pow_one] at this
    exact ⟨k + 1, by omega, this.le.trans (Ideal.mul_mono_right inf_le_right)⟩
  obtain ⟨e, he, le⟩ := H k k0
  choose u hu w hw huw using fun i => Submodule.mem_sup.1 (he i)
  have mJ : 𝔪 * J ≤ J := Ideal.mul_le_right
  have uJ : Ideal.span (Set.range u) ≤ J := Ideal.span_le.2 (Set.range_subset_iff.2 hu)
  refine ⟨u, hu, Submodule.le_of_le_smul_of_le_jacobson_bot (I := 𝔪) (IsNoetherian.noetherian J) (maximalIdeal_le_jacobson _) ?_⟩
  have l : J ≤ (Ideal.span (Set.range u) ⊔ 𝔪 * J) ⊔ 𝔪 ^ k := le.trans (sup_le (sup_le_sup_right le_sup_right _)
    (Ideal.span_le.2 (Set.range_subset_iff.2 fun i => huw i ▸
      Submodule.add_mem_sup (Ideal.mem_sup_left (Ideal.subset_span ⟨i, rfl⟩)) (hw i))))
  intro x hx
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 (l hx)
  have : b ∈ J := (Submodule.add_mem_iff_right _ (sup_le uJ mJ ha)).1 hx
  exact add_mem ha (Ideal.mem_sup_right (hk ⟨hb, this⟩))

variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {n : ℕ}

theorem countGoalSym (O : Type) [CommRing O] [IsScal p O] : CountGoalSym (F := F) (n := n) O := by
  intro L 𝔠 hv sy _ Z hZ 𝔭 hp hcl _ hle a var π hC hX
  have su := pi_surjective L 𝔠 hv Z hZ 𝔭 hp hcl hle a var π hC hX
  set A := 𝕃 O F n ⧸ conditionLocalIdeal O { 𝔠 with cut := 𝔠.cut ⊔ Z }
  set T := 𝕃 O F n ⧸ conditionLocalIdeal O 𝔠
  have : IsCNL T := isCNL_quotient_cloc hcl hp
  have : IsCNL A := isCNL_quotient_cloc (hle.trans (Ideal.comap_mono hcl)) (hp.comap _)
  have : AnalyticLocalRing O A := anal_quotient_of_completeNoetherianLocal
  have lA := AnalyticLocalRing.loc (O := O) (B := A)
  set PS := MvPowerSeries (Fin a) A
  have : IsCNL PS := Smo.isCNL_ps₂
  have lC : IsLocalHom (MvPowerSeries.C : A →+* PS) := ⟨fun c hu => by
    have h := hu.map (MvPowerSeries.constantCoeff (R := A))
    rwa [MvPowerSeries.constantCoeff_C] at h⟩
  have lO : IsLocalHom (algebraMap O PS) := ⟨fun c hu => by
    rw [MvPowerSeries.algebraMap_apply] at hu
    exact (isUnit_map_iff (algebraMap O A) c).1 (lC.1 _ hu)⟩
  have : AnalyticLocalRing O PS := AnalyticLocalRing.of_isCNL
  have : Fact (conditionLocalIdeal O (n := n) { 𝔠 with cut := 𝔠.cut ⊔ Z } ≠ ⊤) :=
    ⟨Ideal.Quotient.nontrivial_iff.1 (inferInstanceAs (Nontrivial A))⟩
  have lmk := Rep.localMk (K := conditionLocalIdeal O (n := n) { 𝔠 with cut := 𝔠.cut ⊔ Z })
  have : Fact (conditionLocalIdeal O (n := n) 𝔠 ≠ ⊤) := ⟨ne_top_of_le_ne_top hp.ne_top hcl⟩
  have lmk' := Rep.localMk (K := conditionLocalIdeal O (n := n) 𝔠)
  let j : 𝕃 O F n →ₐ[O] PS := ⟨(MvPowerSeries.C : A →+* PS).comp (Ideal.Quotient.mk _), fun c => by
    rw [MvPowerSeries.algebraMap_apply]; rfl⟩
  have lj : IsLocalHom j := ⟨fun x u => lmk.1 x (lC.1 _ u)⟩
  have jk : conditionLocalIdeal O { 𝔠 with cut := 𝔠.cut ⊔ Z } ≤ RingHom.ker j := fun x hx => by
    show MvPowerSeries.C (Ideal.Quotient.mk _ x : A) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.2 hx, map_zero]
  have πj (x) : π (j x) = Ideal.Quotient.mk _ ((eraseLoc O n Z).hom O x) := hC _
  have maxX (i : Fin a) : (MvPowerSeries.X i : PS) ∈ maximalIdeal PS := by
    intro u
    have h := u.map (MvPowerSeries.constantCoeff (R := A))
    rw [MvPowerSeries.constantCoeff_X] at h
    exact not_isUnit_zero h
  set J := RingHom.ker π
  set 𝔪 := maximalIdeal PS
  have Jm : J ≤ 𝔪 := le_maximalIdeal (RingHom.ker_ne_top π)
  have quo (I : Ideal PS) (l : I ≤ 𝔪) : IsCNL (PS ⧸ I) :=
    have := Ideal.Quotient.nontrivial_iff.2 (ne_top_of_le_ne_top (maximalIdeal.isMaximal PS).ne_top l)
    isCNL_of_surjective_of_nontrivial _ Ideal.Quotient.mk_surjective
  have qloc (I : Ideal PS) [Nontrivial (PS ⧸ I)] : IsLocalHom (Ideal.Quotient.mkₐ O I) :=
    ⟨fun x u => (Ideal.Quotient.mk_surjective (I := I)).isLocalHom.1 x u⟩
  have co {B : Type} [CommRing B] [Algebra O B] [IsLocalRing B] (f : 𝕃 O F n →ₐ[O] B) [IsLocalHom f] (b) :
      ((uL O F n).map f).co b = f (Ser.X O b) ∧ ((uL O F n).map f).co b ∈ maximalIdeal B := by
    rw [Rep.loc_co_map, uL, Rep.loc_co_of]; exact ⟨rfl, Rep.X_mem f b⟩
  have key := exists_span (ι := {x : WildPrime F × Fin (n + 1) × Fin (n + 1) // FreeErased 𝔠 Z x.1 x.2.1 x.2.2}) (J := J) fun k k0 => by
    have mI : 𝔪 * J ≤ J := Ideal.mul_le_right
    set K := 𝔪 * J ⊔ 𝔪 ^ k
    set Lq := J ⊔ 𝔪 ^ k
    have KL : K ≤ Lq := sup_le_sup_right mI _
    have Lm : Lq ≤ 𝔪 := sup_le Jm (Ideal.pow_le_self k0)
    have := quo K (KL.trans Lm)
    have := quo Lq Lm
    have := qloc K
    have := qloc Lq
    have mL : maximalIdeal (PS ⧸ Lq) = 𝔪.map (Ideal.Quotient.mk Lq) :=
      (map_maximalIdeal_of_surjective _ Ideal.Quotient.mk_surjective).symm
    have pm : (p : PS) ∈ 𝔪 := p_mem O
    have sm : Pres.Small p (Ideal.Quotient.factor KL) (maximalIdeal (PS ⧸ Lq)) := by
      rw [mL]
      refine ⟨⟨⟨k, ?_⟩, Ideal.mem_map_of_mem (Ideal.Quotient.mk Lq) pm⟩, Ideal.Quotient.factor_surjective KL, ?_⟩
      · rw [← Ideal.map_pow]; exact Ideal.map_mk_eq_bot_of_le le_sup_right
      · rintro ⟨a⟩ ha ⟨z⟩ hz
        have ha : a ∈ 𝔪 := (Ideal.mem_quotient_iff_mem Lm).1 ha
        have hz : z ∈ Lq := Ideal.Quotient.eq_zero_iff_mem.1 hz
        obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.1 hz
        exact (Ideal.Quotient.eq_zero_iff_mem (a := a * (u + v))).2
          (mul_add a u v ▸ Submodule.add_mem_sup (Ideal.mul_mem_mul ha hu) (Ideal.mul_mem_left _ _ hv))
    obtain ⟨f₀, hf₀⟩ : ∃ f : T →+* PS ⧸ Lq, ∀ a, f (π a) = Ideal.Quotient.mk Lq a :=
      ⟨π.liftOfSurjective su ⟨Ideal.Quotient.mk Lq, fun a h => Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_sup_left h)⟩,
        fun a => RingHom.liftOfRightInverse_comp_apply ..⟩
    have lf₀ : IsLocalHom f₀ := Function.Surjective.isLocalHom f₀ fun y =>
      let ⟨x, e⟩ := Ideal.Quotient.mk_surjective y; ⟨π x, (hf₀ x).trans e⟩
    let g₀ : 𝕃 O F n →ₐ[O] PS ⧸ Lq := ⟨f₀.comp (Ideal.Quotient.mk _), fun c => by
      have := hf₀ (j (algebraMap O _ c))
      rw [πj, AlgHom.commutes, AlgHom.commutes] at this
      exact this⟩
    have lg₀ : IsLocalHom g₀ := ⟨fun x u => lmk'.1 x (lf₀.1 _ u)⟩
    have g₀k : conditionLocalIdeal O 𝔠 ≤ RingHom.ker g₀ := fun x hx => by
      show f₀ (Ideal.Quotient.mk _ x) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem.2 hx, map_zero]
    let gK := (Ideal.Quotient.mkₐ O K).comp j
    have lgK : IsLocalHom gK := Rep.local_comp _ _
    have gKk : conditionLocalIdeal O { 𝔠 with cut := 𝔠.cut ⊔ Z } ≤ RingHom.ker gK := fun x hx => by
      show Ideal.Quotient.mk K (j x) = 0
      rw [jk hx, map_zero]
    have matrix_map_map_ringHom {B B' : Type} (f : 𝕃 O F n → B) (g : B → B') : ((uL O F n).map f).map g = (uL O F n).map (g ∘ f) := rfl
    have ers {B : Type} [CommRing B] (f : 𝕃 O F n →+* B) : eraseLocalData Z ((uL O F n).map f) = (uL O F n).map (f ∘ (eraseLoc O n Z).hom O) := by
      rw [← eraseLocalData_map, ← eraseLoc_eq, ← matrix_map_map_ringHom, eraseLoc_map_hom]
    have PQ : eraseLocalData Z ((uL O F n).map g₀) = ((uL O F n).map gK).map (Ideal.Quotient.factor KL) := by
      refine (ers g₀.toRingHom).trans ?_
      rw [matrix_map_map_ringHom]
      exact congrArg (fun f => (uL O F n).map f) (funext fun x => (congrArg f₀ (πj x)).symm.trans (hf₀ _))
    classical
    let γ (b : LCo F n) : PS := if h : b ∈ erasedVars (n := n) L 𝔠 Z then MvPowerSeries.X (var.symm ⟨b, h⟩) else 0
    obtain ⟨o, o0, ho⟩ := lift_loc (O := O) L hv sy hZ sm (Q := (uL O F n).map gK) ((locs_le_ker_iff_isLoc gK).1 (le_sup_left.trans gKk))
      ((holds_iff gK).2 (le_sup_right.trans gKk)) (fun b => (co gK b).2) (P := (uL O F n).map g₀)
      ((locs_le_ker_iff_isLoc g₀).1 (le_sup_left.trans g₀k)) ((holds_iff g₀).2 (le_sup_right.trans g₀k)) (fun b => (co g₀ b).2)
      PQ
      (fun b => Ideal.Quotient.mk K (γ b)) fun b hb => by
        rw [(co g₀ b).1, Ideal.Quotient.factor_mk, ← hf₀]
        simp only [γ, dif_pos hb, hX, Equiv.apply_symm_apply]; rfl
    choose e he using fun x => Ideal.Quotient.mk_surjective (I := K) (o x)
    have eL (x) : e x ∈ Lq := Ideal.Quotient.eq_zero_iff_mem.1 (by rw [← o0 x, ← he, Ideal.Quotient.factor_mk])
    refine ⟨e, eL, ?_⟩
    set K' := K ⊔ Ideal.span (Set.range e)
    have := quo K' (sup_le (KL.trans Lm) (Ideal.span_le.2 (Set.range_subset_iff.2 fun x => Lm (eL x))))
    have lK' := qloc K'
    have : IsLocalHom (algebraMap O (PS ⧸ K')) := ⟨fun c u => lO.1 c (lK'.1 _ u)⟩
    let f : (PS ⧸ K) →ₐ[O] PS ⧸ K' := Ideal.Quotient.factorₐ O le_sup_left
    have lf : IsLocalHom f := ⟨fun x u => (Ideal.Quotient.factor_surjective (le_sup_left : K ≤ K')).isLocalHom.1 x u⟩
    obtain ⟨P', Pl, Ph, Pm, Pe, Pg⟩ := ho _ f fun x => by
      rw [← he]; exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_sup_right (Ideal.subset_span ⟨x, rfl⟩))
    let φ := P'.hom O
    have φP : (uL O F n).map φ = P' := Loc.map_hom Pm
    have φX (b) : φ (Ser.X O b) = P'.co b := Ser.ev_X Pm b
    have lφ : IsLocalHom φ := (Ser.isLocalHom_iff φ).2 fun b => φX b ▸ Pm b
    have φk : conditionLocalIdeal O 𝔠 ≤ RingHom.ker φ := sup_le ((locs_le_ker_iff_isLoc φ).2 (φP ▸ Pl)) ((holds_iff φ).1 (φP ▸ Ph))
    let gK' := f.comp gK
    have lgK' : IsLocalHom gK' := Rep.local_comp _ _
    have φe : φ.comp ((eraseLoc O n Z).hom O) = gK' := by
      refine (Ser.hom_ext gK' _ fun b => ?_).symm
      have h := congrArg (fun z : Loc F n (PS ⧸ K') => z.co b) ((φP ▸ ers φ.toRingHom).symm.trans Pe)
      exact ((co gK' b).1.symm.trans h.symm).trans ((Rep.loc_co_map (φ.comp ((eraseLoc O n Z).hom O)) _ b).trans
        (by rw [uL, Rep.loc_co_of]))
    let ψ : T →+* PS ⧸ K' := Ideal.Quotient.lift (conditionLocalIdeal O 𝔠) φ.toRingHom fun x hx => φk hx
    have fin := Smo.ps_ext (Ideal.Quotient.mk K') (ψ.comp π) (fun i u => maxX i (lK'.1 _ u))
      (Ideal.Quotient.mk_surjective.forall.2 fun x => by
        show _ = ψ (π (j x))
        rw [πj]; exact (AlgHom.congr_fun φe x).symm)
      (fun i => by
        show _ = ψ (π _)
        rw [hX]
        refine Eq.symm ((φX _).trans ((Pg _ (var i).2).trans ?_))
        simp only [γ, dif_pos (var i).2, Subtype.coe_eta, Equiv.symm_apply_apply]; rfl)
    intro x hx
    rw [← Ideal.Quotient.eq_zero_iff_mem, fin, RingHom.comp_apply, RingHom.mem_ker.1 hx, map_zero]
  obtain ⟨e, he, le⟩ := key
  have := Rep.finite_WP (F := F)
  let q := (Finite.equivFin {x : WildPrime F × Fin (n + 1) × Fin (n + 1) // FreeErased 𝔠 Z x.1 x.2.1 x.2.2}).symm
  have pr : (𝔭.map (Ideal.Quotient.mk (conditionLocalIdeal O 𝔠))).IsPrime := Ideal.isPrime_map_quotientMk_of_isPrime hcl
  refine ⟨_, e ∘ q, le_rfl, fun i => he _, fun x hx => Ideal.subset_span ⟨1, (pr.comap π).one_notMem, ?_⟩⟩
  rw [one_mul, q.surjective.range_comp]
  exact le hx

theorem cloc_symmetrisation_eq (O : Type) [CommRing O] [IsScal p O] {𝔠 : Cond F} (od : ∀ v ∈ 𝔠.tie, Odd n) {C : WildPrime F → Set ℕ} (l : 𝔠.cut ≤ C)
    (h : ∀ v, ∀ j ∈ C v, j ∈ 𝔠.cut v ∨ v ∈ 𝔠.tie ∧ j < n / 2 ∧ n / 2 + 1 + j ∈ 𝔠.cut v) :
    conditionLocalIdeal O (n := n) { 𝔠 with cut := C } = conditionLocalIdeal O 𝔠 := by
  refine congrArg (locs O F n ⊔ ·) (le_antisymm ?_ (Ideal.span_mono fun r hr => ?_))
  · let f := Ideal.Quotient.mkₐ O (𝔠.ideal O (uL O F n))
    have H : Holds O 𝔠 ((uL O F n).map f) := (holds_iff f).2 Ideal.mk_ker.ge
    refine ((holds_iff (𝔠 := { 𝔠 with cut := C }) f).1 fun r hr => ?_).trans Ideal.mk_ker.le
    cases hr with
    | w => exact H _ .w
    | tri v g i k a => exact H _ (.tri v g i k a)
    | chr v g i => exact H _ (.chr v g i)
    | tors v g j a => exact H _ (.tors v g j a)
    | wt v g i k a b => exact H _ (.wt v g i k a b)
    | zero j a => exact H _ (.zero j a)
    | half v g i k a b => exact H _ (.half v g i k a b)
    | tie v g i k a => exact H _ (.tie v g i k a)
    | modp c a b => exact H _ (.modp c a b)
    | cut v g i k a =>
      obtain ⟨j, hj, e⟩ := a
      have P := H.pat od v g
      obtain m | ⟨t, lt, m⟩ := h v j hj
      · exact P.cut i k ⟨j, m, e⟩
      by_cases a : i.1 ≤ n / 2 ∧ k.1 ≤ n / 2
      · rw [← P.tie t]
        exact P.cut _ _ ⟨_, m, by rw [tw_lo (od v t) a.1, tw_lo (od v t) a.2]; omega⟩
      · exact P.half t i k (across_singleton.2 (by omega))
  · cases hr with
    | w => exact .w
    | tri v g i k a => exact .tri v g i k a
    | chr v g i => exact .chr v g i
    | tors v g j a => exact .tors v g j a
    | wt v g i k a b => exact .wt v g i k a b
    | zero j a => exact .zero j a
    | half v g i k a b => exact .half v g i k a b
    | tie v g i k a => exact .tie v g i k a
    | modp c a b => exact .modp c a b
    | cut v g i k a => exact .cut v g i k (across_mono (l v) a)

theorem symGoal (O : Type) [CommRing O] [IsScal p O] : SymGoal (F := F) (n := n) O := by
  intro 𝔠 hv
  have od (v) (t : v ∈ 𝔠.tie) : Odd n := (hv.tie v t).1
  let C (v : WildPrime F) : Set ℕ := 𝔠.cut v ∪ {j | v ∈ 𝔠.tie ∧ j < n / 2 ∧ n / 2 + 1 + j ∈ 𝔠.cut v}
  refine ⟨{ 𝔠 with cut := C }, ⟨hv.gap, hv.tie⟩, rfl, ?_, cloc_symmetrisation_eq O od (fun _ => Set.subset_union_left) fun _ _ h => h, fun Z => ?_⟩
  · rintro v t i k hi hk ⟨j, hj, e⟩
    obtain ⟨j, rfl⟩ : ∃ j', j = n / 2 + 1 + j' := ⟨j - (n / 2 + 1), by omega⟩
    refine ⟨j, .inr ⟨t, by omega, hj.resolve_right fun h => ?_⟩, by omega⟩
    have := h.2.1; omega
  · refine cloc_symmetrisation_eq O (𝔠 := { 𝔠 with cut := 𝔠.cut ⊔ Z }) od (C := C ⊔ Z) (sup_le_sup_right (fun _ => Set.subset_union_left) _) ?_
    rintro v j ((h | h) | h)
    exacts [.inl (.inl h), .inr ⟨h.1, h.2.1, .inl h.2.2⟩, .inl (.inr h)]

end ArtinAllFieldsProofs.LocalCocycleObstruction
