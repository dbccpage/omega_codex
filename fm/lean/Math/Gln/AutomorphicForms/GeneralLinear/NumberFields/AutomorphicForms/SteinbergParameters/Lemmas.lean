import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SteinbergParameters.Steps

open NumberField IsDedekindDomain Filter RamanujanSelberg Matrix MeasureTheory Topology
open scoped Classical

noncomputable section
namespace GeneralLinearForms.JacquetLanglandsSteinberg
open GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.Steinberg
variable {k : Type} [Field k] [NumberField k] [AdeleTopologyProperties k] {n : ℕ} {S : Finset (Pl k)}

theorem Disc.countable {G Λ : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [LocallyCompactBorelGroup G] [Group Λ] {j : Λ →* G} (h : Disc j) : Countable Λ := by
  rw [← Set.countable_univ_iff, ← Set.preimage_univ (f := j), ← iUnion_compactCovering G, Set.preimage_iUnion]
  exact Set.countable_iUnion fun i => (h _ (isCompact_compactCovering G i)).countable

theorem Like.fix {G G' H : Type} [Group G] [Group G'] [Group H] {ι : H →* G} {ι' : H →* G'} {φ w} (h : Like ι φ ι' w) (y : H)
    (hy : ∀ g, φ (g * ι y) = φ g) (g) : w (g * ι' y) = w g := by
  have e : ∀ {G : Type} [Group G] (ι : H →* G) (w : G → ℂ) g, ((Finsupp.single y (1 : ℂ) - Finsupp.single 1 1).sum fun y c => c * w (g * ι y)) = w (g * ι y) - w g := by
    intro G _ ι w g
    rw [Finsupp.sum_sub_index fun _ _ _ => sub_mul ..]; simp
  exact sub_eq_zero.1 ((e ι' w g).symm.trans (h _ (fun g => by rw [e, hy, sub_self]) g))

theorem Like.comp {G G' H L : Type} [Group G] [Group G'] [Group H] [Group L] {ι : H →* G} {ν : G →* G'} {φ w} (h : Like ι φ (ν.comp ι) w) (f : L →* H) :
    Like (ι.comp f) φ (ι.comp f) (w ∘ ν) := fun B hB g => by
  have := h (B.mapDomain f) (fun g => by rw [Finsupp.sum_mapDomain_index (by simp) fun _ _ _ => add_mul ..]; exact hB g) (ν g)
  rw [Finsupp.sum_mapDomain_index (by simp) fun _ _ _ => add_mul ..] at this
  simpa using this

theorem scalarUnit_val_eq_smul_one {A : Type} [CommRing A] (z : Aˣ) : (blockScalarDiagonal n z : GL (Fin n) A).val = z.val • 1 := by
  ext a b; simp [blockScalarDiagonal, diagonal_apply, one_apply]
theorem scalarMatrix_mul₄ {A : Type} [CommRing A] (y z : Aˣ) : (blockScalarDiagonal n (y * z) : GL (Fin n) A) = blockScalarDiagonal n y * blockScalarDiagonal n z :=
  Units.ext (by simp [scalarUnit_val_eq_smul_one, smul_smul, mul_comm])
theorem map_scalarMatrix {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (z : Aˣ) :
    GeneralLinearGroup.map f (blockScalarDiagonal n z : GL (Fin n) A) = blockScalarDiagonal n (Units.map f.toMonoidHom z) := by
  ext a b; simp [scalarUnit_val_eq_smul_one, one_apply, apply_ite f]

theorem jFin_mem {T : Finset (Pl k)} (N : IwahoriNormaliserMapRules n S) (hT : S ⊆ T) {κ : G k n} (hi : glInfiniteComponent κ = 1) (h : ∀ v ∈ T, gv v κ = 1) : κ ∈ AwayCentralizerSubgroup n S T := by
  refine ⟨(N.off κ).2.2.2 fun v hv => h v (hT hv), fun a ha => (Main.Top.adelicAnalysis_aux_three_holds k n).ext _ _ (by simp [hi]) fun v => ?_⟩
  by_cases hv : v ∈ T
  · simp [h v hv]
  · simp [show gv v a = 1 from ha v hv]

theorem scalarMatrix_mem_of_components_eq_one (N : IwahoriNormaliserMapRules n S) (T) {y : (Ad k)ˣ} (hy : ∀ v ∈ S, pv v y.val = 1) : blockScalarDiagonal n y ∈ AwayCentralizerSubgroup n S T :=
  ⟨(N.off _).2.2.2 fun v hv => Units.ext (by rw [gv, map_scalarMatrix, scalarUnit_val_eq_smul_one]; simp [hy v hv]), fun a _ => (N.zz.2.2.2 y a).eq.symm⟩

theorem lift_left {G G' : Type} [Group G] [Group G'] (ν : G →* G') {G₁ : Subgroup G} {h : G' → ℂ} {κ c} (hκ : κ ∈ G₁) (e : ∀ y, h ((ν κ)⁻¹ * y) = c * h y) (y) :
    lift ν G₁ h (κ⁻¹ * y) = c * lift ν G₁ h y := by
  simp only [lift, mul_mem_cancel_left (inv_mem hκ), map_mul, map_inv, e]; split_ifs <;> simp

theorem nu_fst (N : IwahoriNormaliserMapRules n S) {g : G k n} (hi : glInfiniteComponent g = 1) (h : ∀ v ∉ S, gv v g = 1) : (nu n S g).1 = 1 :=
  Subtype.ext ((Main.Top.adelicAnalysis_aux_three_holds k n).ext _ _ ((N.off g).1.trans (hi.trans (map_one _).symm)) fun v => by
    refine ((N.off g).2.1 v).trans ?_; split_ifs with hv <;> simp [h v, hv])

theorem nu_snd (N : IwahoriNormaliserMapRules n S) {g : G k n} {j : ℤ} (h : ∀ v ∈ S, ‖(gv v g).val.det‖ = q v ^ (-j)) : (nu n S g).2 = .ofAdd fun _ => j :=
  funext fun v => (N.ord g v j).2 (h v v.2)

theorem dia_mem_G1_of_nu_eq_one (hn : 1 ≤ n) (N : IwahoriNormaliserMapRules n S) {z : (Ad k)ˣ} (h : nu n S (blockScalarDiagonal n z) = 1) : blockScalarDiagonal n z ∈ G1 n S := by
  refine (N.mem _).2 fun v hv => ⟨0, ?_⟩
  have e := (N.ord (blockScalarDiagonal n z) ⟨v, hv⟩ 0).1 (by rw [h]; rfl)
  refine ⟨e, fun a b => ?_⟩
  rw [gv, map_scalarMatrix, scalarUnit_val_eq_smul_one] at e ⊢
  rw [det_smul, det_one, mul_one, norm_pow, neg_zero, zpow_zero, Fintype.card_fin, pow_eq_one_iff_of_nonneg (norm_nonneg _) (by omega)] at e
  by_cases hab : a = b
  · subst hab; simp [← e]
  · simp only [Matrix.smul_apply, one_apply_ne hab, smul_zero, norm_zero]; exact Real.rpow_nonneg (Nat.cast_nonneg _) _

theorem exists_localEmbedding_scalarMatrix_eq (v : Pl k) (z : (v.adicCompletion k)ˣ) : ∃ y, (finitePlaceEmbedding v (blockScalarDiagonal n z) : G k n) = blockScalarDiagonal n y := by
  have C := Main.Top.adelicAnalysis_aux_three_holds k 1
  have e : ∀ {B : Type} [CommRing B] (f : Ad k →+* B), GeneralLinearGroup.map f (blockScalarDiagonal n (GeneralLinearGroup.det (finitePlaceEmbedding v (blockScalarDiagonal 1 z) : G k 1)) : G k n) =
      blockScalarDiagonal n (GeneralLinearGroup.det (GeneralLinearGroup.map f (finitePlaceEmbedding v (blockScalarDiagonal 1 z) : G k 1))) := fun f => by
    rw [map_scalarMatrix]; congr 1; exact Units.ext (f.map_det _)
  have o : ∀ {B : Type} [CommRing B], (blockScalarDiagonal n 1 : GL (Fin n) B) = 1 := Units.ext (by simp [scalarUnit_val_eq_smul_one])
  have J := (Main.Top.adelicAnalysis_aux_three_holds k n).jF v (blockScalarDiagonal n z)
  refine ⟨GeneralLinearGroup.det (finitePlaceEmbedding v (blockScalarDiagonal 1 z) : G k 1), (Main.Top.adelicAnalysis_aux_three_holds k n).ext _ _ ?_ fun w => ?_⟩
  · rw [J.1, glInfiniteComponent, e, ← glInfiniteComponent, (C.jF v _).1, map_one, o]
  · rw [gv, e, ← gv, ← gv]
    by_cases hw : w = v
    · subst hw; rw [J.2.1, (C.jF w _).2.1]; congr 1; exact Units.ext (by simp [scalarUnit_val_eq_smul_one])
    · rw [J.2.2 w hw, (C.jF v _).2.2 w hw, map_one, o]

theorem exists_pi (iw : ∀ v : Pl k, IwahoriCosetRules v n) (Q : (G k n → ℂ) → Prop) (T : Finset (Pl k))
    (h : ∀ v ∈ T, ∃ ζ ≠ (0 : ℂ), ∀ w, Q w → ∀ P ∈ piI v n 1, ∀ x, w (x * finitePlaceEmbedding v P) = ζ * w x) :
    ∃ P : G k n, glInfiniteComponent P = 1 ∧ (∀ v, if v ∈ T then gv v P ∈ piI v n (-1) else gv v P = 1) ∧ ∃ ζ ≠ (0 : ℂ), ∀ w, Q w → ∀ x, w (x * P) = ζ * w x := by
  induction T using Finset.induction with
  | empty => exact ⟨1, map_one _, by simp, 1, one_ne_zero, by simp⟩
  | insert u T hu ih =>
    obtain ⟨P, hi, hP, ζ, hζ, e⟩ := ih fun v hv => h v (Finset.mem_insert_of_mem hv)
    obtain ⟨ξ, hξ, e'⟩ := h u (Finset.mem_insert_self ..)
    obtain ⟨δ, ϖ, hl⟩ := Main.Top.existsLocalLevelsAndUniformisers_holds k
    obtain ⟨p, hp, -⟩ := (iw u).ex _ (hl u).2
    have J := (Main.Top.adelicAnalysis_aux_three_holds k n).jF u p⁻¹
    refine ⟨P * finitePlaceEmbedding u p⁻¹, by rw [map_mul, hi, J.1, mul_one], fun v => ?_, ξ⁻¹ * ζ, by simp [hξ, hζ], fun w hw x => ?_⟩
    · have := hP v
      by_cases hv : v = u
      · subst hv; rw [ite_eq_right hu] at this; rw [ite_eq_left (Finset.mem_insert_self ..), map_mul, this, J.2.1, one_mul]; exact (iw v).inv 1 p hp
      · simpa only [map_mul, J.2.2 v hv, mul_one, Finset.mem_insert, hv, false_or] using this
    · have := e' w hw p hp (x * (P * finitePlaceEmbedding u p⁻¹))
      rw [map_inv, mul_assoc, inv_mul_cancel_right, e w hw] at this
      rw [map_inv, mul_assoc, this, inv_mul_cancel_left₀ hξ]

end GeneralLinearForms.JacquetLanglandsSteinberg
