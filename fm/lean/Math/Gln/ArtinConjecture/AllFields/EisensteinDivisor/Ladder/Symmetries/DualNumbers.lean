import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Ladder.Symmetries.FirstOrderShift
noncomputable section
set_option autoImplicit false
set_option maxSynthPendingDepth 3
namespace ArtinAllFieldsProofs.DerivationDualNumbers
open IsLocalRing ArtinSoluble ArtinSoluble.CA ArtinAllFields ArtinAllFields.Gal ArtinAllFields.EisensteinContinuation₃ ArtinAllFields.EisensteinLadder TrivSqZeroExt

variable {A R : Type} [CommRing A] [CommRing R]

theorem der_one {f : A →+* R} {d : A → R} (h : d ∈ Der f ∅) : d 1 = 0 := by
  have := h.2.1 1 1
  simpa using this

theorem der_zero' {f : A →+* R} {d : A → R} (h : d ∈ Der f ∅) : d 0 = 0 := by
  have := h.1 0 0
  simpa using this

theorem der_sub {f : A →+* R} {d : A → R} (h : d ∈ Der f ∅) (a b : A) : d (a - b) = d a - d b :=
  eq_sub_of_add_eq (by rw [← h.1, sub_add_cancel])

def dualHom (f : A →+* R) (d : A → R) (h : d ∈ Der f ∅) : A →+* DualNumber R where
  toFun a := inl (f a) + inr (d a)
  map_one' := by ext <;> simp [der_one h]
  map_mul' a b := by ext <;> simp [h.2.1, mul_comm, add_comm]
  map_zero' := by ext <;> simp [der_zero' h]
  map_add' a b := by ext <;> simp [h.1, add_comm]

theorem fst_dualHom (f : A →+* R) (d : A → R) (h : d ∈ Der f ∅) (a) : (dualHom f d h a).fst = f a := by
  simp [dualHom]

theorem snd_dualHom (f : A →+* R) (d : A → R) (h : d ∈ Der f ∅) (a) : (dualHom f d h a).snd = d a := by
  simp [dualHom]

theorem der_of_dual (φ : A →+* DualNumber R) {f : A →+* R} (e : ∀ a, (φ a).fst = f a) : (fun a => (φ a).snd) ∈ Der f ∅ :=
  ⟨fun a b => by simp, fun a b => by simp [e, mul_comm, add_comm], by simp⟩

theorem exists_pow_kills [IsLocalRing A] [IsLocalRing R] [IsArtinianRing R] {f : A →+* R} (hf : IsLocalHom f) {d : A → R}
    (h : d ∈ Der f ∅) : ∃ N : ℕ, ∀ a ∈ maximalIdeal A ^ N, f a = 0 ∧ d a = 0 := by
  obtain ⟨N, hN⟩ := IsArtinianRing.isNilpotent_jacobson_bot (R := R)
  rw [jacobson_eq_maximalIdeal _ bot_ne_top] at hN
  have k : ∀ a ∈ maximalIdeal A ^ N, f a = 0 := fun a ha => by
    have : (maximalIdeal A ^ N).map f ≤ maximalIdeal R ^ N := by
      rw [Ideal.map_pow]
      exact Ideal.pow_right_mono (Ideal.map_le_iff_le_comap.2 fun a ha => Ideal.mem_comap.2 (map_nonunit f a ha)) N
    have := this (Ideal.mem_map_of_mem f ha)
    rw [hN] at this
    simpa using this
  refine ⟨N + N, fun a ha => ⟨k a (Ideal.pow_le_pow_right (by omega) ha), ?_⟩⟩
  rw [pow_add] at ha
  refine Submodule.mul_induction_on ha (fun x hx y hy => ?_) fun x y hx hy => ?_
  · simp [h.2.1, k x hx, k y hy]
  · simp [h.1, hx, hy]

theorem isLocallyConstant_comp {T : Type} [TopologicalSpace T] [IsLocalRing A] {c : T → A} (hc : IsCont A c) {d : A → R}
    (add : ∀ a b, d (a + b) = d a + d b) {N : ℕ} (hd : ∀ a ∈ maximalIdeal A ^ N, d a = 0) : IsLocallyConstant fun t => d (c t) := by
  obtain ⟨M, -, -, hM⟩ := hc
  refine (IsLocallyConstant.iff_eventually_eq _).2 fun t => (hM N t).mono fun t' ht' => ?_
  have e : d (c t' - c t) = 0 := hd _ (by
    rw [← ringJacobson_eq_maximalIdeal]
    refine Submodule.smul_induction_on ht' (fun r hr x _ => ?_) fun x y hx hy => add_mem hx hy
    exact Ideal.mul_mem_right _ _ hr)
  have := add (c t' - c t) (c t)
  rwa [sub_add_cancel, e, zero_add] at this

variable {n : ℕ} {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E}

theorem map_dualHom (P : GPt F n A) {f : A →+* R} {d : A → R} (h : d ∈ Der f ∅) {μ : Fin n → F.G → R} {M : F.Prime → Mat n R}
    (e : P.map d = ⟨0, fun g => ⟨0, fun j => ((P.map f).x g).a (P.map f).t j * μ j g⟩, M, 0⟩) :
    P.map (dualHom f d h) = shiftPt (P.map f) μ M := by
  have h1 : (P.map (dualHom f d h)).map TrivSqZeroExt.fst = P.map f := by
    simp only [GPt.map, El.map, Matrix.map_map, Function.comp_def, fst_dualHom]
  have h2 : (P.map (dualHom f d h)).map TrivSqZeroExt.snd = P.map d := by
    simp only [GPt.map, El.map, Matrix.map_map, Function.comp_def, snd_dualHom]
  have h3 := fst_shiftPt (P.map f) μ M
  have h4 := snd_shiftPt (P.map f) μ M
  rw [← e, ← h2] at h4
  have h3 := h1.trans h3.symm
  suffices ∀ c, (P.map (dualHom f d h)).coord c = (shiftPt (P.map f) μ M).coord c by
    rw [← GPt.ofCoord_coord (P.map _), funext this, GPt.ofCoord_coord]
  intro c
  refine TrivSqZeroExt.ext ?_ ?_
  · simpa only [GPt.coord_map] using congrArg (fun Q => GPt.coord Q c) h3
  · simpa only [GPt.coord_map] using (congrArg (fun Q => GPt.coord Q c) h4).symm

variable {O : Type} [CommRing O] [IsCoef p O] {Th : Theory E O} {Z : Set (Place p)} {S : F.Lev} {m : ℕ} (σ : Site Th m Z S)

theorem exists_shift_der {B : Type} [CommRing B] [IsCNL B] [Algebra O B] (y : σ.𝒜.A →ₐ[O] B) (hy : IsLocalHom y.toRingHom)
    (μ : Fin (m + 1) → F.G → B) (M : F.Prime → Mat (m + 1) B)
    (hμ : ∀ j g g', μ j (g * g') = μ j g + μ j g') (hc : ∀ j, IsCont B (μ j)) (hu : ∀ j, ∀ g ∈ inertiaOff F.G S.set, μ j g = 0)
    (ht : ∀ v, Wild v → ∀ g ∈ Tors v, ∀ j, μ j g = 0)
    (hM : ∀ v, M v ∈ tri (m + 1) B (!up v) ∧ ∀ i, M v i i = 0)
    (hv : ∀ v, M v ≠ 0 → Wild v ∧ ∀ g ∈ Dec v, ((σ.𝒜.P.map y).x g).y = 1) :
    ∃ d ∈ Der y.toRingHom ∅, σ.𝒜.P.map d =
      ⟨0, fun g => ⟨0, fun j => ((σ.𝒜.P.map y).x g).a (σ.𝒜.P.map y).t j * μ j g⟩, M, 0⟩ := by
  have hP : IsLocPt (.std F Z) S (σ.𝒜.P.map y) := by
    have := σ.isLocPt.map y.toRingHom
    exact this
  have : IsCNL (DualNumber B) := isCompleteNoetherianLocal_dualNumber₃
  obtain ⟨Y, ⟨hY, eY⟩, -⟩ := σ.existsUnique_hom (isLocPt_shift hP μ M hμ hc hu ht hM hv)
  have hfst : IsLocalHom (fstHom ℕ B B).toRingHom := ⟨fun x hx => isUnit_iff_isUnit_fst.2 hx⟩
  obtain ⟨y0, -, un⟩ := σ.existsUnique_hom hP
  have e : ((fstHom O B B).comp Y) = y := by
    rw [un y ⟨hy, rfl⟩]
    refine un _ ⟨⟨fun a ha => hY.map_nonunit a (isUnit_iff_isUnit_fst.2 ha)⟩, ?_⟩
    have := congrArg (fun Q => Q.map TrivSqZeroExt.fst) eY
    rw [fst_shiftPt] at this
    exact this
  refine ⟨fun a => (Y a).snd, der_of_dual Y.toRingHom fun a => ?_, ?_⟩
  · exact DFunLike.congr_fun e a
  · rw [← snd_shiftPt, ← eY]
    rfl

end ArtinAllFieldsProofs.DerivationDualNumbers
