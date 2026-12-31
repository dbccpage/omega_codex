import Gln.AnabelianGeometry.Foundations.HeckeAlgebras.Eigenforms.RationalSpan
noncomputable section
open Classical
namespace PadicSections.G.FunctionFieldLanglands.B2
open DoubleCosetMass
variable {G : Type} [Group G] {R : Type} [Field R] {Γ J : Subgroup G}

theorem mem_iff_exists_translate_inv_mul_mem {p : G} {Y₀ Y : Set G} (h0 : ∀ y ∈ Y₀, ∀ h ∈ J, y * h ∈ Y₀) (e : ∀ y, y ∈ Y₀ ↔ p * y ∈ Y) (y : G) :
    y ∈ Y ↔ ∃ x ∈ Y₀, (p * MonoidHom.id G x)⁻¹ * y ∈ J :=
  ⟨fun h => ⟨p⁻¹ * y, (e _).2 (by simpa using h), by simp⟩, fun ⟨x, hx, h⟩ => by simpa [mul_assoc] using (e _).1 (h0 _ hx _ h)⟩

theorem heckeOperator_translate {p : G} {Y₀ Y : Set G} (h0 : ∀ y ∈ Y₀, ∀ h ∈ J, y * h ∈ Y₀) (e : ∀ y, y ∈ Y₀ ↔ p * y ∈ Y) {f : G → R} (hf : IsBiInvariant₂ Γ J f) (g : G) :
    hk J Y₀ f g = hk J Y f (g * p⁻¹) := by
  simpa using (hecke_operator_comap (MonoidHom.id G) J (fun _ => Iff.rfl) p Y₀ Y h0 (mem_iff_exists_translate_inv_mul_mem h0 e) f hf 1 g).symm

theorem hecke_operator_invariant {Y : Set G} (hb : ∀ y ∈ Y, ∀ h ∈ J, h * y ∈ Y ∧ y * h ∈ Y) {f : G → R} (hf : IsBiInvariant₂ Γ J f) : IsBiInvariant₂ Γ J (hk J Y f) := fun g γ hγ h hh => by
  rw [heckeOperator_translate (p := h) (Y := Y) (fun y hy h hh => (hb y hy h hh).2) (fun y => ⟨fun hy => (hb y hy h hh).1, fun hy => by simpa using (hb _ hy _ (inv_mem hh)).1⟩) hf,
    mul_inv_cancel_right]
  refine finsum_congr fun c => finsum_congr fun _ => ?_
  simpa [mul_assoc] using hf (g * c.out) γ hγ 1 (one_mem _)

theorem exists_central_pow_acts_trivially (C : Submodule R (G → R)) (hI : ∀ f ∈ C, IsBiInvariant₂ Γ J f) (hF : {c : DoubleCosetQuotient₃ Γ J | ∃ f ∈ C, f (Quot.out c) ≠ 0}.Finite) :
    ∃ M, 1 ≤ M ∧ ∀ y ∈ Subgroup.center G, (∀ f ∈ C, (fun g => f (y * g)) ∈ C ∧ (fun g => f (y⁻¹ * g)) ∈ C) → ∀ f ∈ C, ∀ g, f (y ^ M * g) = f g := by
  have := hF.to_subtype
  let S := {c : DoubleCosetQuotient₃ Γ J | ∃ f ∈ C, f (Quot.out c) ≠ 0}
  have hS : ∀ g, Quot.mk _ g ∈ S ↔ ∃ f ∈ C, f g ≠ 0 := fun g => exists_congr fun f => and_congr_right fun hf => by
    rw [eq_of_iv_of_doubleCoset_eq (hI f hf) (Quot.out_eq (Quot.mk _ g : DoubleCosetQuotient₃ Γ J))]
  refine ⟨Nat.card (Equiv.Perm S), Nat.card_pos, fun y hy h f hf g => ?_⟩
  let m : Subgroup.center G → DoubleCosetQuotient₃ Γ J → DoubleCosetQuotient₃ Γ J := fun y => Quot.map (y.1 * ·) (by
    rintro a b ⟨γ, hγ, h, hh, rfl⟩
    exact ⟨γ, hγ, h, hh, by simp only [← mul_assoc, Subgroup.mem_center_iff.1 y.2 γ]⟩)
  let s : Equiv.Perm (DoubleCosetQuotient₃ Γ J) := ⟨m ⟨y, hy⟩, m ⟨y, hy⟩⁻¹, by rintro ⟨a⟩; exact congrArg (Quot.mk _) (by simp), by rintro ⟨a⟩; exact congrArg (Quot.mk _) (by simp)⟩
  have h1 : ∀ c, s c ∈ S ↔ c ∈ S := by
    rintro ⟨a⟩
    exact (hS (y * a)).trans (Iff.trans ⟨fun ⟨f, hf, e⟩ => ⟨_, (h f hf).1, e⟩, fun ⟨f, hf, e⟩ => ⟨_, (h f hf).2, by simpa using e⟩⟩ (hS a).symm)
  have h2 : ∀ n : ℕ, (s ^ n) (Quot.mk _ g) = Quot.mk _ (y ^ n * g) ∧ ((s ^ n) (Quot.mk _ g) ∈ S ↔ Quot.mk _ g ∈ S) := fun n => by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ', Equiv.Perm.mul_apply, h1, ih.2, ih.1, pow_succ', mul_assoc]; exact ⟨rfl, Iff.rfl⟩
  by_cases hg : Quot.mk _ g ∈ S
  · have h3 : s.subtypePerm h1 ^ Nat.card (Equiv.Perm S) = 1 := pow_card_eq_one'
    rw [Equiv.Perm.subtypePerm_pow] at h3
    exact eq_of_iv_of_doubleCoset_eq (hI f hf) ((h2 _).1.symm.trans (congrArg Subtype.val (congrArg (fun e => e ⟨_, hg⟩) h3)))
  · have h3 := mt (h2 (Nat.card (Equiv.Perm S))).2.1 hg
    rw [(h2 _).1] at h3
    simp only [hS, not_exists, not_and, not_not] at hg h3
    rw [hg f hf, h3 f hf]

theorem exists_simultaneous_hecke_eigenbasis (hA : MassHeckeAdjoint) (hN : CommutingNormalRationalMatrices) [CharZero R] [IsAlgClosed R] {I : Type} (C : Submodule R (G → R)) (hI : ∀ f ∈ C, IsBiInvariant₂ Γ J f)
    (hL : ∀ f ∈ C, ∀ L : R →+ R, (fun g => L (f g)) ∈ C) (hF : {c : DoubleCosetQuotient₃ Γ J | ∃ f ∈ C, f (Quot.out c) ≠ 0}.Finite)
    (hs : ∀ f ∈ C, ∀ g, f g ≠ 0 → Finite (DoubleCosetStabilizer Γ J g)) (Y : I → Set G) (hb : ∀ i, ∀ y ∈ Y i, ∀ h ∈ J, h * y ∈ Y i ∧ y * h ∈ Y i)
    (hY : ∀ i, {c : G ⧸ J | c.out ∈ Y i}.Finite) (σ : I → I) (q : I → G) (hq : ∀ i, q i ∈ Subgroup.center G) (hσ : ∀ i y, y⁻¹ ∈ Y i ↔ q i * y ∈ Y (σ i))
    (hC : ∀ f ∈ C, ∀ i, hk J (Y i) f ∈ C ∧ (fun g => f (g * (q i)⁻¹)) ∈ C ∧ ∀ j, hk J (Y i) (hk J (Y j) f) = hk J (Y j) (hk J (Y i) f)) :
    ∃ (n : ℕ) (f f' : Fin n → G → R) (la la' : Fin n → I → R) (E : IntermediateField ℚ R), FiniteDimensional ℚ E ∧
      (∀ φ ∈ C, ∃ c : Fin n → R, φ = ∑ a, c a • f a) ∧ ∀ a, f a ∈ C ∧ f' a ∈ C ∧ (∀ b, ms Γ J (f a * f' b) = if a = b then 1 else 0) ∧
        ∀ i, la a i ∈ E ∧ IsIntegral ℤ (la a i) ∧ (∀ g, hk J (Y i) (f a) g = la a i * f a g ∧ hk J (Y (σ i)) (f' a) g = la a i * f' a (g * q i) ∧
          hk J (Y (σ i)) (f a) g = la' a i * f a (g * q i)) ∧ ∀ e : R →+* ℂ, (starRingEnd ℂ) (e (la a i)) = e (la' a i) := by
  let S := {c : DoubleCosetQuotient₃ Γ J | ∃ f ∈ C, f (Quot.out c) ≠ 0}
  have : Fintype S := hF.fintype
  have hS : ∀ g, Quot.mk _ g ∈ S → Finite (DoubleCosetStabilizer Γ J g) := fun g ⟨f, hf, e⟩ => hs f hf g (by
    rwa [eq_of_iv_of_doubleCoset_eq (hI f hf) (Quot.out_eq (Quot.mk _ g : DoubleCosetQuotient₃ Γ J))] at e)
  have hb' : ∀ i, ∀ y ∈ (Y i)⁻¹, ∀ h ∈ J, y * h ∈ (Y i)⁻¹ := fun i y hy h hh => by simpa using (hb i _ hy _ (inv_mem hh)).1
  have hY' : ∀ i, {c : G ⧸ J | c.out ∈ (Y i)⁻¹}.Finite := fun i =>
    (bijOn_cosets_translate (MonoidHom.id G) J (fun _ => Iff.rfl) (q i) _ _ (hb' i) (mem_iff_exists_translate_inv_mul_mem (hb' i) (hσ i))).finite_iff_finite.2 (hY _)
  have sh : ∀ f ∈ C, ∀ i, hk J (Y i)⁻¹ f = fun g => hk J (Y (σ i)) f (g * (q i)⁻¹) := fun f hf i => funext (heckeOperator_translate (hb' i) (hσ i) (hI f hf))
  have hC' : ∀ f ∈ C, ∀ i, hk J (Y i)⁻¹ f ∈ C := fun f hf i => sh f hf i ▸ (hC _ (hC f hf _).1 i).2.1
  have cm : ∀ f ∈ C, ∀ i j, hk J (Y i) (hk J (Y j)⁻¹ f) = hk J (Y j)⁻¹ (hk J (Y i) f) := fun f hf i j => by
    rw [sh _ (hC f hf i).1, sh f hf, ← (hC f hf i).2.2]
    funext g
    refine finsum_congr fun c => finsum_congr fun _ => ?_
    simp only [mul_assoc, Subgroup.mem_center_iff.1 (inv_mem (hq j)) c.out]
  have er : ∀ f ∈ C, ExtendByZeroDoubleCosets S (fun x => f (Quot.out x.1)) = f := fun f hf => extendByZeroDoubleCosets_res S (hI f hf) fun c e => ⟨f, hf, e⟩
  have eT : ∀ {Z : Set G} (hZ : {c : G ⧸ J | c.out ∈ Z}.Finite) (v : S → R), hk J Z (ExtendByZeroDoubleCosets S v) ∈ C →
      ExtendByZeroDoubleCosets S (((HeckeMatrixOnDoubleCosets S hZ).map (↑)).mulVec v) = hk J Z (ExtendByZeroDoubleCosets S v) := fun hZ v h => by rw [heckeMatrix_mulVec_eq_hk, er _ h]
  have ca : ∀ (T : Matrix S S ℤ) (u : S → ℚ), (fun x => (((T.map (↑)).mulVec u x : ℚ) : R)) = (T.map (↑)).mulVec fun x => (u x : R) := fun T u => by
    funext x; simp [Matrix.mulVec, dotProduct]
  have z : ∀ {Z Z' : Set G} (hZ : {c : G ⧸ J | c.out ∈ Z}.Finite) (hZ' : {c : G ⧸ J | c.out ∈ Z'}.Finite) (u : S → ℚ) (F : G → R), ExtendByZeroDoubleCosets S (fun x => (u x : R)) = F →
      hk J Z F ∈ C → hk J Z' F ∈ C → hk J Z (hk J Z' F) = hk J Z' (hk J Z F) →
      ((HeckeMatrixOnDoubleCosets S hZ * HeckeMatrixOnDoubleCosets S hZ' - HeckeMatrixOnDoubleCosets S hZ' * HeckeMatrixOnDoubleCosets S hZ).map (↑)).mulVec u = 0 := by
    rintro Z Z' hZ hZ' u _ rfl a b e
    funext x
    apply Rat.cast_injective (α := R)
    have mp : ∀ A B : Matrix S S ℤ, ((A * B - B * A).map (↑) : Matrix S S R) = A.map (↑) * B.map (↑) - B.map (↑) * A.map (↑) := fun A B => by
      ext x y; simp [Matrix.mul_apply]
    rw [congrFun (ca _ u) x, mp, Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, heckeMatrix_mulVec_eq_hk S hZ (Matrix.mulVec _ _), heckeMatrix_mulVec_eq_hk S hZ' (Matrix.mulVec _ _),
      eT _ _ a, eT _ _ b, e]
    simp
  let U : Submodule ℚ (S → ℚ) := ⟨⟨⟨{u | ExtendByZeroDoubleCosets S (fun x => (u x : R)) ∈ C}, fun {a b} ha hb => by
    have := C.add_mem ha hb; rw [← map_add] at this; simpa [Pi.add_def] using this⟩, by
    have := C.zero_mem; rw [← map_zero (ExtendByZeroDoubleCosets S)] at this; simpa [Pi.zero_def, -map_zero] using this⟩, fun c a ha => by
    have := C.smul_mem (c : R) ha; rw [← map_smul] at this; simpa [Pi.smul_def, -map_smul] using this⟩
  obtain ⟨n, v, v', la, la', E, hE, sp, H⟩ := hN S I R (InverseStabilizerOrder S) U (fun i => HeckeMatrixOnDoubleCosets S (hY i)) (fun i => HeckeMatrixOnDoubleCosets S (hY' i)) (fun x => by
      have := hS (Quot.out x.1) (by simp)
      have : Nonempty (DoubleCosetStabilizer Γ J (Quot.out x.1)) := ⟨⟨1, by simp⟩⟩
      exact inv_pos.2 (Nat.cast_pos.2 Nat.card_pos))
    (fun i u hu => ⟨by show ExtendByZeroDoubleCosets S _ ∈ C; rw [ca, eT _ _ (hC _ hu i).1]; exact (hC _ hu i).1, by show ExtendByZeroDoubleCosets S _ ∈ C; rw [ca, eT _ _ (hC' _ hu i)]; exact hC' _ hu i,
      fun j => ⟨z _ _ u _ rfl (hC _ hu i).1 (hC _ hu j).1 ((hC _ hu i).2.2 j), z _ _ u _ rfl (hC _ hu i).1 (hC' _ hu j) (cm _ hu i j)⟩⟩)
    (fun i => inverseStabilizerOrder_mul_heckeMatrix_symm S hA hS (hb i) _ _)
  replace sp := sp.trans (span_rational_eq_comap_extendByZero S C hL)
  have m1 : ∀ a, ExtendByZeroDoubleCosets S (v a) ∈ C := fun a => sp.le (Submodule.subset_span ⟨a, rfl⟩)
  have m2 : ∀ a, ExtendByZeroDoubleCosets S (v' a) ∈ C := fun a => sp.le (H a).1
  refine ⟨n, fun a => ExtendByZeroDoubleCosets S (v a), fun a => ExtendByZeroDoubleCosets S (v' a), la, la', E, hE, fun φ hφ => ?_, fun a => ⟨m1 a, m2 a, fun b => ?_, fun i => ?_⟩⟩
  · obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun R).1 (sp.ge (show ExtendByZeroDoubleCosets S _ ∈ C from (er φ hφ).symm ▸ hφ))
    exact ⟨c, by rw [← er φ hφ, ← hc, map_sum]; simp only [map_smul]⟩
  · simp only [ms_extendByZeroDoubleCosets_mul, extendByZeroDoubleCosets_out]; convert (H a).2.1 b
  · obtain ⟨h1, h2, h3, h4, h5, h6⟩ := (H a).2.2 i
    refine ⟨h1, h2, fun g => ⟨?_, ?_, ?_⟩, h6⟩
    · rw [← eT (hY i) _ (hC _ (m1 a) i).1, h3, map_smul]; rfl
    · have := congrFun (sh _ (m2 a) i) (g * q i)
      rw [← eT (hY' i) _ (hC' _ (m2 a) i), h4, map_smul] at this
      simpa using this.symm
    · have := congrFun (sh _ (m1 a) i) (g * q i)
      rw [← eT (hY' i) _ (hC' _ (m1 a) i), h5, map_smul] at this
      simpa using this.symm
end PadicSections.G.FunctionFieldLanglands.B2
