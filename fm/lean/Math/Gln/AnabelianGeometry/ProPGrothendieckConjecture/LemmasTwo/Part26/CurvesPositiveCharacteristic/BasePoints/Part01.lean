import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.CurvesPositiveCharacteristic.Coverings.DeckTransformations

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.CurvesPositiveChar
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.ClassGroupPTorsion.C
open AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch (ord deg Dv LL dm IsRiemannGenus)
section
variable {k F Z L : Type} [Field k] [Field F] [Field Z] [Field L] [Algebra k F] [Algebra k Z] [Algebra k L]
variable (k) in
def fxC (R : Set F) (n : ℕ) : Subfield F := Subfield.closure (R ∪ algebraMap k F '' {ζ | ζ ^ n = 1})
theorem fxC_mono_of_dvd (R : Set F) {n m : ℕ} (h : n ∣ m) : fxC k R n ≤ fxC k R m := Subfield.closure_mono (Set.union_subset_union_right _ (Set.image_mono fun ζ e => by
  obtain ⟨j, rfl⟩ := h
  rw [Set.mem_setOf_eq, pow_mul, e, one_pow]))
theorem exists_finset_mem_fxC {p : ℕ} [hp : Fact p.Prime] [CharP k p] (hk : ConstantFieldCondition p k) {R : Set F} (h : IntermediateField.adjoin k R = ⊤) (S : Finset F) : ∃ n : ℕ, (n : k) ≠ 0 ∧ ∀ s ∈ S, s ∈ fxC k R n := by
  have two : ∀ {a b c : F}, (∀ C : Subfield F, a ∈ C → b ∈ C → c ∈ C) → (∃ n : ℕ, (n : k) ≠ 0 ∧ a ∈ fxC k R n) → (∃ n : ℕ, (n : k) ≠ 0 ∧ b ∈ fxC k R n) → ∃ n : ℕ, (n : k) ≠ 0 ∧ c ∈ fxC k R n :=
    fun o ⟨n, x, y⟩ ⟨m, z, w⟩ => ⟨n * m, by rw [Nat.cast_mul]; exact mul_ne_zero x z, o _ (fxC_mono_of_dvd R (dvd_mul_right n m) y) (fxC_mono_of_dvd R (dvd_mul_left m n) w)⟩
  have : ∀ a, ∃ n : ℕ, (n : k) ≠ 0 ∧ a ∈ fxC k R n := fun a => by
    induction (h ▸ IntermediateField.mem_top : a ∈ IntermediateField.adjoin k R) using IntermediateField.adjoin_induction with
    | mem a m => exact ⟨1, by simp, Subfield.subset_closure (.inl m)⟩
    | algebraMap c =>
      by_cases o : c = 0
      · exact ⟨1, by simp, by simp [o]⟩
      obtain ⟨j, j0, e⟩ := hk c
      have l := Nat.one_le_pow j p hp.out.pos
      exact ⟨p ^ j - 1, by simp [Nat.cast_sub l, j0], Subfield.subset_closure (.inr ⟨c, mul_right_cancel₀ o (by rw [← pow_succ, Nat.sub_add_cancel l, e, one_mul]), rfl⟩)⟩
    | add a b _ _ x y => exact two (fun _ => add_mem) x y
    | inv a _ x => exact two (fun _ o _ => inv_mem o) x x
    | mul a b _ _ x y => exact two (fun _ => mul_mem) x y
  choose n a b using this
  exact ⟨∏ s ∈ S, n s, by rw [Nat.cast_prod]; exact Finset.prod_ne_zero_iff.2 fun s _ => a s, fun s m => fxC_mono_of_dvd R (Finset.dvd_prod_of_mem _ m) (b s)⟩
theorem exists_galois_extension_lifting_aut {φ : F →ₐ[k] Z} {ψ : Z →ₐ[k] L} (gl : IsGaloisCovering (ψ.comp φ)) (d : Module.finrank (ψ.comp φ).fieldRange L ≠ 0) :
    (∀ x, (∀ δ : L ≃ₐ[k] L, (∀ a, δ (ψ a) = ψ a) → δ x = x) → ∃ b, ψ b = x) ∧ ∀ γ : Z ≃ₐ[k] Z, (∀ a, γ (φ a) = φ a) → ∃ δ : L ≃ₐ[k] L, ∀ a, δ (ψ a) = ψ (γ a) := by
  have fd : FiniteDimensional (ψ.comp φ).fieldRange L := Module.finite_of_finrank_pos (Nat.pos_of_ne_zero d)
  have := IsGalois.of_card_aut_eq_finrank _ _ ((Nat.card_congr (deckMapEquiv (ψ.comp φ))).symm.trans gl)
  let e := (ψ.comp φ).equivFieldRange
  let _ : Algebra (ψ.comp φ).fieldRange Z := (φ.comp e.symm.toAlgHom).toRingHom.toAlgebra
  let _ : Algebra Z L := ψ.toRingHom.toAlgebra
  have : IsScalarTower (ψ.comp φ).fieldRange Z L := .of_algebraMap_eq fun x => (congrArg Subtype.val (e.apply_symm_apply x)).symm
  have : IsScalarTower k Z L := .of_algebraMap_eq fun x => (ψ.commutes x).symm
  have := IsGalois.tower_top_of_isGalois (ψ.comp φ).fieldRange Z L
  have := Module.Finite.right (ψ.comp φ).fieldRange Z L
  refine ⟨fun x h => (IsGalois.mem_range_algebraMap_iff_fixed (F := Z) x).2 fun f => h (f.restrictScalars k) f.commutes, fun γ h => ?_⟩
  let χ : Z ≃ₐ[(ψ.comp φ).fieldRange] Z := AlgEquiv.ofRingEquiv (f := γ.toRingEquiv) fun _ => h _
  exact ⟨(χ.liftNormal L).restrictScalars k, χ.liftNormal_commutes L⟩
theorem exists_derivation_restrict {ψ : Z →ₐ[k] L} (d : Derivation k L L) (h : ∀ a, ∃ b, ψ b = d (ψ a)) : ∃ D : Derivation k Z Z, ∀ a, ψ (D a) = d (ψ a) := by
  choose D e using h
  have i : Function.Injective ψ := ψ.injective
  exact ⟨.mk' ⟨⟨D, fun a b => i (by simp [e])⟩, fun c a => i (by simp [e])⟩ fun a b => i (by simp [e]), e⟩
theorem exists_ringEquiv_restrict {ψ : Z →ₐ[k] L} (β : L ≃+* L) (h : ∀ a, ∃ b, ψ b = β (ψ a)) (h' : ∀ a, ∃ b, ψ b = β.symm (ψ a)) : ∃ B : Z ≃+* Z, ∀ a, ψ (B a) = β (ψ a) := by
  choose D e using h
  choose D' e' using h'
  have i : Function.Injective ψ := ψ.injective
  exact ⟨⟨⟨D, D', fun a => i (by simp [e, e']), fun a => i (by simp [e, e'])⟩, fun a b => i (by simp [e]), fun a b => i (by simp [e])⟩, e⟩
end
theorem base_point_statement_of_ratiosAndCoordinates (hs : HS) (_ : OperatorOnForms) (pb : CurvePullbackStatement) (vb : RatiosAndCoordinates) (f4 : F4) : FX := by
  classical
  intro p _ k _ _ _ Y d x dx g t K G ty kn hk M va S
  obtain ⟨m0, mM, m1⟩ : ∃ m ∈ M, m ≠ 0 := by
    by_contra! o
    have : x ∈ IntermediateField.adjoin k (DistinguishedFunctionSet M) := (vb p k Y d x dx g t K G ty kn M va).2.1 ▸ IntermediateField.mem_top
    obtain ⟨c, rfl⟩ := IntermediateField.mem_bot.1 (IntermediateField.adjoin_le_iff.2 (by rintro _ ⟨m, a, m', -, rfl⟩; simp [o m a]) this)
    simp at dx
  obtain ⟨n, n0, hn⟩ := exists_finset_mem_fxC hk (vb p k Y d x dx g t K G ty kn M va).2.1 (insert m0 (insert x S))
  refine ⟨n, n0, fun Z φ γ nγ γ0 fr γφ => ?_⟩
  have ga := fun (T : Fn k) (ψ : Z.F →ₐ[k] T.F) gl => exists_galois_extension_lifting_aut (φ := φ) (ψ := ψ) gl (by
    obtain ⟨m, e⟩ := (pb k Y T).1 (ψ.comp φ)
    choose u hu using fun V : Place k Y.F => exists_isUnif_thm V
    exact e ▸ ((pb k Y T).2 m u hu).2.1)
  have d1 : ∀ (T : Fn k) (ψ : Z.F →ₐ[k] T.F) d' K', DerivationExtends (d := d) (ψ.comp φ) d' K' → d' (ψ (φ x)) = 1 := fun T ψ d' K' ex => (ex.1 x).trans (by rw [dx, map_one])
  by_cases ez : ∃ (D : Derivation k Z.F Z.F) (z : Z.F), D z = 1
  swap
  · refine ⟨1, by simp, fun T ψ d' K' _ gl ex => (ez ?_).elim⟩
    obtain ⟨D, e⟩ := exists_derivation_restrict d' fun a => (ga T ψ gl).1 _ fun δ o => by
      have := ((hs p k T d' _ (d1 T ψ d' K' ex)).2.2.2.1 T.F).2 δ d' (ψ a)
      simpa [o, d1 T ψ d' K' ex] using this.symm
    exact ⟨D, φ x, ψ.injective ((e _).trans ((d1 T ψ d' K' ex).trans ψ.map_one.symm))⟩
  obtain ⟨D, z, ez⟩ := ez
  obtain ⟨N, f, N0, f0, df, hf⟩ := f4 p k Z D z ez hk γ γ0 fr
  refine ⟨N, N0, fun T ψ d' K' cl gl ex M' va' mm st β σ w c ⟨se, b1, b2⟩ => ?_⟩
  obtain ⟨fi, li⟩ := ga T ψ gl
  replace d1 := d1 T ψ d' K' ex
  have w0 : w ≠ 0 := fun o => by simpa [o, d1] using b1 (β.symm (ψ (φ x)))
  have ra : ∀ a ∈ DistinguishedFunctionSet M', β a = a := by
    rintro _ ⟨m, a, m', b, rfl⟩
    rw [map_div₀, ← mul_div_mul_right _ _ w0, b2 m a, b2 m' b]
    refine mul_div_mul_left _ _ fun o => m1 ?_
    simpa [o, w0] using b2 _ (mm m0 mM)
  obtain ⟨⟨t', ht⟩, -⟩ := hs p k T d' _ d1
  obtain ⟨g', hg⟩ := riemann (k := k) (F := T.F)
  lift g' to ℕ using isGenus_nonneg hg
  have cm : ∀ δ : T.F ≃ₐ[k] T.F, (∀ a, δ (ψ (φ a)) = ψ (φ a)) → ∀ a, δ (β a) = β (δ a) := fun δ o a => by
    induction ((vb p k T d' _ d1 g' t' K' hg ht ex.2 M' va').2.1 ▸ IntermediateField.mem_top : a ∈ IntermediateField.adjoin k (DistinguishedFunctionSet M')) using IntermediateField.adjoin_induction with
    | mem a m =>
      rw [ra a m, ra]
      obtain ⟨m, a, m', b, rfl⟩ := m
      exact ⟨_, st δ o m a, _, st δ o m' b, map_div₀ _ _ _⟩
    | algebraMap c => rw [se, δ.commutes, δ.commutes, se]
    | add a b _ _ x y => simp only [map_add, x, y]
    | inv a _ x => simp only [map_inv₀, x]
    | mul a b _ _ x y => simp only [map_mul, x, y]
  obtain ⟨B, hB⟩ := exists_ringEquiv_restrict (ψ := ψ) β (fun a => fi _ fun δ o => by rw [cm δ fun _ => o _, o]) fun a => fi _ fun δ o => β.injective (by rw [← cm δ fun _ => o _, β.apply_symm_apply, o])
  have i : Function.Injective ψ := ψ.injective
  have : NeZero (N : k) := ⟨N0⟩
  have : NeZero N := .of_neZero_natCast k
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot k N
  obtain ⟨j, -, hj⟩ := hζ.eq_pow_of_pow_eq_one (ξ := σ ζ) (by rw [← map_pow, hζ.pow_eq_one, map_one])
  obtain ⟨y, hy⟩ := cl f df
  have y0 : y ≠ 0 := fun o => (map_ne_zero ψ).2 f0 (by rw [← hy, o, zero_pow (NeZero.ne N)])
  obtain ⟨a, ha⟩ := fi (β y / y ^ j) fun δ o => by
    obtain ⟨l, -, e⟩ := (hζ.map_of_injective (algebraMap k T.F).injective).eq_pow_of_pow_eq_one (ξ := δ y / y) (by rw [div_pow, ← map_pow, hy, o, div_self ((map_ne_zero ψ).2 f0)])
    rw [map_div₀, map_pow, cm δ fun _ => o _, (div_eq_iff y0).1 e.symm, map_mul, map_pow, se, ← hj, map_pow, mul_pow, pow_right_comm]
    exact mul_div_mul_left _ _ (pow_ne_zero _ (pow_ne_zero _ ((map_ne_zero _).2 (hζ.ne_zero (NeZero.ne N)))))
  obtain ⟨δ, hδ⟩ := li γ γφ
  have fz := hf B σ j a (fun c => i (by rw [hB, ψ.commutes, ψ.commutes, se])) (fun b => i (by rw [hB, ← hδ, ← hδ, hB, cm δ fun _ => by rw [hδ, γφ]])) (fun ξ e => by
    obtain ⟨l, -, rfl⟩ := hζ.eq_pow_of_pow_eq_one e
    rw [map_pow, ← hj, pow_right_comm]) (i (by rw [hB, map_mul, map_pow, map_pow, ha, ← hy, map_pow, pow_right_comm, ← mul_pow, mul_div_cancel₀ _ (pow_ne_zero _ y0)]))
  have fs : ∀ s ∈ fxC k (DistinguishedFunctionSet M) (orderOf γ), β (ψ (φ s)) = ψ (φ s) := (Subfield.closure_le (t := RingHom.eqLocusField (β.toRingHom.comp (ψ.comp φ).toRingHom) (ψ.comp φ).toRingHom)).2 (by
    rintro _ (⟨m, a, m', b, rfl⟩ | ⟨ξ, e, rfl⟩)
    · exact ra _ ⟨_, mm m a, _, mm m' b, map_div₀ (ψ.comp φ) _ _⟩
    change β (ψ (φ _)) = ψ (φ _)
    rw [φ.commutes, ψ.commutes, se, fz ξ e])
  replace fs := fun s m => fs s (fxC_mono_of_dvd _ nγ (hn s m))
  obtain rfl : w = 1 := by simpa [fs x (by simp), d1] using (b1 (ψ (φ x))).symm
  refine ⟨(algebraMap k T.F).injective ?_, rfl, fun s m => fs s (by simp [m])⟩
  simpa [fs m0 (by simp), m1] using (b2 _ (mm m0 mM)).symm
end ProPGrothendieck.MotivicMarkedExtensions.T1.CurvesPositiveChar
