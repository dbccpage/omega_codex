import Gln.ArtinConjecture.AllFieldsProofs.BlockStep.BlockCut.PolynomialIdentities
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.PolynomialRealisedMatrices
open CategoryTheory ArtinAllFields.CyclicPatchedModules ArtinAllFields.EF.BlockStep₂
variable {p r : ℕ} {ι₀ ι k O A : Type} [Field k] [CommRing O] [Algebra k O] [CommRing A]

theorem corner_poly {A O 𝔄 ι : Type*} [CommRing A] [CommRing O] [Ring 𝔄] [Algebra A 𝔄] {h m : ℕ}
    {π : A →+* O} {v : ι → Matrix (Fin h) (Fin h) O} {E : ι → 𝔄} {M : Matrix (Fin h) (Fin h) O} {x y : 𝔄}
    {a : Matrix (Fin h) (Fin m) O} {b : Matrix (Fin m) (Fin h) O} (su : Function.Surjective π)
    (ba : b * a = 1) (he : IsPolynomiallyRealised π v E (a * b) x) (hN : IsPolynomiallyRealised π v E (a * b * M * (a * b)) y) (q : Polynomial O) :
    ∃ z, IsPolynomiallyRealised π v E (a * Polynomial.aeval (b * M * a) q * b) z := by
  let U := b * M * a
  have hN' : a * b * M * (a * b) = a * U * b := by simp only [U, Matrix.mul_assoc]
  have hpow : ∀ n : ℕ, ∃ z, IsPolynomiallyRealised π v E (a * U ^ n * b) z := by
    intro n
    induction n with
    | zero => exact ⟨x, by simpa using he⟩
    | succ n ih =>
      obtain ⟨z, hz⟩ := ih
      refine ⟨z * y, ?_⟩
      have h1 := hz.mul hN
      rw [hN'] at h1
      convert h1 using 1
      calc a * U ^ (n + 1) * b = a * U ^ n * (1 * U) * b := by rw [Matrix.one_mul, pow_succ]; simp only [Matrix.mul_assoc]
        _ = _ := by rw [← ba]; simp only [Matrix.mul_assoc]
  induction q using Polynomial.induction_on' with
  | add q q' hq hq' =>
    obtain ⟨z, hz⟩ := hq
    obtain ⟨z', hz'⟩ := hq'
    exact ⟨z + z', by simpa [map_add, Matrix.mul_add, Matrix.add_mul] using hz.add hz'⟩
  | monomial n c =>
    obtain ⟨z, hz⟩ := hpow n
    obtain ⟨c', rfl⟩ := su c
    exact ⟨c' • z, by simpa [Polynomial.aeval_monomial, ← Algebra.smul_def] using hz.smul c'⟩

theorem cayleyHamilton_mul_aeval_eq_det {R : Type*} [CommRing R] {m : ℕ} (U : Matrix (Fin m) (Fin m) R) :
    ∃ q : Polynomial R, U * Polynomial.aeval U q = U.det • (1 : Matrix (Fin m) (Fin m) R) := by
  have h2 : Polynomial.aeval U U.charpoly.divX * U + algebraMap R _ (U.charpoly.coeff 0) = 0 := by
    have h3 := congrArg (Polynomial.aeval U) (Polynomial.divX_mul_X_add U.charpoly)
    simpa [U.aeval_self_charpoly] using h3
  have h4 : U * Polynomial.aeval U U.charpoly.divX = Polynomial.aeval U U.charpoly.divX * U := by
    have := congrArg (Polynomial.aeval U) (mul_comm Polynomial.X U.charpoly.divX)
    simpa only [map_mul, Polynomial.aeval_X] using this
  have hc : U.det = (-1) ^ m * U.charpoly.coeff 0 := by rw [Matrix.det_eq_sign_charpoly_coeff, Fintype.card_fin]
  refine ⟨Polynomial.C (-(-1) ^ m) * U.charpoly.divX, ?_⟩
  rw [map_mul, Polynomial.aeval_C, ← Matrix.mul_assoc, ← Algebra.commutes, Matrix.mul_assoc, h4, eq_neg_of_add_eq_zero_left h2,
    mul_neg, ← map_mul, ← map_neg, hc, Algebra.algebraMap_eq_smul_one]
  congr 1
  ring

theorem mem_span_smul_top {M : Type} [AddCommGroup M] [Module A M] {ϖ : A} {x : M} :
    x ∈ (Ideal.span {ϖ} : Ideal A) • (⊤ : Submodule A M) ↔ ∃ y, ϖ • y = x := by
  rw [Submodule.ideal_span_singleton_smul, Submodule.mem_smul_pointwise_iff_exists]
  simp

section Sigma
variable {E : Cx A} {ϖ s : A} {σ : DegreewiseAddEnd E}

theorem sigma_cyc (σch : σ.IsChainEndomorphism) (σϖ : Commute σ (DegreewiseAddEnd.of (ϖ • 1))) {i : ℤ} {v : E.X i} (hv : v ∈ cyc E (.span {ϖ}) i) :
    σ i v ∈ cyc E (.span {ϖ}) i := by
  have hv' : dif E i (i + 1) v ∈ (Ideal.span {ϖ} : Ideal A) • (⊤ : Submodule A (E.X (i + 1))) := hv
  show dif E i (i + 1) (σ i v) ∈ (Ideal.span {ϖ} : Ideal A) • (⊤ : Submodule A (E.X (i + 1)))
  obtain ⟨y, hy⟩ := mem_span_smul_top.1 hv'
  rw [← σch i (i + 1) v, ← hy]
  have h1 := congrFun σϖ.eq (i + 1)
  have h2 : σ (i + 1) (ϖ • y) = ϖ • σ (i + 1) y := DFunLike.congr_fun h1 y
  rw [h2]
  exact mem_span_smul_top.2 ⟨_, rfl⟩

theorem sigma_pow_cyc (σch : σ.IsChainEndomorphism) (σϖ : Commute σ (DegreewiseAddEnd.of (ϖ • 1))) (n : ℕ) {i : ℤ} {v : E.X i}
    (hv : v ∈ cyc E (.span {ϖ}) i) : (σ ^ n) i v ∈ cyc E (.span {ϖ}) i := by
  induction n generalizing v with
  | zero => simpa using hv
  | succ n ih =>
    show (σ ^ n) i (σ i v) ∈ _
    exact ih (sigma_cyc σch σϖ hv)

theorem sigma_pow_right (right : ∀ i v, s • σ i v = v) (n : ℕ) {i : ℤ} (v : E.X i) : s ^ n • (σ ^ n) i v = v := by
  induction n generalizing v with
  | zero => simp
  | succ n ih =>
    show s ^ (n + 1) • (σ ^ n) i (σ i v) = v
    rw [pow_succ', mul_smul, ih, right]

end Sigma

theorem cut_vanish (t : Table p ι₀ ι k O) {π : A →+* O} {ϖ : A} {f : k → A} {Y : BoundarySequence A} {Φ : Maps r Y} {g : ℤ}
    {dZ : Fin (r + 1) → (Y.E ⟶ Y.E)} {op : ι → Y.SequenceOperator} {polar : Set ι} {b : ℤ → ℕ} {φ : Finset (Fin r) → Mat Y.B Y.E}
    (odd : 2 < p) (su : Function.Surjective π) (ker : RingHom.ker π = .span {ϖ}) (sec : ∀ c, π (f c) = algebraMap k O c)
    (laws : Φ.Laws p (.span {ϖ}) g (op t.Z).E dZ op t.own polar b φ)
    (faith : ∀ P, evalWords π t.v P = 0 → Null (.span {ϖ}) 0 (mat (evalWords id (fun ν => (op ν).E) P : End Y.E)))
    {s : A} (hZ : t.θ t.Z = π s) {σ : DegreewiseAddEnd Y.E} (σch : σ.IsChainEndomorphism) (right : ∀ i v, s • σ i v = v)
    (σϖ : Commute σ (DegreewiseAddEnd.of (ϖ • 1))) :
    ∀ i j, i + (-g - r) = j → ∀ v ∈ cyc Y.E (.span {ϖ}) i,
      Φ.i₀ i j (app (evalWords f (fun ν => (op (t.lift ν)).E) t.e₀) i v) ∈ boundary₂ Y.X (.span {ϖ}) j := by
  set 𝔟 : Ideal A := .span {ϖ} with h𝔟
  let opE : ι → End Y.E := fun ν => (op ν).E
  let opX : ι → End Y.X := fun ν => (op ν).X
  let e0E := evalWords f (opE ∘ t.lift) t.e₀
  let e0X := evalWords f (opX ∘ t.lift) t.e₀
  have hone : ∀ n : ℕ, (1 : A) ^ n - 1 ∈ 𝔟 := fun n => by simp
  have cI : ∀ ν ∈ t.own, IntertwinesModBoundaries 𝔟 (-g - r) Φ.i₀ (Φ.c true • opE ν) ((1 : A) • opX ν) := fun ν hν => by
    rw [one_smul]; exact intertwinesModBoundaries_of_inter (laws.op_i₀ ν hν)
  have hsupportWords : ∀ w ∈ t.e₀.support, p - 1 ∣ w.length ∧ ∀ ν ∈ w, t.lift ν ∈ t.own := fun w hw =>
    ⟨(t.idem₀.even w hw).1, fun ν hν => (t.le ((t.idem₀.even w hw).2 ν hν)).2⟩
  have e0I : IntertwinesModBoundaries 𝔟 (-g - r) Φ.i₀ e0E e0X :=
    intertwinesModBoundaries_wordPolyEval (d := p - 1) (laws.root true) (hone _) fun w hw => ⟨(hsupportWords w hw).1, fun ν hν => cI _ ((hsupportWords w hw).2 ν hν)⟩
  let M₀ := evalWords id (t.v ∘ t.lift) t.e₀
  have r0 : IsPolynomiallyRealised π t.v opE M₀ e0E := IsPolynomiallyRealised.evalWordPoly_realised sec t.lift t.e₀
  have rZ : IsPolynomiallyRealised π t.v opE (t.v t.Z) (opE t.Z) := IsPolynomiallyRealised.gen _
  obtain ⟨m, a, b, ζ, hab, hba, hζ, htri⟩ := t.idem₀.tri
  have hv : ∀ ν, (t.v ∘ t.lift) ν = (t.v₀ ν).map (algebraMap k O) := fun ν => (t.const ν).1
  have hθ : ∀ ν, (t.θ ∘ t.lift) ν = algebraMap k O (t.θ₀ ν) := fun ν => (t.const ν).2
  set a' := a.map (algebraMap k O)
  set b' := b.map (algebraMap k O)
  have hab' : a' * b' = M₀ := by rw [← Matrix.map_mul, hab]; exact (wordPolyEval_map_algebraMap hv _).symm
  have hba' : b' * a' = 1 := by rw [← Matrix.map_mul, hba]; exact Matrix.map_one _ (map_zero _) (map_one _)
  set U := b' * t.v t.Z * a'
  have key := tensorSpan_key hv hθ htri (mem_wordSpanOfDegree_one_of_mem_own t ζ t.𝒯₀ subset_rfl _ t.Z.2)
  have hdet : U.det = algebraMap k O (∏ i, ζ i) * π s ^ m := by
    rw [Matrix.det_of_isUpperTriangular (fun i j hij => by
      have := key i j (le_of_lt hij)
      rwa [if_neg (ne_of_lt hij : j ≠ i)] at this)]
    simp only [U]
    rw [Finset.prod_congr rfl fun i _ => (by simpa using key i i le_rfl), map_prod, ← hZ, Finset.prod_mul_distrib,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hζ0 : (∏ i, ζ i) ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro i _ h0
    have h1 : ζ i ^ (p - 1) = 1 := congrFun hζ i
    rw [h0, zero_pow (by omega)] at h1
    exact zero_ne_one h1
  obtain ⟨q, hq⟩ := cayleyHamilton_mul_aeval_eq_det U
  obtain ⟨w, rw⟩ := corner_poly su hba' (x := e0E) (by rw [hab']; exact r0) (M := t.v t.Z) (y := e0E * opE t.Z * e0E)
    (by rw [hab']; exact (r0.mul rZ).mul r0) q
  have hmat : (algebraMap k O (∏ i, ζ i) * π s ^ m) • M₀ = M₀ * t.v t.Z * M₀ * (a' * Polynomial.aeval U q * b') := by
    rw [← hab', ← hdet]
    calc U.det • (a' * b') = a' * (U.det • (1 : Matrix (Fin m) (Fin m) O)) * b' := by
          rw [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul]
      _ = a' * (U * Polynomial.aeval U q) * b' := by rw [hq]
      _ = a' * b' * t.v t.Z * (a' * b') * (a' * Polynomial.aeval U q * b') := by
          simp only [U, Matrix.mul_assoc]
          rw [← Matrix.mul_assoc b' a', hba', Matrix.one_mul]
  have rl : IsPolynomiallyRealised π t.v opE ((algebraMap k O (∏ i, ζ i) * π s ^ m) • M₀) ((f (∏ i, ζ i) * s ^ m) • e0E) := by
    have h1 := IsPolynomiallyRealised.smul (f (∏ i, ζ i) * s ^ m) r0
    rwa [map_mul, map_pow, sec] at h1
  rw [hmat] at rl
  have rr : IsPolynomiallyRealised π t.v opE (M₀ * t.v t.Z * M₀ * (a' * Polynomial.aeval U q * b')) (e0E * opE t.Z * e0E * w) :=
    ((r0.mul rZ).mul r0).mul rw
  have step : ∀ i j, i + (-g - r) = j → ∀ v ∈ cyc Y.E 𝔟 i,
      (f (∏ i, ζ i) * s ^ m) • Φ.i₀ i j (app e0E i v) ∈ boundary₂ Y.X 𝔟 j := by
    intro i j hij v hv
    have h1 := faith_rel t faith rl rr hv
    have h2 := (preserves_of_isChainMap laws.iZero_isChainMap i j hij).2 _ h1
    rw [map_sub, app_smul, map_smul] at h2
    refine (Submodule.sub_mem_iff_left _ ?_).1 h2
    simp only [app_mul]
    have hx : app e0E i (app w i v) ∈ cyc Y.E 𝔟 i := app_cyc _ (app_cyc _ hv)
    have h3 := null_app laws.i₀_Z hij hx
    simp only [comp_app Φ.i₀ (mat (op t.Z).E) (add_zero i), mat_same] at h3
    exact (e0I.mem hij (app_cyc (opE t.Z) hx)).2 (app_mem_boundaries e0X h3)
  intro i j hij v hv
  show Φ.i₀ i j (app e0E i v) ∈ _
  have h1 := step i j hij _ (sigma_pow_cyc σch σϖ m hv)
  rw [mul_smul, ← LinearMap.map_smul (Φ.i₀ i j), ← LinearMap.map_smul (app e0E i), sigma_pow_right right m v] at h1
  have hinv : f (∏ i, ζ i)⁻¹ * f (∏ i, ζ i) - 1 ∈ 𝔟 := by
    have h0 : f (∏ i, ζ i)⁻¹ * f (∏ i, ζ i) - 1 ∈ RingHom.ker π := by
      rw [RingHom.mem_ker, map_sub, map_mul, sec, sec, ← map_mul, inv_mul_cancel₀ hζ0, map_one, map_one, sub_self]
    rw [ker] at h0
    exact h0
  have h2 := Submodule.smul_mem _ (f (∏ i, ζ i)⁻¹) h1
  rw [← mul_smul] at h2
  have h3 : (f (∏ i, ζ i)⁻¹ * f (∏ i, ζ i) - 1) • Φ.i₀ i j (app e0E i v) ∈ boundary₂ Y.X 𝔟 j :=
    mem_boundaries_of_mem_ideal_smul (Submodule.smul_mem_smul hinv Submodule.mem_top)
  rw [sub_smul, one_smul] at h3
  exact (Submodule.sub_mem_iff_right _ h2).1 h3

end ArtinAllFieldsProofs.PolynomialRealisedMatrices
