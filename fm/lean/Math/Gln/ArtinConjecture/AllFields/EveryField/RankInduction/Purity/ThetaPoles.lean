import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.Letters
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Ring
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.Measures.Main
noncomputable section
namespace ArtinAllFields.EF.RankInduction₂.Purity₃
open CategoryTheory IsLocalRing Gal Filter
open Pat (OO ultraLimitHom StageIndex₂)
variable {p : ℕ} [Fact p.Prime] {W : Type} [CommRing W] [IsScal p W] [Algebra ℤ_[p] W] {D : Setting p} {A : D.Cls} {n b : ℕ} {S T : D.K.Lev} {𝔱 : ComplexChoices W D}
  {𝔶 𝔰 𝔭 𝔮 : Ideal (𝒰 (OO W) D.K n)} {C : Cut n} [Algebra (ArtinSoluble.L.Op.Witt p) W] {𝔷 : ZetaOperatorFamily 𝔱} {u : 𝔷.Units n S} {r : Bool}

theorem ZetaOperatorFamily.pole (dp : S.IsDeep) (t : Test) {κ : 𝔷.Kind} (l : 𝔷.X κ ⊔ S ≤ T) (j : ℤ) : ∃ c : ℕ, ∀ (U : OpenSubgroup T.LevelClassGroup) (e : ℕ), ∃ N : ℕ, ∀ g (k : StageIndex₂ → ℤ), (∀ i, k i + N < 0) →
    ArtinAllFields.OperatorCalculus.RankAt (Ideal.Quotient.mk (maximalIdeal (𝕋 (OO W) D.K n) ^ e))
      (p ^ c • (𝔱.fr n S).op (t.tower n b S 𝔱) (.id _) fun i => 𝔷.op n S (κ, ⟨T, U, g, k i⟩) i) j 0 :=
  ZetaOperatorFamily.pole_at dp l t b j (InductionComplexes.frame_ae _ (.id _)) ⟨fun a h => (AdicMatrixCoefficients.local_lim _).1 a ((MC.LValueAlgebra.local_ι (𝔣 := 𝔱.fr n S)).1 _ h)⟩

theorem ZetaOperatorFamily.exists_meas (dp : S.IsDeep) {t : Test} {M} (h : (𝔷.zetaAlphabet r S).OccursInTower (t.tower n b S 𝔱) M) {B : Type} [CommRing B] [ArtinSoluble.CA.IsCNL B] (g : 𝕋 (OO W) D.K n →+* B) [IsLocalHom g]
    {φ : B →+* M.k} (e : φ.comp g = M.g) (f : Module.End M.k M.V →ₗ[M.k] M.k) (κ T) (inj : Function.Injective φ := by assumption) :
    ∃ (m : ℕ) (x : Fin m → M.k) (μ : _), ZetaOperatorFamily.IsMeas φ κ T (f ∘ M.ρ) x μ := by
  by_cases l : 𝔷.X κ ⊔ S ≤ T
  swap; · exact ⟨0, 0, 0, fun _ _ _ h => (l h.le).elim⟩
  obtain ⟨j, Φ, hΦ, val⟩ := AdicMatrixCoefficients.form_sub h.2 f
  obtain ⟨Ψ, hΨ, up⟩ := AdicMatrixCoefficients.form_up _ _ _ hΦ
  obtain ⟨c, pole⟩ := ZetaOperatorFamily.pole (n := n) (b := b) dp t l j
  obtain ⟨-, _, fin⟩ := AdicMatrixCoefficients.steady 𝔱 n b dp t
  obtain ⟨a, _, rk⟩ := fin.perf_unif (InductionComplexes.frame_datum_valid_of_isDeep _ dp) (InductionComplexes.frame_ae (𝔱.fr n S) (.id _)) (.inl rfl)
  have ne (c : ℕ) : M.g (p ^ c) ≠ 0 := by rw [map_pow, map_natCast]; exact pow_ne_zero _ (NeZero.ne _)
  obtain ⟨m, x, co, k⟩ := hΨ.coords e inj (rk j) (ne a) (ne c)
  choose μ hμ using fun i => ZetaOperatorFamily.meas_op dp l (co i) fun U e => (pole U e).imp fun N h z q lt => AdicMatrixCoefficients.map_pow_le g e
    ((k _).2 _ (by rw [← Nat.cast_pow, Nat.cast_smul_eq_nsmul]; exact h z (fun _ => q) fun _ => lt) i)
  refine ⟨m, x, μ, fun U z q ok => ?_⟩
  simp only [hμ]
  rw [← (k _).1, up]
  exact (val (.inl ⟨_, ok⟩)).symm

theorem ZetaOperatorFamily.meas_has (dp : S.IsDeep) {κ : 𝔷.Kind} (l : 𝔷.X κ ⊔ S ≤ T) {B : Type} [CommRing B] [ArtinSoluble.CA.IsCNL B] (nz : (p : B) ∈ nonZeroDivisors B)
    {g : 𝕋 (OO W) D.K n →+* B} [IsLocalHom g] {val} (h : (𝔱.fr n S).Has ((𝔱.fr n S).ord 𝔱.𝔫) g val) :
    ∃ θ : MC.𝔸 B T.LevelClassGroup, ∀ U a k, MC.co θ U a k = val (𝔷.op n S (κ, ⟨T, U, a, k⟩)) := by
  obtain ⟨-, v, eq⟩ := h
  obtain ⟨Φ, hΦ, ev⟩ := AdicMatrixCoefficients.form_val v
  obtain ⟨Ψ, hΨ, up⟩ := AdicMatrixCoefficients.form_up _ _ _ hΦ
  obtain ⟨c, pole⟩ := ZetaOperatorFamily.pole (n := n) (b := 0) dp .ord l (Sh.top (n + 1) 𝔱.𝔫.K)
  simp only [← eq, ← ev, ← up]
  refine ZetaOperatorFamily.meas_op dp l (Ψ.toAddMonoidHom.comp (HomologicalComplex.Hom.fAddMonoidHom _)) fun U e => ?_
  obtain ⟨e', rees⟩ := AdicMatrixCoefficients.exists_rees (maximalIdeal B) (pow_mem nz c) e
  refine (pole U e').imp fun N h z q lt => rees _ (AdicMatrixCoefficients.map_pow_le g e' ?_)
  rw [← Nat.cast_pow, ← nsmul_eq_mul, ← AddMonoidHom.map_nsmul]
  exact hΨ.mem (h z (fun _ => q) fun _ => lt)

end ArtinAllFields.EF.RankInduction₂.Purity₃
