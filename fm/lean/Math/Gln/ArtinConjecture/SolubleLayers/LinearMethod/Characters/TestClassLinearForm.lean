import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Characters.LocalGenerator
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.Reciprocity.Main
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.LocalModel.Cover
noncomputable section
namespace ArtinSoluble.L.CharacterCase
open C Filter CocycleWedge
open PadicHodge (Qp)
variable {p : ℕ} [Fact p.Prime] {K : PField p} [FiniteDimensional ℚ_[p] K] {𝒢 : Type} [CommGroup 𝒢] [TopologicalSpace 𝒢] [IsFiniteZpModule p 𝒢]
  (A : Rec.Ab K 𝒢) {a : ℕ} {s : Bool → Fin a → PadicAbsoluteGaloisGroup₂ p} {d : (Option (Fin a ⊕ Fin a) → K.fixingSubgroup) → Iwasawa ℤ_[p] 𝒢}

theorem CocycleWedge.list_bij (hs : IsList K s) (t : Bool) : Function.Bijective (Sum.elim (Rec.emb K ∘ s t) (Rec.emb K ∘ s (!t))) := by
  have : Function.Bijective (Sum.elim (fun i : Fin a => (t, i)) fun i => (!t, i)) := by
    cases t <;> simp [Function.Bijective, Function.Injective, Function.Surjective]
  convert (Loc.embEquiv.bijective.comp hs.bij).comp this using 1
  funext i; cases i <;> rfl

theorem CocycleWedge.list_rank (hs : IsList K s) : Module.finrank ℚ_[p] K = 2 * a := by
  rw [← Rec.card_emb, ← Fintype.card_of_bijective (list_bij hs true)]; simp [two_mul]

theorem CocycleWedge.mn_elim_eq_mul_det {G F : Type} [CommRing F] (b : G → F) (e : Fin a → G → F) (x : G) {g : Fin a → G} (h : ∀ i, b (g i) = 0) :
    mn (Option.elim' b e) (Option.elim' x g) = b x * (Matrix.of fun i j => e i (g j)).det := by
  rw [mn, ← Matrix.det_submatrix_equiv_self (finSuccEquiv a), Matrix.det_succ_column_zero, Fin.sum_univ_succ, ← Matrix.det_transpose]
  simp [h, Matrix.submatrix, Matrix.transpose]

theorem CocycleWedge.alt_smul {G F M : Type} [CommRing F] [AddCommGroup M] [Module F M] {S : G → Prop} {n} {Y : (G → F) [⋀^Fin a]→ₗ[F] M}
    (cg : ∀ h h', (∀ i g, S g → h i g = h' i g) → Y h = Y h') {x : Fin a → Fin n → F} {e : Fin n → G → F} {c : Fin a → F} {h : Fin a → G → F}
    (H : ∀ i g, S g → ∑ t, x i t * e t g = c i * h i g) : Y (fun i => ∑ t, x i t • e t) = (∏ i, c i) • Y h :=
  (cg _ _ fun i g m => by rw [Finset.sum_apply]; exact H i g m).trans (Y.map_smul_univ c h)

theorem exists_linear (hp : 7 ≤ p) (hs : IsList K s) (hd : IsDet₀ A d) (z : P.Roots p) (U : Rec.Unif p K) (t : Bool)
    {G : Rec.Cover p K (Fin a)} {v : G.X} (base : G.IsBase (Rec.emb K ∘ s t) v) {f r b} (ind : G.IsInd f r b) (x y : 𝒢) :
    ∃ (N n : ℕ) (h : Fin n → Fin a → K.fixingSubgroup → Iwasawa ℤ_[p] 𝒢) (α : Fin n → Rec.Char p 𝒢 → Rec.M p (Fin a)),
      (∀ l i, IsUniversalCharCocycle A (h l i)) ∧ (∀ l, Rec.IsFam (Rec.CompletedUnramifiedIntegers p K) (α l)) ∧
      ∀ (χ : Rec.Char p 𝒢) k (e : Fin a → PadicAbsoluteGaloisGroup₂ p → ℂ_[p]), χ x ≠ 1 → χ y ≠ A.eps y → Rec.HasIntegerWeights (χ.on A.art) k →
        (∀ i, Rec.IsExp K z (A.toGal χ) (s t i) (k (Rec.emb K (s t i))) (e i)) →
        ∃ w : Fin n → ℂ_[p], (∀ l, IsWedge₀ A d χ e (fun i g => (at₀ χ (h l i g) : ℂ_[p])) (w l)) ∧
          ∑ l, w l • α l χ - ((χ.toC x - 1) * (χ.toC y - A.eps.toC y)) ^ N • G.F z (Rec.emb K ∘ s t) v (χ.on A.art) k ∈
            G.cob U (χ.on A.art U.π) := by
  have rk := list_rank hs
  have pos := pos_of_rank rk
  obtain ⟨x, rfl⟩ := A.gal_surj x
  obtain ⟨Y, hY⟩ := A.exists_isReciprocityClassMap z U ind
  obtain ⟨u, hu⟩ := hY.recip _ v base
  obtain ⟨n, c, E, hE, sum⟩ := CocycleWedge.exists_comm A x y
  obtain ⟨m, J, binet⟩ := Rec.exists_minors ℂ_[p] (Fin a) (Fin n)
  choose α fam hα using fun t => hY.integral _ fun i => hE (J t i)
  obtain ⟨N, xs, h, hh, exp⟩ := exists_expand hd rk y
  refine ⟨a + a + 1, N, h, fun l χ => (χ.toC u⁻¹ * cb A χ x ^ a * (χ.toC y - A.eps.toC y)) •
    ∑ t, atC χ (d (cat (Option.elim' x fun j => (c (J t j)).1) (xs l))) • α t χ, hh, fun l => ?_, fun χ k e nx ny wts ex => ?_⟩
  · refine Rec.Ops.smul_mem (mul_mem (mul_mem (Rec.iwasawaFunctionRing₂.toC_mem_iwasawa u⁻¹) (pow_mem (sub_mem (Rec.iwasawaFunctionRing₂.toC_mem_iwasawa (A.gal x)) (one_mem _)) a))
      (sub_mem (Rec.iwasawaFunctionRing₂.toC_mem_iwasawa y) (Rec.iwasawaFunctionRing₂.const_mem (A.eps_mem y)))) fun i => ?_
    simp only [Rec.Symb.sum_apply, ← Finset.sum_fn]
    exact sum_mem fun t _ => Rec.Ops.smul_mem (atC_mem K _).1 (fam t) i
  have reg : A.Reg χ := ⟨fun e => nx (by rw [e]; rfl), fun e => ny (by rw [e])⟩
  obtain ⟨V⟩ := exists_vol hd rk reg.2
  have ze := zc_option_elim fun i => isCocycle_iff.1 (ex i).isCocycle
  obtain ⟨κ, -, H⟩ := V.exists_dagger ze
  have dag := (V.dagger_iff (.id _) ze 1 1 κ).2 fun h x a b => congrArg (1 * ·) (H h x a b)
  simp only [one_mul, RingHom.id_apply] at dag
  refine ⟨fun l => pl κ fun j g => atC χ (h l j g), fun l => ?_, ?_⟩
  · obtain ⟨w, hw, -⟩ := V.existsUnique ze fun j => zc_atC_of_isCocycle (hh l j)
    obtain rfl := H _ w (fun j => zc_atC_of_isCocycle (hh l j)) hw
    exact hw
  dsimp only
  simp only [smul_comm (pl _ _), ← Finset.smul_sum]
  simp only [Finset.smul_sum (r := pl _ _), smul_smul]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_smul, exp χ reg.2, dag, mn_elim_eq_mul_det (cb A χ) _ _ fun _ => cb_commutator_eq_zero _]
  simp only [← smul_smul, ← Finset.smul_sum, ← hα _ χ reg]
  rw [binet (Y χ) (E · χ) fun i t => e i (c t).1.1, alt_smul (hY.congr χ) fun i => sum χ _ (ex i).isCocycle, Fin.prod_const]
  have mem := Submodule.smul_mem _ (χ.toC u⁻¹) (hu χ k e reg ⟨wts, ex⟩)
  rw [smul_sub, smul_smul, ← map_mul, inv_mul_cancel, map_one, one_smul] at mem
  refine (congrArg (· ∈ _) ?_).mp (Submodule.smul_mem _ (((χ.toC (A.gal x) - 1) * (χ.toC y - A.eps.toC y)) ^ (a + a + 1)) mem)
  rw [smul_sub, sub_left_inj]
  simp only [smul_smul, Pi.sub_apply, Pi.one_apply, mul_pow]
  exact congrArg (· • Y χ e) (by ring)

theorem bracket_eq_F (hs : IsList K s) (z : P.Roots p) (t : Bool) (G : Rec.Cover p K (Fin a)) (v χ) {k : _ → ℤ}
    (hk : ∀ i, k (Rec.emb K (s (!t) i)) ≤ 0) : G.bracket z (Rec.emb K ∘ s t) v (Rec.onUnits (Rec.smooth χ k)) k =
      (∏ i, ((k (Rec.emb K (s t i)) - 1).toNat.factorial : ℂ_[p])) • G.F z (Rec.emb K ∘ s t) v χ k := by
  have (i : Fin a) : (k (Rec.emb K (s (!t) i)) - 1).toNat = 0 := by have := hk i; omega
  rw [Rec.Cover.bracket, Rec.Cover.F, smul_smul, Finset.prod_mul_distrib, ← (list_bij hs t).prod_comp, Fintype.prod_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr, Function.comp_apply, this, Nat.factorial_zero, Nat.cast_one, Finset.prod_const_one, mul_one]

end ArtinSoluble.L.CharacterCase
