import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Multivectors.Construction.LocalDefs
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.BoundaryVectors.PrincipalUnitsSite
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Characters.BoundaryScales
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.BoundaryNeighbourhoods
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.BoundarySize
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.LocalClassFieldTheory
noncomputable section
namespace ArtinSoluble.L.Multivectors.BalancedPairs
open Filter Topology Loc Function
variable {p : ℕ} [hp : Fact p.Prime] {𝔈 : Curve p} {K : PField p} [FiniteDimensional ℚ_[p] K]
  {G : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] {E : Edge p G} {χ ψ : Chars Kˣ ℂ_[p]}
attribute [local instance] Vec.CoefficientExtension₂.ultra

theorem block_det {I J R : Type} [Fintype I] [Fintype J] [DecidableEq J] [CommRing R] {M : I → Type} [∀ i, AddCommGroup (M i)]
    [∀ i, Module R (M i)] (z : MultilinearMap R (fun a : I × J => M a.1) R)
    (alt : ∀ (x : ∀ a : I × J, M a.1) i j j', j ≠ j' → x (i, j) = x (i, j') → z x = 0) (x : ∀ i, J → M i) (A : I → Matrix J J R) :
    (z fun a => ∑ k, A a.1 a.2 k • x a.1 k) = (∏ i, (A i).det) * z fun a => x a.1 a.2 := by
  have := Classical.decEq I
  let w : MultilinearMap R (fun _ : I × J => J → R) R := z.compLinearMap fun a => Fintype.linearCombination R (x a.1)
  let o : J → J → R := Pi.basisFun R J
  have one (B : I → J → J → R) (i) (C : J → J → R) : w (uncurry (update B i C)) = (Matrix.of C).det * w (uncurry (update B i o)) := by
    have up (_ : DecidableEq J) (C : J → J → R) (j v) : uncurry (update B i (update C j v)) = update (uncurry (update B i C)) (i, j) v := by
      funext ⟨a, b⟩
      by_cases h : a = i <;> simp [h, update_apply]
    let f : (J → R) [⋀^J]→ₗ[R] R :=
      { toFun C := w (uncurry (update B i C))
        map_update_add' := by intros; simp only [up, w.map_update_add]
        map_update_smul' := by intros; simp only [up, w.map_update_smul]
        map_eq_zero_of_eq' := fun C j j' e n => alt _ i j j' n (by simp [e]) }
    have := congrArg (· C) (f.eq_smul_basis_det (Pi.basisFun R J))
    simp only [AlternatingMap.smul_apply, Pi.basisFun_det_apply, smul_eq_mul] at this
    exact this.trans (mul_comm _ _)
  have all (s : Finset I) : w (uncurry (s.piecewise (fun i j k => A i j k) fun _ => o)) = (∏ i ∈ s, (A i).det) * w (uncurry fun _ => o) := by
    induction s using Finset.induction with
    | empty => simp
    | insert i s h ih =>
      rw [Finset.piecewise_insert, one, update_eq_self_iff.2 (by simp [h]), ih, Finset.prod_insert h, mul_assoc]; rfl
  simpa [w, o, uncurry, Fintype.linearCombination_apply, Pi.single_apply] using all .univ

theorem ratio_det {I J R : Type} [Fintype I] [Fintype J] [NormedCommRing R] [NormedAlgebra (PadicAlgCl p) R] [NormOneClass R]
    [IsUltrametricDist R] [CompleteSpace R] {Fr : Blk.Frame K} {D : Blk.Bd Fr} {δ : I → Kˣ →ₜ* Rˣ} {t} {x : I → R}
    (h : ∀ i, CharacterCase.Ratio D t (δ i) (x i)) (e : Bool → J → Emb p K) (he : (uncurry e).Bijective ∧ ∀ t j, side (e t j) = t)
    (z : MultilinearMap R (fun a : I × J => Blk.H (δ a.1)) R)
    (alt : ∀ (x : ∀ a : I × J, Blk.H (δ a.1)) i j j', j ≠ j' → x (i, j) = x (i, j') → z x = 0) :
    (z fun a => Fr.exp _ (e t a.2)) = (∏ i, x i) * z fun a => D.h _ (e t a.2) := by
  classical
  choose M d hM using h
  let f : J ≃ cmType K t := .ofBijective (fun j => ⟨e t j, by simp [cmType, he.2]⟩)
    ⟨fun a b k => congrArg Prod.snd (@he.1.1 (t, a) (t, b) (congrArg Subtype.val k)), fun ⟨σ, k⟩ => by
      obtain ⟨⟨s, j⟩, rfl⟩ := he.1.2 σ
      obtain rfl : s = t := by simpa [cmType, he.2] using k
      exact ⟨j, rfl⟩⟩
  have := block_det (M := fun i => Blk.H (δ i)) z alt (fun i j => D.h _ (e t j)) fun i => (M i).submatrix f f
  simp only [Matrix.det_submatrix_equiv_self] at this
  convert this using 2
  · exact funext fun a => (hM a.1 (f a.2)).trans (f.sum_comp _).symm
  · exact Finset.prod_congr rfl fun i _ => by convert (d i).symm

def Pro (χ : Chars Kˣ ℂ_[p]) : Prop := ∀ u : Kˣ, ‖(u : K)‖ = 1 → ‖(χ u : ℂ_[p]) - 1‖ < 1

def Kills {M : Type} [One M] (f : Kˣ → M) : Prop := ∀ (a : Kˣ) (k : ℕ), ¬ p ∣ k → a ^ k = 1 → f a = 1

theorem norm_root {a : Kˣ} {k : ℕ} (n : ¬ p ∣ k) (e : a ^ k = 1) : ‖(a : K)‖ = 1 :=
  (pow_eq_one_iff_of_nonneg (n := k) (norm_nonneg _) (by rintro rfl; simp at n)).1 (by rw [← norm_pow, ← Units.val_pow_eq_pow_val, e]; simp)

theorem Pro.kills (h : Pro χ) : Kills χ := fun a k n e => by
  have l := h a (norm_root n e)
  have := Pow.pow_sub_linear l.le k
  rw [← Units.val_pow_eq_pow_val, ← map_pow, e, map_one, Units.val_one, sub_self, zero_sub, norm_neg, Pow.norm_nsmul p,
    Padic.norm_natCast_eq_one_iff.2 (hp.out.coprime_iff_not_dvd.2 n)] at this
  exact Units.ext (sub_eq_zero.1 (norm_le_zero_iff.1 (show ‖(χ a : ℂ_[p]) - 1‖ ≤ 0 by nlinarith)))

theorem Kills.ext {M : Type} [Monoid M] {f g : Kˣ →* M} (hf : Kills f) (hg : Kills g) (e : ∀ u : Kˣ, ‖(u : K) - 1‖ < 1 → f u = g u)
    (u : Kˣ) (h : ‖(u : K)‖ = 1) : f u = g u := by
  obtain ⟨m, c, v, k⟩ := Vec.CoefficientExtension₂.teich p h
  rw [hp.out.coprime_iff_not_dvd] at c
  rw [← div_mul_cancel u v, map_mul, map_mul, hf _ m c k, hg _ m c k, e v v.2]

theorem pro_comp (δ : Chars G ℂ_[p]) (π : Kˣ →ₜ* G) : Pro (δ.comp π) := fun _ _ => Chars.norm_sub_one_lt (p := p) δ _

theorem Pro.mul (h : Pro χ) (k : Pro ψ) : Pro (χ * ψ) := fun u n =>
  have l := max_lt (h u n) (k u n)
  (Pow.mul_sub_one_le l.le (le_max_left _ _) (le_max_right _ _)).trans_lt l

theorem Pro.lifts (h : Pro χ) {S : Vec.Site K E} {s : G →ₜ* Kˣ} (e : ∀ u : Kˣ, ‖(u : K) - 1‖ < 1 → s (S.π u) = u) : S.Lifts (χ.comp s) χ :=
  fun u n => congrArg Units.val (Kills.ext (f := ((χ.comp s).comp S.π).toMonoidHom) (g := χ.toMonoidHom) (pro_comp _ _).kills h.kills
    (fun v l => congrArg χ (e v l)) u n)

theorem algHom_const (k : ℕ) (u : Kˣ) : (algHom (fun _ : Emb p K => (k : ℤ)) u : ℂ_[p]) = algebraMap ℚ_[p] _ (Algebra.norm ℚ_[p] (u : K)) ^ k := by
  rw [algHom_apply, IsScalarTower.algebraMap_apply ℚ_[p] (PadicAlgCl p), Algebra.norm_eq_prod_embeddings, map_prod, ← Finset.prod_pow]
  simp only [zpow_natCast]; rfl

theorem fixes_iff {ζ : PadicAlgCl p} (h : IsPrimitiveRoot ζ p) (g : PadicAbsoluteGaloisGroup₂ p) :
    g ζ = ζ ↔ PadicInt.toZModPow 1 (cyclotomicCharacter (PadicAlgCl p) p g.toRingEquiv).1 = 1 := by
  have : Fact (1 < p ^ 1) := ⟨by simpa using hp.out.one_lt⟩
  rw [show g ζ = _ from cyclotomicCharacter.spec p (n := 1) g.toRingEquiv ζ (by simpa using h.1), ← (ZMod.val_injective _).eq_iff, ZMod.val_one]
  exact ⟨fun e => h.pow_inj ((ZMod.val_lt _).trans_eq (pow_one p)) hp.out.one_lt (e.trans (pow_one _).symm), fun e => by rw [e, pow_one]⟩

theorem pro_norm (mu : ∃ ζ : K, IsPrimitiveRoot ζ p) (k : ℕ) : Pro (algHom fun _ : Emb p K => (k : ℤ)) := fun u n => by
  obtain ⟨ζ, h⟩ := mu
  have a := (fixes_iff (h.map_of_injective K.val.injective) (art K u).1).1 ((art K u).2 ζ)
  have b : ‖Algebra.norm ℚ_[p] (u : K)‖ = 1 := by
    rw [← norm_algebraMap' (PadicAlgCl p), Algebra.norm_eq_prod_embeddings, norm_prod]
    exact Finset.prod_eq_one fun σ _ => (LocalCharacterWeights.norm_emb σ _).trans n
  rw [Padic.norm_eq_zpow_neg_valuation (by simp), zpow_eq_one_iff_right₀ (by positivity) (mod_cast hp.out.ne_one)] at b
  have c := cyclotomicCharacter_artinMap (K := K) u
  rw [b, zpow_zero, mul_one] at c
  rw [algHom_const, ← c]
  generalize (cyclotomicCharacter (PadicAlgCl p) p _).1 = x at a
  have l : ‖algebraMap ℚ_[p] ℂ_[p] x - 1‖ ≤ (p : ℝ)⁻¹ := by
    rw [← map_one (algebraMap ℚ_[p] ℂ_[p]), ← map_sub, norm_algebraMap']
    exact ((PadicInt.norm_le_pow_iff_mem_span_pow (x - 1) 1).2 (by rw [← PadicInt.ker_toZModPow]; simp [a])).trans (zpow_neg_one (p : ℝ)).le
  exact (Pow.pow_sub_one_le (Pow.inv_p_lt p).le l k).trans_lt (Pow.inv_p_lt p)

theorem algHom_add (k l : Emb p K → ℤ) : algHom (k + l) = algHom k * algHom l := by
  simp only [algHom, Pi.add_apply, zpow_add, Finset.prod_mul_distrib]

theorem auxCharacterMap_mul_of_isAlg (h : IsAlg χ) (k : IsAlg ψ) : sm (χ * ψ) = sm χ * sm ψ := by
  rw [sm, (h.mul k).2, algHom_add, mul_div_mul_comm]; rfl

theorem sm_algHom_eq_one (k : Emb p K → ℤ) : sm (algHom k) = 1 := by rw [sm, (isAlg_algHom k).2, div_self']

theorem sm_eq_of_isLocallyConstant (h : IsLocallyConstant χ) : sm χ = χ := by rw [sm, (isAlg_of_smooth h).2]; simp [algHom]

theorem far_mul (a : IsAlg ψ) (pro : Pro ψ) {P : Vec.Pt K → Prop} (h : ∀ᶠ x in Vec.far 𝔈 K, P x) :
    ∀ᶠ x in Vec.far 𝔈 K, P ⟨x.n, x.η, ψ * x.χ⟩ := by
  have o := a.smooth.eventually_eq 1
  rw [Units.isEmbedding_val₀.nhds_eq_comap] at o
  obtain ⟨i, -, o⟩ := ((Metric.nhds_basis_closedBall_pow (Pow.inv_p_pos p) (Pow.inv_p_lt p)).comap _).eventually_iff.1 o
  have le {a b : ℕ} := pow_le_pow_of_le_one (m := a) (n := b) (Pow.inv_p_pos p).le (Pow.inv_p_lt p).le
  refine Vec.eventually_far.2 fun j => (Vec.eventually_far.1 h (i + j)).imp fun n h x l f =>
    h _ l ⟨f.even, (a.mul f.isAlg).1, fun u m => ?_, pro.mul f.pro⟩
  dsimp only
  rw [auxCharacterMap_mul_of_isAlg a f.isAlg, Chars.mul_apply, @o u (mem_closedBall_iff_norm.2 (m.trans (le (by omega)))), map_one, one_mul]
  exact f.sm_eq u (m.trans (le (by omega)))

theorem weights_congr_units (h : ∀ u : Kˣ, ‖(u : K)‖ = 1 → χ u = ψ u) : integerWeights χ = integerWeights ψ :=
  funext fun σ => by rw [integerWeights, integerWeights, wt_congr ((LocalCharacterWeights.eventually_norm p K).mono h)]

theorem isLocal {S : Vec.Site K E} (h : S.IsUniv) : Blk.IsLocal E S.π :=
  ⟨1, fun u l => ⟨S.mem u (Pow.norm_of_sub_one l), (h.ℓ_π u (Pow.norm_of_sub_one l)).trans (one_smul _ _).symm⟩⟩

theorem norm_e_le (z z' : Roots p ℂ_[p]) (x : ℚ_[p]) : ‖(z.e (.ofAdd x) : ℂ_[p]) - 1‖ ≤ ‖(z'.e (.ofAdd x) : ℂ_[p]) - 1‖ := by
  have := NeZero.of_pos (Vec.FarTwistSite.fin_e z' x).orderOf_pos
  have r := IsPrimitiveRoot.orderOf (z'.e (.ofAdd x) : ℂ_[p])
  obtain ⟨i, -, e⟩ := r.eq_pow_of_pow_eq_one ((z.pow_eq_one_iff x _).2 ((z'.pow_eq_one_iff x _).1 r.1))
  obtain ⟨k, h⟩ := z'.exists_pow_eq_one x
  exact e ▸ Pow.pow_sub_one_le (Pow.lt_of_pow p (k := k) (by simp [h])).le le_rfl i

variable (𝔈 K)
theorem far_isFar : ∀ᶠ x in Vec.far 𝔈 K, ∃ j, Vec.IsFar 𝔈 j x := Vec.eventually_far.2 fun j => ⟨0, fun _ _ h => ⟨j, h⟩⟩

theorem far_near (c : ℕ) : ∀ᶠ x in Vec.far 𝔈 K, Blk.Near c x.χ := by
  obtain ⟨G, _, _, _, E, S, h⟩ := Vec.exists_isUniv K
  obtain ⟨s, e⟩ := h.exists_sec
  filter_upwards [h.eventually_far.1 (S.of_near ((isLocal h).near (C := ℂ_[p]) (R := ℂ_[p]) 1 c)), far_isFar 𝔈 K] with x a ⟨j, f⟩
  exact a _ (Pro.lifts f.pro e) _ fun u l => by simp [e u l]

theorem far_level : ∀ᶠ x in Vec.far 𝔈 K, p ≠ 2 → Blk.Level x.n x.χ := by
  refine eventually_imp_distrib_left.2 fun odd => Vec.eventually_far.2 fun j => ?_
  obtain ⟨G, _, _, _, E, S, h⟩ := Vec.exists_isUniv K
  obtain ⟨z₀⟩ := Roots.nonempty (p := p) (C := ℂ_[p])
  have p0 := Pow.inv_p_pos p
  have p1 := pow_lt_one₀ p0.le (Pow.inv_p_lt p) j.succ_ne_zero
  obtain ⟨k, hk⟩ := Vec.CoefficientExtension₂.exists_pow p K (pow_pos p0 (j + 1))
  obtain ⟨r, r0, r1, hr⟩ := Pow.exists_of_pow p ℂ_[p] k p1
  obtain ⟨c, hc⟩ := exists_pow_lt_of_lt_one p0 r1
  refine (eventually_atTop.1 (((isLocal h).level (R := ℂ_[p]) odd z₀ 1 (by simp [Blk.tOf]) c).at 1)).imp fun n H x l f => ?_
  obtain ⟨ne, le⟩ := H x.n l f.even ((E.θ z₀ x.n).comp S.π) (by simp)
  suffices e : ‖Blk.tOf x.χ‖ = ‖Blk.tOf ((E.θ z₀ x.n).comp S.π)‖ from
    ⟨⟨(norm_ne_zero_iff.1 (e ▸ norm_ne_zero_iff.2 le.1.unit.ne_zero)).isUnit, e ▸ le.1.lt, norm_mul _⟩, e ▸ le.2⟩
  have big : r < ‖Blk.tOf ((E.θ z₀ x.n).comp S.π)‖ := by
    obtain ⟨t0, b⟩ := ne
    generalize Blk.tOf ((E.θ z₀ x.n).comp S.π) = T at t0 b ⊢
    obtain ⟨M, b⟩ := b.exists_norm_le
    refine lt_of_pow_lt_pow_left₀ c (norm_nonneg _) (hc.trans_le (not_lt.1 fun q => ?_))
    obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt M ((one_lt_div (pow_pos (norm_pos_iff.2 t0.ne_zero) c)).2 q)
    have := b (((p : ℂ_[p]) / T ^ c) ^ m) (Submonoid.pow_mem _ (Submonoid.subset_closure (by exact .inl (mul_div_cancel₀ _ (t0.pow c).ne_zero))) m)
    rw [norm_pow, norm_div, Pow.norm_p, norm_pow] at this
    exact this.not_gt hm
  unfold Blk.tOf at big ⊢
  generalize hu : Units.mk0 ((p : K) + 1) _ = u at big ⊢
  replace hu : ‖(u : K) - 1‖ < 1 := by rw [← hu, Units.val_mk0, add_sub_cancel_right, Pow.norm_p]; exact Pow.inv_p_lt p
  obtain ⟨z, hz⟩ := Vec.CoefficientExtension₂.exists_roots 𝔈 x.η
  rw [show ‖((E.θ z₀ x.n).comp S.π u : ℂ_[p]) - 1‖ = ‖(E.θ z x.n (S.π u) : ℂ_[p]) - 1‖ from (norm_e_le _ _ _).antisymm (norm_e_le _ _ _)] at big ⊢
  have : ‖(x.χ u : ℂ_[p]) / E.θ z x.n (S.π u) - 1‖ ≤ r := hr _ <| by
    replace hu : ‖((u ^ p ^ k : Kˣ) : K) - 1‖ ≤ _ := hk _ hu
    simp only [div_pow, ← Units.val_pow_eq_pow_val, ← map_pow]
    generalize u ^ p ^ k = v at hu
    rw [E.θ_apply, hz, h.ℓ_π v (Pow.norm_of_sub_one (hu.trans_lt p1)), ← mul_div_assoc, ← f.sm_eq v hu, ← Units.val_div_eq_div_val,
      sm, Chars.div_apply, div_div_cancel]
    exact Vec.FarTwistSite.algHom_near (by positivity) p1 _ hu
  rw [div_sub_one (Units.ne_zero _), norm_div, Chars.norm_eq_one (E.θ z x.n), div_one] at this
  have q := this.trans_lt big
  rw [← max_eq_right q.le, ← IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm q.ne, sub_add_sub_cancel]

end ArtinSoluble.L.Multivectors.BalancedPairs
