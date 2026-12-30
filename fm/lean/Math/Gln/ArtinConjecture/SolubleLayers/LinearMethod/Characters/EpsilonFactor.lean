import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Characters.Wedge.Density
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Characters.Wedge.IwasawaUnit
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Characters.LocalModelCover
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.LocalModel.Existence
noncomputable section
namespace ArtinSoluble.L.CharacterCase
open C Filter CocycleWedge
open PadicHodge (Qp)
variable {p : ℕ} [Fact p.Prime] {K : PField p} [FiniteDimensional ℚ_[p] K] {𝒢 : Type} [CommGroup 𝒢] [TopologicalSpace 𝒢] [IsFiniteZpModule p 𝒢]
  (A : Rec.Ab K 𝒢) {a : ℕ} {s : Bool → Fin a → PadicAbsoluteGaloisGroup₂ p} {d : (Option (Fin a ⊕ Fin a) → K.fixingSubgroup) → Iwasawa ℤ_[p] 𝒢}

namespace CocycleWedge
section
variable {χ : Rec.Char p 𝒢} {z : P.Roots p} {u v : Fin a → PadicAbsoluteGaloisGroup₂ p} {k k' : Rec.Emb p K → ℤ} {e e' : Fin a → PadicAbsoluteGaloisGroup₂ p → ℂ_[p]}

variable (z u) in
theorem exists_exps (w : Rec.HasIntegerWeights (χ.on A.art) k) (h : ∀ i, 1 ≤ k (Rec.emb K (u i))) : ∃ e, A.IsExps z χ k u e := by
  choose e ex using fun i => A.exists_isExp z w (h i); exact ⟨e, w, ex⟩

theorem isCharacterCocycle_of_isExps (E : A.IsExps z χ k u e) (i) : IsCharacterCocycle A χ fun g => e i g := isCocycle_iff.1 (E.exp i).isCocycle

theorem reg [Nonempty (Fin a)] (E : A.IsExps z χ k u e) (E' : A.IsExps z (A.eps / χ) k' v e') : A.Reg χ :=
  ⟨E.char_ne_one, (div_ne_one.1 E'.char_ne_one).symm⟩

theorem forms [Nonempty (Fin a)] {μ} (m : IsMu A χ μ) (E : A.IsExps z (A.eps / χ) k v e) : ∃ c, IsForms A χ μ z v c := by
  obtain ⟨y, hy⟩ := exists_ne A E.char_ne_one
  rw [Rec.IwasawaFamilies.toC_one] at hy
  exact (exists_forms m E hy).imp fun _ => And.left

theorem exists_wt (hs : IsList K s) (t) : ∃ k : Rec.Emb p K → ℤ, (∀ i, k (Rec.emb K (s t i)) = 1) ∧ ∀ i, k (Rec.emb K (s (!t) i)) = 0 :=
  ((list_bij hs t).1.surjective_comp_right (Sum.elim 1 0)).imp fun _ h => Sum.forall.1 (congrFun h)

theorem le_norm (hd : IsDet₀ A d) (rk : Module.finrank ℚ_[p] K = 2 * a) (E : A.IsExps z χ k u e) (E' : A.IsExps z (A.eps / χ) k' v e')
    (ind : ∃ g : _ → GaloisCommutatorSubgroup K, dt e g ≠ 0) (Θ : (PadicAbsoluteGaloisGroup₂ p → ℂ_[p]) [⋀^Fin a]→ₗ[ℂ_[p]] ((Fin a → Rec.comm K) → ℂ_[p]))
    (cg : ∀ h h', (∀ i, ∀ g ∈ Rec.comm K, h i g = h' i g) → Θ h = Θ h')
    (int : ∀ h : Fin a → _, (∀ i, A.IsFamCocycle (h i)) → ∀ g, ‖Θ (h · χ) g‖ ≤ 1) {δ κ κ' : ℂ_[p]}
    (val : ∀ g, Θ e g = κ' * (Matrix.of fun i j => e' i (g j)).det)
    (H : ∀ μ c, IsForms A χ μ z v c → ∀ h x, (∀ j, IsCharacterCocycle A χ (h j)) → IsWedge₀ A d χ e h x → δ * pl c h = κ * x) (one : ‖κ‖ * ‖κ'‖ = 1) (x y) :
    ‖(χ.toC x - 1) * (χ.toC y - A.eps.toC y)‖ ^ (3 * a + 1) ≤ ‖δ‖ := by
  by_cases h0 : (χ.toC x - 1) * (χ.toC y - A.eps.toC y) = 0
  · simp [h0]
  have := pos_of_rank rk
  obtain ⟨x, rfl⟩ := A.gal_surj x
  obtain ⟨y, rfl⟩ := A.gal_surj y
  have ny : ‖cb A (A.eps / χ) y‖ = ‖χ.toC (A.gal y) - A.eps.toC (A.gal y)‖ := by
    rw [← mul_one ‖_‖, ← χ.norm_toC (A.gal y), ← norm_mul, norm_sub_rev]
    simp only [Pi.sub_apply, Pi.one_apply, sub_one_mul, ← Rec.IwasawaFamilies.toC_mul, div_mul_cancel]
  obtain ⟨n, q, F, hF, sum⟩ := exists_comm A x (A.gal y)
  obtain ⟨m, J, binet⟩ := Rec.exists_minors ℂ_[p] (Fin a) (Fin n)
  obtain ⟨g, g0, max⟩ : ∃ g : _ → GaloisCommutatorSubgroup K, 0 < ‖dt e g‖ ∧ ∀ t, ‖1 * dt e fun j => q (J t j)‖ ≤ ‖dt e g‖ := by
    obtain ⟨g, hg⟩ := ind
    obtain ⟨o, h⟩ := Finite.exists_max fun o : Option (Fin m) => ‖dt e (o.elim g fun t j => q (J t j))‖
    exact ⟨_, (norm_pos_iff.2 hg).trans_le (h none), fun t => by rw [one_mul]; exact h (some t)⟩
  have bd {n} {w : ℂ_[p]} {u b : Fin n → ℂ_[p]} (hu : ∀ l, ‖w * u l‖ ≤ ‖dt e g‖) (hb : ∀ l, ‖b l‖ ≤ 1) : ‖w * ∑ l, u l * b l‖ ≤ ‖dt e g‖ := by
    rw [Finset.mul_sum]
    exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg g0.le fun l _ => by rw [← mul_assoc, mul_comm]; exact Rec.IwasawaFamilies.norm_mul_le_of (hb l) (hu l)
  obtain ⟨w, hw⟩ : ∃ w, w = (cb A χ x * (χ.toC (A.gal y) - A.eps.toC (A.gal y))) ^ a * κ' := ⟨_, rfl⟩
  have s1 (g' : _ → GaloisCommutatorSubgroup K) : ‖w * dt e' g'‖ ≤ ‖dt e g‖ := by
    have := congrFun (binet Θ (F · χ) fun i t => e i (q t).1.1) fun j => ⟨_, comm_iff.2 ⟨g' j, rfl⟩⟩
    rw [alt_smul cg fun i => sum χ _ (E.exp i).isCocycle] at this
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Fin.prod_const, val] at this
    rw [hw, mul_assoc, dt, ← this, ← one_mul (Finset.sum _ _)]
    exact bd max fun t => int _ (fun j => hF (J t j)) _
  obtain ⟨μ, mu⟩ := exists_mu A χ
  obtain ⟨c, Fc, pair⟩ := exists_forms mu E' (y := y) (by rw [← norm_ne_zero_iff, ny, norm_ne_zero_iff]; exact right_ne_zero_of_mul h0)
  obtain ⟨N, xs, h, -, exp⟩ := exists_expand hd rk (A.gal y)
  have s3 : ‖w * cb A (A.eps / χ) y ^ a * ((χ.toC (A.gal y) - A.eps.toC (A.gal y)) ^ a * contr d χ x g c)‖ ≤ ‖dt e g‖ := by
    rw [contr, ← exp χ (reg A E E').2]
    refine bd (fun l => ?_) fun _ => norm_atC_le_one _ _
    obtain ⟨n, g, b, eq, le⟩ := pair fun j g => atC χ (h l j g)
    rw [mul_assoc, eq]; exact bd (fun _ => s1 _) (le fun _ _ => norm_atC_le_one _ _)
  have := norm_mul_le_of_le (le_refl ‖δ‖) (Rec.IwasawaFamilies.norm_mul_le_of (a := cb A χ x ^ (2 * a))
    ((norm_pow _ _).trans_le (pow_le_one₀ (norm_nonneg _) (χ.norm_sub_one _).le))
    (Rec.IwasawaFamilies.norm_mul_le_of (Rec.Ser.sub_le' (χ.norm_toC (A.gal y)).le (A.eps.norm_toC (A.gal y)).le) s3))
  rw [mul_left_comm δ, mul_left_comm δ, mul_left_comm δ, mul_left_comm δ,
    (contr_iff hd rk (reg A E E').2 (left_ne_zero_of_mul h0) (isCharacterCocycle_of_isExps A E) (Fc.kills E · none) δ κ).2 (H μ c Fc) g] at this
  refine le_of_mul_le_mul_right (le_of_eq_of_le ?_ this) g0
  rw [← one_mul ‖dt e g‖, ← one]
  simp only [hw, norm_mul, norm_pow, ny]
  simp only [Pi.sub_apply, Pi.one_apply]; ring

inductive Ratio (d : (Option (Fin a ⊕ Fin a) → K.fixingSubgroup) → Iwasawa ℤ_[p] 𝒢) (z : P.Roots p) (U : Rec.Unif p K) (C : ℂ_[p])
    (u v : Fin a → PadicAbsoluteGaloisGroup₂ p) (χ : Rec.Char p 𝒢) : ℂ_[p] → ℂ_[p] → Prop
  | mk {k e e' μ c} {h : Fin a → _} {x} : A.IsExps z χ k u e → A.IsExps z (A.eps / χ) (1 - k) v e' → (∃ y ≠ 0, Rec.smooth (χ.on A.art) k y ≠ 1) →
    IsForms A χ μ z v c → (∀ j : Fin a, IsCharacterCocycle A χ (h j)) → IsWedge₀ A d χ e h x →
    Ratio d z U C u v χ (pl c h) ((-1) ^ (∑ i, k (Rec.emb K (v i))) * C * Rec.gammaStar z U (χ.on A.art) k * x)
end

theorem exists_op (hp : 7 ≤ p) (hs : IsList K s) (z : P.Roots p) (U : Rec.Unif p K) (t : Bool) : ∃ C : ℂ_[p], ‖C‖ * Rec.rootDisc p K = 1 ∧
    ∀ x y, ∃ (n : ℕ) (E : Fin n → Fin a → _) (θ : Fin n → (Fin a → GaloisCommutatorSubgroup K) → _), (∀ l j, IsUniversalCharCocycle A (E l j)) ∧ (∀ l g, θ l g ∈ Rec.iwasawaFunctionRing₂ 𝒢 (Rec.CompletedUnramifiedIntegers p K)) ∧
      ∀ {χ k e e' μ c}, A.IsExps z χ k (s t) e → A.IsExps z (A.eps / χ) (1 - k) (s (!t)) e' → (∃ y ≠ 0, Rec.smooth (χ.on A.art) k y ≠ 1) →
        IsForms A χ μ z (s (!t)) c → (χ.toC x - 1) * (χ.toC y - A.eps.toC y) ≠ 0 → ∀ g, ∑ l, pl c (fun j g => atC χ (E l j g)) * θ l g χ =
          ((χ.toC x - 1) * (χ.toC y - A.eps.toC y)) ^ a * ((-1) ^ (∑ i, k (Rec.emb K (s (!t) i))) * C * Rec.gammaStar z U (χ.on A.art) k) * dt e g := by
  have pos := Fin.pos_iff_nonempty.2 (pos_of_rank (list_rank hs))
  obtain ⟨Θ, cg, int, C, hC, val⟩ := A.exists_isDualMap z U pos pos (list_bij hs t)
  obtain ⟨𝔈, -⟩ := Loc.exists_curve A.odd z
  have := hs.quad
  obtain ⟨G⟩ := nonempty_cover (Loc.nonempty_model 𝔈 K).some hp hs
  obtain ⟨r, b, ind, ty⟩ := G.ind
  refine ⟨C, hC, fun x y => ?_⟩
  obtain ⟨n, E, E', u, hE, hE', hu, star⟩ := Zeta.Flip.Leg.Lin.exists_star ⟨K, 𝒢, A, U, a, G.G, s t, G.v t, G.base t, 2, r, b, _, ind, ty t⟩ z x y
  dsimp only [Zeta.Flip.Leg.Lin.den] at E E' hE' hu star
  obtain ⟨m, J, binet⟩ := Rec.exists_minors ℂ_[p] (Fin a) (Fin n)
  choose v vW vu using hu
  let up (g : Fin a → GaloisCommutatorSubgroup K) (j) : Rec.comm K := ⟨_, comm_iff.2 ⟨g j, rfl⟩⟩
  choose θ mem hθ using fun l g => int _ (fun j => hE' (J l j)) (up g)
  have coc (l) : IsUniversalCharCocycle A fun g => E l g := (isCoc_iff A).2 ⟨(hE l).mul, isCont_self_iff.2 fun j => by
    have := (hE l).cont j
    simp only [IsLocallyConstant.iff_eventually_eq, Ideal.Quotient.eq] at this
    rwa [IsLocalRing.jacobson_eq_maximalIdeal _ bot_ne_top] at this⟩
  refine ⟨m, _, fun l g χ => (∏ i, v (s (!t) i)) * θ l g χ, fun l j => coc (J l j),
    fun l g => mul_mem (Rec.iwasawaFunctionRing₂.const_mem (prod_mem fun i _ => vW _)) (mem l g), fun {χ k e e' μ c} ex ex' ram F ne g => ?_⟩
  have := pos_of_rank (list_rank hs)
  have H := congrFun (binet (Θ χ) (E' · (A.eps / χ)) fun i l => expStar z μ (s (!t) i) (at₀ χ ∘ E l)) (up g)
  rw [alt_smul (cg χ) fun i => star χ μ _ F.mu (at_of χ) (fun e => ne (by simp [Rec.Char.toC, e])) (fun e => ne (by simp [Rec.Char.toC, e])) _ ex'.wts _ _ (ex'.exp i),
    Finset.prod_mul_distrib] at H
  have eq (i l) : expStar z μ (s (!t) i) (at₀ χ ∘ E l) = Gal.val (c i) fun g => atC χ (E l g) := (F.val i (at₀ χ ∘ E l) (zc_atC_of_isCocycle (coc l))).symm
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Fin.prod_const, val χ k e e' ex ex' ram, hθ _ _ χ (reg A ex ex'), eq] at H
  simp only [mul_left_comm (pl _ _), ← Finset.mul_sum]
  rw [H, mul_assoc (Finset.prod _ _), ← mul_assoc (Finset.prod _ _), ← Finset.prod_mul_distrib, Finset.prod_eq_one fun _ _ => vu _, one_mul, ← mul_assoc]

set_option maxHeartbeats 500000 in
theorem exists_chart (hp : 7 ≤ p) (hs : IsList K s) (hd : IsDet₀ A d) (z : P.Roots p) (U : Rec.Unif p K) (t : Bool) :
    ∃ C : ℂ_[p], ‖C‖ * Rec.rootDisc p K = 1 ∧ ∀ x y, ∃ f ∈ Rec.iwasawaFunctionRing₂ 𝒢 (Rec.CompletedUnramifiedIntegers p K), ∀ χ u v, Ratio A d z U C (s t) (s (!t)) χ u v →
      f χ * u = ((χ.toC x - 1) * (χ.toC y - A.eps.toC y)) ^ (3 * a + 2) * v := by
  have rk := list_rank hs
  have := pos_of_rank rk
  have inj (t) : Function.Injective (Rec.emb K ∘ s t) := (list_bij hs t).1.comp Sum.inl_injective
  obtain ⟨C, hC, op⟩ := exists_op A hp hs z U t
  refine ⟨C, hC, A.gal_surj.forall.2 fun x y => ?_⟩
  obtain ⟨n, E, θ, hE, hθ, op⟩ := op (A.gal x) y
  have mx : (cb A · x) ∈ Rec.iwasawaFunctionRing₂ 𝒢 (Rec.CompletedUnramifiedIntegers p K) := sub_mem (Rec.iwasawaFunctionRing₂.toC_mem_iwasawa (A.gal x)) (one_mem _)
  have my : (fun χ : Rec.Char p 𝒢 => χ.toC y - A.eps.toC y) ∈ Rec.iwasawaFunctionRing₂ 𝒢 (Rec.CompletedUnramifiedIntegers p K) := sub_mem (Rec.iwasawaFunctionRing₂.toC_mem_iwasawa y) (Rec.iwasawaFunctionRing₂.const_mem (A.eps_mem y))
  have nε {χ} (h : cb A χ x * (χ.toC y - A.eps.toC y) ≠ 0) : χ ≠ A.eps := by rintro rfl; simp at h
  obtain ⟨up, upv, up1⟩ : ∃ up : (Fin a → GaloisCommutatorSubgroup K →₀ ℂ_[p]) → Fin a → K.fixingSubgroup →₀ ℂ_[p],
      (∀ c i h, Gal.val (up c i) h = Gal.val (c i) fun g => h g.1) ∧ ∀ g : Fin a → GaloisCommutatorSubgroup K, (up fun i => .single (g i) 1) = fun i => .single (g i).1 1 :=
    ⟨fun c i => (c i).mapDomain Subtype.val, fun _ _ _ => Finsupp.linearCombination_mapDomain .., by simp⟩
  have upl (c h) : pl (up c) h = pl c fun j g => h j g.1 := by simp only [pl, upv]
  have up0 (χ c i) : Gal.val (up c i) (cb A χ) = 0 := by simp only [upv, cb_commutator_eq_zero]; simp [Finsupp.linearCombination_apply]
  have cross (χ) (ne : cb A χ x * (χ.toC y - A.eps.toC y) ≠ 0) (c g g') :
      (∑ l, pl (up c) (fun j g => atC χ (E l j g)) * θ l g χ) * contr d χ x g' (up c) =
        (∑ l, pl (up c) (fun j g => atC χ (E l j g)) * θ l g' χ) * contr d χ x g (up c) := by
    obtain ⟨k, k1, k0⟩ := exists_wt hs t
    obtain ⟨η, hη⟩ := exists_coset A k
    obtain ⟨S, S1, S2, S3⟩ := dense A hp hs z t η (by simpa using (hη 1 .one).1) fun i => (k1 i).ge
    obtain ⟨N, xs, h, hh, exp⟩ := exists_expand hd rk y
    have mem {n} {E : Fin n → Fin a → _} {θ : Fin n → _} (hE : ∀ l j, IsUniversalCharCocycle A (E l j)) (hθ : ∀ l, θ l ∈ Rec.iwasawaFunctionRing₂ 𝒢 (Rec.CompletedUnramifiedIntegers p K)) :
        (fun v => ∑ l, pl (up v.2) (fun j g => atC v.1 (E l j g)) * θ l v.1) ∈ S := by
      simp only [upl, ← Finset.sum_fn]; exact sum_mem fun l _ => mul_mem (S2 _ (hE l)) (S1 _ (hθ l))
    have m (g g' : Fin a → GaloisCommutatorSubgroup K) := mul_mem (mem hE (hθ · g)) (mem hh fun l => (atC_mem K (d (cat (Option.elim' x fun j => (g' j).1) (xs l)))).1)
    have D := S3 _ (mul_mem (S1 _ (mul_mem mx my)) (sub_mem (m g g') (m g' g)))
    simp only [Pi.mul_apply, mul_eq_zero (a := _ * _), or_iff_not_imp_left] at D
    replace D := D (fun φ fin e c ex kill ne => ?_) χ c ne
    · simp only [Pi.sub_apply, Pi.mul_apply, exp χ (nε ne)] at D
      exact mul_left_cancel₀ (pow_ne_zero a (right_ne_zero_of_mul ne)) (by linear_combination D)
    obtain ⟨w, f, f'⟩ := hη φ fin
    generalize η * φ = χ at ex ne w f f' ⊢
    obtain ⟨e', ex'⟩ := exists_exps A z (s (!t)) (hasWts_eps_div₂ w) fun i => by simp [k0]
    obtain ⟨μ, mu⟩ := exists_mu A χ
    obtain ⟨b, F⟩ := forms A mu ex'
    obtain ⟨V⟩ := exists_vol hd rk (nε ne)
    have ze := zc_option_elim (isCharacterCocycle_of_isExps A ex)
    have prop {c : Fin a → _} (hc : ∀ i j, Gal.val (c i) (Option.elim' (cb A χ) (fun j g => e j g.1) j) = 0) :
        ∃ r, ∀ h w, (∀ j, IsCharacterCocycle A χ (h j)) → IsWedge₀ A d χ e h w → pl c h = r * w := by
      obtain ⟨g, hg⟩ := exps_indep ex (inj _) f
      refine ⟨(cb A χ x * dt e g)⁻¹ * contr d χ x g c, fun h w zh hw => ?_⟩
      rw [mul_assoc, contr, ← V.of_kills ze hc zh hw, mn_elim_eq_mul_det _ _ _ fun _ => cb_commutator_eq_zero _, inv_mul_cancel_left₀ (mul_ne_zero (left_ne_zero_of_mul ne) hg)]
    obtain ⟨r, hr⟩ := prop (c := up c) (by rintro i (_ | j); exacts [up0 χ c i, (upv _ _ _).trans (kill i j)])
    obtain ⟨q, hq⟩ := prop (F.kills ex)
    have q0 : q ≠ 0 := by
      obtain ⟨h, zh, ne⟩ := F.indep (inj _) f'
      obtain ⟨w, hw, -⟩ := V.existsUnique ze zh
      exact left_ne_zero_of_mul (hq h w zh hw ▸ ne)
    have e1 (l) : pl (up c) (fun j g => atC χ (E l j g)) = r / q * pl b fun j g => atC χ (E l j g) := by
      have zh (j) := zc_atC_of_isCocycle (χ := χ) (hE l j)
      obtain ⟨w, hw, -⟩ := V.existsUnique ze zh
      rw [hr _ w zh hw, hq _ w zh hw, ← mul_assoc, div_mul_cancel₀ _ q0]
    have e2 := (contr_iff hd rk (nε ne) (left_ne_zero_of_mul ne) (isCharacterCocycle_of_isExps A ex) (up0 χ c) 1 r).2
    simp only [one_mul, contr] at e2
    simp only [Pi.sub_apply, Pi.mul_apply, exp χ (nε ne), e2 hr, e1, mul_assoc (r / q), ← Finset.mul_sum, op ex ex' f.1 F ne]
    ring
  obtain ⟨f, hf, H⟩ := den_mem hd rk x y (fun χ t => cb A χ x * (χ.toC y - A.eps.toC y) ≠ 0 ∧
      ∀ c g, ∑ l, pl (up c) (fun j g => atC χ (E l j g)) * θ l g χ = t * contr d χ x g (up c)) (fun χ _ h => ⟨nε h.1, left_ne_zero_of_mul h.1⟩) fun u => by
    refine ⟨_, sum_mem (t := .univ) fun l _ => mul_mem (atC_mem K (mn (E l) fun i => (u (.inr i)).1)).1 (hθ l fun i => u (.inl i)), fun χ t h => ?_⟩
    have := h.2 (fun i => .single (u (.inr i)) 1) fun i => u (.inl i)
    rw [up1, contr, app_cat] at this
    refine Eq.trans ?_ (this.trans (congrArg (fun g => t * atC χ (d g)) (by funext i; obtain _ | _ | _ := i <;> rfl)))
    simp only [Finset.sum_apply, Pi.mul_apply, mn, RingHom.map_det, pl, Gal.val, Finsupp.linearCombination_single, one_smul]; rfl
  refine ⟨_, mul_mem (mul_mem mx my) (mul_mem (mul_mem mx (pow_mem my (2 * a))) hf), ?_⟩
  rintro χ _ _ @⟨k, e, e', μ, b, h, w, ex, ex', ram, F, zh, hw⟩
  simp only [Pi.mul_apply, Pi.pow_apply]
  rw [show χ.toC (A.gal x) - 1 = cb A χ x from rfl]
  by_cases ne : cb A χ x * (χ.toC y - A.eps.toC y) = 0
  · rw [ne]; simp
  have x0 := left_ne_zero_of_mul ne
  obtain ⟨V⟩ := exists_vol hd rk (nε ne)
  have iff (c) := contr_iff hd rk (nε ne) x0 (isCharacterCocycle_of_isExps A ex) (up0 χ c)
  obtain ⟨r, hr⟩ : ∃ r, ∀ c g, ∑ l, pl (up c) (fun j g => atC χ (E l j g)) * θ l g χ = r * contr d χ x g (up c) := by
    choose q _ hq using V.exists_contr
    have cr := cross χ ne
    simp only [contr, hq, upl] at cr iff ⊢
    refine exists_sum_pl_eq_scalar_mul _ _ _ cr fun c h0 l => ?_
    have zh (j) := zc_atC_of_isCocycle (χ := χ) (hE l j)
    obtain ⟨w, hw, -⟩ := V.existsUnique (zc_option_elim (isCharacterCocycle_of_isExps A ex)) zh
    simpa only [one_mul, zero_mul] using (iff c 1 0).1 (by simpa only [one_mul, zero_mul] using h0) _ w zh hw
  obtain ⟨c, hc⟩ : ∃ c, ∀ h : Fin a → _, (∀ j, IsCharacterCocycle A χ (h j)) → pl (up c) h = pl b h := by
    refine ⟨fun i => (cb A χ x)⁻¹ • (b i).mapDomain (commutatorOf x), fun h zh => congrArg Matrix.det (Matrix.ext fun i j => (upv _ i (h j)).trans ?_)⟩
    rw [Gal.val, map_smul, inv_smul_eq_iff₀ x0]
    exact ((zh j).val_mapDomain_com x (b i)).trans (by rw [show Gal.val (b i) (cb A χ) = 0 from F.kills ex i none, zero_mul, sub_zero]; rfl)
  have op := op ex ex' ram F ne
  generalize (-1) ^ (∑ i, k (Rec.emb K (s (!t) i))) * C * Rec.gammaStar z U (χ.on A.art) k = κ at op ⊢
  have := (iff c (cb A χ x * r) ((cb A χ x * (χ.toC y - A.eps.toC y)) ^ a * κ)).1 (fun g => by
    rw [mul_assoc, ← hr]; simp only [fun l => hc _ fun j => zc_atC_of_isCocycle (hE l j), op]; exact mul_left_comm _ _ _) h w zh hw
  rw [H χ r ⟨ne, hr⟩, ← hc h zh]
  generalize cb A χ x = X, χ.toC y - A.eps.toC y = Y at this ⊢
  linear_combination (X * Y) ^ (2 * a + 2) * this
end CocycleWedge

theorem exists_epsilon (hp : 7 ≤ p) (hs : IsList K s) (hd : IsDet₀ A d) (z : P.Roots p) (U : Rec.Unif p K) (t : Bool) :
    ∃ C : ℂ_[p], ‖C‖ * Rec.rootDisc p K = 1 ∧ ∃ δ : Iwasawa (Rec.CompletedUnramifiedIntegers p K) 𝒢, IsUnit δ ∧
      ∀ (χ : Rec.Char p 𝒢) (μ : PadicAbsoluteGaloisGroup₂ p → (Qp p)ˣ) k (e : Fin a → PadicAbsoluteGaloisGroup₂ p → ℂ_[p]) (h : Fin a → PadicAbsoluteGaloisGroup₂ p → Qp p) x,
        (∀ g : K.fixingSubgroup, μ g = χ (A.gal g)) → Rec.HasIntegerWeights (χ.on A.art) k → (∀ i, k (Rec.emb K (s (!t) i)) ≤ 0) →
        (∃ y ≠ 0, Rec.smooth (χ.on A.art) k y ≠ 1) → (∀ i, Rec.IsExp K z (A.toGal χ) (s t i) (k (Rec.emb K (s t i))) (e i)) →
        (∀ i, h i ∈ P.Z1 K.fixingSubgroup (P.ofChar μ)) → IsWedge₀ A d χ e (fun i g => (h i g : ℂ_[p])) x →
        χ.val δ * (Matrix.of fun i j => expStar z μ (s (!t) i) (h j)).det =
          (-1) ^ (∑ i, k (Rec.emb K (s (!t) i))) * C * Rec.gammaStar z U (χ.on A.art) k * x := by
  classical
  have rk := list_rank hs
  have ne := pos_of_rank rk
  have pos := Fin.pos_iff_nonempty.2 ne
  have inj (t) : Function.Injective (Rec.emb K ∘ s t) := (list_bij hs t).1.comp Sum.inl_injective
  obtain ⟨C, hC, chart⟩ := exists_chart A hp hs hd z U t
  obtain ⟨k, k1, k0⟩ := exists_wt hs t
  have exps {χ : Rec.Char p 𝒢} {n : ℕ} (hn : 0 < n) (w : Rec.HasIntegerWeights (χ.on A.art) fun τ => k τ * n) :=
    And.intro (exists_exps A z (s t) w fun i => by rw [k1]; omega) (exists_exps A z (s (!t)) (hasWts_eps_div₂ w) fun i => by simp [k0])
  obtain ⟨η, hη⟩ := exists_coset A fun τ => k τ * (1 : ℕ)
  obtain ⟨δ, hδ, H⟩ := exists_ratio A (CocycleWedge.Ratio A d z U C (s t) (s (!t))) η (fun θ h => by
    obtain ⟨w, f, f'⟩ := hη θ h
    obtain ⟨⟨e, E⟩, e', E'⟩ := exps one_pos w
    obtain ⟨μ, m⟩ := exists_mu A (η * θ)
    obtain ⟨c, F⟩ := forms A m E'
    obtain ⟨h, zh, ne⟩ := F.indep (inj _) f'
    obtain ⟨x, hx, -⟩ := (exists_vol hd rk (reg A E E').2).some.existsUnique (zc_option_elim (isCharacterCocycle_of_isExps A E)) zh
    exact ⟨_, _, ne, .mk E E' f.1 F zh hx⟩) _ chart
  obtain ⟨n, hn, η, hη⟩ := exists_crys A k
  obtain ⟨Θ, cg, int, C', hC', val⟩ := A.exists_isDualMap z U pos pos (list_bij hs (!t))
  rw [Bool.not_not] at val
  obtain ⟨χ, one⟩ := CocycleWedge.norm_eq_one A z U hδ hη (fun e => by simpa [k1, hn.ne'] using congrFun e (Rec.emb K (s t ne.some)))
    (fun e => by simpa [k0] using congrFun e (Rec.emb K (s (!t) ne.some))) (3 * a + 1) fun χ w f γ x y => by
      obtain ⟨⟨e, E⟩, e', E'⟩ := exps hn w
      have r := reg A E E'
      refine le_norm A hd rk E E' (exps_indep E (inj _) f.1) (Θ (A.eps / χ)) (cg _) (fun h c g => ?_)
        (val _ _ e' e E' (by rwa [div_div_cancel, sub_sub_cancel]) f.2.1) (fun μ c F h x zh hx => H χ _ _ r (.mk E E' f.1.1 F zh hx)) ?_ x y
      · obtain ⟨f, hf, e⟩ := int h c g
        have := Rec.iwasawaFunctionRing₂.norm_le hf (A.eps / χ)
        rwa [← e _ ⟨div_ne_one.2 r.2.symm, mt div_eq_self.1 r.1⟩, div_div_cancel] at this
      · simp only [norm_mul, norm_zpow, norm_neg, norm_one, one_zpow, one_mul] at γ ⊢
        rw [mul_mul_mul_comm, γ, sq, mul_mul_mul_comm, hC, hC', one_mul]
  obtain ⟨_, ⟨v, rfl⟩, inv⟩ := Rec.iwasawaFunctionRing₂.exists_inv hδ one
  obtain ⟨δ, rfl⟩ := hδ
  refine ⟨C, hC, δ, .of_mul_eq_one v (sub_eq_zero.1 (Rec.Char.val_injective fun χ => ?_)), fun χ μ k e h x (m : IsMu A χ μ) w neg ram ex zh hx => ?_⟩
  · rw [map_sub, map_mul, map_one, sub_eq_zero]; exact congrFun inv χ
  obtain ⟨e', E'⟩ := exists_exps A z (s (!t)) (hasWts_eps_div₂ w) fun i => by simpa using neg i
  obtain ⟨c, F⟩ := forms A m E'
  simp only [m.z1_iff] at zh
  simp only [← fun i j => F.val i _ (zh j)]
  exact H χ _ _ (reg A ⟨w, ex⟩ E') (.mk ⟨w, ex⟩ E' ram F zh hx)

end ArtinSoluble.L.CharacterCase
