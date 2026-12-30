import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Slice.EulerFactors
import Gln.ArtinConjecture.SolubleLayers.TwistPolynomials.GroundField.BilinearDensity
import Gln.ArtinConjecture.SolubleLayers.TwistPolynomials.SettingExistence.Generators
noncomputable section
namespace ArtinSoluble.L.SliceTheory.SliceAmpleness
open Matrix MatRep Function R.Setting.PointWeights
open G (Distinct New Spec SkewPair rk)
open G.Base (InducedSubgroupH bdd_union bdd_range xi_eq_one_of_mem eps_eq_one_of_mem conj_mem_of_mem)
set_option linter.unusedSectionVars false
variable {p : ℕ} [Fact p.Prime] {D : Setting p} {X : R.Slice D.toR} {M : Meas X} {κ O O' ι σ : Type} [Field κ] [Infinite κ] [CharP κ p]
  [CommRing O] [CommRing O'] {v : Marked p} {w : ι → Marked p} {z : σ → Marked p} {c : ι → ι} {b : Bool} {F T : Set (Place p)}

variable (D) in
@[simps] def cj (v : Marked p) : Marked p := ⟨D.c • v.w, D.c * v.τ⁻¹ * D.c⁻¹, D.c * v.φ * D.c⁻¹⟩

@[simp] theorem pairs_inl (s) : pairs D z (.inl s) = z s := rfl
@[simp] theorem pairs_inr (s) : pairs D z (.inr s) = cj D (z s) := rfl

variable (D w c) in
structure Norm : Prop where
  distinct : Distinct D.K fun i => (w i).w
  invol : Involutive c
  norm : ∀ i, ∃ n ∈ D.N, n • cj D (w i) = w (c i)

theorem Norm.sum' {c'} (h : Norm D w c) (h' : Norm D z c') (n : ∀ i a, (z a).w ∉ (w i).w.prime D.K) : Norm D (Sum.elim w z) (Sum.map c c') := by
  refine ⟨?_, by rintro (i | i) <;> simp [h.invol _, h'.invol _], Sum.rec h.norm h'.norm⟩
  rintro (i | i) (j | j) e
  exacts [congrArg _ (h.distinct i j e), (n i j e).elim, (n j i (G.PlaceDescent.mem_prime_symm e)).elim, congrArg _ (h'.distinct i j e)]

theorem Norm.sum {c'} (h : Norm D w c) (h' : Norm D z c') (n : ∀ a, New (.range fun i => (w i).w) (z a).w) : Norm D (Sum.elim w z) (Sum.map c c') :=
  h.sum' h' fun i a ⟨g, _, e⟩ => n a _ ⟨i, rfl⟩ (by simp [← e])

theorem Norm.comp {c'} (h : Norm D w c) {f : σ → ι} (hf : Injective f) (e : ∀ i, f (c' i) = c (f i)) : Norm D (w ∘ f) c' :=
  ⟨fun _ _ x => hf (h.distinct _ _ x), fun i => hf (by rw [e, e, h.invol]), fun i => by simpa [e] using h.norm (f i)⟩

theorem tame_conj_of_isDeep (h : v.IsDeep D.K) : (cj D v).w.tame (cj D v).τ = v.w.tame v.τ := by
  have e := Place.eps_eq_one_of_mem_I h.moving.not_mem_pPlaces h.isTau.1.1
  have h0 : v.w.tame 1 = 0 := by simpa using v.w.tame_mul 1 1
  have := v.w.tame_mul v.τ v.τ⁻¹
  rw [cj_w, cj_τ, Place.tame_smul, Place.tame_conj _ _ (by simp [e])]
  simp [e, h0] at this ⊢; linear_combination this

theorem norm_toMarked_of_distinct {q : ι → D.Probe} (d : Distinct D.K fun i => (q i).w) : Norm D (fun i => (q i).toMarked) id := by
  refine ⟨d, fun _ => rfl, fun i => ?_⟩
  simp only [id]; generalize q i = q
  obtain ⟨n, hn, e⟩ : ∃ n ∈ D.N, n • D.c • q.w = q.w := let ⟨n, hn, e⟩ := G.Base.exists_mem_smul_eq_conj_smul q; ⟨n⁻¹, inv_mem hn, inv_smul_eq_iff.2 e.symm⟩
  obtain ⟨φ, hφ, φq⟩ := G.MkFrame.exists_φ D.toR
  have h1 := (hφ _ (G.MkFrame.line_of_probe _ q)).2 _ (mul_mem (D.setting_le_conjugationFixedField (D.N_le_K hn)) D.conjugation_mem_conjugationFixedField)
  rw [mul_smul, e, φq] at h1
  have t := q.isDeep.isTau.1.1
  refine ⟨n, hn, (Marked.mk.injEq ..).mpr ⟨e, q.isDeep.moving.tame_injOn ?_ t ?_, by simpa [mul_assoc] using h1.symm⟩⟩
  · rw [← e]; exact Place.conj_mem_I_smul.2 (Place.conj_mem_I_smul.2 (inv_mem t))
  · rw [Place.tame_conj _ _ (by simp [Place.eps_eq_one_of_mem_I q.isDeep.moving.not_mem_pPlaces t]), D.eps_N hn]
    simpa using tame_conj_of_isDeep q.isDeep

theorem norm_pairs (d : Distinct D.K fun i => (pairs D z i).w) : Norm D (pairs D z) Sum.swap := by
  refine ⟨d, Sum.swap_swap, Sum.rec (fun s => ⟨1, one_mem _, one_smul _ _⟩) fun s => ⟨_, inv_mem D.c_sq, ?_⟩⟩
  change Marked.mk _ _ _ = _
  simp [mul_smul, mul_assoc]

theorem good_pairs (h : ∀ s, D.Good (z s).w) : ∀ a, D.Good (pairs D z a).w := Sum.rec h fun s => (D.good_smul D.c_mem_F).2 (h s)

theorem norm_lines {q : ι → D.Probe} (d : Distinct D.K fun i => (q i).w) {T : SliceModulus D} (h : IsPairs T z) :
    Norm D (Sum.elim (fun i => (q i).toMarked) (pairs D z)) (Sum.map id Sum.swap) :=
  (norm_toMarked_of_distinct d).sum' (norm_pairs h.distinct) fun i a ⟨_, hg, e⟩ => (q i).not_good ((D.good_smul (D.K_le_F hg)).1 (e ▸ good_pairs h.good a))

open Polynomial in
theorem passes_congr {x : Pt X O} {x' : Pt X O'} {v' : Marked p} (h : x.Passes v) (j : O →+* O') (d : v'.IsDeep D.K) (n : v'.w ∉ x'.T.S)
    (e : (X.H v'.w).map x'.tw.coef = ((X.H v.w).map x.tw.coef).map j) (e' : x'.tw.ch v'.φ = j (x.tw.ch v.φ)) : x'.Passes v' := by
  obtain ⟨-, -, h1, h2, h3⟩ := h
  refine ⟨d, n, ?_, ?_, ?_⟩
  · rw [← eval_map, e, e', eval_map_apply, eval_map, h1, j.map_zero]
  · rw [← eval_map, ← derivative_map, e, e', derivative_map, eval_map_apply, derivative_map, eval_map]; exact h2.map j
  · rw [← eval_map, e, e', ← j.map_neg, eval_map_apply, eval_map]; exact h3.map j

open Polynomial in
theorem exists_idx [Fintype ι] [DecidableEq ι] {A : Matrix ι ι κ} {d : ι → κ} (sq : A * A = diagonal d) {f : Polynomial κ}
    (hf : ∀ x, f.eval x = (1 - x • A).det) (h1 : f.eval 1 = 0) (h2 : f.derivative.eval 1 ≠ 0) (h3 : f.eval (-1) ≠ 0) :
    ∃ j, (∀ i, d i = 1 ↔ i = j) ∧ A *ᵥ Pi.single j 1 = Pi.single j 1 ∧ IsLineMat 1 A (Pi.single j 1) 0 0 := by
  have e : f * f.comp (-.X) = ∏ i, (1 - .C (d i) * .X ^ 2) := Polynomial.funext fun x => by
    rw [eval_mul, eval_comp, hf, hf, ← det_mul, eval_prod, ← det_diagonal]
    congr 1
    trans 1 - (x * x) • (A * A)
    · simp [sub_mul, mul_add, smul_sub, smul_smul]
    rw [sq]; ext i j; by_cases n : i = j <;> simp [n]; ring
  obtain ⟨j, hj⟩ : ∃ j, 1 = d j := by simpa [h1, eval_prod, Finset.prod_eq_zero_iff, sub_eq_zero] using congrArg (Polynomial.eval 1) e.symm
  have hd (i : ι) (n : i ≠ j) : d i ≠ 1 := fun k => by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j), ← Finset.mul_prod_erase (a := i) _ _ (by simpa)] at e
    simpa [h1, h2, h3, ← hj, k] using congrArg (·.derivative.eval 1) e
  have zero {A : Matrix ι ι κ} (sq : A * A = diagonal d) {x} (e : A *ᵥ x = x) : x = x j • Pi.single j 1 := funext fun i => by
    by_cases n : i = j <;> simp [n]
    exact eq_zero_of_mul_eq_self_left (hd i n) (by rw [← mulVec_diagonal, ← sq, ← mulVec_mulVec, e, e])
  have fix {A : Matrix ι ι κ} (sq : A * A = diagonal d) (h : (1 - A).det = 0) : A *ᵥ Pi.single j 1 = Pi.single j 1 := by
    obtain ⟨x, n, e⟩ := exists_mulVec_eq_zero_iff.2 h
    rw [sub_mulVec, one_mulVec, sub_eq_zero, eq_comm] at e
    rw [zero sq e] at n e
    rw [mulVec_smul] at e
    exact smul_right_injective _ (left_ne_zero_of_smul n) e
  rw [hf, one_smul] at h1
  have row (x : ι → κ) : (A *ᵥ x) j = x j := by
    have := fix (A := Aᵀ) (by rw [← transpose_mul, sq, diagonal_transpose]) (by rw [← det_transpose]; simpa [-det_transpose])
    simpa only [mulVec_transpose, ← dotProduct_mulVec, single_dotProduct, one_mul] using congrArg (· ⬝ᵥ x) this
  refine ⟨j, fun i => ⟨not_imp_not.1 (hd i), (· ▸ hj.symm)⟩, fix sq h1,
    isLineMat_iff.mpr ⟨fun a => ⟨fun _ => a, by simp⟩, by simp, by simp [row], fun x hx e => ?_, fun x hx => ?_⟩⟩ <;>
    replace hx : x j = 0 := (by simpa using hx)
  · rw [zero sq (x := x) e, hx, zero_smul]
  refine ⟨A *ᵥ (x / (d - 1)) + x / (d - 1), by simp [row, hx], ?_⟩
  ext k
  simp only [toLin'_apply, mulVec_add, Pi.add_apply, Pi.sub_apply, mulVec_mulVec, sq, mulVec_diagonal, Pi.div_apply, Pi.one_apply]
  by_cases hk : k = j
  · simp [hk, hx]
  linear_combination div_mul_cancel₀ (x k) (sub_ne_zero.2 (hd k hk))

theorem exists_line {g : D.GK} (he : eps p g = 1) (hg : D.toΓ g ≠ 1) (hF : G.Bdd F) : ∃ v : Marked p, v.IsDeep D.K ∧ v.w.tame v.τ = 1 ∧
    D.Good v.w ∧ New F v.w ∧ ∃ x : D.GK, v.φ = (g * x : D.GK) ∧ ↑x ∈ ramKer D.K F ∧ ↑(D.cK x) ∈ ramKer D.K F := by
  let T : Set (Place p) := Place.char ⁻¹' (Place.char '' (F ∪ D.pR))
  have hT : IsLevel D.K T := ⟨⟨fun x _ v hv => by simpa [T] using hv,
    Set.Finite.subset (bdd_union hF D.isGoodModulus_basePlaces.finite) (Set.image_preimage_subset _ _)⟩, fun v hv => ⟨v, .inr (.inl hv), rfl⟩⟩
  obtain ⟨z, _, φ, hq, hz, hzT, hφ⟩ := R.Nine.exists_prime hT he hg
  obtain ⟨τ, hτ, e⟩ := Place.tame_surjOn hq.moving.not_mem_pPlaces 1
  refine ⟨⟨z, τ, φ⟩, { hq with isTau := ⟨⟨hτ, D.K_fixed _ (hq.moving.toAbsoluteGalois_eq_one_of_mem_inertia hτ)⟩, fun _ _ => (e ▸ one_dvd _ :)⟩ }, e, hz,
    fun v hv e => hzT ⟨v, .inl hv, e⟩, g⁻¹ * φ, by simp, ramKer_mono le_rfl (fun v hv => by exact ⟨v, .inl hv, rfl⟩) hφ, ?_⟩
  refine (ramKer_le_iff (L := (ramKer D.K F).comap (MulAut.conj D.c).toMonoidHom) hT.stable
    ((isClosed_ramKer _ _).preimage (IsTopologicalGroup.continuous_conj D.c))).mpr (fun v hv y hy => ?_) hφ
  exact I_le_ramKer (w := D.c • v) _ (fun e => hv ⟨_, .inl e, by simp⟩) ⟨Place.conj_mem_I_smul.mpr hy.1, D.conj_mem_K D.c_mem_F hy.2⟩

variable (D v) in
structure Pivot : Prop where
  deep : v.IsDeep D.K
  tame : v.w.tame v.τ = 1
  good : D.Good v.w
  K1 : v.φ ∈ D.K1
  inj : Injective (D.ξ · v.φ)

variable (D) in
theorem exists_pivot (hF : G.Bdd F) : ∃ v, Pivot D v ∧ New F v.w := by
  obtain ⟨x, hx, h⟩ := R.Nine.exists_ξ_eq_pow D.toR
  have inj := injective_pow_iff_not_isOfFinOrder.mpr (not_isOfFinOrder_of_isMulTorsionFree hx)
  obtain ⟨g, h1, he, hξ⟩ := h ZMod.val
  have a : ∀ i j, i ≠ j → D.ξ i g / D.ξ j g ≠ 1 := fun i j n e => n (ZMod.val_injective p (inj (by rwa [div_eq_one, hξ, hξ] at e)))
  obtain ⟨t, ht⟩ := exists_ne (1 : D.Γ)
  obtain ⟨y, y1, ye, rfl⟩ := D.exists_toΓ_eq t
  obtain ⟨n, n1, n2⟩ := ((R.Nine.eventually_ne (g := D.toΓ g) (.inr ht)).and
    (Filter.eventually_all.mpr fun i => Filter.eventually_all.mpr fun j => Filter.eventually_all.mpr fun n =>
      R.Nine.eventually_ne (z := D.ξ i y / D.ξ j y) (.inl (a i j n)))).exists
  simp only [div_pow, div_mul_div_comm, div_ne_one] at n2
  obtain ⟨v, d, t, gd, new, u, e, hu, -⟩ := exists_line (D := D) (g := g * y ^ n) (by simp [he, ye]) (by simpa using n1)
    (bdd_union hF D.isGoodModulus_basePlaces.finite)
  have k := wt_ramKer (D := D.toR) (ramKer_mono le_rfl (fun _ h => by exact .inr (.inl h)) hu)
  have e' (j : ZMod p) : D.ξ j v.φ = D.ξ j g * D.ξ j y ^ n := e ▸ (D.ξ_mul_K1 (g * y ^ n).2 (k 0).1 j).trans
    ((mul_eq_left.2 (congrArg Prod.fst (k j).2)).trans ((D.ξ_mul_K1 g.2 (pow_mem y1 n) j).trans (congrArg _ (congrArg Prod.fst (wt_pow j y1 n)))))
  exact ⟨v, ⟨d, t, gd, e ▸ mul_mem (mul_mem h1 (pow_mem y1 n)) (k 0).1, fun i j h => by_contra fun n => n2 i j n (by simpa only [e'] using h)⟩,
    fun u h => new u (.inl h)⟩

end ArtinSoluble.L.SliceTheory.SliceAmpleness
