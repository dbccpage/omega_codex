import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Bundles.GaussianForms
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Bundles.ShuffleTensor
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Bundles.PluckerSpace
import Gln.ArtinConjecture.SolubleLayers.GaussianForms.IntegralGauge
noncomputable section
namespace ArtinSoluble.L.LagrangianBundles.AlternatingShuffle
open Charts Matrix Module
variable {ι ρ κ q σ B K R R' : Type} [Fintype ι] [DecidableEq ι] [Fintype ρ] [DecidableEq ρ] [Fintype κ] [DecidableEq κ]
  [Fintype q] [DecidableEq q] [Finite σ] [Field K] [CommRing R] [CommRing R']

theorem expand (f : MultilinearMap K (fun _ : ρ => q → K) K) (h : Matrix ρ κ K) (N : Matrix κ q K) :
    f (h * N) = ∑ a : ρ → κ, (∏ i, h i (a i)) * f (N.submatrix a id) := by
  rw [show h * N = fun i => ∑ k, h i k • N k by ext; simp [mul_apply], f.map_sum]
  exact Finset.sum_congr rfl fun a _ => f.map_smul_univ _ _

theorem hom_pluck (f : R →+* R') (T : Matrix κ q R) (a) : f (pluckerVector₂ T a) = pluckerVector₂ (T.map f) a := f.map_det _

theorem cone [CharZero K] (V : ValuationSubring K) (τ : ℕ → K) (t1 : ∀ i, τ i ∈ V) (t2 : Pairwise fun i j => V.valuation (τ i - τ j) = 1)
    (r : q → σ) (c : κ → σ) (T : Matrix κ q K) (ne : ∃ a, (∀ i, c (a i) = r i) ∧ pluckerVector₂ T a ≠ 0) :
    ∃ (b : q → κ) (d : σ → K) (U : Matrix κ q V), (∀ i, c (b i) = r i) ∧ (∀ s, d s ≠ 0) ∧
      ∀ a, (∏ i, d (c (a i)) / d (r i)) * pluckerVector₂ T a = pluckerVector₂ T b * V.subtype (pluckerVector₂ U a) := by
  have := Fintype.ofFinite σ
  obtain ⟨a, ha, ne⟩ := ne
  obtain ⟨b, hb, max⟩ := Set.exists_max_image {a : q → κ | ∀ i, c (a i) = r i} (fun a => V.valuation (pluckerVector₂ T a)) (Set.toFinite _) ⟨a, ha⟩
  have pos := (V.valuation.pos_iff.2 ne).trans_le (max a ha)
  replace ne := V.valuation.pos_iff.1 pos
  obtain ⟨G, one, e⟩ : ∃ G : Matrix κ q K, G.submatrix b id = 1 ∧ ∀ a, pluckerVector₂ G a = pluckerVector₂ T a / pluckerVector₂ T b :=
    ⟨T * (T.submatrix b id)⁻¹, (T.submatrix b id).mul_nonsing_inv ne.isUnit, fun a =>
      (det_mul (T.submatrix a id) (T.submatrix b id)⁻¹).trans (by simp [pluckerVector₂, div_eq_mul_inv])⟩
  obtain ⟨d, d0, hd⟩ := Lin.exists_gauge V.valuation (fun i => V.valuation_le_one ⟨_, t1 i⟩) t2 V.toSubring t1 r c G fun w bl m => by
    rw [← one, show G.submatrix b id = (1 : Matrix κ κ K).submatrix b id * G by ext; simp [mul_apply, one_apply], ← Matrix.add_mul]
    refine (congrArg _ (expand detRowAlternating.toMultilinearMap _ G)).trans_le (V.valuation.map_sum_le fun a _ => ?_)
    by_cases! h : ∀ i, c (a i) = r i
    · rw [map_mul]
      refine mul_le_one' ((V.valuation_le_one_iff _).2 (prod_mem fun i _ => V.add_mem _ _ ?_ (m _ _))) ((congrArg _ (e a)).trans_le ?_)
      · rw [submatrix_apply, one_apply]; split <;> simp
      · rw [map_div₀, div_le_one₀ pos]; exact max a h
    obtain ⟨i, h⟩ := h
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [bl i _ h.symm, show b i ≠ a i from fun e => h (e ▸ hb i)])]; simp
  refine ⟨b, d, of fun k j => ⟨_, (V.valuation_le_one_iff _).1 (hd k j)⟩, hb, d0, fun a => ?_⟩
  rw [hom_pluck]
  trans pluckerVector₂ T b * (diagonal (fun i => d (c (a i))) * G.submatrix a id * diagonal fun i => (d (r i))⁻¹).det
  · rw [det_mul, det_mul, show (G.submatrix a id).det = _ from e a]; simp; field_simp
  · refine congrArg (fun M : Matrix q q K => pluckerVector₂ T b * M.det) ?_
    ext; simp [div_eq_mul_inv]

theorem residues [IsAlgClosed K] (V : ValuationSubring K) : ∃ τ : ℕ → K, (∀ i, τ i ∈ V) ∧ Pairwise fun i j => V.valuation (τ i - τ j) = 1 := by
  obtain ⟨τ, -, h⟩ := exists_seq_of_forall_finset_exists (fun _ : V => True) (fun a b => IsUnit (b - a)) fun s _ => by
    have m := Polynomial.monic_prod_X_sub_C id s
    have d : (1 : Polynomial V).degree < ((∏ a ∈ s, (.X - .C (id a))) * .X : Polynomial V).degree :=
      Polynomial.degree_lt_degree (by rw [Polynomial.natDegree_mul_X m.ne_zero]; simp)
    obtain ⟨x, e⟩ := IsAlgClosed.exists_eval₂_eq_zero_of_injective (algebraMap V K) Subtype.val_injective _
      ((Polynomial.degree_sub_eq_left_of_degree_lt d).trans_ne (d.ne'.trans_eq Polynomial.degree_one))
    obtain ⟨y, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.1 (⟨_, (m.mul Polynomial.monic_X).sub_of_left d, e⟩ : IsIntegral V x)
    rw [Polynomial.eval₂_at_apply, IsFractionRing.to_map_eq_zero_iff] at e
    exact ⟨y, trivial, IsUnit.prod_iff.1 (isUnit_iff_exists_inv.2 ⟨y, by simpa [Polynomial.eval_prod, sub_eq_zero] using e⟩)⟩
  simp only [V.valuation_eq_one_iff] at h
  exact ⟨(τ ·), fun i => (τ i).2, fun i j ne => ne.lt_or_gt.elim (fun l => (Valuation.map_sub_swap ..).trans (h i j l)) (h j i)⟩

theorem amalgam {E : Type} [Field E] (f : R →+* K) (g : R →+* E) (h : ∀ x, g x = 0 ↔ f x = 0) :
    ∃ (A : Type) (_ : CommRing A) (_ : Nontrivial A) (i : K →+* A) (j : E →+* A), ∀ x, i (f x) = j (g x) := by
  have := RingHom.ker_isPrime f
  obtain ⟨F, _, u, f', g', e⟩ : ∃ (F : Type) (_ : Field F) (u : R →+* F) (f' : F →+* K) (g' : F →+* E), ∀ x, f x = f' (u x) ∧ g x = g' (u x) :=
    ⟨(RingHom.ker f).ResidueField, inferInstance, algebraMap _ _, Ideal.ResidueField.lift _ f le_rfl fun _ a => Ne.isUnit a,
      Ideal.ResidueField.lift _ g (fun x => (h x).2) fun x a => Ne.isUnit (mt (h x).1 a), fun _ => ⟨(Ideal.ResidueField.lift_algebraMap ..).symm, (Ideal.ResidueField.lift_algebraMap ..).symm⟩⟩
  algebraize [f', g']
  exact ⟨TensorProduct F K E, inferInstance, inferInstance, Algebra.TensorProduct.includeLeftRingHom, Algebra.TensorProduct.includeRight.toRingHom, fun x => by
    rw [(e x).1, (e x).2]; exact RingHom.congr_fun (Algebra.TensorProduct.includeLeftRingHom_comp_algebraMap (R := F) (A := K) (B := E)) (u x)⟩

variable (β : ρ → B)

def slot : ι ⊕ ρ → ι ⊕ Set.range β := Sum.map id (Set.rangeFactorization β)
def slot' (k : (ι ⊕ ι) ⊕ ρ ⊕ ρ) : ι ⊕ Set.range β := slot β (k.map (Sum.elim id id) (Sum.elim id id))

variable {β}

def idx (k : Finset ι × Bal β) : ι ⊕ ρ → (ι ⊕ ι) ⊕ ρ ⊕ ρ := Sum.map (sel k.1) k.2.1

theorem idx_eq_slot (k : Finset ι × Bal β) : ∀ i, slot' β (idx k i) = slot β i
  | .inl i => by by_cases h : i ∈ k.1 <;> simp [slot', idx, sel, h]
  | .inr i => congrArg Sum.inr (Subtype.ext (.trans (by cases k.2.1 i <;> rfl) (k.2.2 i)))

theorem exists_idx {a : ι ⊕ ρ → _} (h : ∀ i, slot' β (a i) = slot β i) : ∃ k : Finset ι × Bal β, a = idx k := by
  have (i : ρ) : ∃ k, a (.inr i) = .inr k ∧ k.elim β β = β i := by
    have := h (.inr i); revert this
    rcases a (.inr i) with _ | _ | _ <;> simp [slot', slot, Set.rangeFactorization]
  choose b e hb using this
  refine ⟨(Finset.univ.filter fun i => (a (.inl i)) = .inl (.inr i), ⟨b, hb⟩), funext (Sum.rec (fun i => ?_) e)⟩
  have := h (.inl i); revert this
  rcases e : a (.inl i) with (_ | _) | _ <;> simp +contextual [slot', slot, idx, sel, e]

theorem rows (T : Matrix ((ι ⊕ ι) ⊕ ρ ⊕ ρ) (ι ⊕ ρ) R) (a b) : (fromRows (T.toRows₁.submatrix a id) (T.toRows₂.submatrix b id)).det = pluckerVector₂ T (Sum.map a b) :=
  congrArg det (by ext (_ | _) <;> rfl)

open MvPolynomial in
theorem lift [IsAlgClosed K] [CharZero K] {z : Finset ι → _ → K} (g : IsGauss β z) : ∃ x T, ∀ k : Finset ι × Bal β, z k.1 k.2.1 = x * pluckerVector₂ T (idx k) := by
  let φ : MvPolynomial (Finset ι × Bal β) ℤ →+* K := (aeval fun k => z k.1 k.2.1).toRingHom
  obtain ⟨E, _, _, T, ker⟩ : ∃ (E : Type) (_ : Field E) (_ : CharZero E) (T : Matrix _ _ E), ∀ P, aeval (fun k => pluckerVector₂ T (idx k)) P = 0 → φ P = 0 := by
    let A := MvPolynomial (((ι ⊕ ι) ⊕ ρ ⊕ ρ) × (ι ⊕ ρ)) ℤ
    let T : Matrix _ _ A := of fun a b => X (a, b)
    have e {R : Type} [CommRing R] (f : A →+* R) (P : MvPolynomial (Finset ι × Bal β) ℤ) :
        aeval (fun k => pluckerVector₂ (T.map f) (idx k)) P = f (aeval (fun k => pluckerVector₂ T (idx k)) P) := by
      induction P using MvPolynomial.induction_on <;> simp [*, hom_pluck]
    refine ⟨FractionRing A, inferInstance, inferInstance, T.map (algebraMap A _), fun P h => g P fun R _ M N => ?_⟩
    have := e (eval₂Hom (Int.castRingHom R) fun a => fromRows M N a.1 a.2) P
    rw [IsFractionRing.to_map_eq_zero_iff.1 ((e _ P).symm.trans h), map_zero, show T.map (eval₂Hom (Int.castRingHom R) fun a => fromRows M N a.1 a.2) = fromRows M N from Matrix.ext fun _ _ => eval₂Hom_X' ..] at this
    simpa only [idx, ← rows, minor, toRows₁_fromRows, toRows₂_fromRows] using this
  have := RingHom.ker_isPrime φ
  obtain ⟨V, f, val, un⟩ := Lin.exists_center (aeval fun k => pluckerVector₂ T (idx k)).toRingHom (RingHom.ker φ) ker
  obtain ⟨x, U, e⟩ : ∃ x U, ∀ k, f (X k) = x * pluckerVector₂ U (idx k) := by
    by_cases! h : ∀ k : Finset ι × Bal β, pluckerVector₂ T (idx k) = 0
    · exact ⟨0, 0, fun k => Subtype.ext ((val _).trans (by simp [h]))⟩
    obtain ⟨k, h⟩ := h
    obtain ⟨b, d, U, hb, d0, e⟩ := cone V (↑) (natCast_mem V) (fun i j ne => by
      simpa using (V.valuation_eq_one_iff _).1 ((un (i - j)).2 (by simpa [sub_eq_zero]))) (slot β) (slot' β) T ⟨_, idx_eq_slot k, h⟩
    obtain ⟨b, rfl⟩ := exists_idx hb
    exact ⟨f (X b), U, fun k => Subtype.ext (by simpa [val, idx_eq_slot, d0] using e (idx k))⟩
  obtain ⟨A, _, _, i, j, ij⟩ := amalgam φ ((IsLocalRing.residue V).comp f) (by simp [un])
  obtain ⟨j, ij⟩ : ∃ j : V →+* A, ∀ x, i (φ x) = j (f x) := ⟨j.comp (IsLocalRing.residue V), ij⟩
  let ψ := eval₂Hom i fun o : Option (_ × _) => j (o.elim x fun a => U a.1 a.2)
  obtain ⟨I, max, le⟩ := Ideal.exists_le_maximal _ (RingHom.ker_ne_top ψ)
  obtain ⟨y, rfl⟩ := isMaximal_iff_eq_vanishingIdeal_singleton.1 max
  refine ⟨y none, of fun a b => y (some (a, b)), fun k => ?_⟩
  have := @le (C (φ (X k)) - X none * pluckerVector₂ (of fun a b => X (some (a, b))) (idx k)) (by
    rw [RingHom.mem_ker, map_sub, map_mul, TorusRestriction.map_pluck]; simp [ψ, ij, e, hom_pluck, Matrix.map]) y rfl
  simpa [TorusRestriction.map_pluck, φ, sub_eq_zero] using this

variable (M : Matrix (ι ⊕ ι) (ι ⊕ ρ) K)

def vec (N : Matrix ρ (ι ⊕ ρ) K) (a : ι → ι ⊕ ι) : K := (fromRows (M.submatrix a id) N).det
def pair (N : Matrix (ρ ⊕ ρ) (ι ⊕ ρ) K) : Pair ι K := fun t => vec M (N.submatrix (cond t .inl .inr) id)

theorem vec_spec (N) : IsPluckerVector (vec M N) ∧ space (vec M N) ≤ (LinearMap.ker N.mulVecLin).map M.mulVecLin := by
  by_cases z : vec M N = 0
  · rw [z]; exact ⟨by simpa using (isPlucker_pluckerVector₂ (0 : Matrix (ι ⊕ ι) ι K)).smul 0, TorusRestriction.space_le _ fun _ => zero_mem _⟩
  obtain ⟨b, ne⟩ := Function.ne_iff.1 z
  obtain ⟨S, e⟩ : ∃ S, fromRows (M.submatrix b id) N * S = (1 : Matrix (ι ⊕ ρ) _ K) := ⟨_, mul_nonsing_inv _ (Ne.isUnit ne)⟩
  have row (i j) : (N * S) i j = (1 : Matrix (ι ⊕ ρ) _ K) (.inr i) j := congrFun₂ e (.inr i) j
  have eq : vec M N = vec M N b • pluckerVector₂ (M * S.toCols₁) := funext fun a => by
    have : fromRows (M.submatrix a id) N * S = fromBlocks ((M * S.toCols₁).submatrix a id) ((M * S.toCols₂).submatrix a id) 0 1 := by
      ext (i | i) (j | j)
      exacts [rfl, rfl, (row _ _).trans (by simp), (row _ _).trans (by simp [one_apply])]
    replace := congrArg det this
    rw [det_fromBlocks_zero₂₁, det_one, mul_one, det_mul] at this
    rw [Pi.smul_apply, pluckerVector₂, ← this, smul_eq_mul, mul_left_comm, vec, vec, ← det_mul _ S, e]; simp
  have p : IsPluckerVector (vec M N) := by rw [eq]; exact (isPlucker_pluckerVector₂ _).smul _
  refine ⟨p, (IsVec.space_eq ⟨p, z⟩ eq).trans_le ?_⟩
  rintro _ ⟨x, rfl⟩
  exact ⟨S.toCols₁ *ᵥ x, by simp [show N * S.toCols₁ = 0 from Matrix.ext fun i j => (row i (.inl j)).trans (by simp)]⟩

theorem rank_le (N : Matrix (ρ ⊕ ρ) (ι ⊕ ρ) K) (W : Submodule K (ι ⊕ ρ → K)) (h : ∀ t, LinearMap.ker (N.submatrix (cond t .inl .inr) id).mulVecLin ≤ W) :
    finrank K (flag (pair M N) true) ≤ finrank K W :=
  have le (t) := (vec_spec M _).2.trans (Submodule.map_mono (h t))
  (Submodule.finrank_mono (sup_le (le true) (le false))).trans (Submodule.finrank_map_le _ _)

theorem rows_inj {N X a} (hX : Fits (Fintype.card ρ) X) (ne : tensor (pair M N) X a ≠ 0) : Function.Injective N := by
  have v (t) : IsVec (pair M N t) := ⟨(vec_spec M _).1, ne_zero_of_tensor ne t⟩
  have same (t i j) (e : N (cond t Sum.inl .inr i) = N (cond t Sum.inl .inr j)) : i = j :=
    by_contra fun n => (v t).ne (funext fun _ => det_zero_of_row_eq (Sum.inr_injective.ne n) e)
  have other (i j) : N (.inl i) ≠ N (.inr j) := fun e => by
    have h1 := (rank_le M N (LinearMap.ker (LinearMap.proj (.inl i) ∘ₗ N.mulVecLin)) fun t x h => by
      cases t; exacts [(congrArg (· ⬝ᵥ x) e).trans (congrFun h j), congrFun h i]).trans_lt <| Submodule.finrank_lt fun z =>
        (v true).ne (funext fun _ => det_eq_zero_of_row_eq_zero (.inr i) fun k => by simpa using z.ge (x := Pi.single k 1) trivial)
    have h2 := LinearMap.finrank_le_finrank_of_injective (f := .funLeft K K (fun j : {j // ¬ X j} => a j) ∘ₗ (flag (pair M N) false).subtype) <|
      (injective_iff_map_eq_zero _).2 fun u z => Subtype.ext ((tensor_ne_zero_iff v).1 ne (-u.1) (neg_mem u.2.1) u u.2.2 fun j => by
        split_ifs with h; simp; exact (zero_add _).trans (congrFun z ⟨j, h⟩)).2
    have h3 := finrank_flag v
    have h4 := Fintype.card_subtype_le (X ·)
    simp only [finrank_top, finrank_fintype_fun_eq_card, Fintype.card_subtype_compl, Fintype.card_sum, Fits] at h1 h2 h4 hX
    omega
  rintro (i | i) (j | j) e
  exacts [congrArg _ (same true i j e), (other i j e).elim, (other j i e.symm).elim, congrArg _ (same false i j e)]

theorem tensor_mul (h : Matrix (ρ ⊕ ρ) (ρ ⊕ ρ) K) (N : Matrix (ρ ⊕ ρ) (ι ⊕ ρ) K) {X} (hX : Fits (Fintype.card ρ) X) :
    tensor (pair M (h * N)) X = h.det • tensor (pair M N) X := funext fun a => by
  have (a : ι ⊕ ι → ι ⊕ ι) : ∃ f : MultilinearMap K (fun _ : ρ ⊕ ρ => ι ⊕ ρ → K) K, ∀ N, both (pair M (of N)) a = f N :=
    let f (a : ι → ι ⊕ ι) := (detRowAlternating (n := ι ⊕ ρ) (R := K)).toMultilinearMap.currySum (M.submatrix a id)
    ⟨(LinearMap.mul' K K).compMultilinearMap ((f (a ∘ .inl)).domCoprod (f (a ∘ .inr))), fun _ => rfl⟩
  choose f hf using this
  obtain ⟨f, hf⟩ : ∃ f : MultilinearMap K (fun _ : ρ ⊕ ρ => ι ⊕ ρ → K) K, ∀ N, tensor (pair M (of N)) X a = f N := by
    simp only [tensor, hf, ← MultilinearMap.smul_apply, ← MultilinearMap.sum_apply]; exact ⟨_, fun _ => rfl⟩
  obtain ⟨g, hg⟩ : ∃ g : (ρ ⊕ ρ → K) [⋀^ρ ⊕ ρ]→ₗ[K] K, ∀ h : Matrix (ρ ⊕ ρ) (ρ ⊕ ρ) K, tensor (pair M (h * N)) X a = g h :=
    ⟨.compLinearMap ⟨f, fun N i j e n => by_contra fun ne => n (rows_inj M hX ((hf N).trans_ne ne) e)⟩ N.vecMulLinear, fun h => hf (h * N)⟩
  rw [g.eq_smul_basis_det (Pi.basisFun K _), Pi.basisFun_det] at hg
  replace hg (h : Matrix (ρ ⊕ ρ) (ρ ⊕ ρ) K) : _ = h.det * g (Pi.basisFun K _) := (hg h).trans (mul_comm ..)
  have := hg 1
  rw [Matrix.one_mul] at this
  simp [hg, this]

theorem hol [IsAlgClosed K] [CharZero K] {z : Finset ι → _ → K} (g : IsGauss β z) {ℋ : Subring K} (hz : ∀ J a, z J a ∈ ℋ) {P δ : K} (hP : P ∈ ℋ)
    (hδ : δ⁻¹ ∈ ℋ) {A} (h : Cuts β z (P * δ) A) : ∃ w, HolUpTo ℋ P (Fintype.card ρ) A w := by
  obtain ⟨h, bl, dt, val⟩ := h
  obtain ⟨x, T, e, nz⟩ : ∃ x T, (∀ k : Finset ι × Bal β, z k.1 k.2.1 = x * pluckerVector₂ T (idx k)) ∧ (x = 0 ∨ ∃ k : Finset ι × Bal β, pluckerVector₂ T (idx k) ≠ 0) := by
    obtain ⟨x, T, e⟩ := lift g
    by_cases! h : ∃ k : Finset ι × Bal β, pluckerVector₂ T (idx k) ≠ 0
    exacts [⟨x, T, e, .inr h⟩, ⟨0, T, fun k => by simp [e, h], .inl rfl⟩]
  have is (x T) (e : ∀ k : Finset ι × Bal β, z k.1 k.2.1 = x * pluckerVector₂ T (idx k)) :
      ∃ w, IsPair (Fintype.card ρ) A w ∧ ∀ X, Fits (Fintype.card ρ) X → tensor w X = (P * δ)⁻¹ • tensor (fun t a => x * pluckerVector₂ T (Sum.map a (cond t .inl .inr))) X := by
    refine ⟨fun t => x • pair T.toRows₁ (fromRows (h true) (h false) * T.toRows₂) t, ⟨fun t => (vec_spec _ _).1.smul x, fun t J => ?_, ?_⟩, fun X hX => ?_⟩
    · have := expand (detRowAlternating.toMultilinearMap.currySum (T.toRows₁.submatrix (sel J) id)) (h t) T.toRows₂
      refine Eq.trans (by cases t <;> rfl) ((congrArg (x * ·) this).trans ?_)
      simp only [val, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      by_cases! b : ∀ i, (a i).elim β β = β i
      · rw [mul_left_comm]; exact congrArg _ ((congrArg _ (rows T (sel J) a)).trans (e (J, ⟨a, b⟩)).symm)
      obtain ⟨i, b⟩ := b
      rw [Finset.prod_eq_zero (f := fun i => h t i (a i)) (Finset.mem_univ i) (bl t i _ b)]; simp
    · exact (Submodule.finrank_mono (sup_le_sup (TorusRestriction.smul_le ..) (TorusRestriction.smul_le ..))).trans ((rank_le _ _ ⊤ fun _ => le_top).trans (by simp))
    · rw [tensor_smul, tensor_mul _ _ _ hX, smul_comm, eq_inv_of_mul_eq_one_right dt, ← tensor_smul fun _ => x]
      simp only [← rows]; rfl
  obtain ⟨w, p, hw⟩ := is x T e
  refine ⟨w, p, fun s fix => ?_, fun V le => ?_⟩
  · have map (a) : s (x * pluckerVector₂ T a) = s x * pluckerVector₂ (T.map s) a := (map_mul ..).trans (congrArg _ (hom_pluck s.toRingHom T a))
    obtain ⟨w', p', hw'⟩ := is (s x) (T.map s) fun k => by rw [← map, ← e, fix _ (hz _ _)]
    refine ⟨w', p', fun X hX => funext fun a => ?_⟩
    simp only [hw X hX, hw' X hX, ← map, Function.comp, Pi.smul_apply, smul_eq_mul]
    rw [mul_inv, map_mul, map_mul, fix _ hδ, map_inv₀, fix _ hP]
    exact congrArg _ (congrFun (tensor_map s.toRingHom _ X) a)
  obtain rfl | ⟨k, ne⟩ := nz
  · exact ⟨1, by simp, fun X hX a => by rw [hw X hX]; simp [monomialTensorAction, tensor, both]⟩
  obtain ⟨τ, t1, t2⟩ := residues V
  obtain ⟨b, d, U, hb, d0, eq⟩ := cone V τ t1 t2 (slot β) (slot' β) T ⟨_, idx_eq_slot k, ne⟩
  obtain ⟨b, rfl⟩ := exists_idx hb
  refine ⟨d ∘ .inl, fun _ => d0 _, fun X hX a => ?_⟩
  have := tensor_mem (A := V) (w := fun t => (∏ i, d (.inl i))⁻¹ • monomialTensorAction id (Sum.elim (d ∘ .inl) (d ∘ .inl)) fun a => x * pluckerVector₂ T (Sum.map a (cond t .inl .inr)))
    (fun t a => by
      have : z b.1 b.2.1 * V.subtype (pluckerVector₂ U (Sum.map a (cond t .inl .inr))) ∈ V := V.mul_mem _ _ (le (hz _ _)) (Subtype.prop _)
      rw [e, mul_assoc, ← eq, Fintype.prod_sum_type] at this
      have s (k : ι ⊕ ι) : k.elim (d ∘ .inl) (d ∘ .inl) = d (.inl (k.elim id id)) := by cases k <;> rfl
      convert this using 1
      cases t <;> simp [monomialTensorAction, slot', slot, d0, s] <;> ring) X a
  rw [tensor_smul, tensor_monomialTensorAction] at this
  convert V.mul_mem _ _ (le hδ) this using 1
  have := left_ne_zero_of_mul (left_ne_zero_of_mul_eq_one dt)
  simp [hw X hX, monomialTensorAction]; field_simp

end ArtinSoluble.L.LagrangianBundles.AlternatingShuffle
