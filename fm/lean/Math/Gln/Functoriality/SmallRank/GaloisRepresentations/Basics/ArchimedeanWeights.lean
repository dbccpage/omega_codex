import Gln.Functoriality.SmallRank.AutomorphicForms.Definitions.HypothesisBundles
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspidalBasics.FieldIsomorphismTransport
import Gln.Functoriality.SmallRank.AutomorphicForms.LocalComponents.RealStandardModules
open NumberField Matrix
open scoped Classical
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace AutomorphicRepresentationsGL.GaloisRepresentationBasics
open SymmetricPowerDeduction.Loc
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
lemma res_dual (φ) : restrictRealParameterToComplex (dualP (l := WeilDeligneTheory.locR) φ) = (restrictRealParameterToComplex φ).map fun a => (-a.1, -a.2) := by
  simp only [restrictRealParameterToComplex, dualP, Multiset.bind_map, Multiset.map_bind]
  refine Multiset.bind_congr fun a _ => ?_
  rcases a with ⟨c | c, x⟩
  · simp [WeilDeligneTheory.locR, SymmetricPowerDeduction.RI.dual]; ring
  · simp only [WeilDeligneTheory.locR, SymmetricPowerDeduction.RI.dual, Sum.map_inr, Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
      neg_neg]
    rw [← Multiset.insert_eq_cons, ← Multiset.insert_eq_cons, Multiset.pair_comm]
    congr 2 <;> (push_cast; ring)
lemma res_sym (φ) : (restrictRealParameterToComplex φ).map (fun a => (-a.1, a.2)) = restrictRealParameterToComplex φ := by
  simp only [restrictRealParameterToComplex, Multiset.map_bind]
  refine Multiset.bind_congr fun a _ => ?_
  rcases a with ⟨c | c, x⟩
  · simp
  · simpa using Multiset.pair_comm _ _
lemma restrict_tensor_param (φ e) (t x : ℝ) : restrictRealParameterToComplex (tenP (l := WeilDeligneTheory.locR) φ {(.inl (e, t), x)}) =
    (restrictRealParameterToComplex φ).map fun a => (a.1, a.2 + (x + t * Complex.I)) := by
  simp only [restrictRealParameterToComplex, tenP, Multiset.bind_assoc, Multiset.map_bind]
  refine Multiset.bind_congr fun a _ => ?_
  rcases a with ⟨c | c, x⟩
  · simp [WeilDeligneTheory.locR, SymmetricPowerDeduction.RI.realWeilTensorDecomposition]; ring
  · simp only [WeilDeligneTheory.locR, SymmetricPowerDeduction.RI.realWeilTensorDecomposition, Multiset.singleton_bind, Multiset.map_singleton, Multiset.insert_eq_cons,
      Multiset.map_cons]
    congr 2 <;> (push_cast; ring)
lemma res_card {H : Type} [Group H] {j : GL (Fin n) ℝ →* H} {V φ} (h : HasRealParameter j V φ) : (restrictRealParameterToComplex φ).card = n := by
  obtain ⟨β, a, -, h, -, rfl, -⟩ := h
  rw [restrictRealParameterToComplex, Multiset.card_bind, Multiset.map_map, ← Finset.sum_eq_multiset_sum]
  conv_rhs => rw [← Fintype.card_fin n, ← Fintype.card_congr (Equiv.sigmaFiberEquiv β.blk), Fintype.card_sigma]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [h i, Function.comp, Function.comp]
  rcases a i with ⟨c | c, x⟩ <;> rfl
abbrev conjugateEmbedding₄ (τ : K →+* ℂ) : K →+* ℂ := (starRingEnd ℂ).comp τ
lemma embeddingParam_complex (π : Cusp K (Fin n)) (w : CP K) : π.parameterAtEmbedding (coE w) = π.parC w := by
  have e : InfinitePlace.mk (coE w) = w.1 := InfinitePlace.mk_embedding _
  rw [Cusp.parameterAtEmbedding, dif_neg (e ▸ InfinitePlace.not_isReal_iff_isComplex.2 w.2), if_pos (by rw [e]; rfl)]
  exact congrArg _ (Subtype.ext e)
lemma embeddingParam_conj_complex (π : Cusp K (Fin n)) (w : CP K) :
    π.parameterAtEmbedding (conjugateEmbedding₄ (coE w)) = (π.parC w).map fun a => (-a.1, a.2) := by
  have e : InfinitePlace.mk (conjugateEmbedding₄ (coE w)) = w.1 :=
    (InfinitePlace.mk_conjugate_eq _).trans (InfinitePlace.mk_embedding _)
  have c := InfinitePlace.not_isReal_iff_isComplex.2 w.2
  rw [Cusp.parameterAtEmbedding, dif_neg (e ▸ c), if_neg (by rw [e]; exact fun h => c (InfinitePlace.isReal_iff.2 h))]
  exact congrArg (fun w => (π.parC w).map _) (Subtype.ext e)
lemma emb_cases (τ : K →+* ℂ) : (InfinitePlace.mk τ).IsReal ∨ ∃ w, τ = coE w ∨ τ = conjugateEmbedding₄ (coE w) := by
  refine or_iff_not_imp_left.2 fun h => ⟨⟨_, InfinitePlace.not_isReal_iff_isComplex.1 h⟩, ?_⟩
  rcases InfinitePlace.embedding_mk_eq τ with e | e
  · exact .inl e.symm
  · refine .inr (RingHom.ext fun a => ?_)
    simp [coE, e]
lemma embeddingParam_real (π : Cusp K (Fin n)) {τ : K →+* ℂ} (h) : π.parameterAtEmbedding τ = restrictRealParameterToComplex (π.parR ⟨.mk τ, h⟩) := dif_pos h
lemma embeddingParam_conj (π : Cusp K (Fin n)) (τ) : π.parameterAtEmbedding (conjugateEmbedding₄ τ) = (π.parameterAtEmbedding τ).map fun a => (-a.1, a.2) := by
  rcases emb_cases τ with h | ⟨w, rfl | rfl⟩
  · rw [show conjugateEmbedding₄ τ = τ from InfinitePlace.isReal_mk_iff.1 h, embeddingParam_real π h, res_sym]
  · rw [embeddingParam_complex, embeddingParam_conj_complex]
  · rw [show conjugateEmbedding₄ (conjugateEmbedding₄ (coE w)) = coE w from RingHom.ext fun a => by simp, embeddingParam_complex, embeddingParam_conj_complex]; simp
lemma inf_eq (π : Cusp K (Fin n)) (τ) : π.inf τ = pz (π.parameterAtEmbedding τ) := by
  unfold Cusp.inf Cusp.parameterAtEmbedding
  split_ifs
  · rfl
  · rfl
  · simp [pz, antiholomorphicExponents, sub_eq_add_neg, neg_div]
variable (B : Bas)
include B
lemma embeddingParam_cuspConj (π : Cusp K (Fin n)) (σ : K ≃+* K) (τ) : (π.cj σ).parameterAtEmbedding (τ.comp σ.toRingHom) = π.parameterAtEmbedding τ := by
  have ex := ((B.conj K K σ n).2 π).exists
  obtain ⟨e, h1, h2⟩ : IsConj _ (π.cj σ) π := by rw [Cusp.cj, dif_pos ex]; exact ex.choose_spec
  obtain rfl := h1.eq
  let Θ := (cjE σ : GA K (Fin n) ≃ₜ* GA K (Fin n)).toMulEquiv.toMonoidHom
  have hV : ∀ φ ∈ π.1, φ ∘ Θ ∈ (π.cj σ).1 := fun φ h => h2.ge ⟨φ, h, rfl⟩
  have m : ∀ {𝕜 : Type} [RCLike 𝕜] {j j' : GL (Fin n) 𝕜 →* GA K (Fin n)} {P}, (∀ g, Θ (j' g) = j g) →
      Maps j P π.1 → Maps j' P (π.cj σ).1 := fun h => Loc.maps_aut (MonoidHom.id _) (fun _ => rfl) (fun _ h => h)
    (fun X => ⟨X, fun _ => rfl⟩) Θ (cjE σ).surjective h hV (fun _ h => h) fun _ h => h
  have jc : ∀ w g, Θ (jC (cpE σ w) g) = jC w (GeneralLinearGroup.map (tau σ w) g) := fun w g => by
    refine Prod.ext (Prod.ext rfl (funext fun w' => ?_)) (map_one (GeneralLinearGroup.map (afH σ)))
    show GeneralLinearGroup.map (tau σ w') (Pi.mulSingle (M := fun _ => GL (Fin n) ℂ) (cpE σ w) g (cpE σ w')) =
      Pi.mulSingle (M := fun _ => GL (Fin n) ℂ) w _ w'
    by_cases e : w' = w
    · subst e; simp
    · simp [e]
  have C : ∀ w, (π.cj σ).parameterAtEmbedding ((coE w).comp σ.toRingHom) = π.parameterAtEmbedding (coE w) := fun w => by
    have p := (((B.locInf K n π).2 w).1 _).2 rfl
    have q := ((B.locInf K n (π.cj σ)).2 (cpE σ w)).1
    have t := complexEmbedding_transport σ w
    have j := jc w
    rcases tau_or σ w with h | h <;> rw [h] at t j
    · rw [show (coE w).comp σ.toRingHom = coE (cpE σ w) from RingHom.ext fun a => (t a).symm, embeddingParam_complex, embeddingParam_complex]
      obtain ⟨a, a1, a2, a3⟩ := p
      exact ((q _).1 ⟨a, a1, a2, m j a3⟩).symm
    · rw [show (coE w).comp σ.toRingHom = conjugateEmbedding₄ (coE (cpE σ w)) from RingHom.ext fun a => (t a).symm, embeddingParam_conj_complex, embeddingParam_complex,
        ← (q _).1 (Loc.complexParameter_conj Θ (cjE σ).surjective j hV p)]
      simp
  rcases emb_cases τ with h | ⟨w, rfl | rfl⟩
  · rw [embeddingParam_real π h, embeddingParam_real (τ := τ.comp σ.toRingHom) _ (rpE σ ⟨_, h⟩).2]
    obtain ⟨β, a, ε, a1, a2, a3, a4⟩ := (((B.locInf K n π).1 ⟨_, h⟩).1 _).2 rfl
    refine congrArg _ ((((B.locInf K n (π.cj σ)).1 (rpE σ ⟨_, h⟩)).1 _).1 ⟨β, a, ε, a1, a2, a3, m (fun g => ?_) a4⟩).symm
    refine Prod.ext (Prod.ext (funext fun w' => ?_) (funext fun w' => map_one (GeneralLinearGroup.map (tau σ w'))))
      (map_one (GeneralLinearGroup.map (afH σ)))
    show Pi.mulSingle (M := fun _ => GL (Fin n) ℝ) (rpE σ ⟨_, h⟩) g (rpE σ w') =
      Pi.mulSingle (M := fun _ => GL (Fin n) ℝ) ⟨_, h⟩ g w'
    simp [Pi.mulSingle_apply]
  · exact C w
  · rw [embeddingParam_conj, ← C w, ← embeddingParam_conj]; rfl
lemma embeddingParam_twist (π : Cusp K (Fin n)) (χ : Hecke K) (z : ℂ)
    (hR : ∀ w, ∃ e : Bool, ∀ y : ℝˣ, (χ.χ (adelicDet (jR w (GeneralLinearGroup.scalar (Fin 1) y))) : ℂ) = chR e.toNat z y)
    (hC : ∀ w (y : ℂˣ), (χ.χ (adelicDet (jC w (GeneralLinearGroup.scalar (Fin 1) y))) : ℂ) = chC 0 z y) (τ) :
    (π.tw χ).parameterAtEmbedding τ = (π.parameterAtEmbedding τ).map fun a => (a.1, a.2 + z) := by
  have C := fun w => ((B.locInf K n π).2 w).2.2.1 χ 0 z (hC w)
  rcases emb_cases τ with h | ⟨w, rfl | rfl⟩
  · obtain ⟨e, he⟩ := hR ⟨_, h⟩
    rw [embeddingParam_real _ h, embeddingParam_real _ h, ((B.locInf K n π).1 _).2.2.2.1 χ e z.im z.re (by simpa using he), restrict_tensor_param]
    simp
  · simp [embeddingParam_complex, C]
  · simp [embeddingParam_conj_complex, C]
lemma embeddingParam_card (π : Cusp K (Fin n)) (τ) : (π.parameterAtEmbedding τ).card = n := by
  have C : ∀ w, (π.parC w).card = n := fun w => by
    obtain ⟨a, -, e, -⟩ := (((B.locInf K n π).2 w).1 _).2 rfl
    simp [e]
  rcases emb_cases τ with h | ⟨w, rfl | rfl⟩
  · rw [embeddingParam_real _ h]; exact res_card ((((B.locInf K n π).1 _).1 _).2 rfl)
  · simp [embeddingParam_complex, C]
  · simp [embeddingParam_conj_complex, C]
lemma embeddingParam_dual (π : Cusp K (Fin n)) (τ) : π.dual.parameterAtEmbedding τ = (π.parameterAtEmbedding τ).map fun a => (-a.1, -a.2) := by
  rcases emb_cases τ with h | ⟨w, rfl | rfl⟩
  · rw [embeddingParam_real _ h, embeddingParam_real _ h, ((B.locInf K n π).1 _).2.1, res_dual]
  · simp [embeddingParam_complex, ((B.locInf K n π).2 w).2.1]
  · simp [embeddingParam_conj_complex, ((B.locInf K n π).2 w).2.1]
theorem wtOps : T.WtOps := fun K _ _ n π => by
  have wt : ∀ a : Fin n → ℤ, (Finset.univ.val.map fun i => -((a i : ℂ) + rhoB n i)) =
      (Finset.univ.val.map fun i : Fin n => (i : ℤ) - a i - (n - 1)).map fun j : ℤ => (j : ℂ) + ((n : ℂ) - 1) / 2 :=
    fun a => by
      rw [Multiset.map_map]
      refine Multiset.map_congr rfl fun i _ => ?_
      simp only [rhoB, Function.comp]; push_cast; ring
  have inj : Function.Injective fun j : ℤ => (j : ℂ) + ((n : ℂ) - 1) / 2 := fun i j h => by simpa using h
  have sm : ∀ {a : Fin n → ℤ}, Antitone a → StrictMono fun i : Fin n => (i : ℤ) - a i - (n - 1) :=
    fun h i j ij => by have := h ij.le; have : (i : ℕ) < j := ij; simp only; omega
  refine ⟨fun τ => ⟨inf_eq π τ, embeddingParam_card B π τ, embeddingParam_dual B π τ, embeddingParam_conj π τ, fun z => ?_,
    fun σ => embeddingParam_cuspConj B π σ τ⟩, fun a b ha hb => funext fun τ => ?_, fun a ha τ => ⟨fun i j h => ?_, ?_⟩,
    ⟨fun ⟨a, ha⟩ τ => ⟨_, Finset.univ.nodup.map (sm (ha τ).1).injective, (ha τ).2.trans (wt _)⟩, fun h => ?_⟩,
    fun η N N0 hN τ => ?_⟩
  · obtain ⟨χ, hχ⟩ := (B.abs K).1 z
    rw [show π.twAbs z = π.tw χ by simp only [Cusp.twAbs, Cusp.tw, hχ]]
    refine embeddingParam_twist B π χ z (fun w => ⟨false, fun y => ?_⟩) (fun w y => ?_) τ
    · rw [hχ, show abI (adelicDet (jR w (GeneralLinearGroup.scalar (Fin 1) y))) = |(y : ℝ)| by
        simp [ideleNorm_eq_prod, adelicDet, jR, finiteIdelicNorm_one, Pi.mulSingle_apply, apply_ite, apply_ite Units.val]]
      simp [chR]
    · rw [hχ, show abI (adelicDet (jC w (GeneralLinearGroup.scalar (Fin 1) y))) = ‖(y : ℂ)‖ ^ 2 by
        simp [ideleNorm_eq_prod, adelicDet, jC, finiteIdelicNorm_one, Pi.mulSingle_apply, apply_ite, apply_ite Units.val]]
      rw [chC, zpow_zero, one_mul, Complex.ofReal_pow, ← Complex.cpow_natCast,
        ← Complex.cpow_mul _ (by simp [Complex.log_im, Complex.arg_ofReal_of_nonneg, Real.pi_pos])
          (by simp [Complex.log_im, Complex.arg_ofReal_of_nonneg, Real.pi_pos.le])]
      rfl
  · have e := Multiset.map_injective inj (((wt _).symm.trans ((ha τ).2.symm.trans (hb τ).2)).trans (wt _))
    have := ((sm (ha τ).1).range_inj (sm (hb τ).1)).1 (Set.ext fun x => by
      simpa using iff_of_eq (congrArg (x ∈ ·) e))
    exact funext fun i => by have := congrFun this i; beta_reduce at this; omega
  · exact neg_le_neg ((ha τ).1 (Fin.rev_le_rev.2 h))
  · have : π.dual.inf τ = (π.inf τ).map (-·) := by
      simp only [inf_eq, embeddingParam_dual B, pz, Multiset.map_map]
      refine Multiset.map_congr rfl fun a _ => ?_
      simp only [Function.comp]; push_cast; ring
    rw [this, (ha τ).2]
    refine (Loc.map_rev _ _).trans (Multiset.map_congr rfl fun i _ => ?_)
    simp only [rhoB, Fin.val_rev, Nat.cast_sub (show i.val + 1 ≤ n from i.2)]; push_cast; ring
  · choose M h1 h2 using h
    have hc : ∀ τ, (Finset.mk (M τ) (h1 τ)).card = n := fun τ => by
      have := congrArg Multiset.card (h2 τ)
      rw [inf_eq, pz, Multiset.card_map, embeddingParam_card B, Multiset.card_map] at this
      exact this.symm
    let m := fun τ => (Finset.mk (M τ) (h1 τ)).orderEmbOfFin (hc τ)
    refine ⟨fun τ i => i - m τ i - (n - 1), fun τ => ⟨?_, ?_⟩⟩
    · cases n with
      | zero => exact fun i => i.elim0
      | succ n =>
        refine Fin.antitone_iff_succ_le.2 fun i => ?_
        have := (m τ).strictMono (Fin.castSucc_lt_succ (i := i))
        simp only [Fin.val_succ, Fin.val_castSucc]; push_cast; omega
    · rw [wt, h2]
      congr 1
      have := congrArg Finset.val (Finset.map_orderEmbOfFin_univ _ (hc τ))
      exact this.symm.trans ((Finset.map_val _ _).trans (Multiset.map_congr rfl fun i _ => by simp [m]; ring))
  · refine (embeddingParam_twist B π η 0 (fun w => ?_) (fun w y => ?_) τ).trans (by simp)
    · let f : ℝˣ →* ℂˣ := η.χ.comp (adelicDetHom.comp ((jR w).comp (GeneralLinearGroup.scalar (Fin 1))))
      have pos : ∀ y : ℝˣ, 0 < (y : ℝ) → f y = 1 := fun y hy => by
        have : y = Units.mk0 ((y : ℝ) ^ (N : ℝ)⁻¹) (Real.rpow_pos_of_pos hy _).ne' ^ N :=
          Units.ext (by simp [Real.rpow_inv_natCast_pow hy.le N0.ne'])
        rw [this, map_pow]; exact hN _
      have neg : ∀ y : ℝˣ, (y : ℝ) < 0 → f y = f (-1) := fun y hy => by
        rw [← mul_one (f (-1)), ← pos (-y) (by simpa using hy), ← map_mul]; simp
      have : (f (-1) : ℂ) ^ 2 = 1 := by rw [← Units.val_pow_eq_pow_val, ← map_pow]; simp
      rcases sq_eq_one_iff.1 this with e | e
      · refine ⟨false, fun y => show (f y : ℂ) = _ from ?_⟩
        rcases lt_or_gt_of_ne y.ne_zero with h | h
        · simp [chR, neg y h, e]
        · simp [chR, pos y h]
      · refine ⟨true, fun y => show (f y : ℂ) = _ from ?_⟩
        rcases lt_or_gt_of_ne y.ne_zero with h | h
        · simp [chR, neg y h, e, h]
        · simp [chR, pos y h, h]
    · let f : ℂˣ →* ℂˣ := η.χ.comp (adelicDetHom.comp ((jC w).comp (GeneralLinearGroup.scalar (Fin 1))))
      obtain ⟨u, hu⟩ := IsAlgClosed.exists_pow_nat_eq (y : ℂ) N0
      have : y = Units.mk0 u (fun e => y.ne_zero (by rw [← hu, e, zero_pow N0.ne'])) ^ N := Units.ext (by simp [hu])
      have : f y = 1 := by rw [this, map_pow]; exact hN _
      show (f y : ℂ) = _
      simp [this, chC]
end AutomorphicRepresentationsGL.GaloisRepresentationBasics
