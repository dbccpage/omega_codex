import Gln.ArtinConjecture.SolubleLayers.LinearMethod.GaloisRepresentations.FittingIdeals.QuotientDefs
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Duality.SelmerAtPoints
namespace ArtinSoluble.L.Rep.Frob
open Matrix
variable {p : ℕ} [Fact p.Prime] {K : LimitField p} {B ν m n : Type} [CommRing B] [Fintype ν] [DecidableEq ν] [Fintype m] [Fintype n]
  (𝔭 : Ideal B) [h𝔭 : 𝔭.IsPrime] {M : Type} [AddCommGroup M] [Module B M]

theorem moduleMulVec_smul_one (a : B) (x : ν → M) : mvec (a • 1 : Matrix ν ν B) x = a • x := by
  ext i; simp [mvec, one_apply]

theorem mvec_one_sub_eq_sub (F : Matrix ν ν B) (x : ν → M) : mvec (1 - F) x = x - mvec F x := by
  ext i; simp [mvec, one_apply, sub_smul]

theorem det_smul_eq_zero {F : Matrix ν ν B} {x : ν → M} (h : mvec F x = 0) : F.det • x = 0 := by
  rw [← moduleMulVec_smul_one, ← adjugate_mul, matVec_mul, h]; exact map_zero (matVecLin M _)

theorem exists_coords (D : Matrix m n B) (h : Function.Surjective (mvec (M := 𝔭.ResidueField) D)) {d : ℕ}
    (hd : Fintype.card n = Fintype.card m + d) : ∃ s : Fin d → n, ∃ e ∉ 𝔭,
      ∀ (M : Type) [AddCommGroup M] [Module B M] (x : n → M), mvec D x = 0 → (∀ k, x (s k) = 0) → e • x = 0 := by
  classical
  obtain ⟨a, ha, hdet⟩ : ∃ a : m → n, a.Injective ∧ (D.submatrix id a).det ∉ 𝔭 := by
    obtain ⟨σ, a, ha, hs, hi⟩ := exists_linearIndependent' 𝔭.ResidueField (D.map (algebraMap B 𝔭.ResidueField)).col
    let e := (Pi.basisFun 𝔭.ResidueField m).indexEquiv (.mk hi fun y _ => by
      rw [hs, ← range_mulVecLin]; exact (h y).imp fun x hx => (matVec_map_algebraMap (R' := 𝔭.ResidueField) D x).trans hx)
    refine ⟨a ∘ e, ha.comp e.injective, ?_⟩
    rw [← Ideal.algebraMap_residueField_eq_zero, RingHom.map_det]
    exact ((isUnit_iff_isUnit_det _).1 (linearIndependent_cols_iff_isUnit.1 (hi.comp e e.injective))).ne_zero
  let s : Fin d ≃ ↥(Finset.univ.image a)ᶜ := Fintype.equivOfCardEq (by
    rw [Fintype.card_coe, Finset.card_compl, Finset.card_image_of_injective _ ha]; simp [hd])
  refine ⟨fun k => s k, _, hdet, fun M _ _ x hx hs => ?_⟩
  have h0 (j) (hj : j ∉ Set.range a) : x j = 0 := by simpa using hs (s.symm ⟨j, by simpa using hj⟩)
  have := det_smul_eq_zero (F := D.submatrix id a) (x := x ∘ a) (hx ▸ funext fun i =>
    Fintype.sum_of_injective a ha _ _ (fun j hj => by rw [h0 j hj, smul_zero]) fun _ => rfl)
  ext j
  by_cases hj : j ∈ Set.range a
  · obtain ⟨i, rfl⟩ := hj; exact congrFun this i
  · simp [h0 j hj]

variable [CA.IsCNL B] {ρ : MatRep K.toSubgroup ν B} {S Z : Set (Place p)} (hρ : ρ.IsRep B S)
include hρ

theorem exists_local {v : Place p} {g : K.toSubgroup} (hg : ↑g ∈ v.D) (h1 : (1 - ρ g).det ∉ 𝔭) (h2 : (1 - ρ.tate B g).det ∉ 𝔭) :
    ∃ e ∉ 𝔭, ∀ (M : Type) [AddCommGroup M] [Module B M], ∀ h ∈ ρ.Z1 B S M, ∃ c : Fin (Dual.pDeg K v * Fintype.card ν) → M,
      ∀ (M' : Type) [AddCommGroup M'] [Module B M'] (f : M →ₗ[B] M'), (∀ k, f (c k) = 0) →
        e • (fun g i => f (h g i)) ∈ trivialOn (ρ.tensor M') {v} := by
  obtain ⟨m, n, D, u, u', P, hP, hn⟩ := hρ.exists_presents_local v
  have res {M : Type} [AddCommGroup M] [Module B M] {h} (hh : h ∈ ρ.Z1 B S M) :
      ∃ x, mvec D x = 0 ∧ ∀ (g : K.toSubgroup) (hg : ↑g ∈ v.D), mvec (u ⟨g, hg, g.2⟩) x = h g := by
    obtain ⟨x, hx, e⟩ := (P M).surjOn (IsContCocycle.transport hh (Subgroup.inclusion inf_le_right)
      (continuous_subtype_val.subtype_mk _) (by simp) .id fun _ _ => rfl)
    exact ⟨x, hx, fun g hg => congrFun e ⟨g, hg, g.2⟩⟩
  have hD : Function.Surjective (D.map (algebraMap B 𝔭.ResidueField)).mulVecLin := by
    have : Function.Injective (Dᵀ.map (algebraMap B 𝔭.ResidueField)).mulVecLin := (injective_iff_map_eq_zero _).2 fun y hy => by
      replace hy := (matVec_map_algebraMap (R' := 𝔭.ResidueField) Dᵀ y).symm.trans hy
      have := det_smul_eq_zero ((mvec_one_sub_eq_sub (ρ.tate B g) _).trans (sub_eq_zero.2 ((hP _).mapsTo hy g hg).symm))
      rw [← algebraMap_smul 𝔭.ResidueField, smul_eq_zero, Ideal.algebraMap_residueField_eq_zero] at this
      exact (hP _).injOn hy (map_zero (matVecLin 𝔭.ResidueField Dᵀ)) ((this.resolve_left h2).trans (map_zero (matVecLin 𝔭.ResidueField u')).symm)
    refine LinearMap.range_eq_top.1 (Submodule.eq_top_of_finrank_eq ?_)
    exact (rank_transpose _).symm.trans (LinearMap.finrank_range_of_inj this)
  have adj {M : Type} [AddCommGroup M] [Module B M] (y : ν → M) :
      cobd (ρ.tensor M) (mvec (1 - ρ g).adjugate y) g = -((1 - ρ g).det • y) := by
    rw [← moduleMulVec_smul_one, ← mul_adjugate, matVec_mul, mvec_one_sub_eq_sub]; simp
  obtain ⟨s, e, he, H⟩ := exists_coords 𝔭 (fromRows D (u ⟨g, hg, g.2⟩)) (d := Dual.pDeg K v * Fintype.card ν) (fun y => by
    obtain ⟨x, hx⟩ := hD (y ∘ .inl)
    replace hx := (matVec_map_algebraMap (R' := 𝔭.ResidueField) D x).symm.trans hx
    obtain ⟨z, hz, e⟩ := res (hρ.cobd (mvec (1 - ρ g).adjugate
      ((algebraMap B 𝔭.ResidueField (1 - ρ g).det)⁻¹ • (mvec (u ⟨g, hg, g.2⟩) x - y ∘ .inr))))
    specialize e g hg
    rw [adj, ← algebraMap_smul 𝔭.ResidueField, smul_inv_smul₀ (mt Ideal.algebraMap_residueField_eq_zero.1 h1)] at e
    refine ⟨x + z, (map_add (matVecLin _ _) x z).trans (funext ?_)⟩
    rintro (i | i)
    · change mvec D x i + mvec D z i = _; simp [hx, hz]
    · change mvec (u _) x i + mvec (u _) z i = _; simp [e]) (by simp [hn]; ring)
  refine ⟨_, h𝔭.mul_notMem he h1, fun M _ _ h hh => ?_⟩
  obtain ⟨y, hy⟩ : ∃ y, cobd (ρ.tensor M) y g = _ := ⟨_, adj (h g)⟩
  obtain ⟨x, hx, hu⟩ := res (add_mem (Submodule.smul_mem _ (1 - ρ g).det hh) (hρ.cobd y))
  refine ⟨x ∘ s, fun M' _ _ f hf => ?_⟩
  have h0 := H M' (fun j => f (x j)) (funext fun i => by
    rw [← map_matVec, Pi.zero_apply, ← f.map_zero]; congr 1
    rcases i with i | i
    · exact congrFun hx i
    · exact congrFun ((hu g hg).trans (c := 0) (by rw [Pi.add_apply, hy]; simp)) i) hf
  rintro _ rfl
  refine ⟨-(e • fun i => f (y i)), fun d hd => funext fun i => ?_⟩
  have := congrArg (matVecLin M' (u ⟨d, hd, d.2⟩) · i) h0
  rw [map_neg, map_smul]
  simp only [map_smul, map_zero, matVecLin_apply, Pi.smul_apply, ← map_matVec, hu d hd, Pi.add_apply, cobd_apply, Pi.sub_apply, map_add,
    map_sub, Pi.zero_apply, Pi.neg_apply, MatRep.tensor_apply] at this ⊢
  linear_combination (norm := module) this

theorem exists_katz {E : ImagQuad p} (hZ : IsBalanced E K S Z)
    (h : ∀ v ∈ Z, ∃ g : K.toSubgroup, ↑g ∈ v.D ∧ (1 - ρ g).det ∉ 𝔭 ∧ (1 - ρ.tate B g).det ∉ 𝔭) :
    ∃ e ∉ 𝔭, ∀ {C ι : Type} [CommRing C] [Algebra B C] [Fintype ι] [DecidableEq ι] {N N' : Submodule C (ι → C)} {I},
      Realises B (ρ.base C) S N N' → FittLe N (Fintype.card ν * (K.toSubgroup.index / 2)) I →
        algebraMap B C (e * ρ.selmerDetGenerator B S Z) ∈ I := by
  obtain ⟨k, v, hv⟩ := hZ.isPrimeSet.exists_reps
  choose g hg h1 h2 using fun i => h _ (hv.mem i)
  choose e he H using fun i => exists_local 𝔭 hρ (hg i) (h1 i) (h2 i)
  obtain ⟨ε, hε, hdvd⟩ : ∃ ε ∉ 𝔭, ∀ i, e i ∣ ε :=
    ⟨∏ i, e i, 𝔭.primeCompl.prod_mem fun i _ => he i, fun i => Finset.dvd_prod_of_mem _ (Finset.mem_univ i)⟩
  obtain ⟨_, n, _, u, _, P, -⟩ := hρ.exists_presents_Z1 (E.complex.mono hZ.le) hZ.level
  obtain ⟨_, D, u', _, P', -⟩ := hρ.exists_square hZ
  refine ⟨ε ^ n, 𝔭.primeCompl.pow_mem hε n, ?_⟩
  rintro C ι _ _ _ _ N N' I ⟨h, hh, inj⟩ hI
  replace hh : h ∈ ρ.Z1 B S _ := isContCocycle_base.1 hh
  choose c hc using fun i => H i _ h hh
  obtain ⟨T, _, _, _, _, f, hf, hfc, hT⟩ : ∃ (T : Type) (_ : AddCommGroup T) (_ : Module C T) (_ : Module B T) (_ : IsScalarTower B C T)
      (f : (ι → C) ⧸ N →ₗ[C] T), Function.Surjective f ∧ (∀ i k, f (c i k) = 0) ∧ fitt C T ≤ I := by
    let σ : Fin (Fintype.card ν * (K.toSubgroup.index / 2)) ≃ Σ i, Fin (Dual.pDeg K (v i) * Fintype.card ν) :=
      Fintype.equivOfCardEq (by rw [← Selmer.sum_pDeg_balanced hZ hv, mul_comm]; simp [Finset.sum_mul])
    choose t ht using fun a : Σ i, Fin (Dual.pDeg K (v i) * Fintype.card ν) => N.mkQ_surjective (c a.1 a.2)
    refine ⟨(ι → C) ⧸ N ⊔ .span C (.range (t ∘ σ)), _, _, inferInstance, inferInstance, Submodule.factor le_sup_left,
      Submodule.factor_surjective _, fun i k => ?_, (fitt_le_iff_of_surjective (Submodule.mkQ_surjective _)).2 fun A hA =>
        hI _ A fun i => (Submodule.Quotient.mk_eq_zero _).1 (hA i)⟩
    rw [← ht ⟨i, k⟩]
    exact (Submodule.Quotient.mk_eq_zero _).2 (Submodule.mem_sup_right (Submodule.subset_span ⟨σ.symm ⟨i, k⟩, by simp⟩))
  have hh' : (fun g i => f (h g i)) ∈ ρ.Z1 B S T :=
    IsContCocycle.map hh ((f.restrictScalars B).compLeft ν) fun _ _ => funext (map_matVec (f.restrictScalars B) _ _)
  have triv (i) : ε • (fun g i => f (h g i)) ∈ trivialOn (ρ.tensor T) {v i} := by
    obtain ⟨a, rfl⟩ := hdvd i
    rw [mul_comm, mul_smul]; exact Submodule.smul_mem _ _ (hc i T (f.restrictScalars B) (hfc i))
  choose z hz using fun i => triv i _ rfl
  obtain ⟨b, hb, hbv⟩ := IsContCocycle.exists_symbol (Submodule.smul_mem _ ε hh') hρ.cobd (Selmer.mem_iff_of_reps hv hZ.stable)
    (fun i j g => hv.inj i j g g.2) z hz
  obtain ⟨y, hy, rfl⟩ := (P' T).surjOn hb
  obtain ⟨x, -, hx⟩ := (P _).surjOn hh
  have kill {T σ : Type} [AddCommGroup T] [Module C T] [Module B T] [IsScalarTower B C T] [Fintype σ] (x : σ → T) (U : Matrix ν σ B) (i) :
      (Submodule.span C (.range x)).mkQ (mvec U x i) = 0 :=
    (Submodule.Quotient.mk_eq_zero _).2 (sum_mem fun j _ => Submodule.smul_of_tower_mem _ _ (Submodule.subset_span ⟨j, rfl⟩))
  have gen : Submodule.span C (.range x) = ⊤ := by
    rw [← Submodule.ker_mkQ (.span C _), LinearMap.ker_eq_top]
    exact (inj _ _).1 ⟨0, by ext g i; rw [← hx, kill, map_zero]; rfl⟩
  let q := (Submodule.span C (.range y)).mkQ
  have ann : ε • q ∘ₗ f = 0 := by
    obtain ⟨w, hw⟩ := E.nonempty_Pbar
    obtain ⟨i, -⟩ := hv.surj w (hZ.lower hw)
    refine (inj _ _).1 ⟨fun a => q (z i a), funext₂ fun g a => ?_⟩
    have := (congrArg (fun s => q (s a)) (hbv i i g)).symm.trans (kill y _ a)
    rw [Pi.sub_apply, map_sub, sub_eq_zero, Pi.sub_apply, map_sub] at this
    rw [cobd_apply, MatRep.base_tensor]
    exact (this.trans (congrArg (· - _) (map_matVec (q.restrictScalars B) _ _ _))).symm
  have m1 := det_mem_fitt (R := C) (x := (q ∘ₗ f) ∘ x) (by
    rw [Set.range_comp, Submodule.span_image, gen, Submodule.map_top, LinearMap.range_eq_top]
    exact (Submodule.mkQ_surjective _).comp hf) (algebraMap B C ε • 1) fun i =>
      (congrFun (moduleMulVec_smul_one _ _) i).trans (by rw [algebraMap_smul]; exact LinearMap.congr_fun ann (x i))
  have m2 := hT (Selmer.det_mul_fitt_le (D.map (algebraMap B C)) y ((matVec_map_algebraMap D y).trans hy)
    (Ideal.mul_mem_mul (Ideal.mem_span_singleton_self _) m1))
  refine Ideal.mem_of_dvd _ (map_dvd _ (mul_dvd_mul_left _ (Ideal.span_singleton_le_span_singleton.1
    ((hρ.span_selDet hZ).trans P'.symbolIdeal_eq).le))) ?_
  rw [det_smul, det_one, mul_one, Fintype.card_fin, mul_comm] at m2
  rwa [map_mul, map_pow, RingHom.map_det]

end ArtinSoluble.L.Rep.Frob
