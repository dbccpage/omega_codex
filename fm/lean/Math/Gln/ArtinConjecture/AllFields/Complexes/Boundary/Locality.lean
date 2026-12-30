import Gln.ArtinConjecture.AllFields.Complexes.Boundary.Locality.AbstractLocality
import Gln.ArtinConjecture.AllFields.Complexes.ZetaOperator.KroneckerKernel
noncomputable section
open scoped Classical
open Function Topology
namespace ArtinAllFields.Bd.Loc
open Matrix ArtinAllFields.Cx Lc AffPar
open Kron (IsTest kuhn act sumVec pt)
open Ch (vanish)
attribute [-simp] coe_units_inv
variable {p g : ℕ} [Fact p.Prime] {K J J₂ J' R Q : Type} [Field K] [NumberField K] [Fintype J] [DecidableEq J] [Fintype J₂] [DecidableEq J₂]
  [Fintype J'] [DecidableEq J'] [CommRing R] [Algebra ℤ_[p] R] [AddCommGroup Q] [TopologicalSpace Q] {X : Side p K}

variable (R X) in
abbrev chi : Kˣ →* R := (Units.coeHom R).comp ((eps p X.P R).comp princ)

theorem deg_ne (X : Side p K) : deg K ≠ 0 := by
  have := X.totallyComplex
  have := NumberField.IsTotallyComplex.finrank K
  have := Module.finrank_pos (R := ℚ) (M := K)
  have := NumberField.InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces K
  unfold deg; omega

section
variable {e : J₂ ⊕ J' ≃ J} {lo : Set J'}

theorem exists_orientationCharacter (γ : Par K e lo) : ∃ A : GL J' (Af K), (∀ x, A.val *ᵥ x - x ∈ fibre X.P lo) ∧ (∀ x ∈ fibre X.P lo, act X.P (out γ) x = A.val *ᵥ x) ∧
    (eps p .univ ℤ_[p] A.det⁻¹).val = chi ℤ_[p] X (out γ).det := by
  let r (S : Set J') (M : Matrix J' J' K) : Matrix J' J' K := of fun i j => if i ∈ S then M i j else (1 : Matrix J' J' K) i j
  have z (γ : Par K e lo) (i j) (h : ¬ (i ∈ lo ↔ j ∈ lo)) : (out γ).val i j = 0 := (outerBlocks_apply i j).trans (if_neg h)
  have z' := z γ⁻¹
  replace z := z γ
  rw [map_inv] at z'
  have mem (x) := out_mem X.P γ (q := x)
  generalize out γ = δ at z z' mem
  have k₁ : r lo δ.val * r lo δ⁻¹.val = 1 := Matrix.ext fun i j => by
    by_cases h : i ∈ lo
    · rw [← δ.mul_inv]; exact Finset.sum_congr rfl fun k _ => by by_cases l : k ∈ lo <;> simp [r, h, l, z]
    · simp [r, mul_apply, h, one_apply (i := i), -mul_ite]
  have k₂ : (r loᶜ δ⁻¹.valᵀ)ᵀ * δ.val = r lo δ.val := by
    rw [show (r loᶜ δ⁻¹.valᵀ)ᵀ = r loᶜ δ⁻¹.val by ext i j; have := z' i j; simp [r, one_apply]; grind]
    ext i j; rw [mul_apply]; by_cases h : i ∈ lo <;> simp [r, h, ← mul_apply]
  obtain ⟨b, hb⟩ := IsUnit.of_mul_eq_one _ k₁
  obtain ⟨a, ha⟩ := (isUnit_transpose _).1 ((Units.isUnit_mul_units _ δ).1 ⟨b, hb.trans k₂.symm⟩)
  let f := GeneralLinearGroup.map (n := J') (algebraMap K (Af K))
  have val (x i) : ((mix X.P (f a, f b)).val *ᵥ x) i = idem X.P * (if i ∈ lo then x i else act X.P δ x i) +
      idem X.Pᶜ * if i ∈ lo then act X.P δ x i else x i := by
    rw [val_mix, add_mulVec, smul_mulVec, smul_mulVec]
    by_cases h : i ∈ lo <;> simp [h, Kron.act_x, Kron.act_l, Kron.pair, mulVec, dotProduct, f, ha, hb, r, one_apply]
  refine ⟨mix X.P (f a, f b), fun x => ⟨fun i h => ?_, fun i h => ?_⟩, fun x m => funext fun i => ?_, congrArg Units.val ?_⟩
  iterate 2 simp [val, h, mul_sub, mul_add, ← mul_assoc]
  · refine Kron.ext_idem X.P ?_ ?_ <;> by_cases h : i ∈ lo <;> simp [val, h, mul_add, ← mul_assoc, m.1, m.2, (mem x m).1, (mem x m).2]
  have d : GeneralLinearGroup.det b = GeneralLinearGroup.det a * δ.det := Units.ext (by simp [hb, ← k₂, ha])
  have dm (x y : GL J' (Af K)) : GeneralLinearGroup.det (mix X.P (x, y)) = mix X.P (x.det, y.det) := idele_ext fun v => Units.ext <| by
    rw [evalUnits_mix, val_evalUnits, GeneralLinearGroup.val_det_apply, RingHom.map_det, val_mix, map_add]
    by_cases h : v ∈ X.P <;> simp [map_idem_smul, h, val_evalUnits, RingHom.map_det]
  have ep (T x) : eps (K := K) p .univ ℤ_[p] (part T x) = eps p T ℤ_[p] x := by simp only [eps, MonoidHom.comp_apply, part_univ]
  have df (x) : (f x).det = princ x.det := GeneralLinearGroup.map_det _ _
  have pr := eps_princ (p := p) (R := ℤ_[p]) X.P (GeneralLinearGroup.det b)
  rw [dm, mix_eq, map_inv, map_mul, ep, ep, df, df, eq_inv_of_mul_eq_one_right pr, d]
  simp

variable (g e lo) in
def HasPeriods (κ : X.KroneckerData R) (j : Q →+ J' → Af K) (T : List (GL J K) → (J₂ → Af K) → Set Q → R) (u : R) : Prop :=
  ∀ y (t : Fin g → Kron.Rat K J') (ν : Finset (Fin g) → GL J K) U, IsTest .univ U →
    (∀ i, t i ∈ Kron.along (vanish K K loᶜ) ∧ (pt X.P (t i) + ·) '' U = U) →
    (∀ I, IsUni e lo (ν I) ∧ act X.P (ν I) (sumVec e (y, 0)) = sumVec e (y, pt X.P (∑ i ∈ I, t i))) →
    kuhn (T · y (j ⁻¹' U)) ν = u * kuhn (κ.c J' · U) fun I => ((1, vanish K K loᶜ), ∑ i ∈ I, t i)

namespace Model
variable {H : Type} [IsTopologicalAddGroup Q] [T2Space Q] [Group H] [DistribMulAction H Q] [ContinuousConstSMul H Q] [TopologicalSpace H]
  (M : Model Q H X.P (chi R X) e lo) {tr : List (Q × H) → Set Q → R} {κ : X.KroneckerData R}

theorem fr_uni {ν : GL J K} (u : IsUni e lo ν) {y q} (h : act X.P ν (sumVec e (y, 0)) = sumVec e (y, M.j q)) : M.bun.fr y (ofPar (ret _ ν)) = (q, 1) := by
  lift ν to Par K e lo using fun i j l => (u i j l.le).trans (if_neg (by rintro rfl; exact l.false))
  have m : mid ν = 1 := Units.ext (Matrix.ext fun i j => (u _ _ (by simp)).trans (by simp [one_apply]))
  rw [ret_val]
  rw [act_tri X.P ν y (zero_mem _)] at h
  refine Prod.ext (M.emb.injective ?_) ((M.lin_eq ν 1 (Units.ext (Matrix.ext fun i j => if_ctx_congr .rfl (fun l => u _ _ l.ge) fun _ => rfl))).trans M.lin.map_one)
  simpa [AffineBundleData.fr, bun, j_σ, m] using congrArg Prod.snd ((homeo_sumVec K e).injective h)

theorem hasPeriods {u} (h : M.Periods g κ tr u) : HasPeriods g e lo κ M.j (M.trace tr) u := fun y t ν U hU fix hν => by
  choose v hv using fun i => M.range.ge (pt_mem X.P (fix i).1)
  refine (Kron.kuhn_map _ _ (tr · _)).trans (.trans (congrArg _ (funext fun I => M.fr_uni (hν I).1 ?_)) (h t v U hU fix hv))
  simp only [(hν I).2, map_sum, hv]
  exact congrArg (sumVec e ⟨y, ·⟩) (map_sum (Kron.ptHom X.P) t I)

theorem exists_period {u} (h : M.Periods g κ tr u) (hg : g = Fintype.card J' * deg K) : ∃ k, (p : R) ∣ k - 1 ∧ Period g tr (u * k) := by
  obtain ⟨t, U, hU, fix, k⟩ := hg ▸ Zeta.monic κ (vanish K K loᶜ)
  choose v hv using fun i => M.range.ge (pt_mem X.P (fix i).1)
  refine ⟨_, k, v, _, test_pre M.closed hU, fun i => ?_, h t v U hU fix hv⟩
  ext q
  simpa [hv] using Set.ext_iff.1 (fix i).2 (M.j q)

theorem trace_eqv {P} {χ : Kˣ →* R} (M : Model Q H P χ e lo) (h : IsTr g M.χ' tr) {γ γ₂} (k : IsTri e lo γ γ₂) (s : List _) (y) {U} (t : IsTest .univ U) :
    χ γ.det * alongFib e M.j (M.trace tr) (s.map (γ * ·)) (act P γ '' U) (act P γ₂ y) = χ γ₂.det * alongFib e M.j (M.trace tr) s U y := by
  obtain ⟨γ, rfl, rfl⟩ := k.exists
  have := AffineBundleData.along_eqv h M.amb (fun δ => ofPar (ret _ δ)) s (ofPar γ) y t
  rw [χ_eq, show M.amb.act (ofPar γ) = act P γ by ext1; simp [amb], show M.bun.act (ofPar γ) = act P (mid γ) from rfl,
    show M.bun.χ (ofPar γ) = χ (mid γ).det from rfl] at this
  simp only [alongFib, trace, List.map_map, comp_def, ret_mul, map_mul]
  exact this

theorem fr_ofPar {P} {χ : Kˣ →* R} (M : Model Q H P χ e lo) (γ y) : M.bun.fr y (ofPar γ) = (M.σ (ofPar γ) (act P (mid γ⁻¹) y), M.lin γ) := (rfl)

theorem isFibTrace [NeZero g] {ε : Q →+ Fin g → ℚ_[p]} (h : IsTr g M.χ' tr) (ad : IsAdic p ε) (nil : IsNilpotent (p : R)) {u : ℤˣ}
    (per : M.Periods g κ tr (u : ℤ)) (hg : g = Fintype.card J' * deg K) (w : Q → Q) (hw : ∀ q, M.j (w q) = idem (wild p K) • M.j q)
    (w₁ : ∀ s, tr (List.map (Prod.map w id) s) = tr s) (w₂ : ∀ s U x, IsTest .univ U → w x = 0 → tr s ((x + ·) '' U) = tr s U) :
    IsFibTrace p X.P (chi R X) e lo g M.j (M.trace tr) where
  deg _ l := funext fun _ => h.deg _ (by simpa)
  dist _ _ := h.dist _
  smooth s _ := AffineBundleData.fr_smooth (B := M.bun) h _ s
  closed s _ V t := (ArtinSoluble.Z.K.cob_map _ (tr · V) s).symm.trans (h.closed _ V t)
  tame s y V z t k := by
    rw [trace, trace, w₂ _ V z t (M.emb.injective (by rw [hw, k, map_zero])), ← w₁, eq_comm, ← w₁, List.map_map, List.map_map]
    have k (γ y) : w (M.σ (ofPar γ) (idem (wild p K) • y)) = w (M.σ (ofPar γ) y) := M.emb.injective (by simp [hw, j_σ, shear_smul, smul_smul])
    simp only [comp_def, fr_ofPar, Prod.map_apply, Kron.act_smul, k]
  eqv _ _ k s y _ _ := M.trace_eqv h k s y
  monic N _ π ν y de un ac m := by
    obtain ⟨k, dv, per⟩ := M.exists_period per hg
    obtain ⟨t, V, lat, mem, eq⟩ := h.period ad nil per de (m * u)
    refine ⟨t, V, lat, mem, ?_⟩
    simp only [trace, Kron.kuhn_map _ _ (tr · V), M.fr_uni (un _) (ac _), map_sum, eq]
    convert dv.mul_left (m : R) using 1
    rcases Int.units_eq_one_or u with rfl | rfl <;> simp [mul_sub]

end Model

theorem IsFibTrace.comp {Q' : Type} [AddCommGroup Q'] [TopologicalSpace Q'] {P χ} {j : Q →+ J' → Af K} {T : _ → _ → _ → R}
    (h : IsFibTrace p P χ e lo g j T) (φ : Q' →+ Q) (o : IsHomeomorph φ) : IsFibTrace p P χ e lo g (j.comp φ) (fun s y V => T s y (φ '' V)) ∧
      alongFib e (j.comp φ) (fun s y V => T s y (φ '' V)) = alongFib e j T := by
  have a : alongFib e (j.comp φ) (fun s y V => T s y (φ '' V)) = alongFib e j T := by
    ext s U y; exact congrArg (T s y) (o.surjective.image_preimage {q | sumVec e (y, j q) ∈ U})
  refine ⟨⟨fun s l => by rw [h.deg s l]; rfl, fun s y => dist_image o (h.dist s y), fun s V t => h.smooth s _ (test_image o t),
    fun s y V t => h.closed s y _ (test_image o t), fun s y V z t k => ?_, a ▸ h.eqv, fun N _ π ν y de un ac m => ?_⟩, a⟩
  · simpa only [Set.image_image, map_add] using h.tame s y _ (φ z) (test_image o t) k
  · obtain ⟨t, V, lat, mem, eq⟩ := h.monic N (φ.comp π) ν y (o.surjective.denseRange.comp de o.continuous) un ac m
    exact ⟨t, V.comap φ, test_pre o.isClosedEmbedding lat, mem, by rwa [AddSubgroup.coe_comap, o.surjective.image_preimage]⟩
end

variable [Nonempty J']

theorem locality' (κ : X.KroneckerData R) (nil : IsNilpotent (p : R)) (e : J₂ ⊕ J' ≃ J) (lo : Set J') (hg : g = Fintype.card J' * deg K)
    (j : Q →+ J' → Af K) (emb : IsEmbedding j) (range : Set.range j = fibre X.P lo) :
    ∃ T, IsFibTrace p X.P (chi R X) e lo g j T ∧ (triSite X.P (chi R X) e lo).IsExact (defect e lo g j T (κ.c J) (κ.c J₂)) ∧
      ∃ u : ℤˣ, HasPeriods g e lo κ j T (u : ℤ) := by
  have : NeZero g := ⟨hg ▸ mul_ne_zero Fintype.card_ne_zero (deg_ne X)⟩
  let H := (out : Par K e lo →* _).range
  let _ : TopologicalSpace H := ⊥
  have : DiscreteTopology H := ⟨rfl⟩
  let _ : DistribMulAction H (fibre X.P lo) :=
    { smul γ q := ⟨act X.P γ q, by obtain ⟨_, γ, rfl⟩ := γ; exact out_mem _ γ q.2⟩
      one_smul q := Subtype.ext (Kron.act_one X.P q.1)
      mul_smul γ δ q := Subtype.ext (Kron.act_mul X.P γ.1 δ q)
      smul_zero γ := Subtype.ext (Kron.act_zero X.P γ.1)
      smul_add γ q r := Subtype.ext (Kron.act_add X.P γ.1 q r) }
  have : ContinuousSMul H (fibre X.P lo) :=
    ⟨continuous_prod_of_discrete_left.2 fun γ => ((Kron.continuous_act X.P γ.1).comp continuous_subtype_val).subtype_mk _⟩
  obtain ⟨ε, ad, ker, ori⟩ := exists_adic (p := p) (g := g) _ (fibre X.P lo) (fun _ => mem_fibre _)
    (hg.trans (Finset.sum_const_nat fun j _ => by split_ifs; exacts [X.sum_locDeg.2, X.sum_locDeg.1]).symm)
  let χ : H →* ℤ_[p] := (chi _ X).comp (GeneralLinearGroup.det.comp H.subtype)
  let w := DistribSMul.toAddMonoidHom (fibre X.P lo) (idem (wild p K))
  obtain ⟨tr, h, per, w₁, w₂⟩ := exists_isTr ad nil χ (by
    rintro ⟨_, γ, rfl⟩
    obtain ⟨A, a, b, c⟩ := exists_orientationCharacter (X := X) γ
    exact (congrArg _ c).mp (ori A _ a fun x => b x x.2)) w (continuous_const_smul (idem (wild p K))) (fun x => by simp [w, smul_smul])
    (fun γ x => Subtype.ext (Kron.act_smul X.P γ.1 x _).symm) fun x => (ker x).2
  let M : Model (fibre X.P lo) H X.P (chi R X) e lo := ⟨(Submodule.subtype _).toAddMonoidHom, .subtypeVal, Subtype.range_val, out.rangeRestrict,
    (algebraMap ℤ_[p] R).toMonoidHom.comp χ, fun _ _ => rfl, fun _ _ h => Subtype.ext h, fun _ => (EpsilonCharacter.val_eps _ _).symm⟩
  obtain ⟨r, u, pe, ex⟩ := M.locality κ h ad nil per hg
  let φ : Q →+ fibre X.P lo := j.codRestrict _ fun q => range.le ⟨q, rfl⟩
  have o : IsHomeomorph φ := isHomeomorph_iff_isEmbedding_surjective.2 ⟨IsEmbedding.subtypeVal.of_comp_iff.1 emb,
    fun q => (range.ge q.2).imp fun _ h => Subtype.ext h⟩
  obtain ⟨T, al⟩ := (M.isFibTrace (h.mul r) ad nil pe hg w (fun _ => rfl) (fun s => by rw [w₁]) fun s U x t z => by rw [w₂ s U x t z]).comp φ o
  rw [show j = M.j.comp φ from rfl]
  refine ⟨_, T, by unfold defect; rwa [al], u, ?_⟩
  simpa only [HasPeriods, AddMonoidHom.coe_comp, Set.preimage_comp, o.surjective.image_preimage] using M.hasPeriods pe

theorem locality (κ : X.KroneckerData R) (nil : IsNilpotent (p : R)) (e : J₂ ⊕ J' ≃ J) (lo : Set J') (hg : g = Fintype.card J' * deg K)
    (j : Q →+ J' → Af K) (emb : Topology.IsEmbedding j) (range : Set.range j = fibre X.P lo) :
    ∃ T, IsFibTrace p X.P ((Units.coeHom R).comp ((eps p X.P R).comp princ)) e lo g j T ∧
      (triSite X.P ((Units.coeHom R).comp ((eps p X.P R).comp princ)) e lo).IsExact (defect e lo g j T (κ.c J) (κ.c J₂)) :=
  (locality' κ nil e lo hg j emb range).imp fun _ h => ⟨h.1, h.2.1⟩

end ArtinAllFields.Bd.Loc
