import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.GaloisFormsDefs
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Lines.GaloisNumbers
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Selmer.Dimensions
noncomputable section
namespace ArtinSoluble.C.Gal
open Matrix Lines

variable {p : ℕ} [Fact p.Prime] {A R ι σ : Type} [CommRing A] [CA.IsCNL A] [CommRing R] [Algebra A R] [Fintype ι] [DecidableEq ι]
  [Fintype σ] [DecidableEq σ] {K L : LimitField p} {S T Z : Set (Place p)} {z : Place p} {Q : σ → Marked p}
set_option linter.unusedSectionVars false

section Algebra
variable {G I R' n m : Type} [CommRing R'] [Fintype n] [DecidableEq n] [Fintype m] {Δ Δ' : (ι → G) → R}
  {F : Families A R I Unit} {e : G → I}

theorem val_eq (c : G →₀ R) (y : G → R) : val c y = ∑ g ∈ c.support, c g * y g := rfl

theorem app_eq_sum (Δ : (ι → G) → R) (c : ι → G →₀ R) {s : ι → Finset G} (h : ∀ i, (c i).support ⊆ s i) :
    app Δ c = ∑ g ∈ Fintype.piFinset s, (∏ i, c i (g i)) * Δ g :=
  Finset.sum_subset (Fintype.piFinset_subset _ _ h) fun g _ hg => by
    obtain ⟨i, hi⟩ : ∃ i, c i (g i) = 0 := by simpa using hg
    rw [Finset.prod_eq_zero (Finset.mem_univ i) hi, zero_mul]

theorem app_multilinear {M : Type} [AddCommGroup M] [Module R M] (f : MultilinearMap R (fun _ : ι => M) R) (y : G → M)
    (c : ι → G →₀ R) : app (fun g => f fun i => y (g i)) c = f fun i => Finsupp.linearCombination R y (c i) := by
  simp only [app, Finsupp.linearCombination_apply, Finsupp.sum, f.map_sum_finset, f.map_smul_univ, smul_eq_mul]

theorem exists_multilinear (Δ : (ι → G) → R) : ∃ f : MultilinearMap R (fun _ : ι => G →₀ R) R, app Δ = f ∧
    ∀ g, f (fun i => .single (g i) 1) = Δ g := by
  let b := Basis.piTensorProduct fun _ : ι => Finsupp.basisSingleOne (R := R) (ι := G)
  let f := (b.constr R Δ).compMultilinearMap (PiTensorProduct.tprod R)
  have h (g : ι → G) : f (fun i => .single (g i) 1) = Δ g := by
    rw [← b.constr_basis R Δ g, Basis.piTensorProduct_apply]; rfl
  exact ⟨f, funext fun c => by simpa [h, Finsupp.linearCombination_apply] using app_multilinear f (.single · 1) c, h⟩

theorem app_single (g : ι → G) : app Δ (fun i => .single (g i) 1) = Δ g := by
  obtain ⟨f, a, b⟩ := exists_multilinear Δ; rw [a, b]

theorem app_sum {J : ι → Type} [∀ i, Fintype (J i)] (x : ∀ i, J i → R) (b : ∀ i, J i → G →₀ R) :
    app Δ (fun i => ∑ j, x i j • b i j) = ∑ a : ∀ i, J i, (∏ i, x i (a i)) * app Δ fun i => b i (a i) := by
  obtain ⟨f, a, -⟩ := exists_multilinear Δ
  simp only [a, f.map_sum, f.map_smul_univ, smul_eq_mul]

theorem app_app (Δ : (ι ⊕ σ → G) → R) (c : ι → G →₀ R) (l : σ → G →₀ R) :
    app (fun g => app Δ (Sum.elim (fun i => .single (g i) 1) l)) c = app Δ (Sum.elim c l) := by
  obtain ⟨f, a, -⟩ := exists_multilinear Δ
  simpa [a, Finsupp.linearCombination_apply] using app_multilinear
    (LinearMap.compMultilinearMap ⟨⟨fun k => k l, fun _ _ => rfl⟩, fun _ _ => rfl⟩ f.currySum) (.single · 1) c

theorem app_mul (r : R) (c) : app (fun g => r * Δ g) c = r * app Δ c := by
  simp only [app, Finset.mul_sum, mul_left_comm]

theorem map_app (f : R →+* R') (c : ι → G →₀ R) : f (app Δ c) = app (f ∘ Δ) fun i => (c i).mapRange f f.map_zero := by
  rw [app_eq_sum (f ∘ Δ) _ fun i => Finsupp.support_mapRange]; simp [app]

theorem app_det {D : Matrix n (n ⊕ ι) R} (y : G → n ⊕ ι → R) (h : ∀ g, Δ g = (fromRows D (.of fun i => y (g i))).det) (c) :
    app Δ c = (fromRows D (.of fun i => Finsupp.linearCombination R y (c i))).det :=
  funext h ▸ app_multilinear ((detRowAlternating (n := n ⊕ ι) (R := R)).toMultilinearMap.currySum D) y c

theorem row_dot (u : I → Matrix Unit n R) (c : G →₀ R) (x : n → R) :
    Finsupp.linearCombination R (fun g => u (e g) ()) c ⬝ᵥ x = val c fun g => mvec (u (e g)) x () := by
  simp only [val, Finsupp.linearCombination_apply, Finsupp.sum, sum_dotProduct, smul_dotProduct]; rfl

theorem isDet_of [DecidableEq m] {D : Matrix m n R} {u} (P : Presents F D u) (k : m ⊕ ι ≃ n)
    (h : ∀ g, Δ g = ((fromRows D (.of fun i => u (e (g i)) ())).submatrix k.symm id).det) : IsDet F e Δ :=
  ⟨m, inferInstance, inferInstance, _, _, P.reindex (.refl m) k, fun g => by
    rw [h, ← det_submatrix_equiv_self k]; congr 1; ext (i | i) j <;> simp⟩

theorem exists_isDet {a b : ℕ} {D : Matrix (Fin a) (Fin b) R} {u} (P : Presents F D u) (h : a + Fintype.card ι = b) :
    ∃ Δ : (ι → G) → R, IsDet F e Δ := ⟨_, isDet_of P (Fintype.equivOfCardEq (by simpa)) fun _ => rfl⟩

namespace IsDet

theorem factor (h : IsDet F e Δ) (h' : IsDet F e Δ') : ∃ r, ∀ g, Δ' g = r * Δ g := by
  obtain ⟨n, _, _, D, u, P, h⟩ := h
  obtain ⟨n', _, _, D', u', P', h'⟩ := h'
  obtain ⟨y, hy, k : (fun t => mvec (u' t) y) = fun t => mvec (u t) (RowCoker.gen D)⟩ :=
    (P' _).surjOn ((P _).mapsTo (RowCoker.rel D))
  obtain ⟨r, hr⟩ := DetForm.exists_factor_of_span D D' y hy (top_unique (P.span_univ.ge.trans (Submodule.span_le.2 (by
    rintro _ ⟨t, i, rfl⟩
    rw [← RowCoker.matVec_gen, ← congrFun k t]
    exact (Submodule.mem_span_range_iff_exists_fun R).2 ⟨_, rfl⟩))))
  exact ⟨r, fun g => by rw [h, h']; exact hr _ _ (funext fun i => (congrFun₂ k (e (g i)) ()).symm)⟩

theorem unique [IsLocalRing R] (h : IsDet F e Δ) (h' : IsDet F e Δ') : ∃ u : Rˣ, Δ' = fun g => u * Δ g :=
  (DetForm.exists_unit (h.factor h') (h'.factor h)).imp fun _ => funext

theorem alternating (h : IsDet F e Δ) : ∃ f : (G →₀ R) [⋀^ι]→ₗ[R] R, app Δ = f := by
  obtain ⟨f, a, -⟩ := exists_multilinear Δ
  obtain ⟨n, _, _, D, u, -, h⟩ := h
  exact ⟨⟨f, fun c i j k ne => ((congrFun a c).symm.trans (app_det (fun g => u (e g) ()) h c)).trans
    (det_zero_of_row_eq (Sum.inr_injective.ne ne) (by ext; simp [k]))⟩, a⟩

theorem ne_zero_iff [IsDomain R] (h : IsDet F e Δ) (c) :
    app Δ c ≠ 0 ↔ ∀ b ∈ F R, (∀ i, val (c i) (fun g => b (e g) ()) = 0) → b = 0 := by
  obtain ⟨n, _, _, D, u, P, h⟩ := h
  rw [app_det (fun g => u (e g) ()) h, Ne, ← exists_mulVec_eq_zero_iff]
  have u0 : (fun t => mvec (u t) (0 : n ⊕ ι → R)) = 0 := funext fun t => mulVec_zero (u t)
  refine ⟨fun H b hb k => ?_, fun H ⟨x, x0, hx⟩ => ?_⟩
  · obtain ⟨x, hx, rfl⟩ := (P R).surjOn hb
    obtain rfl : x = 0 := by_contra fun x0 => H ⟨x, x0, funext (Sum.rec (congrFun hx) fun i => (row_dot ..).trans (k i))⟩
    exact u0
  · have h1 : mvec D x = 0 := funext fun i => congrFun hx (.inl i)
    exact x0 ((P R).injOn h1 (mulVec_zero D)
      ((H _ ((P R).mapsTo h1) fun i => (row_dot ..).symm.trans (congrFun hx (.inr i))).trans u0.symm))

theorem exists_basis (h : IsDet F e Δ) {c} (hc : IsUnit (app Δ c)) : ∃ b : ι → I → Unit → R, (∀ j, b j ∈ F R) ∧
    (∀ i j, val (c i) (fun g => b j (e g) ()) = (1 : Matrix ι ι R) i j) ∧
    ∀ c', app Δ c' = app Δ c * (Matrix.of fun i j => val (c' i) fun g => b j (e g) ()).det := by
  obtain ⟨n, _, _, D, u, P, h⟩ := h
  simp only [app_det (fun g => u (e g) ()) h] at hc ⊢
  obtain ⟨N, hN⟩ := ((isUnit_iff_isUnit_det _).2 hc).exists_right_inv
  have d := congrArg det hN
  rw [det_mul, det_one] at d
  rw [← fromBlocks_one] at hN
  refine ⟨fun j t => mvec (u t) (N · (.inr j)), fun j => (P R).mapsTo (funext fun i => congrFun₂ hN (.inl i) (.inr j)),
    fun i j => (row_dot ..).symm.trans (congrFun₂ hN (.inr i) (.inr j)), fun c' => ?_⟩
  have k (C : Matrix ι _ R) : (fromRows D C).det * N.det = (C * N.toCols₂).det := by
    rw [← det_mul, show fromRows D C * N = fromBlocks 1 0 (C * N.toCols₁) (C * N.toCols₂) by
      ext (i | i) (j | j)
      exacts [congrFun₂ hN (.inl i) (.inl j), congrFun₂ hN (.inl i) (.inr j), rfl, rfl]]
    simp
  simp only [← row_dot]
  refine Eq.trans ?_ (congrArg _ (k (.of fun i => Finsupp.linearCombination R (fun g => u (e g) ()) (c' i))))
  rw [mul_left_comm, d, mul_one]

theorem ratio (h : IsDet F e Δ) {b : ι → I → Unit → R} (hb : ∀ j, b j ∈ F R) {c} (hc : IsUnit (app Δ c)) [IsDomain R] (c') :
    app Δ c' * (Matrix.of fun i j => val (c i) fun g => b j (e g) ()).det =
      app Δ c * (Matrix.of fun i j => val (c' i) fun g => b j (e g) ()).det := by
  obtain ⟨a, ha, dual, H⟩ := h.exists_basis hc
  obtain ⟨V, hV⟩ : ∃ V : (G →₀ R) → (I → Unit → R) →ₗ[R] R, ∀ c b, val c (fun g => b (e g) ()) = V c b :=
    ⟨fun c => ⟨⟨fun b => val c fun g => b (e g) (), by simp [val_eq, mul_add, Finset.sum_add_distrib]⟩,
      by simp [val_eq, Finset.mul_sum, mul_left_comm]⟩, fun _ _ => rfl⟩
  have z := (h.ne_zero_iff c).1 hc.ne_zero
  simp only [hV] at dual H z ⊢
  rw [H c', mul_assoc, ← det_mul]; congr 2; ext i j
  have := sub_eq_zero.1 (z (b j - ∑ k, V (c k) (b j) • a k)
    (sub_mem (hb j) (sum_mem fun k _ => Submodule.smul_mem _ _ (ha k))) (by simp [dual, Matrix.one_apply]))
  simpa [Matrix.mul_apply, mul_comm] using congr(V (c' i) $this).symm

theorem congr (hR : IsField R) (h : IsDet F e Δ) {c c' : ι → G →₀ R}
    (k : ∀ i, ∀ b ∈ F R, val (c i) (fun g => b (e g) ()) = val (c' i) fun g => b (e g) ()) : app Δ c = app Δ c' := by
  wlog hc : app Δ c' ≠ 0 generalizing c c'
  · exact by_contra fun ne => ne (this (fun i b hb => (k i b hb).symm) (of_not_not hc ▸ ne)).symm
  obtain ⟨b, hb, dual, H⟩ := h.exists_basis (isUnit_iff_exists_inv.2 (hR.mul_inv_cancel hc))
  rw [H c, show Matrix.of (fun i j => val (c i) fun g => b j (e g) ()) = (1 : Matrix ι ι R) from Matrix.ext fun i j => (k i _ (hb j)).trans (dual i j)]; simp

theorem map_of {A' : Type} [CommRing A'] [Algebra A' R'] {F' : Families A' R' I Unit} (h : IsDet F e Δ) (f : R →+* R')
    (H : ∀ (m n : Type) [Fintype n] (D : Matrix m n R) u, Presents F D u → Presents F' (D.map f) fun t => (u t).map f) :
    IsDet F' e (f ∘ Δ) := by
  obtain ⟨n, _, _, D, u, P, h⟩ := h
  exact ⟨n, inferInstance, inferInstance, _, _, H _ _ _ _ P, fun g => by
    rw [Function.comp_apply, h, f.map_det]; congr 1; ext (i | i) j <;> rfl⟩

theorem base_local [Group G] [TopologicalSpace G] {r : MatRep G Unit R} {J} {e : G → G} (h : IsDet (r.cocycleFam A J) e Δ)
    (R' : Type) [CommRing R'] [Algebra A R'] [Algebra R R'] [IsScalarTower A R R'] :
    IsDet ((r.base R').cocycleFam A J) e (algebraMap R R' ∘ Δ) := h.map_of _ fun _ _ _ _ _ P => P.base_cocycle R'

end IsDet
end Algebra

variable {ρ : MatRep K.toSubgroup Unit R} {Δ : (ι → 𝔾 p) → R}

theorem app_line (Δ : (ι ⊕ σ → 𝔾 p) → R) (c) (x y : σ → R) : app Δ (Sum.elim c fun w => line (Q w) (x w) (y w)) =
    ∑ J, num Δ c Q J * ((∏ w ∈ J, x w) * ∏ w ∈ Jᶜ, y w) := by
  obtain ⟨f, a, -⟩ := exists_multilinear Δ
  simp only [num, a]
  refine ((f.currySum c).map_add_univ (fun w => .single (Q w).φ (x w)) fun w => .single (Q w).τ (y w)).trans
    (Finset.sum_congr rfl fun J _ => ?_)
  have := (f.currySum c).map_smul_univ (J.piecewise x y) fun w => .single (if w ∈ J then (Q w).φ else (Q w).τ) 1
  rw [Finset.prod_piecewise, Finset.univ_inter] at this
  refine (congrArg _ (funext fun w => ?_)).trans (this.trans (mul_comm _ _))
  by_cases h : w ∈ J <;> simp [h]

theorem Defect.exists_reps {r} (h : Defect K S Z z r) : (S \ Z).Nonempty ∧
    ∃ (σ : Type) (_ : Fintype σ) (v : σ → Place p), IsReps K Z v ∧ ∑ i, Dual.pDeg K (v i) + r = K.toSubgroup.index / 2 := by
  obtain ⟨n, v, hv, e⟩ := h.count
  have st : IsStable K (Z ∩ pPlaces p) := fun g hg w hw => ⟨h.stable g hg w hw.1, Place.smul_mem_pPlaces.2 hw.2⟩
  obtain ⟨m, u, hu⟩ := (IsPrimeSet.diff ⟨h.stable, h.level.finite.subset (Set.image_mono h.subset)⟩ st).exists_reps
  have reps := Selmer.reps_sum st Set.inter_subset_left hv hu
  have np (i) : u i ∉ pPlaces p := fun k => (hu.mem i).2 ⟨(hu.mem i).1, k⟩
  have sum : ∑ i, Dual.pDeg K (Sum.elim v u i) + r = K.toSubgroup.index / 2 := by
    simpa [Dual.pDeg, np, (hv.mem _).2] using e
  refine ⟨Set.nonempty_of_ssubset (h.subset.ssubset_of_ne ?_), _, _, _, reps, sum⟩
  rintro rfl
  have := K.finiteIndex.1
  rw [Selmer.sum_pDeg_level h.level reps] at sum; omega

theorem Defect.of_balanced {E : ImagQuad p} (h : IsBalanced E K S Z) (hz : z ∈ Z) : Defect K S Z z 0 := by
  have b := IsBalanced.tilde h.le h.level
  obtain ⟨n, v, hv⟩ := b.isPrimeSet.exists_reps
  have e : Z ∩ pPlaces p = E.ConjugatePlaces := Set.ext fun w => ⟨fun k => ⟨k.2, (h.upper k.1).2⟩, fun k => ⟨h.lower k, k.1⟩⟩
  exact ⟨E.complex.mono h.le, h.level, h.stable, fun w k => (h.upper k).1, hz, n, v, e ▸ hv,
    by simpa [Dual.pDeg, (hv.mem _).1] using Selmer.sum_pDeg_balanced b hv⟩

theorem Defect.mono {r} (h : Defect K S Z z r) (hT : IsLevel K T) (hST : S ⊆ T) : Defect K T (Z ∪ T \ S) z r :=
  have e : Z ∩ pPlaces p = (Z ∪ T \ S) ∩ pPlaces p :=
    Set.ext fun _ => and_congr_left fun k => (or_iff_left fun a => a.2 (h.level.pPlaces_subset k)).symm
  ⟨h.complex, hT, fun g hg w => Or.imp (h.stable g hg w) (Selmer.stable_diff hT.stable h.level.stable g hg w),
    Set.union_subset (h.subset.trans hST) fun _ k => k.1, .inl h.mem, e ▸ h.count⟩

theorem exists_isGal (h : Defect K S Z z (Fintype.card ι)) (hρ : ρ.IsRep A S) : ∃ Δ : (ι → 𝔾 p) → R, IsGal A ρ S Z z Δ := by
  obtain ⟨ne, σ, _, v, hv, e⟩ := h.exists_reps
  obtain ⟨m, n, D, u, -, P, -, k⟩ := hρ.exists_presents_dual h.complex h.level h.stable h.subset ⟨z, h.mem⟩ ne hv
  exact exists_isDet P (by simp only [Fintype.card_unique] at k; omega)

theorem exists_isLocDet (hρ : ρ.IsRep A S) {w : Place p} (h : Fintype.card ι = Dual.pDeg K w) :
    ∃ d : (Option ι → _) → R, IsLocDet A (ρ.loc w) d := by
  obtain ⟨m, n, D, u, -, P, -, k⟩ := hρ.exists_presents_local w
  exact exists_isDet P (by simp [k, h, add_comm])

namespace IsDet

theorem selIdeal_eq [IsEmpty ι] (h : IsGal A ρ S Z z Δ) (g) : ρ.selmerDetIdeal A S Z = Ideal.span {Δ g} := by
  obtain ⟨n, _, _, D, u, P, h⟩ := h
  refine (P.reindex (.sumEmpty n ι) (.refl _)).symbolIdeal_eq.trans ?_
  rw [h]; congr 3; ext (i | i) j
  exacts [rfl, isEmptyElim i]

theorem map {A' R' : Type} [CommRing A'] [CA.IsCNL A'] [CommRing R'] [Algebra A' R'] (h : IsGal A ρ S Z z Δ)
    (hS : IsPrimeSet K S) (hZ : IsStable K Z) (hρ : ρ.IsRep A S) (f : R →+* R') (j : A →+* A') [IsLocalHom j]
    (hf : ∀ a, f (algebraMap A R a) = algebraMap A' R' (j a)) : IsGal A' (ρ.map f) S Z z (f ∘ Δ) := by
  algebraize [f, j, f.comp (algebraMap A R)]
  have : IsScalarTower A R R' := .of_algebraMap_eq fun _ => rfl
  have : IsScalarTower A A' R' := .of_algebraMap_eq hf
  exact h.map_of f fun _ _ _ _ _ P => (hρ.base R').presents_H1_extend A' hS hZ (P.base_symbol R')

theorem level (h : IsGal A ρ S Z z Δ) (hS : IsStable K S) (hT : IsStable K T) (hZ : IsStable K Z) (hZS : Z ⊆ S)
    (hST : S ⊆ T) (hz : z ∈ Z) (hρ : ρ.IsRep A S) {v : σ → Place p} (hv : IsReps K (T \ S) v) {φ : σ → K.toSubgroup}
    (hφ : ∀ i, (v i).IsFrob K (φ i)) : IsGal A ρ T (Z ∪ T \ S) z fun g => (∏ i, (1 - ρ (φ i) () ())) * Δ g := by
  obtain ⟨n, _, _, D, u, P, h⟩ := h
  obtain ⟨N, u', P', hu⟩ := Selmer.presents_level hS hT hZ hZS hST ⟨z, hz⟩ hρ hv hφ P
  refine isDet_of P' ((Equiv.sumAssoc ..).trans (((Equiv.refl n).sumCongr (.sumComm ..)).trans (Equiv.sumAssoc ..).symm)) fun g => ?_
  simp only [fun g => hu (z, inK K.toSubgroup g • z) ⟨hz, Lines.stable hZ _ z hz⟩]
  trans (fromBlocks (fromRows D (.of fun i => u (z, inK K.toSubgroup (g i) • z) ())) 0 N (blockDiagonal fun i => 1 - ρ (φ i))).det
  · simp [h, mul_comm]
  · congr 1; ext ((i | i) | i) (j | j) <;> rfl

theorem shrink {ι' : Type} [Fintype ι'] [DecidableEq ι'] (h : IsGal A ρ (S ∪ primes K Q) Z z Δ) (hZ : IsStable K Z) (hz : z ∈ Z)
    (hρ : ρ.IsRep A S) (hQ : IsNew K S Q) (k : ι ≃ ι' ⊕ σ) :
    IsGal A ρ S Z z fun g => Δ (Sum.elim g (fun w => (Q w).τ) ∘ k) := by
  obtain ⟨n, _, _, D, u, P, h⟩ := h
  have st := Lines.stable hZ
  refine isDet_of (D := fromRows D (.of fun w => u (z, inK K.toSubgroup (Q w).τ • z) ())) (u := u) (fun N _ _ _ _ => ?_)
    ((Equiv.sumAssoc ..).trans ((Equiv.refl n).sumCongr ((Equiv.sumComm ..).trans k.symm))) fun g => ?_
  swap
  · rw [h]; congr 1; ext (i | i) j
    · rfl
    · obtain ⟨i | i, rfl⟩ := k.symm.surjective i <;> simp
  simp only [rows_eq_zero]
  refine ⟨fun x hx => ?_, (P N).injOn.mono fun _ a => a.1, fun b (a : IsSymbol ..) => ?_⟩
  · have a : IsSymbol A (ρ.tensor N) _ Z fun t => mvec (u t) x := (P N).mapsTo hx.1
    have hπ : ∀ g ∈ inertiaOff K.toSubgroup S, ∀ x, ρ.tensor N g x = x := fun g hg x => by simp [hρ.unr g hg]
    have c := Lines.lower (a.cocycle st hz) hπ fun w hw hwS => (Set.mem_iUnion.1 (hw.resolve_left hwS)).elim fun i hi =>
      ⟨_, hQ.deep i, hQ.not_mem i, hi, funext fun _ => hx.2 i⟩
    refine ⟨a.zero, a.add, a.equiv, fun z' hz' g hg => (a.cocycle_eq st hz' hz g).trans ?_, a.cont⟩
    rw [hπ g hg, ← a.eq_sub hz' hz (st g z hz), c.unr g hg]
  · obtain ⟨x, hx, rfl⟩ := (P N).surjOn (a.anti (inertiaOff_anti Set.subset_union_left))
    exact ⟨x, ⟨hx, fun i => congrFun (a.unr z hz _ (τ_mem_inertiaOff (hQ.deep i) (hQ.not_mem i))) ()⟩, rfl⟩

end IsDet

theorem IsCycle.evalChainOnCocycle_sub {D c} (hc : IsCycle ρ D c) (k : K.toSubgroup → Unit → R) (x) : evalChainOnCocycle c (k - cobd ρ.lin x) = evalChainOnCocycle c k := by
  have := congr($hc.zero * x ())
  simp only [evalChainOnCocycle, val_eq, Finset.sum_mul, zero_mul] at this ⊢
  rw [← add_zero (Finset.sum _ _), ← this, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun g _ => by simp [cobd_apply, mulVec, dotProduct]; ring

theorem exists_symbol (hZ : IsPrimeSet K Z) (hz : z ∈ Z) (hρ : ρ.IsRep A S) {k} (hk : k ∈ ρ.selmerCocyclesTrivialOn A S Z) :
    ∃ b ∈ ρ.H1 A S Z R, ∃ x, ∀ g : K.toSubgroup, b (z, g • z) = (k - cobd ρ.lin x) g := by
  obtain ⟨n, v, hv⟩ := hZ.exists_reps
  obtain ⟨o, t, ht, rfl⟩ := hv.surj z hz
  have hu : IsReps K Z fun i => t • v i := ⟨fun i => hZ.stable t ht _ (hv.mem i),
    fun w hw => (hv.surj w hw).imp fun i ⟨g, hg, e⟩ => ⟨g * t⁻¹, mul_mem hg (inv_mem ht), by simpa [mul_smul]⟩,
    fun i j g hg e => hv.inj i j (t⁻¹ * g * t) (mul_mem (mul_mem (inv_mem ht) hg) ht) (by simp [mul_smul, e])⟩
  choose y hy using fun i => hk.2 _ (hu.mem i)
  obtain ⟨b, hb, e⟩ := IsContCocycle.exists_symbol hk.1 hρ.cobd (Selmer.mem_iff_of_reps hu hZ.stable)
    (fun i j g => hu.inj i j g g.2) y hy
  exact ⟨b, hb, y o, e o o⟩

theorem IsDet.ne_zero_iff_selmer_trivial [IsDomain R] (h : IsGal A ρ S Z z Δ) (hZ : IsPrimeSet K Z) (hz : z ∈ Z) (hρ : ρ.IsRep A S)
    (reg : ∀ v ∈ Z, localInv ρ.lin v = ⊥) {c : ι → _} {D : ι → _} (hc : ∀ i, IsCycle ρ (D i) (c i)) :
    app Δ c ≠ 0 ↔ ∀ k ∈ ρ.selmerCocyclesTrivialOn A S Z, (∀ i, evalChainOnCocycle (c i) k = 0) → k ∈ LinearMap.range (cobd ρ.lin) := by
  have st := Lines.stable hZ.stable
  refine (h.ne_zero_iff c).trans ⟨fun H k hk k0 => ?_, fun H b (a : IsSymbol A ρ.lin _ Z b) b0 => ?_⟩
  · obtain ⟨b, hb, x, e⟩ := exists_symbol hZ hz hρ hk
    obtain rfl := H b hb fun i => by simp only [e]; exact ((hc i).evalChainOnCocycle_sub k x).trans (k0 i)
    exact ⟨x, (sub_eq_zero.1 (funext e).symm).symm⟩
  obtain ⟨y, hy⟩ := H _ ⟨a.cocycle st hz, a.mem_trivialOn st hz⟩ b0
  have key (w) (hw : w ∈ Z) : b (w, z) = y := sub_eq_zero.1 ((reg w hw).le fun g hg => by
    have := a.cocycle_eq st hz hw g
    rw [hg] at this
    rw [map_sub, sub_eq_sub_iff_sub_eq_sub]
    exact ((congrFun hy g).trans this).symm)
  obtain rfl := (key z hz).symm.trans (a.self z)
  exact a.ext (ρ.H1 A S Z R).zero_mem st hz (congrFun (hy.symm.trans (map_zero _))) fun w hw => ⟨1, by simpa using key w hw⟩

theorem IsDet.app_mul_det_cocycle_ratio [IsDomain R] (h : IsGal A ρ S Z z Δ) (hZ : IsPrimeSet K Z) (hz : z ∈ Z) (hρ : ρ.IsRep A S)
    {c c' : ι → _} {D D' : ι → _} (hc : ∀ i, IsCycle ρ (D i) (c i)) (hc' : ∀ i, IsCycle ρ (D' i) (c' i)) (hu : IsUnit (app Δ c))
    {k : ι → _} (hk : ∀ j, k j ∈ ρ.selmerCocyclesTrivialOn A S Z) :
    app Δ c' * (Matrix.of fun i j => evalChainOnCocycle (c i) (k j)).det = app Δ c * (Matrix.of fun i j => evalChainOnCocycle (c' i) (k j)).det := by
  choose b hb x e using fun j => exists_symbol hZ hz hρ (hk j)
  have v {D c} (hc : IsCycle ρ D c) (j) : val c (fun g => b j (z, inK K.toSubgroup g • z) ()) = evalChainOnCocycle c (k j) := by
    simp only [e]; exact hc.evalChainOnCocycle_sub _ _
  simpa only [v (hc _), v (hc' _)] using h.ratio hb hu c'

end ArtinSoluble.C.Gal
