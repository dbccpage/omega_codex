import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Lines.DeepPrimes
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Representations.Presentations
import Gln.ArtinConjecture.SolubleLayers.Algebra.Presentations.DeterminantForm

namespace ArtinSoluble.Lines
open Matrix

variable {p : ℕ} {A R N ι ι' ν m n m' n' : Type} [CommRing A] [CommRing R] [Algebra A R] [AddCommGroup N] [Module R N]
  [Fintype ν] [DecidableEq ν] [Fintype n] [Fintype n'] {E : ImagQuad p} {K : LimitField p} {ρ : MatRep K.toSubgroup ν R}
  {S T Z : Set (Place p)} {Q : ι → Marked p} {ℓ : ι → ν → R} {z z' : Place p}

def dot : (n → R) →ₗ[R] (n → N) →ₗ[R] N := (Fintype.bilinearCombination R R).flip

theorem dot_apply (l : n → R) (x : n → N) : dot l x = ∑ j, l j • x j := rfl

theorem eq_dot (D : Matrix m n R) (x : n → N) (i) : mvec D x i = dot (D i) x := rfl

theorem dot_matVec (l : n' → R) (D : Matrix n' n R) (x : n → N) : dot l (mvec D x) = dot (l ᵥ* D) x :=
  (congrFun (matVec_mul (replicateRow Unit l) D x) ()).symm

theorem rows_eq_zero {Λ : Type} [Ring Λ] [Module Λ N] (D : Matrix m n Λ) (D' : Matrix m' n Λ) (x : n → N) :
    mvec (fromRows D D') x = 0 ↔ mvec D x = 0 ∧ ∀ i, mvec D' x i = 0 := by
  simp only [funext_iff, Sum.forall]; rfl

theorem isBlock_tensor {τ φ : Matrix ν ν R} {l : ν → R} {X Y : R} (h : IsLineMat τ φ l X Y) :
    IsBlock (matVecLin N τ) (matVecLin N φ) (dot l) X Y := by
  obtain ⟨h1, h2, e, he, hu⟩ := h
  refine .of_bijective (LinearMap.pi fun i => e i • LinearMap.id) (fun w => ?_) (by simp [dot_matVec, h1])
    (by simp [dot_matVec, h2]) ?_
  · simpa [dot_apply, dotProduct, Finset.sum_smul, mul_smul] using congrArg (· • w) he
  · rw [← Module.End.isUnit_iff]
    convert hu.map (
      ({ toFun := matVecLin N, map_one' := LinearMap.ext fun x => by simp,
         map_mul' := fun _ _ => LinearMap.ext fun x => by simp [matVec_mul] } : Matrix ν ν R →* Module.End R (ν → N))) using 1
    refine LinearMap.ext fun x => funext fun i => ?_
    generalize 1 + Y = c
    simp [mvec, dot_apply, add_smul, sub_smul, Finset.sum_add_distrib, Matrix.one_apply, vecMulVec_apply, Finset.smul_sum,
      mul_smul, smul_comm (e i)]

variable (K Q ℓ z) in
noncomputable def coords (b : Place p × Place p → ν → N) : ι ⊕ ι → N :=
  Sum.elim (fun i => dot (ℓ i) (b (z, inK K (Q i).τ • z))) fun i => dot (ℓ i) (b (z, inK K (Q i).φ • z))

theorem mvec_singularFiniteMatrix (u : Place p × Place p → Matrix ν n R) (x : n → N) :
    mvec (singularFiniteMatrix K Q ℓ fun g => u (z, g • z)) x = coords K Q ℓ z fun t => mvec (u t) x := by
  ext (i | i) <;> exact (dot_matVec _ _ _).symm

variable (A ρ T Z Q ℓ z) in
def HasModel (D : Matrix m n R) (C : Matrix (ι ⊕ ι) n R) : Prop :=
  ∃ u, Presents (ρ.H1 A T Z) D u ∧ ∀ (N : Type) [AddCommGroup N] [Module R N] [Module A N] [IsScalarTower A R N]
    (x : n → N), mvec D x = 0 → mvec C x = coords K Q ℓ z fun t => mvec (u t) x

variable {D : Matrix m n R} {C : Matrix (ι ⊕ ι) n R}

theorem HasModel.congr (h : HasModel A ρ T Z Q ℓ z D C) {D' : Matrix m' n R}
    (e : ∀ (N : Type) [AddCommGroup N] [Module R N] (x : n → N), mvec D' x = 0 ↔ mvec D x = 0) :
    HasModel A ρ T Z Q ℓ z D' C := by
  simpa only [HasModel, Presents, e] using h

theorem HasModel.reindex (h : HasModel A ρ T Z Q ℓ z D C) (f : n' ≃ n) :
    HasModel A ρ T Z Q ℓ z (D.submatrix id f) (C.submatrix id f) := by
  obtain ⟨u, P, hC⟩ := h
  refine ⟨_, P.reindex (.refl _) f, fun N _ _ _ _ x => ?_⟩
  have k : ∀ {m : Type} (D : Matrix m n R), mvec (D.submatrix id f) x = mvec D (x ∘ f.symm) := fun D =>
    funext fun i => Fintype.sum_equiv f _ _ (by simp)
  simp only [k]; exact hC N _

theorem stable (hZ : IsStable K Z) (g : K.toSubgroup) (z) (hz : z ∈ Z) : g • z ∈ Z := hZ g g.2 z hz

variable [Fintype ι] [DecidableEq ι] {M : GalMat R ι}

theorem isGalMat_iff {X Y : ι → R} :
    ρ.IsGalMat A S Z Q ℓ X Y M ↔ ∃ z ∈ Z, HasModel A ρ (S ∪ primes K Q) Z Q ℓ z (fromRows M.B (M.rows X Y)) M.C := by
  constructor
  · rintro ⟨u, P, z, hz, H, e⟩
    refine ⟨z, hz, u, P, fun N _ _ _ _ x (hx : DetForm.act _ x = 0) => ?_⟩
    rw [← mvec_singularFiniteMatrix]
    change DetForm.act _ x = DetForm.act _ x
    conv_lhs => rw [e, DetForm.act_add, DetForm.act_mul, hx, map_zero, add_zero]
  · rintro ⟨z, hz, u, P, hC⟩
    obtain ⟨H, hH⟩ := DetForm.exists_eq_mul (B := fromRows M.B (M.rows X Y))
      (A := M.C - singularFiniteMatrix K Q ℓ fun g => u (z, g • z)) (by
        rw [DetForm.act_sub, sub_eq_zero]
        exact (hC _ _ (DetForm.act_univ_self _)).trans (mvec_singularFiniteMatrix _ _).symm)
    exact ⟨u, P, z, hz, H, by rw [← hH, add_sub_cancel]⟩

theorem mvec_rows_apply (X Y : ι → R) (x : _ → N) (i) :
    mvec (M.rows X Y) x i = X i • mvec M.C x (.inr i) + Y i • mvec M.C x (.inl i) := by
  simp [mvec, GalMat.rows, add_smul, Finset.sum_add_distrib, Finset.smul_sum, mul_smul]

theorem HasModel.exists_factor [DecidableEq n] [DecidableEq n'] {B : Matrix n (n ⊕ ι) R} {B' : Matrix n' (n' ⊕ ι) R} {C C'}
    (h : HasModel A ρ T Z Q ℓ z B C) (h' : HasModel A ρ T Z Q ℓ z B' C') :
    ∃ r : R, ∀ a : ι → ι ⊕ ι, (fromRows B' (C'.submatrix a id)).det = r * (fromRows B (C.submatrix a id)).det := by
  obtain ⟨u, P, hC⟩ := h
  obtain ⟨u', P', hC'⟩ := h'
  obtain ⟨y, hy, e⟩ := (P' _).surjOn ((P _).mapsTo (RowCoker.rel B))
  have e' : (fun t => mvec (u' t) y) = fun t => mvec (u t) (RowCoker.gen B) := e
  obtain ⟨r, hr⟩ := DetForm.exists_factor_of_span B B' y hy (top_unique (P.span_univ.ge.trans (Submodule.span_le.2 (by
    rintro _ ⟨t, i, rfl⟩
    rw [← RowCoker.matVec_gen, ← congrFun e' t]
    exact (Submodule.mem_span_range_iff_exists_fun R).2 ⟨_, rfl⟩))))
  have : mvec C (RowCoker.gen B) = mvec C' y := by rw [hC _ _ (RowCoker.rel B), hC' _ _ hy, e']
  exact ⟨r, fun a => hr _ _ (funext fun i => congrFun this (a i))⟩

variable [Fact p.Prime]

theorem rep_τ (h : ρ.Lined A E S Z Q ℓ) (i : ι) : ρ (inK K (Q i).τ) = 1 :=
  h.rep.unr _ (τ_mem_inertiaOff (h.new.deep i) (h.new.not_mem i))

theorem rep_φ (h : ρ.Lined A E S Z Q ℓ) (i : ι) : ℓ i ᵥ* ρ (inK K (Q i).φ) = ℓ i := by simpa using (h.line i).vecMul_φ

theorem hasModel (h : ρ.Lined A E S Z Q ℓ) (hM : ρ.IsGalMat A S Z Q ℓ 0 0 M) (hz : z ∈ Z) :
    HasModel A ρ (S ∪ primes K Q) Z Q ℓ z M.B M.C := by
  obtain ⟨z', hz', H⟩ := isGalMat_iff.1 hM
  obtain ⟨u, P, hC⟩ := H.congr (D' := M.B) fun N _ _ x => by simp [rows_eq_zero, mvec_rows_apply]
  refine ⟨u, P, fun N _ _ _ _ x hx => (hC N x hx).trans ?_⟩
  have a : IsSymbol A (ρ.tensor N) _ Z fun t => mvec (u t) x := (P N).mapsTo hx
  generalize (fun t => mvec (u t) x) = b at a
  have k : ∀ g : K.toSubgroup, b (z', g • z') = b (z, g • z) + (ρ.tensor N g (b (z, z')) - b (z, z')) := fun g => by
    rw [a.cocycle_eq (stable h.bal.stable) hz' hz, a.eq_sub hz' hz (stable h.bal.stable g z hz)]; abel
  ext (i | i) <;> simp [coords, k, dot_matVec, rep_τ h, rep_φ h]

theorem HasModel.shrink [IsNoetherianRing A] {κ : Type} (H : HasModel A ρ (S ∪ primes K Q) Z Q ℓ z D C)
    (h : ρ.Lined A E S Z Q ℓ) (hz : z ∈ Z) (d : κ → ι) (hS : S ⊆ T) (hT : T ⊆ S ∪ primes K Q) (h1 : ∀ k, (Q (d k)).w ∉ T)
    (h2 : ∀ w ∈ primes K Q, w ∉ T → ∃ k, w ∈ (Q (d k)).w.prime K) :
    HasModel A ρ T Z Q ℓ z (fromRows D (C.submatrix (Sum.inl ∘ d) id)) C := by
  obtain ⟨u, P, hC⟩ := H
  refine ⟨u, fun N _ _ _ _ => ?_, fun N _ _ _ _ x hx => hC N x ((rows_eq_zero ..).1 hx).1⟩
  simp only [rows_eq_zero]
  have st := stable h.bal.stable
  refine ⟨fun x hx => ?_, (P N).injOn.mono fun _ a => a.1, fun b (a : IsSymbol ..) => ?_⟩
  · have a : IsSymbol A (ρ.tensor N) _ Z fun t => mvec (u t) x := (P N).mapsTo hx.1
    have h0 := fun k => (congrFun (hC N x hx.1) (.inl (d k))).symm.trans (hx.2 k)
    change IsSymbol A (ρ.tensor N) _ Z fun t => mvec (u t) x
    generalize (fun t => mvec (u t) x) = b at a h0
    have hπ : ∀ g ∈ inertiaOff K.toSubgroup T, ∀ x, ρ.tensor N g x = x := fun g hg x => by simp [(h.rep.mono hS).unr g hg]
    have c := lower (a.cocycle st hz) hπ fun w hw hwT => by
      obtain ⟨k, hk⟩ := h2 w (hw.resolve_left fun a => hwT (hS a)) hwT
      refine ⟨_, h.new.deep _, h1 k, hk, (isBlock_tensor (h.line (d k))).ker_inj _ (h0 k) ?_⟩
      simpa [rep_τ h, sub_eq_zero] using (rel (a.cocycle st hz) (h.new.deep (d k))).symm
    refine ⟨a.zero, a.add, a.equiv, fun z' hz' g hg => ?_, a.cont⟩
    rw [a.cocycle_eq st hz' hz, hπ g hg, ← a.eq_sub hz' hz (st g z hz), c.unr g hg]
  · obtain ⟨x, hx, rfl⟩ := (P N).surjOn (a.anti (inertiaOff_anti hT))
    refine ⟨x, ⟨hx, fun k => (congrFun (hC N x hx) (.inl (d k))).trans ?_⟩, rfl⟩
    exact (congrArg _ (a.unr z hz _ (τ_mem_inertiaOff (h.new.deep _) (h1 k)))).trans (map_zero _)

end ArtinSoluble.Lines
