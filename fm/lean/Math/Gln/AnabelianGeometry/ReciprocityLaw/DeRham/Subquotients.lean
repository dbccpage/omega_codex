import Gln.AnabelianGeometry.ReciprocityLaw.DeRham.Restriction
import Gln.AnabelianGeometry.ReciprocityLaw.DeRham.GlobalStatements

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.DeRham
open Filter Topology Matrix TensorProduct Submodule

namespace TateTwistSubquotients

section semilinear
variable {H F M M' : Type*} [Field F] [AddCommGroup M] [Module F M] [AddCommGroup M'] [Module F M']
  {θ : H → F →+* F}

theorem exists_complement (W : Submodule F M) (S : Set M) :
    ∃ T ⊆ S, Disjoint (span F T) W ∧ S ⊆ (W ⊔ span F T : Submodule F M) := by
  obtain ⟨T, hT, -, hspan, hind⟩ :=
    exists_linearIndepOn_extension (linearIndepOn_empty F W.mkQ) (Set.empty_subset S)
  refine ⟨T, hT, ?_, fun x hx => ?_⟩
  · simpa using range_ker_disjoint (v := ((↑) : T → M)) (f := W.mkQ) hind
  · rw [← comap_map_mkQ, Submodule.map_span]
    exact hspan ⟨x, hx, rfl⟩

def eigenvectors (a : ∀ h, M →ₛₗ[θ h] M) (X : Set (H → F)) : Set M :=
  {x | ∃ χ ∈ X, ∀ h, a h x = χ h • x}

theorem le_span_eigenvectors {a : ∀ h, M →ₛₗ[θ h] M} {X : Set (H → F)} {W : Submodule F M}
    (stable : ∀ h, W ≤ W.comap (a h)) (le : W ≤ span F (eigenvectors a X)) :
    W ≤ span F (eigenvectors a X ∩ W) := by
  obtain ⟨T, hT, disjoint, sup⟩ := exists_complement W (eigenvectors a X)
  have stable' (h) : span F T ≤ (span F T).comap (a h) := span_le.2 fun x hx => by
    obtain ⟨χ, -, hχ⟩ := hT hx
    simpa [hχ] using (span F T).smul_mem (χ h) (subset_span hx)
  have : W ≤ span F (eigenvectors a X ∩ W) ⊔ span F T := le.trans <| span_le.2 fun x hx => by
    obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.1 (sup hx)
    obtain ⟨χ, hX, hχ⟩ := hx
    refine add_mem_sup (subset_span ⟨⟨χ, hX, fun h => sub_eq_zero.1 ?_⟩, hy⟩) hz
    refine disjoint_def.1 disjoint _ ?_ (W.sub_mem (stable h hy) (W.smul_mem _ hy))
    rw [show a h y - χ h • y = χ h • z - a h z by
      rw [sub_eq_sub_iff_add_eq_add, ← map_add, hχ, smul_add, add_comm]]
    exact sub_mem (smul_mem _ _ hz) (stable' h hz)
  refine (le_inf this le_rfl).trans ?_
  rw [sup_inf_assoc_of_le _ (span_le.2 Set.inter_subset_right), disjoint.eq_bot, sup_bot_eq]

theorem span_eigenvectors_of_injective {a : ∀ h, M →ₛₗ[θ h] M} {a' : ∀ h, M' →ₛₗ[θ h] M'}
    {X : Set (H → F)} (i : M →ₗ[F] M') (injective : Function.Injective i)
    (comm : ∀ h x, i (a h x) = a' h (i x)) (mem : ∀ x, i x ∈ span F (eigenvectors a' X)) :
    span F (eigenvectors a X) = ⊤ := by
  rw [eq_top_iff, ← map_le_map_iff_of_injective injective, Submodule.map_span, Submodule.map_top]
  refine (le_span_eigenvectors (a := a') (X := X) ?_ ?_).trans (span_mono ?_)
  · rintro h _ ⟨x, rfl⟩
    exact ⟨_, comm h x⟩
  · rintro _ ⟨x, rfl⟩
    exact mem x
  · rintro _ ⟨⟨χ, hX, hχ⟩, x, rfl⟩
    exact ⟨x, ⟨χ, hX, fun h => injective (by rw [comm, hχ, map_smul])⟩, rfl⟩

end semilinear

section tensor
variable {H k E F M : Type*} [Field k] [Field E] [Field F] [Algebra k E] [Algebra k F]
  [AddCommGroup M] [Module k M] {N n : ℕ}

def tensorAction (θ : F ≃ₐ[k] F) (f : M →ₗ[k] M) : F ⊗[k] M →ₛₗ[(θ : F →+* F)] F ⊗[k] M where
  toAddHom := (TensorProduct.map θ.toLinearMap f).toAddHom
  map_smul' c x := by induction x <;> simp_all [smul_tmul']

@[simp] theorem tensorAction_tmul (θ : F ≃ₐ[k] F) (f : M →ₗ[k] M) (c : F) (x : M) :
    tensorAction θ f (c ⊗ₜ x) = θ c ⊗ₜ f x := rfl

variable {θ : H → F ≃ₐ[k] F} {R : H → Matrix (Fin N) (Fin N) k} {A C : Matrix (Fin N) (Fin N) F}

theorem tmul_mem_span (inverse : A * C = 1)
    (coboundary : ∀ h, C.map (θ h) * (R h).map (algebraMap k F) = C) {f : H → M →ₗ[k] M}
    (v : Fin N → M) (hv : ∀ h i, f h (v i) = ∑ j, R h i j • v j) (c : F) (i : Fin N) :
    c ⊗ₜ v i ∈ span F (eigenvectors (fun h => tensorAction (θ h) (f h)) {1}) := by
  have : (1 : F) ⊗ₜ[k] v i = ∑ j, A i j • ∑ l, C j l ⊗ₜ[k] v l := by
    simp only [Finset.smul_sum, smul_tmul', smul_eq_mul]
    rw [Finset.sum_comm]
    simp [← sum_tmul, ← Matrix.mul_apply, inverse, Matrix.one_apply, ite_tmul]
  rw [tmul_eq_smul_one_tmul, this]
  refine smul_mem _ _ (sum_mem fun j _ => smul_mem _ _ (subset_span ⟨1, rfl, fun h => ?_⟩))
  conv_rhs => rw [← coboundary h]
  simp only [map_sum, tensorAction_tmul, hv, tmul_sum, ← smul_tmul]
  rw [Finset.sum_comm]
  simp [Matrix.mul_apply, sum_tmul, Algebra.smul_def, mul_comm]

theorem span_invariants_transpose (inverse : A * C = 1)
    (coboundary : ∀ h, C.map (θ h) * (R h).map (algebraMap k F) = C)
    (s : H → Matrix (Fin n) (Fin n) E) {V : Submodule E (Fin N → E)}
    {π : (Fin N → E) →ₗ[E] Fin n → E} (stable : ∀ h, ∀ x ∈ V, (R h).map (algebraMap k E) *ᵥ x ∈ V)
    (onto : V.map π = ⊤) (comm : ∀ h, ∀ x ∈ V, π ((R h).map (algebraMap k E) *ᵥ x) = s h *ᵥ π x) :
    span F (eigenvectors (fun h => tensorAction (θ h) ((s h)ᵀ.mulVecLin.restrictScalars k)) {1}) =
      ⊤ := by
  let i : (Fin n → E) →ₗ[k] V → E :=
    { toFun y x := y ⬝ᵥ π x
      map_add' _ _ := funext fun _ => add_dotProduct ..
      map_smul' _ _ := funext fun _ => smul_dotProduct .. }
  let f (h) := LinearMap.funLeft k E fun x : V => (⟨_, stable h x x.2⟩ : V)
  have injective : Function.Injective i := fun y y' h => dotProduct_eq _ _ fun z => by
    obtain ⟨x, hx, rfl⟩ := onto.ge (Submodule.mem_top (x := z))
    exact congrFun h ⟨x, hx⟩
  refine span_eigenvectors_of_injective (a' := fun h => tensorAction (θ h) (f h)) (i.baseChange F)
    (Module.Flat.lTensor_preserves_injective_linearMap i injective) (fun h d => ?_) fun d => ?_
  · induction d using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul c y =>
      refine congrArg (θ h c ⊗ₜ[k] ·) (funext fun x : V => ?_)
      change ((s h)ᵀ *ᵥ y) ⬝ᵥ π x = y ⬝ᵥ π (_ *ᵥ x.1)
      rw [comm h x x.2, dotProduct_mulVec, mulVec_transpose]
  · induction d using TensorProduct.induction_on with
    | zero => simpa only [map_zero] using zero_mem _
    | add x y hx hy => simpa only [map_add] using add_mem hx hy
    | tmul c y =>
      have : i y = ∑ l, fun x : V => (y ᵥ* π.toMatrix') l * x.1 l := funext fun x => by
        change y ⬝ᵥ π x = _
        rw [← LinearMap.toMatrix'_mulVec, dotProduct_mulVec, Finset.sum_apply, dotProduct]
      rw [LinearMap.baseChange_tmul, this, tmul_sum]
      refine sum_mem fun l _ => tmul_mem_span inverse coboundary
        (fun j (x : V) => (y ᵥ* π.toMatrix') l * x.1 j) (fun h j => funext fun x => ?_) c l
      simp [f, mulVec, dotProduct, Finset.mul_sum, Algebra.smul_def, mul_left_comm]

end tensor

section matrix
variable {H E F : Type*} [Field E] [Field F] [Algebra E F] {N n : ℕ}

def matrixAction (θ : F →+* F) (R : Matrix (Fin N) (Fin N) E) : (Fin N → F) →ₛₗ[θ] Fin N → F where
  toFun x := R.map (algebraMap E F) *ᵥ fun i => θ (x i)
  map_add' x y := by simp only [← mulVec_add, Pi.add_apply, map_add]; rfl
  map_smul' c x := by simp only [← mulVec_smul, Pi.smul_apply, smul_eq_mul, map_mul]; rfl

theorem span_eigenvectors_subquotient {θ : H → F →+* F} {X : Set (H → F)}
    {R : H → Matrix (Fin N) (Fin N) E} (s : H → Matrix (Fin n) (Fin n) E) {S : Set (Fin N → E)}
    {π : (Fin N → E) →ₗ[E] Fin n → E}
    (top : span F (eigenvectors (fun h => matrixAction (θ h) (R h)) X) = ⊤)
    (stable : ∀ h, ∀ x ∈ span E S, R h *ᵥ x ∈ span E S) (onto : (span E S).map π = ⊤)
    (comm : ∀ h, ∀ x ∈ span E S, π (R h *ᵥ x) = s h *ᵥ π x)
    (fixed : ∀ h, ∀ x ∈ S, (∀ i, θ h (algebraMap E F (x i)) = algebraMap E F (x i)) ∧
      ∀ i, θ h (algebraMap E F (π x i)) = algebraMap E F (π x i)) :
    span F (eigenvectors (fun h => matrixAction (θ h) (s h)) X) = ⊤ := by
  let ι (m) := (Algebra.linearMap E F).compLeft (Fin m)
  let W := span F (ι N '' S)
  let q := (π.toMatrix'.map (algebraMap E F)).mulVecLin
  have map {l m} (A : Matrix (Fin l) (Fin m) E) (x) :
      A.map (algebraMap E F) *ᵥ ι m x = ι l (A *ᵥ x) :=
    funext fun i => ((algebraMap E F).map_mulVec A x i).symm
  have hq (x) : q (ι N x) = ι n (π x) := (map _ x).trans (by rw [LinearMap.toMatrix'_mulVec])
  have ha {m} (h) (A : Matrix (Fin m) (Fin m) E) (x : Fin m → E)
      (hx : ∀ i, θ h (algebraMap E F (x i)) = algebraMap E F (x i)) :
      matrixAction (θ h) A (ι m x) = ι m (A *ᵥ x) := (congrArg _ (funext hx)).trans (map A x)
  have mem {x} (hx : x ∈ span E S) : ι N x ∈ W :=
    span_subset_span E F _ (apply_mem_span_image_of_mem_span _ hx)
  have stable' (h) : W ≤ W.comap (matrixAction (θ h) (R h)) := span_le.2 <| by
    rintro _ ⟨x, hx, rfl⟩
    simpa [ha h _ x (fixed h x hx).1] using mem (stable h x (subset_span hx))
  have comm' (h) : Set.EqOn (q ∘ₛₗ matrixAction (θ h) (R h)) (matrixAction (θ h) (s h) ∘ₛₗ q) W :=
    LinearMap.eqOn_span' <| by
      rintro _ ⟨x, hx, rfl⟩
      simp only [LinearMap.comp_apply, hq, ha h _ _ (fixed h x hx).1, ha h _ _ (fixed h x hx).2,
        comm h x (subset_span hx)]
  have le : W ≤ (span F (eigenvectors (fun h => matrixAction (θ h) (s h)) X)).comap q :=
    (le_span_eigenvectors stable' (le_top.trans top.ge)).trans <| span_le.2
      fun x ⟨⟨χ, hX, hχ⟩, hx⟩ => subset_span ⟨χ, hX, fun h =>
        (comm' h hx).symm.trans ((congrArg q (hχ h)).trans (q.map_smul _ _))⟩
  refine (eq_top_iff_forall_basis_mem (Pi.basisFun F _)).2 fun i => ?_
  obtain ⟨x, hx, hπ⟩ := onto.ge (Submodule.mem_top (x := Pi.single i 1))
  have : Pi.basisFun F _ i = q (ι N x) := by
    ext j
    rw [hq, hπ]
    simp [ι, Pi.single_apply]
  exact this ▸ le (mem hx)

theorem matrixAction_dotProduct (θ : F →+* F) {R R' : Matrix (Fin N) (Fin N) E} (h : R' * R = 1)
    (y x : Fin N → F) : matrixAction θ R'ᵀ y ⬝ᵥ matrixAction θ R x = θ (y ⬝ᵥ x) := by
  simp only [matrixAction, LinearMap.coe_mk, AddHom.coe_mk]
  rw [transpose_map, mulVec_transpose, ← dotProduct_mulVec, mulVec_mulVec, ← Matrix.map_mul, h]
  simp [dotProduct]

end matrix

variable {p : ℕ} [Fact p.Prime] {P : DeRhamRing p} {N n : ℕ}

theorem incl_t_ne_zero : P.incl P.t ≠ 0 := fun h => by
  obtain ⟨c, -, hc⟩ := P.norm_graded 1
  have := (hc 1).1
  norm_num [(map_eq_zero_iff _ P.incl_injective).1 h] at this

section localRep
variable {G : OpenSubgroup (LocalGroup p)} {τ : LocalRep p N}

theorem exists_coboundary (lifting : Lifting P) (hτ : IsRep G τ) (h : P.IsDeRham τ) :
    ∃ A C : Matrix (Fin N) (Fin N) P.F, A * C = 1 ∧
      ∀ g ∈ G, C.map (P.galField g) = C * (τ g).map (algebraMap _ _) := by
  obtain ⟨b, w, hb⟩ := lifting.basis N G τ hτ h
  let A := Matrix.of fun i j => P.incl (b j i) / P.incl P.t ^ w j
  let C := Matrix.of fun j l => P.incl P.t ^ w j * P.incl (b.repr (Pi.single l 1) j)
  have inverse : A * C = 1 := by
    ext i l
    have := congrArg P.incl (congrFun (b.sum_repr (Pi.single l 1)) i)
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_sum, map_mul] at this
    refine (Finset.sum_congr rfl fun j _ => ?_).trans (this.trans ?_)
    · simp only [A, C, of_apply]
      field_simp [incl_t_ne_zero]
    · simp [Pi.single_apply, Matrix.one_apply]
  refine ⟨A, C, inverse, fun g hg => ?_⟩
  have fixed : (τ g).map (algebraMap _ _) * A.map (P.galField g) = A := by
    ext i j
    have := congrArg P.incl (congrFun ((hb j).2 g hg) i)
    simp only [DeRhamRing.action, Pi.smul_apply, map_sum, map_smul] at this
    simp only [Algebra.smul_def, map_pow] at this
    simp only [A, Matrix.mul_apply, Matrix.map_apply, of_apply, map_div₀, map_pow, ← P.incl_gal,
      P.gal_t, map_smul, ← mul_div_assoc, ← Finset.sum_div, this]
    rw [Algebra.smul_def, mul_pow, mul_div_mul_left _ _ (by simp)]
  refine Matrix.left_inv_eq_left_inv (A := A.map (P.galField g)) ?_ ?_
  · rw [← Matrix.map_mul, mul_eq_one_comm.1 inverse]
    simp
  · rw [mul_assoc, fixed, mul_eq_one_comm.1 inverse]

theorem span_weights (lifting : Lifting P) (hτ : IsRep G τ) (h : P.IsDeRham τ) :
    span ℂ_[p] {x | ∃ w ≤ 1, ∀ g ∈ G, action τ g x = cyclotomic g ^ (w : ℕ) • x} = ⊤ := by
  obtain ⟨b, w, hb⟩ := lifting.basis N G τ hτ h
  refine (eq_top_iff_forall_basis_mem (Pi.basisFun _ _)).2 fun l => ?_
  have : Pi.basisFun ℂ_[p] _ l = ∑ j, P.θ (b.repr (Pi.single l 1) j) • (P.θ ∘ b j) := by
    ext i
    have := congrArg P.θ (congrFun (b.sum_repr (Pi.single l 1)) i)
    rw [Finset.sum_apply] at this
    simpa [Pi.single_apply] using this.symm
  rw [this]
  refine sum_mem fun j _ => smul_mem _ _ (subset_span ⟨w j, (hb j).1, fun g hg => funext fun i => ?_⟩)
  simpa [DeRhamRing.action, action, P.θ_gal] using congrArg P.θ (congrFun ((hb j).2 g hg) i)

end localRep

variable {L : Type} [Field L] [NumberField L] {ρ : GaloisGroup L →ₜ* GL (Fin N) ℚ_[p]}
  {t : AbelianCuspForms.Rep L p n}

theorem isDeRhamEverywhere (lifting : Lifting P) (h : ∀ e, P.IsDeRham (localRep ρ e))
    (ht : Galois.IsSubquotient t (Galois.extend ρ)) : IsDeRhamEverywhere P (dual t) := fun e => by
  obtain ⟨V, π, stable, onto, comm⟩ := ht
  obtain ⟨G, res, hres, hG⟩ := exists_decomposition e
  obtain ⟨A, C, inverse, hC⟩ := exists_coboundary lifting
    (isRep_localRep ρ e (G := G) fun g hg => ⟨_, hres ⟨g, hg⟩⟩) (h e)
  refine eq_top_mono (span_mono ?_) (span_invariants_transpose (θ := fun g : G => P.galField g)
    (R := fun g => (ρ (res g)⁻¹).val) inverse (fun g => ?_) (fun g => (t (res g)⁻¹).val)
    (fun _ => stable _) onto fun _ => comm _)
  · rintro d ⟨_, rfl, hd⟩ g σ hσ
    rw [show σ = res ⟨g, hG g σ hσ⟩ from AlgEquiv.ext fun x => e.injective (by rw [hσ, hres])]
    exact (hd ⟨g, hG g σ hσ⟩).trans (one_smul _ _)
  · rw [hC g g.2, localRep_eq ρ (hres g), mul_assoc, ← Matrix.map_mul, ← Units.val_mul, ← map_mul]
    simp

theorem weight_eq (tate : AxSenTate p) (lifting : Lifting P) {e : AlgebraicClosure L →+* PadicAlgCl p}
    (h : P.IsDeRham (localRep ρ e)) (ht : Galois.IsSubquotient t (Galois.extend ρ)) {m : Multiset ℤ}
    (hm : HasWeights (dual t) e m) : ∀ a ∈ m, a = 0 ∨ a = 1 := by
  obtain ⟨V, π, stable, onto, comm⟩ := ht
  obtain ⟨S, rfl⟩ := IsNoetherian.noetherian V
  obtain ⟨y, a, rfl, hy⟩ := hm
  refine Multiset.forall_mem_map_iff.2 fun j _ => ?_
  have fixed {l} (x : Fin l → PadicAlgCl p) : ∀ᶠ g in 𝓝 1, ∀ i, act g (x i : ℂ_[p]) = x i :=
    eventually_all.2 fun i => (Restriction.eventually_fixed (x i)).mono fun g hg => by simp [hg]
  obtain ⟨G, hG⟩ := eventually_nhds_one_iff.1
    (hy.and (S.eventually_all.2 fun x _ => (fixed x).and (fixed (π x))))
  choose σ hσ hy using fun g : G => (hG g g.2).1
  let χ (g : G) := algebraMap ℚ_[p] ℂ_[p] (cyclotomic g.1)
  have top : span ℂ_[p] (eigenvectors (fun g : G => matrixAction (act g.1)
      (Galois.extend ρ (σ g)).val) {ψ | ∃ w ≤ 1, ψ = χ ^ (w : ℕ)}) = ⊤ := by
    refine eq_top_mono (span_mono ?_)
      (span_weights lifting (isRep_localRep ρ e (G := G) fun g hg => ⟨_, hσ ⟨g, hg⟩⟩) h)
    refine fun x ⟨w, hw, hx⟩ => ⟨_, ⟨w, hw, rfl⟩, fun g => ?_⟩
    rw [Pi.pow_apply, ← map_pow, algebraMap_smul, ← hx g g.2]
    ext i
    simp only [action, localRep_eq ρ (hσ g), Algebra.smul_def]
    rfl
  have top := span_eigenvectors_subquotient (fun g => (t (σ g)).val) top (fun _ => stable _) onto
    (fun _ => comm _) fun g => (hG g g.2).2
  by_contra ha
  suffices dotProductBilin ℂ_[p] ℂ_[p] (y j) = 0 from
    y.ne_zero j (dotProduct_eq_zero _ (LinearMap.congr_fun this))
  refine LinearMap.ext_on top ?_
  rintro x ⟨_, ⟨w, hw, rfl⟩, hx⟩
  refine tate.twisted G (a j - w) (y j ⬝ᵥ x) (by omega) fun g hg => ?_
  have : act g (y j ⬝ᵥ x) = ((χ ⟨g, hg⟩)⁻¹ ^ a j • y j) ⬝ᵥ (χ ⟨g, hg⟩ ^ w • x) :=
    (matrixAction_dotProduct (act g) (R' := (t (σ ⟨g, hg⟩)⁻¹).val) (R := (t (σ ⟨g, hg⟩)).val)
      (by simp) _ _).symm.trans (congrArg₂ _ (hy ⟨g, hg⟩ j) (hx ⟨g, hg⟩))
  have ne : algebraMap ℚ_[p] ℂ_[p] (cyclotomic g) ≠ 0 := by simp
  rw [this, Algebra.smul_def, map_zpow₀, zpow_sub₀ ne]
  simp only [χ, smul_dotProduct, dotProduct_smul, smul_eq_mul, _root_.inv_zpow, zpow_natCast]
  field_simp

end TateTwistSubquotients

theorem subquotientsAreDeRham {p : ℕ} [Fact p.Prime] (P : DeRhamRing p) (tate : AxSenTate p)
    (lifting : Lifting P) : SubquotientsAreDeRham P := fun _ _ _ _ _ _ _ h ht =>
  ⟨TateTwistSubquotients.isDeRhamEverywhere lifting h ht,
    fun e _ => TateTwistSubquotients.weight_eq tate lifting (h e) ht⟩

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.DeRham
