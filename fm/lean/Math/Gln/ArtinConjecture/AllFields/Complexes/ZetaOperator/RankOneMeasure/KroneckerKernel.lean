import Gln.ArtinConjecture.AllFields.Complexes.ZetaOperator.KroneckerKernelDefs
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.Epsilon
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.Local.Components
import Gln.ArtinConjecture.AllFields.Complexes.KroneckerClass.Basic
noncomputable section
open scoped Classical
namespace ArtinAllFields.Zeta.RankOneMeasure
open Matrix Ch ArtinAllFields.Cx Lc
open ArtinSoluble.Z.K.Ad (ev_idem)
variable {p N N₁ N₂ : ℕ} {K R : Type} [Field K] [NumberField K] [CommRing R] (X : Side p K)

def toMat (y : Fin N₂ × Fin N₁ → R) : Matrix (Fin N₂) (Fin N₁) R := of (Function.curry y)

theorem toMat_add (y z : Fin N₂ × Fin N₁ → R) : toMat (y + z) = toMat y + toMat z := rfl
theorem toMat_smul (a : R) (y : Fin N₂ × Fin N₁ → R) : toMat (a • y) = a • toMat y := rfl

theorem toMat_mulVec (f : K →+* R) (γ : GeneralLinearOver K N₁ × GeneralLinearOver K N₂) (y) : toMat ((homSpaceRep γ).val.map f *ᵥ y) = γ.2.val.map f * toMat y * γ.1⁻¹.val.map f := by
  ext i j
  rw [Matrix.mul_assoc]
  simp [-coe_units_inv, toMat, homSpaceRep, mulVec, dotProduct, Matrix.mul_apply, Fintype.sum_prod_type, Finset.mul_sum, mul_assoc, mul_comm (y _)]

theorem toMat_vecMul (f : K →+* R) (γ : GeneralLinearOver K N₁ × GeneralLinearOver K N₂) (y) : toMat (y ᵥ* (homSpaceRep γ).val.map f) = γ.2.valᵀ.map f * toMat y * γ.1⁻¹.valᵀ.map f := by
  ext i j
  rw [Matrix.mul_assoc]
  simp [-coe_units_inv, toMat, homSpaceRep, vecMul, dotProduct, Matrix.mul_apply, Fintype.sum_prod_type, Finset.mul_sum, mul_left_comm (y _)]

theorem toMat_act (γ : GeneralLinearOver K N₁ × GeneralLinearOver K N₂) (y) : toMat (Kron.act X.P (homSpaceRep γ) y) = X.mvMat γ (toMat y) := mat_ext fun v => by
  simp only [Kron.act, toMat_add, toMat_smul, ← map_inv, toMat_mulVec, toMat_vecMul, Side.mvMat, Matrix.map_add _ (map_add _), map_idem_smul,
    Matrix.map_mul, map_emb, Matrix.map_map, Function.comp_def, ev_alg]
  by_cases m : v ∈ X.P <;> simp [-coe_units_inv, m]

theorem mem_homVertex {v : Kx N₁ N₂ K} {l} : l ∈ (homVertex v).2 ↔ ∀ F ∈ v.fl, ∀ x ∈ F.1, toMat l *ᵥ x ∈ F.2 := by
  refine ⟨fun (h : l ∈ Submodule.span _ _) F a x b => ?_, fun h => Submodule.subset_span h⟩
  induction h using Submodule.span_induction with
  | mem l h => exact h F a x b
  | zero => exact (zero_mulVec x).symm.subst (motive := (· ∈ F.2)) (zero_mem _)
  | add _ _ _ _ h k => rw [toMat_add, add_mulVec]; exact add_mem h k
  | smul r _ _ h => rw [toMat_smul, smul_mulVec]; exact F.2.smul_mem r h

theorem homVertex_map (γ : GeneralLinearOver K N₁ × GeneralLinearOver K N₂) (v : Kx N₁ N₂ K) :
    homVertex (v.map (γ * ·) ((CoordSubspace.move γ.1).prodMap (CoordSubspace.move γ.2))) = Kron.actVx (homSpaceRep γ) (homVertex v) := by
  refine Prod.ext (map_mul _ _ _) (Submodule.ext fun l => ?_)
  have e : toMat ((homSpaceRep γ⁻¹).val *ᵥ l) = γ.2⁻¹.val * toMat l * γ.1.val := toMat_mulVec (.id K) γ⁻¹ l
  rw [mem_homVertex, Kron.actVx, Kron.mem_map_gl, mem_homVertex, ← map_inv, e, Vx.map_fl, Set.forall_mem_image]
  refine forall₂_congr fun F _ => Set.forall_mem_image.trans (forall₂_congr fun x _ => (Kron.mem_map_gl _ _ _).trans ?_)
  simp [-coe_units_inv, Matrix.mul_assoc]

theorem det_homSpaceRep (γ : GeneralLinearOver K N₁ × GeneralLinearOver K N₂) : (homSpaceRep γ).det = γ.2.det ^ N₁ / γ.1.det ^ N₂ :=
  Units.ext (by simp [homSpaceRep, det_kronecker, div_eq_mul_inv])

theorem mem_loc {F : CoordSubspace K N} {v : Pl K} {z}
    (h : ∀ w, (if v ∈ X.P then w ∈ F else ∀ x ∈ F, w ⬝ᵥ x = 0) → (algebraMap K _ ∘ w) ⬝ᵥ z = 0) : z ∈ X.loc F v := by
  obtain ⟨M, a, b⟩ : ∃ M : Matrix (Fin N) (Fin N) K, (∀ i, Mᵀ i ∈ F) ∧ ∀ i, ∀ x ∈ F, (1 - M) i ⬝ᵥ x = 0 := by
    obtain ⟨f, e⟩ := (LinearMap.id : F →ₗ[K] F).exists_extend
    refine ⟨(F.subtype ∘ₗ f).toMatrix', fun i => (f _).2, fun i x m => ?_⟩
    change ((1 - _) *ᵥ x) i = 0
    simp [sub_mulVec, show f x = ⟨x, m⟩ from LinearMap.congr_fun e ⟨x, m⟩]
  have key (M : Matrix (Fin N) (Fin N) K) (a : ∀ i, algebraMap K _ ∘ Mᵀ i ∈ X.loc F v) (b : ∀ i, (algebraMap K _ ∘ (1 - M) i) ⬝ᵥ z = 0) :
      z ∈ X.loc F v := by
    convert sum_mem (t := .univ) fun i _ => Submodule.smul_mem _ (z i) (a i)
    funext i
    simpa [dotProduct, sub_mul, one_apply, sub_eq_zero, mul_comm (z _)] using b i
  by_cases m : v ∈ X.P <;> simp only [m, if_true, if_false] at h
  · exact key (1 - M)ᵀ (fun i => Submodule.subset_span ⟨_, by rw [if_pos m]; exact b i, rfl⟩) fun i => h _ (by simpa using a i)
  · exact key M (fun i => Submodule.subset_span ⟨_, by rw [if_neg m]; exact a i, rfl⟩) fun i => h _ (b i)

theorem stable_of {s : List (Kx N₁ N₂ K)} {y F} (h : y ∈ Kron.stable X.P (s.map fun v => (homVertex v).2)) (sh : Shares s F) :
    X.Stable .univ F (toMat y) := fun v _ => by
  refine Submodule.span_le (p := (X.loc F.2 v).comap ((toMat y).map (ev v)).mulVecLin) |>.2 (Set.image_subset_iff.2 fun x hx => mem_loc X fun w hw => ?_)
  suffices ev v (Kron.pair (fun i => w i.1 * x i.2) y) = 0 by
    simpa [Kron.pair, dotProduct, mulVec, toMat, Fintype.sum_prod_type, ev_alg, Finset.mul_sum, mul_assoc, mul_comm (ev v (y _))] using this
  by_cases m : v ∈ X.P <;> simp only [m, if_true, if_false] at hx hw
  · suffices k : _ by simpa [ev_idem, m] using congrArg (ev v) (h.1 (fun i => w i.1 * x i.2) k)
    refine List.forall_mem_map.2 fun u hu => mem_homVertex.2 fun G a z b => ?_
    rw [show toMat (fun i => w i.1 * x i.2) *ᵥ z = (x ⬝ᵥ z) • w by ext i; simp [toMat, mulVec, dotProduct, mul_comm _ (w i), Finset.mul_sum, mul_assoc]]
    obtain l | l := u.chain.total a (sh u hu)
    · simp [hx z (l.1 b)]
    · exact G.2.smul_mem _ (l.2 hw)
  · suffices k : _ by simpa [ev_idem, m] using congrArg (ev v) (h.2 (fun i => w i.1 * x i.2) k)
    refine List.forall_mem_map.2 fun u hu l hl => ?_
    simpa [dotProduct, mulVec, toMat, Fintype.sum_prod_type, Finset.mul_sum, mul_assoc, mul_comm (l _)] using hw _ (mem_homVertex.1 hl F (sh u hu) x hx)

theorem test_toMat {U : Set (Mat K N₁ N₂)} (t : Kron.IsTest .univ U) : Kron.IsTest .univ (toMat ⁻¹' U) :=
  let e : (Fin N₂ × Fin N₁ → Af K) ≃ₜ Mat K N₁ N₂ := Homeomorph.piCurry
  ⟨e.isCompact_preimage.2 t.compact, t.isOpen.preimage e.continuous, Set.subset_univ _⟩

variable [Fact p.Prime] [Algebra ℤ_[p] R]

include X in
theorem dvd_eps (T : Set (Pl K)) (x) : (p : R) ∣ eps p T R x - 1 := by
  obtain ⟨ζ, h⟩ := X.mu
  simpa using X.dvd_eps (R := R) T (m := 1) (fun v _ => ⟨algebraMap K _ ζ, by simpa using h.map_of_injective (algebraMap K (v.adicCompletion K)).injective⟩) x

include X in
theorem eps_eq_one (ch : (p : R) = 0) (T : Set (Pl K)) (x) : eps p T R x = 1 := by simpa [ch, sub_eq_zero] using dvd_eps (R := R) X T x

theorem kernel_cocycle (κ : X.KroneckerData R) : X.IsKernel (kernel κ N₁ N₂) := by
  have h := κ.cocycle (Fin N₂ × Fin N₁)
  have al {χ : Kˣ →* R} (s : List (Kx N₁ N₂ K)) : (Kron.aff _ X.P χ).allowed (s.map (homVertex ·, 0)) := by
    simp only [Kron.aff, List.forall_mem_map]; simp [Kron.along]
  refine ⟨⟨funext fun _ => congrFun h.nil _, fun s _ _ _ a b k => h.dist _ (al s) _ _ (test_toMat a) (test_toMat b) (k.preimage _), ?_, ?_⟩,
    fun s l => funext fun _ => congrFun (h.deg _ (by simpa [mul_comm, mul_left_comm, mul_assoc] using l)) _,
    fun s U _ t => (ArtinSoluble.Z.K.cob_map _ (κ.c _ · _) s).symm.trans (h.closed _ _ (al s) (test_toMat t))⟩
  · intro s U _ t dj
    obtain rfl | ne := eq_or_ne s []
    · exact congrFun h.nil _
    obtain ⟨v, m⟩ := List.exists_mem_of_ne_nil s ne
    refine h.supp _ _ (al s) (test_toMat t) (Set.disjoint_left.2 fun y a b => Set.disjoint_left.1 dj a fun F => stable_of X ?_)
    simpa [Function.comp_def] using b _ (List.mem_map_of_mem m)
  · rintro _ ⟨γ, rfl⟩ s U - t
    refine Eq.trans (congrArg₂ (· * ·) ?_ (congrArg₂ (κ.c _) ?_ ?_)) (h.sym _ (.inl ⟨homSpaceRep γ, rfl⟩) _ _ (al s) (test_toMat t))
    · simp [Side.orientationGenerator, det_homSpaceRep, X.cls_emb]
    · simp [homVertex_map]
    · have b : Function.Bijective (toMat : _ → Mat K N₁ N₂) := (Equiv.curry _ _ _).bijective
      ext y
      change toMat y ∈ X.mvMat γ '' U ↔ _
      simp only [Set.mem_image, b.2.exists, ← toMat_act, b.1.eq_iff]
      rfl

end ArtinAllFields.Zeta.RankOneMeasure
