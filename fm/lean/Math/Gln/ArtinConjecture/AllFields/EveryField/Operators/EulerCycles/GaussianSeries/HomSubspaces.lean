import Gln.ArtinConjecture.AllFields.EveryField.Operators.EulerCycles.GaussianSeries.SublatticeLists
import Gln.ArtinConjecture.AllFields.EveryField.Operators.EulerCycles.Defs
import Gln.ArtinConjecture.AllFields.EveryField.Operators.MayerVietoris.AdelicDomains
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.Local.Components
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.ZetaOperator.KernelDefs
noncomputable section
set_option linter.unusedSectionVars false
open scoped Classical ComplexOrder
open Matrix Function
namespace ArtinAllFields.EF.Op.EulerCycleRatio.GaussianSeries₂
open Ch ArtinAllFields.Cx MayerVietoris₅
open ArtinSoluble.Z.K (herm)
attribute [-simp] coe_units_inv
variable {k K J R I M : Type} [Field k] [Field K] [NumberField K] [Algebra k K] {N : ℕ} [Fintype J] [DecidableEq J] [Field R] [AddCommGroup M]

theorem rel_pi {X : J → Type} [∀ v, Nonempty (X v)] {s : Finset I} {c : I → R} {f : I → ∀ v, X v → R} (ℓ : ∀ v, (X v → R) →ₗ[R] R)
    (h : ∀ x : ∀ v, X v, ∑ i ∈ s, c i * ∏ v, f i v (x v) = 0) : ∑ i ∈ s, c i * ∏ v, ℓ v (f i v) = 0 := by
  suffices ∀ (T : Finset J) (x : ∀ v, X v), ∑ i ∈ s, c i * ∏ v, (if v ∈ T then ℓ v (f i v) else f i v (x v)) = 0 by simpa using this .univ (Classical.arbitrary _)
  intro T
  induction T using Finset.induction with
  | empty => simpa using h
  | insert a T n ih =>
    intro x
    have : ∑ i ∈ s, (c i * ∏ v ∈ {a}ᶜ, if v ∈ insert a T then ℓ v (f i v) else f i v (x v)) • f i a = 0 := funext fun y => by
      rw [Finset.sum_apply, Pi.zero_apply, ← ih (update x a y)]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Fintype.prod_eq_prod_compl_mul a, if_neg n, update_self, Pi.smul_apply, smul_eq_mul, mul_assoc]
      congr 2; exact Finset.prod_congr rfl (by simp +contextual)
    simpa only [map_sum, map_smul, smul_eq_mul, mul_assoc, Fintype.prod_eq_prod_compl_mul a, Finset.mem_insert_self, if_true, map_zero] using congrArg (ℓ a) this

theorem exists_extend (ι : k →+* R) (β : (I → k) →ₛₗ[ι] R) : ∃ L : (I → R) →ₗ[R] R, ∀ α, L (ι ∘ α) = β α := by
  let b := Module.Free.chooseBasis k (I → k)
  let c : (I → k) →ₛₗ[ι] I → R := ⟨⟨(ι ∘ ·), fun _ _ => by ext; simp⟩, fun _ _ => by ext; simp⟩
  have li : LinearIndependent R fun x => c (b x) := linearIndependent_iff'.2 fun s g e i hi => by
    let _ := ι.toAlgebra
    refine (Module.forall_dual_apply_eq_zero_iff k _).1 fun l => linearIndependent_iff'.1 b.linearIndependent s (fun i => l (g i)) (funext fun z => ?_) i hi
    have h (x : R) (a : k) : l (x * ι a) = l x * a := by rw [mul_comm, mul_comm _ a]; exact l.map_smul a x
    simpa [c, h] using congrArg l (congrFun e z)
  obtain ⟨L, h⟩ := ((Module.Basis.span li).constr R fun x => β (b x)).exists_extend
  refine ⟨L, LinearMap.congr_fun (f := L.comp c) (b.ext fun x => ?_)⟩
  have := LinearMap.congr_fun h (Module.Basis.span li x)
  rw [Module.Basis.constr_basis] at this
  simpa [Module.Basis.span_apply] using this

variable (J) in
theorem exists_forms (σ : k →+* ℂ) : ∃ H : ArtinSoluble.L.Op.FramedVertex k J → Matrix J J ℂ, (∀ v, ArtinSoluble.L.Op.IsForm σ v.U (H v)) ∧
    ∀ (γ : GL J k) v z w, herm (H (γ • v)) (γ.val.map σ *ᵥ z) (γ.val.map σ *ᵥ w) = herm (H v) z w := by
  have (U : Submodule k (J → k)) : ∃ A : Matrix J J k, A * A = A ∧ ∀ x, A *ᵥ x = 0 ↔ x ∈ U := by
    obtain ⟨g, h⟩ := U.mkQ.exists_rightInverse_of_surjective U.range_mkQ
    refine ⟨(g ∘ₗ U.mkQ).toMatrix', ?_, fun x => ?_⟩
    · rw [← LinearMap.toMatrix'_comp, LinearMap.comp_assoc, ← LinearMap.comp_assoc _ g, h]; rfl
    · rw [LinearMap.toMatrix'_mulVec, LinearMap.comp_apply, map_eq_zero_iff g (LinearMap.injective_of_comp_eq_id _ _ h)]; simp
  choose A idem ker using this
  have he (B : Matrix J J ℂ) z w : herm (Bᵀ * Bᵀᴴ) z w = B *ᵥ z ⬝ᵥ star (B *ᵥ w) := by
    rw [herm, ← mulVec_mulVec, dotProduct_mulVec, ← star_vecMul, vecMul_transpose, vecMul_transpose]
  obtain ⟨B, hB⟩ : ∃ B : ArtinSoluble.L.Op.FramedVertex k J → Matrix J J k, ∀ v, B v = A (v.g⁻¹ • v).U * v.g⁻¹.val := ⟨_, fun _ => rfl⟩
  refine ⟨fun v => ((B v).map σ)ᵀ * ((B v).map σ)ᵀᴴ, fun v => ⟨posSemidef_self_mul_conjTranspose _, fun z => ?_⟩, fun γ v z w => ?_⟩
  · have kr x : B v *ᵥ x = 0 ↔ x ∈ v.U := by
      rw [hB, ← mulVec_mulVec, ker]; exact (mulVec_injective_of_isUnit v.g⁻¹.isUnit).mem_set_image
    rw [he, dotProduct_self_star_eq_zero]
    refine ⟨fun h => ?_, fun h => (Submodule.span_le (p := LinearMap.ker ((B v).map σ).mulVecLin)).2 ?_ h⟩
    · have : z ∈ LinearMap.range ((1 - v.g.val * B v).map σ).mulVecLin := ⟨z, by simp [Matrix.map_sub, h]⟩
      rw [range_mulVecLin] at this
      refine Submodule.span_mono (Set.range_subset_iff.2 fun j => ?_) this
      refine ⟨(1 - v.g.val * B v).col j, (kr _).1 ?_, rfl⟩
      rw [← mulVec_single_one, mulVec_mulVec, mul_sub, mul_one, ← mul_assoc, hB, Units.inv_mul_cancel_right, ← mul_assoc, idem, sub_self, zero_mulVec]
    · rintro _ ⟨x, m, rfl⟩
      exact funext fun j => (σ.map_mulVec _ _ j).symm.trans (by simp [(kr x).2 m])
  · have : B (γ • v) * γ.val = B v := by simp [hB, show (γ • v).g = γ * v.g from rfl, mul_smul, mul_assoc]
    simp only [he, mulVec_mulVec, ← Matrix.map_mul, this]

section
variable {S T : Set (Pl K)} {y : Mat K N N} {Y : Set (Mat K N N)} (γ : GeneralLinearOver K N × GeneralLinearOver K N)

def sl (T : Set (Pl K)) (y : Mat K N N) : Mat K N N := idem Tᶜ • (y - 1) + 1

theorem idem_mul_compl : idem T * idem Tᶜ = 0 := by rw [Lc.idem_compl, mul_sub, mul_one, MayerVietoris₅.idem_mul le_rfl, sub_self]

theorem sl_eq : sl T y = idem Tᶜ • y + idem T • 1 := by rw [sl, Lc.idem_compl]; module

theorem smul_sl (h : S ⊆ Tᶜ) : idem S • sl T y = idem S • y := by rw [sl, smul_add, smul_smul, MayerVietoris₅.idem_mul h, ← smul_add, sub_add_cancel]

theorem sl_move : sl T (move .univ γ y) = move Tᶜ γ (sl T y) := by
  rw [sl_eq, smul_move γ (Set.subset_univ _), move_eq, compl_compl]
  congr 1
  · simp only [← Matrix.smul_mul (idem Tᶜ) (_ * _), ← Matrix.mul_smul (rat γ.2).val, smul_sl le_rfl]
  · rw [sl, smul_add, smul_smul, idem_mul_compl, zero_smul, zero_add]

theorem move_inv : LeftInverse (move T γ⁻¹) (move T γ) ∧ RightInverse (move T γ⁻¹) (move T γ) := by
  constructor <;> intro y <;> simp [← move_mul, move_one]

theorem test_move (h : Kron.IsTest (invOn N S) Y) : Kron.IsTest (invOn N S) (move T γ ⁻¹' Y) :=
  ⟨by rw [← Set.image_eq_preimage_of_inverse (move_inv γ).2 (move_inv γ).1]; exact h.1.image (continuous_move _), h.2.preimage (continuous_move _),
    fun y m v hv e => h.3 m v hv (by simp only [move, det_mul, _root_.map_mul, e, mul_zero, zero_mul])⟩

end

scoped instance actSub : MulAction (GeneralLinearOver K N × GeneralLinearOver K N) (CoordSubspace K N) where
  smul γ F := F.comap γ.2⁻¹.val.mulVecLin
  one_smul F := show F.comap _ = _ by simp
  mul_smul γ δ F := show F.comap _ = (F.comap _).comap _ by simp [Submodule.comap_comp]

scoped instance : CovariantClass (GeneralLinearOver K N × GeneralLinearOver K N) (CoordSubspace K N) (· • ·) (· ≤ ·) := ⟨fun _ _ _ => Submodule.comap_mono⟩

variable (k) in
def hom (F : CoordSubspace K N) : Submodule k (SquareMatrix₁₃ N K) where
  carrier := parab (⊤, F)
  zero_mem' x _ := by simp
  add_mem' a b x m := by rw [add_mulVec]; exact add_mem (a x m) (b x m)
  smul_mem' c l a x m := by rw [smul_mulVec]; exact F.smul_of_tower_mem c (a x m)

variable {F F' : CoordSubspace K N} {U : Submodule k (SquareMatrix₁₃ N K)}

theorem mem_hom {l} : l ∈ hom k F ↔ ∀ x, l *ᵥ x ∈ F := ⟨fun h x => h x trivial, fun h x _ => h x⟩

def img (U : Submodule k (SquareMatrix₁₃ N K)) : CoordSubspace K N := .span K (Set.image2 (· *ᵥ ·) (U : Set (SquareMatrix₁₃ N K)) .univ)

theorem gc : GaloisConnection (img (K := K) (N := N)) (hom k) := fun _ _ => Submodule.span_le.trans Set.image2_subset_iff

theorem col_mem {f} (m : f ∈ F) (x) : vecMulVec f x ∈ hom k F := mem_hom.2 fun y => by simpa [vecMulVec_mulVec] using F.smul_mem (x ⬝ᵥ y) m

theorem hom_bot : hom k (⊥ : CoordSubspace K N) = ⊥ := by ext l; simp [mem_hom, ext_iff_mulVec (B := (0 : SquareMatrix₁₃ N K))]

theorem hom_comap (γ : GeneralLinearOver K N × GeneralLinearOver K N) : (hom k (γ • F)).comap (LinearMap.mulLeftRight k (γ.2.val, γ.1⁻¹.val)) = hom k F := by
  ext l
  rw [Submodule.mem_comap, mem_hom, mem_hom, (mulVec_surjective_iff_isUnit.2 γ.1.isUnit).forall]
  exact forall_congr' fun x => show γ.2⁻¹.val *ᵥ _ ∈ F ↔ _ by simp

variable (k) in
def homSiteVertex (v : (GeneralLinearOver K N × GeneralLinearOver K N) × CoordSubspace K N) : MatrixSiteVertex k K N := (v.1, hom k v.2)

theorem toMV_smul_eq_act (γ : GeneralLinearOver K N × GeneralLinearOver K N) (v) : homSiteVertex k (γ • v) = MatrixSiteVertex.act γ (homSiteVertex k v) := Prod.ext rfl (show hom k (γ • v.2) = (hom k v.2).map _ by
  rw [← hom_comap (F := v.2) γ, Submodule.map_comap_eq_of_surjective fun l => ⟨γ.2⁻¹.val * l * γ.1.val, by simp [mul_assoc]⟩])

theorem isDegenerateHomSimplex_iff {r : List (MatrixSiteVertex k K N)} : IsDegenerateHomSimplex r ↔ ∃ F, (F ≠ ⊤ ∧ ∀ v ∈ r, v.2 ≤ hom k F) ∨ F ≠ ⊥ ∧ ∀ v ∈ r, hom k F ≤ v.2 := .rfl

theorem dead_of_subset {r t : List (MatrixSiteVertex k K N)} (h : IsDegenerateHomSimplex r) (u : t ⊆ r) : IsDegenerateHomSimplex t :=
  h.imp fun _ => .imp (.imp_right fun h v m => h v (u m)) (.imp_right fun h v m => h v (u m))

variable [NeZero N]

theorem hom_le (h : hom k F ≤ hom k F') : F ≤ F' := fun f m => by
  simpa [vecMulVec_mulVec, -mulVec_single] using mem_hom.1 (h (col_mem m (Pi.single 0 1))) (Pi.single 0 1)

theorem hom_eq_top : hom k F = ⊤ ↔ F = ⊤ := ⟨fun h => top_unique (hom_le (le_top.trans h.ge)), fun h => h ▸ gc.u_top⟩

theorem of_inc (ρ : GeneralLinearOver K N × GeneralLinearOver K N → M →+ M) (A : AddSubgroup M)
    (T : List (MatrixSiteVertex k K N) → M) (T₁ : ∀ r, IsDegenerateHomSimplex r → T r = 0) (T₂ : ∀ γ r, T (r.map (MatrixSiteVertex.act γ)) = ρ γ (T r)) (T₃ : ∀ r, cob T r = 0)
    (b : List ((GeneralLinearOver K N × GeneralLinearOver K N) × CoordSubspace K N) → M) (b₁ : ∀ s, Thin s → b s = 0) (b₂ : ∀ γ s, b (List.map (γ • ·) s) = ρ γ (b s))
    (mem : ∀ s, Inc s → T (s.map (homSiteVertex k)) - cob b s ∈ A) :
    ∃ β : List (MatrixSiteVertex k K N) → M, (∀ r, IsDegenerateHomSimplex r → β r = 0) ∧ (∀ γ r, β (r.map (MatrixSiteVertex.act γ)) = ρ γ (β r)) ∧ ∀ r, T r - cob β r ∈ A := by
  refine exists_cob ρ A MatrixSiteVertex.act IsDegenerateHomSimplex (homSiteVertex k) (fun v => (v.1, img v.2)) toMV_smul_eq_act (fun γ v => Prod.ext rfl ?_) ?_ ?_ ?_ T T₁ T₂ T₃ b b₁ b₂ mem
  · refine eq_of_forall_ge_iff ((MulAction.surjective γ).forall.2 fun F => Iff.trans ?_ ((MayerVietoris₅.iso γ).le_iff_le (x := img v.2) (y := F)).symm)
    rw [gc.le_iff_le, gc.le_iff_le, MatrixSiteVertex.act, Submodule.map_le_iff_le_comap, hom_comap]
  · rintro s (h | h) <;> simp only [isDegenerateHomSimplex_iff, List.forall_mem_map]
    exacts [⟨_, .inl ⟨h, fun v m => gc.monotone_u (mem_Icc m).2⟩⟩, ⟨_, .inr ⟨h, fun v m => gc.monotone_u (mem_Icc m).1⟩⟩]
  · simp only [isDegenerateHomSimplex_iff]
    rintro r ⟨F, ⟨n, h⟩ | ⟨n, h⟩⟩
    · exact .inl (ne_top_of_le_ne_top n (iSup₂_le (List.forall_mem_map.2 fun v m => gc.l_le (h v m))))
    · exact .inr (ne_bot_of_le_ne_bot n (le_iInf₂ (List.forall_mem_map.2 fun v m => hom_le ((h v m).trans (gc.le_u_l _)))))
  · simp only [isDegenerateHomSimplex_iff]
    refine fun r t h e => h.imp fun F => .imp (.imp_right fun h v hv => ?_) (.imp_right fun h v hv => ?_) <;> obtain ⟨x, m, rfl | rfl⟩ := e v hv
    exacts [gc.monotone_u (gc.l_le (h x m)), h _ m, (h x m).trans (gc.le_u_l _), h _ m]

end ArtinAllFields.EF.Op.EulerCycleRatio.GaussianSeries₂
