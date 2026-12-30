import Gln.AnabelianGeometry.ProPGrothendieckConjecture.FreeGroupTowers.Statements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupTowers.TowerInAlgebraicClosure
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesBelowTowers.MaximalProPQuotient
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPCurveGroup.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocal.Converse.UnramifiedSurfaceGroups

noncomputable section
namespace ProPGrothendieck.FreeGroupTowers
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.SecondMomentDistributions Matrix
open AbsoluteGrothendieck.L0 (Qb)
@[ext] structure vectorMatrixGroup (R : Type) (r : ℕ) where
  v : Fin r → R
  m : Matrix (Fin r) (Fin r) R
section
variable {R : Type} [CommRing R] {r : ℕ}
instance vectorMatrixGroupMul : Mul (vectorMatrixGroup R r) := ⟨fun x y => ⟨x.v + y.v, x.m + y.m + vecMulVec x.v y.v⟩⟩
instance vectorMatrixGroupOne : One (vectorMatrixGroup R r) := ⟨⟨0, 0⟩⟩
instance vectorMatrixGroupInv : Inv (vectorMatrixGroup R r) := ⟨fun x => ⟨-x.v, vecMulVec x.v x.v - x.m⟩⟩
theorem vectorMatrixGroup_mul_v (x y : vectorMatrixGroup R r) : (x * y).v = x.v + y.v := rfl
theorem vectorMatrixGroup_mul_m (x y : vectorMatrixGroup R r) : (x * y).m = x.m + y.m + vecMulVec x.v y.v := rfl
theorem vectorMatrixGroup_one_v : (1 : vectorMatrixGroup R r).v = 0 := rfl
theorem vectorMatrixGroup_one_m : (1 : vectorMatrixGroup R r).m = 0 := rfl
theorem vectorMatrixGroup_inv_v (x : vectorMatrixGroup R r) : x⁻¹.v = -x.v := rfl
theorem vectorMatrixGroup_inv_m (x : vectorMatrixGroup R r) : x⁻¹.m = vecMulVec x.v x.v - x.m := rfl
instance vectorMatrixGroupGroup : Group (vectorMatrixGroup R r) := Group.ofLeftAxioms
  (fun x y z => by ext <;> simp [vectorMatrixGroup_mul_v, vectorMatrixGroup_mul_m, vecMulVec_apply] <;> ring)
  (fun x => by ext <;> simp [vectorMatrixGroup_mul_v, vectorMatrixGroup_mul_m, vectorMatrixGroup_one_v, vectorMatrixGroup_one_m])
  (fun x => by ext <;> simp [vectorMatrixGroup_mul_v, vectorMatrixGroup_mul_m, vectorMatrixGroup_one_v, vectorMatrixGroup_one_m, vectorMatrixGroup_inv_v, vectorMatrixGroup_inv_m, vecMulVec_apply])
theorem vectorMatrixGroup_prod_commutator {n : ℕ} (a b : Fin n → vectorMatrixGroup R r) : (List.ofFn fun i => a i * b i * (a i)⁻¹ * (b i)⁻¹).prod =
    ⟨0, ∑ i, (vecMulVec (a i).v (b i).v - vecMulVec (b i).v (a i).v)⟩ := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.ofFn_succ, List.prod_cons, ih, Fin.sum_univ_succ]
    ext <;> simp [vectorMatrixGroup_mul_v, vectorMatrixGroup_mul_m, vectorMatrixGroup_inv_v, vectorMatrixGroup_inv_m, vecMulVec_apply]
    ring
end
def vectorMatrixGroupEquiv (R : Type) (r : ℕ) : vectorMatrixGroup R r ≃ (Fin r → R) × (Fin r → Fin r → R) := ⟨fun x => (x.v, x.m), fun x => ⟨x.1, x.2⟩, fun _ => rfl, fun _ => rfl⟩
theorem rank_le_of_isotropic_spanning {R : Type} [Field R] {r n : ℕ} (u v : Fin n → Fin r → R) (h : ∑ i, (vecMulVec (u i) (v i) - vecMulVec (v i) (u i)) = 0)
    (s : ∀ c, (∀ i, u i ⬝ᵥ c = 0) → (∀ i, v i ⬝ᵥ c = 0) → c = 0) : r ≤ n := by
  have k : ∀ A : Matrix (Fin n ⊕ Fin n) (Fin r) R, (∀ c, A *ᵥ c = 0 → c = 0) → A.rank = r := fun A a => by
    rw [rank, LinearMap.finrank_range_of_inj ((injective_iff_map_eq_zero _).2 a), Module.finrank_fin_fun]
  have := rank_add_rank_le_card_of_mul_eq_zero (A := (Matrix.of (Sum.elim u v))ᵀ) (B := Matrix.of (Sum.elim v (-u))) (by
    ext a b
    simpa [mul_apply, Matrix.sum_apply, vecMulVec_apply, sub_eq_add_neg, Finset.sum_add_distrib] using congrFun (congrFun h a) b)
  rw [rank_transpose, k (.of (Sum.elim u v)) fun c e => s c (fun i => congrFun e (.inl i)) fun i => congrFun e (.inr i),
    k (.of (Sum.elim v (-u))) fun c e => s c (fun i => neg_eq_zero.1 ((neg_dotProduct (u i) c).symm.trans (congrFun e (.inr i)))) fun i => congrFun e (.inl i)] at this
  simp at this
  omega
theorem rank_le_genus_of_free_quotient {p : ℕ} [Fact p.Prime] {E F : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [Group F] [TopologicalSpace F] {n r : ℕ}
    {α β : Fin n → E} {x : Fin 0 → E} (h : CurveSurfaceGroup.Pre p α β x) {e : Fin r → (⊤ : Subgroup F)} (f : FreeSys p ⊤ r e) (q : E →* F)
    (c : Continuous q) (s : Function.Surjective q) : r ≤ n := by
  have : Finite (vectorMatrixGroup (ZMod p) r) := .of_equiv _ (vectorMatrixGroupEquiv _ r).symm
  obtain ⟨t, ⟨l, o⟩, -⟩ := f (vectorMatrixGroup (ZMod p) r) (.of_card (n := r + r * r) (by
    rw [Nat.card_congr (vectorMatrixGroupEquiv _ r)]; simp [pow_add, pow_mul])) fun i => ⟨Pi.single i 1, 0⟩
  let w : E →* vectorMatrixGroup (ZMod p) r := t.comp (q.codRestrict ⊤ fun _ => trivial)
  have hw : IsLocallyConstant w := l.comp_continuous (c.subtype_mk _)
  refine rank_le_of_isotropic_spanning (fun i => (w (α i)).v) (fun i => (w (β i)).v) ?_ fun y a b => funext fun i => ?_
  · have := congrArg w h.1
    rw [ClosedSurfaceTowers.Cv.rel_nil_eq_prod_commutators, map_list_prod, List.map_ofFn, map_one] at this
    simp only [Function.comp_def, map_mul, map_inv] at this
    exact congrArg vectorMatrixGroup.m ((vectorMatrixGroup_prod_commutator _ _).symm.trans this)
  let φ : vectorMatrixGroup (ZMod p) r →* Multiplicative (ZMod p) := .mk' (fun z => .ofAdd (z.v ⬝ᵥ y)) fun a b => add_dotProduct a.v b.v y
  obtain ⟨z, hz⟩ := s (e i)
  have := DFunLike.congr_fun (ClosedSurfaceTowers.Cv.locallyConstant_hom_ext_of_generators h (.of_card (n := 1) (by simp)) (φ.comp w) 1 (hw.comp φ) (.const 1) a b nofun) z
  rw [MonoidHom.comp_apply, show w z = _ from (congrArg t (Subtype.ext hz)).trans (o i)] at this
  exact ((single_dotProduct y 1 i).trans (one_mul _)).symm.trans this
theorem exists_continuous_surjective_of_ker_le {A E F : Type} [Group A] [TopologicalSpace A] [CompactSpace A] [Group E] [TopologicalSpace E] [T2Space E] [Group F]
    [TopologicalSpace F] (π : A →* E) (ρ : A →* F) (a : Continuous π) (b : Function.Surjective π) (c : Continuous ρ) (d : Function.Surjective ρ)
    (h : π.ker ≤ ρ.ker) : ∃ q : E →* F, Continuous q ∧ Function.Surjective q := by
  have hq : π.liftOfSurjective b ⟨ρ, h⟩ ∘ π = ρ := funext fun γ => π.liftOfRightInverse_comp_apply ..
  rw [← hq] at c d
  exact ⟨_, (a.isClosedMap.isQuotientMap a b).continuous_iff.2 c, d.of_comp⟩
theorem free_rank_le_genus {p : ℕ} [Fact p.Prime] {k G : Type} [Field k] [CharZero k] [IsAlgClosed k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G] {r n : ℕ} {e : Fin r → (⊤ : Subgroup G)} (hP : ProP p G) (he : FreeSys p ⊤ r e)
    (hι : Nonempty (k →+* Qb p)) (T : BranchedGaloisCover k G) (hT : T.IsFreeOnPlacesWithGenus n) : r ≤ n := by
  obtain ⟨⟨R⟩, hR⟩ := rep_of p k G T
  obtain ⟨rfl, hI⟩ := (hR R hP).2 n hT
  obtain ⟨-, ⟨E, _, _, _, _, _, _, π, hπ⟩, -⟩ := CurveSurfaceGroup.curveGroupExists_holds p k R.M (AlgebraicClosure R.M) ∅
  obtain ⟨α, β, x, h⟩ := pk p k R.M _ E π ∅ hι hπ
  have : CharZero R.M := charZero_of_injective_algebraMap (algebraMap k R.M).injective
  obtain ⟨q, a, b⟩ := exists_continuous_surjective_of_ker_le π R.π hπ.1 hπ.2.1 R.cont R.surj fun γ u => hI γ fun N a b c d =>
    (hπ.2.2 γ).1 u N a b c fun W O δ m i => d W O m i.1 δ i.2
  exact rank_le_genus_of_free_quotient h he q a b

theorem allFreeTowerIsomorphism_of_schreier (hS : allFreeProPSchreier) : allFreeTowerIsomorphism := by
  intro p _ k _ _ _ G _ _ _ _ _ _ r hF hι T V n hU hV hn
  obtain ⟨-, hP, -, e, he⟩ := (hS p G r hF).2.2 V hV
  have : CompactSpace V := isCompact_iff_compactSpace.1 (V.isClosed_of_isOpen hV).isCompact
  have hx : fx k T.af V = fx k (T.af.comp V.subtype) ⊤ :=
    congrArg (IntermediateField.adjoin k) (Set.ext fun z => ⟨fun h d _ => h d d.2, fun h d hd => h ⟨d, hd⟩ trivial⟩)
  rw [hx] at hn
  let T1 : BranchedGaloisCover k V := ⟨T.KK, T.af.comp V.subtype, ⟨fun f c => T.lin.1 f c, fun z => (T.lin.2 z).preimage continuous_subtype_val⟩,
    T.inj.comp Subtype.val_injective, ⟨n, hn⟩, ∅, fun O d a b => absurd (Subtype.ext (hU O d b)) a⟩
  exact free_rank_le_genus hP he hι T1 ⟨hn, fun O d b => Subtype.ext (hU O d b)⟩

example (p : ℕ) [Fact p.Prime] (k G : Type) [Field k] [CharZero k] [IsAlgClosed k] [Group G] [TopologicalSpace G] (r : ℕ) :
    (∀ (V : OpenSubgroup G) (T : BranchedGaloisCover k G) (_ : k →+* Qb p) (e : Fin r → (⊤ : Subgroup G)), FreeSys p ⊤ r e → ProP p G → 1 < r → p ≠ 2 →
      (¬ ∃ d ≠ (1 : G), ∃ O : Place k T.KK, ∀ z, z ∈ O.1 ↔ T.af d z ∈ O.1) →
      ∀ n, IsFunctionFieldOfGenus k (fx k T.af V.toSubgroup) n → (r - 1) * V.toSubgroup.index < n) ↔ FreeTowerCupProductsVanish p k G r :=
  ⟨fun h ⟨a, b, c, e, d⟩ ⟨ι⟩ T V n u o g => (Nat.mul_comm _ _).trans_lt <| h ⟨V, o⟩ T ι e d b c a (fun ⟨y, i, O, j⟩ => i (u O y j)) n g,
    fun h V T ι e d b c a u n g => (Nat.mul_comm _ _).trans_lt <| h ⟨a, b, c, e, d⟩ ⟨ι⟩ T V n (fun O y j => by_contra fun i => u ⟨y, i, O, j⟩) V.isOpen g⟩
end ProPGrothendieck.FreeGroupTowers
