import Gln.ArtinConjecture.AllFields.EveryField.ParallelLoci.ParallelWeights.EulerCharacteristic
noncomputable section
namespace ArtinAllFields.EF.ParallelLoci.ParallelWeights
open ArtinSoluble ArtinSoluble.Tate Module
variable {p : ℕ} [Fact p.Prime] {K : LimitField p} {S : Set (Place p)} {A κ V : Type} [CommRing A] [CA.IsCNL A] [Field κ] [Algebra A κ]
  [AddCommGroup V] [Module κ V] [Module A V] [IsScalarTower A κ V] [FiniteDimensional κ V]

section
variable {G : Type} [Group G] [TopologicalSpace G] (π : Representation κ G V)
def matRep : MatRep G (Fin (finrank κ V)) κ := (MonoidHomClass.toMonoidHom (LinearMap.toMatrixAlgEquiv (finBasis κ V))).comp π

theorem matRep_apply (g i j) : matRep π g i j = (finBasis κ V).repr (π g (finBasis κ V j)) i := LinearMap.toMatrixAlgEquiv_apply ..

theorem matRep_cont (c : ∀ x, IsCont A (π · x)) : (matRep π).Cont A := fun i j =>
  ((c _).map (((finBasis κ V).coord i).restrictScalars A)).congr fun g => (matRep_apply π g i j).symm

variable (A) in
def contCocyclesMatRepEquiv (J) : contCocycles A π J ≃ₗ[κ] contCocycles A (matRep π).lin J := by
  have e (g x) : (matRep π).lin g ((finBasis κ V).equivFun x) = (finBasis κ V).equivFun (π g x) := LinearMap.toMatrix_mulVec_repr (finBasis κ V) (finBasis κ V) (π g) x
  generalize (finBasis κ V).equivFun = β at e
  refine .trans (.ofEq _ _ (Submodule.ext fun h => ?_)) ((LinearEquiv.piCongrRight fun _ : G => β).ofSubmodule' _)
  change IsContCocycle A π J h ↔ IsContCocycle A _ J fun g => β (h g)
  exact ⟨fun ⟨a, b, c⟩ => ⟨fun _ _ => by rw [a, e, map_add], b.map (β.toLinearMap.restrictScalars A), by simpa using c⟩,
    fun ⟨a, b, c⟩ => ⟨fun _ _ => β.injective (by rw [a, e, map_add]), .of_injective (β.toLinearMap.restrictScalars A) β.injective b, by simpa using c⟩⟩
end

variable {π : Representation κ K.toSubgroup V}

theorem tate_fix (g : K.toSubgroup) (l : Module.Dual κ V) : ((matRep π).tate A).lin g (((finBasis κ V).constr κ).symm l) = ((finBasis κ V).constr κ).symm l ↔
    ∀ x, epsChar _ A κ g * l (π g⁻¹ x) = l x := by
  have : ((matRep π).tate A).lin g (((finBasis κ V).constr κ).symm l) = ((finBasis κ V).constr κ).symm ((epsChar _ A κ g).val • l ∘ₗ π g⁻¹) := by
    rw [MatRep.lin_apply, MatRep.tate_apply, Matrix.smul_mulVec, map_smul]
    congr 1; ext i
    refine .trans ?_ (congrArg l ((finBasis κ V).sum_repr (π g⁻¹ (finBasis κ V i))))
    simp only [map_sum, map_smul, ← matRep_apply]; rfl
  rw [this, EmbeddingLike.apply_eq_iff_eq]; exact LinearMap.ext_iff

def sub {w : Place p} {B : Submodule κ V} (st : ∀ g : Loc K.toSubgroup w, ∀ x ∈ B, π (toK g) x ∈ B) : Representation κ (Loc K.toSubgroup w) B :=
  .subrepresentation (π.comp toK) B st

theorem sub_cont (c : ∀ x, IsCont A (π · x)) {w : Place p} {B : Submodule κ V} (st : ∀ g : Loc K.toSubgroup w, ∀ x ∈ B, π (toK g) x ∈ B) (x) : IsCont A (sub st · x) :=
  .of_injective (B.subtype.restrictScalars A) Subtype.val_injective ((c x).comp (f := toK) (continuous_subtype_val.subtype_mk _))

theorem loc_dim {w : Place p} {β : Representation κ (Loc K.toSubgroup w) V} (pm : (p : A) ∈ nonunits A) (c : ∀ x, IsCont A (β · x)) :
    (∀ I, FiniteDimensional κ (contCocycles A β I)) ∧ (1 + Dual.pDeg K w) * finrank κ V ≤ finrank κ (contCocycles A β ∅) := by
  obtain ⟨f, e⟩ := IsTate.finrank_contCocycles (K := K) (w := w) (r := matRep β) ⟨pm, matRep_cont β c, rfl⟩
  have := (contCocyclesMatRepEquiv A β ∅).symm.finiteDimensional
  exact ⟨fun I => Submodule.finiteDimensional_of_le (S₂ := contCocycles A β ∅) fun h z => ⟨z.mul, z.cont, nofun⟩, by simp [(contCocyclesMatRepEquiv A β ∅).finrank_eq, e]⟩

theorem unr_dim {w : Place p} {β : Representation κ (Loc K.toSubgroup w) V} (pm : (p : A) ∈ nonunits A) (ψ : ℤ_[p] →+* A) (c : ∀ x, IsCont A (β · x))
    (u : ∀ g : Loc K.toSubgroup w, g.1 ∈ w.I → ∀ x, β g x = x) : finrank κ V ≤ finrank κ (contCocycles A β {g | g.1 ∈ w.I}) := by
  have := (loc_dim pm c).1 {g | g.1 ∈ w.I}
  obtain ⟨φ, fr⟩ : ∃ φ : Loc K.toSubgroup w, w.IsFrob K φ := have ⟨φ, h⟩ := w.exists_isFrob K; ⟨⟨φ, h.mem_D, h.1⟩, h⟩
  obtain ⟨ν, νI, νφ⟩ := Cheb.exists_unramChar K w
  obtain ⟨m, fit⟩ := (β φ - 1).eventually_codisjoint_ker_pow_range_pow.exists_forall_of_atTop
  refine (finrank_top κ V).ge.trans ((Submodule.finrank_mono (fit (m + 1) m.le_succ (fun x (z : ((β φ - 1) ^ (m + 1)) x = 0) => ?_) ?_)).trans
    (Submodule.finrank_map_le (LinearMap.proj (φ := fun _ => V) φ) _))
  swap
  · rintro _ ⟨x, rfl⟩
    exact ⟨_, IsContCocycle.cobd (c (((β φ - 1) ^ m) x)) fun g i => u g i _, by rw [pow_succ']; rfl⟩
  let F (a : ℤ_[p]) : V := ∑ k ∈ .range (m + 1), ψ (Ring.choose a (k + 1)) • ((β φ - 1) ^ k) x
  have F0 : F 0 = 0 := by simp [F]
  have F1 (a) : F (1 + a) = x + β φ (F a) := by
    have e := Finset.sum_range_succ' (fun k => ψ (Ring.choose a k) • ((β φ - 1) ^ k) x) (m + 1)
    rw [Finset.sum_range_succ, z, smul_zero, add_zero] at e
    have : F (a + 1) = (β φ - 1) (F a) + x + F a := by
      simp only [F, Ring.choose_succ_succ, map_add, add_smul, Finset.sum_add_distrib, e, map_sum, LinearMap.map_smul_of_tower, pow_succ', End.mul_apply]; simp
    rw [add_comm, this, LinearMap.sub_apply, End.one_apply]; abel
  have cF : IsCont A fun g => F (ν g).toAdd := IsCont.sum _ fun k _ => (IsCont.padic pm ψ ((PadicInt.continuous_choose _).comp (continuous_toAdd.comp ν.2))).smul (.const _)
  clear_value F
  have hφ (b) : F (ν (φ * b)).toAdd = x + β φ (F (ν b).toAdd) := by simp [νφ φ fr, F1]
  have hI (a b : Loc K.toSubgroup w) (i : a.1 ∈ w.I) : F (ν (a * b)).toAdd = F (ν b).toAdd := by simp [νI a i]
  have h1 : F (ν 1).toAdd = 0 := by simpa
  obtain ⟨h, e⟩ : ∃ h : _ → V, ∀ g, F (ν g).toAdd = h g := ⟨_, fun _ => rfl⟩
  simp only [e] at cF hφ hI h1
  have val : h φ = x := by simpa [h1] using hφ 1
  have zero (a : Loc K.toSubgroup w) (i : a.1 ∈ w.I) : h a = 0 := by simpa [h1] using hI a 1 i
  let H : Subgroup (Loc K.toSubgroup w) :=
    { carrier := {a | ∀ b, h (a * b) = h a + β a (h b)}, one_mem' := by simp [h1]
      mul_mem' {a b} x y d := by rw [mul_assoc, x, y, x]; simp [add_assoc]
      inv_mem' {a} x b := by
        have k (b) : h (a⁻¹ * b) = β a⁻¹ (h b - h a) := by have := x (a⁻¹ * b); rw [mul_inv_cancel_left] at this; simp [this]
        have := k 1
        rw [mul_one, h1, zero_sub] at this
        rw [k, this, ← map_add, neg_add_eq_sub] }
  have cl : IsClosed {a | ∀ b, h (a * b) = h a + β a (h b)} := by
    rw [Set.setOf_forall]; exact isClosed_iInter fun b => (cF.comp (continuous_mul_const b)).isClosed_eq (cF.add (c _))
  have iH (a : Loc K.toSubgroup w) (i : a.1 ∈ w.I) : a ∈ H := fun b => by rw [hI _ _ i, zero a i, u _ i, zero_add]
  exact ⟨h, ⟨fun a => (Subgroup.mem_map_iff_mem (K := H) (Subgroup.subtype_injective _)).1 (fr.D_le (H := H.map (Subgroup.subtype _))
    ((w.isClosed_D.inter K.isClosed).isClosedMap_subtype_val _ cl)
    (fun g i => ⟨⟨g, w.I_le_D i.1, i.2⟩, iH _ i.1, rfl⟩) ⟨φ, fun b => by rw [hφ, val], rfl⟩ a.2), cF, zero⟩, val⟩

theorem exists_cond (c : ∀ x, IsCont A (π · x)) (r : (matRep π).IsRep A S) {w : Place p} {B : Submodule κ V} (st : ∀ g : Loc K.toSubgroup w, ∀ x ∈ B, π (toK g) x ∈ B)
    (un : ∀ x, (∀ g : Loc K.toSubgroup w, π (toK g) x - x ∈ B) → x ∈ B) {I}
    (e₂ : (1 + Dual.pDeg K w) * finrank κ B ≤ finrank κ (contCocycles A (sub st) I)) : ∃ (m : ℕ) (φ : (K.toSubgroup → V) →ₗ[κ] Fin m → κ),
    m + Dual.pDeg K w * finrank κ B ≤ finrank κ (localInv ((matRep π).tate A).lin w) + Dual.pDeg K w * finrank κ V ∧
    ∀ J h, IsContCocycle A π J h → φ h = 0 → ∃ x, ∀ g : Loc K.toSubgroup w, h (toK g) - (π (toK g) x - x) ∈ B ∧ (g ∈ I → h (toK g) = π (toK g) x - x) := by
  let ϖ : Representation κ (Loc K.toSubgroup w) V := π.comp toK
  let β := sub st
  obtain ⟨f₁, e₁⟩ := IsTate.finrank_contCocycles (r := matRep ϖ) (r.isTate w)
  replace e₂ : _ ≤ finrank κ (contCocycles A β I) := e₂
  rw [← (contCocyclesMatRepEquiv A _ _).finrank_eq] at e₁
  rw [invariants_loc] at e₁
  have := (contCocyclesMatRepEquiv A ϖ ∅).symm.finiteDimensional
  have := (loc_dim r.p_mem (sub_cont c st)).1 I
  have lm {J h} (z : IsContCocycle A π J h) : loc w h ∈ contCocycles A ϖ ∅ := ⟨fun a b => z.mul (toK a) (toK b), z.cont.comp (continuous_subtype_val.subtype_mk _), nofun⟩
  obtain ⟨Q, cQ⟩ := B.exists_isCompl
  obtain ⟨ψ, hψ⟩ : ∃ ψ : contCocycles A β I × Q →ₗ[κ] contCocycles A ϖ ∅, ∀ y g, (ψ y).1 g = (y.1.1 g).1 + (π (toK g) y.2 - y.2) :=
    ⟨.coprod ⟨⟨fun h => ⟨fun g => h.1 g, fun a b => congrArg Subtype.val (h.2.mul a b), h.2.cont.map (B.subtype.restrictScalars A), nofun⟩, fun _ _ => rfl⟩, fun _ _ => rfl⟩
      ((cobd ϖ ∘ₗ Q.subtype).codRestrict _ fun x => lm (J := ∅) (.cobd (c x) nofun)), fun _ _ => rfl⟩
  have inj : Function.Injective ψ := (injective_iff_map_eq_zero ψ).2 fun y z => by
    have k (g) : _ = (0 : V) := (hψ y g).symm.trans (congrArg (·.1 g) z)
    have : y.2.1 = 0 := Submodule.disjoint_def.1 cQ.1 _ (un _ fun g => (B.add_mem_iff_right (y.1.1 g).2).1 (k g ▸ zero_mem B)) y.2.2
    exact Prod.ext (Subtype.ext (funext fun g => by simpa [this] using k g)) (Subtype.ext this)
  have e := (LinearMap.range ψ).finrank_quotient_add_finrank
  rw [LinearMap.finrank_range_of_inj inj, finrank_prod] at e
  obtain ⟨φ, hφ⟩ := ((finBasis κ (_ ⧸ LinearMap.range ψ)).equivFun.toLinearMap ∘ₗ (LinearMap.range ψ).mkQ).exists_extend
  refine ⟨_, φ ∘ₗ LinearMap.funLeft κ V toK, by have := Submodule.finrank_add_eq_of_isCompl cQ; simp only [Fintype.card_fin, add_mul] at e₁ e₂; omega, fun J h z k => ?_⟩
  obtain ⟨y, e⟩ := (Submodule.Quotient.mk_eq_zero _).1 ((finBasis κ (_ ⧸ LinearMap.range ψ)).equivFun.map_eq_zero_iff.1 ((LinearMap.congr_fun hφ ⟨_, lm z⟩).symm.trans k))
  exact ⟨y.2, fun g => by have := hψ y g; rw [e] at this; rw [show h (toK g) = _ from this]; simpa using y.1.2.unr g⟩

theorem exists_selmer_subspace_unramified {σ τ : Type} [Fintype σ] [Fintype τ] {v : σ → Place p} {w : τ → Place p} (odd : p ≠ 2) (real : ∀ g, g⁻¹ * (complexConjugation p * g) ∈ K.toSubgroup)
    (hS : IsLevel K S) (hv : IsReps K S (Sum.elim v w)) (tame : ∀ j, w j ∉ pPlaces p) (pm : (p : A) ∈ nonunits A) (c : ∀ x, IsCont A (π · x))
    (unr : ∀ g ∈ inertiaOff K.toSubgroup S, π g = 1) (B : σ → Submodule κ V) {b N : ℕ} (hB : ∀ i, Dual.pDeg K (v i) * b ≤ Dual.pDeg K (v i) * finrank κ (B i))
    (st : ∀ i (g : Loc K.toSubgroup (v i)), ∀ x ∈ B i, π (toK g) x ∈ B i) (un : ∀ i x, (∀ g : Loc K.toSubgroup (v i), π (toK g) x - x ∈ B i) → x ∈ B i)
    (I : ∀ i, Set (Loc K.toSubgroup (v i))) (big : ∀ i, (1 + Dual.pDeg K (v i)) * finrank κ (B i) ≤ finrank κ (contCocycles A (sub (st i)) (I i)))
    (fix : ∀ g, finrank κ (LinearMap.ker (π ⟨_, real g⟩ - 1)) + N ≤ b)
    (inv : ∀ l : Module.Dual κ V, (∀ (g : K.toSubgroup) x, epsChar _ A κ g * l (π g⁻¹ x) = l x) → l = 0)
    (deep : ∀ j, ∃ L : Submodule κ (Module.Dual κ V), N ≤ finrank κ L ∧ ∀ l ∈ L, ∀ g : K.toSubgroup, g.1 ∈ (w j).D → ∀ x, epsChar _ A κ g * l (π g⁻¹ x) = l x) :
    ∃ W ≤ contCocycles A π (inertiaOff K.toSubgroup S), FiniteDimensional κ W ∧ finrank κ V + (∑ i, Dual.pDeg K (v i) + Fintype.card τ) * N ≤ finrank κ W ∧
      ∀ h ∈ W, ∀ i, ∃ x, ∀ g : Loc K.toSubgroup (v i), h (toK g) - (π (toK g) x - x) ∈ B i ∧ (g ∈ I i → h (toK g) = π (toK g) x - x) := by
  have := Fintype.ofFinite (𝔾 p ⧸ K.toSubgroup)
  have r : (matRep π).IsRep A S := ⟨pm, matRep_cont π c, fun g m => by simp [matRep, unr g m]⟩
  obtain ⟨fd, e⟩ := finrank_real odd real hS hv r
  have := (finrank_real odd real hS hv (r.tate hS.2)).1
  have := (contCocyclesMatRepEquiv A π (inertiaOff K.toSubgroup S)).symm.finiteDimensional
  rw [← (contCocyclesMatRepEquiv A π _).finrank_eq, Fintype.sum_sum_type, Fintype.card_fin] at e
  change _ = _ + (∑ i, finrank κ (localInv ((matRep π).tate A).lin (v i)) + ∑ j, finrank κ (localInv ((matRep π).tate A).lin (w j))) + _ at e
  choose m φ le hφ using fun i => exists_cond c r (st i) (un i) (big i)
  let Φ := LinearMap.pi φ ∘ₗ (contCocycles A π (inertiaOff K.toSubgroup S)).subtype
  refine ⟨_, Submodule.map_subtype_le _ (LinearMap.ker Φ), inferInstance, ?_, by rintro _ ⟨h, z, rfl⟩ i; exact hφ i _ _ h.2 (congrFun z i)⟩
  have deg : ∑ i, Dual.pDeg K (v i) = K.toSubgroup.index := by simpa [fun j => show Dual.pDeg K (w j) = 0 from if_neg (tame j)] using Selmer.sum_pDeg_level hS hv
  have h₁ := Finset.sum_le_sum (s := .univ) fun i _ => (Nat.add_le_add_left (hB i) _).trans (le i)
  have h₂ : ∑ q, (finrank κ (LinearMap.ker ((matRep π).lin (cc real q) - 1)) + N) ≤ _ := Finset.sum_le_card_nsmul _ _ b fun q _ => by
    refine (Nat.add_le_add_right ((Submodule.finrank_mono ?_).trans (Submodule.finrank_map_le (finBasis κ V).equivFun.toLinearMap _)) N).trans (fix q.out)
    exact (finBasis κ V).equivFun.surjective.forall.2 fun x h => ⟨x, sub_eq_zero.2 ((finBasis κ V).equivFun.injective
      ((LinearMap.toMatrix_mulVec_repr (finBasis κ V) (finBasis κ V) (π (cc real q)) x).symm.trans (sub_eq_zero.1 h))), rfl⟩
  have h₃ : _ ≤ ∑ j, finrank κ (localInv ((matRep π).tate A).lin (w j)) := Finset.card_nsmul_le_sum _ _ N fun j _ => by
    obtain ⟨L, le, h⟩ := deep j
    exact le.trans ((((finBasis κ V).constr κ).symm.finrank_map_eq L).ge.trans (Submodule.finrank_mono (Submodule.map_le_iff_le_comap.2
      fun l m g d => (tate_fix g l).2 (h l m g d))))
  have h₄ := Submodule.finrank_mono ((r.tate hS.2).range_cobd_le S)
  rw [LinearMap.finrank_range_of_inj ((injective_iff_map_eq_zero _).2 (((finBasis κ V).constr (M' := κ) κ).symm.surjective.forall.2 fun l z => ?_))] at h₄
  · have h₅ := (LinearMap.range Φ).finrank_le
    rw [finrank_pi_fintype] at h₅
    simp only [Finset.sum_add_distrib, ← Finset.sum_mul, deg, Finset.sum_const, Finset.card_univ, smul_eq_mul, finrank_fin_fun, Submodule.finrank_map_subtype_eq,
      show Fintype.card (𝔾 p ⧸ K.toSubgroup) = K.toSubgroup.index from Fintype.card_eq_nat_card] at h₁ h₂ h₃ h₄ h₅ ⊢
    linarith [Φ.finrank_range_add_finrank_ker]
  · rw [inv l fun g => (tate_fix g l).1 (sub_eq_zero.1 (congrFun z g)), map_zero]

theorem exists_selmer_subspace [CharZero κ] (ψ : ℤ_[p] →+* A) (L : LimitField p) {σ τ : Type} [Fintype σ] [Fintype τ] {v : σ → Place p} {w : τ → Place p} (odd : p ≠ 2) (real : ∀ g, g⁻¹ * (complexConjugation p * g) ∈ K.toSubgroup)
    (hS : IsLevel K S) (hv : IsReps K S (Sum.elim v w)) (tame : ∀ j, w j ∉ pPlaces p) (pm : (p : A) ∈ nonunits A) (c : ∀ x, IsCont A (π · x))
    (unr : ∀ g ∈ inertiaOff K.toSubgroup S, π (g * g) = 1 ∧ (g.1 ∈ L → π g = 1)) (B : σ → Submodule κ V) {b N : ℕ} (hB : ∀ i, Dual.pDeg K (v i) * b ≤ Dual.pDeg K (v i) * finrank κ (B i))
    (st : ∀ i (g : Loc K.toSubgroup (v i)), ∀ x ∈ B i, π (toK g) x ∈ B i) (un : ∀ i x, (∀ g : Loc K.toSubgroup (v i), π (toK g) x - x ∈ B i) → x ∈ B i)
    (fix : ∀ g, finrank κ (LinearMap.ker (π ⟨_, real g⟩ - 1)) + N ≤ b)
    (inv : ∀ l : Module.Dual κ V, (∀ (g : K.toSubgroup) x, epsChar _ A κ g * l (π g⁻¹ x) = l x) → l = 0)
    (deep : ∀ j, ∃ L : Submodule κ (Module.Dual κ V), N ≤ finrank κ L ∧ ∀ l ∈ L, ∀ g : K.toSubgroup, g.1 ∈ (w j).D → ∀ x, epsChar _ A κ g * l (π g⁻¹ x) = l x) :
    ∃ W ≤ contCocycles A π {g ∈ inertiaOff K.toSubgroup S | π g = 1}, FiniteDimensional κ W ∧ finrank κ V + (∑ i, Dual.pDeg K (v i) + Fintype.card τ) * N ≤ finrank κ W ∧
      ∀ h ∈ W, ∀ i, ∃ x, ∀ g : Loc K.toSubgroup (v i), h (toK g) - (π (toK g) x - x) ∈ B i := by
  obtain ⟨T, hT, off⟩ := L.exists_level
  have ps : IsPrimeSet K (T \ S) := (hT.1.mono le_top).diff hS.stable
  obtain ⟨m, u, hu⟩ := ps.exists_reps
  have z (i) : Dual.pDeg K (u i) = 0 := if_neg fun h => (hu.mem i).2 (hS.2 h)
  have reps : IsReps K (S ∪ T \ S) (Sum.elim (Sum.elim v u) w) := by
    have a (i j g) (m : g ∈ K.toSubgroup) : g • Sum.elim v w i ≠ u j := fun e => (hu.mem j).2 (e ▸ hS.stable g m _ (hv.mem i))
    have b (i j g) (m : g ∈ K.toSubgroup) : g • u j ≠ Sum.elim v w i := fun e => a i j _ (inv_mem m) (inv_smul_eq_iff.2 e.symm)
    refine ⟨?_, fun x m => m.elim (fun m => ?_) fun m => (hu.surj x m).elim fun i h => ⟨.inl (.inr i), h⟩, ?_⟩
    · rintro ((i | i) | i); exacts [.inl (hv.mem (.inl i)), .inr (hu.mem i), .inl (hv.mem (.inr i))]
    · obtain ⟨i | i, h⟩ := hv.surj x m; exacts [⟨.inl (.inl i), h⟩, ⟨.inr i, h⟩]
    rintro ((i | i) | i) ((j | j) | j) g m e
    exacts [by simpa using hv.inj (.inl i) (.inl j) g m e, (a (.inl i) j g m e).elim, by simpa using hv.inj (.inl i) (.inr j) g m e, (b (.inl j) i g m e).elim,
      by simpa using hu.inj i j g m e, (b (.inr j) i g m e).elim, by simpa using hv.inj (.inr i) (.inl j) g m e, (a (.inr i) j g m e).elim,
      by simpa using hv.inj (.inr i) (.inr j) g m e]
  obtain ⟨U, hU⟩ : ∃ U : Fin m → Submodule κ V, ∀ i x, x ∈ U i ↔ ∀ g : K.toSubgroup, g.1 ∈ (u i).I → π g x = x :=
    ⟨fun i => ⨅ (g : K.toSubgroup) (_ : g.1 ∈ (u i).I), LinearMap.eqLocus (π g) 1, by simp⟩
  have sU (i) (g : Loc K.toSubgroup (u i)) (x) (h : x ∈ U i) : π (toK g) x ∈ U i := (hU ..).2 fun j m => by
    simpa using congrArg (π (toK g)) ((hU ..).1 h ((toK g)⁻¹ * j * toK g) ((Place.mem_I_smul (g := g.1)).1 (by rwa [show g.1 • u i = u i from g.2.1])))
  have dU (i : Fin m) := unr_dim (V := U i) (β := sub (sU i)) pm ψ (sub_cont c (sU i)) fun g m x => Subtype.ext ((hU ..).1 x.2 (toK g) m)
  have uU (i x) (h : ∀ g : Loc K.toSubgroup (u i), π (toK g) x - x ∈ U i) : x ∈ U i := (hU ..).2 fun j m => by
    have : π j (π j x - x) = π j x - x := (hU ..).1 (h ⟨j, Place.I_le_D _ m, j.2⟩) j m
    rw [map_sub, ← End.mul_apply, ← map_mul, (unr j ⟨_, (hu.mem i).2, m⟩).1, End.one_apply] at this
    linear_combination (norm := module) (-2⁻¹ : κ) • this
  obtain ⟨W, le, fd, dim, H⟩ := exists_selmer_subspace_unramified odd real (hS.union ps) reps tame pm c
    (fun g ⟨x, n, i⟩ => (unr g ⟨x, mt .inl n, i⟩).2 (off x (fun h => n (.inr ⟨h, mt .inl n⟩)) i)) (Sum.elim B U) (b := b) (Sum.forall.2 ⟨hB, by simp [z]⟩)
    (Sum.forall.2 ⟨st, sU⟩) (Sum.forall.2 ⟨un, uU⟩) (fun | .inl _ => ∅ | .inr i => {g | g.1 ∈ (u i).I})
    (Sum.forall.2 ⟨fun i => (loc_dim pm (sub_cont c (st i))).2, fun i => (show (1 + Dual.pDeg K (u i)) * finrank κ (U i) ≤ finrank κ (U i) by simp [z]).trans
      (dU i)⟩) fix inv deep
  refine ⟨W, fun h m => ⟨(le m).mul, (le m).cont, fun g ⟨⟨x, n, i⟩, one⟩ => ?_⟩, fd, by simpa [z] using dim, fun h m i => (H h m (.inl i)).imp fun _ k g => (k g).1⟩
  by_cases t : x ∈ T
  swap; · exact (le m).unr g ⟨x, by simp [n, t], i⟩
  obtain ⟨j, a, k, rfl⟩ := hu.surj x ⟨t, n⟩
  lift a to K.toSubgroup using k
  replace i := Place.mem_I_smul.1 i
  obtain ⟨y, e⟩ := H h m (.inr j)
  have e : h (a⁻¹ * g * a) = π (a⁻¹ * g * a) y - y := (e ⟨_, Place.I_le_D _ i, (a⁻¹ * g * a).2⟩).2 i
  have := (le m).mul a (a⁻¹ * g * a)
  rw [e, mul_assoc, mul_inv_cancel_left, (le m).mul] at this
  simpa [one] using this

end ArtinAllFields.EF.ParallelLoci.ParallelWeights
