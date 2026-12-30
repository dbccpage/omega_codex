import Gln.AnabelianGeometry.Foundations.Statements.CuspFormsGLn.HoweMean
import Gln.AnabelianGeometry.Foundations.AutomorphicForms.ConstantTerm.UnipotentCommutation
import Gln.AnabelianGeometry.Foundations.HarmonicAnalysis.AdelicFourier.Part01
import Gln.AnabelianGeometry.Foundations.GroupTheory.DoubleCosetMass.Part06
import Gln.AnabelianGeometry.Foundations.AutomorphicForms.CuspFormsGLn.Part07
import Gln.AnabelianGeometry.Foundations.AutomorphicForms.Whittaker.Part04
import Gln.AnabelianGeometry.Foundations.AutomorphicForms.CuspFormsGLn.FiniteSupport
noncomputable section
open Classical Pointwise
namespace PadicSections.G.FunctionFieldLanglands.B2
open DoubleCosetMass (ms HasFiniteDoubleCosetSupport IsBiInvariant₂ po)

theorem finite_and_mass_sum_translates (m0 : DoubleCosetMass.M0) {G Om T : Type} [Group G] [Field Om] [CharZero Om] {Δ J : Subgroup G} {f : G → Om} (hf : HasFiniteDoubleCosetSupport Δ J f)
    (x : T → G) (hx : ∀ t, ∀ δ ∈ Δ, x t * δ = δ * x t) (s : Finset T) :
    HasFiniteDoubleCosetSupport Δ J (fun g => ∑ t ∈ s, f (x t * g)) ∧ ms Δ J (fun g => ∑ t ∈ s, f (x t * g)) = s.card * ms Δ J f := by
  induction s using Finset.induction_on with
  | empty => exact ⟨⟨fun _ _ _ _ _ => rfl, by simp, by simp⟩, by simp [ms]⟩
  | insert t s ht ih =>
    have h1 := (m0 G Om Δ J f f hf).2.2.2 (x t)⁻¹ 1
    have e : MulAut.conj (x t)⁻¹ • Δ = Δ := by
      ext z
      rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, ← map_inv, inv_inv, MulAut.smul_def, MulAut.conj_apply]
      refine ⟨fun h => ?_, fun h => by rwa [hx t z h, mul_inv_cancel_right]⟩
      have := hx t _ h
      rw [inv_mul_cancel_right, mul_right_inj] at this
      rwa [this] at h
    simp only [e, map_one, one_smul, inv_inv, mul_one] at h1
    have h2 := (m0 G Om Δ J _ _ h1.1).1 ih.1
    simp only [Finset.sum_insert ht, Finset.card_insert_of_notMem ht]
    refine ⟨h2.1, h2.2.trans ?_⟩
    rw [h1.2, ih.2]; push_cast; ring

variable {ka K : Type} [Field ka] [Field K] [Algebra ka K] {Om : Type} [Field Om] {k j : ℕ}

variable (j) in
def OffDiagonalBlockMatrix : (Fin k × Fin k → K) →ₗ[K] Matrix (Fin k) (Fin k) K where
  toFun y := Matrix.of fun a b => if (a : ℕ) < j ∧ j ≤ b then y (a, b) else 0
  map_add' y z := by ext a b; simp only [Matrix.of_apply, Matrix.add_apply]; split_ifs <;> simp
  map_smul' c y := by ext a b; simp

variable (j) in
def UnipotentConjugationMap (c : GL (Fin k) K) : (Fin k × Fin k → K) →ₗ[K] (Fin k × Fin k → K) where
  toFun y p := (c.val * OffDiagonalBlockMatrix j y * c⁻¹.val - OffDiagonalBlockMatrix j y) p.1 p.2 + y p
  map_add' y z := by
    ext p; simp only [map_add, mul_add, add_mul, Matrix.sub_apply, Matrix.add_apply, Pi.add_apply]; ring
  map_smul' a y := by
    ext p
    simp only [map_smul, Matrix.mul_smul, Matrix.smul_mul, Matrix.sub_apply, Matrix.smul_apply, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

theorem offDiagonalBlockMatrix_unipotentConjugationMap {c : GL (Fin k) K} (hc : c ∈ MaximalParabolicSubgroup₂ k j K) (y) : OffDiagonalBlockMatrix j (UnipotentConjugationMap j c y) = c.val * OffDiagonalBlockMatrix j y * c⁻¹.val := by
  ext a b
  change (if _ then ((c.val * OffDiagonalBlockMatrix j y * c⁻¹.val) a b - (if _ then _ else _)) + _ else _) = _
  split_ifs with p
  · ring
  · symm
    simp only [Matrix.mul_apply, Finset.sum_mul]
    refine Finset.sum_eq_zero fun b' _ => Finset.sum_eq_zero fun a' _ => ?_
    change _ * (if _ then _ else _) * _ = _
    split_ifs with q
    · by_cases h : (a : ℕ) < j
      · rw [blockTriangular_of_mem_parabolic (inv_mem hc) (Bool.lt_iff.2 ⟨decide_eq_false fun r => p ⟨h, r⟩, decide_eq_true q.2⟩), mul_zero]
      · rw [blockTriangular_of_mem_parabolic hc (Bool.lt_iff.2 ⟨decide_eq_false (not_le.2 q.1), decide_eq_true (not_lt.1 h)⟩), zero_mul, zero_mul]
    · simp

theorem exists_surjective_mul_unipotent_eq {γ : Fam ka K k} (hγ : γ ∈ cG ka (MaximalParabolicSubgroup₂ k j K)) : ∃ L : Matrix (Fin k × Fin k) (Fin k × Fin k) K,
    Function.Surjective L.mulVec ∧ ∀ u : PlaceIndexedVector ka K _, γ * uj j u = uj j (fun i V => ∑ p, L i p * u p V) * γ := by
  obtain ⟨c, hc, rfl⟩ := (mem_constSubgroup_iff _ _).1 hγ
  refine ⟨LinearMap.toMatrix' (UnipotentConjugationMap j c), fun y => ⟨UnipotentConjugationMap j c⁻¹ y, ?_⟩, fun u => ?_⟩
  · rw [LinearMap.toMatrix'_mulVec]
    ext p
    change (c.val * OffDiagonalBlockMatrix j (UnipotentConjugationMap j c⁻¹ y) * c⁻¹.val - OffDiagonalBlockMatrix j (UnipotentConjugationMap j c⁻¹ y)) p.1 p.2 + ((c⁻¹.val * OffDiagonalBlockMatrix j y * c⁻¹⁻¹.val - OffDiagonalBlockMatrix j y) p.1 p.2 + y p) = _
    rw [offDiagonalBlockMatrix_unipotentConjugationMap (inv_mem hc), inv_inv, ← mul_assoc, ← mul_assoc, Units.mul_inv, one_mul, Units.mul_inv_cancel_right]
    simp only [Matrix.sub_apply]; ring
  · funext V; ext1
    have : UpperRightAdelicMatrix j (fun i V => ∑ p, LinearMap.toMatrix' (UnipotentConjugationMap j c) i p * u p V) V = c.val * UpperRightAdelicMatrix j u V * c⁻¹.val := by
      refine Eq.trans ?_ (offDiagonalBlockMatrix_unipotentConjugationMap hc fun p => u p V)
      rw [← LinearMap.toMatrix'_mulVec]; rfl
    simp only [Pi.mul_apply, Units.val_mul, uj_val_eq_one_add_upperRightAdelicMatrix, this, cst, mul_add, add_mul, Units.inv_mul_cancel_right, mul_one, one_mul]

theorem unipotent_radical_mul_comm (u w : PlaceIndexedVector ka K (Fin k × Fin k)) : uj j u * uj j w = uj j w * uj j u := by
  rw [← uj_add₂, ← uj_add₂, add_comm]

theorem unipotent_radical_zero : uj j (0 : PlaceIndexedVector ka K (Fin k × Fin k)) = 1 := by
  have := uj_add₂ (j := j) (u := (0 : PlaceIndexedVector ka K (Fin k × Fin k))) (w := 0)
  rwa [add_zero, left_eq_mul] at this

theorem unipotent_radical_neg_mul (u : PlaceIndexedVector ka K (Fin k × Fin k)) : uj j (-u) * uj j u = 1 := by
  rw [← uj_add₂, neg_add_cancel, unipotent_radical_zero]

variable (ka K k j) in
def RationalUnipotentSubgroup : Subgroup (Fam ka K k) where
  carrier := {x | ∃ y, x = uj j (cV y)}
  one_mem' := ⟨0, unipotent_radical_zero.symm⟩
  mul_mem' := by rintro _ _ ⟨y, rfl⟩ ⟨z, rfl⟩; exact ⟨y + z, uj_add₂.symm⟩
  inv_mem' := by rintro _ ⟨y, rfl⟩; exact ⟨-y, (eq_inv_of_mul_eq_one_left (unipotent_radical_neg_mul (cV y))).symm⟩

theorem rationalUnipotentSubgroup_le_constants : RationalUnipotentSubgroup ka K k j ≤ cG ka (MaximalParabolicSubgroup₂ k j K) := by
  rintro _ ⟨y, rfl⟩
  by_cases hP : Nonempty (P ka K)
  · obtain ⟨V⟩ := hP
    refine Subgroup.subset_closure ⟨uj j (cV y) V, Subgroup.subset_closure fun a b p q => ?_, rfl⟩
    have : b < a := lt_of_lt_of_le (α := ℕ) p q
    exact (upperUnipotent_blockUnipotent a b this.le).trans (if_neg this.ne')
  · convert Subgroup.one_mem _
    funext V; exact (hP ⟨V⟩).elim

theorem isDeg_uj_mul_iff (u : PlaceIndexedVector ka K (Fin k × Fin k)) (g : Fam ka K k) (d) : IsDeg (uj j u * g) d ↔ IsDeg g d := by
  have : ∀ V, (uj j u V).val.det = 1 := fun V => by
    rw [Matrix.det_of_isUpperTriangular fun a b (h : b < a) => (upperUnipotent_blockUnipotent a b h.le).trans (if_neg h.ne')]
    exact Finset.prod_eq_one fun a _ => (upperUnipotent_blockUnipotent a a le_rfl).trans (if_pos rfl)
  simp only [IsDeg, Pi.mul_apply, Units.val_mul, Matrix.det_mul, this, one_mul]

theorem exists_divisor_lowerBound_of_finite {T : Type} {s : Set T} (hs : s.Finite) (E : T → B.HDiv ka K) : ∃ D, ∀ t ∈ s, D ≤ E t := by
  obtain ⟨D, h⟩ := (hs.image E).bddBelow
  exact ⟨D, fun t ht => h ⟨t, ht, rfl⟩⟩

theorem partialSubgroupMassIdentity_of_lemmas (m0 : DoubleCosetMass.M0) (c0 : C0) : PartialSubgroupMassIdentity := by
  intro ka K Om _ _ _ _ gen K0 om ψ k fr N j d f au hf
  have := fr.2.2.1
  have ex := exists_isRep_of_isGlobalCharacterFrame fr
  have sm : ∀ {D} {f : PlaceIndexedVector ka K (Fin k × Fin k) → Om}, HasDivisorLevel D f → IsInvariantModDivisorAndRational f := fun h => ⟨_, h⟩
  have F := adelicFourier_mean_holds ka K Om gen K0 om ψ k fr (Fin k × Fin k)
  obtain ⟨-, gc, g3⟩ := adelic_group_properties_holds ka K Om gen K0 om ψ k fr
  obtain ⟨gJ, -, gS, -⟩ := g3 N au.1
  have aU : ∀ u, AdV u → IsAdelicFamily (uj j u : Fam ka K k) := fun u h =>
    (((c0 ka K Om gen K0 om ψ k fr N 0).2 j).2 _ u ⟨au.1, fun _ _ _ _ _ _ => rfl⟩ (gc 1).1 h).2.1
  have ca : ∀ x g : Fam ka K k, IsAdelicFamily x → IsAdelicFamily (x * g) → IsAdelicFamily g := fun x g p q => by
    simpa only [inv_mul_cancel_left] using adelic_mul (adelic_inv p) q
  have lv : ∀ g : Fam ka K k, ∃ D : B.HDiv ka K, IsAdelicFamily g → ∀ a, InV D a → ∃ h ∈ AdelicCongruenceSubgroup k N, uj j a * g = g * h := fun g => by
    by_cases hg : IsAdelicFamily g
    · obtain ⟨N', p, -, q⟩ := (gS g hg).2
      exact ⟨-N', fun _ a ha => ⟨_, (gJ _).2 (q _ (kn_uj_of_inV_neg (j := j) (au.1.trans p) fr.2.2.2.2.1.2.2.1 ha)), by group⟩⟩
    · exact ⟨0, fun h => (hg h).elim⟩
  choose E hE using lv
  have st : ∀ g, IsAdelicFamily g → Finite (DoubleCosetMass.DoubleCosetStabilizer (cG ka (MaximalParabolicSubgroup₂ k j K)) (AdelicCongruenceSubgroup k N) g) := fun g hg =>
    finite_stabilizer_of_le (Subgroup.closure_mono (Set.image_mono (Set.subset_univ _))) _ _ (gS g hg).1
  obtain ⟨f0, h0, p0, s0⟩ := exists_finiteSupport_poincare_eq rationalUnipotentSubgroup_le_constants hf
  have a0 : ∀ g, f0 g ≠ 0 → IsAdelicFamily g := fun g h => (ite_ne_right_iff.1 (s0 g h)).1.1
  obtain ⟨D, hD⟩ := exists_divisor_lowerBound_of_finite h0.2.1 fun c => E c.out
  have l1 : ∀ g a, InV D a → f0 g ≠ 0 → f0 (uj j a * g) = f0 g := fun g a ha hg => by
    have e := Quot.out_eq (Quot.mk _ g : DoubleCosetMass.DoubleCosetQuotient₃ (RationalUnipotentSubgroup ka K k j) (AdelicCongruenceSubgroup k N))
    have hg' := hg
    rw [← eq_of_doubleCoset_mk_eq_of_iv h0.1 e] at hg'
    obtain ⟨h', q', e'⟩ := hE _ (a0 _ hg') a fun i => boundedAdeles_mono (hD _ hg') (ha i)
    obtain ⟨_, ⟨y, rfl⟩, h, q, e2⟩ := (doubleCoset_mk_eq_iff _ _ _ _).1 e
    generalize Quot.out _ = x at e' e2
    subst e2
    rw [h0.1 _ _ ⟨y, rfl⟩ _ q, ← h0.1 x _ ⟨y, rfl⟩ _ (mul_mem q' q), ← mul_assoc, ← mul_assoc, unipotent_radical_mul_comm, mul_assoc _ _ x, e']
    simp only [mul_assoc]
  have l2 : ∀ g a, InV D a → f0 (uj j a * g) = f0 g := fun g a ha => by
    by_cases hg : f0 g = 0
    · by_contra h
      have := l1 _ (-a) (fun i => neg_mem (ha i)) (hg ▸ h)
      rw [← mul_assoc, unipotent_radical_neg_mul, one_mul] at this
      exact h this.symm
    · exact l1 g a ha hg
  have ly : ∀ g y, f0 (uj j (cV y) * g) = f0 g := fun g y => by
    simpa only [mul_one] using h0.1 g _ ⟨y, rfl⟩ 1 (one_mem _)
  have l3 : ∀ g, HasDivisorLevel D fun u => f0 (uj j u * g) := fun g u y a _ ha => by
    beta_reduce
    rw [add_comm, add_comm u, uj_add₂, uj_add₂, mul_assoc, l2 _ _ ha, mul_assoc, ly]
  obtain ⟨R, hR⟩ := ex D
  have hQ : ((R.card : Om) ^ Fintype.card (Fin k × Fin k)) ≠ 0 := pow_ne_zero _ (card_representatives_ne_zero hR)
  obtain ⟨h1, m1⟩ := finite_and_mass_sum_translates m0 h0 (fun u : Fin k × Fin k → R => uj j fun i => (u i).1)
    (by rintro t _ ⟨y, rfl⟩; exact unipotent_radical_mul_comm _ _) Finset.univ
  obtain ⟨-, h2, m2, -⟩ := m0 _ Om _ _ _ (fun _ => ((R.card : Om) ^ Fintype.card (Fin k × Fin k))⁻¹) h1
  have e1 : ∀ g, ct j f0 g = _ := fun g => average_eq_mean_representatives ex (l3 g) hR
  have h3 : HasFiniteDoubleCosetSupport (RationalUnipotentSubgroup ka K k j) (AdelicCongruenceSubgroup k N) (ct j f0) := by
    convert h2 fun _ _ _ _ _ => rfl using 1
    funext g; rw [e1, div_eq_mul_inv, Pi.mul_apply]; congr!
  have m3 : ms (RationalUnipotentSubgroup ka K k j) (AdelicCongruenceSubgroup k N) (ct j f0) = ms (RationalUnipotentSubgroup ka K k j) (AdelicCongruenceSubgroup k N) f0 := by
    have := m2 ((R.card : Om) ^ Fintype.card (Fin k × Fin k))⁻¹
    rw [m1, Finset.card_univ, Fintype.card_fun, Fintype.card_coe, Nat.cast_pow, inv_mul_cancel_left₀ hQ] at this
    rw [← this]; congr 1
    funext g; rw [e1, div_eq_inv_mul, Pi.smul_apply, smul_eq_mul]; congr!
  have a1 : ∀ g, ct j f0 g ≠ 0 → IsAdelicFamily g := fun g h => by
    obtain ⟨u, p, q⟩ := (F _ (sm (l3 g))).2.1 h
    exact ca _ _ (aU u p) (a0 _ q)
  have key : po (cG ka (MaximalParabolicSubgroup₂ k j K)) (RationalUnipotentSubgroup ka K k j) (ct j f0) = cut d (ct j f) := by
    funext g
    by_cases hg : IsAdelicFamily g
    swap
    · rw [cut, if_neg fun h => hg h.1]
      refine finsum_eq_zero_of_forall_eq_zero fun c => by_contra fun h => hg (ca _ _ ?_ (a1 _ h))
      obtain ⟨x, -, e⟩ := (mem_constSubgroup_iff _ _).1 (Quotient.out c)⁻¹.2
      exact e ▸ (gc x).1
    obtain ⟨R', hR'⟩ := ex (E g)
    have l4 : ∀ γ ∈ cG ka (MaximalParabolicSubgroup₂ k j K), HasDivisorLevel (E g) fun u => f0 (γ * (uj j u * g)) := fun γ hγ u y a _ ha => by
      obtain ⟨L, -, hL⟩ := exists_surjective_mul_unipotent_eq hγ
      obtain ⟨h, q, e⟩ := hE g hg a ha
      have := h0.1 (γ * (uj j u * g)) _ ⟨fun i => ∑ p, L i p * y p, rfl⟩ h q
      beta_reduce
      rw [← this, add_comm u, uj_add₂, uj_add₂, mul_assoc, e, mul_assoc, ← mul_assoc γ, hL]
      simp only [mul_assoc]; rfl
    have e2 : ∀ γ : cG ka (MaximalParabolicSubgroup₂ k j K), ct j f0 (γ * g) = _ := fun γ => by
      refine Eq.trans ?_ (average_eq_mean_representatives ex (l4 γ γ.2) hR')
      obtain ⟨L, sL, hL⟩ := exists_surjective_mul_unipotent_eq γ.2
      simp only [← mul_assoc γ.1, hL, mul_assoc _ γ.1]
      exact ((F _ (sm (l3 (γ * g)))).2.2.2.2.2 _ L sL).symm
    have l5 : HasDivisorLevel (E g) fun u => cut d f (uj j u * g) := fun u y a hu ha => by
      rw [← p0]
      exact finsum_congr fun c => l4 _ (Quotient.out c)⁻¹.2 u y a hu ha
    have e3 : cut d (ct j f) g = av fun u => cut d f (uj j u * g) := by
      by_cases hd : IsDeg g d
      · rw [cut, if_pos ⟨hg, hd⟩]
        exact average_congr_adelic fun u hu => (if_pos ⟨adelic_mul (aU u hu) hg, (isDeg_uj_mul_iff _ _ _).2 hd⟩).symm
      · rw [cut, if_neg fun h => hd h.2]
        exact ((F _ (sm l5)).2.2.1 0 fun u _ => if_neg fun h => hd ((isDeg_uj_mul_iff _ _ _).1 h.2)).symm
    rw [e3, average_eq_mean_representatives ex l5 hR', ← p0]
    simp only [po, e2, div_eq_mul_inv]
    rw [← finsum_mul, sum_finsum_comm]
    exact fun u _ => ((finite_support_iff_of_le rationalUnipotentSubgroup_le_constants h0.1 fun g h => st g (a0 g h)).1 h0).2 _
  have r := mass_poincare_series_eq rationalUnipotentSubgroup_le_constants (fun g h => st g (a1 g h)) h3
  rw [key, m3, ← (mass_poincare_series_eq rationalUnipotentSubgroup_le_constants (fun g h => st g (a0 g h)) h0).2, p0] at r
  exact r
end PadicSections.G.FunctionFieldLanglands.B2
