import Gln.AnabelianGeometry.ReciprocityLaw.Prym.LiftingDivisors
import Gln.AnabelianGeometry.ReciprocityLaw.Prym.LiftingSteps

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Prym.Lifting
open Module Submodule Function
open ProPGrothendieck.AbsoluteGenusZero.N (Cy RationalSubfieldOfPadics IndependenceExtendsToPadics)

variable {p : ℕ} [Fact p.Prime] {G E X : Type} [Group G] [AddCommGroup E] [Module ℚ_[p] E]
  [AddCommGroup X] [Module ℚ_[p] X] {U : Submodule ℚ_[p] X} (L : Submodule (RationalSubfieldOfPadics p) (U →ₗ[ℚ_[p]] E))

def IsEvenFull (V : Submodule ℚ_[p] X) : Prop := ∃ le : V ≤ U, Even (finrank ℚ_[p] V) ∧ IsFull L le

def KeepsLattice (A : End ℚ_[p] X) : Prop :=
  ∀ f : End ℚ_[p] U, (∀ v, (f v).1 = A v) → ∀ j ∈ L, j ∘ₗ f ∈ L

variable {L}

theorem KeepsLattice.of_zsmul {A : End ℚ_[p] X} {m : ℤ} (hm : m ≠ 0) (h : KeepsLattice L (m • A)) :
    KeepsLattice L A := fun f hf j hj => by
  have := h (m • f) (fun v => congrArg (m • ·) (hf v)) j hj
  rwa [LinearMap.comp_smul, ← Int.cast_smul_eq_zsmul (RationalSubfieldOfPadics p),
    L.smul_mem_iff (Int.cast_ne_zero.2 hm)] at this

theorem isEvenFull_bot : IsEvenFull L ⊥ := by
  unfold IsEvenFull IsFull
  rw [finrank_bot]
  exact ⟨bot_le, .zero, 0, linearIndependent_empty_type (ι := Fin 0)⟩

theorem ToldApart.exists_finite {I : Set G} {d : G} {q n : ℕ} {R : G → Prop}
    (h : ToldApart I d q n R) (hd : d ∈ I) : ∃ S ⊆ I, S.Finite ∧ d ∈ S ∧ ToldApart S d q n R := by
  obtain ⟨γ, h⟩ := h
  choose! σ hσ apart using h
  exact ⟨I ∩ insert d (Set.range (γ · |>.1) ∪ Set.range (uncurry σ)), Set.inter_subset_left,
    .inter_of_right (Set.toFinite _) _, ⟨hd, .inl rfl⟩, fun i => ⟨γ i, (γ i).2, .inr (.inl ⟨i, rfl⟩)⟩,
    fun i k ne => ⟨σ i k, ⟨hσ i k ne, .inr (.inr ⟨(i, k), rfl⟩)⟩, apart i k ne⟩⟩

theorem ToldApart.of_dvd {S : Set G} {d : G} {q q' n : ℕ} {R R' : G → Prop}
    (h : ToldApart S d q n R) (hq : q ∣ q') (hR : ∀ δ, R δ → R' δ) : ToldApart S d q' n R' :=
  h.imp fun _ h i k ne =>
    let ⟨σ, hσ, a, ha, hs⟩ := h i k ne
    ⟨σ, hσ, a, fun e => ha (e.of_dvd hq), fun s => hR _ (hs s)⟩

variable [FiniteDimensional ℚ_[p] X]

theorem IsEvenFull.sup {V W : Submodule ℚ_[p] X} (hV : IsEvenFull L V) (hW : IsEvenFull L W)
    (e : End ℚ_[p] U) (he : ∀ j ∈ L, j ∘ₗ e ∈ L) (eV : ∀ v : U, v.1 ∈ V → e v = v)
    (eW : ∀ v : U, v.1 ∈ W → e v = 0) : IsEvenFull L (V ⊔ W) := by
  obtain ⟨leV, evenV, j, hj⟩ := hV
  obtain ⟨leW, evenW, k, hk⟩ := hW
  have disjoint : V ⊓ W = ⊥ := eq_bot_iff.2 fun v hv =>
    congrArg Subtype.val ((eV ⟨v, leV hv.1⟩ hv.1).symm.trans (eW _ hv.2))
  have dimension := finrank_sup_add_finrank_inf_eq V W
  rw [disjoint, finrank_bot, add_zero] at dimension
  let f : _ → L := Sum.elim (fun i => ⟨_, he _ (j i).2⟩) fun i => k i - ⟨_, he _ (k i).2⟩
  have independent : LinearIndependent ℚ_[p] fun i => (f i).1 ∘ₗ inclusion (sup_le leV leW) := by
    refine .of_comp ((LinearMap.lcomp ℚ_[p] E (inclusion le_sup_left)).prod
      (LinearMap.lcomp ℚ_[p] E (inclusion le_sup_right))) ?_
    convert linearIndependent_inl_union_inr' hj hk using 1
    ext (i | i) v <;> simp [f, inclusion_apply, eV, eW]
  let index : Fin (2 * finrank ℚ_[p] ↥(V ⊔ W)) ≃ _ :=
    (finCongr (by rw [dimension, mul_add])).trans
      (finSumFinEquiv (m := 2 * finrank ℚ_[p] V) (n := 2 * finrank ℚ_[p] W)).symm
  exact ⟨sup_le leV leW, dimension ▸ evenV.add evenW, f ∘ index, independent.comp _ index.injective⟩

theorem isEvenFull_ker_prod {A : End ℚ_[p] X} {D : End ℚ_[p] U} (hD : ∀ v, (D v).1 = A v)
    (hL : ∀ j ∈ L, j ∘ₗ D ∈ L) (s : Finset ℕ) (h : ∀ M ∈ s, IsEvenFull L (cyclotomicPart A M)) :
    IsEvenFull L (LinearMap.ker (ratEval A (∏ M ∈ s, Polynomial.cyclotomic M ℚ))) := by
  induction s using Finset.induction_on with
  | empty => simpa [End.one_eq_id] using isEvenFull_bot
  | insert M s hM ih =>
    obtain ⟨first, rest⟩ := (Finset.forall_mem_insert _ _ _).1 h
    have coprime : IsCoprime (Polynomial.cyclotomic M ℚ) (∏ M ∈ s, Polynomial.cyclotomic M ℚ) :=
      .prod_right fun i hi => Polynomial.cyclotomic.isCoprime_rat fun e => hM (e ▸ hi)
    rw [Finset.prod_insert hM]
    generalize ∏ M ∈ s, Polynomial.cyclotomic M ℚ = Q at ih coprime
    rw [ratEval_apply, Polynomial.map_mul, ← Polynomial.sup_ker_aeval_eq_ker_aeval_mul_of_coprime A
      ((Polynomial.isCoprime_map _).2 coprime)]
    obtain ⟨a, b, hab⟩ := coprime
    rw [cyclotomicPart_eq] at first
    refine first.sup (ih rest) (ratEval D (b * Q)) (fun j => comp_ratEval_mem L hL _)
      (fun v (hv : _ = _) => Subtype.ext ((map_ratEval U.subtype hD _ v).trans ?_))
      fun v (hv : _ = _) => Subtype.ext ((map_ratEval U.subtype hD _ v).trans ?_)
    · simpa [hv] using congrArg (ratEval A · v) hab
    · simp [ratEval_apply, hv]

theorem isEvenFull_range {A : End ℚ_[p] X} {D : End ℚ_[p] U} (hD : ∀ v, (D v).1 = A v)
    (hL : ∀ j ∈ L, j ∘ₗ D ∈ L) {q N : ℕ} (hN : N ≠ 0) (hq : q ∣ N) (hA : A ^ N = 1)
    (h : ∀ M, M ∣ N → ¬ M ∣ q → IsEvenFull L (cyclotomicPart A M)) :
    IsEvenFull L (LinearMap.range (A ^ q - 1)) := by
  rw [Divisors.range_pow_sub_one hN hq hA]
  exact isEvenFull_ker_prod hD hL _ (by simpa [hN, ne_zero_of_dvd_ne_zero hN hq] using h)

variable {V : Type} [AddCommGroup V] [Module ℚ_[p] V] {r : ℕ}

theorem HasRationalMaps.exists_mem {C : Cy p G E} {g : G → End ℚ_[p] V} {Λ : Set (V →ₗ[ℚ_[p]] E)}
    {S : Set G} {d : G} (h : HasRationalMaps C g Λ S d) (independent : IndependenceExtendsToPadics L)
    (quaternion : ∀ j ∈ L, ∀ i, C.q i ∘ₗ j ∈ L) {Ψ : Submodule ℚ_[p] (V →ₗ[ℚ_[p]] Fin r → X)}
    (ne : Ψ ≠ ⊥) (deck : ∀ ψ ∈ Ψ, ψ ∘ₗ g d ∈ Ψ)
    (sees : ∀ ψ ∈ Ψ, ∀ i v, ∃ h : ψ v i ∈ U, (∀ j ∈ L, j ⟨_, h⟩ = 0) → ψ v i = 0)
    (equivariant : ∀ γ ∈ C.H, ∃ m : End ℚ_[p] X, (∀ ψ ∈ Ψ, ∀ v i, ψ (g γ v) i = m (ψ v i)) ∧
      ∃ f : End ℚ_[p] U, (∀ v, (f v).1 = m v) ∧ ∀ j ∈ L, j ∘ₗ f = C.t γ ∘ₗ j)
    (matrices : ∀ γ ∈ insert 1 S, ∃ (m : End ℚ_[p] X) (A : Fin r → Fin r → End ℚ_[p] X),
      Injective m ∧ (∀ i k, KeepsLattice L (A i k)) ∧
      (∀ ψ ∈ Ψ, ∀ v i, ψ (g γ v) i = ∑ k, m (A i k (ψ v k))) ∧
      (∀ y k, (fun i => m (A i k y)) ∈ ⨆ ψ ∈ Ψ, ψ.range) ∧
      ∃ f : End ℚ_[p] U, (∀ v, (f v).1 = m v) ∧ ∀ j ∈ L, C.t γ⁻¹ ∘ₗ j ∘ₗ f ∈ L) :
    ∃ ψ ∈ Ψ, ψ ≠ 0 ∧ ∀ i, ∃ φ : V →ₗ[ℚ_[p]] U, (∀ v, (φ v).1 = ψ v i) ∧ ∀ j ∈ L, j ∘ₗ φ ∈ Λ := by
  let up : (Fin r → U) →ₗ[ℚ_[p]] Fin r → X := U.subtype.compLeft _
  have injective : Injective up := Subtype.val_injective.comp_left
  have lift : ∀ ψ ∈ Ψ, ∃ φ : V →ₗ[ℚ_[p]] Fin r → U, up ∘ₗ φ = ψ := fun ψ hψ =>
    ⟨.pi fun i => (LinearMap.proj i ∘ₗ ψ).codRestrict U fun v => (sees ψ hψ i v).1, rfl⟩
  let compose : (V →ₗ[ℚ_[p]] Fin r → U) →ₗ[ℚ_[p]] V →ₗ[ℚ_[p]] Fin r → X :=
    LinearMap.llcomp _ _ _ _ up
  have images : ⨆ ψ ∈ Ψ, ψ.range ≤ (⨆ ψ ∈ Ψ.comap compose, LinearMap.range ψ).map up :=
    iSup₂_le fun ψ hψ => by
      obtain ⟨ψ, rfl⟩ := lift ψ hψ
      rintro _ ⟨v, rfl⟩
      exact ⟨_, mem_iSup_of_mem ψ (mem_iSup_of_mem hψ ⟨v, rfl⟩), rfl⟩
  suffices ∃ ψ ∈ Ψ.comap compose, ψ ≠ 0 ∧ ∀ j ∈ L, ∀ i, j ∘ₗ LinearMap.proj i ∘ₗ ψ ∈ Λ by
    obtain ⟨ψ, hψ, ne, rational⟩ := this
    exact ⟨_, hψ, fun zero => ne (LinearMap.ext fun v => injective (LinearMap.congr_fun zero v)),
      fun i => ⟨LinearMap.proj i ∘ₗ ψ, fun _ => rfl, fun j hj => rational j hj i⟩⟩
  refine h U r L _ independent quaternion (fun bot => ne (eq_bot_iff.2 fun ψ hψ => ?_))
    (fun ψ hψ => ⟨deck _ hψ, fun i =>
      ⟨fun v hv => Subtype.ext ((sees _ hψ i v).2 hv), fun j hj γ hγ => ?_⟩⟩) fun γ hγ => ?_
  · obtain ⟨ψ, rfl⟩ := lift ψ hψ
    obtain rfl : ψ = 0 := bot.le hψ
    exact zero_mem _
  · obtain ⟨m, hm, f, hf, hL⟩ := equivariant γ hγ
    ext v
    exact (congrArg j (Subtype.ext ((hm _ hψ v i).trans (hf _).symm))).trans
      (LinearMap.congr_fun (hL j hj) _)
  obtain ⟨m, A, hm, keeps, acts, spans, f, hf, hL⟩ := matrices γ hγ
  have onto : Surjective f := LinearMap.injective_iff_surjective.1 fun y y' e =>
    Subtype.ext (hm (by rw [← hf, ← hf, e]))
  have mem (i k y) : A i k y ∈ U := by
    obtain ⟨z, -, hz⟩ := images (spans y k)
    obtain ⟨z', hz'⟩ := onto (z i)
    exact hm ((hf z').symm.trans ((congrArg _ hz').trans (congrFun hz i))) ▸ z'.2
  refine ⟨fun i k => f ∘ₗ (A i k).restrict fun y _ => mem i k y,
    fun i k j hj => keeps i k ((A i k).restrict fun y _ => mem i k y) (fun _ => rfl) _ (hL j hj),
    fun ψ hψ v i => Subtype.ext ((acts _ hψ v i).trans ?_), fun y k => ?_⟩
  · rw [coe_sum]
    exact Finset.sum_congr rfl fun k _ => (hf ⟨_, mem i k _⟩).symm
  · obtain ⟨z, hz, e⟩ := images (spans y k)
    exact Set.mem_of_eq_of_mem
      (injective (e.trans (funext fun i => (hf ⟨_, mem i k _⟩).symm))).symm hz

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Prym.Lifting
