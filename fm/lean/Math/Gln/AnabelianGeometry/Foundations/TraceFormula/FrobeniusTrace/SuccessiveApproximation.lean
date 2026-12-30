import Gln.AnabelianGeometry.Foundations.LFunctions.BrauerInduction.LocalFrobenius
noncomputable section
open Classical Matrix
namespace PadicSections.G.FunctionFieldLanglands.ProductFormulaTraceTheory.SuccessiveApproximation₃
open HE HR LocalFrobenius ComapCoprimePartFixed 
section
variable {D M : Type} [Group D] [CommGroup M] (σ : D →* MulAut M) (J : Subgroup M) (U : Subgroup D)
def SmallPairsSubgroup (hJ : ∀ g, ∀ m ∈ J, σ g m ∈ J) : Subgroup (M ⋊[σ] D) where
  carrier := {x | x.left ∈ J ∧ x.right ∈ U}
  one_mem' := ⟨one_mem _, one_mem _⟩
  mul_mem' ha hb := ⟨mul_mem ha.1 (hJ _ _ hb.1), mul_mem ha.2 hb.2⟩
  inv_mem' ha := ⟨hJ _ _ (inv_mem ha.1), inv_mem ha.2⟩
variable {σ J U} (hJ : ∀ g, ∀ m ∈ J, σ g m ∈ J)
theorem bg_eq (x y : M ⋊[σ] D) : (x : _ ⧸ SmallPairsSubgroup σ J U hJ) = y ↔ x.left⁻¹ * y.left ∈ J ∧ x.right⁻¹ * y.right ∈ U := by
  rw [QuotientGroup.eq]
  refine and_congr_left' ?_
  show σ x.right⁻¹ x.left⁻¹ * σ x.right⁻¹ y.left ∈ J ↔ _
  rw [← map_mul]
  exact ⟨fun h => by simpa using hJ x.right _ h, hJ _ _⟩
theorem bg_normal [hU : U.Normal] (h : ∀ u ∈ U, ∀ m, m⁻¹ * σ u m ∈ J) : (SmallPairsSubgroup σ J U hJ).Normal := ⟨fun a ha x => ⟨by
  have := mul_mem (hJ x.right _ ha.1) (h _ (hU.conj_mem _ ha.2 x.right) x.left⁻¹)
  convert this using 1
  simp [mul_comm, mul_left_comm, mul_assoc], hU.conj_mem _ ha.2 _⟩⟩
theorem finite_quotient_bg [Finite (M ⧸ J)] [Finite (D ⧸ U)] : Finite (_ ⧸ SmallPairsSubgroup σ J U hJ) :=
  Finite.of_surjective (fun x : (M ⧸ J) × (D ⧸ U) => ((⟨x.1.out, x.2.out⟩ : M ⋊[σ] D) : _ ⧸ SmallPairsSubgroup σ J U hJ)) fun y => by
    induction y using QuotientGroup.induction_on with | H y =>
    exact ⟨(y.left, y.right), (bg_eq hJ _ _).2 ⟨QuotientGroup.eq.1 (QuotientGroup.out_eq' _), QuotientGroup.eq.1 (QuotientGroup.out_eq' _)⟩⟩
theorem isPGroup_quotient_bg {l : ℕ} [(SmallPairsSubgroup σ J U hJ).Normal] (h : ∀ m, ∃ e, m ^ l ^ e ∈ J) (h' : ∀ g, ∃ e, g ^ l ^ e ∈ U) : IsPGroup l (_ ⧸ SmallPairsSubgroup σ J U hJ) := fun y => by
  induction y using QuotientGroup.induction_on with | H y =>
  obtain ⟨e, he⟩ := h' y.right
  obtain ⟨c, hc⟩ := h (y ^ l ^ e).left
  refine ⟨e + c, ?_⟩
  have : ((SemidirectProduct.inl (y ^ l ^ e).left : M ⋊[σ] D) : _ ⧸ SmallPairsSubgroup σ J U hJ) = (y ^ l ^ e : M ⋊[σ] D) := (bg_eq hJ _ _).2 ⟨by simp, by
    rw [SemidirectProduct.right_inl, inv_one, one_mul]
    exact (map_pow SemidirectProduct.rightHom y (l ^ e)).symm.subst (motive := (· ∈ U)) he⟩
  rw [pow_add, pow_mul, ← QuotientGroup.mk_pow, ← this, ← QuotientGroup.mk_pow, ← map_pow, QuotientGroup.eq_one_iff]
  exact ⟨hc, one_mem _⟩
variable [TopologicalSpace D] [IsTopologicalGroup D] {n : ℕ}
def HasLiftingAlongFiniteLGroups (l : ℕ) (I : Set D) (τ : Fin n → D) : Prop := ∀ (P : Type) [Group P] [Finite P], IsPGroup l P →
  ∀ (f₀ : D →* P) (Q : Type) [Group Q] [Finite Q] (π : Q →* P) (y : Fin n → Q), IsPGroup l Q → Function.Surjective π → IsOpen (f₀.ker : Set D) → (∀ g ∈ I, f₀ g = 1) →
    (∀ i, π (y i) = f₀ (τ i)) → ∃ f : D →* Q, IsOpen (f.ker : Set D) ∧ (∀ g ∈ I, f g = 1) ∧ π.comp f = f₀ ∧ ∀ i, f (τ i) = y i
def IsCocycleModulo (σ : D →* MulAut M) (I : Set D) (τ : Fin n → D) (a : Fin n → M) (J : Subgroup M) (y : D → M) : Prop :=
  (∀ g h, (y (g * h))⁻¹ * (y g * σ g (y h)) ∈ J) ∧ (∀ᶠ g in nhds 1, y g ∈ J) ∧ (∀ g ∈ I, y g ∈ J) ∧ ∀ i, (a i)⁻¹ * y (τ i) ∈ J
include hJ in
theorem step {l : ℕ} {I : Set D} {τ : Fin n → D} {a : Fin n → M} (hL : HasLiftingAlongFiniteLGroups l I τ) {J' : Subgroup M} (hJ' : ∀ g, ∀ m ∈ J', σ g m ∈ J') (le : J' ≤ J)
    [Finite (M ⧸ J)] [Finite (M ⧸ J')] [Finite (D ⧸ U)] [U.Normal] (ho : IsOpen (U : Set D)) (hI : I ⊆ U) (hu : ∀ u ∈ U, ∀ m, m⁻¹ * σ u m ∈ J')
    (h : ∀ m, ∃ e, m ^ l ^ e ∈ J') (h' : ∀ g, ∃ e, g ^ l ^ e ∈ U) {y : D → M} (hy : IsCocycleModulo σ I τ a J y) :
    ∃ y', IsCocycleModulo σ I τ a J' y' ∧ ∀ g, (y' g)⁻¹ * y g ∈ J := by
  have := bg_normal hJ fun u k m => le (hu u k m)
  have := bg_normal hJ' hu
  have := finite_quotient_bg (U := U) hJ
  have := finite_quotient_bg (U := U) hJ'
  let f₀ : D →* _ ⧸ SmallPairsSubgroup σ J U hJ := MonoidHom.mk' (fun g => ((⟨y g, g⟩ : M ⋊[σ] D) : _ ⧸ SmallPairsSubgroup σ J U hJ)) fun g k => by
    rw [← QuotientGroup.mk_mul]; exact (bg_eq hJ _ _).2 ⟨hy.1 g k, by simp⟩
  obtain ⟨f, f1, f2, f3, f4⟩ := hL _ (isPGroup_quotient_bg hJ (fun m => (h m).imp fun _ k => le k) h') f₀ _
    (QuotientGroup.map (SmallPairsSubgroup σ J' U hJ') (SmallPairsSubgroup σ J U hJ) (MonoidHom.id _) fun x k => ⟨le k.1, k.2⟩) (fun i => ((⟨a i, τ i⟩ : M ⋊[σ] D) : _ ⧸ SmallPairsSubgroup σ J' U hJ'))
    (isPGroup_quotient_bg hJ' h h') (fun x => QuotientGroup.induction_on x fun x => ⟨x, rfl⟩)
    (Subgroup.isOpen_of_mem_nhds _ (g := 1) ((hy.2.1.and (ho.mem_nhds U.one_mem)).mono fun g k => (QuotientGroup.eq_one_iff _).2 k))
    (fun g k => (QuotientGroup.eq_one_iff _).2 ⟨hy.2.2.1 g k, hI k⟩) fun i => (bg_eq hJ _ _).2 ⟨hy.2.2.2 i, by simp⟩
  have : ∀ g, ∃ m, f g = ((⟨m, g⟩ : M ⋊[σ] D) : _ ⧸ SmallPairsSubgroup σ J' U hJ') ∧ m⁻¹ * y g ∈ J := fun g => by
    obtain ⟨x, hx⟩ := QuotientGroup.mk_surjective (f g)
    have := DFunLike.congr_fun f3 g
    rw [MonoidHom.comp_apply, ← hx] at this
    replace this := (bg_eq hJ x ⟨y g, g⟩).1 this
    exact ⟨x.left, hx.symm.trans ((bg_eq hJ' _ _).2 ⟨by simp, this.2⟩), this.1⟩
  choose y' e1 e2 using this
  have k : ∀ g, f g = 1 → y' g ∈ J' := fun g k => ((QuotientGroup.eq_one_iff _).1 ((e1 g).symm.trans k)).1
  refine ⟨y', ⟨fun g b => ?_, Filter.mem_of_superset (f1.mem_nhds f.ker.one_mem) k, fun g b => k g (f2 g b),
    fun i => ((bg_eq hJ' _ _).1 ((f4 i).symm.trans (e1 _))).1⟩, e2⟩
  have := map_mul f g b
  rw [e1, e1, e1, ← QuotientGroup.mk_mul] at this
  exact ((bg_eq hJ' _ _).1 this).1
theorem chain {l : ℕ} {I : Set D} {τ : Fin n → D} (a : Fin n → M) (hL : HasLiftingAlongFiniteLGroups l I τ) (J : ℕ → Subgroup M) (U : ℕ → Subgroup D) (hJ : ∀ c g, ∀ m ∈ J c, σ g m ∈ J c)
    (le : ∀ c, J (c + 1) ≤ J c) (h0 : ∀ m, m ∈ J 0) [∀ c, Finite (M ⧸ J c)] [∀ c, Finite (D ⧸ U c)] [∀ c, (U c).Normal] (ho : ∀ c, IsOpen (U c : Set D))
    (hI : ∀ c, I ⊆ U c) (hu : ∀ c, ∀ u ∈ U c, ∀ m, m⁻¹ * σ u m ∈ J c) (h : ∀ c m, ∃ e, m ^ l ^ e ∈ J c) (h' : ∀ c g, ∃ e, g ^ l ^ e ∈ U c) :
    ∃ y : ℕ → D → M, ∀ c, IsCocycleModulo σ I τ a (J c) (y c) ∧ ∀ g, (y (c + 1) g)⁻¹ * y c g ∈ J c := by
  choose s s1 s2 using fun c (y : {y // IsCocycleModulo σ I τ a (J c) y}) => step (hJ c) hL (hJ (c + 1)) (le c) (ho _) (hI _) (hu _) (h _) (h' _) y.2
  let y : ∀ c, {y // IsCocycleModulo σ I τ a (J c) y} := fun c => Nat.rec ⟨1, fun _ _ => h0 _, Filter.Eventually.of_forall fun _ => h0 _, fun _ _ => h0 _, fun _ => h0 _⟩
    (fun c y => ⟨s c y, s1 c y⟩) c
  exact ⟨fun c => (y c).1, fun c => ⟨(y c).2, s2 c (y c)⟩⟩
end
end PadicSections.G.FunctionFieldLanglands.ProductFormulaTraceTheory.SuccessiveApproximation₃
