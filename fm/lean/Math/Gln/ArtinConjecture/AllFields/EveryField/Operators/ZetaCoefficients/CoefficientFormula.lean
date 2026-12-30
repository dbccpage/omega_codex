import Gln.ArtinConjecture.AllFields.EveryField.Operators.ZetaDefs
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.ZetaNaturality
noncomputable section
open scoped Classical TensorProduct
open Matrix Function
namespace ArtinAllFields.EF.Op.ZetaCoefficients
open Ch ArtinAllFields.Cx Lc Side
open scoped ArtinAllFields.Cx.Tr
variable {p N : ℕ} [Fact p.Prime] {K A A' R W V V' M : Type} [Field K] [NumberField K] [CommRing A] [CommRing A']
  [CommRing R] [AddCommGroup W] [Module R W] [AddCommGroup V] [Module A V] [AddCommGroup V'] [Module A' V'] [AddCommGroup M] {X : Side p K} {S T : Set (Pl K)}
  {χ : Kˣ →* A} {U U₁ U₂ : Subgroup (GA K N)} {Φ : Mat K N N → A} {c : Ker N N K A} {la : (Af K)ˣ → A} {s : List (SubspaceFlagVertex K N)}

variable (A) in
theorem coef_top {π : Submodule R (GA K N → W)} {f} (m : f ∈ coef S U π) (w : W → V) (z : w 0 = 0) : (fun a => w (f a)) ∈ coef (R := A) S U ⊤ :=
  ⟨fun _ => trivial, fun u h a => congrArg w (m.2.1 u h a), m.2.2.1.mono fun _ e a => congrArg w (e a),
    m.2.2.2.imp fun _ => .imp_right fun e a n => (congrArg w (e a n)).trans z⟩

variable (A) in
theorem tens_mem {Ψ₂ Ψ₁ : OrdinaryCoefficientSystem N K R W} (k : X.IsPair' S T U₁ U₂ Ψ₂ Ψ₁) {f} (m : f ∈ Ψ₂.sub s) : (fun a => (1 : A) ⊗ₜ[ℤ] f a) ∈ coef (R := A) S U₂ ⊤ :=
  (k.mem m).elim fun _ m => coef_top A m ((1 : A) ⊗ₜ[ℤ] ·) (by simp)

@[simp] theorem contract_tmul (ℓ : A →+ R) (a) (w : W) : contract ℓ (a ⊗ₜ[ℤ] w) = ℓ a • w := rfl

theorem transfer_eq {g ℓ} (η : _ → (GA K N → V) → M) : X.transfer g c id ℓ η = (fib K N N).pull (dimX K N) (X.fund N N) ℓ
    (cup g (fun r => η (r.map forget)) fun r => push c (r.map (Prod.map id id))) := by simp only [transfer, Prod.map_id, List.map_id]

variable [Algebra ℤ_[p] A] [Algebra ℤ_[p] A']

variable (X S U₁ U₂ Φ c la) in
def coeffCo (ℓ : A →+ R) (η : List (SubspaceFlagVertex K N) → (GA K N → W) → M) (s : List (SubspaceFlagVertex K N)) (f : GA K N → W) : M :=
  X.zetaCo S U₁ U₂ Φ c la (fun t h => η t (contract ℓ ∘ h)) s fun a => (1 : A) ⊗ₜ[ℤ] f a

variable (X S U₁ U₂ Φ c la) in
def coeffGen (ℓ : A →+ R) (Ψ₂ Ψ₁ : OrdinaryCoefficientSystem N K R W) : Ψ₂.Ch →ₗ[R] Ψ₁.Ch := Ψ₂.desc (coeffCo X S U₁ U₂ Φ c la ℓ Ψ₁.of)

theorem coeff_eq (ℓ : A →+ R) (Ψ : OrdinaryCoefficientSystem N K R W) : coeff X S c la ℓ Ψ = coeffGen X S (cong p K N) (cong p K N) stdTest c la ℓ Ψ Ψ := rfl

variable [NeZero N] (h : X.IsGeneralZetaKernel S T χ U₁ U₂ Φ c la)
include h

theorem zetaCo_congr (φ : A → A') {χ' Φ' la'} (h' : X.IsGeneralZetaKernel S T χ' U₁ U₂ Φ' (φ ∘ c ·) la') {π : Submodule A (GA K N → V)} {π' : Submodule A' (GA K N → V')} {f f'}
    (m : f ∈ coef S U₂ π) (m' : f' ∈ coef S U₂ π') (ε : GA K N → V →+ W) (ε' : V' →+ W) (η : List (SubspaceFlagVertex K N) → (GA K N → W) → M) (s)
    (e : ∀ a y x b, ε a ((b * Tr.wt X S Φ la a y x) • f x) = ε' ((φ b * Tr.wt X S Φ' la' a y x) • f' x)) :
    X.zetaCo S U₁ U₂ Φ c la (fun t g => η t fun a => ε a (g a)) s f = X.zetaCo S U₁ U₂ Φ' (φ ∘ c ·) la' (fun t g => η t (ε' ∘ g)) s f' := by
  simp only [zetaCo, transfer_eq]
  conv_lhs => rw [← List.map_id s]
  refine Fib.pull_eq_of_coef id fun u hu t r o => ?_
  have x := (Ch.Pl.coef_sub (h.isPull (.sys π .univ fun _ _ _ _ => trivial)) (X.isFund N N).1 m hu o).1.1
  have x' := (Ch.Pl.coef_sub (h'.isPull (.sys π' .univ fun _ _ _ _ => trivial)) (X.isFund N N).1 m' hu o).1.1
  have sch := (Tr.mem_testsOn_iff_isSch.1 x).1.pair (Tr.mem_testsOn_iff_isSch.1 x').1
  simp only [Prod.map_id, List.map_id, cup]
  refine congrArg _ (funext fun a => ?_)
  refine (congrArg (ε a) (integ_comp (h.ker.dist _ trivial) sch (·.1 a) rfl)).trans (.trans ?_ (congrArg ε' (integ_comp (h'.ker.dist _ trivial) sch (·.2 a) rfl)).symm)
  rw [map_sum, map_sum]
  refine Finset.sum_congr rfl fun v hv => ?_
  rw [Function.comp_apply]
  generalize c _ _ = b
  obtain ⟨y, rfl⟩ := (Set.Finite.mem_toFinset _).1 hv
  obtain no | ⟨g, hg⟩ := em' (∃ g, Tr.Rel S y g)
  · simp [Ch.Pl.coef, Tr.zker_eq_zero_of_not_rel X no]
  obtain ⟨ι, _, o, q⟩ := Tr.exists_reps₂ h.lv₂ (coef_top ℤ m id rfl) (coef_top ℤ m' id rfl)
  simp only [Ch.Pl.coef, Tr.zetaKernel_eq_sum X h.1 m (q.mono (by simp +contextual)) hg, Tr.zetaKernel_eq_sum X h'.1 m' (q.mono (by simp)) hg]
  rw [smul_comm b, smul_comm (φ b), map_zsmul, map_zsmul]
  simp only [Finset.smul_sum, map_sum, smul_smul, e]

theorem map_zetaGen {Ψ₂ Ψ₁ : OrdinaryCoefficientSystem N K A V} (k : X.IsPair' S T U₁ U₂ Ψ₂ Ψ₁) {f} (m : f ∈ Ψ₂.sub s) (F : Ψ₁.Ch →+ M) {η : _ → _ → M}
    (e : ∀ t, ∀ g ∈ Ψ₁.sub t, F (Ψ₁.of t g) = η t g) : F (X.zetaGen S U₁ U₂ Φ c la Ψ₂ Ψ₁ (Ψ₂.of s f)) = X.zetaCo S U₁ U₂ Φ c la η s f := by
  obtain rfl | ne := eq_or_ne s []
  · simp [zetaCo, transfer]
  have t := h.isTr k
  have cap := (t.isCocycle h.ker).1
  rw [h.of k m, zetaCo, transfer_eq, transfer_eq, t.pull.map_pull (X.isFund N N).1 m F fun r => ((cap.isCo t.valid t.target Ψ₁.isCo_of).lin r).zero]
  obtain ⟨z, a, b⟩ := t.pull.exists_sum (X.isFund N N).1 m
  have z0 r : push c r (0 : Pt N N K → V) = 0 := funext fun _ => integ_zero (h.ker.dist _ trivial).empty
  rw [b _ _ (by simp [cup, z0]), b _ _ (by simp [cup, z0, ← e _ 0 (zero_mem _)])]
  refine Finset.sum_congr rfl fun x hx => congrArg (z x • ·) (e _ _ ?_)
  have l := (a x hx).1
  have := List.length_pos_iff.2 ne
  exact cap.mem_take t.target (a x hx).2.2.2 (List.ne_nil_of_length_pos (by simp; omega)) (List.Subset.refl _) (by simp; omega)

variable {Ψ₂ Ψ₁ : OrdinaryCoefficientSystem N K R W} (k : X.IsPair' S T U₁ U₂ Ψ₂ Ψ₁) {f : GA K N → W} (m : f ∈ Ψ₂.sub s)
include k m

omit [NeZero N] in
theorem slice_mem (ne : s ≠ []) {r : List (FibreVertex₂ K N × SubspaceFlagVertex K N)} {t y} (ok : (fib K N N).ok (r.map Prod.fst)) (le : r.map Prod.snd ⊆ s) (ht : t ⊆ r.map forget)
    (hy : y ∈ Tr.supp X (X.zetaShape N S T χ) id r) (n : List (Set (GA K N)) →₀ ℤ) :
    (fun a => n (s.map (X.zetaLattice S U₁ · (a, y))) • X.zetaKernel S U₂ Φ la (fun a => (1 : A) ⊗ₜ[ℤ] f a) (a, y)) ∈
      Submodule.span A (.range fun (g : Ψ₁.sub t) a => (1 : A) ⊗ₜ[ℤ] g.1 a) := by
  obtain no | ⟨g, hg⟩ := em' (∃ g, Tr.Rel S y g)
  · simp [Tr.zker_eq_zero_of_not_rel X no, ← Pi.zero_def]
  have mem {x a₀ : GA K N} (rel : Tr.Rel S (y * a₀.val) x) : Tr.carry S U₁ f x a₀ ∈ Ψ₁.sub t := by
    obtain _ | ⟨π, A₀, A, h₀, hA⟩ := k
    · exact Tr.carry_mem h.lv₁ m _ _
    refine ⟨Tr.carry_mem h.lv₁ m.1 _ _, mem_vanish.2 fun a ha => ite_eq_right_iff.2 fun _ => m.2 _
      (Tr.Rel.alive (y := y) (a := a) X ?_ h.le h₀ fun G sh => Tr.partner (fun F sh => ha F fun v k => sh v (ht k)) hy ok le G sh (Tr.isShape_z X S T χ))⟩
    have := rel.mul (a₀⁻¹ * a)
    rw [mul_assoc, ← Units.val_mul, mul_inv_cancel_left] at this
    exact this.congr (by simp [part_part])
  induction n using Finsupp.induction_linear with
  | zero => simp [← Pi.zero_def]
  | add _ _ a b => simp only [Finsupp.add_apply, add_smul]; exact add_mem a b
  | single l n =>
    obtain no | ⟨a₀, rfl⟩ := em' (∃ a, l = s.map (X.zetaLattice S U₁ · (a, y)))
    · simp [not_exists.1 no, ← Pi.zero_def]
    obtain ⟨ι, _, o, q⟩ := Tr.exists_reps h.lv₂ (tens_mem A k m)
    convert_to n • ∑ i, Tr.wt X S Φ la a₀ y (mix S (g * a₀, o i)) • Tr.carry S U₁ (fun a => (1 : A) ⊗ₜ[ℤ] f a) (mix S (g * a₀, o i)) a₀ ∈
      Submodule.span A (.range fun (g : Ψ₁.sub t) a => (1 : A) ⊗ₜ[ℤ] g.1 a) using 1
    · ext a
      rw [Pi.smul_apply, Tr.sum_carry_eq_ite_zker X h.1 (tens_mem A k m) q hg]
      simp only [Finsupp.single_apply, hg.map_zetaLattice_eq_iff X hg h.lv₁ ne]
      simp
    rw [← Int.cast_smul_eq_zsmul A]
    refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ?_))
    exact ⟨⟨_, mem (x := mix S (g * a₀, o i)) ((hg.mul a₀).congr (by simp))⟩, funext fun a => by simp [Tr.carry, TensorProduct.tmul_ite]⟩

theorem exists_sum : ∃ (ι : Type) (_ : Fintype ι) (n : ι → ℤ) (t : ι → List (SubspaceFlagVertex K N)) (v : ∀ i, Ψ₁.sub (t i) →₀ A),
    ∀ (M : Type) [AddCommGroup M] (η : _ → _ → M) (ℓ : A →+ R), (∀ t, η t 0 = 0) →
      coeffCo X S U₁ U₂ Φ c la ℓ η s f = ∑ i, n i • η (t i) (∑ g ∈ (v i).support, ℓ (v i g) • g).1 := by
  obtain rfl | ne := eq_or_ne s []
  · exact ⟨Empty, inferInstance, 0, fun _ => [], 0, by simp [coeffCo, zetaCo, transfer]⟩
  obtain ⟨z, a, b⟩ := (h.isPull (.sys ⊤ .univ fun _ _ _ _ => trivial)).exists_sum (s := s) (X.isFund N N).1 (tens_mem A k m)
  have key (x : z.support) := Finsupp.mem_span_range_iff_exists_finsupp.1 <|
    Tr.push_mem (h := fun y => x.1.2 (s.map (X.zetaLattice S U₁ · y)) • X.zetaKernel S U₂ Φ la (fun a => (1 : A) ⊗ₜ[ℤ] f a) y) h.ker.1
      (Tr.mem_testsOn_iff_isSch.1 (a _ x.2).2.2.2.1).1 (List.drop_subset (x.1.1.length - (dimX K N + 1)) x.1.1) fun y hy =>
      slice_mem h k m ne (a _ x.2).2.1 (a _ x.2).2.2.1 (List.map_subset _ (List.take_subset (x.1.1.length - dimX K N) _)) hy x.1.2
  choose v hv using key
  refine ⟨z.support, inferInstance, (z ·), _, v, fun M _ η ℓ o => ?_⟩
  have z0 r : push c r (0 : Pt N N K → A ⊗[ℤ] W) = 0 := funext fun _ => integ_zero (h.ker.dist _ trivial).empty
  rw [coeffCo, zetaCo, transfer_eq, b _ _ (by simp [cup, z0, o]), Finsupp.sum, ← Finset.sum_coe_sort]
  refine Finset.sum_congr rfl fun x _ => congrArg (z x • η _ ·) ((congrArg (contract ℓ ∘ ·) (hv x)).symm.trans (funext fun a => ?_))
  simp [Finsupp.sum, TensorProduct.smul_tmul']

theorem map_coeffCo (ℓ : A →+ R) (F : Ψ₁.Ch →+ M) {η : _ → _ → M} (e : ∀ t, ∀ g ∈ Ψ₁.sub t, F (Ψ₁.of t g) = η t g) :
    F (coeffCo X S U₁ U₂ Φ c la ℓ Ψ₁.of s f) = coeffCo X S U₁ U₂ Φ c la ℓ η s f := by
  obtain ⟨ι, _, n, t, v, b⟩ := exists_sum h k m
  rw [b _ _ _ (by simp), b _ _ _ (by simp [← e _ 0 (zero_mem _)]), map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [map_zsmul, e _ _ (Subtype.property _)]

theorem coeffCo_finite : ∃ (ι : Type) (_ : Fintype ι) (a : ι → A) (y : ι → Ψ₁.Ch), ∀ ℓ : A →+ R, coeffCo X S U₁ U₂ Φ c la ℓ Ψ₁.of s f = ∑ i, ℓ (a i) • y i := by
  obtain ⟨ι, _, n, t, v, b⟩ := exists_sum h k m
  refine ⟨Σ i, (v i).support, inferInstance, fun x => v x.1 x.2, fun x => n x.1 • (Ψ₁.isCo_of.lin (t x.1)).lm x.2.1, fun ℓ => ?_⟩
  rw [b _ _ _ (by simp), Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun i _ => ?_
  change n i • (Ψ₁.isCo_of.lin (t i)).lm _ = _
  rw [map_sum, Finset.smul_sum, ← Finset.sum_coe_sort]
  exact Finset.sum_congr rfl fun g _ => by rw [map_smul, smul_comm]

end ArtinAllFields.EF.Op.ZetaCoefficients
