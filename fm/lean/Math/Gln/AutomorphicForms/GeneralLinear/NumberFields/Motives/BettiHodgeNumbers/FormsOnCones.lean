import Gln.AutomorphicForms.GeneralLinear.NumberFields.Motives.BettiHodgeNumbers.Steps

open Filter ComplexConjugate Topology
open scoped ContDiff

noncomputable section
namespace GeneralLinearForms.DeRham
variable {ι σ : Type} [Fintype ι] [Fintype σ] {n : ℕ} {Z : Set (ι → ℂ)} {Z' : Set (σ → ℂ)}

theorem IsForm.diff {α : ComplexDifferentialForm ι n} (h : IsForm α) {x} (hx : x ≠ 0) : DifferentiableAt ℝ α x :=
  (h.1.contDiffAt (isOpen_compl_singleton.mem_nhds hx)).differentiableAt (by simp)

def tw (g : ℂ →L[ℝ] ℂ) (α : ComplexDifferentialForm ι n) : ComplexDifferentialForm ι n := fun x => g.compContinuousAlternatingMap (α x)

theorem tw_apply (g : ℂ →L[ℝ] ℂ) (α : ComplexDifferentialForm ι n) (x v) : tw g α x v = g (α x v) := rfl
theorem pullbackForm_apply (f : (ι → ℂ) →L[ℝ] σ → ℂ) (α : ComplexDifferentialForm σ n) (x v) : pb f α x v = α (f x) (f ∘ v) := rfl

theorem IsForm.tw {α : ComplexDifferentialForm ι n} (h : IsForm α) (g) : IsForm (tw g α) :=
  ⟨(ContinuousLinearMap.compContinuousAlternatingMapCLM ℝ (ι → ℂ) ℂ ℂ (Fin n) g).contDiff.comp_contDiffOn h.1, fun x hx t ht c v => congrArg g (h.2 x hx t ht c v)⟩

theorem extDeriv_tw {α : ComplexDifferentialForm ι n} (h : IsForm α) (g) {x} (hx : x ≠ 0) (v) : extDeriv (tw g α) x v = g (extDeriv α x v) := by
  rw [extDeriv_apply ((h.tw g).diff hx), extDeriv_apply (h.diff hx), map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_zsmul]
  have d : DifferentiableAt ℝ (α · (i.removeNth v)) x := (ContinuousAlternatingMap.apply ℝ (ι → ℂ) ℂ (i.removeNth v)).differentiableAt.comp x (h.diff hx)
  exact congrArg _ (DFunLike.congr_fun (g.hasFDerivAt.comp x d.hasFDerivAt).fderiv _)

theorem IsZeroOnTangents.tw {α : ComplexDifferentialForm ι n} (h : IsZeroOnTangents Z α) (g) : IsZeroOnTangents Z (tw g α) := fun x v t => by rw [tw_apply, h x v t, map_zero]
theorem Tangent.ne (h0 : 0 ∉ Z) {x} {v : Fin n → ι → ℂ} (t : Tangent Z x v) : x ≠ 0 := fun e => h0 (e ▸ t.1)

theorem Closed.tw (h0 : 0 ∉ Z) {α : ComplexDifferentialForm ι n} (h : Closed Z α) (g) : Closed Z (tw g α) :=
  ⟨h.1.tw g, fun x v t => by rw [extDeriv_tw h.1 g (t.ne h0), h.2 x v t, map_zero]⟩

theorem Exact.tw (h0 : 0 ∉ Z) {α : ComplexDifferentialForm ι n} (h : Exact Z α) (g) : Exact Z (tw g α) := by
  cases n with
  | zero => exact IsZeroOnTangents.tw h g
  | succ m =>
    obtain ⟨β, b, k⟩ := h
    refine ⟨_, b.tw g, fun x v t => ?_⟩
    have := congrArg g (k x v t)
    simp only [Pi.sub_apply, ContinuousAlternatingMap.sub_apply, map_sub, map_zero] at this ⊢
    rwa [extDeriv_tw b g (t.ne h0)]

theorem smul_eq_tw (c : ℂ) (α : ComplexDifferentialForm ι n) : c • α = tw (c • .id ℝ ℂ) α := by ext x v; rfl

theorem isForm_zero : IsForm (0 : ComplexDifferentialForm ι n) := ⟨contDiffOn_const, fun _ _ _ _ _ _ => rfl⟩
theorem IsForm.add {α β : ComplexDifferentialForm ι n} (a : IsForm α) (b : IsForm β) : IsForm (α + β) :=
  ⟨a.1.add b.1, fun x hx t ht c v => congrArg₂ (· + ·) (a.2 x hx t ht c v) (b.2 x hx t ht c v)⟩
theorem IsForm.smul {α : ComplexDifferentialForm ι n} (a : IsForm α) (c : ℂ) : IsForm (c • α) := smul_eq_tw c α ▸ a.tw _
theorem extDeriv_zero' : extDeriv (0 : ComplexDifferentialForm ι n) = 0 := by
  ext1 x; simpa using extDeriv_smul (x := x) (0 : ℝ) (0 : ComplexDifferentialForm ι n)

def closedS (h0 : 0 ∉ Z) (n : ℕ) : Submodule ℂ (ComplexDifferentialForm ι n) where
  carrier := {α | Closed Z α}
  zero_mem' := ⟨isForm_zero, fun _ _ _ => by rw [extDeriv_zero']; rfl⟩
  add_mem' a b := ⟨a.1.add b.1, fun x v t => by
    rw [extDeriv_add (a.1.diff (t.ne h0)) (b.1.diff (t.ne h0)), ContinuousAlternatingMap.add_apply, a.2 x v t, b.2 x v t, add_zero]⟩
  smul_mem' c α a := smul_eq_tw c α ▸ Closed.tw h0 a _

theorem IsZeroOnTangents.exact {α : ComplexDifferentialForm ι n} (h : IsZeroOnTangents Z α) : Exact Z α := by
  cases n with
  | zero => exact h
  | succ m => exact ⟨0, isForm_zero, by rwa [extDeriv_zero', sub_zero]⟩

def exactS (h0 : 0 ∉ Z) (n : ℕ) : Submodule ℂ (ComplexDifferentialForm ι n) where
  carrier := {α | Exact Z α}
  zero_mem' := IsZeroOnTangents.exact fun _ _ _ => rfl
  add_mem' {α β} a b := by
    cases n with
    | zero => exact fun x v t => (congrArg₂ (· + ·) (a x v t) (b x v t)).trans (add_zero _)
    | succ m =>
      obtain ⟨γ, c, a⟩ := a
      obtain ⟨δ, d, b⟩ := b
      refine ⟨_, c.add d, fun x v t => ?_⟩
      have := congrArg₂ (· + ·) (a x v t) (b x v t)
      simp only [Pi.sub_apply, Pi.add_apply, ContinuousAlternatingMap.sub_apply, ContinuousAlternatingMap.add_apply, extDeriv_add (c.diff (t.ne h0)) (d.diff (t.ne h0))] at this ⊢
      linear_combination this
  smul_mem' c α a := smul_eq_tw c α ▸ Exact.tw h0 a _

theorem span_exact (h0 : 0 ∉ Z) : Submodule.span ℂ {α : ComplexDifferentialForm ι n | Exact Z α} = exactS h0 n := Submodule.span_eq (exactS h0 n)

theorem IsClosedOfBidegree.add (h0 : 0 ∉ Z) {p q} {α β : ComplexDifferentialForm ι n} (a : IsClosedOfBidegree Z p q α) (b : IsClosedOfBidegree Z p q β) : IsClosedOfBidegree Z p q (α + β) :=
  ⟨a.1, (closedS h0 n).add_mem a.2.1 b.2.1, fun x v z t => (congrArg₂ (· + ·) (a.2.2 x v z t) (b.2.2 x v z t)).trans (mul_add ..).symm⟩
theorem IsClosedOfBidegree.smul (h0 : 0 ∉ Z) {p q} {α : ComplexDifferentialForm ι n} (a : IsClosedOfBidegree Z p q α) (c : ℂ) : IsClosedOfBidegree Z p q (c • α) :=
  ⟨a.1, (closedS h0 n).smul_mem c a.2.1, fun x v z t => (congrArg (c * ·) (a.2.2 x v z t)).trans (mul_left_comm ..)⟩

theorem IsClosedOfBidegree.bar (h0 : 0 ∉ Z) {p q} {α : ComplexDifferentialForm ι n} (a : IsClosedOfBidegree Z p q α) : IsClosedOfBidegree Z q p (DeRham.tw Complex.conjCLE α) :=
  ⟨(add_comm ..).trans a.1, a.2.1.tw h0 _, fun x v z t => by simp [tw_apply, a.2.2 x v z t, mul_comm]⟩

section
variable {f : (ι → ℂ) →L[ℝ] σ → ℂ}

def pbC (f : (ι → ℂ) →L[ℝ] σ → ℂ) : ((σ → ℂ) [⋀^Fin n]→L[ℝ] ℂ) →L[ℝ] (ι → ℂ) [⋀^Fin n]→L[ℝ] ℂ := ContinuousAlternatingMap.compContinuousLinearMapCLM f

theorem extDeriv_pullbackForm {α : ComplexDifferentialForm σ n} {x} (h : DifferentiableAt ℝ α (f x)) : extDeriv (pb f α) x = pb f (extDeriv α) x := by
  have := extDeriv_pullback (f := f) (r := ∞) h f.contDiff.contDiffAt (by simp)
  simp only [ContinuousLinearMap.fderiv] at this
  exact this

theorem Tangent.map (m : Set.MapsTo f Z Z') {x} {v : Fin n → ι → ℂ} (t : Tangent Z x v) : Tangent Z' (f x) (f ∘ v) :=
  ⟨m t.1, fun i => let ⟨γ, a, b, c⟩ := t.2 i; ⟨f ∘ γ, congrArg f a, f.hasFDerivAt.comp_hasDerivAt 0 b, c.mono fun _ => @m _⟩⟩

theorem IsZeroOnTangents.pb (m : Set.MapsTo f Z Z') {α : ComplexDifferentialForm σ n} (h : IsZeroOnTangents Z' α) : IsZeroOnTangents Z (pb f α) := fun _ _ t => h _ _ (t.map m)

variable {s : ℂ →+* ℂ} (hs : ∀ (z : ℂ) x, f (z • x) = s z • f x) (hf : Function.Injective f)
include hs hf

theorem IsForm.pb {α : ComplexDifferentialForm σ n} (h : IsForm α) : IsForm (pb f α) := by
  have ne {x} (hx : x ≠ 0) : f x ≠ 0 := fun e => hx (hf (e.trans (map_zero f).symm))
  have c : ContDiffOn ℝ ∞ (α ∘ f) {0}ᶜ := h.1.comp f.contDiff.contDiffOn fun x => ne
  refine ⟨(pbC f).contDiff.comp_contDiffOn c, fun x hx t ht c v => ?_⟩
  rw [pullbackForm_apply, pullbackForm_apply, ← h.2 (f x) (ne hx) (s t) ((map_ne_zero s).2 ht) (s ∘ c), hs]
  exact congrArg _ (funext fun i => by simp [hs])

variable (h0 : 0 ∉ Z') (m : Set.MapsTo f Z Z')
include h0 m

theorem Closed.pb {α : ComplexDifferentialForm σ n} (h : Closed Z' α) : Closed Z (pb f α) :=
  ⟨h.1.pb hs hf, fun x v t => by rw [extDeriv_pullbackForm (h.1.diff ((t.map m).ne h0))]; exact h.2.pb m x v t⟩

theorem Exact.pb {α : ComplexDifferentialForm σ n} (h : Exact Z' α) : Exact Z (pb f α) := by
  cases n with
  | zero => exact IsZeroOnTangents.pb m h
  | succ k =>
    obtain ⟨β, b, e⟩ := h
    refine ⟨_, b.pb hs hf, fun x v t => ?_⟩
    rw [Pi.sub_apply, extDeriv_pullbackForm (b.diff ((t.map m).ne h0))]
    exact e.pb m x v t

theorem IsClosedOfBidegree.pullbackForm_smul_of_bidegree {p q} {α : ComplexDifferentialForm σ n} (h : IsClosedOfBidegree Z' p q α) (x v z) (t : Tangent Z x v) : pb f α x (z • v) = s z ^ p * conj (s z) ^ q * pb f α x v := by
  rw [pullbackForm_apply, pullbackForm_apply, ← h.2.2 _ _ _ (t.map m)]
  exact congrArg _ (funext fun i => hs ..)
end

theorem rank_classes_le {s : ℂ →+* ℂ} (hs : Function.Surjective s) (φ : ComplexDifferentialForm σ n →ₛₗ[s] ComplexDifferentialForm ι n) (h0 : 0 ∉ Z) (h0' : 0 ∉ Z') (e : ∀ α, Exact Z' α ↔ Exact Z (φ α)) {a b}
    (m : Set.MapsTo φ a b) : Module.rank ℂ (classes Z' a) ≤ Module.rank ℂ (classes Z b) := by
  unfold classes
  rw [span_exact h0, span_exact h0']
  let q := (exactS h0' n).mapQ (exactS h0 n) φ fun α => (e α).1
  have i : Function.Injective q := (injective_iff_map_eq_zero q).2 fun y => Submodule.Quotient.induction_on _ y fun α k =>
    (Submodule.Quotient.mk_eq_zero _).2 ((e α).2 ((Submodule.Quotient.mk_eq_zero (exactS h0 n)).1 k))
  have r : Submodule.span ℂ ((exactS h0' n).mkQ '' a) ≤ (Submodule.span ℂ ((exactS h0 n).mkQ '' b)).comap q :=
    Submodule.span_le.2 (by rintro _ ⟨α, k, rfl⟩; exact Submodule.subset_span ⟨_, m k, rfl⟩)
  exact rank_le_of_surjective_injective s (q.restrict r).toAddMonoidHom hs (fun x y k => Subtype.ext (i (congrArg Subtype.val k))) (q.restrict r).map_smulₛₗ

def conjugateFormMap : ComplexDifferentialForm ι n →ₛₗ[starRingEnd ℂ] ComplexDifferentialForm ι n where
  toFun := tw Complex.conjCLE
  map_add' a b := by ext x v; simp [tw_apply]
  map_smul' c a := by ext x v; simp [tw_apply]

def pbL (f : (ι → ℂ) →L[ℝ] σ → ℂ) : ComplexDifferentialForm σ n →ₗ[ℂ] ComplexDifferentialForm ι n where
  toFun := pb f
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem hodge_symm (h0 : 0 ∉ Z) {p} (l : p ≤ n) : hodge Z n (n - p) = hodge Z n p := by
  have e (α : ComplexDifferentialForm ι n) : Exact Z α ↔ Exact Z (conjugateFormMap α) := ⟨(·.tw h0 _), fun h => by
    convert h.tw h0 Complex.conjCLE; ext x v; simp [conjugateFormMap, tw_apply]⟩
  have k (p q) := rank_classes_le (starRingEnd ℂ).surjective conjugateFormMap h0 h0 e (a := {α | IsClosedOfBidegree Z p q α}) (b := {α | IsClosedOfBidegree Z q p α}) fun _ h => h.bar h0
  unfold hodge piece
  rw [Nat.sub_sub_self l]
  exact congrArg Cardinal.toNat ((k ..).antisymm (k ..))

def conjCoordinates : (ι → ℂ) →L[ℝ] ι → ℂ := .pi fun i => Complex.conjCLE.toContinuousLinearMap.comp (.proj i)

theorem rank_star {Y : Set (ι → ℂ)} (h0 : 0 ∉ Z) (e : ∀ x, x ∈ Y ↔ star x ∈ Z) (p q) :
    Module.rank ℂ (classes Z {α : ComplexDifferentialForm ι n | IsClosedOfBidegree Z p q α}) ≤ Module.rank ℂ (classes Y {α : ComplexDifferentialForm ι n | IsClosedOfBidegree Y q p α}) := by
  have hs (z : ℂ) (x : ι → ℂ) : conjCoordinates (z • x) = conj z • conjCoordinates x := star_smul z x
  have hf : Function.Injective (conjCoordinates (ι := ι)) := star_injective
  have h1 : 0 ∉ Y := fun h => h0 (by simpa using (e 0).1 h)
  have m : Set.MapsTo conjCoordinates Y Z := fun x => (e x).1
  have m' : Set.MapsTo conjCoordinates Z Y := fun x h => (e (star x)).2 (by rwa [star_star])
  refine rank_classes_le (RingHom.id ℂ).surjective (pbL conjCoordinates) h1 h0 (fun α => ⟨Exact.pb hs hf h0 m, fun h => ?_⟩) fun α h =>
    ⟨(add_comm ..).trans h.1, h.2.1.pb hs hf h0 m, fun x v z t => (h.pullbackForm_smul_of_bidegree hs hf h0 m x v z t).trans (by rw [Complex.conj_conj, mul_comm (conj z ^ p)]; rfl)⟩
  convert Exact.pb hs hf h1 m' h
  ext x v
  exact congrArg₂ (α · ·) (star_star x).symm (star_star v).symm

theorem s_forms : St_forms := fun ι _ Z n h0 => by
  refine ⟨(Submodule.span_eq (closedS h0 n)).le, (span_exact h0).le, fun p => hodge_symm h0, Finset.sum_congr rfl fun p l => ?_⟩
  have l := Nat.le_of_lt_succ (Finset.mem_range.1 l)
  have e (x) : x ∈ star '' Z ↔ star x ∈ Z := Set.mem_image_iff_of_inverse star_star star_star
  rw [← hodge_symm h0 l]
  unfold hodge piece
  rw [Nat.sub_sub_self l]
  exact congrArg (Multiset.replicate · _) (congrArg Cardinal.toNat
    ((rank_star (fun h => h0 (by simpa using (e 0).1 h)) (fun x => by rw [e, star_star]) ..).antisymm (rank_star h0 e ..)))

end GeneralLinearForms.DeRham
