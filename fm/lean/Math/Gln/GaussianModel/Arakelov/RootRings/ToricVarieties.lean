import Gln.GaussianModel.Arakelov.Motives.Sheaves.FreeModules
import Gln.GaussianModel.Arakelov.Digits.SquareOfVariety

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Arakelov.Round
open GaussianVarieties Ground RamanujanBound RamanujanBound.Variety Finset Filter Function Motive Digit
open GaussianVarieties.Jets (Idx evalFst evalSnd box_deg_induction box_induction)

section
variable {X Y Z : Variety Qbar} {n : ℕ}

structure Splits (X : Variety Qbar) (δ : X.G → ℤ) (u : X.G) (x : Fin n → X.A) : Prop where
  basis (m : ℤ) : ∃ (V : Idx) (y : V → X.A) (c : V → Module.End Qbar X.A), (∀ p, y p ∈ X.deg (m • u) ∧ ∀ {I} {v : I → ℕ} {f}, Digits v f → Digits v (c p <| f ·)) ∧
    ∀ g, δ g = 0 → (∀ f ∈ X.deg (g + m • u), (∀ p, c p f ∈ X.deg g) ∧ ∑ p, c p f * y p = f) ∧ ∀ f ∈ X.deg g, ∀ p q, c p (f * y q) = if q = p then f else 0
  koszul {g} {c : Finset (Fin n) → X.A} : 0 < δ g → (∀ U, c U ∈ X.deg (g + #U • u)) → Koszul.d x c = 0 → ∃ b, (∀ U, b U ∈ X.deg (g + #U • u)) ∧ Koszul.d x b = c

theorem koszul_map {A B σ : Type} [CommRing A] [CommRing B] [LinearOrder σ] {x : σ → A} {y : σ → B} (φ : A →+ B) (h : ∀ j a, φ (x j * a) = y j * φ (a)) (c) :
    Koszul.d y (φ <| c ·) = (φ <| Koszul.d x c ·) := by ext; simp only [Koszul.d_apply, map_sum, map_zsmul, smul_eq_mul, h]

theorem Splits.left {δ u} {x : Fin n → X.A} (h : Splits X δ u x) {d} (F : Frame Y d) : Splits (X.prod Y) (δ ·.1) (u, 0) ((X.fst Y).ring <| x ·) := by
  have mem {g g' a b} (p : a ∈ X.deg g) (q : b ∈ Y.deg g') : (X.snd Y).ring b * (X.fst Y).ring a ∈ (X.prod Y).deg (g, g') :=
    (X.prod Y).mul_mem ((X.snd Y).map_mem q) ((X.fst Y).map_mem p) (Prod.ext (zero_add _) (add_zero _))
  have deg (g : (X.prod Y).G) (m : ℤ) : g + m • (show (X.prod Y).G from (u, 0)) = (g.1 + m • u, g.2) := Prod.ext rfl (show g.2 + m • 0 = _ by simp)
  refine ⟨fun m => ?_, fun {g c} pos m z => ?_⟩
  · obtain ⟨V, y, c, p, k⟩ := h.basis m
    let C (p) : (X.prod Y).A →ₗ[Qbar] (X.prod Y).A := (c p).rTensor Y.A
    have e (p a b) : C p ((X.snd Y).ring b * (X.fst Y).ring a) = (X.snd Y).ring b * (X.fst Y).ring (c p a) := by simp only [← tmul_eq]; rfl
    refine ⟨V, ((X.fst Y).ring <| y ·), C, fun v => ⟨(map_zsmul (X.fst Y).deg m u) ▸ (X.fst Y).map_mem (p v).1, fun h => ?_⟩, fun g z => ⟨fun f i => ?_, fun f i v w => ?_⟩⟩
    · obtain ⟨W, a, b, few, s, t, eq⟩ := h.tensor (k := Qbar) (A := X.A) (B := Y.A)
      exact (Digits.univ_sum (f := fun i w => (X.snd Y).ring (b i w) * (X.fst Y).ring (c v (a i w)))
        (((digits₁_iff.1 t).map _).mul (((p v).2 (digits₁_iff.1 s)).map _)) few).congr fun i => by rw [eq, map_sum]; simp only [tmul_eq, e]
    · rw [deg] at i
      exact box_deg_induction i (fun a s b t => by simp only [e, mul_assoc, ← mul_sum, ← map_mul, ← map_sum]; exact ((k _ z).1 a s).imp (fun h p => mem (h p) t) (by rw [·]))
        fun _ _ a b => by simp only [map_add, add_mul, sum_add_distrib]; exact ⟨fun p => add_mem (a.1 p) (b.1 p), congrArg₂ (· + ·) a.2 b.2⟩
    exact box_deg_induction i (fun a s b _ => by rw [mul_assoc, ← map_mul, e, (k _ z).2 a s]; split_ifs <;> simp) fun _ _ a b => by rw [add_mul, map_add, a, b, ite_add_zero]
  simp only [← natCast_zsmul, deg] at m ⊢; simp only [natCast_zsmul] at m ⊢
  choose b i e using fun p => h.koszul (c := (evalSnd (F.cov g.2 p) <| c ·)) pos
    (fun U => box_deg_induction (m U) (fun _ m _ _ => by rw [Jets.evalSnd_mul]; exact Submodule.smul_mem _ _ m) fun _ _ a b => by rw [map_add]; exact add_mem a b)
    ((koszul_map (x := ((X.fst Y).ring <| x ·)) (evalSnd (F.cov g.2 p)).toAddMonoidHom (fun j f => box_induction (fun a b => by
      simp only [LinearMap.toAddMonoidHom_coe]; rw [mul_left_comm, ← map_mul, Jets.evalSnd_mul, Jets.evalSnd_mul, mul_smul_comm])
        (fun _ _ a b => by simp only [mul_add, map_add, a, b]) f) c).trans (by rw [z]; ext; simp))
  refine ⟨∑ p, fun U => (X.snd Y).ring (F.vec _ p) * (X.fst Y).ring (b p U), fun U => by rw [Finset.sum_apply]; exact sum_mem fun p _ => mem (i p U) (F.vec_mem ..), ?_⟩
  erw [map_sum, sum_congr rfl fun p _ => koszul_map (x := x) (y := ((X.fst Y).ring <| x ·)) ((AddMonoidHom.mulLeft ((X.snd Y).ring (F.vec _ p))).comp (X.fst Y).ring) (by simp [mul_left_comm]) (b p)]
  ext U; simp only [e, Finset.sum_apply]
  refine box_deg_induction (m U) (fun a _ b t => ?_) fun _ _ a b => by simp only [map_add, sum_add_distrib, a, b]
  conv_rhs => rw [← F.sum t]
  simp only [Jets.evalSnd_mul, AddMonoidHom.comp_apply, AddMonoidHom.coe_mulLeft, AddMonoidHom.coe_coe, map_sum, map_mul, Algebra.smul_def, Map.Linear.commutes, sum_mul]
  exact sum_congr rfl fun _ _ => by ring

theorem Splits.congr {δ u} {x : Fin n → X.A} (h : Splits X δ u x) (φ : X.A ≃ₐ[Qbar] Z.A) (ψ : X.G ≃+ Z.G) (mem : ∀ {g f}, φ f ∈ Z.deg g ↔ f ∈ X.deg (ψ.symm g)) :
    Splits Z (δ <| ψ.symm ·) (ψ u) (φ <| x ·) := by
  have back {g f} (m : f ∈ Z.deg g) : φ.symm f ∈ X.deg (ψ.symm g) := mem.1 (by simpa)
  refine ⟨fun m => ?_, fun {g c} pos m z => ?_⟩
  · obtain ⟨V, y, c, p, k⟩ := h.basis m
    refine ⟨V, (φ <| y ·), fun p => φ.toLinearMap ∘ₗ c p ∘ₗ φ.symm.toLinearMap, fun v => ⟨by simpa [mem] using (p v).1, fun h => ((p v).2 (h.map φ.symm)).map φ⟩,
      fun g z => ⟨fun f i => ?_, fun f i v w => by simp [(k _ z).2 _ (back i), apply_ite φ]⟩⟩
    exact ((k _ z).1 (φ.symm f) (by simpa using back i)).imp (fun h p => mem.2 (h p)) fun e => by simpa using congrArg φ e
  obtain ⟨b, i, e⟩ := h.koszul (c := (φ.symm <| c ·)) pos (fun U => by simpa using back (m U))
    ((koszul_map (x := (φ <| x ·)) (φ.symm : Z.A →+ X.A) (by simp) c).trans (by rw [z]; ext; simp))
  exact ⟨(φ <| b ·), by simpa [mem], (koszul_map (x := x) (φ : X.A →+ Z.A) (by simp) b).trans (by simp [e])⟩

theorem Splits.right {δ u} {x : Fin n → X.A} (h : Splits X δ u x) {d} (F : Frame Y d) : Splits (Y.prod X) (δ ·.2) (0, u) ((Y.snd X).ring <| x ·) := by
  let φ (X Y : Variety Qbar) : (X.prod Y).A ≃ₐ[Qbar] (Y.prod X).A := Algebra.TensorProduct.comm Qbar X.A Y.A
  have mem {X Y : Variety Qbar} {g f} (m : f ∈ (X.prod Y).deg g) : φ X Y f ∈ (Y.prod X).deg g.swap := box_deg_induction m (fun a p b q => by
    rw [← tmul_eq]; exact Set.mem_of_eq_of_mem (tmul_eq b a) ((Y.prod X).mul_mem ((Y.snd X).map_mem p) ((Y.fst X).map_mem q) (Prod.ext (zero_add _) (add_zero _))))
      fun _ _ a b => by rw [map_add]; exact add_mem a b
  exact (h.left F).congr (φ X Y) AddEquiv.prodComm ⟨fun m => Set.mem_of_eq_of_mem ((φ X Y).symm_apply_apply _).symm (mem m), mem⟩
end

variable [Ground]

class Toric (𝓧 : Based) where
  [standard : Standard 𝓧.X]
  moving : standard.ι → Bool
  rate : 𝓧.G →+ standard.ι → ℚ
  injective : Injective rate
  range (q) : (∃ a, rate a = q) ↔ ∀ k, moving k = false → ∃ n : ℤ, n = q k
  val (a k) : ∀ᶠ i in τ.𝒰, standard.degree (𝓧.D.val a i) k = rate a k * (bif moving k then τ.N i else 1 : ℕ)
  cone {a} : a ∈ 𝓧.axes.cone ↔ 0 ≤ rate a
  unit : rate 𝓧.unit = 1
  {n : standard.ι → ℕ}
  pick (k) : Fin (n k) → standard.σ
  distinct (k) : Injective (pick k)
  block (k j) : standard.block (pick k j) = k
  all {s k} : moving k → standard.block s = k → ∃ j, pick k j = s
  corner : Fin (𝓧.r + 1) → ∀ k, Fin (n k)
  onto : Surjective corner
  axes (j i) : 𝓧.axes.val j i = ∏ k, standard.reduce (.X (pick k (corner j k))) ^ bif moving k then τ.N i else 1
  splits {k} : moving k = false → Splits 𝓧.X (standard.degree · k) (standard.degree.symm (Pi.single k 1)) (standard.reduce <| .X <| pick k ·)

instance Toric.prod {𝓧 𝓨 : Based} [s : Toric 𝓧] [t : Toric 𝓨] : Toric (𝓧.prod 𝓨) :=
  letI := s.standard; letI := t.standard
  have var (j) : (Standard.prod (X := 𝓧.X) (Y := 𝓨.X)).reduce (.X j) =
    j.elim ((𝓧.X.fst 𝓨.X).ring <| s.standard.reduce <| .X ·) ((𝓧.X.snd 𝓨.X).ring <| t.standard.reduce <| .X ·) := MvPolynomial.aeval_X ..
  { standard := Standard.prod, moving := Sum.elim s.moving t.moving, n := Sum.elim s.n t.n
    rate := .mk' (fun a => Sum.elim (s.rate a.1) (t.rate a.2)) fun _ _ => by ext (_ | _) <;> simp
    injective _ _ e := Prod.ext (s.injective congr($e ∘ .inl)) (t.injective congr($e ∘ .inr))
    range q := .trans (by simp [funext_iff, Sum.forall (α := s.standard.ι)]) (((s.range (q ∘ .inl)).and (t.range (q ∘ .inr))).trans
      (Sum.forall (p := fun k => k.elim s.moving t.moving = false → ∃ n : ℤ, n = q k)).symm)
    val a := Sum.rec (s.val a.1) (t.val a.2)
    cone := (s.cone.and t.cone).trans Sum.const_le_elim_iff.symm
    unit := funext (Sum.rec (congrFun s.unit) (congrFun t.unit))
    pick | .inl k, j => .inl (s.pick k j) | .inr k, j => .inr (t.pick k j)
    distinct | .inl k => Sum.inl_injective.comp (s.distinct k) | .inr k => Sum.inr_injective.comp (t.distinct k)
    block | .inl k, j => congrArg Sum.inl (s.block k j) | .inr k, j => congrArg Sum.inr (t.block k j)
    all := by rintro (v | v) _ m rfl; exacts [(s.all m rfl).imp fun _ => congrArg _, (t.all m rfl).imp fun _ => congrArg _]
    corner j | .inl k => s.corner (Graded.Axes.pairs j).1 k | .inr k => t.corner (Graded.Axes.pairs j).2 k
    onto c := have ⟨a, p⟩ := s.onto (c <| .inl ·); have ⟨b, q⟩ := t.onto (c <| .inr ·); ⟨Graded.Axes.pairs.symm (a, b), by ext (_ | _) : 1 <;> simp [p, q]⟩
    axes j i := .trans ((mul_comm ..).trans (by simp only [var, s.axes, t.axes, map_prod, map_pow]; rfl)) (Fintype.prod_sum_type _).symm
    splits := by
      rintro (k | k) m <;> simp only [var]
      · convert! (s.splits m).left 𝓨.frame using 1
        exact (AddEquiv.symm_apply_eq _).2 (by ext (_ | _) <;> simp [Pi.single_apply] <;> grind)
      convert! (t.splits m).right 𝓧.frame using 1
      exact (AddEquiv.symm_apply_eq _).2 (by ext (_ | _) <;> simp [Pi.single_apply] <;> grind) }

end Arakelov.Round
