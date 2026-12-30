import Gln.GaussianModel.AllRanks.Heights.FarCycle.RationalFunctionKernels
import Gln.GaussianModel.AllRanks.Heights.FarCycle.Jets
import Gln.GaussianModel.AllRanks.Heights.RationalPowers
import Gln.GaussianModel.AllRanks.Heights.Embeddings
import Gln.GaussianModel.AllRanks.ShtukaLowerBound.MatrixSpan

noncomputable section

namespace Grand.FarCycle.Base
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass RankTwoForms.Planes Filter Topology Far Real Lower Finset
open GaussianFoundations.Motives (Qbar)
open scoped Polynomial

variable {τ : Scale} {L : Lin} [World L] {W : AllFields τ L} {𝕂 : Type} [Field 𝕂] [NumberField 𝕂] {𝔢 : 𝕂 →+* GaussianFoundations.Motives.Qbar} {ι κ μ ν : Type} [Fintype ι] [DecidableEq ι] [Finite κ] [Finite μ] [Finite ν] (C : Base W 𝔢 ι)
  {β d : ℝ} {M : ℕ} {g g' : τ → Qbar[X]}

def RepresentsMap (f : ℕ → L.Map κ μ) (F : C.Φ.Map κ μ) : Prop := C.Rep (fun k => (f k).graph) F.graph

namespace RepresentsMap
variable {C} {f f' : ℕ → L.Map κ μ} {F F' : C.Φ.Map κ μ}

protected theorem const (f : L.Map κ μ) : C.RepresentsMap (fun _ => f) (C.const.onMap f) := by rw [RepresentsMap, ← Hom.map_graph]; exact .const _

protected theorem comp {g : ℕ → L.Map μ ν} {G} (h : C.RepresentsMap g G) (h' : C.RepresentsMap f F) : C.RepresentsMap (fun k => (g k).comp (f k)) (G.comp F) := by
  simpa only [RepresentsMap, Lin.Map.graph_comp] using Rep.natural₂ relComp (by simp) h h'

protected theorem add (h : C.RepresentsMap f F) (h' : C.RepresentsMap f' F') : C.RepresentsMap (fun k => f k + f' k) (F + F') := by
  have e {Ω : Lin} (f g : Ω.Map κ μ) : f + g = (Lin.Map.ofMat (.fst + .snd)).comp (f.pair g) := by ext; simp
  have p {Ω : Lin} (f g : Ω.Map κ μ) : (f.pair g).graph = f.graph.comap (.pull (Sum.map id .inl)) ⊓ g.graph.comap (.pull (Sum.map id .inr)) := by
    ext; simp [Lin.Map.mem_graph, funext_iff]
  simpa only [RepresentsMap, e, Lin.Map.graph_comp, Lin.Map.graph_ofMat, p] using Rep.natural₂
    (fun X Y => (relOfMat (.fst + .snd)).relComp (X.comap (.pull (Sum.map id .inl)) ⊓ Y.comap (.pull (Sum.map id .inr)))) (by simp) h h'

protected theorem sum {α : Type*} {s : Finset α} {f : α → ℕ → L.Map κ μ} {F : α → _} (h : ∀ a, C.RepresentsMap (f a) (F a)) :
    C.RepresentsMap (fun k => ∑ a ∈ s, f a k) (∑ a ∈ s, F a) := by
  induction s using Finset.cons_induction with
  | empty => simpa using RepresentsMap.const (C := C) (0 : L.Map κ μ)
  | cons a s _ ih => simpa only [sum_cons] using (h a).add ih

theorem unique [Nonempty ι] (h : C.RepresentsMap f F) (h' : C.RepresentsMap f' F') (e : ∀ k, f k = f' k) : F = F' := Lin.Map.graph_injective (Rep.unique h (funext e ▸ h'))

end RepresentsMap

variable [Nonempty ι] (z : MvRationalFunctions 𝕂 ι)

theorem exists_jet (p : 0 < β) (m : 0 < M) : ∃ (U : ℕ → L.Map Unit Unit) (ρ : C.Φ.Map Unit Unit), (∀ h : Cost C.k, h ρ.graph ≤ h (C.kernel z (M * β) (M : ℝ)⁻¹)) ∧
    ∀ {g d}, IsPoly Adm g → (Width.N τ).DegLe g d → β + d < M * β → ∃ V : ℕ → L.Map Unit Unit,
      C.RepresentsMap (fun k => thinOp ((levels W).frame β) (𝔢 (C.ev z k)) g) (∑ j ∈ range M, C.const.onMap (U j) * ρ * C.const.onMap (V j)) := by
  have c := (levels W).coarser p m
  let F := (levels W).frame (M * β)
  have e (z : Qbar) : (F.rem Unit (((levels W).width β).root z 1)).graph = (kernAt W (M * β) z (M : ℝ)⁻¹).comap (.fst - .snd) ⊓ (F.polys Unit (M : ℝ)⁻¹).comap .snd := by
    have q : IsMonic Adm ((levels W).width (M * β)) _ (M : ℝ)⁻¹ := .root (.adm z) (by simp)
    rw [kernAt, Acts.kernel_eq _ (by simp) (by simp), show F.rem Unit (((levels W).width β).root z 1) = F.rem Unit (((levels W).width (M * β)).root z (M : ℝ)⁻¹) from
      F.oper_congr (isMonic_root_one _).rem (c.width.mono fun i e _ => by simp [Width.root, Width.len, e, m.ne'])]
    ext x
    simp only [Lin.Map.mem_graph, Lin.Sub.mem_inf, Lin.Sub.mem_comap, Acts.mem_multiples_iff, Mat.sub_app, map_sub, sub_eq_zero, Mat.pull_app, F]
    refine ⟨fun e => ?_, fun h => h.1.2.trans (F.rem_of_mem q h.2)⟩
    rw [← e]; exact ⟨⟨by simp [Acts.polys_eq_top], (F.rem_of_mem q (F.rem_mem_polys q _)).symm⟩, F.rem_mem_polys q _⟩
  have r := Rep.natural₂ (fun X Y => X.comap (.fst - .snd : Mat (Unit ⊕ Unit) Unit) ⊓ Y.comap .snd) (by simp)
    (C.rep_kernel z (l := M * β) (by positivity) (M : ℝ)⁻¹) (.const (F.polys Unit (M : ℝ)⁻¹))
  simp only [← e] at r
  refine ⟨fun j => F.oper Unit Unit fun _ p => .X ^ j * p.expand _ M, .ofGraph _
    ((r.natural₂ (fun X _ => X.map .fst) (by simp) r).unique (by simpa using Rep.const (C := C) (κ := Unit) ⊤))
    ((r.natural₂ (fun X _ => X.comap .inr) (by simp) r).unique (by simpa using Rep.const (C := C) (κ := Unit) ⊥)), fun h => ?_, fun {g d} o ⟨n, t, le⟩ lt => ?_⟩
  · grw [Lin.Map.graph_ofGraph, h.inf_le, h.comap_le, h.comap_le, h.const (A := C.const _) (by simp), add_zero]
  have fit : ∀ᶠ i in τ.𝒰, (levels W).width β i + (g i).natDegree ≤ (levels W).width (M * β) i := by
    filter_upwards [le, Line.le_of_ratio (Width.ratio_add _ ((levels W).width β).ratio_scale t) ((levels W).width (M * β)).ratio_scale
      (by rwa [(levels W).scale_width p, (levels W).scale_width (by positivity)])] with i using by lia
  simp only [thin_eq_sum _ _ c o fit]
  exact ⟨_, .sum fun j => ((RepresentsMap.const _).comp (by rwa [RepresentsMap, Lin.Map.graph_ofGraph])).comp (.const _)⟩

@[irreducible] def jet (β : ℝ) (g : τ → Qbar[X]) : C.Φ.Map Unit Unit := Classical.epsilon (C.RepresentsMap fun k => thinOp ((levels W).frame β) (𝔢 (C.ev z k)) g)

theorem rep_jet (p : 0 < β) (h : IsPoly Adm g) : C.RepresentsMap (fun k => thinOp ((levels W).frame β) (𝔢 (C.ev z k)) g) (C.jet z β g) := by
  obtain ⟨d, r⟩ := h.short.exists_ratio
  obtain ⟨M, l⟩ := exists_lt_nsmul p d
  obtain ⟨U, ρ, -, k⟩ := C.exists_jet z p M.succ_pos
  obtain ⟨V, k⟩ := k h ⟨_, r, .of_forall fun _ => le_rfl⟩ (by rw [nsmul_eq_mul] at l; push_cast; linarith)
  unfold jet; exact Classical.epsilon_spec ⟨_, k⟩

theorem jet_mul (p : 0 < β) (h : IsPoly Adm g) (h' : IsPoly Adm g') : (C.jet z β fun i => g i * g' i) = C.jet z β g * C.jet z β g' :=
  (C.rep_jet z p (h.mul h')).unique ((C.rep_jet z p h).comp (C.rep_jet z p h')) fun _ => thin_mul _ _ h h'

theorem jet_add (p : 0 < β) (h : IsPoly Adm g) (h' : IsPoly Adm g') : (C.jet z β fun i => g i + g' i) = C.jet z β g + C.jet z β g' :=
  (C.rep_jet z p (h.add h')).unique ((C.rep_jet z p h).add (C.rep_jet z p h')) fun _ => thin_add _ _ h h'

theorem jet_one (p : 0 < β) : (C.jet z β fun _ => 1) = 1 := ((C.rep_jet z p .one).unique (.const 1) fun _ => thin_one ..).trans (by simp)

theorem cost_apply_rels_jet_le_mul_kernel {B : Type} [Fintype B] {g : B → τ → Qbar[X]} (p : 0 < β) (m : 0 < M) (o : ∀ b, IsPoly Adm (g b)) (le : ∀ b, (Width.N τ).DegLe (g b) d)
    (lt : β + d < M * β) (h : Cost C.k) : h (rels fun b => C.jet z β (g b)) ≤ M * h (C.kernel z (M * β) (M : ℝ)⁻¹) := by
  obtain ⟨U, ρ, cost, k⟩ := C.exists_jet z p m
  choose V k using fun b => k (o b) (le b) lt
  have c {κ μ : Type} [Finite κ] [Finite μ] (f : L.Map κ μ) : h (C.const.onMap f).graph = 0 := h.const (by rw [← Hom.map_graph]; simp [-Hom.map_graph])
  have e : (rels fun b => C.jet z β (g b)) =
      (∑ j ∈ range M, (C.const.onMap (U j)).comp (ρ.comp (∑ b, (C.const.onMap (V b j)).comp (.ofMat (.pull fun _ => b))))).ker := by
    ext; simp [(C.rep_jet z p (o _)).unique (k _) fun _ => rfl, sum_comm (s := range M)]
  grw [e, Lin.Map.ker, Lin.Map.preimage, h.relPreimage_le, h.const C.k.bot, add_zero, h.sum_le, sum_le_card_nsmul _ _ (h ρ.graph) fun j _ => ?_, card_range, nsmul_eq_mul, cost]
  grw [h.comp_le, c, h.comp_le, h.sum_le, sum_nonpos fun b _ => (h.comp_le ..).trans (by rw [c, h.ofMat, add_zero])]; simp

theorem cost_apply_graph_le_rels_jet {a : Auto C.Φ} (p : 0 < β) (e : a.1 = C.jet z β g) (h : Cost C.k) : h a.1.graph ≤ h (rels fun b => C.jet z β (![fun _ => 1, g] b)) := by
  rw [show (fun b => C.jet z β (![fun _ => 1, g] b)) = fun b => (![1, a] b).1 by simp [funext_iff, C.jet_one _ p, e]]
  simpa using h.ratio_le ![1, a] 0 1

variable (δ : Pos) (i : ι)

omit [Nonempty ι] in
theorem exists_power : ∃ f : (MvRationalFunctions 𝕂 ι)ˣ →* Auto (C.M i), ∀ z : (MvRationalFunctions 𝕂 ι)ˣ, (C.limit i).To (fun k => (numAt W 𝔢 (C.ev z k) δ).1.graph) (f z).1.graph := by
  have (z : (MvRationalFunctions 𝕂 ι)ˣ) : ∃ a : Auto (C.M i), (C.limit i).To (fun k => (numAt W 𝔢 (C.ev z k) δ).1.graph) a.1.graph := by
    obtain ⟨c, h⟩ := C.exists_degree z
    obtain ⟨G, t⟩ := (C.limit i).exists_lim (X := fun k => (numAt W 𝔢 (C.ev z k) δ).1.graph) <| .of_ht_le (C := δ * c) <| by
      filter_upwards [h i] with k l
      rw [div_le_iff₀ (C.unit_pos k), mul_assoc, ← hasSize_zero]
      exact (hasSize_numAt W 𝔢 _ δ.2).mono (mul_le_mul_of_nonneg_left l δ.2.le) le_rfl
    obtain ⟨a, rfl⟩ := ModelUltralimit.exists_auto t
    exact ⟨a, t⟩
  choose f t using this
  refine ⟨.mk' f fun a b => Auto.graph_inj.1 (((t _).congr ?_).unique (ModelUltralimit.to_mul (t a) (t b))), t⟩
  filter_upwards [C.ev_mul a b i, C.ev_ne i a.ne_zero, C.ev_ne i b.ne_zero] with k e x y
  rw [Units.val_mul, e, numAt_mul W 𝔢 x y]

def power : (MvRationalFunctions 𝕂 ι)ˣ →* Auto (C.M i) := (C.exists_power δ i).choose

omit [Nonempty ι] in
theorem to_power (z : (MvRationalFunctions 𝕂 ι)ˣ) : (C.limit i).To (fun k => (numAt W 𝔢 (C.ev z k) δ).1.graph) (C.power δ i z).1.graph := (C.exists_power δ i).choose_spec z

omit [Nonempty ι] in
theorem on_power (z) : On ∅ (C.power δ i z).1.graph := by
  rw [← (C.limit i).toUProd.on_iff, (C.limit i).to_iff.1 (C.to_power δ i z)]; exact on_ultralimit (.of_forall fun _ => on_numAt ..)

def scal : (MvRationalFunctions 𝕂 ι)ˣ →* InvertibleMatrixClass (C.M i) := ⟨⟨fun z => matrixClass (C.power δ i z), by simp⟩, fun a b => by simp [matrixClass_mul_of_scalar (C.on_power δ i a)]⟩

omit [Nonempty ι] in
theorem size_scal {z : (MvRationalFunctions 𝕂 ι)ˣ} (h : ∀ᶠ k in C.𝒱 i, hgt (C.ev z k) ≤ C.unit k) : (C.scal δ i z).Size δ 0 :=
  InvertibleMatrixClass.size_matrixClass.2 <| ModelUltralimit.hasSize_of_eventually (C.to_power δ i z) <| h.mono fun _ h =>
    (hasSize_numAt W 𝔢 _ δ.2).mono (mul_le_mul_of_nonneg_left h δ.2.le) le_rfl

def coordUnit (j : ι) : (MvRationalFunctions 𝕂 ι)ˣ := .mk0 _ (coord_ne_zero j)

omit [Nonempty ι] in
theorem tilt_scal (j) (e : ℕ) {Λ : ℝ} (l : 0 ≤ Λ) : (C.scal δ i (coordUnit j ^ e)).tilt Λ = min Λ (δ * e * Pi.single (M := fun _ => ℝ) j 1 i) := by
  refine (InvertibleMatrixClass.tilt_matrixClass ..).trans <| tendsto_nhds_unique_of_eventuallyEq (ModelUltralimit.tendsto_tiltHt (C.to_power δ i _) l)
    (tendsto_const_nhds.min ((C.tendsto_log i j).const_mul _)) ?_
  have ⟨φ, h, c, _⟩ := C.exists_hom i
  have : ∀ᶠ k in C.𝒱 i, C.ev (coordUnit j ^ e).1 k = (C.pt k j ^ e : ℤ) := Germ.coe_eq.1 (by simp [h, coordUnit, c]; rfl)
  filter_upwards [this] with k h
  have u := C.unit_pos k
  rw [h, numAt_int, tiltHt_numPow _ _ _ (by positivity), ← min_div_div_right u.le, abs_of_pos δ.2, Int.cast_pow, log_pow]
  congr 1 <;> field

def Im (X : ℝ → InvertibleMatrixClass C.Φ) (z : (MvRationalFunctions 𝕂 ι)ˣ) : Prop := ∀ ε > 0, ∀ᶠ β in 𝓝[>] 0, ∀ i, (InvertibleMatrixClass.emb (C.emb i) (X β) / C.scal δ i z).Size ε 0

theorem exists_im (q : 𝕂) (w : (MvRationalFunctions 𝕂 ι)ˣ) (e : w = z + cst (ι := ι) q) : ∃ a : ℝ → Auto C.Φ,
    (∀ β > 0, (a β).1 = C.jet z β fun i => (.X + .C (𝔢 q)) ^ (rounding τ δ i).toNat) ∧ C.Im δ (fun β => matrixClass (a β)) w := by
  have r := ratio_rounding (τ := τ) δ.2
  have o : IsPoly Adm fun i => (.X + .C (𝔢 q)) ^ (rounding τ δ i).toNat := .pow (add_mem (by simp) (C_mem_powerRing.2 (by simp))) (.of_ratio r)
  have ev i : ∀ᶠ k in C.𝒱 i, C.ev w k ≠ 0 ∧ 𝔢 (C.ev z k) + 𝔢 q = 𝔢 (C.ev w k) := by
    filter_upwards [C.ev_ne i w.ne_zero, C.ev_add z (cst q) i, C.ev_cst i q] with k n a b using ⟨n, by simp [e, a, b]⟩
  have (β) (p : 0 < β) : IsUnit (C.jet z β fun i => (.X + .C (𝔢 q)) ^ (rounding τ δ i).toNat) := by
    have i := ((Rep.natural₂ relPreimage (by simp) (C.rep_jet z p o) (.const ⊥)).congr fun i => (ev i).mono fun k h =>
      (Lin.Map.injective_iff _).1 (Lin.Map.isUnit_iff.1 (isUnit_thin _ _ (by simp [h]) (.of_ratio r))).1).unique (.const ⊥)
    rw [C.const.map_bot] at i
    replace i := (Lin.Map.injective_iff _).2 i
    exact Lin.Map.isUnit_iff.2 ⟨i, (Lin.Map.injective_iff_surjective _ rfl).1 i⟩
  choose! a val using this
  obtain ⟨c, h⟩ := C.exists_taylor z
  obtain ⟨c', h'⟩ := C.exists_taylor w
  refine ⟨a, val, fun ε pos => ?_⟩
  have : ∀ᶠ β in 𝓝 0, β * (2 * c + c' + 1) < ε := ContinuousAt.eventually_lt (by fun_prop) (by fun_prop) (by simpa)
  filter_upwards [nhdsWithin_le_nhds this, self_mem_nhdsWithin] with β (small : _ < _) (p : 0 < β) i
  rw [InvertibleMatrixClass.emb_matrixClass, div_eq_inv_mul, ← map_inv, scal, MonoidHom.coe_mk, OneHom.coe_mk, ← matrixClass_mul_of_scalar (C.on_power ..),
    Auto.commute_of_scalar (C.on_power ..) _, InvertibleMatrixClass.size_matrixClass, Auto.graph_mul, Auto.graph_hom, val β p]
  refine ModelUltralimit.hasSize_of_eventually (ModelUltralimit.to_relComp (C.rep_jet z p o i) (C.to_power δ i w⁻¹)) ?_
  filter_upwards [ev i, C.ev_inv w i, h i, h' i, ((C.tendsto_unit i).const_mul_atTop p).eventually_ge_atTop (δ * log 2)] with k ⟨n, e⟩ inv h h' big
  have s := hasSize_thin ((levels W).frame β) (𝔢 (C.ev z k)) (q := 𝔢 q) (by simp [e, n]) r
  rw [thin_mul _ _ o (.const (.pow _ (.of_ratio r))), thin_const _ _ (.pow _ (.of_ratio r)), e, ← map_inv₀, ← val_numAt (inv_ne_zero n) δ.2] at s
  rw [← Lin.Map.graph_comp, Units.val_inv_eq_inv_val, inv]
  refine s.mono ?_ le_rfl
  have u := C.unit_pos k
  grw [(levels W).scale_width p, ← map_neg, h _ rfl, h _ (height_neg₂ _), h' _ (height_inv₂ _), big, ← small]
  linarith

omit [Nonempty ι]

namespace Im
variable {C δ} {a b : ℝ → Auto C.Φ} {X Y : ℝ → InvertibleMatrixClass C.Φ} {z w : (MvRationalFunctions 𝕂 ι)ˣ}

protected theorem one : C.Im δ (fun _ => 1) 1 := fun _ p => .of_forall fun _ _ => by simpa using InvertibleMatrixClass.Size.one.mono p.le le_rfl

protected theorem mul (h : C.Im δ X z) (k : C.Im δ Y w) : C.Im δ (fun β => X β * Y β) (z * w) := fun _ p => by
  filter_upwards [h _ (half_pos p), k _ (half_pos p)] with β h k i
  simpa [mul_div_mul_comm] using (h i).mul (k i)

theorem comp (h : C.Im δ (fun β => matrixClass (a β)) z) (k : C.Im δ (fun β => matrixClass (b β)) w) : C.Im δ (fun β => matrixClass (a β * b β)) (z * w) := fun _ p => by
  filter_upwards [h _ (half_pos p), k _ (half_pos p)] with β h k i
  simp only [InvertibleMatrixClass.emb_matrixClass] at h k ⊢
  rw [map_mul, map_mul, div_eq_mul_inv, mul_inv]; exact ((h i).comp_mul (k i)).mono (by simp) (by simp)

protected theorem inv (h : C.Im δ (fun β => matrixClass (a β)) z) : C.Im δ (fun β => matrixClass (a β)⁻¹) z⁻¹ := fun ε p => (h ε p).mono fun β h i => by
  simp only [InvertibleMatrixClass.emb_matrixClass] at h ⊢
  rw [map_inv, map_inv, matrixClass_inv, inv_div_inv, ← inv_div]; exact (h i).inv

theorem congr (h : C.Im δ X z) (e : z = w) : C.Im δ X w := e ▸ h

theorem copy (h : C.Im δ (fun β => matrixClass (a β)) z) (σ : ℝ → _) : C.Im δ (fun β => matrixClass (Auto.copy (σ β) (a β))) z := by simpa only [matrixClass_copy]

protected theorem pow (h : C.Im δ (fun β => matrixClass (a β)) z) : ∀ j : ℕ, C.Im δ (fun β => matrixClass (a β ^ j)) (z ^ j)
  | 0 => by simpa using .one
  | j + 1 => by simpa only [pow_succ] using (h.pow j).comp h

theorem eventually_tilt (h : C.Im δ X z) {ε : ℝ} (p : 0 < ε) : ∀ᶠ β in 𝓝[>] 0, ∀ i, ∀ Λ ≥ 0, |tiltHt Λ (C.emb i (X β).graph) - (C.scal δ i z).tilt Λ| ≤ ε :=
  (h ε p).mono fun β h i Λ l => by
    have key {X Y : InvertibleMatrixClass (C.M i)} (h : (X / Y).Size ε 0) : X.tilt Λ - Y.tilt Λ ≤ ε := by
      obtain ⟨s, δ, y, e⟩ := Y.exists_tilt l
      linarith [div_one X ▸ (h.trans (Z := 1) (by rwa [div_one])).tilt_le l]
    rw [← InvertibleMatrixClass.tilt_emb]; exact abs_sub_le_iff.2 ⟨key (h i), key (by simpa using (h i).inv)⟩

end Im
end Grand.FarCycle.Base
