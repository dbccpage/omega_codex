import Gln.GaussianModel.AllRanks.Heights.FarCycle.Field
import Gln.GaussianModel.AllRanks.Heights.FarCycle.Shear
import Gln.GaussianModel.AllRanks.Heights.NumberField

noncomputable section

namespace Grand.FarCycle
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass RankTwoForms.Planes Filter Topology Far Real
open GaussianFoundations.Motives (Qbar)

variable {τ : Scale} {L : Lin} [World L] {W : AllFields τ L} {𝕂 : Type} [Field 𝕂] {𝔢 : 𝕂 →+* Qbar} {ι : Type} {l ε : ℝ}

section
variable (W)

def kernAt (l : ℝ) (z : Qbar) (ε : ℝ) : L.Sub Unit := ((levels W).frame l).kernel Unit 1 z ε

theorem kernAt_int (l) (z : ℤ) (ε) : kernAt W l z ε = kern W l z ε := by simp [kern, kernAt]

theorem on_kernAt (l z ε) : On (levels W).sites (kernAt W l z ε) := (levels W).on_kernel

theorem kernAt_max (l z ε) : kernAt W l z (max ε 0) = kernAt W l z ε := by simp [kernAt, Acts.kernel, Acts.jet]

theorem rk_kernAt (l z) (p : 0 ≤ ε) : rk (kernAt W l z ε) = max (1 - ε) 0 := by
  rw [kernAt, Acts.kernel_eq_model _ (by simp), Acts.rk_model_eq _ (by simp)]; simp [p]

end

abbrev MvRationalFunctions (𝕂 : Type) [Field 𝕂] (ι : Type) := FractionRing (MvPolynomial ι 𝕂)

abbrev cst : 𝕂 →+* MvRationalFunctions 𝕂 ι := algebraMap _ _

def coord (j : ι) : MvRationalFunctions 𝕂 ι := algebraMap (MvPolynomial ι 𝕂) _ (.X j)

theorem coord_ne_zero (j : ι) : (coord j : MvRationalFunctions 𝕂 ι) ≠ 0 := by simp [coord]

@[elab_as_elim] theorem MvRationalFunctions.induction {P : MvRationalFunctions 𝕂 ι → Prop} (const : ∀ q, P (cst q)) (coord : ∀ j, P (coord j)) (add : ∀ a b, P a → P b → P (a + b))
    (mul : ∀ a b, P a → P b → P (a * b)) (inv : ∀ a, P a → P a⁻¹) (z) : P z := by
  have h (p : MvPolynomial ι 𝕂) : P (algebraMap _ _ p) := by
    induction p using MvPolynomial.induction_on with
    | C a => exact const a
    | add _ _ h k => simpa using add _ _ h k
    | mul_X _ j h => rw [map_mul]; exact mul _ _ h (coord j)
  obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (MvPolynomial ι 𝕂) z
  exact div_eq_mul_inv (G := MvRationalFunctions 𝕂 ι) .. ▸ mul _ _ (h a) (inv _ (h b))

variable [NumberField 𝕂] [Fintype ι] [DecidableEq ι]

namespace Base

section
variable (G : Base W 𝔢 ι) (a b : MvRationalFunctions 𝕂 ι) (i : ι)

theorem exists_ev : ∃ ev : MvRationalFunctions 𝕂 ι → ℕ → 𝕂, ∀ i, ∃ φ : MvRationalFunctions 𝕂 ι →+* Germ (G.𝒱 i : Filter ℕ) 𝕂,
    (∀ z, ev z = φ z) ∧ (∀ j, φ (coord j) = fun k => (G.pt k j : 𝕂)) ∧ ∀ q, φ (cst q) = fun _ : ℕ => q := by
  choose p q _ e using IsFractionRing.div_surjective (K := MvRationalFunctions 𝕂 ι) (MvPolynomial ι 𝕂)
  refine ⟨fun z k => (p z).eval (fun j => (G.pt k j : 𝕂)) / (q z).eval (fun j => (G.pt k j : 𝕂)), fun i => ?_⟩
  let f := (Germ.coeRingHom (G.𝒱 i : Filter ℕ)).comp (.pi fun k => MvPolynomial.eval fun j => (G.pt k j : 𝕂))
  have inj : Function.Injective f := (injective_iff_map_eq_zero f).2 fun P h => by_contra fun n =>
    have ⟨_, a, b⟩ := ((G.eventually_eval_ne i n).and (Germ.coe_eq.1 h)).exists
    a b
  refine ⟨IsFractionRing.lift inj, fun z => ?_, fun j => (IsFractionRing.lift_algebraMap ..).trans (Germ.coe_eq.2 (.of_forall (by simp))),
    fun c => (IsFractionRing.lift_algebraMap inj (.C c)).trans (Germ.coe_eq.2 (.of_forall (by simp)))⟩
  conv_rhs => rw [← e z, map_div₀, IsFractionRing.lift_algebraMap, IsFractionRing.lift_algebraMap]
  rfl

def ev : MvRationalFunctions 𝕂 ι → ℕ → 𝕂 := G.exists_ev.choose

theorem exists_hom : ∃ φ : MvRationalFunctions 𝕂 ι →+* Germ (G.𝒱 i : Filter ℕ) 𝕂,
    (∀ z, G.ev z = φ z) ∧ (∀ j, φ (coord j) = fun k => (G.pt k j : 𝕂)) ∧ ∀ q, φ (cst q) = fun _ : ℕ => q := G.exists_ev.choose_spec i

theorem ev_add : ∀ᶠ k in G.𝒱 i, G.ev (a + b) k = G.ev a k + G.ev b k := have ⟨φ, e, _⟩ := G.exists_hom i; Germ.coe_eq.1 (by rw [e, map_add, ← e, ← e]; rfl)

theorem ev_mul : ∀ᶠ k in G.𝒱 i, G.ev (a * b) k = G.ev a k * G.ev b k := have ⟨φ, e, _⟩ := G.exists_hom i; Germ.coe_eq.1 (by rw [e, map_mul, ← e, ← e]; rfl)

theorem ev_inv : ∀ᶠ k in G.𝒱 i, G.ev a⁻¹ k = (G.ev a k)⁻¹ := have ⟨φ, e, _⟩ := G.exists_hom i; Germ.coe_eq.1 (by rw [e, map_inv₀, ← e]; rfl)

theorem ev_coord (j) : ∀ᶠ k in G.𝒱 i, G.ev (coord j) k = G.pt k j := have ⟨_, e, c, _⟩ := G.exists_hom i; Germ.coe_eq.1 ((e _).trans (c j))

theorem ev_cst (q : 𝕂) : ∀ᶠ k in G.𝒱 i, G.ev (cst q) k = q := have ⟨_, e, _, c⟩ := G.exists_hom i; Germ.coe_eq.1 ((e _).trans (c q))

variable {a} in
theorem ev_ne (z : a ≠ 0) : ∀ᶠ k in G.𝒱 i, G.ev a k ≠ 0 := have ⟨φ, e, _⟩ := G.exists_hom i
  Ultrafilter.eventually_not.2 fun h => z ((map_eq_zero φ).1 ((e a).symm.trans (Germ.coe_eq.2 h)))

theorem exists_degree : ∃ c, ∀ i, ∀ᶠ k in G.𝒱 i, hgt (G.ev a k) ≤ c * G.unit k := by
  induction a using MvRationalFunctions.induction with
  | const q => exact ⟨1, fun i => by filter_upwards [G.ev_cst i q, (G.tendsto_unit i).eventually_ge_atTop (hgt q)]; simp +contextual⟩
  | coord j =>
    refine ⟨2, fun i => ?_⟩
    filter_upwards [G.ev_coord i j, (G.tendsto_log i j).eventually_le_const (u := 2) (by rw [Pi.single_apply]; split <;> simp)] with k e m
    exact e ▸ (height_int_le _).trans ((div_le_iff₀ (G.unit_pos k)).1 m)
  | add a b h k =>
    refine ⟨h.choose + k.choose + 1, fun i => ?_⟩
    filter_upwards [G.ev_add a b i, h.choose_spec i, k.choose_spec i, (G.tendsto_unit i).eventually_ge_atTop (log 2)] with k e l m two
    grw [e, height_add_le₃]; linarith
  | mul a b h k =>
    refine ⟨h.choose + k.choose, fun i => ?_⟩
    filter_upwards [G.ev_mul a b i, h.choose_spec i, k.choose_spec i] with k e l m
    grw [e, height_mul_le₂]; linarith
  | inv a h => exact h.imp fun c h i => by filter_upwards [G.ev_inv a i, h i] with k e l; rwa [e, height_inv₂]

theorem exists_taylor : ∃ c, ∀ i, ∀ᶠ k in G.𝒱 i, ∀ y, hgt y = hgt (G.ev a k) → ddeg (taylorSize W (𝔢 y)) ≤ c * G.unit k := by
  obtain ⟨c, h⟩ := G.exists_degree a
  refine ⟨(Module.finrank ℚ 𝕂 + 1) * c + 1, fun i => ?_⟩
  filter_upwards [h i, (G.tendsto_unit i).eventually_ge_atTop (log 2)] with k l two y e
  grw [ddeg_taylorSize_le_finrank_mul_height, e, l]; linarith

end

variable (C : Base W 𝔢 ι) {a b : MvRationalFunctions 𝕂 ι}

def Good (z : MvRationalFunctions 𝕂 ι) : Prop := ∀ l > 0, ∀ ε ≥ 0, C.IsFun fun k => kernAt W l (𝔢 (C.ev z k)) ε

theorem good_cst (q : 𝕂) : C.Good (cst q) := fun l _ ε _ => ⟨_, (Rep.const (kernAt W l (𝔢 q) ε)).congr fun i => (C.ev_cst i q).mono fun _ e => by rw [e]⟩

variable {C}

theorem Good.inv (h : C.Good a) : C.Good a⁻¹ := fun l p ε z => by
  obtain rfl | n := eq_or_ne a 0
  · simpa using h l p ε z
  obtain ⟨Y, y⟩ := h l p ε z
  refine ⟨_, (y.relImage (((levels W).frame l).moebius Unit 1 !![0, 1; 1, 0]).graph).congr fun i => ?_⟩
  filter_upwards [C.ev_inv a i, C.ev_ne i n] with k e n
  apply Acts.image_moebius_kernel (h := !![0, 1; 1, 0]) <;> simp [e, n, z, Matrix.one_fin_two]

variable [Nonempty ι]

theorem Good.add (h : C.Good a) (h' : C.Good b) (q : 𝕂) : C.Good (a + cst q * b) := fun l p ε z => by
  obtain ⟨Y, y⟩ : C.IsFun fun k => kernAt W l (𝔢 (C.ev a k) + 𝔢 q * 𝔢 (C.ev b k)) ε := .of_factor (levels W).finite.countable (fun _ => on_kernAt ..) fun δ pos => by
    obtain ⟨g, d⟩ := Site.exists_disjoint (levels W).finite.countable (levels W).finite.countable
    have p' : 0 < l + δ * l := by positivity
    have s := (levels W).scale_width p
    have s' := (levels W).scale_width p'
    let F' := ((levels W).frame (l + δ * l)).move g
    obtain ⟨S, m⟩ := exists_shear (F := ((levels W).frame l).ordinary) (F' := F'.ordinary) (ψ := ε * l) (β := δ * l / 2)
      ⟨by simpa [F', (levels W).sites_frame] using d⟩ (by rwa [s]) (by positivity) (by positivity) (by rw [s, s']; linarith [mul_pos pos p]) (𝔢 q)
    simp only [s, s', Frame.ordinary_toActs, mul_div_cancel_right₀ _ p.ne'] at m
    obtain ⟨A, x⟩ := h l p ((ε * l + δ * l / 2) / l) (by positivity)
    obtain ⟨B, y⟩ := h' _ p' (δ * l / 2 / (l + δ * l)) (by positivity)
    have o : On (levels W).sitesᶜ (F'.polys Unit (δ * l / 2 / (l + δ * l))) := On.compl F'.on_polys (by simpa [F', (levels W).sites_frame] using d)
    refine ⟨_, _, ⟨_, (Rep.const (F'.polys Unit (δ * l / 2 / (l + δ * l)))).inf ((x.sup (y.perm g)).relPreimage S.graph)⟩, o,
      by rw [F'.rk_polys_eq_min (by positivity)]; simp; positivity, fun k => ?_⟩
    obtain ⟨lo, hi⟩ := m (𝔢 (C.ev a k)) (𝔢 (C.ev b k))
    rw [show F'.kernel Unit 1 _ _ = _ from Acts.map_kernel _ (perm g).toHom] at lo hi
    refine ⟨le_inf hi inf_le_left, (excess_of_ge₂ (le_inf hi inf_le_left)).trans_le ((sub_le_sub_left (rk_mono lo) _).trans ?_)⟩
    rw [← kernAt, ← kernAt, (On.indep_compl (on_kernAt ..) o).rk_inf, (On.indep_compl (on_kernAt ..) o).rk_inf, ← sub_mul, rk_kernAt _ _ _ z,
      rk_kernAt _ _ _ (by positivity), show (ε * l + δ * l / 2 + δ * l / 2) / l = ε + δ by field]
    exact mul_le_mul_of_nonneg_right ((max_sub_max_le_max ..).trans (by simp [pos.le])) (rk_nonneg _)
  exact ⟨Y, y.congr fun i => by filter_upwards [C.ev_add a (cst q * b) i, C.ev_mul (cst q) b i, C.ev_cst i q]; simp +contextual⟩

variable (C) (z : MvRationalFunctions 𝕂 ι)

theorem good : C.Good z := by
  have sq {a} (h : C.Good a) : C.Good (a ^ 2) := by
    obtain rfl | n := eq_or_ne a 0
    · simpa using h
    obtain rfl | n' := eq_or_ne 1 a
    · simpa using h
    convert h.add (h.inv.add ((C.good_cst 1).add h (-1)).inv 1).inv (-1)
    simp [← sub_eq_add_neg, inv_add_inv n (sub_ne_zero.2 n')]; ring
  induction z using MvRationalFunctions.induction with
  | const q => exact C.good_cst q
  | coord j => exact fun l p ε _ => ⟨_, Rep.congr (C.to_gen (j, ⟨l, p⟩, ε)) fun i => (C.ev_coord i j).mono fun _ e => by rw [e, map_intCast, kernAt_int]⟩
  | add a b h k => simpa using h.add k 1
  | mul a b h k =>
    convert ((C.good_cst 0).add (sq (h.add k 1)) (1 / 4)).add (sq (h.add k (-1))) (-1 / 4)
    simp only [map_div₀, map_neg, _root_.map_one, map_zero, map_ofNat]; ring
  | inv a h => exact h.inv

def kernel (l ε : ℝ) : C.Φ.Sub Unit := Classical.epsilon (C.Rep fun k => kernAt W l (𝔢 (C.ev z k)) ε)

theorem rep_kernel (p : 0 < l) (ε) : C.Rep (fun k => kernAt W l (𝔢 (C.ev z k)) ε) (C.kernel z l ε) :=
  Classical.epsilon_spec (by simpa only [kernAt_max] using! C.good z l p _ (le_max_right ε 0))

theorem rep_kernel_coord (j) (p : 0 < l) (ε) : C.Rep (fun k => kern W l (C.pt k j) ε) (C.kernel (coord j) l ε) :=
  (C.rep_kernel _ p ε).congr fun i => (C.ev_coord i j).mono fun _ e => by rw [e, map_intCast, kernAt_int]

theorem gen_eq (g) : C.gen g = C.kernel (coord g.1) g.2.1 g.2.2 := Rep.unique (C.to_gen g) (C.rep_kernel_coord _ g.2.1.2 _)

theorem rk_kernel (p : 0 < l) (e : 0 ≤ ε) : rk (C.kernel z l ε) = max (1 - ε) 0 := by
  simpa [rk_kernAt _ _ _ e, eq_comm] using (C.rep_kernel z p ε (Classical.arbitrary _)).tendsto_rk

theorem on_kernel (p : 0 < l) (ε) : On (levels W).sites (C.kernel z l ε) := by
  have i : ι := Classical.arbitrary _
  rw [← (C.emb i).on_iff, ← (C.limit i).toUProd.on_iff, (C.limit i).to_iff.1 (C.rep_kernel z p ε i)]
  exact on_ultralimit (.of_forall fun _ => on_kernAt ..)

theorem exists_size_kernel : ∃ c, ∀ l > 0, ∀ ε ≥ 0, ∀ i, HasSize (C.emb i (C.kernel z l ε)) (ε * l * c) 0 :=
  (C.exists_taylor z).imp fun c h l p ε e i => ModelUltralimit.hasSize_of_eventually (C.rep_kernel z p ε i) <| (h i).mono fun k h =>
    .of_height_le₂ (Frame.bdl_frame_kernel _) ((Frame.ht_kernel_le _ zero_le_one e).trans (by grw [(levels W).scale_width p, h _ rfl]; linarith))

theorem hasSize_kernel (i j) (p : 0 < l) (e : 0 ≤ ε) : HasSize (C.emb i (C.kernel (coord j) l ε)) (ε * l * Pi.single (M := fun _ => ℝ) j 1 i) 0 :=
  hasSize_zero.2 <| (C.rep_kernel_coord j p ε i).ht_le_of_tendsto
    (.of_forall fun k => (hasSize_zero.1 (hasSize_kern W p _ e)).imp_right fun h => div_le_div_of_nonneg_right h (C.unit_pos k).le)
    (by simpa [logHeight_int, mul_div_assoc, add_div] using ((C.tendsto_log i j).add ((C.tendsto_unit i).const_div_atTop (log 2))).const_mul (ε * l))

end Base

end Grand.FarCycle
