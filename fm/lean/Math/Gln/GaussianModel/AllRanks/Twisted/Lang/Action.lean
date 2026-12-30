import Gln.GaussianModel.AllRanks.MirrorAutomorphism.LangFrameKernel
import Gln.GaussianModel.AllRanks.Twisted.Lang.DivisorEquation

namespace Grand.Twisted
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms.Planes Filter Topology Polynomial Matrix Mirror Lin.Sub Function
open GaussianFoundations.Motives (Qbar)
noncomputable section
set_option linter.unusedSectionVars false

variable {τ : Scale} {L : Lin} [World L] {W : AllFields τ L} {p : Nat.Primes} {Q Q' : Width (deepScale τ p)} [Q.Linear] [Q'.Linear] {𝕜 : Residue W p}
  {γ ψ : ZMod p → ℝ} {t u θ : ℝ} {ω : deepScale τ p → ℤ[X]} {n : deepScale τ p → ℕ}

abbrev Digits (i : deepScale τ p) := ZMod (p ^ depth i)

theorem digits_killed (i : deepScale τ p) : ((p : ℕ) : Digits i) ^ depth i = 0 := mod_cast ZMod.natCast_self (p ^ depth i)

def reduce (i : deepScale τ p) : ℤ[X] →+* (Digits i)[X] := mapRingHom (Int.castRingHom _)

theorem exists_reduce (i : deepScale τ p) (f) : ∃ g, reduce i g = f ∧ g.natDegree = f.natDegree :=
  exists_natDegree_eq_of_mem_lifts (map_surjective _ ZMod.intCast_surjective f)

variable (Q) in
abbrev Square := ∀ i, Matrix (ZMod p × Fin (Q i)) (ZMod p × Fin (Q i)) (Digits i)[X]

variable {a b : Square Q}

def Square.lift (a : Square Q) (i) : Matrix (ZMod p × Fin (Q i)) (ZMod p × Fin (Q i)) ℤ[X] := (a i).map fun f => (exists_reduce i f).choose

@[simp] theorem reduce_lift (i u v) : reduce i (a.lift i u v) = a i u v := (exists_reduce ..).choose_spec.1
@[simp] theorem natDegree_lift (i u v) : (a.lift i u v).natDegree = (a i u v).natDegree := (exists_reduce ..).choose_spec.2

variable (Q') in
def Square.Low (a : Square Q) (t : ℝ) : Prop := ∀ᶠ i in (deepScale τ p).𝒰, ∀ u v, (a i u v).natDegree ≤ Q'.len t i

variable (Q') in
def modulus (i : deepScale τ p) : ℤ[X] := (X ^ (p : ℕ) - X) * X ^ (Q' i - p) + 1

theorem modulus_spec (i) : (modulus Q' i).Monic ∧ (modulus Q' i).natDegree = p + (Q' i - p) := by
  have := p.2.one_lt
  have h := (((isMonicOfDegree_X_pow ℤ p).sub (q := X) (by simpa)).mul (isMonicOfDegree_X_pow ℤ (Q' i - p))).add_right (q := 1) (by simp; omega)
  exact ⟨h.2, h.1⟩

variable (𝕜 Q' Q) in
structure Board extends Product 𝕜.ordinary Q' Q where
  pos : 0 < Q.scale
  pos' : 0 < Q'.scale
  new : Set Site
  E : 𝕜.k.Sub Unit
  Ψ : 𝕜.k.Map Unit (ZMod p)
  fresh : Disjoint (line.sites ∪ fibre.sites) new
  on_E : On new E
  on_Ψ : On new Ψ.graph
  injective : Injective Ψ
  range_eq : Ψ.range = E.pow _

theorem part_diagonal {I : Type} [Fintype I] [DecidableEq I] (S : Finset I) (x y : I) :
    (∑ u, ∑ v, if x = u ∧ y = v then (diagonal fun u => if u ∈ S then (1 : ℤ) else 0).map (↑) u v else (0 : Qbar)) =
      ∑ u : S, ∑ v : S, if x = u ∧ y = v then (1 : Matrix S S Qbar) u v else 0 := by
  conv_rhs => enter [2, w]; rw [Fintype.sum_eq_single w fun _ n => by simp [one_apply_ne n.symm]]
  simp [diagonal_apply, ite_and, Finset.sum_attach _ fun w => if x = w then if y = w then (1 : Qbar) else 0 else 0]; grind

namespace Board
variable (P : Board Q Q' 𝕜) {X : 𝕜.k.Sub Unit} {φ : 𝕜.k.Map (ZMod p) (ZMod p)} {x : Unit → 𝕜.k.M}

theorem mem_iff (o : On P.sites X) : P.Ψ x ∈ X.pow _ ↔ x ∈ X := have i := (On.indep o P.on_Ψ P.fresh).symm
  ⟨fun h => mem_pow.1 (mem_pow_of_apply i P.injective h) (), fun h => apply_mem_pow i (mem_pow.2 fun _ => h)⟩

theorem exists_pack {S} (o : On S φ.graph) (l : S ⊆ P.sites) : ∃ φ' : 𝕜.k.Map Unit Unit, On (S ∪ P.new) φ'.graph ∧ ∀ x, P.Ψ (φ' x) = φ (P.Ψ x) := by
  choose f _ e using fun x => Lin.Map.mem_image.1 (P.range_eq.ge (apply_mem_pow (On.indep (On.mono o l) P.on_E P.fresh) (P.range_eq.le (show P.Ψ x ∈ _ by simp))))
  have r x y : (P.Ψ.graph.relSymm.relComp (φ.comp P.Ψ).graph).Rel x y ↔ f x = y := by simp [← e, P.injective.eq_iff, eq_comm]
  refine ⟨⟨f, _, r⟩, ?_, e⟩
  rw [rel_ext fun x y => (Lin.Map.rel_graph (f := ⟨f, _, r⟩)).trans (r x y).symm]
  exact Class.relComp _ (Class.relSymm _ (On.inr P.on_Ψ)) (Class.HasMap.comp (On.inl o) (On.inr P.on_Ψ))

include P in
theorem natDegree_modulus : ∀ᶠ i in (deepScale τ p).𝒰, (modulus Q' i).natDegree = Q' i :=
  (Q'.le_len (Q'.ratio_const p) one_pos).mono fun i h => (modulus_spec i).2.trans (Nat.add_sub_cancel' (by simpa [Width.len] using h))

include P in
theorem fits : Fits Q' (modulus Q') := ⟨fun i => (modulus_spec i).1, P.natDegree_modulus.mono fun _ => le_of_eq⟩

def act (ω : deepScale τ p → ℤ[X]) (a : Square Q) : 𝕜.k.Map (ZMod p) (ZMod p) := P.cell (.whole _ Q) (.whole _ Q) ω a.lift

theorem cell_congr {ι ι' κ κ'} [∀ i, Fintype (ι i)] [∀ i, Fintype (ι' i)] [Fintype κ] [Fintype κ'] {A : Space Q ι κ} {B : Space Q ι' κ'} (m : ∀ i, (ω i).Monic)
    {a b : ∀ i, Matrix (ι' i) (ι i) ℤ[X]} (h : ∀ᶠ i in (deepScale τ p).𝒰, ∀ u v, reduce i (ω i) ∣ reduce i (a i u v) - reduce i (b i u v)) :
    P.cell A B ω a = P.cell A B ω b := P.toProduct.cell_congr _ _ (killed 𝕜) m <| h.mono fun i h u v => by
  obtain ⟨f, e⟩ := h u v
  obtain ⟨f, rfl, -⟩ := exists_reduce i f
  obtain ⟨g, k⟩ := (C_dvd_iff_dvd_coeff ((p ^ depth i : ℕ) : ℤ) (a i u v - b i u v - ω i * f)).2 fun j =>
    (ZMod.intCast_zmod_eq_zero_iff_dvd ..).1 (by
      rw [← eq_intCast (Int.castRingHom (Digits i)), ← coeff_map, ← coe_mapRingHom, ← reduce, map_sub, map_sub, e, map_mul, sub_self, coeff_zero])
  exact Ideal.mem_span_pair.2 ⟨g, f, by rw [Nat.cast_pow] at k; linear_combination -k⟩

theorem act_act (f : Fits Q' ω) (x) : P.act ω a (P.act ω b x) = P.act ω (a * b) x :=
  (P.cell_cell _ _ _ f ..).trans congr($(P.cell_congr f.monic (by simp [mul_apply])) x)

theorem act_int (b : ∀ i, Matrix _ _ ℤ) (e : ∀ i u v, a i u v = b i u v) :
    P.act (modulus Q') a = P.fibre.op (.whole _ Q) (.whole _ Q) fun i => (b i).map (↑) := by
  ext x l
  rw [act, P.cell_congr P.fits.monic (b := fun i => (b i).map C) (by simp [e]), P.cell_const _ _ P.fits.monic, rem_eq_act _ P.fits.monic,
    P.line.act_congr (entries_int _) (b := fun _ => 1), P.line.act_one]
  · rfl
  filter_upwards [P.natDegree_modulus] with i h
  ext u v
  rw [map_apply, remMatrix, of_apply, (modByMonic_eq_self_iff (P.fits.monic i)).2 (degree_lt_degree (by simp [h]))]
  simp [one_apply, Fin.val_inj]

theorem act_one : P.act (modulus Q') 1 = 1 := Lin.Map.ext fun x => by
  rw [P.act_int (fun _ => 1) (by simp [one_apply])]
  simpa using (P.fibre.mem_sub (.whole (ZMod p) Q) (x := x)).1 (by simp)

theorem exists_op : ∃ f : Square Q →+* 𝕜.k.Map Unit Unit, ∀ a, On (P.sites ∪ P.new) (f a).graph ∧ ∀ x, P.Ψ (f a x) = P.act (modulus Q') a (P.Ψ x) := by
  choose f o e using fun a => P.exists_pack (φ := P.act (modulus Q') a) (P.on_cell ..) le_rfl
  refine ⟨.mk' ⟨⟨f, ?_⟩, fun a b => ?_⟩ fun a b => ?_, fun a => ⟨o a, e a⟩⟩ <;> refine Lin.Map.ext fun x => P.injective ?_
  · simp [e, P.act_one]
  · simp [e, P.act_act P.fits]
  have : P.act (modulus Q') (a + b) = P.act _ a + P.act _ b := (P.cell_congr P.fits.monic (by simp)).trans (P.cell_add ..)
  simp [e, this]

def op : Square Q →+* 𝕜.k.Map Unit Unit := P.exists_op.choose

theorem on_op (a) : On (P.sites ∪ P.new) (P.op a).graph := (P.exists_op.choose_spec a).1
theorem pack_op (a x) : P.Ψ (P.op a x) = P.act (modulus Q') a (P.Ψ x) := (P.exists_op.choose_spec a).2 x

theorem op_mod (h : ∀ᶠ i in (deepScale τ p).𝒰, ∀ u v, reduce i (modulus Q' i) ∣ a i u v - b i u v) : P.op a = P.op b :=
  Lin.Map.ext fun x => P.injective (by rw [pack_op, pack_op, act, act, P.cell_congr P.fits.monic (b := b.lift) (by simpa using h)])

theorem op_congr (h : ∀ᶠ i in (deepScale τ p).𝒰, a i = b i) : P.op a = P.op b := P.op_mod (h.mono (by simp +contextual))

theorem on_fibre_op (b : ∀ i, Matrix _ _ ℤ) : On P.fibre.sites (P.fibre.op (.whole (ZMod p) Q) (.whole (ZMod p) Q) fun i => (b i).map (↑)).graph :=
  P.fibre.hasMap_op _ _ fun _ _ => P.fibre.on_act ((entries_int _).part ..)

theorem on_const (h : ∀ i u v, (a i u v).natDegree ≤ 0) : On (P.fibre.sites ∪ P.new) (P.op a).graph := by
  have e := P.act_int (a := a) (fun i => (a.lift i).map (coeff · 0)) fun i u v => by
    simpa using congr(reduce i $(eq_C_of_natDegree_le_zero ((natDegree_lift ..).trans_le (h i u v))))
  obtain ⟨φ, o, f⟩ := P.exists_pack (e ▸ P.on_fibre_op _ : On _ (P.act (modulus Q') a).graph) Set.subset_union_right
  rwa [Lin.Map.ext fun x => P.injective ((P.pack_op a x).trans (f x).symm)]

theorem ratio_diagonal (S : ∀ i, Finset (ZMod p × Fin (Q i))) :
    Q.Ratio (fun i => (S i).card) (p * rk (P.op fun i => diagonal fun u => if u ∈ S i then 1 else 0).range) := by
  let A := (Space.whole (ZMod p) Q).comap (fun i => Subtype.val (p := (· ∈ S i))) (.of_forall fun _ => Subtype.val_injective)
  have e : (P.act (modulus Q') fun i => diagonal fun u => if u ∈ S i then 1 else 0) = P.fibre.op A A fun _ => 1 := by
    rw [P.act_int (fun i => diagonal fun u => if u ∈ S i then 1 else 0) (by simp [diagonal_apply]), Acts.op_eq, Acts.op_eq]
    congr! 6 with k l
    ext i u v
    simp only [Space.part, of_apply]
    convert part_diagonal (S i) (k, u) (l, v) <;> rfl
  have o : On P.fibre.sites (P.fibre.op A A fun _ => 1).graph := P.fibre.hasMap_op _ _ fun _ _ => P.fibre.on_act (Entries.one.part ..)
  have r := P.Ψ.rk_image_eq ⊤ P.injective
  rw [← Lin.Map.range, P.range_eq] at r
  rw [← P.Ψ.rk_image_eq _ P.injective, ← Lin.Map.image_comp, show P.Ψ.comp _ = (P.act _ _).comp P.Ψ from Lin.Map.ext (P.pack_op _), Lin.Map.image_comp, ← Lin.Map.range,
    P.range_eq, e, image_pow (On.indep (On.inr o) P.on_E P.fresh), rk_inf_pow (On.indep (On.inr (Class.HasMap.image o (Class.top _))) P.on_E P.fresh), ← Lin.Map.range,
    ← P.fibre.sub_eq A]
  simp at r
  simpa [mul_left_comm ((p : ℕ) : ℝ), r] using P.fibre.ratio_sub A

theorem cut_eq (r : Q'.Ratio n u) (m : x ∈ P.line.polys Unit u) : P.cell (.whole _ Q) (.whole _ Q) (fun i => Polynomial.X ^ n i) (fun _ => 1) (P.Ψ x) = P.Ψ x :=
  funext fun l => by
    rw [P.cell_one fun _ => monic_X_pow _]
    simp only [Polynomial.map_pow, map_X, P.line.rem_of_mem (.X_pow r) (mem_pow.1 ((P.mem_iff (On.inl P.line.on_polys_unit)).2 m) l)]

theorem rem_act (f : Fits Q' ω) (y l) : P.line.rem Unit (fun i => (ω i).map (Int.castRingHom _)) (fun _ => P.act ω a y l) = fun _ => P.act ω a y l := funext fun _ => by
  simpa only [act, P.cell_cell _ _ _ f, Matrix.one_mul] using (P.cell_one f.monic (P.act ω a y) l).symm

theorem act_eq (h : a.Low Q' t) (z : 0 ≤ t) (l : u + t ≤ 1) (m : x ∈ P.line.polys Unit u) (f : Fits Q' ω) :
    P.act ω a (P.Ψ x) = P.cell (.whole _ Q) (.whole _ Q) ω (fun _ => 1) (P.Ψ (P.op a x)) ∧ P.op a x ∈ P.line.polys Unit (u + t) := by
  obtain c | c := le_total u 0
  · simp [show x = 0 by simpa using P.line.polys_mono c m]
  have le {u} (l : u ≤ 1) i : Q'.len u i ≤ Q' i := (Q'.len_mono l i).trans (by simp [Width.len])
  have cut {ω} : P.act ω a (P.Ψ x) = P.big (.whole _ Q) (.whole _ Q)
      (fun i v w => modByMonicHom (ω i) ∘ₗ .mulLeft ℤ (a.lift i v w) ∘ₗ modByMonicHom (Polynomial.X ^ Q'.len u i)) (P.Ψ x) := by
    conv_lhs => rw [← P.cut_eq (Q'.ratio_len c) m]
    unfold act Product.cell
    refine (P.big_big _ _ _ (.of_forall fun i _ _ _ => by exact (degree_modByMonic_lt _ (monic_X_pow _)).trans_le (by simpa using le (by linarith) i)) _).trans
      ?_
    exact P.big_ext _ _ (fun i v w f => by rw [LinearMap.sum_apply, Fintype.sum_eq_single w fun _ n => by simp [one_apply_ne n]]; simp) _
  have low : ∀ᶠ i in (deepScale τ p).𝒰, ∀ ω : ℤ[X], ω.Monic → Q'.len (u + t) i ≤ ω.natDegree → ∀ v w f,
      a.lift i v w * (f %ₘ Polynomial.X ^ Q'.len u i) %ₘ ω = a.lift i v w * (f %ₘ Polynomial.X ^ Q'.len u i) := h.mono fun i h ω m l v w f => by
    obtain e | e := eq_or_ne (f %ₘ Polynomial.X ^ Q'.len u i) 0
    · simp [e]
    have := natDegree_lt_natDegree e (degree_modByMonic_lt _ (monic_X_pow _))
    rw [natDegree_X_pow] at this
    exact (modByMonic_eq_self_iff m).2 (degree_lt_degree (natDegree_mul_le.trans_lt (by rw [natDegree_lift]; linarith [h v w, Q'.len_add_le c z i])))
  have e : P.Ψ (P.op a x) = P.act (fun i => Polynomial.X ^ Q'.len (u + t) i) a (P.Ψ x) := by
    rw [pack_op, cut, cut]
    refine congr($(P.big_congr _ _ (killed 𝕜) ?_) _)
    filter_upwards [low, P.natDegree_modulus] with i h d
    simp [h _ (P.fits.monic i) (d ▸ le l i), h _ (monic_X_pow _) (natDegree_X_pow _).ge]
  refine ⟨?_, (P.mem_iff (On.inl P.line.on_polys_unit)).1 (mem_pow.2 fun k => ?_)⟩
  · rw [pack_op, cut, cut, Product.cell, P.big_big _ _ _ (P.fits.degree_lt.mono fun _ h _ _ _ => h _)]
    refine congr($(P.big_congr _ _ (killed 𝕜) ?_) _)
    filter_upwards [low, P.natDegree_modulus] with i h d v w j _
    rw [LinearMap.sum_apply, Fintype.sum_eq_single v fun _ n => by simp [one_apply_ne n.symm]]
    simp [h _ (P.fits.monic i) (d ▸ le l i)]
  rw [e, ← P.rem_act ⟨fun _ => monic_X_pow _, .of_forall (by simpa using le l)⟩]
  simpa only [Polynomial.map_pow, map_X] using P.line.rem_mem_polys (.X_pow (Q'.ratio_len (add_nonneg c z))) _

theorem mem_residueOrderPolys (x) : x ∈ P.line.residueOrderPolys 1 γ ↔ P.cell (.whole _ Q) (.whole (ZMod p) Q) (equation Q' γ) (fun _ => 1) (P.Ψ x) = 0 := by
  rw [← P.mem_iff (On.inl P.line.on_residueOrderPolys)]
  simp [funext_iff, P.cell_one monic_equation, Ordinary.Frame.mem_residueOrderPolys_one, Unique.forall_iff]

theorem op_mem_residueOrderPolys (h : a.Low Q' t) (z : 0 ≤ t) (l : u + t ≤ 1) (g : 0 ≤ γ) (m : x ∈ P.line.residueOrderPolys u γ) : P.op a x ∈ P.line.residueOrderPolys (u + t) γ := by
  obtain c | c := le_total 1 (∑ c, γ c)
  · rw [rk_eq_zero.1 ((P.line.rk_residueOrderPolys g).trans (by simp [c])), Lin.Sub.mem_bot] at m; simp [m]
  have k := P.line.residueOrderPolys_mono (w := 1) (by linarith) le_rfl m
  obtain ⟨e, d⟩ := P.act_eq h z l ((Acts.mem_multiples_iff _).1 m).1 (Mirror.fits g c)
  refine (Acts.mem_multiples_iff _).2 ⟨d, ((Acts.mem_multiples_iff _).1 ((P.mem_residueOrderPolys _).2 ?_)).2⟩
  simpa only [← e, act, P.cell_cell _ _ _ (Mirror.fits g c), Matrix.mul_one, map_zero] using congr(P.act (equation Q' γ) a $((P.mem_residueOrderPolys x).1 k))

theorem op_mem_of_dvd (h : a.Low Q' t) (z : 0 ≤ t) (m : x ∈ P.line.polys Unit (1 - t)) {S : ZMod p → _ → ℕ} (r : ∀ c, Q'.Ratio (S c) (γ c)) (lt : ∑ c, γ c < 1)
    (d : ∀ᶠ i in (deepScale τ p).𝒰, ∀ u v, scalar _ (depth i) (S · i) ∣ a i u v) : P.op a x ∈ P.line.residueOrderPolys 1 γ := by
  let ω i : ℤ[X] := ∏ c : ZMod p, (Polynomial.X - C (c.val : ℤ)) ^ (S c i - depth i)
  have s c : Q'.Ratio (fun i => S c i - depth i) (max (γ c) 0) := by
    refine (sub_zero (γ c) ▸ (Tendsto.sub (r c) (zero_div Q'.scale ▸ ratio_of_N P.pos' ratio_depth :)).max tendsto_const_nhds :).congr fun i => ?_
    obtain l | l := le_total (S c i) (depth i) <;> simp [l, ← sub_div, div_nonneg, div_nonpos_of_nonpos_of_nonneg]
  have f : Fits Q' ω := ⟨fun _ => monic_prod_of_monic _ _ fun _ _ => (monic_X_sub_C _).pow _, (Q'.le_len (n := fun i => ∑ c, S c i)
    (by simpa [Width.Ratio, Finset.sum_div] using tendsto_finsetSum .univ fun c _ => r c) lt).mono fun i l => (natDegree_prod_le ..).trans
      (le_trans (Finset.sum_le_sum fun _ _ => by rw [natDegree_pow, natDegree_X_sub_C]; simp) (l.trans (by simp [Width.len])))⟩
  have e := (P.act_eq h z (by simp) m f).1
  rw [act, P.cell_congr f.monic (b := fun _ => 0) (d.mono fun i d u v => ?_), 
    show P.cell _ _ ω (fun _ => 0) = 0 by simpa using P.cell_add (.whole (ZMod p) Q) (.whole (ZMod p) Q) ω (fun _ => 0) fun _ => 0] at e
  · rw [← P.mem_iff (On.inl P.line.on_residueOrderPolys), Ordinary.Frame.residueOrderPolys, ← P.line.multiples_eq_model (fun _ _ => .nat _) fun c _ => s c]
    refine mem_pow.2 fun l => (Acts.mem_multiples_iff _).2 ⟨(rk_eq_card.1 (by simp [rk_polys_unit])).ge trivial, funext fun _ => ?_⟩
    simpa [P.cell_one f.monic, ω, Polynomial.map_prod, -ZMod.natCast_val] using ((P.cell_one f.monic _ l).symm.trans congr($e l).symm)
  simp only [reduce_lift, Matrix.zero_apply, map_zero, sub_zero, ω, map_prod, map_pow]
  refine (Finset.prod_dvd_prod_of_dvd _ _ fun c _ => ?_).trans (d u v)
  obtain l | l := le_total (S c i) (depth i)
  · simp [l]
  obtain ⟨k, e⟩ : ((p : ℕ) : ℤ) ∣ teich (depth i) c - c.val := dvd_trans (by simpa using dvd_intCast_pow_sub (A := ℤ) p.2 c.val) dvd_lift_sub
  convert (Commute.all (reduce i (Polynomial.X - C (c.val : ℤ))) ((p : ℕ) * -k)).pow_dvd_add_pow_of_pow_eq_zero_right (m := S c i - depth i) (n := depth i) (p := S c i)
    (by omega) (by rw [mul_pow, killed_map (digits_killed i) C, zero_mul]) using 2
  simp [reduce, eq_add_of_sub_eq e, -ZMod.natCast_val]; ring

end Board
end
end Grand.Twisted
