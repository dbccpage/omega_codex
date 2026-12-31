import Gln.GaussianModel.Arakelov.Transfer.AffineChartDigits
import Gln.GaussianModel.Arakelov.Transfer.CellsAsLatticeLimits

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Arakelov.Transfer
open GaussianVarieties
open MvPolynomial hiding funext funext_iff
open Fintype (card)
variable {k σ ν Φ : Type} [Field k] [Fintype σ] [DecidableEq σ] [Fintype ν] {S : Blocks}

def copy : Germ k σ ν →ₐ[k] Germ k σ (Φ × ν) := MvPowerSeries.mapAlgHom (AlgHom.pi fun p => Pi.evalAlgHom k _ p.2)

variable (Φ) in
def Fibre.simple (𝔣 : Fibre k σ ν) (moving : Bool) : Submonoid (Germ k σ (Φ × ν)) := .closure
  {z | if moving then ∃ e, IsIdempotentElem e ∧ ∃ u ∈ 𝔣.regular, IsUnit u ∧ z = copy (.C e * u) else ∃ a : Φ → k, z = .C (a ·.1)}

variable (S) in
abbrev movingBlocks : Blocks := ⟨fun k : {k // S.moving k} => S.factor k, fun _ => true⟩

def lower (v : (movingBlocks S).Var) : S.Var := ⟨v.1.1, v.2⟩
def freeze (p : S.Var → Qbar) : S.Poly Qbar →ₐ[Qbar] (movingBlocks S).Poly Qbar := aeval fun v => if h : S.moving v.1 then X ⟨⟨v.1, h⟩, v.2⟩ else C (p v)

theorem freeze_monomial (p) (m : S.Var →₀ ℕ) :
    freeze p (monomial m 1) = (∏ v, p v ^ if S.moving v.1 then 0 else m v) • monomial (Finsupp.equivFunOnFinite.symm (m <| lower ·)) 1 := by
  simp only [freeze, monomial_eq, Finsupp.prod_pow, C_1, one_mul, smul_eq_C_mul, map_prod]
  simp only [Fintype.prod_sigma, ← Fintype.prod_subtype_mul_prod_subtype (S.moving · = true)]
  simp only [Subtype.prop (p := (S.moving · = true)), Subtype.prop (p := (¬S.moving · = true)), map_pow, aeval_X]
  simp only [dite_true, ite_true, Bool.false_eq_true, dite_false, ite_false, pow_zero, Finset.prod_const_one, one_mul]
  rw [mul_comm]; rfl

theorem freeze_forms (p) {g f} (h : f ∈ S.forms Qbar g) : freeze p f ∈ (movingBlocks S).forms Qbar (g ·) :=
  forms_le (Y := ((movingBlocks S).forms Qbar (g ·)).comap (freeze p).toLinearMap) (fun m h => by
    rw [Submodule.mem_comap, AlgHom.toLinearMap_apply, freeze_monomial]; exact Submodule.smul_mem _ _ (monomial_mem_forms _ (h ·))) h

variable (S) in
theorem exists_points (K : ℕ) : ∃ (Φ : Type) (_ : Fintype Φ) (p : Φ → S.Var → Qbar), (∀ q, (∀ v, p q v ≠ 0) ∧ ∀ k, ∀ f ∈ (S.factor k).eqs, aeval (p q ⟨k, ·⟩) f = 0) ∧
    ∀ g, (∀ k, ¬S.moving k → g k ≤ (K : ℤ)) → ∀ f ∈ S.forms Qbar g, (∀ q, freeze (p q) f ∈ (movingBlocks S).ideal Qbar) → f ∈ S.ideal Qbar := by
  let P := {p : S.Var → Qbar // (∀ v, p v ≠ 0) ∧ ∀ k, ∀ f ∈ (S.factor k).eqs, aeval (p ⟨k, ·⟩) f = 0}
  obtain ⟨Φ, p, -, span, ind⟩ := exists_linearIndependent' Qbar fun (p : P) (m : S.Var → Fin (K + 1)) => ∏ v, p.1 v ^ (m v).1
  have := @Fintype.ofFinite _ ind.finite
  refine ⟨Φ, this, _, (p · |>.2), fun g le f m z => ?_⟩
  let e := S.embedded Qbar
  refine e.reduce_eq_zero.1 ((prod_mem (t := .univ) fun j _ => Jets.mon_regular (X := S.var Qbar) j 1).1 _ (Jets.eq_zero_of_eval fun q => ?_))
  rw [map_mul, Jets.ofCoords_reduce, mul_eq_zero, or_iff_not_imp_left, map_prod, Finset.prod_eq_zero_iff]
  intro ne
  let x : P := ⟨fun v => (q v.1).1 v.2, fun v z => ne ⟨Pi.single v.1 v.2, by simp, (map_prod ..).trans (Finset.prod_eq_zero (Finset.mem_univ v.1)
    (by simpa using (congrFun (Jets.ofCoords_system (X := S.var Qbar) q v.1) v.2).trans z))⟩, fun k => (q k).2.2⟩
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 (span.ge (Submodule.subset_span ⟨x, rfl⟩))
  have : freeze x.1 f = (∑ q, c q • (freeze (p q).1).toLinearMap) f := forms_le (Y := (freeze x.1).toLinearMap.eqLocus _) (fun m h => by
    have := congrFun hc fun v => ⟨if S.moving v.1 then 0 else m v, by
      have : m v ≤ blockDegree₃ v.1 m := Finset.single_le_sum (f := (m ⟨v.1, ·⟩)) (by simp) (Finset.mem_univ v.2)
      have := h v.1; split_ifs with x; simp; have := le _ x; omega⟩
    simp only [Finset.sum_apply, Pi.smul_apply, Function.comp_apply, smul_eq_mul] at this
    simp only [LinearMap.mem_eqLocus, LinearMap.sum_apply, LinearMap.smul_apply, AlgHom.toLinearMap_apply, freeze_monomial, ← this, Finset.sum_smul, mul_smul]) m
  refine .trans congr($(show aeval x.1 = (aeval (x.1 <| lower ·)).comp (freeze x.1) from algHom_ext fun v => by by_cases h : S.moving v.1 <;> simp [freeze, h, lower]) f) ?_
  exact Blocks.ideal_le_ker (φ := aeval (x.1 <| lower ·)) (fun k => by simpa [lower] using x.2.2 k) (by simpa [this] using sum_mem fun q _ => Submodule.smul_of_tower_mem _ (c q) (z q))

variable (S) in
theorem exists_point (K : ℕ) : ∃ (Φ : Type) (_ : Fintype Φ) (p : Φ → S.Var → Qbar), ((∀ k, S.moving k) → card Φ = 1) ∧
    (∀ q, (∀ v, p q v ≠ 0) ∧ ∀ k, ¬S.moving k → ∀ f ∈ (S.factor k).eqs, aeval (p q ⟨k, ·⟩) f = 0) ∧
    ∀ g, (∀ k, ¬S.moving k → g k ≤ (K : ℤ)) → ∀ f ∈ S.forms Qbar g, (∀ q, freeze (p q) f ∈ (movingBlocks S).ideal Qbar) → f ∈ S.ideal Qbar := by
  obtain ⟨Φ, _, p, on, sep⟩ := exists_points S K
  by_cases h : ∀ k, S.moving k
  · exact ⟨Unit, inferInstance, 1, by simp, by simp [h], fun g l f m z => sep g l f m fun _ => by simpa only [freeze, h, dite_true] using z ()⟩
  · exact ⟨Φ, ‹_›, p, (absurd · h), fun q => (on q).imp_right fun h k _ => h k, sep⟩

variable (S σ) in
structure Expansion (K : ℕ) where
  {ν Φ : Type}
  [fintype : Fintype ν] [dec : DecidableEq ν] [fintype' : Fintype Φ] [dec' : DecidableEq Φ]
  fibre : Fibre Qbar σ ν
  map : S.Poly Qbar →ₐ[Qbar] Germ Qbar σ (Φ × ν)
  kills : S.ideal Qbar ≤ RingHom.ker map
  inj : ∃ C, ∀ g (n w : ℕ), (∀ k, g k ≤ if S.moving k then (n : ℤ) else K) → C * (n + 1) ≤ w → ∀ f ∈ S.forms Qbar g, jet w (map f) = 0 → f ∈ S.ideal Qbar
  one (k : S.ι) : S.moving k → map (X ⟨k, 0⟩) = 1
  coord (v) : map (X v) ∈ fibre.simple Φ (S.moving v.1) ∧ ∃ z ∈ fibre.simple Φ (S.moving v.1), map (X v) * z = 1
  c : Germ Qbar σ ν
  c_mem : c ∈ fibre.regular ∧ IsUnit c
  le : ∃ t, IsUnit t ∧ ∃ C, ∀ g (n : ℕ), (∀ k, g k ≤ if S.moving k then (n : ℤ) else 0) → ∀ f ∈ S.forms Qbar g, ∃ z ∈ fibre.cell fun _ => C * (n + 1), copy (c * z) = t * map f
  ge : ∃ (C : ℕ) (F : (S.ι → ℕ) × Fin (card ν) × (σ →₀ ℕ) → S.Poly Qbar), Digits (fun x => ∑ k, x.1 k + x.2.2.degree) F ∧ ∀ h j m,
    (∀ k, if S.moving k then C * (m.degree + 1) ≤ h k else h k = 0) → F (h, j, m) ∈ S.forms Qbar (h ·) ∧ map (F (h, j, m)) = copy (c * fibre.frame (Pi.single j (monomial m 1)))

attribute [instance] Expansion.fintype Expansion.dec Expansion.fintype' Expansion.dec'

def branch (v : ν) : Germ k σ ν →ₐ[k] MvPowerSeries σ k := MvPowerSeries.mapAlgHom (Pi.evalAlgHom k _ v)

@[simp] theorem coeff_branch (v : ν) (f : Germ k σ ν) (m) : (branch v f).coeff m = f.coeff m v := rfl
@[simp] theorem branch_C (v : ν) (a : ν → k) : branch (σ := σ) v (.C a) = .C (a v) := MvPowerSeries.map_C ..
@[simp] theorem branch_copy (p : Φ × ν) (f : Germ k σ ν) : branch p (copy f) = branch p.2 f := rfl
theorem branch_ext {f g : Germ k σ ν} (h : ∀ v, branch v f = branch v g) : f = g := MvPowerSeries.ext fun m => funext fun v => congr(($(h v)).coeff m)

namespace Affine
variable (𝔸 : Affine S)

instance : Algebra.FiniteType Qbar 𝔸.A := .of_surjective _ 𝔸.onto
instance : IsNoetherianRing 𝔸.A := Algebra.FiniteType.isNoetherianRing Qbar _

theorem exists_chart (size : card σ = S.dim) (G : Finset (S.Poly Qbar)) : ∃ c : Chart Qbar σ 𝔸.A, (∀ a, c.map a ∈ c.fibre.regular) ∧ (∀ v, IsUnit (c.map (𝔸.map (X v)))) ∧
    ∀ f ∈ G, ∃ e, IsIdempotentElem e ∧ ∃ u ∈ c.fibre.regular, IsUnit u ∧ c.map (𝔸.map f) = .C e * u := by
  classical
  have := 𝔸.reduced
  obtain ⟨c, sharp⟩ := Transfer.exists_chart (σ := σ) (size ▸ 𝔸.pure) ((G ∪ .image X .univ).image 𝔸.map)
  obtain ⟨⟨h, m, u, le⟩, b, u', ge⟩ := And.intro c.le c.ge
  refine ⟨c, fun a => ⟨h, m, u, le a⟩, fun v => ?_, fun f m => ?_⟩
  · obtain ⟨z, ⟨h, m, u, n⟩, unit, e⟩ := sharp _ (Finset.mem_image_of_mem (a := X v) _ (by simp))
    obtain ⟨h', -, u'', n⟩ : z - c.map (𝔸.map (X v)) ∈ c.fibre.regular := sub_mem ⟨h, m, u, n⟩ (c.le.imp fun _ h => ⟨h.1, h.2.1, h.2.2 _⟩)
    obtain ⟨a, (k : c.map a = _)⟩ := ge _ n
    rw [𝔸.regular v a (c.injective (by rw [map_mul, k, map_zero]; linear_combination c.map b * h' * e)), map_zero, eq_comm, u'.mul_right_eq_zero, u''.mul_right_eq_zero, sub_eq_zero] at k
    exact k ▸ unit
  obtain ⟨z, m, u, e⟩ := sharp _ (Finset.mem_image_of_mem (a := f) _ (by simp [m]))
  refine ⟨fun v => if branch v (c.map (𝔸.map f)) = 0 then 0 else 1, funext (by simp +contextual), z, m, u, branch_ext fun v => ?_⟩
  have := congr(branch v $e)
  by_cases h : branch v (c.map (𝔸.map f)) = 0 <;> simp [h] at this ⊢; exact this.symm

theorem exists_cell (c : Chart Qbar σ 𝔸.A) {h} (le : ∀ a, h * c.map a ∈ c.fibre.order) :
    ∃ C, ∀ g (n : ℕ), (∀ k, g k ≤ (n : ℤ)) → ∀ f ∈ S.forms Qbar g, h * c.map (𝔸.map f) ∈ c.fibre.cell fun _ => C * (n + 1) := by
  obtain ⟨p, d, e⟩ := c.exists_coords le ((Digits.monomial (m := id) .refl (.const 1)).map 𝔸.map)
  choose C hC using fun j => exists_degree (d j)
  obtain ⟨B, hB⟩ := Finite.exists_le C
  refine ⟨B * (card S.ι + 1) + 1, fun g n l => forms_le (Y := .comap (.mulLeft Qbar h ∘ₗ (c.map.comp 𝔸.map).toLinearMap) (c.fibre.cell _)) fun m h =>
    ⟨_, fun j _ => GaussianVarieties.Transfer.mem_box_of_totalDegree fun _ => ?_, e m⟩⟩
  have : m.degree ≤ card S.ι * n := by
    rw [Finsupp.degree_eq_sum, Fintype.sum_sigma]; exact Finset.sum_le_card_nsmul _ _ _ fun k _ => Nat.cast_le.1 ((h k).trans_le (l k))
  grw [hC, hB, id, this]; linarith [Nat.zero_le (B * n + B * card S.ι + n)]

end Affine

set_option maxHeartbeats 800000 in
theorem exists_single (size : card σ = (movingBlocks S).dim) (K : ℕ) (G : ∀ k, Finset (MvPolynomial (S.factor k).Var Qbar)) :
    ∃ E : Expansion σ S K, ((∀ k, S.moving k) → card E.Φ = 1) ∧ ∀ k, ∀ f ∈ G k, E.map (rename (Sigma.mk k) f) ∈ E.fibre.simple E.Φ (S.moving k) := by
  classical
  obtain ⟨𝔸⟩ : Nonempty (Affine (movingBlocks S)) := inferInstance
  obtain ⟨c, reg, unit, sharp⟩ := 𝔸.exists_chart size (Set.finite_range fun f : Σ k : (movingBlocks S).ι, G k => rename (fun j => (⟨f.1, j⟩ : (movingBlocks S).Var)) f.2.1).toFinset
  simp only [Set.Finite.mem_toFinset, Set.forall_mem_range] at sharp
  obtain ⟨Φ, _, p, single, on, sep⟩ := exists_point S K
  obtain ⟨φ, hφ⟩ : ∃ φ : S.Poly Qbar →ₐ[Qbar] Germ Qbar σ (Φ × c.ν), ∀ q f, branch q (φ f) = branch q.2 (c.map (𝔸.map (freeze (p q.1) f))) :=
    ⟨aeval (S₁ := Germ Qbar σ (Φ × c.ν)) fun v m q => (c.map (𝔸.map (freeze (p q.1) (X v)))).coeff m q.2, fun q f => by
      induction f using MvPolynomial.induction_on with
      | C => simp only [← algebraMap_eq, AlgHom.commutes]
      | add _ _ x y => simp only [map_add, x, y]
      | mul_X _ _ x => simp only [map_mul, x, aeval_X]; rfl⟩
  have mov (f) : φ (rename lower f) = copy (c.map (𝔸.map f)) := branch_ext fun q => by
    rw [hφ, ← AlgHom.comp_apply (freeze _), show (freeze _).comp (rename lower) = .id .. from algHom_ext fun v => by simp [freeze, lower, v.1.2]]; rfl
  have fixed {k} (h : ¬S.moving k) (f) : φ (rename (Sigma.mk k) f) = .C fun q => aeval (p q.1 ⟨k, ·⟩) f := branch_ext fun q => by
    rw [hφ, show freeze (p q.1) (rename (Sigma.mk k) f) = algebraMap _ _ (aeval (p q.1 ⟨k, ·⟩) f) by induction f using MvPolynomial.induction_on <;> simp_all [freeze]]
    simp only [AlgHom.commutes, branch_C]; rfl
  have var {k} (h : S.moving k) (j) := rename_X (R := Qbar) lower _ ▸ mov (X ⟨⟨k, h⟩, j⟩)
  have gens (k) : ∀ f ∈ G k, φ (rename (Sigma.mk k) f) ∈ c.fibre.simple Φ (S.moving k) := fun f m => Submonoid.subset_closure <| by
    rw [Set.mem_ofPred]; split_ifs with h
    · have := mov (rename (fun j => (⟨⟨k, h⟩, j⟩ : (movingBlocks S).Var)) f)
      nth_rw 1 [rename_rename] at this
      exact (sharp ⟨⟨k, h⟩, f, m⟩).imp fun _ => .imp_right (.imp fun _ => .imp_right (.imp_right fun x => this.trans (congrArg copy x)))
    · exact ⟨fun q => aeval (p q ⟨k, ·⟩) f, fixed h f⟩
  obtain ⟨⟨h, -, u, le⟩, b, u', ge⟩ := And.intro c.le c.ge
  obtain ⟨C, cell⟩ := 𝔸.exists_cell c le
  refine ⟨⟨c.fibre, φ, Ideal.span_le.2 (Set.iUnion_subset fun k => Set.image_subset_iff.2 fun f m => ?_), ⟨C, fun g n w l l' f m z => ?_⟩,
    fun k h => (var h 0).trans (by simp [𝔸.one]), fun ⟨k, j⟩ => ?_, c.map b, ⟨reg b, u'⟩, ⟨copy (c.map b * h), (u'.mul u).map _, C, fun g n l f m => ?_⟩, ?_⟩,
    single, gens⟩
  · change φ _ = 0
    by_cases h : S.moving k
    · simpa [lower, show ∀ x, rename (R := Qbar) (lower (S := S)) (aeval x f) = _ from
        fun x => comp_aeval_apply x ((rename lower).restrictScalars ℤ) f] using (mov _).trans (congrArg (copy <| c.map ·) (𝔸.kills (Ideal.subset_span (Set.mem_iUnion.2 ⟨⟨k, h⟩, f, m, rfl⟩))))
    · have := fixed h (f.map (algebraMap ..))
      simp only [rename_eq_aeval, aeval_map_algebraMap, (on _).2 k h f m] at this
      exact this.trans (map_zero _)
  · refine sep g (fun k h => by simpa [h] using l k) f m fun q => 𝔸.ker _ _ (freeze_forms _ m) (c.injective (u.mul_left_cancel ?_))
    obtain ⟨x, b, e⟩ := cell _ n (fun k => by simpa [k.2] using l k) _ (freeze_forms (p q) m)
    have := c.fibre.frame_deep (n := w) (p := x) (e ▸ (deep _ σ w).mul_mem_left h (b := c.map (𝔸.map (freeze (p q) f))) fun m l => funext fun v => congr(($(hφ (q, v) f)).coeff m).symm.trans (congrFun (jet_eq_zero.1 z m l) _))
    rw [← e, show x = 0 from funext fun j => ext _ _ fun m => by_contra fun ne => (Fintype.card_pos_iff.1 j.pos).elim fun v =>
      ne (by simpa using congrFun (this j m fun s => (GaussianVarieties.Transfer.mem_box.1 (b j trivial) m (mem_support_iff.2 ne) s).trans_le l') v)]
    simp
  · by_cases h : S.moving k
    · obtain ⟨z, e⟩ := (unit ⟨⟨k, h⟩, j⟩).exists_right_inv
      rw [show φ (X ⟨k, j⟩) = _ from var h j, h]
      exact ⟨Submonoid.subset_closure ⟨1, .one, _, reg _, unit ⟨⟨k, h⟩, j⟩, by simp⟩, copy z,
        Submonoid.subset_closure ⟨1, .one, z, c.fibre.inv_mem (reg _) e, .of_mul_eq_one_right _ e, by simp⟩, by rw [← map_mul, e, map_one]⟩
    · rw [← rename_X, fixed h, Bool.eq_false_of_ne_true h]
      exact ⟨Submonoid.subset_closure ⟨fun q => p q ⟨k, j⟩, by simp⟩, _, Submonoid.subset_closure ⟨fun q => (p q ⟨k, j⟩)⁻¹, rfl⟩, by simp [← map_mul, Pi.mul_def, (on _).1, ← Pi.one_def]⟩
  · refine ⟨_, cell _ n (fun k => by simpa [k.2] using l k) _ (freeze_forms 1 m), branch_ext fun q => ?_⟩
    have : freeze (p q.1) f = freeze 1 f := forms_le (Y := (freeze _).toLinearMap.eqLocus (freeze 1).toLinearMap) (fun m h => by
      have (v : S.Var) : (if S.moving v.1 then 0 else m v) = 0 := ite_eq_left_iff.2 fun x =>
        Finset.sum_eq_zero_iff.1 ((affineChart_bdeg_apply v.1 m).symm.trans (by simpa [x, ← h] using l v.1)) v.2 (by simp)
      simp only [LinearMap.mem_eqLocus, AlgHom.toLinearMap_apply, freeze_monomial, this, pow_zero]) m
    simp [hφ, this, mul_assoc]
  · obtain ⟨a, d, e⟩ := c.exists_preimage ge
    obtain ⟨T, d, lift⟩ := DigitsOn.lift (φ := 𝔸.map.toRingHom) d 𝔸.onto
    choose F mem hF using fun i => lift i rfl
    replace d : Digits _ F := d.seq id mem
    obtain ⟨B, hB⟩ := exists_degree d
    let n (h : S.ι → ℕ) (m : (movingBlocks S).Var →₀ ℕ) (k : (movingBlocks S).ι) := h k - blockDegree₃ k m
    have short : Short (fun x : (S.ι → ℕ) × Fin (card c.ν) × (σ →₀ ℕ) => ∑ k, x.1 k + x.2.2.degree) (·.2.2.degree) := Short.refl.mono (by simp)
    replace d := (d.comp Prod.snd).unit short
    refine ⟨B, fun x => rename lower (∑ m ∈ (F x.2).support, monomial m ((F x.2).coeff m) * (movingBlocks S).axes Qbar (n x.1 m) 0),
      .map (.sum (.mul (.monomial d.degree ((d.comp _).coeff _)) (.finset_prod fun k _ => .power _ (Short.refl.mono fun x =>
        (Nat.sub_le ..).trans (le_add_right (Finset.single_le_sum (by simp) (Finset.mem_univ k.1)))))) d.support) _, fun h j m l => ⟨?_, ?_⟩⟩
    · refine forms_le (S := movingBlocks S) (g := (h ·)) (Y := (S.forms Qbar (h ·)).comap (rename lower).toLinearMap) (fun x e => ?_) (sum_mem fun x s => ?_)
      · have inj : Function.Injective (lower (S := S)) := by rintro ⟨⟨_, _⟩, _⟩ ⟨⟨_, _⟩, _⟩ ⟨⟩; rfl
        rw [Submodule.mem_comap, AlgHom.toLinearMap_apply, rename_monomial]
        refine monomial_mem_forms _ fun k => ?_
        rw [affineChart_bdeg_apply]
        by_cases z : S.moving k
        · exact .trans (congrArg _ (Finset.sum_congr (s₁ := .univ) rfl fun j _ => Finsupp.mapDomain_apply_of_injective inj x ⟨⟨k, z⟩, j⟩)) (e ⟨k, z⟩)
        · rw [show h k = 0 by simpa [z] using l k]
          exact congrArg _ (Finset.sum_eq_zero fun j _ => Finsupp.mapDomain_of_notMem_range _ _ (by rintro ⟨⟨⟨_, m⟩, _⟩, ⟨⟩⟩; exact z m))
      have le (k : (movingBlocks S).ι) : blockDegree₃ k x ≤ h k := (Finset.single_le_sum (f := (blockDegree₃ · x)) (by simp) (Finset.mem_univ k)).trans
        (by simpa [Finsupp.sum_fintype, Fintype.sum_sigma, affineChart_bdeg_apply] using (le_totalDegree s).trans ((hB _).trans (by simpa [k.2] using l k)))
      convert! IsWeightedHomogeneous.mul (monomial_mem_forms (m := x) ((F (j, m)).coeff x) fun _ => rfl) ((movingBlocks S).axes_mem Qbar (n h x) 0) using 0
      simp [Pi.add_def, n, le]
    · rw [mov, ← e (j, m), ← hF]; conv_rhs => rw [(F (j, m)).as_sum]
      simp only [map_sum, map_mul, Blocks.axes, map_prod, map_pow, show (movingBlocks S).axis 0 = 0 from rfl, Pi.zero_apply, 𝔸.one, one_pow, Finset.prod_const_one, mul_one]; rfl

theorem exists_expansion (size : card σ = (movingBlocks S).dim) (K : ℕ) (G : ∀ k, Finset (MvPolynomial (S.factor k).Var Qbar)) :
    ∃ E : Expansion σ S K, ∀ k, ∀ f ∈ G k, E.map (rename (Sigma.mk k) f) ∈ E.fibre.simple E.Φ (S.moving k) := (exists_single size K G).imp fun _ => And.right

end Arakelov.Transfer
