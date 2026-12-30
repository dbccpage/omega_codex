import Gln.GaussianModel.Arakelov.InfinitePlaces.SumLengths
import Gln.GaussianModel.Arakelov.InfinitePlaces.PureClosure
import Gln.GaussianModel.Arakelov.InfinitePlaces.MeanVolumeFormula

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Arakelov.Arch
open Filter Topology GaussianVarieties Setting Ground MulOpposite GaussianFoundations.Laurent
open QuaternionForms (VField 𝒪 Len Rk mulϖ)
open Arakelov.Current (Grid half)
open Arakelov.Current.Infinite (Sheaf)
open RamanujanBound (copyAlong)
open Fintype (card)
open scoped TensorProduct
variable [Ground] [Plain] [Current.Divisible τ] [Algebra Qbar ℂ] {E T J κ α ω : Type} [VField E] [Fintype J] [DecidableEq J] [Fintype κ] [DecidableEq κ] [Fintype α] [DecidableEq α] [Fintype ω]
  {S : Blocks} [Nonempty S.ι] {𝔓 : Current.Infinite τ germs E} (𝕊 : PlaceSymmetryFamily 𝔓 J) (Q : Grid T S.locus τ) [Q.Fits] {X : RamanujanBound.Variety Qbar} [Embedded X S] {a d : ℚ} {ε : ℝ}

theorem exists_siteEmbedding_disjoint_half : ∃ e : GaussianFoundations.Site ↪ GaussianFoundations.Site, ∀ k, Disjoint (Set.range e) (.range (half k)) :=
  (exists_ne (Classical.arbitrary GaussianFoundations.Site)).elim fun s n => ⟨.trans (.sectR ((0 : Fin 2), s) _) Current.tile, by simp [Set.disjoint_range_iff, half, n]⟩
def disjointEmbedding := exists_siteEmbedding_disjoint_half.choose
theorem disjoint_range_siteEmbedding_half : ∀ k, Disjoint (Set.range disjointEmbedding) (.range (half k)) := exists_siteEmbedding_disjoint_half.choose_spec

variable (κ X) in
structure ShiftedFormFamily where
  g : κ → X.A
  m : κ → ℕ
  t : Multiplicative (κ ⊕ Fin (card S.Var + 1) → ℚ≥0) →* Rˣ
  lies (μ) : Lies (.range odds) (t μ).1
  b : Fin (card S.Var + 1) → κ
  (n q : ℕ+)
  eq (k) : m (b k) = n
  mem (k) : g k ∈ X.deg (deg X (m k))

namespace ShiftedFormFamily
variable (𝒦 : ShiftedFormFamily κ X)

def shift (k : κ ⊕ Fin (card S.Var + 1)) : Multiplicative ℚ≥0 →* Rˣ := ((Units.map (copyAlong (R := R) disjointEmbedding)).comp 𝒦.t).comp (AddMonoidHom.single (fun _ => ℚ≥0) k).toMultiplicative
abbrev Gen := Arch.Gen 𝕊 Q 𝒦.g 𝒦.m (𝒦.shift <| .inl ·) (.range (odds.trans disjointEmbedding) ∪ .range (half 0))ᶜ .univ
abbrev mono := monomial 𝕊 Q 𝒦.g (𝒦.shift <| .inl ·)

theorem commute_even (x μ) : Commute (copyAlong evens x) (𝒦.t μ).1 :=
  Apart.commute ⟨_, RamanujanBound.lies_copyAlong .., (𝒦.lies μ).mono (Set.range_subset_iff.2 fun _ ⟨_, e⟩ => evens_ne _ _ e)⟩

theorem commute_act {f g} (a : f ∈ S.locus.tame τ) (b : g ∈ S.locus.tame τ) : Commute (𝔓.act Q.sample f) (𝔓.act Q.sample g) := by rw [commute_iff_eq, ← 𝔓.act_mul a b, mul_comm, 𝔓.act_mul b a]
theorem commute_coef (f y) : Commute (𝔓.act Q.sample f) fun _ => 𝔓.coef y := funext fun _ => 𝔓.commute ..
theorem act_mono {f} (h : f ∈ S.locus.tame τ) (k μ j) : Commute (𝔓.act Q.sample f) (𝒦.mono 𝕊 Q k μ j) := .mul_right (commute_act Q h (tame_root ..)) (commute_coef ..)
theorem const_mono {x k μ} (h : Commute x (𝒦.shift (.inl k) (.ofAdd μ)).1) (j) : Commute (fun _ => 𝔓.coef (op (germs.const x))) (𝒦.mono 𝕊 Q k μ j) :=
  .mul_right (commute_coef ..).symm (funext fun _ => (h.map germs.const).op.map _)

theorem exists_hom : ∃ φ : Roots (card S.Var) ⊗[ℤ] R →+* (J → T → E)ᵐᵒᵖ, (∀ x, φ (1 ⊗ₜ x) = op fun _ _ => 𝔓.consts disjointEmbedding (op (copyAlong evens x))) ∧
    ∀ k μ, φ (.single (Pi.single k μ) 1 ⊗ₜ 1) = op (𝒦.mono 𝕊 Q (𝒦.b k) (μ / (𝒦.q * 𝒦.n))) := by
  let f (k) : Multiplicative ℚ≥0 →* (J → T → E)ᵐᵒᵖ := ⟨⟨fun μ => op (𝒦.mono 𝕊 Q (𝒦.b k) (μ.toAdd / (𝒦.q * 𝒦.n))), by simp⟩, by simp [add_div, monomial_add]⟩
  let ψ := (MonoidHom.noncommPiCoprod f fun _ _ _ _ _ => Commute.op (funext fun j => Commute.mul_left (𝒦.act_mono 𝕊 Q (tame_root ..) ..)
    (𝒦.const_mono 𝕊 Q (((Commute.all ..).map 𝒦.t).units_val.map (copyAlong disjointEmbedding)) j))).comp (MulEquiv.funMultiplicative ..).toMonoidHom
  refine ⟨(Algebra.TensorProduct.lift (AddMonoidAlgebra.lift ℤ _ _ ψ) (((((Pi.constRingHom J _).comp (Pi.constRingHom T E)).comp (𝔓.consts disjointEmbedding)).op.comp (RingEquiv.opOp R).toRingHom).comp
    (copyAlong (R := R) evens : R →+* R)).toIntAlgHom fun p x => ?_).toRingHom, fun _ => by simp; rfl, fun k μ => by
      simpa [ψ] using! MonoidHom.noncommPiCoprod_mulSingle f k (.ofAdd μ)⟩
  induction p using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add _ _ a b => rw [map_add]; exact a.add_left b
  | single μ c =>
    rw [AddMonoidAlgebra.lift_single]
    refine .smul_left (.symm (show Commute _ (ψ _) from ?_)) _
    rw [MonoidHom.comp_apply]; refine MonoidHom.commute_noncommPiCoprod f (fun _ _ => unop_injective (funext fun j => ?_)) _
    exact (𝒦.const_mono 𝕊 Q ((𝒦.commute_even x _).map (copyAlong disjointEmbedding)) j).eq.symm

def hom := (𝒦.exists_hom 𝕊 Q).choose
theorem hom_const : ∀ x, 𝒦.hom 𝕊 Q (1 ⊗ₜ x) = op fun _ _ => 𝔓.consts disjointEmbedding (op (copyAlong evens x)) := (𝒦.exists_hom 𝕊 Q).choose_spec.1
theorem hom_root : ∀ k μ, 𝒦.hom 𝕊 Q (.single (Pi.single k μ) 1 ⊗ₜ 1) = op (𝒦.mono 𝕊 Q (𝒦.b k) (μ / (𝒦.q * 𝒦.n))) := (𝒦.exists_hom 𝕊 Q).choose_spec.2

theorem gen_hom {f} (h : f ∈ ((roots (card S.Var)).tensor R).deg d) : (𝒦.hom 𝕊 Q f).unop = 0 ∨ 𝒦.Gen 𝕊 Q (d / 𝒦.q) (𝒦.hom 𝕊 Q f).unop := by
  refine roots_induction (P := fun d f => (𝒦.hom 𝕊 Q f).unop = 0 ∨ 𝒦.Gen 𝕊 Q (d / 𝒦.q) (𝒦.hom 𝕊 Q f).unop) (by simp) (fun x => .inr ?_) ?_ (fun d f k μ => ?_) h
  · simpa [hom_const, 𝕊.const, ← Integral.copy_copy] using! Gen.coef (𝕊 := 𝕊) (germs.const.lies_iff.2 ((RamanujanBound.lies_copyAlong (evens.trans disjointEmbedding) x).mono (Set.range_subset_iff.2 fun s =>
      not_or.2 ⟨fun ⟨_, e⟩ => evens_ne _ _ (disjointEmbedding.injective e).symm, (disjoint_range_siteEmbedding_half 0).notMem_of_mem_left ⟨_, rfl⟩⟩)))
  · rintro _ _ _ (a | a) b; simpa [a] using b
    obtain b | b := b; simp [a, b]; exact .inr (by rw [map_add]; exact a.add b)
  rw [map_mul, hom_root]
  exact .imp (by simp +contextual) fun h => by convert! (Gen.root (𝒦.b k) (Set.mem_univ (μ / (𝒦.q * 𝒦.n) : ℚ≥0))).mul h using 1; simp [𝒦.eq]; field_simp

variable (α) in
def rep : (Roots (card S.Var) ⊗[ℤ] R)ᵐᵒᵖ →+* Module.End (𝒪 E)ᵐᵒᵖ (J → α → T → E) :=
  .mk' ⟨⟨fun f => .mulLeft _ fun j _ => (𝒦.hom 𝕊 Q f.unop).unop j, LinearMap.ext (by simp [funext_iff])⟩, fun _ _ => LinearMap.ext (by simp [funext_iff, mul_assoc])⟩
    fun _ _ => LinearMap.ext (by simp [funext_iff, add_mul])
theorem rep_apply (f v j k) : 𝒦.rep α 𝕊 Q (op f) v j k = (𝒦.hom 𝕊 Q f).unop j * v j k := rfl

theorem commute_hom {u j} (a : ∀ x, Commute u fun _ => 𝔓.consts disjointEmbedding (op (copyAlong evens x))) (b : ∀ k μ, Commute u (𝒦.mono 𝕊 Q k μ j)) (f) : Commute u ((𝒦.hom 𝕊 Q f).unop j) := by
  have k {d f} := roots_induction (d := d) (f := f) (P := fun _ f => Commute u ((𝒦.hom 𝕊 Q f).unop j)) (by simp) (by simpa [hom_const]) (by simp +contextual) (by simp +contextual [hom_root, b])
  exact f.inductionOn (fun p x => p.induction_linear (by simp) (by simp +contextual [TensorProduct.add_tmul]) fun _ c => k (Graded.tmul_mem (single_mem rfl c) x)) (by simp +contextual)

def form (j : J) (k : κ) (μ : ℚ≥0) : S.locus.tame τ := ⟨_, tame_root (𝕊.gal j) (𝒦.g k) (𝕊.q j * μ)⟩

end ShiftedFormFamily

variable (mark : ω → J → S.Mark) (row : ω → α → F)

abbrev twin (j) := 𝔓.sheaf Q (.range fun w => (mark w j, 𝕊.act j ∘ row w))

theorem mem_twin {j v} : v ∈ (twin 𝕊 Q mark row j).obj (fun _ => a, 0) ↔ (∀ k, v k ∈ sections 𝔓 Q a 0) ∧
    ∀ w, ∑ k, 𝔓.coef (op (𝕊.act j (copyAlong (half 1) (row w k)))) • v k ∈ 𝔓.mark Q (Current.marked (mark w j)) fun _ => a :=
  Current.Infinite.mem_sol.trans (.and (by simp only [sections_eq]; rfl) (by simp [LegsAndSites.map_copy, Current.Infinite.row]))

theorem fixed_siteEmbedding_sheaf (W : Problem S F α) : 𝔓.Fixed disjointEmbedding (𝔓.sheaf Q W).obj := Current.Infinite.fixed_sol fun _ _ => (RamanujanBound.lies_copyAlong ..).mono (disjoint_range_siteEmbedding_half 1).subset_compl_left

namespace ShiftedFormFamily
variable (𝒦 : ShiftedFormFamily κ X)

def whole (a : ℚ) := Submodule.pi .univ fun j => ⨆ _ : 0 < a, (twin 𝕊 Q mark row j).obj (fun _ => 𝕊.q j * (a / 𝒦.q), 0)

variable {𝕊 Q mark row 𝒦} {K : Heart.Bundle R (card S.Var)} {w n : ℕ} {o : ℚ} (𝒞 : Closure (𝒦.rep α 𝕊 Q) (𝒦.whole 𝕊 Q mark row) K w n o)

def part (j : J) (a) := (𝒞.obj a).map ((LinearMap.proj j).compLeft _)

theorem eventually_mem {m} (h : m ∈ 𝒞.obj a) (j) : ∀ᶠ d : ℚ in 𝓝[≥] 0, ∀ u, (∀ f, Commute u ((𝒦.hom 𝕊 Q f).unop j)) →
    (∀ D, ∀ v ∈ (twin 𝕊 Q mark row j).obj D, (u * v ·) ∈ (twin 𝕊 Q mark row j).obj (D + (𝕊.q j * (d / 𝒦.q) : ℚ) • .unit)) → (fun i => Pi.single j (u * m i j ·)) ∈ 𝒞.obj (a + d) := by
  obtain ⟨P, g, -, ⟨v, i, rfl⟩, near⟩ := 𝒞.probe m h
  filter_upwards [nhdsWithin_le_nhds near, self_mem_nhdsWithin] with d le (p : 0 ≤ d) u comm keep
  have eq {I : Type} (f : Matrix _ I _) : apply (𝒦.rep α 𝕊 Q) f (fun i => Pi.single j (u * v i j ·)) = fun i => Pi.single j (u * apply (𝒦.rep α 𝕊 Q) f v i j ·) := by
    funext _ k _; obtain rfl | n := eq_or_ne k j <;> simp [apply_eq, rep_apply, Finset.mul_sum, (comm _).left_comm, *]
  refine le ⟨_, ⟨fun x t k _ => ?_, (eq _).trans (by simp [show _ = _ from i.2, ← Pi.zero_def])⟩, eq g⟩
  obtain rfl | n := eq_or_ne k j; swap; simp [n]
  have m := i.1 x t k trivial
  by_cases q : 0 < P.src x <;> simp [q] at m; swap; simp [m, ← Pi.zero_def]
  simpa [add_pos_of_nonneg_of_pos p q] using (twin ..).cast (D' := (fun _ => 𝕊.q k * ((d + P.src x) / 𝒦.q), 0)) (keep _ _ m) (by ext <;> simp; ring)

theorem mem_part {j x} : x ∈ part 𝒞 j a ↔ (Pi.single j <| x ·) ∈ 𝒞.obj a := ⟨fun ⟨_, m, e⟩ => by
  simpa [← e] using (eventually_mem 𝒞 m j).self_of_nhdsWithin Set.self_mem_Ici 1 (by simp) (by simp), fun h => ⟨_, h, by ext; simp⟩⟩

theorem const_mem {j x} (m : x ∈ part 𝒞 j a) {e c} (fix : 𝔓.Fixed e (twin 𝕊 Q mark row j).obj) (h : ∀ y, Commute (copyAlong e c) (copyAlong disjointEmbedding (copyAlong evens y)))
    (k : ∀ μ, Commute (copyAlong e c) (copyAlong disjointEmbedding (𝒦.t μ).1)) : 𝔓.consts e (op c) • x ∈ part 𝒞 j a := by
  obtain ⟨_, i, rfl⟩ := m
  exact (mem_part 𝒞).2 (add_zero a ▸ (eventually_mem 𝒞 i j).self_of_nhdsWithin Set.self_mem_Ici (fun _ => 𝔓.consts e (op c))
    (𝒦.commute_hom 𝕊 Q (fun y => funext fun _ => ((h y).map germs.const).op.map 𝔓.coef) fun _ _ => 𝒦.const_mono 𝕊 Q (k _) j) (by simpa using! fix (op c)))

theorem shift_mem {j x} (m : x ∈ part 𝒞 j a) (μ) : 𝔓.consts disjointEmbedding (op (𝒦.t μ).1) • x ∈ part 𝒞 j a :=
  const_mem 𝒞 m (fixed_siteEmbedding_sheaf Q _) (fun _ => (𝒦.commute_even ..).symm.map _) fun _ => ((Commute.all ..).map 𝒦.t).units_val.map _

theorem inv_mem {j x} (m : x ∈ part 𝒞 j a) (μ) : 𝔓.consts disjointEmbedding (op (𝒦.t μ)⁻¹.1) • x ∈ part 𝒞 j a :=
  const_mem 𝒞 m (fixed_siteEmbedding_sheaf Q _) (fun _ => (𝒦.commute_even ..).units_inv_right.symm.map _) fun _ => ((Commute.all ..).map 𝒦.t).inv_left.units_val.map _

variable (E T α) in
abbrev flat (I : Type) := (LinearEquiv.curry (𝒪 E)ᵐᵒᵖ (T → E) I α).symm

theorem definable : Definable 𝕊 Q (𝒦.Gen 𝕊 Q) (insert (fun _ _ => []) (.range mark)) ((a + K.tw 1) / 𝒦.q) fun j => (part 𝒞 j a).map (flat E T α _).toLinearMap := by
  rintro j _ ⟨_, ⟨m, h, rfl⟩, rfl⟩
  obtain ⟨P, g, deg, i, near⟩ := 𝒞.probe m h
  have gen {a b f} (h : f ∈ ((roots (card S.Var)).tensor R).deg (b - a)) (x y : α) : letI u := if x = y then (𝒦.hom 𝕊 Q f).unop else 0; u = 0 ∨ 𝒦.Gen 𝕊 Q (b / 𝒦.q - a / 𝒦.q) u := by
    split_ifs; exacts [sub_div b a _ ▸ 𝒦.gen_hom 𝕊 Q h, .inl rfl]
  let p : Piece E T J (K.cx.V 1 × α) (𝒦.Gen 𝕊 Q) (insert (fun _ _ => []) (.range mark)) ((a + K.tw 1) / 𝒦.q) :=
    { I := P.ι × α, C := P.ι × ω ⊕ P.κ × α, src i := P.src i.1 / 𝒦.q, tgt := Sum.elim (P.src ·.1 / 𝒦.q) (P.tgt ·.1 / 𝒦.q), loose := (·.isLeft)
      mark := Sum.elim (⟨_, .inr ⟨·.2, rfl⟩⟩) fun _ => ⟨_, .inl rfl⟩, out i o := if i.2 = o.2 then (𝒦.hom 𝕊 Q (g i.1 o.1)).unop else 0
      rel i := Sum.elim (fun c => if i.1 = c.1 then fun j _ => 𝔓.coef (op (𝕊.act j (copyAlong (half 1) (row c.2 i.2)))) else 0) fun c => if i.2 = c.2 then (𝒦.hom 𝕊 Q (P.rel i.1 c.1)).unop else 0
      gen i := ⟨Sum.forall.2 ⟨fun c => by
        dsimp; split_ifs with e; swap; exact .inl rfl
        rw [e, sub_self]; exact .inr (.coef ((RamanujanBound.lies_copyAlong ..).mono (Disjoint.subset_compl_left (.union_left ((disjoint_range_siteEmbedding_half 1).mono_left (Set.range_comp_subset_range odds _)) Current.disjoint_half)))),
        fun _ => gen (P.maps ..) ..⟩, fun _ => gen (deg ..) ..⟩ }
  have out (j) (v : P.ι → J → α → T → E) : combine (E := E) (fun i o => LinearMap.mulLeft (𝒪 E)ᵐᵒᵖ (p.out i o j)) (flat E T α _ (v · j)) = flat E T α _ (apply (𝒦.rep α 𝕊 Q) g v · j) := by
    funext ⟨_, _⟩; simp [p, Fintype.sum_prod_type, ite_apply, apply_eq, rep_apply]
  refine ⟨p, ?_, fun j => ?_⟩
  · obtain ⟨v, ⟨m, z⟩, rfl⟩ := i
    replace m (i) := m i trivial j trivial
    have k (i) := (mem_twin ..).1 (iSup_const_le (α := Submodule ..) (m i))
    refine ⟨_, ⟨fun ⟨i, x⟩ _ => ?_, Sum.forall.2 ⟨fun c _ => by simpa [p, Fintype.sum_prod_type, ite_apply] using! (k c.1).2 c.2, fun c _ => ?_⟩⟩, out j v⟩
    · by_cases q : 0 < P.src i; simpa [p, q] using (k i).1 x
      simp [show v i j = 0 by simpa [q] using m i]
    simpa [p, Fintype.sum_prod_type, ite_apply, apply_eq, rep_apply] using congrFun₃ (LinearMap.mem_ker.1 z) c.1 j c.2
  rintro _ ⟨v, ⟨m, z⟩, rfl⟩
  refine ⟨_, ⟨_, add_zero a ▸ near.self_of_nhds ⟨fun i => Pi.single j (v ⟨i, ·⟩), ⟨fun i _ k _ => ?_, funext₃ fun c k x => ?_⟩, rfl⟩, rfl⟩, (out ..).symm.trans (by simp; rfl)⟩ <;> obtain rfl | n := eq_or_ne k j
  · by_cases q : 0 < P.src i
    · simp only [zero_add, q, iSup_true, Pi.single_eq_same]
      exact (mem_twin ..).2 ⟨fun x => by simpa [p, q] using m (i, x) trivial, fun w => by simpa [p, Fintype.sum_prod_type, ite_apply] using! z (.inl (i, w)) trivial⟩
    simpa [q, funext_iff (α := α), p] using fun x => m (i, x) trivial
  · simp [n]
  · simpa [p, Fintype.sum_prod_type, ite_apply, apply_eq, rep_apply] using z (.inr (c, x)) trivial
  · simp [apply_eq, rep_apply, n]

end ShiftedFormFamily
end Arakelov.Arch
