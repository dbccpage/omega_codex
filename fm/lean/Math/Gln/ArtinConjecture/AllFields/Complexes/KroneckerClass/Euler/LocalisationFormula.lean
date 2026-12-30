import Gln.ArtinConjecture.AllFields.Complexes.KroneckerClass.Euler.TranslationCocycles
import Gln.ArtinConjecture.AllFields.Complexes.KroneckerClass.Euler.KuhnTriangulation
import Gln.ArtinConjecture.AllFields.Complexes.KroneckerClass.Euler.Index
import Gln.ArtinConjecture.AllFields.Complexes.KroneckerClass.Basic.Action
noncomputable section
set_option linter.unusedSectionVars false
open scoped Classical Pointwise
namespace ArtinAllFields.Kron.EulerLocalisation
open Matrix NumberField
open ArtinSoluble.Z.K (Af Pl idem cob box prism)
open ArtinSoluble.Z.K.Ad (ev ev_ext ev_idem val val_eq val_alg mem_box)
variable {K J A B : Type} [Field K] [NumberField K] [Fintype J] [DecidableEq J] [CommRing A] [CommRing B] {p d n : ℕ} [hp : Fact p.Prime]
  {P : Set (Pl K)} {χ : Kˣ →* A} {ζ : Kˣ}

variable (K J) in
@[ext] structure Pt where
  g : GL J K
  x : J → K

instance : AddAction (J → K) (Pt K J) where
  vadd t v := ⟨v.g, t + v.x⟩
  zero_vadd _ := Pt.ext rfl (zero_add _)
  add_vadd _ _ _ := Pt.ext rfl (add_assoc _ _ _)

def emb (S : Set J) : (J → K) →+ Rat K J := (Set.indicatorHom K Sᶜ).prod (Set.indicatorHom K S)

theorem emb_apply (S : Set J) (u : J → K) : emb S u = (Sᶜ.indicator u, S.indicator u) := rfl

theorem emb_mem (S : Set J) (u : J → K) : emb S u ∈ along (Pi.spanSubset K S) := by
  refine ⟨fun f hf => Finset.sum_eq_zero fun j _ => ?_, Pi.mem_spanSubset_iff.2 fun j h => Set.indicator_of_notMem h u⟩
  by_cases h : j ∈ S <;> simp [emb_apply, h, Pi.mem_spanSubset_iff.1 hf j]

theorem pt_emb (S : Set J) (u : J → K) (j) : pt P (emb S u) j = idem (if j ∈ S then Pᶜ else P) * algebraMap K _ (u j) := by
  by_cases h : j ∈ S <;> simp [pt, emb_apply, h]

def vx (S : Set J) (v : Pt K J) : Vx K J := ((v.g, Pi.spanSubset K S), emb S v.x)

def sc : Kˣ →* GL J K := GeneralLinearGroup.scalar J

theorem sc_val (a : Kˣ) : (sc a : GL J K).val = diagonal fun _ => (a : K) := rfl

def wt (S : Set J) (a : Kˣ) (j : J) : K := if j ∈ S then a else (a : K)⁻¹

theorem actRat_emb (S : Set J) (a : Kˣ) (u : J → K) : actRat (sc a) (emb S u) = emb S (wt S a * u) := by
  rw [actRat, ← map_inv, sc_val, sc_val]
  ext j <;> by_cases h : j ∈ S <;> simp [emb_apply, wt, h, mul_comm]

theorem actVx_sc (a : Kˣ) (g : GL J K) (F) : actVx (sc a) (g, F) = (sc a * g, F) := by
  refine Prod.ext rfl (Submodule.ext fun f => (mem_map_gl _ _ _).trans ?_)
  rw [← map_inv, sc_val, diagonal_const_mulVec]; exact F.smul_mem_iff (Units.ne_zero _)

theorem ev_act (a : Kˣ) (y : J → Af K) (j w) :
    ev w (act P (sc a) y j) = ev w (algebraMap K _ (if w ∈ P then (a : K)⁻¹ else a) * y j) := by
  rw [act, ← map_inv, sc_val, sc_val]
  simp only [diagonal_map (map_zero _), Pi.add_apply, Pi.smul_apply, smul_eq_mul, vecMul_diagonal, mulVec_diagonal]
  by_cases h : w ∈ P <;> simp [ev_idem, h, mul_comm]

variable (P) in
def rot (a : Kˣ) : (J → Af K) →+ J → Af K := .mk' (act P (sc a)) (act_add P _)

theorem image_sc (a : Kˣ) (U : Set (J → Af K)) : act P (sc a) '' U = rot P a⁻¹ ⁻¹' U := by rw [image_act, ← map_inv]; rfl

theorem wt_prim (hζ : IsPrimitiveRoot ζ p) (S : Set J) (j) : IsPrimitiveRoot (wt S ζ j) p := by
  have := IsPrimitiveRoot.coe_units_iff.2 hζ
  unfold wt; split_ifs; exacts [this, this.inv]

theorem rot_mem_box (hζ : IsPrimitiveRoot ζ p) (m : K) (y : J → Af K) : rot P ζ y ∈ box .univ 0 m ↔ y ∈ box .univ 0 m := by
  have : ∀ j w, val w (rot P ζ y j) = val w (y j) := fun j w => by
    have : w.valuation K ζ = 1 := (pow_eq_one_iff_left hp.out.ne_zero).1 (by
      rw [← map_pow, (IsPrimitiveRoot.coe_units_iff.2 hζ).pow_eq_one, map_one])
    rw [val_eq, rot, AddMonoidHom.mk'_apply, ev_act, ← val_eq, map_mul, val_alg]
    split_ifs <;> simp [this]
  simp only [mem_box, Pi.zero_apply, sub_zero, this]

theorem test_box {m : K} (h : m ≠ 0) : IsTest .univ (box .univ (0 : J → Af K) m) :=
  ⟨ArtinSoluble.Z.K.Ad.isCompact_box _ _, (ArtinSoluble.Z.K.Ad.isClopen_box _ _ h).2, Set.subset_univ _⟩

theorem pow_sh (hζ : IsPrimitiveRoot ζ p) (i : ZMod p) : ζ ^ (sh p i).val = ζ * ζ ^ i.val := by
  rw [sh, ZMod.val_add, ← pow_eq_pow_mod _ hζ.pow_eq_one, ZMod.val_one, pow_succ']

def turn (hζ : IsPrimitiveRoot ζ p) (S : Set J) : Turn (J → K) (Pt K J) p where
  σ := (AddMonoidHom.mulLeft (wt S ζ⁻¹)).toIntLinearMap
  g v := ⟨sc ζ * v.g, wt S ζ * v.x⟩
  v i := ⟨sc (ζ ^ i.val), 0⟩
  sum := LinearMap.ext fun u => funext fun j => by
    simp [Module.End.pow_apply, ← Finset.sum_mul, (wt_prim hζ.inv S j).geom_sum_eq_zero hp.out.one_lt]
  div x := ⟨(p : K)⁻¹ • x, by rw [← Nat.cast_smul_eq_nsmul K, smul_inv_smul₀ (Nat.cast_ne_zero.2 hp.out.ne_zero)]⟩
  eqv t v := Pt.ext rfl <| funext fun j => show wt S ζ j * (wt S ζ⁻¹ j * t j + v.x j) = t j + wt S ζ j * v.x j by
    by_cases h : j ∈ S <;> simp [wt, h, mul_add]
  per := funext fun v => by
    have : ∀ i, (fun v : Pt K J => ⟨sc ζ * v.g, wt S ζ * v.x⟩)^[i] v = ⟨sc (ζ ^ i) * v.g, wt S ζ ^ i * v.x⟩ := fun i => by
      induction i with
      | zero => simp
      | succ i ih => simp only [Function.iterate_succ_apply', ih, pow_succ', map_mul, mul_assoc]
    rw [this, hζ.pow_eq_one, show wt S ζ ^ p = 1 from funext fun j => (wt_prim hζ S j).pow_eq_one]; simp
  orb i := by rw [pow_sh hζ, map_mul, mul_zero]

theorem allowed_map_vertex (S : Set J) (s : List (Pt K J)) : (aff J P χ).allowed (s.map (vx S)) := by
  simp only [aff, List.forall_mem_map]
  exact fun u _ v _ => map_sub (emb S) u.x v.x ▸ emb_mem S (u.x - v.x)

variable (f : A →+* B) (c : List (Vx K J) → Set (J → Af K) → A)

def framedCocycleValue (S : Set J) (U : Set (J → Af K)) (s : List (Pt K J)) : B := f (c (s.map (vx S)) U)

variable (p) in
def eul (ζ : Kˣ) (k : ℕ) (F : Submodule K (J → K)) (U : Set (J → Af K)) : B :=
  E p k fun s => f (c (s.map fun i => ((sc (ζ ^ i.val), F), 0)) U)

theorem turn_e_coc_eq_eul (hζ : IsPrimitiveRoot ζ p) (S : Set J) (k U) : (turn hζ S).e k (framedCocycleValue f c S U) = eul p f c ζ k (Pi.spanSubset K S) U := by
  refine congrArg (E p k) (funext fun s => ?_)
  simp only [pull_apply, framedCocycleValue, List.map_map, Function.comp_def, vx, turn, map_zero]

theorem omega_coc_eq_kuhn (S : Set J) (t : Fin n → J → K) (g U) :
    ω (⟨g, 0⟩ : Pt K J) (.ofFn t) (framedCocycleValue f c S U) = f (kuhn (c · U) fun T => ((g, Pi.spanSubset K S), ∑ i ∈ T, emb S (t i))) := by
  have : ∀ x : J → K, vx S (x +ᵥ (⟨g, 0⟩ : Pt K J)) = ((g, Pi.spanSubset K S), emb S x) := fun x =>
    Prod.ext rfl (congrArg (emb S) (add_zero x))
  simp only [← kuhn_eq, kuhn, map_sum, map_zsmul, framedCocycleValue, List.map_ofFn, Function.comp_def, this]

variable (p d P χ ζ) in
structure Hyp : Prop where
  co : (aff J P χ).IsCocycle (Fintype.card J * d) c
  odd : p ≠ 2
  side : IsSide p d P
  prim : IsPrimitiveRoot ζ p
  one : ∀ a, f (χ a) = 1
  char : ∀ b : B, p • b = 0

namespace Hyp
variable {f c} (h : Hyp p d P χ ζ f c) {U U' : Set (J → Af K)}
include h

theorem lin (γ : GL J K) {s} (a : (aff J P χ).allowed s) (u : IsTest .univ U) :
    f (c (s.map (Prod.map (actVx γ) (actRat γ))) (act P γ '' U)) = f (c s U) := by
  rw [← h.co.sym _ (.inl ⟨γ, rfl⟩) s U a u, map_mul, h.one, one_mul]

theorem isLoc (S : Set J) : IsLoc (turn h.prim S) (Fintype.card J * d) ((ptHom P).comp (emb S)) (rot P ζ⁻¹) (framedCocycleValue f c S) where
  char := h.char
  odd := h.odd
  cont := continuous_act P _
  per := funext fun y => by
    have : ∀ i, (rot P ζ⁻¹)^[i] y = act P (sc (ζ⁻¹ ^ i)) y := fun i => by
      induction i with
      | zero => simp
      | succ i ih => rw [Function.iterate_succ_apply', ih, pow_succ', map_mul, act_mul]; rfl
    rw [this, h.prim.inv.pow_eq_one]; simp
  free y e := funext fun j => ev_ext fun w => by
    have := (ev_act (P := P) ζ⁻¹ y j w).symm.trans (congrArg (fun y => ev w (y j)) e)
    rw [map_mul, mul_left_eq_self₀] at this
    refine (this.resolve_left fun k => ?_).trans (map_zero _).symm
    have := ((ev w).comp (algebraMap K _)).injective (k.trans (map_one _).symm)
    refine h.prim.ne_one hp.out.one_lt ?_
    split_ifs at this <;> simpa using this
  semi t := ((act_pt P _ _).trans (congrArg (pt P) (actRat_emb S ζ⁻¹ t))).symm
  tors O hO x := (ArtinSoluble.Z.K.Ad.absorb (isCompact_singleton (x := x)) hO).imp fun m k => ⟨k.1, k.2 x rfl⟩
  small O hO := by
    obtain ⟨m, m0, sub⟩ := (ArtinSoluble.Z.K.Ad.hasBasis_box _).mem_iff.1 hO
    have m0 : (m : K) ≠ 0 := Nat.cast_ne_zero.2 m0
    refine ⟨ArtinSoluble.Z.K.Ad.boxGrp J .univ m, (test_box m0).of_sub sub, rot_mem_box h.prim.inv _,
      index_eq (S := fun j => if j ∈ S then Pᶜ else P) (fun j => ?_) m0 fun u => ?_⟩
    · by_cases k : j ∈ S
      · rw [if_pos k]; exact half_compl h.side
      · rw [if_neg k]; exact h.side.half
    refine (mem_box (y := pt P (emb S u))).trans (forall₂_congr fun j w => ?_)
    rw [Pi.zero_apply, sub_zero, pt_emb, map_mul, val_alg, val_eq, ev_idem]
    by_cases k : w ∈ (if j ∈ S then Pᶜ else P) <;> simp only [k] <;> simp
  dist U U' u u' dj := funext fun s => (congrArg f (h.co.dist _ (allowed_map_vertex S s) U U' u u' dj)).trans (map_add _ _ _)
  closed U u := funext fun s => by
    have := congrArg f (h.co.closed _ U (allowed_map_vertex S s) u)
    rwa [ArtinSoluble.Z.K.cob_map, ArtinSoluble.Z.K.map_cob, map_zero] at this
  trans t U u := funext fun s => congrArg f <| by
    refine Eq.trans ?_ (h.co.sym _ (.inr ⟨emb S t, rfl⟩) _ _ (allowed_map_vertex S s) (test_preimage u (.addLeft (pt P (emb S t)))))
    refine Eq.trans (congrArg₂ c ?_ ((Homeomorph.addLeft (pt P (emb S t))).image_preimage U).symm) (one_mul _).symm
    rw [List.map_map, List.map_map]
    exact List.map_congr_left fun v _ => Prod.ext rfl (map_add (emb S) t v.x)
  rot U u := funext fun s => by
    refine Eq.trans (congrArg f (congrArg₂ c ?_ (image_sc ζ U).symm)) (h.lin (sc ζ) (allowed_map_vertex S s) u)
    rw [List.map_map, List.map_map]
    exact List.map_congr_left fun v _ => Prod.ext (actVx_sc _ _ _).symm (actRat_emb S ζ v.x).symm

theorem eul_congr (u : IsTest .univ U) (st : ∀ y, rot P ζ⁻¹ y ∈ U ↔ y ∈ U) (k F F') : eul p f c ζ k F' U = eul p f c ζ k F U := by
  have al : ∀ s : List (LVx K J), (aff J P χ).allowed (s.map (·, 0)) := fun s => by
    simp only [aff, List.forall_mem_map]; simp [along]
  let b : List (LVx K J) → B := fun s => f (c (s.map (·, 0)) U)
  have cl : ∀ s, cob b s = 0 := fun s => by
    have := congrArg f (h.co.closed _ U (al s) u)
    rwa [ArtinSoluble.Z.K.cob_map, ArtinSoluble.Z.K.map_cob, map_zero] at this
  have inv : ∀ s, b (List.map (actVx (sc ζ)) s) = b s := fun s => by
    simpa only [b, image_sc, show rot P ζ⁻¹ ⁻¹' U = U from Set.ext st, List.map_map, Function.comp_def, Prod.map_apply, actRat_zero]
      using h.lin (sc ζ) (al s) u
  let v : Submodule K (J → K) → ZMod p → LVx K J := fun F i => (sc (ζ ^ i.val), F)
  have hv : ∀ F i, v F (sh p i) = actVx (sc ζ) (v F i) := fun F i => by simp only [v, actVx_sc, pow_sh h.prim, map_mul]
  rw [← sub_eq_zero, eul, eul, ← map_sub]
  refine Eq.trans (congrArg _ (funext fun s => ?_)) (E_D h.char (β := prism (v F) (v F') b) rfl (funext fun s => ?_) k)
  · rw [D_apply, ArtinSoluble.Z.K.cob_prism, show prism (v F) (v F') (cob b) s = 0 from
      ArtinSoluble.Z.K.prism_mem (S := (⊥ : AddSubgroup B)) fun t _ _ => cl t]
    simp only [b, v, Pi.sub_apply, sub_zero, List.map_map, Function.comp_def]
  · rw [pull_apply, prism_map b (hv F) (hv F'), funext inv]

variable (ker : ∀ a, f a = 1 ↔ (p : A) ∣ a - 1) (mon : IsMonic P p (Fintype.card J * d) c ⊥)
include ker mon

theorem exists_eul : ∃ m : ℤ, ∀ F U, IsTest .univ U → 0 ∈ U → (∀ y, rot P ζ⁻¹ y ∈ U ↔ y ∈ U) →
    m • eul p f c ζ (Fintype.card J * d / 2) F U = 1 := by
  obtain ⟨t, U', u', ht, one⟩ := mon
  have bot : Pi.spanSubset K (∅ : Set J) = ⊥ := by simp [Pi.spanSubset]
  have et : ∀ i, emb ∅ (t i).1 = t i := fun i => Prod.ext (by simp [emb_apply]) ((Set.indicator_empty' _).trans (Eq.symm (ht i).1.2))
  have supp : ∀ U, IsTest .univ U → (∀ t, (ptHom P).comp (emb ∅) t ∉ U) → framedCocycleValue f c ∅ U = 0 := fun U u miss => funext fun s => by
    obtain rfl | ne := eq_or_ne s []
    · simp [framedCocycleValue, h.co.nil]
    obtain ⟨v, hv⟩ := s.exists_mem_of_ne_nil ne
    refine (congrArg f (h.co.supp _ U (allowed_map_vertex _ s) u (Set.disjoint_left.2 fun y hy k => ?_))).trans (map_zero f)
    have e : idem P • y = y := funext fun j => by
      have := (k _ (List.mem_map_of_mem hv)).2 (Pi.single j 1) (by
        simp only [List.forall_mem_map, vx, bot]; simp)
      rw [pair_single, Pi.sub_apply, mul_sub, pt_l] at this
      simp only [vx, emb_apply, Set.indicator_empty, map_zero, mul_zero, sub_zero] at this
      show idem P * y j = y j
      linear_combination y j * idem_add_compl P - this
    obtain ⟨a, ha⟩ := ArtinSoluble.Z.K.Ad.dense_diag.exists_mem_open (u.2.preimage (continuous_const_smul (idem P))) ⟨y, by rwa [Set.mem_preimage, e]⟩
    exact miss a (Set.mem_of_eq_of_mem (funext fun j => (pt_emb ∅ a j).trans (by simp)) (Set.mem_preimage.1 ha))
  obtain ⟨m, hm⟩ := AddSubgroup.mem_zmultiples_iff.1 <| (h.isLoc ∅).ω_mem supp (test_box one_ne_zero) (ArtinSoluble.Z.K.Ad.mem_box_self _ _)
    (rot_mem_box h.prim.inv 1) u' (ts := .ofFn fun i => (t i).1) List.length_ofFn
    (List.forall_mem_ofFn_iff.2 fun i => by rw [AddMonoidHom.comp_apply, et]; exact (ht i).2) ⟨1, 0⟩
  simp only [omega_coc_eq_kuhn, et, bot, (ker _).2 one] at hm
  refine ⟨m, fun F U u z st => ?_⟩
  rwa [h.eul_congr u st _ (Pi.spanSubset K ∅), ← turn_e_coc_eq_eul f c h.prim,
    (h.isLoc ∅).e_congr u (test_box one_ne_zero) z (ArtinSoluble.Z.K.Ad.mem_box_self _ _) st (rot_mem_box h.prim.inv 1)]

omit h ker mon in
theorem exists_coord (F : Submodule K (J → K)) : ∃ (γ : GL J K) (S : Set J), (Pi.spanSubset K S).map γ.val.mulVecLin = F := by
  obtain ⟨s, -, sp, li⟩ := exists_linearIndependent K (F : Set (J → K))
  obtain ⟨b, hb⟩ : ∃ b : Module.Basis J K (J → K), s ⊆ Set.range b := by
    have li : LinearIndepOn K id s := li
    refine ⟨(Module.Basis.extend li).reindex ((Module.Basis.extend li).indexEquiv (Pi.basisFun K J)), ?_⟩
    rw [Module.Basis.range_reindex, Module.Basis.range_extend]; exact li.subset_extend _
  refine ⟨@unitOfInvertible _ _ _ ((Pi.basisFun K J).invertibleToMatrix b), b ⁻¹' s, ?_⟩
  rw [Pi.spanSubset, Submodule.map_span, Set.image_image, Set.image_congr' (g := b), Set.image_preimage_eq_of_subset hb, sp, Submodule.span_eq]
  intro j; ext i; simp [Module.Basis.toMatrix_apply]

theorem monic (F : Submodule K (J → K)) : IsMonic P p (Fintype.card J * d) c F := by
  rcases isEmpty_or_nonempty J with _ | _
  · rwa [Subsingleton.elim F ⊥]
  have n0 : Fintype.card J * d ≠ 0 := mul_ne_zero Fintype.card_ne_zero (by
    have := h.side.rank; have := Module.finrank_pos (R := ℚ) (M := K); omega)
  obtain ⟨γ, S, rfl⟩ := exists_coord F
  obtain ⟨m, hm⟩ := h.exists_eul ker mon
  obtain ⟨U, ts, u, len, fix, one⟩ := (h.isLoc S).exists_ω n0 (test_box one_ne_zero) (ArtinSoluble.Z.K.Ad.mem_box_self _ _) (rot_mem_box h.prim.inv 1)
    (b := 1) ⟨m, by rw [turn_e_coc_eq_eul]; exact hm _ _ (test_box one_ne_zero) (ArtinSoluble.Z.K.Ad.mem_box_self _ _) (rot_mem_box h.prim.inv 1)⟩ ⟨γ⁻¹, 0⟩
  obtain ⟨t, rfl⟩ := ArtinSoluble.Z.K.exists_ofFn len
  refine ⟨fun i => actRat γ (emb S (t i)), act P γ '' U, u.image (actHomeo P γ) (Set.mapsTo_univ _ _),
    fun i => ⟨(actRat_mem_along _ _ _).2 (emb_mem _ _), ?_⟩, (ker _).1 (Eq.trans ?_ one)⟩
  · have e : (pt P (emb S (t i)) + ·) '' U = U := fix _ (List.mem_ofFn.2 ⟨i, rfl⟩)
    conv_rhs => rw [← e]
    simp only [Set.image_image, act_add, act_pt]
  · simp only [← kuhn_eq, kuhn, map_sum, map_zsmul, framedCocycleValue]
    refine Finset.sum_congr rfl fun π _ => ?_
    rw [← h.lin γ (allowed_map_vertex S _) u, List.map_ofFn, List.map_ofFn]
    refine congrArg (fun v => _ • f (c (.ofFn v) _)) (funext fun i => Prod.ext (Prod.ext (mul_inv_cancel γ).symm rfl) ?_)
    have : ∀ x : J → K, (x +ᵥ (⟨γ⁻¹, 0⟩ : Pt K J)).x = x := add_zero
    simp only [Function.comp_apply, vx, Prod.map_apply, this, map_sum]
    exact (map_sum (AddMonoidHom.mk' (actRat γ) (actRat_add γ)) _ _).symm

end Hyp
end ArtinAllFields.Kron.EulerLocalisation
