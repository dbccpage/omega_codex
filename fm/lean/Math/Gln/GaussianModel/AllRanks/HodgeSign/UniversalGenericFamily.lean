import Gln.GaussianModel.AllRanks.HodgeSign.GenericMembers
import Gln.GaussianModel.AllRanks.Families.FourierMotzkin

noncomputable section
namespace Grand.Sign
open Chow (of)
open Set Filter
variable {E U V Λ : Type} [AddCommGroup E] [AddCommGroup U] [AddCommGroup V] {D D' : Val U → ℝ} {d : ℕ}

namespace Model
variable (M : Model U)

theorem nullOn_le (a : IsEffective D) (b : IsEffective D') (h : ∀ G, 0 < D G → 0 < D' G) : M.nullOn D' ≤ M.nullOn D := fun ζ m => by
  obtain ⟨n, l⟩ := a.toric.hoffman_lemma_toric b.toric b.nonneg fun G e => not_lt.1 fun p => (h G p).ne' e
  have e (n : ℕ) : IsEffective (n • D') := ⟨b.toric.nsmul n, nsmul_nonneg b.nonneg n⟩
  refine M.mono a (e n) (fun G => by simpa using l G) ?_
  clear l
  induction n with
  | zero => exact zero_smul ℕ D' ▸ Ideal.mem_of_dvd _ (one_dvd ζ) M.empty
  | succ n ih => exact succ_nsmul D' n ▸ M.union (e n) b ih m

def IsNull (Z : Set (Val U)) (ζ : Chow U) : Prop := ζ ∈ M.null ∨ ∃ D, IsEffective D ∧ (∀ G ∈ Z, 0 < D G) ∧ ζ ∈ M.nullOn D

variable {M} {ζ : Chow U}

theorem IsNull.mem_null (h : M.IsNull univ ζ) : ζ ∈ M.null := h.resolve_right fun ⟨_, e, p, _⟩ => (p 0 trivial).ne' e.toric.map_zero

theorem IsNull.mem_nullOn {Z} (h : M.IsNull Z ζ) (e : IsEffective D) (s : ∀ G, 0 < D G → G ∈ Z) : ζ ∈ M.nullOn D :=
  h.elim (M.null_le e ·) fun ⟨_, e', p, m⟩ => M.nullOn_le e e' (fun G q => p G (s G q)) m

variable (M) in
def nullity : Nullity U where
  null Z :=
    { carrier := {ζ | M.IsNull Z ζ}
      zero_mem' := .inl (zero_mem _)
      add_mem' := by
        rintro a b (x | ⟨D, e, p, x⟩) (y | ⟨D', e', p', y⟩)
        exacts [.inl (add_mem x y), .inr ⟨D', e', p', add_mem (M.null_le e' x) y⟩, .inr ⟨D, e, p, add_mem x (M.null_le e y)⟩,
          .inr ⟨_, e.inf e', fun G m => lt_min (p G m) (p' G m), add_mem (M.mono (e.inf e') e inf_le_left x) (M.mono (e.inf e') e' inf_le_right y)⟩]
      smul_mem' c _ := Or.imp (Submodule.smul_mem _ c) fun ⟨D, e, p, x⟩ => ⟨D, e, p, Submodule.smul_mem _ c x⟩ }
  zero := LinearMap.ker M.num
  mem_zero h := M.num_null (IsNull.mem_null h)
  empty := .inr ⟨0, ⟨.zero, le_rfl⟩, by simp, M.empty⟩
  union := by
    rintro ζ Z Z' W (x | ⟨D, e, p, x⟩) (y | ⟨D', e', p', y⟩) s
    exacts [.inl x, .inl x, .inl y, .inr ⟨_, e.add e', fun G m => (s m).elim (fun m => add_pos_of_pos_of_nonneg (p G m) (e'.nonneg G))
      fun m => add_pos_of_nonneg_of_pos (e.nonneg G) (p' G m), M.union e e' x y⟩]
  mul {ζ Z D} b h := by
    by_cases t : IsToric D
    swap; · simp only [Chow.of_eq_zero_of_not_isToric t, zero_mul, zero_mem]
    have half {F} (e : IsEffective F) (s : ∀ G, 0 < F G → D G ≠ 0) : M.IsNull Z (of F * ζ) := by
      obtain rfl | ⟨D', e', rfl⟩ := b
      · exact .inl (M.mul e (IsNull.mem_nullOn h e fun G p => ⟨trivial, s G p⟩))
      · exact .inr ⟨D', e', fun _ => id, M.mulOn e e' (IsNull.mem_nullOn h (e.inf e') fun G p => ⟨(lt_min_iff.1 p).2, s G (lt_min_iff.1 p).1⟩)⟩
    rw [← posPart_sub_negPart D, Chow.of_sub t.posPart t.negPart, sub_mul]
    exact sub_mem (half (.posPart t) fun G p z => by simp [z] at p) (half ⟨t.negPart, negPart_nonneg D⟩ fun G p z => by simp [z] at p)
  lefschetz {Θ φ q ϖ D D'} m x y e a b := by
    obtain ⟨s, τ, rfl⟩ : ∃ (s : ℕ) (τ : Fin s → U), Θ = ∏ j, fibre (τ j) := by
      clear a b
      induction m using Submonoid.closure_induction_left with
      | one => exact ⟨0, 0, by simp⟩
      | mul_left _ m _ _ ih => obtain ⟨⟨u, rfl⟩, s, τ, rfl⟩ := And.intro m ih; exact ⟨s + 1, Fin.cons u τ, by simp [Fin.prod_univ_succ]⟩
    exact M.lefschetz τ x y e (IsNull.mem_null a) (IsNull.mem_nullOn b (x.inf y) fun _ => lt_min_iff.1)

end Model

theorem exists_free_lines (B : Type) [AddCommGroup B] : ∃ (U Λ : Type) (_ : AddCommGroup U) (f : B →+ U) (x : Λ × Bool → U) (label : Λ → U) (level : Λ → ℕ),
    (∀ u, {j | label j = u}.Infinite) ∧ (∀ j (P : AddSubgroup U), (∀ b, f b ∈ P) → (∀ i, level i.1 < level j → x i ∈ P) → label j ∈ P) ∧
    ∀ (V : Type) [AddCommGroup V] (f' : B →+ V) (x' : Λ × Bool → V), ∃ π : U →+ V, π.comp f = f' ∧ ∀ i, π (x i) = x' i := by
  classical
  let U := B × FreeAbelianGroup ((ℕ × ℕ × B) × Bool)
  obtain ⟨e⟩ : Nonempty (U ↪ ℕ × B) := by
    have a := Cardinal.aleph0_le_mk (ℕ × B)
    have m {X Y : Type} (x : Cardinal.mk X ≤ .mk (ℕ × B)) (y : Cardinal.mk Y ≤ .mk (ℕ × B)) : Cardinal.mk (X × Y) ≤ .mk (ℕ × B) :=
      Cardinal.mul_le_of_le a x y
    exact m (Cardinal.mk_le_of_surjective Prod.snd_surjective)
      ((Cardinal.mk_freeAbelianGroup _).trans_le (max_le (m (m (Cardinal.mk_le_aleph0.trans a) le_rfl) (Cardinal.mk_le_aleph0.trans a)) a))
  let Early (n : ℕ) (u : U) := ∀ P : AddSubgroup U, (∀ b, (b, 0) ∈ P) → (∀ i : (ℕ × ℕ × B) × Bool, i.1.1 < n → (0, .of i) ∈ P) → u ∈ P
  have late (u : U) : ∀ᶠ n in atTop, Early n u := by
    suffices ∀ᶠ n in atTop, Early n (0, u.2) from this.mono fun n h P a b => by simpa using add_mem (a u.1) (h P a b)
    induction u.2 using FreeAbelianGroup.induction_on with
    | zero => exact .of_forall fun _ P _ _ => zero_mem P
    | of i => exact (eventually_gt_atTop i.1.1).mono fun _ l _ _ b => b i l
    | neg i h => exact h.mono fun n h P a b => (P.comap (.inr _ _)).neg_mem (h P a b)
    | add _ _ h k => exact (h.and k).mono fun n h P a b => (P.comap (.inr _ _)).add_mem (h.1 P a b) (h.2 P a b)
  refine ⟨U, ℕ × ℕ × B, inferInstance, .inl _ _, fun i => (0, .of i), fun j => if Early j.1 (Function.invFun e j.2) then Function.invFun e j.2 else 0,
    Prod.fst, fun u => ?_, fun j P a b => ?_, fun V _ f' x' => ⟨f'.coprod (FreeAbelianGroup.lift x'), AddMonoidHom.coprod_comp_inl .., fun i => ?_⟩⟩
  · refine ((Nat.frequently_atTop_iff_infinite.1 (late u).frequently).image (Prod.mk_left_injective (e u)).injOn).mono ?_
    rintro _ ⟨n, h, rfl⟩
    simp only [mem_ofPred_eq, Function.leftInverse_invFun e.injective u]
    exact ite_eq_left h
  · dsimp only
    split_ifs with h
    exacts [h P a b, zero_mem P]
  · exact (AddMonoidHom.coprod_apply ..).trans (by simp)

namespace Nullity

theorem isRich_generic_of_infinite_lines {N : Finset Λ → Nullity U} {y g label : Λ → U} (line : ∀ t j, (N t).IsLine (y j) (g j))
    (many : ∀ u, {j | label j = u}.Infinite) (Θ : parameters U) : (generic N Θ fun j => y j - label j).HasGenericMembers := fun a b => by
  have l (j) : (generic N Θ fun j => y j - label j).IsLine (y j) (g j) :=
    (eventually_iff _).2 (mem_generic.2 ⟨∅, fun t => Ideal.mem_of_dvd _ (one_dvd _) ((eventually_iff _).1 (line t j))⟩)
  have p (j) : ∀ᶠ G : Val U in (generic N Θ fun j => y j - label j).places, G (y j - label j) = 0 :=
    (eventually_iff _).2 (mem_generic.2 ⟨{j}, fun t => Ideal.mem_of_dvd _ (by simp) ((N t).mem_pinned (y j - label j))⟩)
  refine ⟨(cofinite ⊓ 𝓟 {j | label j = b - a}).map (a + g ·), (many _).cofinite_inf_principal_neBot.map _, ?_, fun {Z ζ} z h => ?_⟩ <;>
    rw [eventually_map, eventually_inf_principal]
  · refine .of_forall fun j (e : _ = _) => ((l j).and (p j)).mono fun G => ?_
    simp only [e, map_sub, map_add]
    grind
  obtain ⟨s, h⟩ := mem_generic.1 h
  refine s.eventually_cofinite_notMem.mono fun j n (e : _ = _) => subset _ (Z := Z ∩ {G | G (g j) < 0}) (mem_generic.2 ⟨s.cons j n, fun t => ?_⟩)
    (((l j).and (p j)).mono fun G => by simp only [e, map_sub, map_add, mem_inter_iff, mem_ofPred_eq]; grind)
  have T := (isToric_unit a).max (isToric_unit b)
  have := (N t).congr (z.inter (.lt (isToric_unit (g j)) .fun_zero)) (T.fun_sub (isToric_unit b)) (isToric_poles (y j - label j))
    ((N t).mem_empty (Θ * (∏ j ∈ s, fibre (y j - label j)) * ζ)) ((line t j).mono fun G => by
      simp only [e, poles, map_sub, mem_inter_iff, mem_ofPred_eq]; grind)
  convert sub_mem ((N t).mono (h t) inter_subset_left) this using 1
  rw [Chow.of_sub_unit T, Finset.prod_cons, fibre]
  ring

theorem IsLine.pinned {N : Nullity U} {y g} (h : N.IsLine y g) : g ∈ N.pinned (fibre y) :=
  have : fibre y ∈ N.null {G | G g < 0} := mul_one (fibre y) ▸ N.mul (.lt (isToric_unit g) .zero)
    (N.subset N.empty (h.mono fun G => by simp only [poles, mem_inter_iff, mem_ofPred_eq]; grind))
  N.subset (N.union this (N.mem_pinned y) le_rfl) (h.mono fun G => by simp only [mem_union, mem_ofPred_eq]; grind)

theorem prod_fibre_sub (N : Nullity U) {x : Λ × Bool → U} {label : Λ → U} {level : Λ → ℕ} {f : E → U}
    (early : ∀ j (P : AddSubgroup U), (∀ b, f b ∈ P) → (∀ i, level i.1 < level j → x i ∈ P) → label j ∈ P) (t : Finset Λ) {ζ}
    (base : ∀ b, f b ∈ N.pinned ζ) (rest : ∀ i, i.1 ∉ t → x i ∈ N.pinned ζ) (line : ∀ j, N.IsLine (x (j, false)) (x (j, true))) :
    ζ * ∏ j ∈ t, fibre (x (j, false) - label j) - ζ * ∏ j ∈ t, fibre (x (j, false)) ∈ N.null univ := by
  classical
  induction t using Finset.induction_on_min_value level generalizing ζ with
  | empty => simp
  | insert j t n low ih =>
    have a := N.congr .univ (isToric_poles (x (j, false) - label j)) (isToric_poles (x (j, false)))
      (early j _ base fun i l => rest i (by grind)) (.of_forall fun G => by simp +contextual [poles])
    have b := ih (ζ := ζ * fibre (x (j, false))) (fun b => N.pinned_mono (dvd_mul_right ..) (base b)) fun ⟨i, s⟩ m => by
      obtain rfl | ne := eq_or_ne i j
      · exact N.pinned_mono (dvd_mul_left ..) (by cases s; exacts [N.mem_pinned _, (line i).pinned])
      · exact N.pinned_mono (dvd_mul_right ..) (rest _ (by simpa [ne]))
    convert add_mem (Ideal.mul_mem_left _ (∏ j ∈ t, fibre (x (j, false) - label j)) a) b using 1
    simp only [Finset.prod_insert n, fibre]
    ring

def IsCopy (N : Nullity U) (Y : Numbers E d) (f : E →+ U) : Prop := ∀ z ∈ degree E d, Y.num z = 0 → Chow.map f z ∈ N.null univ

end Nullity

theorem prod_mem_degree (D : Fin d → Val E → ℝ) : ∏ i, of (D i) ∈ degree E d := Submodule.subset_span ⟨D, rfl⟩

theorem mul_mem_degree (φ : E) (u : Fin d → E) : fibre φ * ∏ i, fibre (u i) ∈ degree E (d + 1) := by
  simpa [Fin.prod_univ_succ, fibre] using prod_mem_degree (Fin.cons (poles φ) fun i => poles (u i))

theorem map_mem_degree (f : E →+ U) {z} (m : z ∈ degree E d) : Chow.map f z ∈ degree U d := by
  have (D : Val E → ℝ) : ∃ D', Chow.map f (of D) = of D' := (em (IsToric D)).elim (⟨_, Chow.map_of f ·⟩) fun h => ⟨0, by simp [Chow.of_eq_zero_of_not_isToric h]⟩
  choose g e using this
  exact Submodule.span_le (p := (degree U d).comap (Chow.map f).toLinearMap).2 (by simp [range_subset_iff, e, prod_mem_degree]) m

theorem num_fibre_nonneg (Y : Numbers E d) (φ : E) {k} (u : Fin k → E) : 0 ≤ Y.num (fibre φ * ∏ i, fibre (u i)) :=
  Y.nonneg (poles_nonneg φ) fun _ => isPolytope_poles _

theorem num_fibre_add (Y : Numbers E d) (φ ψ : E) {k} (u : Fin k → E) :
    Y.num (fibre (φ + ψ) * ∏ i, fibre (u i)) ≤ Y.num (fibre φ * ∏ i, fibre (u i)) + Y.num (fibre ψ * ∏ i, fibre (u i)) := by
  rw [← map_add, ← add_mul, show fibre φ + fibre ψ = _ from (Chow.of_add (isToric_poles φ) (isToric_poles ψ)).symm]
  exact Y.mul_prod_mono (isToric_poles _) (by fun_prop) (fun G => by simp only [poles, map_add, Pi.add_apply]; grind) fun _ _ => isPolytope_poles _

theorem Nullity.IsCopy.pinned {N : Nullity U} {Y : Numbers E (d + 1)} {f} (c : N.IsCopy Y f) {a : E} {u : Fin d → E}
    (n : Y.num (fibre a * ∏ i, fibre (u i)) ≠ 0) (φ : E) : f φ ∈ N.pinned (Chow.map f (fibre a * ∏ i, fibre (u i))) := by
  have good {φ} (h : Y.num (fibre φ * ∏ i, fibre (u i)) ≠ 0) : f φ ∈ N.pinned (Chow.map f (fibre a * ∏ i, fibre (u i))) := by
    have := N.mono (c _ (sub_mem (mul_mem_degree a u) (Submodule.smul_mem _ (Y.num (fibre a * ∏ i, fibre (u i)) / Y.num (fibre φ * ∏ i, fibre (u i)))
      (mul_mem_degree φ u))) (by simp [h])) (subset_univ {G | G (f φ) ≠ 0})
    rw [map_sub, map_smul] at this
    exact (Submodule.sub_mem_iff_left _ (Submodule.smul_of_tower_mem _ _ (N.pinned_mono (by simp) (N.mem_pinned (f φ))))).1 this
  by_cases h : Y.num (fibre φ * ∏ i, fibre (u i)) = 0
  · have l := num_fibre_add Y (φ + a) (-φ) u
    rw [fibre_neg, h, add_zero, add_neg_cancel_comm] at l
    simpa only [map_add, add_sub_cancel_right] using sub_mem (good (((num_fibre_nonneg Y a u).lt_of_ne' n).trans_le l).ne') (good n)
  · exact good h

theorem eventually_map_eq (z : Chow E) : ∀ᶠ s : Finset E in atTop, ∀ r : E →+ E, (∀ φ ∈ s, r φ = φ) → Chow.map r z = z := by
  obtain ⟨z, rfl⟩ := Chow.mk_surjective z
  induction z using MvPolynomial.induction_on with
  | C => simp
  | add _ _ a b => exact (a.and b).mono fun s h r e => by simp only [map_add, h.1 r e, h.2 r e]
  | mul_X _ D a =>
    by_cases t : IsToric D
    swap; · simp [Chow.of_eq_zero_of_not_isToric t]
    obtain ⟨s, q⟩ := t.exists_finset
    refine (a.and (eventually_ge_atTop s)).mono fun s h r e => ?_
    simp only [map_mul, h.1 r e, Chow.mk_X, Chow.map_of r t]
    congr 2
    exact funext fun G => q _ _ fun φ m => congrArg G (e φ (h.2 m))

theorem HasPowers.exists_nullity {Y : Numbers E d} (h : HasPowers Y) (ι : Type) [Fintype ι] [Nonempty ι] (t : Finset Λ) (s : Finset E) :
    ∃ (V : Type) (_ : AddCommGroup V) (N : Nullity V) (e : ι → E →+ V) (x : Λ × Bool → V) (r : E →+ E), (∀ φ ∈ s, r φ = φ) ∧
      (∀ j, N.IsLine (x (j, false)) (x (j, true))) ∧ (∀ i, i.1 ∉ t → x i = 0) ∧
      (∀ i, ∀ z ∈ degree E d, Y.num (Chow.map r z) = 0 → Chow.map (e i) z ∈ N.null univ) ∧
      ∀ z ∈ degree E d, Y.num (Chow.map r z) ≠ 0 → (∏ i, Chow.map (e i) z) * ∏ j ∈ t, fibre (x (j, false)) ∉ N.zero := by
  classical
  obtain ⟨E₀, _, f, g, fg, h⟩ := h s
  obtain ⟨P⟩ := h (Fintype.card ι) t.card Fintype.card_pos
  refine ⟨P.U, inferInstance, P.model.nullity, fun i => (P.factor (Fintype.equivFin ι i)).comp g,
    fun i => if m : i.1 ∈ t then (bif i.2 then P.g else P.y) (t.equivFin ⟨_, m⟩) else 0, f.comp g, fg, fun j => ?_, fun i n => by simp [n],
    fun i z m e => ?_, fun z m e => ?_⟩
  · by_cases m : j ∈ t
    swap; · exact .of_forall (by simp [m])
    have spans {a b c} (s : P.model.Spans a b c) : ∀ᶠ G : Val P.U in P.model.nullity.places, G c ≤ max (G a) (G b) :=
      (Nullity.eventually_iff _).2 (.inr ⟨fun G => max (G c - max (G a) (G b)) 0, ⟨by fun_prop, fun _ => le_max_right ..⟩,
        fun G n => lt_max_of_lt_left (sub_pos.2 (not_le.1 n)), s⟩)
    obtain ⟨a, b, c⟩ := P.line (t.equivFin ⟨j, m⟩)
    simpa [Nullity.IsLine, m] using (spans a).and ((spans b).and (spans c))
  · rw [Chow.map_comp] at e ⊢
    exact .inl (P.top _ (map_mem_degree g m) e)
  · rw [Chow.map_comp] at e
    refine mt LinearMap.mem_ker.1 ?_
    convert P.num_ne (map_mem_degree g m) e using 4
    · exact Fintype.prod_equiv (Fintype.equivFin ι) _ _ fun i => by rw [Chow.map_comp]; rfl
    · rw [← Finset.prod_coe_sort]
      exact Fintype.prod_equiv t.equivFin _ _ fun j => by simp

theorem HasPowers.exists_rich_family {Y : Numbers E (d + 1)} (h : HasPowers Y) {a : E} {u : Fin d → E} (n : Y.num (fibre a * ∏ i, fibre (u i)) ≠ 0)
    {ι : Type} [Fintype ι] [Nonempty ι] (θ w : ι → Chow E) (par : ∀ i, θ i ∈ parameters E) (point : ∀ i, w i * θ i = fibre a * ∏ i, fibre (u i)) :
    ∃ (U : Type) (_ : AddCommGroup U) (N : Nullity U) (f : ι → E →+ U), N.HasGenericMembers ∧
      (∀ i z, z * θ i ∈ degree E (d + 1) → Y.num (z * θ i) = 0 → Chow.map (f i) z ∈ N.null univ) ∧ ∏ i, Chow.map (f i) (w i) ∉ N.zero := by
  classical
  obtain ⟨U, Λ, _, F, x, label, level, many, early, lift⟩ := exists_free_lines (ι →₀ E)
  let f (i : ι) := F.comp (Finsupp.singleAddHom i)
  have (t : Finset Λ) : ∃ N : Nullity U, (∀ j, N.IsLine (x (j, false)) (x (j, true))) ∧ (∀ i, i.1 ∉ t → ∀ᶠ G : Val U in N.places, G (x i) = 0) ∧
      (∀ i, N.IsCopy Y (f i)) ∧ (∏ i, Chow.map (f i) (fibre a * ∏ i, fibre (u i))) * ∏ j ∈ t, fibre (x (j, false)) ∉ N.zero := by
    choose V _ N e x' r fix line zero top ne using h.exists_nullity ι t
    choose π πF πx using fun s => lift (V s) (Finsupp.liftAddHom (e s)) (x' s)
    have πf (s i z) : Chow.map (π s) (Chow.map (f i) z) = Chow.map (e s i) z := by
      rw [← AlgHom.comp_apply, ← Chow.map_comp, ← AddMonoidHom.comp_assoc, πF, Finsupp.liftAddHom_comp_single]
    refine ⟨.limit atTop N π, fun j => Nullity.eventually_limit fun s => (line s j).mono (by simp only [AddMonoidHom.comp_apply, πx]; exact fun _ => id),
      fun i m => Nullity.eventually_limit fun s => by simp [πx, zero s i m],
      fun i z m q => (eventually_map_eq z).mono fun s k => πf s i z ▸ top s i z m (by rwa [k _ (fix s)]), fun m => ?_⟩
    obtain ⟨s, k, m⟩ := ((eventually_map_eq (fibre a * ∏ i, fibre (u i))).and m).exists
    rw [map_mul, map_prod, map_prod] at m
    exact ne s _ (mul_mem_degree a u) (by rwa [k _ (fix s)]) (by simpa only [πf, map_fibre, πx] using m)
  choose N line zero copy ne using this
  refine ⟨U, ‹_›, _, f, Nullity.isRich_generic_of_infinite_lines line many ⟨∏ i, Chow.map (f i) (θ i), prod_mem fun i _ => map_mem_parameters _ (par i)⟩,
    fun i z m q => Nullity.mem_generic.2 ⟨∅, fun t => Ideal.mem_of_dvd _ ?_ (copy t i _ m q)⟩, fun m => ?_⟩
  · rw [map_mul, mul_comm, Finset.prod_empty, mul_one]
    exact mul_dvd_mul_right (Finset.dvd_prod_of_mem (fun i => Chow.map (f i) (θ i)) (Finset.mem_univ i)) _
  obtain ⟨t, m⟩ := Eventually.exists m
  have := (N t).prod_fibre_sub early t (ζ := ∏ i, Chow.map (f i) (fibre a * ∏ i, fibre (u i))) (fun b => by
    induction b using Finsupp.induction_linear with
    | zero => simp only [map_zero, zero_mem]
    | add _ _ x y => simpa only [map_add] using add_mem x y
    | single i φ => exact (N t).pinned_mono (Finset.dvd_prod_of_mem _ (Finset.mem_univ i)) ((copy t i).pinned n φ))
    (fun i m => (N t).pinned_mono (one_dvd _) ((N t).eventually_iff.1 (zero t i m))) (line t)
  refine ne t ?_
  convert sub_mem m ((N t).mem_zero this) using 1
  rw [show ∏ i, Chow.map (f i) (fibre a * ∏ i, fibre (u i)) = ∏ i, Chow.map (f i) (w i * θ i) by simp only [point]]
  simp only [map_mul, Finset.prod_mul_distrib]
  ring

end Grand.Sign
