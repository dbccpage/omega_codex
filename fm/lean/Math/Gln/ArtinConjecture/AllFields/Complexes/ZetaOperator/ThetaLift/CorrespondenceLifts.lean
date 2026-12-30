import Gln.ArtinConjecture.AllFields.Complexes.ZetaOperator.ThetaLift.Defs
import Gln.ArtinConjecture.AllFields.Chains.ScalarPairing
import Gln.ArtinConjecture.AllFields.Chains.CapProduct
noncomputable section
open scoped Classical TensorProduct Pointwise
namespace ArtinAllFields.Zeta.ZetaThetaLift
open Matrix Ch ArtinAllFields.Cx
open Function
open Lc (IsSch)
open ArtinSoluble.Z.K (cob_congr cob_map map_cob)
variable {R G Γ 𝔾 I J B : Type} [CommRing R] [Group G] [Group Γ] [Group 𝔾] [TopologicalSpace 𝔾] [IsTopologicalGroup 𝔾] [AddCommGroup B] [Module R B]
  {C : CorrespondenceFibre₃ G Γ 𝔾 I} {Ψ : Sys R Γ J B} {V V' U : Subgroup 𝔾} {𝒮 : Submodule R B} {φ : 𝔾 → B} {act : Γ → J → J} {e : ℤ}

theorem map_map {Γ₁ Γ₂ Γ₃ I₁ I₂ I₃ A₁ A₂ : Type} [AddCommGroup A₁] [Module R A₁] [AddCommGroup A₂] [Module R A₂] {Φ₁ : Sys R Γ₁ I₁ A₁} {Φ₂ : Sys R Γ₂ I₂ A₂}
    {Φ₃ : Sys R Γ₃ I₃ B} {q q' π π' f f'} (h' : Φ₂.IsMap Φ₃ q' π' f') (h : Φ₁.IsMap Φ₂ q π f) :
    ∀ x, Φ₂.map Φ₃ π' f' (Φ₁.map Φ₂ π f x) = Φ₁.map Φ₃ (fun i => π' (π i)) (fun a => f' (f a)) x :=
  Sys.Ch.ind' (by simp) (fun s ne a m => by
    rw [h.map_of m, h'.map_of (h.sub s ne a m)]
    simpa [Sys.map, comp_def] using ((h.isCo (h'.isCo Φ₃.isCo_of)).desc_of m).symm) (by simp +contextual)

theorem translate_mem_schwartzOnQuotient (m : φ ∈ schwartzOnQuotient V 𝒮) (g : 𝔾) {h : 𝔾} (c : ∀ u ∈ V', u ∈ V ∧ Commute h u) : (fun y => φ (g * y * h)) ∈ schwartzOnQuotient V' 𝒮 :=
  ⟨m.1.precomp ((Homeomorph.mulLeft g).trans (.mulRight h)).isClosedEmbedding, fun _ => m.2.1 _,
    fun u k y => by simpa [mul_assoc, (c u k).2.eq] using m.2.2 u (c u k).1 (g * y * h)⟩

theorem comp_mem_schwartzOnQuotient {A : Type} [AddCommGroup A] [Module R A] {𝒮' : Submodule R A} (m : φ ∈ schwartzOnQuotient V 𝒮) (f : B → A) (z : f 0 = 0) (k : ∀ b ∈ 𝒮, f b ∈ 𝒮') :
    (fun y => f (φ y)) ∈ schwartzOnQuotient V 𝒮' := ⟨m.1.comp f z, fun y => k _ (m.2.1 y), fun u k y => congrArg f (m.2.2 u k y)⟩

theorem valid_triv (w : Ψ.Valid) : (triv R Ψ.act).Valid :=
  ⟨w.act_one, w.act_mul, w.free, fun _ => LinearMap.id.isLinear, by simp, by simp, by simp, by simp, by simp, by simp⟩

theorem lc_coset (o : IsOpen (U : Set 𝔾)) : IsLocallyConstant fun y : 𝔾 => y • (U : Set 𝔾) := (IsLocallyConstant.iff_exists_open _).2 fun y =>
  ⟨y • U, o.smul y, by simp [mem_leftCoset_iff], fun x m => ((leftCoset_eq_iff U).2 ((mem_leftCoset_iff y).1 m)).symm⟩

section
variable {Y Y' 𝒜 : Type} {mv : G →* Equiv.Perm Y} {mv' : G →* Equiv.Perm Y'} {S : Submodule R (Y → R)} {S' : Submodule R (Y' → R)} {𝔉 : Fib G I}
  {α : G →* Equiv.Perm 𝒜} {good : Set 𝒜} {ℓ : Y → 𝒜}

theorem prep_apply_eq_mv_inv (γ) (h : Y → R) (y) : permutationRep R mv γ h y = h (mv γ⁻¹ y) := by rw [map_inv]; rfl

theorem soft_of [TopologicalSpace Y] (st : ∀ γ, ∀ h ∈ S, permutationRep R mv γ h ∈ S) (cp : ∀ h ∈ S, HasCompactSupport h) (lc : IsLocallyConstant ℓ) (gd : ∀ y, ℓ y ∈ good)
    (eqv : ∀ y γ, ℓ (mv γ y) = α γ (ℓ y)) (cut : ∀ h ∈ S, ∀ a, {y | ℓ y = a}.indicator h ∈ S) : IsSoft α good (permutationRep R mv) mv S ℓ :=
  ⟨fun _ _ => ⟨.refl R R, by simp [prep_apply_eq_mv_inv]⟩, st, fun _ _ y _ => ⟨gd y, eqv y⟩, cut, fun h m =>
    let _ : TopologicalSpace 𝒜 := ⊥
    have := discreteTopology_bot 𝒜
    (IsCompact.image (cp h m) lc.continuous).finite_of_discrete.subset (Set.image_mono subset_closure)⟩

theorem isSch_cut [TopologicalSpace Y] {h : Y → R} (m : IsSch .univ h) (lc : IsLocallyConstant ℓ) (a) : IsSch .univ ({y | ℓ y = a}.indicator h) :=
  m.of_le (lc.comp₂ m.smooth fun l r => if l = a then r else 0) (by simp +contextual)

variable (ε : Y' → Y) (eqv : ∀ γ y, ε (mv' γ y) = mv γ (ε y)) (mem : ∀ h ∈ S, (fun y => h (ε y)) ∈ S')
include eqv mem

theorem isMap_pre (𝔉 : Fib G I) : (𝔉.sys (fun γ => permutationRep R mv γ) S).IsMap (𝔉.sys (fun γ => permutationRep R mv' γ) S') id id fun h y => h (ε y) := by
  refine ⟨fun _ _ => rfl, fun _ _ => .of_comb (by intros; rfl), fun γ _ _ h _ => funext fun y => by simp only [Fib.sys_ρ, prep_apply_eq_mv_inv, eqv, id], ?_, ?_⟩ <;>
    intro s _ <;> rw [List.map_id] <;> dsimp only [Fib.sys] <;> split_ifs <;> simp +contextual [mem, Pi.zero_def]

theorem cls_pre {D f ℓ' u} (hf : 𝔉.IsFam D α good f) (s : IsSoft α good (permutationRep R mv) mv S ℓ) (s' : IsSoft α good (permutationRep R mv') mv' S' ℓ')
    (hu : IsSection α (permutationRep R mv) S ℓ u) {x : (𝔉.sys (fun γ => permutationRep R mv γ) S).Ch} (hx : ∃ y, x = 𝔉.cls f ℓ (Sys.of _) u + d y) :
    IsSection α (permutationRep R mv') S' ℓ' (fun y => u (ε y)) ∧
      ∃ y, Sys.map _ (𝔉.sys (fun γ => permutationRep R mv' γ) S') id (fun h y => h (ε y)) x = 𝔉.cls f ℓ' (Sys.of _) (fun y => u (ε y)) + d y := by
  have k := hf.cls_map s s' hu (T := fun h y => h (ε y)) (.of_comb (by intros; rfl)) mem fun γ h _ => funext fun y => by simp only [prep_apply_eq_mv_inv, eqv]
  simp only [Fn.sum_cut] at k
  obtain ⟨a, y, k⟩ := k
  obtain ⟨z, rfl⟩ := hx
  have m := isMap_pre ε eqv mem 𝔉
  refine ⟨a, Sys.map _ _ id (fun h y => h (ε y)) z - y, ?_⟩
  rw [k, map_add, map_sub, (m.isHom (Fn.valid_sys hf.valid s.stable) (Fn.valid_sys hf.valid s'.stable)).comm, add_add_sub_cancel, add_left_inj]
  exact (hf.desc_cls s hu (m.isCo (Sys.isCo_of _))).trans (by simp only [List.map_id])

end

namespace CorrespondenceFibre₃

theorem mem_sub {t} : φ ∈ (C.tot Ψ).sub t ↔ φ ∈ schwartzOnQuotient C.V (Ψ.sub (t.map Prod.snd)) ∧ (C.𝔉.ok (t.map Prod.fst) ∨ φ = 0) := by
  rw [tot_sub]; split_ifs with h <;> simp +contextual [h]

theorem mem_null {t} : φ ∈ (C.tot Ψ).null t ↔ C.𝔉.bd (t.map Prod.fst) ∨ ∀ y, φ y ∈ Ψ.null (t.map Prod.snd) := by
  rw [tot_null]; split_ifs with h <;> simp [h]

theorem stable (C : CorrespondenceFibre₃ G Γ 𝔾 I) (γ) (h : 𝔾 → R) (m : h ∈ schwartzOnQuotient (R := R) V ⊤) : permutationRep R C.mv γ h ∈ schwartzOnQuotient (R := R) V ⊤ := by
  simpa using! translate_mem_schwartzOnQuotient m (C.l γ)⁻¹ (h := 1) (V' := V) (by simp)

abbrev lat (C : CorrespondenceFibre₃ G Γ 𝔾 I) : G →* Equiv.Perm (Set 𝔾) := (MulAction.toPermHom 𝔾 _).comp C.l

theorem soft (C : CorrespondenceFibre₃ G Γ 𝔾 I) {good} (le : V ≤ U) (o : IsOpen (U : Set 𝔾)) (gd : ∀ a : 𝔾, a • (U : Set 𝔾) ∈ good) :
    IsSoft C.lat good (permutationRep R C.mv) C.mv (schwartzOnQuotient V ⊤) (· • (U : Set 𝔾)) :=
  soft_of C.stable (fun _ m => m.1.compact) (lc_coset o) gd (fun y γ => mul_smul (C.l γ) y _) fun h m a =>
    ⟨isSch_cut m.1 (lc_coset o) a, by simp, fun u k y => by simp [Set.indicator, mul_smul, le k, m.2.2 u k]⟩

theorem isSection (le : V ≤ U) (t : Kron.IsTest .univ (U : Set 𝔾)) (fin : ∃ T : Finset 𝔾, ∀ a, ∃ γ, ∃ u ∈ U, C.l γ * a * u ∈ T) (r : R) :
    IsSection C.lat (permutationRep R C.mv) (schwartzOnQuotient V ⊤) (· • (U : Set 𝔾)) fun _ => r := by
  obtain ⟨T, fin⟩ := fin
  refine ⟨fun _ => rfl, fun a => ?_, T.image (· • (U : Set 𝔾)), fun y _ => (fin y).imp fun γ ⟨u, k, m⟩ => Finset.mem_image.2 ⟨_, m, by simp [mul_smul, k]⟩⟩
  obtain e | ⟨x, rfl⟩ := Set.eq_empty_or_nonempty {y : 𝔾 | y • (U : Set 𝔾) = a}
  · rw [e, Set.indicator_empty]; exact zero_mem _
  exact ⟨⟨(lc_coset t.isOpen).comp fun l => if l = _ then r else 0, .intro (t.compact.smul x) fun y n =>
    if_neg fun (e : y • (U : Set 𝔾) = x • (U : Set 𝔾)) => n (by rw [← e]; simp [mem_leftCoset_iff]), Set.subset_univ _⟩, by simp,
    fun u k y => by simp [Set.indicator, mul_smul, le k]⟩

theorem isMap_right (m : 𝔾) (c : ∀ u ∈ V', u ∈ V ∧ Commute m u) : (C.fibre R V).IsMap (C.fibre R V') id id fun h y => h (y * m) :=
  isMap_pre (mv := C.mv) (mv' := C.mv) (· * m) (fun g y => mul_assoc (C.l g) y _) (fun h k => by simpa using translate_mem_schwartzOnQuotient k 1 c) _

theorem isMap_fst : (C.cov R act).IsMap (C.fibre R C.V) id Prod.fst id :=
  ⟨fun _ _ => rfl, fun _ _ => .of_comb (by intros; rfl), by intros; ext; simp, fun _ _ _ => id, by simp⟩

theorem isMap_tens (w : Ψ.Valid) {b} (hb : ∀ s, b ∈ Ψ.sub s) : (C.cov R Ψ.act).IsMap (C.tot Ψ) (·, 1) id fun h y => h y • b where
  act _ _ := rfl
  lin _ _ := .of_comb (by intros; ext; simp [add_smul, mul_smul])
  eqv := by intros; ext; simp [w.ρ_one]
  sub s _ h m := mem_sub.2 ⟨comp_mem_schwartzOnQuotient (mem_sub.1 m).1 (· • b) (by simp) fun r _ => Submodule.smul_mem _ r (hb _),
    (mem_sub.1 m).2.imp (by simp) (by simp +contextual [Pi.zero_def])⟩
  null s _ h _ m := mem_null.2 ((mem_null.1 m).imp (by simp) (by simp +contextual))

namespace Valid
variable (v : C.Valid)
include v

theorem act_mem_schwartzOnQuotient (w : Ψ.Valid) (γ) {s} (m : φ ∈ schwartzOnQuotient C.V (Ψ.sub s)) : (C.tot Ψ).ρ γ φ ∈ schwartzOnQuotient C.V (Ψ.sub (s.map (Ψ.act γ.2))) :=
  comp_mem_schwartzOnQuotient (translate_mem_schwartzOnQuotient m _ fun u k => ⟨k, v.comm _ u k⟩) (Ψ.ρ γ.2) (w.lin _).map_zero (w.sub_act _ _)

protected theorem tot (w : Ψ.Valid) : (C.tot Ψ).Valid where
  act_one _ := Prod.ext (v.fib.act_one _) (w.act_one _)
  act_mul _ _ _ := Prod.ext (v.fib.act_mul ..) (w.act_mul ..)
  free _ _ e := Prod.ext (v.fib.free _ _ (congrArg Prod.fst e)) (w.free _ _ (congrArg Prod.snd e))
  lin _ := ⟨fun _ _ => funext fun _ => (w.lin _).map_add _ _, fun _ _ => funext fun _ => (w.lin _).map_smul _ _⟩
  ρ_one _ := by ext; simp [w.ρ_one]
  ρ_mul _ _ _ := by ext; simp [w.ρ_mul, mul_assoc]
  sub_anti t s ne l φ m := mem_sub.2 ⟨comp_mem_schwartzOnQuotient (mem_sub.1 m).1 id rfl (w.sub_anti (by simpa) (List.map_subset _ l)),
    (mem_sub.1 m).2.imp_left (v.fib.admissibleAnti₂ (List.map_subset _ l))⟩
  null_anti t s ne l φ m := mem_null.2 ((mem_null.1 m).imp (v.fib.bd_anti (List.map_subset _ l)) fun k y => w.null_anti (by simpa) (List.map_subset _ l) (k y))
  sub_act γ s φ m := mem_sub.2 ⟨by simpa [comp_def] using v.act_mem_schwartzOnQuotient w γ (mem_sub.1 m).1,
    (mem_sub.1 m).2.imp (fun k => by simpa [comp_def] using v.fib.admissibleAct γ.1 _ k) (by rintro rfl; exact funext fun _ => (w.lin _).map_zero)⟩
  null_act γ s φ m := mem_null.2 ((mem_null.1 m).imp (fun k => by simpa [comp_def] using v.fib.bd_act γ.1 _ k)
    fun k y => by simpa [comp_def] using w.null_act γ.2 _ _ (k _))

protected theorem fibre : (C.fibre R V).Valid := Fn.valid_sys v.fib C.stable

section
variable (w : (triv R act).Valid)
include w

protected theorem cov : (C.cov R act).Valid := (v.tot w).res _ (Prod.mk_left_injective 1)

theorem isMap_deck (γ : Γ) : (C.cov R act).IsMap (C.cov R act) id ((C.tot (triv R act)).act (1, γ)) ((C.tot (triv R act)).ρ (1, γ)) :=
  ⟨by simp [-tot_act, ← (v.tot w).act_mul], fun _ _ => .of_comb (by intros; rfl), by intros; ext; simp [mul_assoc], fun s _ => (v.tot w).sub_act _ s,
    fun s _ a _ => (v.tot w).null_act _ s a⟩

omit v in
theorem _root_.ArtinAllFields.Zeta.ZetaThetaLift.CorrespondenceFibre₃.isMap_at (j : J) : (C.fibre R C.V).IsMap (C.cov R act) id (·, j) id :=
  ⟨fun _ _ => Prod.ext rfl (w.act_one j).symm, fun _ _ => .of_comb (by intros; rfl), by intros; ext; simp, by simp [comp_def], by simp [comp_def]⟩

theorem bounds {s : List J} (ne : s ≠ []) {x : (C.cov R act).Ch} (m : x ∈ Sys.car _ s) (deg : x ∈ DifferentialGrading.X e) (cl : d x = 0)
    (k : ∃ y, d y = Sys.map _ (C.fibre R C.V) Prod.fst id x) : Bounds (Sys.car _ s) e x := by
  obtain ⟨j, hj⟩ := s.exists_mem_of_ne_nil ne
  obtain ⟨y, k⟩ := k
  obtain ⟨z, hz⟩ := (isMap_fst.htpy_retract (isMap_at w j) (v.cov w) (fun _ => rfl) fun t _ a m => ⟨rfl,
    mem_sub.2 ⟨(mem_sub.1 m).1, (mem_sub.1 m).2.imp_left (v.fib.admissibleAnti₂ (by simp [comp_def]))⟩,
    fun m => mem_null.2 ((mem_null.1 m).imp_left (v.fib.bd_anti (by simp [comp_def])))⟩).symm.cycle cl
  rw [Function.comp_apply, ← k, ← ((isMap_at w j).isHom v.fibre (v.cov w)).comm, ← map_add, id] at hz
  rw [hz] at m deg ⊢
  have one : ∀ j, act 1 j = j := w.act_one
  exact (v.cov w).bounds_over (r := fun i => (i.1, if i.2 ∈ s then i.2 else j))
    ⟨by simp [one], fun _ _ => .of_comb (by intros; rfl), by intros; rfl, by simp [comp_def], by simp [comp_def]⟩
    (fun i => by dsimp; split_ifs <;> assumption) (by simp +contextual) m deg

theorem carrier (ex : ∀ n > e, ExactAt (C.fibre R C.V).Ch n) :
    ∃ τ : Representation R Γ (C.cov R act).Ch, (∀ γ, τ γ = Sys.deck _ _ (1, γ)) ∧ (triv R act).IsCarrier τ (Sys.car _) e := by
  obtain ⟨τ, k⟩ := (v.tot w).exists_deck (.inl G Γ) (.snd G Γ) (Prod.mk_left_injective 1)
    (by ext ⟨a, b⟩; simp [Subgroup.mem_prod, eq_comm]) Prod.snd_surjective
  have f := isMap_fst.isHom (v.cov w) v.fibre
  refine ⟨τ, fun γ => (k (1, γ)).1, w, fun _ _ => .of_equiv (Submodule.topEquiv (R := R) (M := R)).symm, (v.cov w).isDifferentialGraded₂, fun γ => (k (1, γ)).2.1, fun _ _ _ => Sys.carrier_mono,
    fun γ s x m => (Submodule.span_le (p := ((C.tot (triv R act)).car (s.map (act γ))).comap (τ γ))).2 ?_ m,
    fun s ne _ n l x m deg cl => v.bounds w ne m deg cl (ex _ (by omega) _ (f.deg deg) (by rw [f.comm, cl, map_zero]))⟩
  rintro _ ⟨t, a, m, rfl⟩
  exact Submodule.subset_span ⟨_, _, List.forall_mem_map.2 fun i k => by exact List.mem_map_of_mem (m i k), ((k (1, γ)).2.2 t a).symm⟩

theorem exists_at {z : (C.fibre R C.V).Ch} (deg : z ∈ DifferentialGrading.X e) (cl : d z = 0) (j : J) :
    ∃ Z : (C.cov R act).Ch, Z ∈ DifferentialGrading.X e ∧ d Z = 0 ∧ Z ∈ Sys.car _ [j] ∧ Sys.map _ _ Prod.fst id Z = z := by
  have m := isMap_at (C := C) w j
  have k := m.isHom v.fibre (v.cov w)
  refine ⟨Sys.map _ _ (·, j) id z, by simpa using k.deg deg, by rw [k.comm, cl, map_zero], ?_⟩
  clear deg cl
  induction z using Sys.Ch.ind' with
  | zero => simp
  | add x y a b => simp only [map_add, a.2, b.2, add_mem a.1 b.1, and_self]
  | of s ne a ha =>
    rw [m.map_of ha, isMap_fst.map_of (m.sub s ne a ha)]
    exact ⟨Submodule.subset_span ⟨s.map (·, j), a, List.forall_mem_map.2 (by simp), rfl⟩, by simp [comp_def]⟩

theorem fst_deck (γ : Γ) (x : (C.cov R act).Ch) : (C.cov R act).map (C.fibre R C.V) Prod.fst id (Sys.deck _ _ (1, γ) x) =
    (C.fibre R C.V).map _ id (fun h y => h (y * C.r γ)) (Sys.map _ _ Prod.fst id x) := by
  rw [Sys.deck, ZetaThetaLift.map_map isMap_fst (v.isMap_deck w γ), ZetaThetaLift.map_map (isMap_right _ fun u k => ⟨k, v.comm γ u k⟩) isMap_fst]
  refine congrArg₂ (fun π f => Sys.map _ (C.fibre R C.V) π f x) ?_ ?_ <;> ext <;> simp [v.fib.act_one]

theorem exists_loc (ex : ∀ n > e, ExactAt (C.fibre R C.V).Ch n) {z : (C.fibre R C.V).Ch} (deg : z ∈ DifferentialGrading.X e) (cl : d z = 0)
    (inv : ∀ γ, ∃ y, Sys.map _ _ id (fun h y => h (y * C.r γ)) z = z + d y) :
    ∃ F, C.IsLoc (R := R) act e F ∧ (∀ s, d (F s) = cob F s) ∧ ∀ j, ∃ y, Sys.map _ _ Prod.fst id (F [j]) = z + d y := by
  obtain ⟨τ, hτ, c⟩ := v.carrier w ex
  choose Z deg cl mem hZ using v.exists_at w deg cl
  replace deg j (a : R) := c.isDG.smul_mem a (deg j)
  replace mem j (a : R) := Submodule.smul_mem _ a (mem j)
  refine (c.exists_lift (fun j a => a • Z j) (fun j a _ => ⟨mem j a, deg j a, by simp [cl]⟩) ?_ (fun γ j a _ => ?_) fun i j a _ => ?_).elim fun F ⟨l, k⟩ =>
    ⟨(F · 1), ⟨l.nil 1, (l.deg · 1 trivial), (l.mem · 1 trivial), fun γ s => hτ γ ▸ l.eqv γ s 1 trivial⟩, (l.closed · 1 trivial), fun j => ?_⟩
  · intros; exact ⟨0, by simp [add_smul, mul_smul]⟩
  · obtain ⟨y, e⟩ := inv γ
    exact v.bounds w (by simp) (sub_mem (mem _ a) (c.eqv γ [j] _ (mem j a))) (sub_mem (deg _ a) (by simpa using (c.hom γ).deg (deg j a)))
      (by simp [(c.hom γ).comm, cl]) ⟨-(a • y), by simp [hτ, v.fst_deck w, hZ, e]⟩
  · exact v.bounds w (by simp) (sub_mem (Sys.carrier_mono (by simp) (mem _ a)) (Sys.carrier_mono (by simp) (mem _ a))) (sub_mem (deg _ a) (deg _ a))
      (by simp [cl]) ⟨0, by simp [hZ]⟩
  · obtain ⟨y, -, -, e⟩ := k j 1 trivial
    exact ⟨Sys.map _ _ Prod.fst id y, by rw [(isMap_fst.isHom (v.cov w) v.fibre).comm, e]; simp [hZ]⟩

theorem exists_lift {D good f} (hf : C.𝔉.IsFund D C.lat good f) (le : C.V ≤ U) (t : Kron.IsTest .univ (U : Set 𝔾)) (gd : ∀ a : 𝔾, a • (U : Set 𝔾) ∈ good)
    (fin : ∃ T : Finset 𝔾, ∀ a, ∃ γ, ∃ u ∈ U, C.l γ * a * u ∈ T) (r : R) : ∃ F, C.IsLift act D F ∧
      ∀ j, ∃ y, Sys.map _ (C.fibre R C.V) Prod.fst id (F [j]) = C.𝔉.cls f (· • (U : Set 𝔾)) (Sys.of _) (fun _ : 𝔾 => r) + d y := by
  have so := C.soft (R := R) le t.isOpen gd
  have se := isSection le t fin r
  obtain ⟨deg, cl⟩ := hf.d_cls so se
  have inv {V' : Subgroup 𝔾} (m : 𝔾) (c : ∀ u ∈ V', u ∈ C.V ∧ Commute m u) := fun x hx => (cls_pre (R := R) (S := schwartzOnQuotient C.V ⊤) (S' := schwartzOnQuotient V' ⊤) (mv := C.mv) (mv' := C.mv)
    (· * m) (fun γ y => mul_assoc (C.l γ) y m) (fun h k => by simpa using translate_mem_schwartzOnQuotient k 1 c) hf.toIsFam so (C.soft (fun u k => le (c u k).1) t.isOpen gd) se (x := x) hx).2
  obtain ⟨F, l, cl, k⟩ := v.exists_loc w (fun _ => hf.exactAt so) deg cl fun γ => inv (V' := C.V) (C.r γ) (fun u k => ⟨k, v.comm γ u k⟩) _ ⟨0, by simp⟩
  refine ⟨F, ⟨l, cl, fun j m => ?_⟩, k⟩
  choose y e using fun m => inv (V' := ⊥) m (by simp) _ (k j)
  simp only [fun m => ZetaThetaLift.map_map (isMap_right (R := R) (C := C) (V' := ⊥) m (by simp)) (isMap_fst (act := act)), id] at e
  have e₁ := e 1
  simp only [mul_one] at e₁
  exact ⟨y m - y 1, by rw [e m, Function.id_def, e₁]; simp⟩

end

variable (w : Ψ.Valid) (k : ∀ s, Ψ.sub s = 𝒮) {F F' : List J → (C.cov R Ψ.act).Ch}
include w k

theorem isCo_real (l : C.IsLoc Ψ.act e F) : Ψ.IsCo fun s b => Sys.map _ (C.tot Ψ) id (fun h y => h y • b) (F s) := by
  have T {s b} (m : b ∈ Ψ.sub s) := isMap_tens (C := C) w (b := b) fun _ => by rwa [k] at m ⊢
  refine .of_comb w (by simp [l.nil]) fun s _ γ r a b x c => ?_
  have D := v.isMap_deck (valid_triv w) γ
  rw [l.eqv]
  refine Sys.linearMap_eq_of_mem_car (Φ₀ := C.tot (triv R Ψ.act)) (Sys.map _ (C.tot Ψ) _ _ ∘ₗ Sys.map _ (C.cov R Ψ.act) _ _)
    (r • (C.cov R Ψ.act).map (C.tot Ψ) id (fun h y => h y • a) + (C.cov R Ψ.act).map (C.tot Ψ) id fun h y => h y • b) (l.mem s) fun t h _ ne o m => ?_
  rw [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.smul_apply, D.map_of m, (T (c.mem w)).map_of (D.sub t ne h m), (T c.left).map_of m, (T c.right).map_of m]
  obtain ⟨z, z₁, z₂, rfl⟩ := c.eq
  simp only [List.map_id]
  exact (Sys.isCo_of _).comb (v.tot w) (γ := (1, γ)) ⟨(T c.left).sub t ne h m, (T c.right).sub t ne h m, _, (T z₁).sub t ne h m,
    mem_null.2 (.inr fun y => Submodule.smul_mem _ _ (w.null_anti (by simpa) (by rw [List.map_id]; exact List.forall_mem_map.2 o) z₂)),
    by ext; simp [(w.lin γ).map_add, (w.lin γ).map_smul, smul_comm r]⟩ (by simp)

theorem real_of (l : C.IsLoc Ψ.act e F) {s b} (m : b ∈ Ψ.sub s) : C.real Ψ F (Ψ.of s b) = Sys.map _ _ id (fun h y => h y • b) (F s) :=
  (v.isCo_real w k l).desc_of m

theorem isHom_tens {s b} (m : b ∈ Ψ.sub s) : IsHom 0 ((C.cov R Ψ.act).map (C.tot Ψ) id fun h y => h y • b) :=
  (isMap_tens w fun _ => by rwa [k] at m ⊢).isHom (v.cov (valid_triv w)) (v.tot w)

theorem isHom_real (l : C.IsLift Ψ.act e F) : IsHom e (C.real Ψ F) := (v.isCo_real w k l.toIsLoc).isHom w
  (fun s b m => by simpa using (v.isHom_tens w k m).deg (l.deg s)) fun s _ b m => by rw [(v.isHom_tens w k m).comm, l.closed, map_cob]

theorem htpy_real (ex : ∀ n > e, ExactAt (C.fibre R C.V).Ch n) (l : C.IsLoc Ψ.act e F) (l' : C.IsLoc Ψ.act e F') (cl : ∀ s, d (F s) = cob F s)
    (cl' : ∀ s, d (F' s) = cob F' s) (eq : ∀ j, ∃ y, d y = Sys.map _ (C.fibre R C.V) Prod.fst id (F [j] - F' [j])) : Htpy R e (C.real Ψ F) (C.real Ψ F') := by
  obtain ⟨τ, hτ, c⟩ := v.carrier (valid_triv w) ex
  have L {F} (l : C.IsLoc (R := R) Ψ.act e F) (cl : ∀ s, d (F s) = cob F s) : (triv R Ψ.act).IsLift τ (Sys.car _) e fun s a => a • F s :=
    ⟨⟨by simp [l.nil], fun _ => .of_comb (by simp [add_smul, mul_smul]), fun s a _ => c.isDG.smul_mem a (l.deg s), fun s a _ => Submodule.smul_mem _ a (l.mem s),
      fun γ s a _ => by rw [map_smul, hτ, ← l.eqv]; rfl⟩, by simp [cl, ArtinSoluble.Z.K.cob_smul]⟩
  replace L := (L l cl).sub (L l' cl')
  obtain ⟨T, a, b⟩ := c.exists_null L fun j a m => v.bounds (valid_triv w) (by simp) (L.mem _ a m) (by simpa using L.deg _ a m) (by simp [cl, cl', cob, l.nil, l'.nil])
    (let ⟨y, e⟩ := eq j; ⟨a • y, by simp [e, smul_sub]⟩)
  have t : C.IsLoc Ψ.act (e + 1) (T · 1) := ⟨a.nil 1, (a.deg · 1 trivial), (a.mem · 1 trivial), fun γ s => hτ γ ▸ a.eqv γ s 1 trivial⟩
  refine Sys.htpy_of_gen (C.real Ψ (T · 1)) (fun s x m => ?_) fun s _ x m => ?_ <;> rw [v.real_of w k t m]
  · convert (v.isHom_tens w k m).deg (t.deg s) using 2; ring
  · rw [v.real_of w k l m, v.real_of w k l' m, real, (v.isCo_real w k t).desc_d w m, (v.isHom_tens w k m).comm, ← map_cob, ← map_add, ← b s 1 trivial]; simp

end ArtinAllFields.Zeta.ZetaThetaLift.CorrespondenceFibre₃.Valid
