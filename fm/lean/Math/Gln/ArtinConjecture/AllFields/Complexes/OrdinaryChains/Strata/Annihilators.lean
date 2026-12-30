import Gln.ArtinConjecture.AllFields.Chains.AcyclicCarriers
import Gln.ArtinConjecture.AllFields.Chains.CapProduct
import Gln.ArtinConjecture.AllFields.Chains.Homotopy
noncomputable section
set_option linter.unusedSectionVars false
open scoped Classical
open Function
namespace ArtinAllFields.Cx.FlagStrata
open Ch Sys
open ArtinSoluble.Z.K hiding ExactAt cob
attribute [-simp] Subgroup.coe_subtype
variable {R Γ I A L : Type} [CommRing R] [Group Γ] [AddCommGroup A] [Module R A] {Φ Ψ Θ : Sys R Γ I A} {r c : R}

variable (Φ) in
def ann : Ideal R where
  carrier := {r | ∃ H : Module.End R Φ.Ch, ∀ x, r • x = d (H x) + H (d x)}
  zero_mem' := ⟨0, by simp⟩
  add_mem' := fun ⟨H, h⟩ ⟨K, k⟩ => ⟨H + K, fun x => by simp [add_smul, h, k]; abel⟩
  smul_mem' := fun r _ ⟨H, h⟩ => ⟨r • H, fun x => by simp [mul_smul, h]⟩

theorem htpy_of_mem (v : Φ.Valid) (m : r ∈ ann Φ) : Htpy R 0 (fun x : Φ.Ch => r • x) 0 := by
  obtain ⟨H, h⟩ := m
  have g := v.isDifferentialGraded₂
  obtain ⟨G, e⟩ := g.exists_glue fun n => g.part (n + 1) ∘ₗ H
  refine ⟨G, fun n x m => by rw [e n x m]; exact g.part_mem _ _, ?_⟩
  simp only [Pi.zero_apply, sub_zero]
  refine g.induct (fun n x m => ?_) fun x y a b => by simp only [smul_add, map_add, a, b]; abel
  simpa [e n x m, e _ _ (g.d_mem m), g.d_part, g.part_self m] using congrArg (g.part n) (h x)

theorem mem_of_null (h : ∀ s, s ≠ [] → Φ.sub s ≤ Φ.null s) : r ∈ ann Φ :=
  have : ∀ x : Φ.Ch, x = 0 := Sys.Ch.ind' rfl (fun s n _ m => of_null (h s n m)) (by simp +contextual)
  ⟨0, fun _ => (this _).trans (this _).symm⟩

theorem retract (i : Φ.Ch →ₗ[R] Ψ.Ch) (q : Ψ.Ch →ₗ[R] Φ.Ch) (hi : ∀ x, d (i x) = i (d x)) (hq : ∀ x, d (q x) = q (d x)) (e : ∀ x, q (i x) = c • x) :
    r ∈ ann Ψ → r * c ∈ ann Φ := fun ⟨H, h⟩ => ⟨q ∘ₗ H ∘ₗ i, fun x => by simpa [e, hi, hq, mul_smul] using congrArg q (h (i x))⟩

variable {f : A → A} (m : Φ.IsMap Ψ id id f) (v : Φ.Valid) (w : Ψ.Valid)

include m in
theorem of_range {s b} (hb : b ∈ Ψ.sub s) (h : s ≠ [] → ∃ a ∈ Φ.sub s, f a - b ∈ Ψ.null s) : Ψ.of s b ∈ LinearMap.range (Φ.map Ψ id f) := by
  by_cases n : s = []; simp [n]
  obtain ⟨a, ha, z⟩ := h n
  have k : f a ∈ Ψ.sub s := by simpa using m.sub s n a ha
  exact ⟨_, (m.map_of ha).trans (by simpa [of_null z] using (Ψ.isCo_of.lin s).add _ (sub_mem k hb) _ hb)⟩

include m in
theorem surj (h : ∀ s, s ≠ [] → ∀ b ∈ Ψ.sub s, ∃ a ∈ Φ.sub s, f a = b) : Surjective (Φ.map Ψ id f) := fun x => LinearMap.mem_range.1 <|
  Sys.Ch.ind (fun s b hb => of_range m hb fun n => (h s n b hb).imp (by simp +contextual)) (fun _ _ => add_mem) x

include m v w in
theorem inj (h : ∀ s, s ≠ [] → ∀ a, f a ∈ Ψ.null s → a ∈ Φ.null s) : Injective (Φ.map Ψ id f) := by
  rw [← LinearMap.ker_eq_bot, m.ker v w, Submodule.span_eq_bot]
  rintro _ ⟨s, a, -, z, rfl⟩
  exact of_eq_zero (or_iff_not_imp_left.2 fun n => .inr (h s n a z))

include m v w in
theorem ann_le (h : ∀ s, s ≠ [] → ∀ a, f a ∈ Ψ.null s → a ∈ Φ.null s) (k : ∀ s, s ≠ [] → ∀ b ∈ Ψ.sub s, ∃ a ∈ Φ.sub s, f a = b) : ann Ψ ≤ ann Φ := by
  obtain ⟨E, e⟩ : ∃ E : Φ.Ch ≃ₗ[R] Ψ.Ch, ∀ x, d (E x) = E (d x) := ⟨.ofBijective _ ⟨inj m v w h, surj m k⟩, (m.isHom v w).comm⟩
  exact fun r h => mul_one r ▸ retract E.toLinearMap E.symm.toLinearMap e (E.surjective.forall.2 (by simp [e])) (by simp) h

theorem mul_mem_ann_of_isSES [Module.Projective R Θ.Ch] {i : Φ.Ch →ₗ[R] Ψ.Ch} {q : Ψ.Ch →ₗ[R] Θ.Ch} (s : IsSES i q) (hc : c ∈ ann Φ) :
    (r ∈ ann Θ → r * c ∈ ann Ψ) ∧ (r ∈ ann Ψ → r * c ∈ ann Θ) := by
  obtain ⟨σ, e⟩ := Module.projective_lifting_property q .id s.surj
  replace e (x) : q (σ x) = x := congr($e x)
  have fac {T : Sys R Γ I A} (φ : T.Ch →ₗ[R] Ψ.Ch) (z : ∀ x, q (φ x) = 0) : ∃ ψ : T.Ch →ₗ[R] Φ.Ch, ∀ x, i (ψ x) = φ x := by
    choose ψ h using fun x => (s.exact _).1 (z x)
    exact ⟨⟨⟨ψ, fun _ _ => s.inj (by simp [h])⟩, fun _ _ => s.inj (by simp [h])⟩, h⟩
  obtain ⟨H, h⟩ := hc
  refine ⟨fun ⟨K, k⟩ => ?_, ?_⟩
  · obtain ⟨ψ, a⟩ := fac (r • .id - Ψ.D ∘ₗ σ ∘ₗ K ∘ₗ q - σ ∘ₗ K ∘ₗ q ∘ₗ Ψ.D) fun x => by simp [← s.right, e, k]
    have b (x) : d (ψ x) = ψ (d x) := s.inj (by simp [← s.left, a, s.dd])
    refine ⟨i ∘ₗ H ∘ₗ ψ + c • σ ∘ₗ K ∘ₗ q, fun x => ?_⟩
    have := congrArg i (h (ψ x))
    simp [a, b, s.left] at this ⊢
    linear_combination (norm := module) this
  · obtain ⟨ψ, a⟩ := fac (Ψ.D ∘ₗ σ - σ ∘ₗ Θ.D) fun x => by simp [← s.right, e]
    have dd : ∀ x : Θ.Ch, d (d x) = 0 := s.surj.forall.2 (by simp [s.right, s.dd])
    have b (x) : d (ψ x) = -ψ (d x) := s.inj (by simp [← s.left, a, s.dd, dd])
    refine retract (c • σ - i ∘ₗ H ∘ₗ ψ) q (fun x => ?_) s.right fun x => by simp [e, s.exact]
    have := congrArg i (h (ψ x))
    simp [a, b, s.left] at this ⊢
    linear_combination (norm := module) this

section
variable [MulAction Γ L] [MulAction Γ I] (lab : I →[Γ] L) (l : L)

scoped instance instMulActionSubtypeMemSubgroupStabilizerEqCoeMulActionHomId : MulAction (MulAction.stabilizer Γ l) {i // lab i = l} where
  smul γ i := ⟨γ.1 • i.1, by rw [map_smul, i.2]; exact γ.2⟩
  one_smul i := Subtype.ext (one_smul Γ i.1)
  mul_smul a b i := Subtype.ext (mul_smul a.1 b.1 i.1)

variable (Φ) in
def at' : Sys R (MulAction.stabilizer Γ l) {i // lab i = l} A := ⟨(· • ·), (Φ.ρ ·), fun t => Φ.sub (t.map Subtype.val), fun t => Φ.null (t.map Subtype.val)⟩

variable (ac : Φ.act = (· • ·))
include ac

theorem list_at (γ) (t : List _) : (t.map ((at' Φ lab l).act γ)).map Subtype.val = (t.map Subtype.val).map (Φ.act γ) := by
  rw [List.map_map, List.map_map, ac]; rfl

include v

theorem valid_at : (at' Φ lab l).Valid :=
  ⟨one_smul _, mul_smul, fun γ i e => Subtype.ext (v.free γ i (by rw [ac]; exact congrArg Subtype.val e)), fun _ => v.lin _, v.ρ_one, fun _ _ => v.ρ_mul _ _,
    fun _ _ n h => v.sub_anti (mt List.map_eq_nil_iff.1 n) (List.map_subset _ h), fun _ _ n h => v.null_anti (mt List.map_eq_nil_iff.1 n) (List.map_subset _ h),
    fun γ s a m => (congrArg Φ.sub (list_at lab l ac γ s)).ge (v.sub_act γ _ a m), fun γ s a m => (congrArg Φ.null (list_at lab l ac γ s)).ge (v.null_act γ _ a m)⟩

theorem shapiro (one : ∀ i s, Φ.sub (i :: s) ≠ ⊥ → ∀ j ∈ i :: s, lab j = lab i) (h : ∀ l, r ∈ ann (at' Φ lab l)) : r ∈ ann Φ := by
  have loc (l : L) : ∃ θ : List I → A → Φ.Ch, (∀ s a, s = [] ∨ a ∈ Φ.null s → θ s a = 0) ∧ (∀ s, LinOn (Φ.sub s) (θ s)) ∧
      ∀ s, (∀ i ∈ s, lab i = l) → ∀ a ∈ Φ.sub s, r • Φ.of s a = d (θ s a) + cob (θ · a) s ∧ ∀ γ, γ • l = l → θ (s.map (Φ.act γ)) (Φ.ρ γ a) = θ s a := by
    obtain ⟨H, h⟩ := h l
    have w := valid_at v lab l ac
    have m : (at' Φ lab l).IsMap Φ Subtype.val Subtype.val id :=
      ⟨fun _ _ => by rw [ac]; rfl, fun _ _ => .of_comb fun _ _ _ _ _ => rfl, fun _ _ _ _ _ => rfl, fun _ _ _ => id, fun _ _ _ _ => id⟩
    obtain ⟨θ, e, z⟩ : ∃ θ : List I → A → Φ.Ch, (∀ t : List _, θ (t.map Subtype.val) = fun a => (at' Φ lab l).map Φ Subtype.val id (H (of _ t a))) ∧
        ∀ s, (∃ t : List {i // lab i = l}, t.map Subtype.val = s) ∨ θ s = 0 :=
      ⟨extend (List.map Subtype.val) (fun t a => (at' Φ lab l).map Φ Subtype.val id (H (of _ t a))) 0, Subtype.val_injective.list_map.extend_apply _ _, fun s => or_iff_not_imp_left.2 (extend_apply' _ _ s)⟩
    refine ⟨θ, fun s a k => ?_, fun s => ?_, fun s k a ha => ?_⟩
    · obtain ⟨t, rfl⟩ | z := z s
      · simp only [e, of_eq_zero (Φ := at' Φ lab l) (k.imp List.map_eq_nil_iff.1 .inr), map_zero]
      · exact congrFun z a
    · obtain ⟨t, rfl⟩ | z := z s
      · rw [e]; exact (((isCo_of _).post H).post _).lin t
      · exact .of_comb (by simp [z])
    obtain ⟨t, rfl⟩ : ∃ t : List {i // lab i = l}, t.map Subtype.val = s := CanLift.prf s k
    refine ⟨?_, fun γ g => by simp only [← list_at lab l ac ⟨γ, g⟩, e]; rw [← w.of_act ⟨γ, g⟩ (s := t) ha]; rfl⟩
    have := congrArg ((at' Φ lab l).map Φ Subtype.val id) (h (of _ t a))
    rw [map_smul, m.map_of ha, map_add, ← (m.isHom w v).comm, w.d_of ha, map_cob, map_cob] at this
    simp only [cob_map, e]; exact this
  choose θ zero lin H using loc
  obtain ⟨fr, hf⟩ : ∃ fr : L → Γ, ∀ (γ : Γ) l, fr (γ • l) • γ • l = fr l • l := by
    choose fr h using fun l : L => MulAction.mem_orbit_iff.1 (Quotient.mk_out (s := MulAction.orbitRel Γ L) l)
    exact ⟨fr, fun γ l => by rw [h, h]; exact congrArg _ (Quotient.sound ⟨γ, rfl⟩)⟩
  obtain ⟨η, nil, e⟩ : ∃ η : List I → A → Φ.Ch, (∀ a, η [] a = 0) ∧
      ∀ i s a, η (i :: s) a = θ (fr (lab i) • lab i) ((i :: s).map (Φ.act (fr (lab i)))) (Φ.ρ (fr (lab i)) a) :=
    ⟨fun s a => s.head?.elim 0 fun i => θ (fr (lab i) • lab i) (s.map (Φ.act (fr (lab i)))) (Φ.ρ (fr (lab i)) a), fun _ => rfl, fun _ _ _ => rfl⟩
  have null : ∀ s, ∀ a ∈ Φ.null s, η s a = 0 := by rintro (_ | _) a m; exacts [nil a, (e ..).trans (zero _ _ _ (.inr (v.null_act _ _ _ m)))]
  have z (s) := null s 0 (zero_mem _)
  replace one {i s a} (m : a ∈ Φ.sub (i :: s)) (n : a ≠ 0) := one i s fun e => n (e.le m)
  replace H {i s a} (m : a ∈ Φ.sub (i :: s)) (n : a ≠ 0) := H (fr (lab i) • lab i) ((i :: s).map (Φ.act (fr (lab i))))
    (List.forall_mem_map.2 fun j k => by simp [ac, one m n j k]) _ (v.sub_act _ _ _ m)
  have co : Φ.IsCo η := by
    refine ⟨nil, fun s => .of_comb fun r a ha b hb => ?_, fun s a _ => null s a, fun γ s a m _ => ?_⟩ <;> obtain _ | ⟨i, s⟩ := s
    · simp [nil]
    · rw [e, e, e, (v.lin _).map_add, (v.lin _).map_smul, (lin _ _).comb r (v.sub_act _ _ _ ha) (v.sub_act _ _ _ hb)]
    · simp [nil]
    obtain rfl | n := eq_or_ne a 0; rw [(v.lin γ).map_zero, z, z]
    rw [e, ← (H m n).2 (fr (γ • lab i) * γ * (fr (lab i))⁻¹) (by simp [mul_smul, hf]), List.map_cons, e, ← List.map_cons,
      show lab (Φ.act γ i) = γ • lab i by simp [ac]]
    simp only [hf, v.list_mul, ← v.ρ_mul, inv_mul_cancel_right]
  refine ⟨Φ.desc η, Sys.Ch.ind (fun s a m => ?_) fun x y a b => by simp only [smul_add, map_add, a, b]; abel⟩
  obtain _ | ⟨i, s⟩ := s; simp
  obtain rfl | n := eq_or_ne a 0; simp
  rw [co.desc_d v m, co.desc_of m, ← v.of_act (fr (lab i)) m, (H m n).1, e, cob_map]
  refine congrArg _ (cob_congr ?_)
  rintro (_ | ⟨j, t⟩) le -
  · exact (zero _ _ _ (.inl rfl)).trans (nil a).symm
  · rw [e, one m n j (le (by simp))]
end

variable (Φ) in
def eigen (Δ : Subgroup Γ) [Δ.Normal] : Set R :=
  {r | ∃ z : Γ, (∀ γ : Γ, Commute (z : Γ ⧸ Δ) γ) ∧ ∀ x, d x = 0 → ∃ y, d y = Φ.deck Δ.subtype z x - (r + 1) • x}

include v in
theorem cover (Δ : Subgroup Γ) [Δ.Normal] (null : ∀ s, Φ.null s = ⊥) (pr : ∀ s, Module.Projective R (Φ.sub s)) {g : ℕ}
    (ex : ∀ n : ℤ, n ≠ g → ExactAt (Φ.res Δ.subtype).Ch n) : eigen Φ Δ ⊆ ann Φ := by
  have w := v.res Δ.subtype Δ.subtype_injective
  obtain ⟨τ, hτ⟩ := v.exists_deck Δ.subtype (QuotientGroup.mk' Δ) Δ.subtype_injective (by simp) (QuotientGroup.mk'_surjective Δ)
  simp only [QuotientGroup.mk'_apply] at hτ
  choose deck hom τof using hτ
  let σ : Representation R Γ _ := τ.comp (QuotientGroup.mk' Δ)
  have bd {n} {x : (Φ.res Δ.subtype).Ch} (m : x ∈ DifferentialGrading.X n) (h : ∃ y, d y = x) : Bounds (⊤ : Submodule R _) n x :=
    (w.isDifferentialGraded₂.exists_homog m h).imp fun _ h => ⟨trivial, h⟩
  have C : Φ.IsCarrier σ (fun _ => ⊤) g := ⟨v, fun s _ => pr s, w.isDifferentialGraded₂, hom, by simp, by simp, fun _ _ _ n l x _ m c => bd m (ex n l.ne' x m c)⟩
  have m : (Φ.res Δ.subtype).IsMap Φ Subtype.val id id :=
    ⟨fun _ _ => rfl, fun _ _ => .of_comb fun _ _ _ _ _ => rfl, fun _ _ _ _ _ => rfl, by simp, by simp⟩
  obtain ⟨q, qd, qo⟩ : ∃ q : (Φ.res Δ.subtype).Ch →ₗ[R] Φ.Ch, (∀ x, d (q x) = q (d x)) ∧ ∀ s, ∀ a ∈ Φ.sub s, q (of _ s a) = Φ.of s a :=
    ⟨_, (m.isHom w v).comm, fun s a k => by simpa using m.map_of k⟩
  have qτ (γ : Γ) : ∀ x, q (τ γ x) = q x :=
    Sys.Ch.ind (fun s a m => by rw [τof, qo _ _ m, qo _ _ (v.sub_act γ s a m), v.of_act γ m]) fun x y a b => by simp only [map_add, a, b]
  have op : ∀ r ∈ eigen Φ Δ, ∃ φ : Module.End R (Φ.res Δ.subtype).Ch, (∀ x, d (φ x) = φ (d x)) ∧ (∀ x, q (φ x) = -r • q x) ∧
      (∀ x, d x = 0 → ∃ y, d y = φ x) ∧ ∀ {e F}, Φ.IsLocal σ (fun _ => ⊤) e F → Φ.IsLocal σ (fun _ => ⊤) e fun s a => φ (F s a) := by
    refine fun r ⟨z, c, h⟩ => ⟨τ z - (r + 1) • 1, by simp [(hom z).comm], by simp [qτ, add_smul], by rw [deck]; exact h, fun l => ?_⟩
    have c (γ x) : τ z (σ γ x) = σ γ (τ z x) := congr($(((c γ).map τ).eq) x)
    exact ⟨by simp [l.nil], fun s => .of_comb fun r a ha b hb => by rw [(l.lin s).comb r ha hb, map_add, map_smul],
      fun s a m => AddSubgroup.sub_mem _ (by simpa using (hom z).deg (l.deg s a m)) (w.isDifferentialGraded₂.smul_mem _ (l.deg s a m)), by simp, fun γ s a m => by simp [l.eqv γ s a m, c]⟩
  refine fun r hr => (ann Φ).neg_mem_iff.1 ?_
  obtain ⟨ψ, ψd, ψq, ψb, ψl⟩ := op r hr
  have F : Φ.IsLocal σ (fun _ => ⊤) 0 (of _) := ⟨fun _ => of_nil, (Φ.res Δ.subtype).isCo_of.lin, fun _ _ _ => of_mem (by omega), by simp, fun γ s a _ => (τof γ s a).symm⟩
  have cyc {H n s a} (l : Φ.IsLocal σ (fun _ => ⊤) (0 + 1) H) (sol : Φ.Solves (-1) (Φ.res Δ.subtype).of H n) (e : s.length = n + 1) (m : a ∈ Φ.sub s) :
      d ((Φ.res Δ.subtype).of s a + (-1 : ℤ) • cob (H · a) s) = 0 := by
    rw [map_add, map_zsmul, map_cob, cob_congr (c' := fun t => (Φ.res Δ.subtype).of t a + (-1 : ℤ) • cob (H · a) t) fun t u _ => ?_]
    · rw [w.d_of m, cob_add, cob_smul]; simp
    · by_cases z : t = []; simp [z, l.nil]; exact sol t (by omega) a (v.sub_anti z u m)
  have low : ∀ n ≤ g, ∃ H, Φ.IsLocal σ (fun _ => ⊤) (0 + 1) H ∧ Φ.Solves (-1) (Φ.res Δ.subtype).of H n := by
    intro n le
    induction n with
    | zero => exact ⟨_, .zero, fun s l a _ => by simp [show s = [] by simpa using l]⟩
    | succ n ih =>
      obtain ⟨H, l, sol⟩ := ih (by omega)
      refine (C.step F l sol fun s e a m => ?_).imp fun _ => And.left
      have k := (F.add ((C.local_cob l).zsmul (-1))).deg s a m
      exact bd k (ex _ (by omega) _ k (cyc l sol e m))
  obtain ⟨H, l, sol⟩ := low g le_rfl
  obtain ⟨H, l, e, -⟩ := C.extend (n := g) (ε := -1) (ψl F) (ψl l) (fun s k a m => by simp only [ψd, sol s k a m, map_add, map_zsmul, map_cob])
    (fun s a m => by simp [ψd, w.d_of m, map_cob]) (by omega) fun s e a m => by
      simpa only [map_add, map_zsmul, map_cob] using bd ((ψl (F.add ((C.local_cob l).zsmul (-1)))).deg s a m) (ψb _ (cyc l sol e m))
  have co : Φ.IsCo fun s a => q (H s a) := ⟨by simp [l.nil], fun s => .of_comb fun r a ha b hb => by rw [(l.lin s).comb r ha hb, map_add, map_smul],
    fun s a _ z => by rw [show a = 0 from (null s).le z, (l.lin s).zero, map_zero], fun γ s a m _ => by rw [l.eqv γ s a m]; exact qτ γ _⟩
  refine ⟨Φ.desc fun s a => q (H s a), Sys.Ch.ind (fun s a m => ?_) fun x y a b => by simp only [smul_add, map_add, a, b]; abel⟩
  rw [co.desc_d v m, co.desc_of m, qd, e s a m]
  simp [ψq, qo s a m, map_cob, mul_smul]

end ArtinAllFields.Cx.FlagStrata
