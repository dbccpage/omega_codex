import Gln.ArtinConjecture.AllFields.Chains.Defs
noncomputable section
open scoped Classical
namespace ArtinAllFields.Ch
open ArtinSoluble.Z.K
variable {R Γ Γ' I J A B M N : Type} [CommRing R] [AddCommGroup M] [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B] [Module R M]

def LinOn.lm {S : Submodule R A} {f : A → M} (h : LinOn S f) : S →ₗ[R] M :=
  ⟨⟨fun a => f a, fun a b => h.add _ a.2 _ b.2⟩, fun r a => h.smul r _ a.2⟩

theorem LinOn.zero {S : Submodule R A} {f : A → M} (h : LinOn S f) : f 0 = 0 := h.lm.map_zero

namespace Sys
variable {Φ : Sys R Γ I A} {Ψ : Sys R Γ' J B} {η : List I → A → M} {s : List I} {a : A}

theorem of_eq_zero (h : s = [] ∨ a ∉ Φ.sub s ∨ a ∈ Φ.null s) : Φ.of s a = 0 :=
  (Submodule.Quotient.mk_eq_zero _).2 (Submodule.subset_span (Rel.zero s a h))

@[simp] theorem of_nil : Φ.of [] a = 0 := of_eq_zero (.inl rfl)
theorem of_null (h : a ∈ Φ.null s) : Φ.of s a = 0 := of_eq_zero (.inr (.inr h))
@[simp] theorem of_zero : Φ.of s 0 = 0 := of_null (zero_mem _)

theorem isCo_of (Φ : Sys R Γ I A) : Φ.IsCo Φ.of where
  nil _ := of_nil
  lin s := ⟨fun a ha b hb => (Submodule.Quotient.eq _).2 (Submodule.subset_span (Rel.add s a b ha hb)),
    fun r a ha => (Submodule.Quotient.eq _).2 (Submodule.subset_span (Rel.smul s a r ha))⟩
  null _ _ _ := of_null
  inv γ s a ha hb := (Submodule.Quotient.eq _).2 (Submodule.subset_span (Rel.inv γ s a ha hb))

@[elab_as_elim] theorem Ch.ind {P : Φ.Ch → Prop} (of : ∀ s, ∀ a ∈ Φ.sub s, P (Φ.of s a)) (add : ∀ x y, P x → P y → P (x + y)) (x : Φ.Ch) : P x := by
  have z : P 0 := by simpa using of [] 0 (zero_mem _)
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective (Submodule.span R {z | Φ.Rel z}) x
  induction x using Finsupp.induction_linear with
  | zero => exact z
  | add x y a b => exact add _ _ a b
  | single y r =>
    rw [← Finsupp.smul_single_one]
    change P (r • Φ.of y.1 y.2)
    by_cases h : y.2 ∈ Φ.sub y.1
    · rw [← (Φ.isCo_of.lin _).smul r _ h]; exact of _ _ (Submodule.smul_mem _ _ h)
    · rwa [of_eq_zero (.inr (.inl h)), smul_zero]

theorem hom_ext {f g : Φ.Ch →ₗ[R] M} (h : ∀ s, s ≠ [] → ∀ a ∈ Φ.sub s, f (Φ.of s a) = g (Φ.of s a)) : f = g := by
  ext x
  induction x using Ch.ind with
  | of s a ha => by_cases e : s = []; simp [e]; exact h s e a ha
  | add x y a b => simp [a, b]

theorem IsCo.desc_of (h : Φ.IsCo η) (ha : a ∈ Φ.sub s) : Φ.desc η (Φ.of s a) = η s a := by
  have ex : ∃ f : Φ.Ch →ₗ[R] M, ∀ s, ∀ a ∈ Φ.sub s, f (Φ.of s a) = η s a := by
    let f := Finsupp.linearCombination R fun y : List I × A => if y.2 ∈ Φ.sub y.1 then η y.1 y.2 else 0
    refine ⟨(Submodule.span R {z | Φ.Rel z}).liftQ f (Submodule.span_le.2 ?_), fun s a ha => ?_⟩
    · rintro _ (⟨s, a, k⟩ | ⟨s, a, b, ha, hb⟩ | ⟨s, a, r, ha⟩ | ⟨γ, s, a, ha, hb⟩)
      · simp only [f, SetLike.mem_coe, LinearMap.mem_ker, Finsupp.linearCombination_single, one_smul, ite_eq_right_iff]
        intro ha
        rcases k with rfl | k | k; exacts [h.nil _, (k ha).elim, h.null _ _ ha k]
      · simp [f, ha, hb, add_mem ha hb, (h.lin s).add a ha b hb]
      · simp [f, ha, Submodule.smul_mem _ r ha, (h.lin s).smul r a ha]
      · simp [f, ha, hb, h.inv γ s a ha hb]
    · change f (.single _ 1) = _; simp [f, ha]
  rw [desc, dif_pos ex]; exact ex.choose_spec s a ha

def D (Φ : Sys R Γ I A) : Φ.Ch →ₗ[R] Φ.Ch := Φ.desc fun s a => cob (Φ.of · a) s

@[simp] theorem D_apply (x : Φ.Ch) : Φ.D x = d x := rfl
@[simp] theorem d_smul (r : R) (x : Φ.Ch) : d (r • x) = r • d x := Φ.D.map_smul r x

theorem of_mem {n : ℤ} (l : (s.length : ℤ) = n + 1) : Φ.of s a ∈ DifferentialGrading.X n := by
  by_cases h : a ∈ Φ.sub s
  · exact AddSubgroup.subset_closure ⟨s, a, h, l, rfl⟩
  · rw [of_eq_zero (.inr (.inl h))]; exact zero_mem _

omit [Module R M] in
theorem mem_of_deg {F : Type} [FunLike F Φ.Ch M] [AddMonoidHomClass F Φ.Ch M] (f : F) {S : AddSubgroup M} {n : ℤ}
    (h : ∀ s, ∀ a ∈ Φ.sub s, (s.length : ℤ) = n + 1 → f (Φ.of s a) ∈ S) {x} (hx : x ∈ DifferentialGrading.X n) : f x ∈ S :=
  (AddSubgroup.closure_le (S.comap (f : Φ.Ch →+ M))).2 (by rintro _ ⟨s, a, ha, l, rfl⟩; exact h s a ha l) hx

def scale (Φ : Sys R Γ I A) (u : ℤ → R) : Φ.Ch →ₗ[R] Φ.Ch := Φ.desc fun s a => u (s.length - 1) • Φ.of s a

theorem scale_apply (u : ℤ → R) {n x} (hx : x ∈ DifferentialGrading.X n) : Φ.scale u x = u n • x := by
  have h := Φ.isCo_of
  have k : Φ.IsCo fun s a => u (s.length - 1) • Φ.of s a := ⟨by simp, fun s => ⟨fun a ha b hb => by simp [(h.lin s).add a ha b hb],
    fun r a ha => by rw [(h.lin s).smul r a ha, smul_comm]⟩, fun s a _ z => by simp [of_null z], fun γ s a ha hb => by simp [h.inv γ s a ha hb]⟩
  exact sub_eq_zero.1 (mem_of_deg (S := ⊥) (Φ.scale u - u n • LinearMap.id) (fun s a ha l => by simp [scale, k.desc_of ha, l]) hx)

variable {q : Γ → Γ'} {π : I → J} {f : A → B}

theorem IsMap.isCo (h : Φ.IsMap Ψ q π f) {η : List J → B → M} (k : Ψ.IsCo η) : Φ.IsCo fun s a => η (s.map π) (f a) := by
  refine ⟨fun _ => k.nil _, fun s => ⟨fun a ha b hb => ?_, fun r a ha => ?_⟩, fun s a ha z => ?_, fun γ s a ha hb => ?_⟩ <;>
    (by_cases e : s = []; simp [e, k.nil])
  · rw [(h.lin s e).add a ha b hb, (k.lin _).add _ (h.sub s e a ha) _ (h.sub s e b hb)]
  · rw [(h.lin s e).smul r a ha, (k.lin _).smul _ _ (h.sub s e a ha)]
  · exact k.null _ _ (h.sub s e a ha) (h.null s e a ha z)
  · rw [h.eqv γ s e a ha, ← k.inv (q γ) _ _ (h.sub s e a ha)]; simp [Function.comp_def, h.act]
    simpa [Function.comp_def, h.act, h.eqv γ s e a ha] using h.sub _ (by simpa using e) _ hb

theorem IsMap.map_of (h : Φ.IsMap Ψ q π f) (ha : a ∈ Φ.sub s) : Φ.map Ψ π f (Φ.of s a) = Ψ.of (s.map π) (f a) :=
  (h.isCo Ψ.isCo_of).desc_of ha

variable [Group Γ]

theorem IsCo.cob (v : Φ.Valid) (h : Φ.IsCo η) : Φ.IsCo fun s a => cob (η · a) s := by
  refine ⟨fun _ => rfl, fun s => ⟨fun a ha b hb => .trans ?_ cob_add, fun r a ha => .trans ?_ (cob_smul r)⟩,
    fun s a ha z => .trans ?_ (cob_zero (s := s)), fun γ s a ha _ => (cob_map _ _ _).trans ?_⟩ <;>
    (refine cob_congr fun t u _ => ?_; by_cases e : t = []; simp [e, h.nil])
  · exact (h.lin t).add a (v.sub_anti e u ha) b (v.sub_anti e u hb)
  · exact (h.lin t).smul r a (v.sub_anti e u ha)
  · exact h.null t a (v.sub_anti e u ha) (v.null_anti e u z)
  · exact h.inv γ t a (v.sub_anti e u ha) (v.sub_act _ _ _ (v.sub_anti e u ha))

theorem Valid.d_of (v : Φ.Valid) (ha : a ∈ Φ.sub s) : d (Φ.of s a) = cob (Φ.of · a) s := (Φ.isCo_of.cob v).desc_of ha

theorem IsCo.desc_d (v : Φ.Valid) (h : Φ.IsCo η) (ha : a ∈ Φ.sub s) : Φ.desc η (d (Φ.of s a)) = ArtinSoluble.Z.K.cob (η · a) s := by
  rw [v.d_of ha, map_cob]
  refine cob_congr fun t u _ => ?_
  by_cases e : t = []; simp [e, h.nil]; exact h.desc_of (v.sub_anti e u ha)

theorem Valid.isDifferentialGraded₂ (v : Φ.Valid) : IsDifferentialGraded R Φ.Ch where
  d_smul := d_smul
  smul_mem r n x := mem_of_deg (r • LinearMap.id : Φ.Ch →ₗ[R] Φ.Ch) fun s a ha l => by
    rw [LinearMap.smul_apply, LinearMap.id_apply, ← (Φ.isCo_of.lin s).smul r a ha]; exact of_mem l
  dd := LinearMap.congr_fun (hom_ext (f := Φ.D ∘ₗ Φ.D) (g := 0) fun s _ a ha => ((Φ.isCo_of.cob v).desc_d v ha).trans cob_cob)
  d_mem := mem_of_deg (d (M := Φ.Ch)) fun s a ha l => by rw [v.d_of ha]; exact cob_mem fun t _ e => of_mem (by omega)
  neg n l := eq_bot_iff.2 fun x => mem_of_deg (AddMonoidHom.id Φ.Ch) fun s a _ e => by simp [List.eq_nil_of_length_eq_zero (l := s) (by omega)]
  internal := by
    constructor
    · have k (n : ℤ) (z : DirectSum ℤ fun n => DifferentialGrading.X (M := Φ.Ch) n) :
          Φ.scale (fun i => if i = n then 1 else 0) (DirectSum.coeAddMonoidHom (DifferentialGrading.X (M := Φ.Ch)) z) = z n := by
        induction z using DirectSum.induction_on with
        | zero => simp
        | add x y a b => simp [a, b]
        | of i x =>
          rw [DirectSum.coeAddMonoidHom_of, scale_apply _ x.2, DirectSum.coe_of_apply]; split_ifs <;> simp
      exact fun x y e => DFinsupp.ext fun n => Subtype.ext ((k n x).symm.trans (e ▸ k n y))
    · intro x
      induction x using Ch.ind with
      | of s a _ => exact ⟨_, DirectSum.coeAddMonoidHom_of (DifferentialGrading.X (M := Φ.Ch)) (s.length - 1) ⟨_, of_mem (by simp)⟩⟩
      | add x y a b => obtain ⟨x, rfl⟩ := a; obtain ⟨y, rfl⟩ := b; exact ⟨x + y, map_add _ _ _⟩

theorem IsCo.isHom [DifferentialGrading M] (v : Φ.Valid) (h : Φ.IsCo η) {e : ℤ} (deg : ∀ s, ∀ a ∈ Φ.sub s, η s a ∈ DifferentialGrading.X (s.length - 1 + e))
    (cl : ∀ s, s ≠ [] → ∀ a ∈ Φ.sub s, d (η s a) = ArtinSoluble.Z.K.cob (η · a) s) : IsHom e (Φ.desc η) where
  deg n x := mem_of_deg _ fun s a ha l => by simpa [h.desc_of ha, l] using deg s a ha
  comm x := by
    induction x using Ch.ind with
    | of s a ha => by_cases e : s = []; simp [e]; rw [h.desc_d v ha, h.desc_of ha, cl s e a ha]
    | add x y a b => simp [a, b]

theorem IsMap.isHom [Group Γ'] (h : Φ.IsMap Ψ q π f) (v : Φ.Valid) (w : Ψ.Valid) : IsHom 0 (Φ.map Ψ π f) :=
  (h.isCo Ψ.isCo_of).isHom v (fun _ _ _ => of_mem (by simp)) fun s e a ha => by rw [w.d_of (h.sub s e a ha), cob_map]

theorem Valid.res [Group Γ'] (v : Φ.Valid) (ι : Γ' →* Γ) (inj : Function.Injective ι) : (Φ.res ι).Valid :=
  ⟨by simp [v.act_one], by simp [v.act_mul], fun _ i h => inj (by simpa using v.free _ i h), fun _ => v.lin _, by simp [v.ρ_one],
    by simp [v.ρ_mul], v.sub_anti, v.null_anti, fun _ => v.sub_act _, fun _ => v.null_act _⟩

end ArtinAllFields.Ch.Sys
