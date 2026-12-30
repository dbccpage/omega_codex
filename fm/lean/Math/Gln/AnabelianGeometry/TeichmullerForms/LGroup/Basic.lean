import Gln.AnabelianGeometry.TeichmullerForms.LGroup.Defs

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.HyperbolicCurveLGroup
open Function SurfaceGroup

variable {G H L P Q : Type} [Group G] [Group H] [Group L] [Group P] [TopologicalSpace P]
  [Group Q] [TopologicalSpace Q] {g n N M : ℕ}

namespace Aut

instance instContinuousMapClass : ContinuousMapClass (Aut P) P P := ⟨fun (α : P ≃ₜ* P) => α.continuous⟩

@[ext] theorem ext {α β : Aut P} (h : ∀ x, α x = β x) : α = β := DFunLike.ext _ _ h

@[simp] theorem mul_apply (α β : Aut P) (x : P) : (α * β) x = α (β x) := rfl

@[simp] theorem one_apply (x : P) : (1 : Aut P) x = x := rfl

@[simp] theorem inv_apply_self (α : Aut P) (x : P) : α⁻¹ (α x) = x := congr($(inv_mul_cancel α) x)

@[simp] theorem apply_inv_self (α : Aut P) (x : P) : α (α⁻¹ x) = x := congr($(mul_inv_cancel α) x)

def hom (α : Aut P) : P →ₜ* P := ⟨.mk' α (map_mul α), map_continuous α⟩

@[simp] theorem coe_hom (α : Aut P) : ⇑α.hom = α := rfl

def ofBijective [CompactSpace P] [T2Space P] (f : P →ₜ* P) (h : Bijective f) : Aut P :=
  ⟨.ofBijective f h, f.continuous,
    Continuous.continuous_symm_of_equiv_compact_to_t2 (f := .ofBijective f h) f.continuous⟩

@[simp] theorem coe_ofBijective [CompactSpace P] [T2Space P] (f : P →ₜ* P) (h : Bijective f) :
    ⇑(ofBijective f h) = f := rfl

theorem continuous_iff {X : Type} [TopologicalSpace X] {f : X → Aut P} :
    Continuous f ↔ ∀ x, Continuous fun s => f s x := continuous_induced_rng.trans continuous_pi_iff

@[fun_prop] theorem continuous_apply (x : P) : Continuous fun α : Aut P => α x :=
  continuous_iff.1 continuous_id x

end Aut

section inner
variable [IsTopologicalGroup P]

@[simp] theorem innerAut_apply (γ x : P) : inn γ x = γ * x * γ⁻¹ := rfl

@[simp] theorem innerAut_inv_apply (γ x : P) : (inn γ)⁻¹ x = γ⁻¹ * x * γ := rfl

theorem conj_innerAut (α : Aut P) (γ : P) : α * inn γ * α⁻¹ = inn (α γ) := by ext; simp

@[fun_prop] theorem continuous_innerAut : Continuous (inn (P := P)) :=
  Aut.continuous_iff.2 fun x => show Continuous fun γ => γ * x * γ⁻¹ by fun_prop

@[fun_prop] theorem continuous_outer : Continuous (outer (P := P)) := continuous_quotient_mk'

theorem outer_surjective : Surjective (outer (P := P)) := QuotientGroup.mk'_surjective _

@[simp] theorem outer_innerAut (γ : P) : outer (inn γ) = 1 := (QuotientGroup.eq_one_iff _).2 ⟨γ, rfl⟩

theorem outer_eq_outer {α β : Aut P} : outer α = outer β ↔ ∃ γ, α = inn γ * β :=
  QuotientGroup.eq_iff_div_mem.trans (exists_congr fun _ => eq_div_iff_mul_eq'.trans eq_comm)

end inner

namespace SurfaceGroup

instance instFG : Group.FG (SurfaceGroup g n) :=
  Group.fg_of_surjective (G' := SurfaceGroup g n) (PresentedGroup.mk_surjective _)

@[simp] theorem lift_a (u v : Fin g → G) (w : Fin n → G) (h) (i) : lift u v w h (a i) = u i :=
  PresentedGroup.toGroup.of _

@[simp] theorem lift_b (u v : Fin g → G) (w : Fin n → G) (h) (i) : lift u v w h (b i) = v i :=
  PresentedGroup.toGroup.of _

@[simp] theorem lift_c (u v : Fin g → G) (w : Fin n → G) (h) (i) : lift u v w h (c i) = w i :=
  PresentedGroup.toGroup.of _

@[ext] theorem hom_ext {f f' : SurfaceGroup g n →* G} (ha : ∀ i, f (a i) = f' (a i))
    (hb : ∀ i, f (b i) = f' (b i)) (hc : ∀ i, f (c i) = f' (c i)) : f = f' :=
  PresentedGroup.ext (Sum.rec ha (Sum.rec hb hc))

theorem mem_of_generators (S : Subgroup (SurfaceGroup g n)) (ha : ∀ i, a i ∈ S) (hb : ∀ i, b i ∈ S)
    (hc : ∀ i, c i ∈ S) (x : SurfaceGroup g n) : x ∈ S :=
  PresentedGroup.generated_by _ S (Sum.rec ha (Sum.rec hb hc)) x

theorem surfaceWord_succ (u v : Fin g → G) (w : Fin (n + 1) → G) :
    AnabelianReciprocityLaw.surfaceWord u v w = AnabelianReciprocityLaw.surfaceWord u v (fun i : Fin n => w i.castSucc) * w (.last n) := by
  simp only [AnabelianReciprocityLaw.surfaceWord, List.ofFn_succ' w, List.prod_concat, mul_assoc]

@[simp] theorem fill_a (h : n ≤ N) (i : Fin g) : fill h (a i) = a i := lift_a ..

@[simp] theorem fill_b (h : n ≤ N) (i : Fin g) : fill h (b i) = b i := lift_b ..

@[simp] theorem fill_c (h : n ≤ N) (i : Fin N) :
    fill (g := g) h (c i) = if hi : i.1 < n then c ⟨i, hi⟩ else 1 := lift_c ..

@[simp] theorem fill_self (h : n ≤ n) : fill (g := g) h = .id _ := by ext <;> simp

@[simp] theorem fill_comp (h : n ≤ N) (h' : N ≤ M) : (fill (g := g) h).comp (fill h') = fill (h.trans h') := by
  ext i
  · simp
  · simp
  · by_cases hi : i.1 < N
    · simp [hi]
    · simp [hi, show ¬ i.1 < n by omega]

@[simp] theorem fill_fill (h : n ≤ N) (h' : N ≤ M) (x : SurfaceGroup g M) :
    fill h (fill h' x) = fill (h.trans h') x := congr($(fill_comp h h') x)

theorem fill_surjective (h : n ≤ N) : Surjective (fill (g := g) h) :=
  mem_of_generators (fill h).range (fun i => ⟨a i, by simp⟩) (fun i => ⟨b i, by simp⟩)
    fun i => ⟨c (i.castLE h), by simp⟩

end SurfaceGroup

theorem denseRange_η : DenseRange (η (G := G)) := ProfiniteGrp.ProfiniteCompletion.denseRange (.of G)

theorem Completion.ext {X : Type} [TopologicalSpace X] [T2Space X] {f f' : Completion G → X}
    (h : ∀ x, f (η x) = f' (η x)) (hf : Continuous f := by fun_prop) (hf' : Continuous f' := by fun_prop) :
    ∀ x, f x = f' x := congrFun (denseRange_η.equalizer hf hf' (funext h))

@[ext 1100] theorem ProSurface.hom_ext [T2Space P] {f f' : ProSurface g n →ₜ* P}
    (ha : ∀ i, f (η (a i)) = f' (η (a i))) (hb : ∀ i, f (η (b i)) = f' (η (b i)))
    (hc : ∀ i, f (η (c i)) = f' (η (c i))) : f = f' :=
  DFunLike.ext _ _ <| Completion.ext fun x =>
    congr($(SurfaceGroup.hom_ext (f := f.1.comp η) (f' := f'.1.comp η) ha hb hc) x)

theorem Tripod.c_two : (c 2 : SurfaceGroup 0 3) = (c 0 * c 1)⁻¹ :=
  eq_inv_of_mul_eq_one_right (by simpa [AnabelianReciprocityLaw.surfaceWord, mul_assoc] using relation (g := 0) (n := 3))

theorem Tripod.hom_ext [T2Space P] {f f' : Tripod →ₜ* P} (hx : f (η (c 0)) = f' (η (c 0)))
    (hy : f (η (c 1)) = f' (η (c 1))) : f = f' :=
  ProSurface.hom_ext (by simp) (by simp) fun i => by fin_cases i <;> simp [Tripod.c_two, hx, hy]

variable [IsTopologicalGroup P] [CompactSpace P] [TotallyDisconnectedSpace P]
  [IsTopologicalGroup Q] [CompactSpace Q] [TotallyDisconnectedSpace Q]
  {F : Type} [FunLike F P Q] [MonoidHomClass F P Q] [ContinuousMapClass F P Q]

@[simp] theorem Completion.lift_η (f : G →* P) (x : G) : Completion.lift f (η x) = f x :=
  congr($(ProfiniteGrp.ProfiniteCompletion.lift_eta (P := .of P) (GrpCat.ofHom f)).hom x)

@[simp] theorem hat_η (f : G →* H) (x : G) : hat f (η x) = η (f x) := Completion.lift_η ..

@[simp] theorem hat_id : ∀ x : Completion G, hat (.id G) x = x := Completion.ext (by simp)

@[simp] theorem hat_hat (f : H →* L) (f' : G →* H) : ∀ x, hat f (hat f' x) = hat (f.comp f') x :=
  Completion.ext (by simp)

theorem hat_surjective {f : G →* H} (hf : Surjective f) : Surjective (hat f) := fun y =>
  denseRange_η.induction_on (p := (· ∈ Set.range (hat f))) y
    (isCompact_range (map_continuous _)).isClosed (hf.forall.2 fun x => ⟨η x, hat_η f x⟩)

def hatAut : MulAut G →* Aut (Completion G) :=
  .mk' (fun f => .ofBijective (hat f.toMonoidHom) (bijective_iff_has_inverse.2
    ⟨hat f.symm.toMonoidHom, Completion.ext (by simp), Completion.ext (by simp)⟩))
    fun _ _ => Aut.ext (Completion.ext (by simp))

@[simp] theorem hatAut_η (f : MulAut G) (x : G) : hatAut f (η x) = η (f x) := hat_η ..

@[simp] theorem hatAut_conj (γ : G) : hatAut (MulAut.conj γ) = inn (η γ) :=
  Aut.ext (Completion.ext (by simp))

@[simp] theorem power_η (u : P) (k : Multiplicative ℤ) : power u (η k) = u ^ k.toAdd := Completion.lift_η ..

@[simp] theorem map_power (f : F) (u : P) : ∀ m, f (power u m) = power (f u) m :=
  Completion.ext (by simp)

@[simp] theorem word_x (u v : P) : word u v (η (c 0)) = u := by simp [word]

@[simp] theorem word_y (u v : P) : word u v (η (c 1)) = v := by simp [word]

@[simp] theorem map_word (f : F) (u v : P) (w : Tripod) : f (word u v w) = word (f u) (f v) w :=
  congr($(Tripod.hom_ext (f := .comp ⟨.mk' f (map_mul f), map_continuous f⟩ (word u v))
    (f' := word (f u) (f v)) ((congrArg f (word_x u v)).trans (word_x ..).symm)
    ((congrArg f (word_y u v)).trans (word_y ..).symm)) w)

@[simp] theorem word_self (w : Tripod) : word (η (c 0)) (η (c 1)) w = w :=
  congr($(Tripod.hom_ext (f := word (η (c 0)) (η (c 1))) (f' := .id _) (word_x ..) (word_y ..)) w)

end MainClauses.AnabelianReciprocity.Forms.HyperbolicCurveLGroup
