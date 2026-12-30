import Gln.ArtinConjecture.AllFields.Chains.FundamentalChainDefs
import Gln.ArtinConjecture.AllFields.Chains.Index
noncomputable section
open scoped Classical
open Function
namespace ArtinAllFields.Ch.Cut
variable {Γ Γ' I J M N : Type} [Group Γ] [Group Γ'] [AddCommGroup M] [AddCommGroup N]

section
variable (𝔉 : Fib Γ I) (𝔊 : Fib Γ' J) (ρ : Representation ℤ Γ M) (σ : Representation ℤ Γ' N)

abbrev sy : Sys ℤ Γ I M := 𝔉.sys (fun γ => ρ γ) ⊤
def C : Type := (sy 𝔉 ρ).Ch
instance : AddCommGroup (C 𝔉 ρ) := inferInstanceAs (AddCommGroup (sy 𝔉 ρ).Ch)
instance : DifferentialGrading (C 𝔉 ρ) := ⟨DifferentialGrading.d (M := (sy 𝔉 ρ).Ch), DifferentialGrading.X (M := (sy 𝔉 ρ).Ch)⟩

variable {𝔉 ρ} in
theorem mem_sub {s a} : a ∈ (sy 𝔉 ρ).sub s ↔ 𝔉.ok s ∨ a = 0 := by by_cases h : 𝔉.ok s <;> simp [h]
variable {𝔉 ρ} in
theorem mem_null {s a} : a ∈ (sy 𝔉 ρ).null s ↔ 𝔉.bd s ∨ a = 0 := by by_cases h : 𝔉.bd s <;> simp [h]

def gen (s : List I) : M →+ C 𝔉 ρ := .mk' ((sy 𝔉 ρ).of s) fun a b => by
  by_cases h : 𝔉.ok s
  · exact ((sy 𝔉 ρ).isCo_of.lin s).add a (mem_sub.2 (.inl h)) b (mem_sub.2 (.inl h))
  · have this (a) : (sy 𝔉 ρ).of s a = 0 := Sys.of_eq_zero (by rw [mem_sub, mem_null]; tauto)
    rw [this, this, this]; exact (add_zero (0 : C 𝔉 ρ)).symm

def lift (η : List I → M → N) : C 𝔉 ρ →+ N := ((sy 𝔉 ρ).desc η).toAddMonoidHom

structure IsInvariantCochain₄ (η : List I → M → N) : Prop where
  nil : ∀ a, η [] a = 0
  add : ∀ s, 𝔉.ok s → ∀ a b, η s (a + b) = η s a + η s b
  bd : ∀ s, 𝔉.ok s → 𝔉.bd s → ∀ a, η s a = 0
  inv : ∀ s, 𝔉.ok s → ∀ γ a, η (s.map (𝔉.act γ)) (ρ γ a) = η s a

structure Mor (q : Γ → Γ') (π : I → J) : Prop where
  act : ∀ γ i, π (𝔉.act γ i) = 𝔊.act (q γ) (π i)
  ok : ∀ s, s ≠ [] → 𝔉.ok s → 𝔊.ok (s.map π)
  bd : ∀ s, s ≠ [] → 𝔉.ok s → 𝔉.bd s → 𝔊.bd (s.map π)

def Eqv (q : Γ → Γ') (f : M →+ N) : Prop := ∀ γ a, f (ρ γ a) = σ (q γ) (f a)

def mp (π : I → J) (f : M →+ N) : C 𝔉 ρ →+ C 𝔊 σ := ((sy 𝔉 ρ).map (sy 𝔊 σ) π f).toAddMonoidHom

structure Near (f g : I → I) : Prop where
  left : ∀ γ i, f (𝔉.act γ i) = 𝔉.act γ (f i)
  right : ∀ γ i, g (𝔉.act γ i) = 𝔉.act γ (g i)
  ok : ∀ s, s ≠ [] → 𝔉.ok s → 𝔉.ok (s.map f ++ s.map g)
  bd : ∀ s, s ≠ [] → 𝔉.ok s → 𝔉.bd s → 𝔉.bd (s.map f ++ s.map g)

end
variable {𝔉 : Fib Γ I} {𝔊 : Fib Γ' J} {ρ : Representation ℤ Γ M} {σ : Representation ℤ Γ' N} {s : List I} {a : M} {n : ℤ} {x y : C 𝔉 ρ}
  {q : Γ → Γ'} {π : I → J} {f : M →+ N}

theorem admissible_map_act_iff (v : 𝔉.Valid) {γ} : 𝔉.ok (s.map (𝔉.act γ)) ↔ 𝔉.ok s :=
  ⟨fun h => by simpa [comp_def, ← v.act_mul, v.act_one] using v.admissibleAct γ⁻¹ _ h, v.admissibleAct _ _⟩

theorem bd_act (v : 𝔉.Valid) {γ} : 𝔉.bd (s.map (𝔉.act γ)) ↔ 𝔉.bd s :=
  ⟨fun h => by simpa [comp_def, ← v.act_mul, v.act_one] using v.bd_act γ⁻¹ _ h, v.bd_act _ _⟩

theorem valid (v : 𝔉.Valid) (ρ : Representation ℤ Γ M) : (sy 𝔉 ρ).Valid :=
  ⟨v.act_one, v.act_mul, v.free, fun γ => (ρ γ).isLinear, by simp, by simp,
    fun _ _ _ u _ h => mem_sub.2 ((mem_sub.1 h).imp_left (v.admissibleAnti₂ u)), fun _ _ _ u _ h => mem_null.2 ((mem_null.1 h).imp_left (v.bd_anti u)),
    fun γ s _ h => mem_sub.2 ((mem_sub.1 h).imp (v.admissibleAct γ s) (by simp +contextual)),
    fun γ s _ h => mem_null.2 ((mem_null.1 h).imp (v.bd_act γ s) (by simp +contextual))⟩

theorem gen_eq_zero (h : s = [] ∨ ¬ 𝔉.ok s ∨ 𝔉.bd s) : gen 𝔉 ρ s a = 0 := Sys.of_eq_zero (by rw [mem_sub, mem_null]; tauto)
@[simp] theorem gen_nil : gen 𝔉 ρ [] a = 0 := gen_eq_zero (.inl rfl)
theorem gen_bd (h : 𝔉.bd s) : gen 𝔉 ρ s a = 0 := gen_eq_zero (.inr (.inr h))
theorem gen_not (h : ¬ 𝔉.ok s) : gen 𝔉 ρ s a = 0 := gen_eq_zero (.inr (.inl h))
theorem gen_mem (l : (s.length : ℤ) = n + 1) : gen 𝔉 ρ s a ∈ DifferentialGrading.X n := Sys.of_mem l
theorem d_gen (v : 𝔉.Valid) (h : 𝔉.ok s) : d (gen 𝔉 ρ s a) = cob (gen 𝔉 ρ · a) s := (valid v ρ).d_of (mem_sub.2 (.inl h))
theorem dd (v : 𝔉.Valid) (x : C 𝔉 ρ) : d (d x) = 0 := (valid v ρ).isDifferentialGraded₂.dd x
theorem d_mem (v : 𝔉.Valid) (h : x ∈ DifferentialGrading.X n) : d x ∈ DifferentialGrading.X (n - 1) := (valid v ρ).isDifferentialGraded₂.d_mem h

theorem gen_act (v : 𝔉.Valid) (γ s a) : gen 𝔉 ρ (List.map (𝔉.act γ) s) (ρ γ a) = gen 𝔉 ρ s a := by
  by_cases h : 𝔉.ok s
  · exact (sy 𝔉 ρ).isCo_of.inv γ s a (mem_sub.2 (.inl h)) (mem_sub.2 (.inl (v.admissibleAct _ _ h)))
  · rw [gen_not h, gen_not (mt (admissible_map_act_iff v).1 h)]

@[elab_as_elim] theorem C.ind {P : C 𝔉 ρ → Prop} (zero : P 0) (gen : ∀ s a, s ≠ [] → 𝔉.ok s → ¬ 𝔉.bd s → P (gen 𝔉 ρ s a))
    (add : ∀ x y, P x → P y → P (x + y)) (x : C 𝔉 ρ) : P x := by
  refine Sys.Ch.ind (P := P) (fun s a _ => ?_) add x
  change P (Cut.gen 𝔉 ρ s a)
  by_cases h : s = [] ∨ ¬ 𝔉.ok s ∨ 𝔉.bd s
  · rwa [gen_eq_zero h]
  · apply gen <;> tauto

theorem deg_ind (f : C 𝔉 ρ →+ N) {S : AddSubgroup N} (h : ∀ s a, 𝔉.ok s → (s.length : ℤ) = n + 1 → f (gen 𝔉 ρ s a) ∈ S) (hx : x ∈ DifferentialGrading.X n) :
    f x ∈ S := by
  refine (AddSubgroup.closure_le (S.comap f)).2 ?_ hx
  rintro _ ⟨s, a, -, l, rfl⟩
  change f (gen 𝔉 ρ s a) ∈ S
  by_cases o : 𝔉.ok s; exact h s a o l; simp [gen_not o]

theorem IsInvariantCochain₄.lift_gen {η : List I → M → N} (h : IsInvariantCochain₄ 𝔉 ρ η) (o : 𝔉.ok s) : lift 𝔉 ρ (fun s a => if 𝔉.ok s then η s a else 0) (gen 𝔉 ρ s a) = η s a := by
  let e (s) : M →+ N := .mk' (fun a => if 𝔉.ok s then η s a else 0) fun a b => by split_ifs with o; exact h.add s o a b; simp
  have k : (sy 𝔉 ρ).IsCo fun s => e s := by
    refine ⟨by simp [e, h.nil], fun s => ⟨by simp, by simp⟩, fun s a _ z => ?_, fun γ s a h1 h2 => ?_⟩
    · rcases mem_null.1 z with z | rfl; exact ite_eq_right_iff.2 fun o => h.bd s o z a; simp
    · rcases mem_sub.1 h1 with o | rfl; swap; simp
      rcases mem_sub.1 h2 with o' | z
      · exact (if_pos o').trans ((h.inv s o γ a).trans (if_pos o).symm)
      · obtain rfl : a = 0 := by simpa using congrArg (ρ γ⁻¹) z
        simp
  exact (k.desc_of (mem_sub.2 (.inl o))).trans (if_pos o)

theorem IsInvariantCochain₄.exists {η : List I → M → N} (h : IsInvariantCochain₄ 𝔉 ρ η) : ∃ f : C 𝔉 ρ →+ N, ∀ s, 𝔉.ok s → ∀ a, f (gen 𝔉 ρ s a) = η s a :=
  ⟨_, fun _ o _ => h.lift_gen o⟩

def sc (u : ℤ → ℤ) : C 𝔉 ρ →+ C 𝔉 ρ := ((sy 𝔉 ρ).scale u).toAddMonoidHom
def pr (n : ℤ) : C 𝔉 ρ →+ C 𝔉 ρ := sc fun i => if i = n then 1 else 0

theorem sc_apply (u : ℤ → ℤ) (h : x ∈ DifferentialGrading.X n) : sc u x = u n • x := Sys.scale_apply u h
theorem sc_gen (u : ℤ → ℤ) : sc u (gen 𝔉 ρ s a) = u (s.length - 1) • gen 𝔉 ρ s a := sc_apply u (gen_mem (by simp))
theorem proj_apply_of_mem_grading {k} (h : x ∈ DifferentialGrading.X k) : pr n x = if k = n then x else 0 := by simp [pr, sc_apply _ h]
theorem proj_eq_self_of_mem_grading (h : x ∈ DifferentialGrading.X n) : pr n x = x := by simp [proj_apply_of_mem_grading h]
theorem pr_gen_eq_ite : pr n (gen 𝔉 ρ s a) = if (s.length - 1 : ℤ) = n then gen 𝔉 ρ s a else 0 := proj_apply_of_mem_grading (gen_mem (by simp))

theorem proj_mem₂ (x : C 𝔉 ρ) : pr n x ∈ DifferentialGrading.X n := by
  induction x using C.ind with
  | zero => simp
  | gen s a => rw [pr_gen_eq_ite]; split_ifs; exacts [gen_mem (by omega), zero_mem _]
  | add x y a b => simpa using add_mem a b

theorem sc_d (v : 𝔉.Valid) (u) (x : C 𝔉 ρ) : sc u (d x) = d (sc (fun i => u (i - 1)) x) := by
  induction x using C.ind with
  | gen s a => rw [sc_gen, sc_apply u (d_mem v (gen_mem (n := s.length - 1) (by simp))), map_zsmul]
  | _ => simp [*]

theorem proj_d (v : 𝔉.Valid) (x : C 𝔉 ρ) : pr n (d x) = d (pr (n + 1) x) := by simp only [pr, sc_d v, sub_eq_iff_eq_add]

theorem exists_deg (v : 𝔉.Valid) (h : d y ∈ DifferentialGrading.X n) : ∃ y' ∈ DifferentialGrading.X (n + 1), d y' = d y := ⟨_, proj_mem₂ y, by rw [← proj_d v, proj_eq_self_of_mem_grading h]⟩

namespace Mor
variable (m : Mor 𝔉 𝔊 q π) (e : Eqv ρ σ q f)
include m e

theorem isMap : (sy 𝔉 ρ).IsMap (sy 𝔊 σ) q π f := by
  refine ⟨m.act, fun _ _ => ⟨by simp, by simp⟩, fun γ _ _ a _ => e γ a, fun s n a => ?_, fun s n a => ?_⟩ <;>
    simp only [mem_sub, mem_null] <;> rintro (o | rfl) <;> try (simp; done)
  · exact .inl (m.ok s n o)
  · exact Or.imp (m.bd s n o) (by simp +contextual)

theorem gen (o : 𝔉.ok s) : mp 𝔉 𝔊 ρ σ π f (gen 𝔉 ρ s a) = gen 𝔊 σ (s.map π) (f a) := (m.isMap e).map_of (mem_sub.2 (.inl o))

theorem comm (v : 𝔉.Valid) (w : 𝔊.Valid) (x) : d (mp 𝔉 𝔊 ρ σ π f x) = mp 𝔉 𝔊 ρ σ π f (d x) :=
  ((m.isMap e).isHom (valid v ρ) (valid w σ)).comm x

theorem sc (u x) : sc u (mp 𝔉 𝔊 ρ σ π f x) = mp 𝔉 𝔊 ρ σ π f (sc u x) := by
  induction x using C.ind <;> simp [m.gen e, sc_gen, *]

theorem pr (x) : pr n (mp 𝔉 𝔊 ρ σ π f x) = mp 𝔉 𝔊 ρ σ π f (pr n x) := m.sc e _ x
theorem mem (h : x ∈ DifferentialGrading.X n) : mp 𝔉 𝔊 ρ σ π f x ∈ DifferentialGrading.X n := by rw [← proj_eq_self_of_mem_grading h, ← m.pr e]; exact proj_mem₂ _

end Mor

omit [Group Γ] in
theorem Mor.refl (𝔉 : Fib Γ I) : Mor 𝔉 𝔉 id id := by constructor <;> simp
theorem Eqv.refl (ρ : Representation ℤ Γ M) : Eqv ρ ρ id (.id M) := fun _ _ => rfl

theorem Mor.ker {𝔊 : Fib Γ I} {σ : Representation ℤ Γ N} (m : Mor 𝔉 𝔊 id id) (e : Eqv ρ σ id f) (v : 𝔉.Valid) (w : 𝔊.Valid)
    (S : AddSubgroup (C 𝔉 ρ)) (h1 : ∀ s a, 𝔉.ok s → 𝔊.bd s → Cut.gen 𝔉 ρ s a ∈ S) (h2 : ∀ s a, f a = 0 → Cut.gen 𝔉 ρ s a ∈ S)
    (z : mp 𝔉 𝔊 ρ σ id f x = 0) : x ∈ S := by
  let S' : Submodule ℤ (sy 𝔉 ρ).Ch := S.toIntSubmodule
  refine (Submodule.span_le (p := S')).2 ?_ (((m.isMap e).ker (valid v ρ) (valid w σ)).le z)
  rintro _ ⟨s, a, ha, z, rfl⟩
  rcases mem_sub.1 ha with o | rfl
  exacts [(mem_null.1 z).elim (h1 s a o) (h2 s a), h2 s 0 f.map_zero]

theorem mp_id (x : C 𝔉 ρ) : mp 𝔉 𝔉 ρ ρ id (.id M) x = x := by
  induction x using C.ind <;> simp [(Mor.refl 𝔉).gen (.refl ρ), *]

namespace Near
variable {f g : I → I} (h : Near 𝔉 f g) (v : 𝔉.Valid)
include h v

theorem fst : Mor 𝔉 𝔉 id f := ⟨h.left, fun s n o => v.admissibleAnti₂ (by simp) (h.ok s n o), fun s n o b => v.bd_anti (by simp) (h.bd s n o b)⟩
theorem snd : Mor 𝔉 𝔉 id g := ⟨h.right, fun s n o => v.admissibleAnti₂ (by simp) (h.ok s n o), fun s n o b => v.bd_anti (by simp) (h.bd s n o b)⟩

theorem htpy (cl : d x = 0) : ∃ y, mp 𝔉 𝔉 ρ ρ f (.id M) x = mp 𝔉 𝔉 ρ ρ g (.id M) x + d y := by
  obtain ⟨H, -, e⟩ := ((h.fst v).isMap (.refl ρ)).prism ((h.snd v).isMap (.refl ρ)) (valid v ρ) (valid v ρ) fun s n a => by
    have := h.ok s n; have := h.bd s n
    simp only [mem_sub, mem_null, AddMonoidHom.id_apply]; tauto
  let H' : C 𝔉 ρ →+ C 𝔉 ρ := H.toAddMonoidHom
  have e : mp 𝔉 𝔉 ρ ρ f (.id M) x - mp 𝔉 𝔉 ρ ρ g (.id M) x = d (H' x) + H' (d x) := e x
  exact ⟨H' x, by simpa [cl, sub_eq_iff_eq_add'] using e⟩

end Near

abbrev triv : Representation ℤ Γ ℤ := .trivial ℤ Γ ℤ
def Fix (ρ : Representation ℤ Γ M) (a : M) : Prop := ∀ γ, ρ γ a = a

variable (𝔉 ρ) in
abbrev tens (a : M) : C 𝔉 triv →+ C 𝔉 ρ := mp 𝔉 𝔉 triv ρ id (zmultiplesHom M a)

theorem Fix.eqv (h : Fix ρ a) : Eqv triv ρ id (zmultiplesHom M a) := fun γ k => by simp [h γ]
theorem Fix.smul (h : Fix ρ a) (k : ℤ) : Fix ρ (k • a) := fun γ => by simp [h γ]
theorem Fix.sub {b} (h : Fix ρ a) (h' : Fix ρ b) : Fix ρ (a - b) := fun γ => by simp [h γ, h' γ]
theorem Fix.zero : Fix ρ 0 := fun _ => map_zero _
theorem Eqv.triv (q : Γ → Γ') : Eqv triv triv q (.id ℤ) := fun _ _ => rfl

theorem Eqv.gen {σ : Representation ℤ Γ N} (e : Eqv ρ σ id f) : mp 𝔉 𝔉 ρ σ id f (gen 𝔉 ρ s a) = gen 𝔉 σ s (f a) := by
  by_cases o : 𝔉.ok s; simp [(Mor.refl 𝔉).gen e o]; simp [gen_not o]

theorem Fix.tens_smul (h : Fix ρ a) (k : ℤ) (z) : tens 𝔉 ρ (k • a) z = k • tens 𝔉 ρ a z := by
  induction z using C.ind with
  | gen s b => simpa [h.eqv.gen, (h.smul k).eqv.gen] using smul_comm _ _ _
  | _ => simp [*]

theorem Fix.tens_sub {b} (h : Fix ρ a) (h' : Fix ρ b) (z) : tens 𝔉 ρ (a - b) z = tens 𝔉 ρ a z - tens 𝔉 ρ b z := by
  induction z using C.ind <;> simp [h.eqv.gen, h'.eqv.gen, (h.sub h').eqv.gen, smul_sub, add_sub_add_comm, *]

theorem tens_zero (z) : tens 𝔉 ρ 0 z = 0 := by simpa using Fix.zero.tens_smul (𝔉 := 𝔉) (ρ := ρ) 0 z

theorem Mor.tens (m : Mor 𝔉 𝔊 q π) (e : Eqv ρ σ q f) (h : Fix ρ a) (h' : Fix σ (f a)) (z) :
    mp 𝔉 𝔊 ρ σ π f (tens 𝔉 ρ a z) = tens 𝔊 σ (f a) (mp 𝔉 𝔊 triv triv π (.id ℤ) z) := by
  induction z using C.ind <;> simp [h.eqv.gen, h'.eqv.gen, m.gen e, m.gen (.triv q), *]

theorem Fix.d_tens (h : Fix ρ a) (v : 𝔉.Valid) (z) : d (tens 𝔉 ρ a z) = tens 𝔉 ρ a (d z) := (Mor.refl 𝔉).comm h.eqv v v z
theorem Fix.tens_mem (h : Fix ρ a) {z} (m : z ∈ DifferentialGrading.X n) : tens 𝔉 ρ a z ∈ DifferentialGrading.X n := (Mor.refl 𝔉).mem h.eqv m

variable (𝔉) in
structure Dual (D : ℤ) (z : C 𝔉 triv) : Prop where
  valid : 𝔉.Valid
  deg : z ∈ DifferentialGrading.X D
  cl : d z = 0
  exact : ∀ {M : Type} [AddCommGroup M] (ρ : Representation ℤ Γ M), ∀ n > D, ExactAt (C 𝔉 ρ) n
  surj : ∀ {M : Type} [AddCommGroup M] {ρ : Representation ℤ Γ M} (x : C 𝔉 ρ), x ∈ DifferentialGrading.X D → d x = 0 → ∃ a, Fix ρ a ∧ ∃ y, x = tens 𝔉 ρ a z + d y
  inj : ∀ {M : Type} [AddCommGroup M] {ρ : Representation ℤ Γ M} {a}, Fix ρ a → ∀ y, d y = tens 𝔉 ρ a z → a = 0

variable {D : ℤ} {z z' : C 𝔉 triv}

theorem Dual.of_dvd (h : Dual 𝔉 D z) (deg : z' ∈ DifferentialGrading.X D) (cl : d z' = 0) (k : ℤ) (w) (e : z = k • z' + d w) : Dual 𝔉 D z' where
  valid := h.valid
  deg := deg
  cl := cl
  exact := h.exact
  surj {M _ ρ} x m c := by
    obtain ⟨a, ha, y, rfl⟩ := h.surj x m c
    exact ⟨k • a, ha.smul k, tens 𝔉 ρ a w + y, by simp [e, ha.tens_smul, ha.d_tens h.valid, add_assoc]⟩
  inj {M _ ρ a} ha y c := h.inj ha (k • y + tens 𝔉 ρ a w) (by simp [e, c, ha.d_tens h.valid])

theorem Mor.back {σ : Representation ℤ Γ' M} {q' π'} (m : Mor 𝔉 𝔊 q π) (m' : Mor 𝔊 𝔉 q' π') (e : Eqv ρ σ q (.id M)) (e' : Eqv σ ρ q' (.id M))
    (v : 𝔉.Valid) (h : Near 𝔉 id (π' ∘ π)) (cl : d x = 0) : ∃ y, x = mp 𝔊 𝔉 σ ρ π' (.id M) (mp 𝔉 𝔊 ρ σ π (.id M) x) + d y := by
  have this (x) : mp 𝔊 𝔉 σ ρ π' (.id M) (mp 𝔉 𝔊 ρ σ π (.id M) x) = mp 𝔉 𝔉 ρ ρ (π' ∘ π) (.id M) x := by
    induction x using C.ind <;> simp [m.gen e, m'.gen e', m.ok, (h.snd v).gen (.refl ρ), *]
  simpa only [this, mp_id] using h.htpy v cl

theorem Dual.map (h : Dual 𝔉 D z) (w : 𝔊.Valid) (q : Γ ≃* Γ') {π'} (m : Mor 𝔉 𝔊 q π) (m' : Mor 𝔊 𝔉 q.symm π') (l : Near 𝔉 id (π' ∘ π))
    (r : Near 𝔊 id (π ∘ π')) : Dual 𝔊 D (mp 𝔉 𝔊 triv triv π (.id ℤ) z) := by
  have v := h.valid
  have ex {M : Type} [AddCommGroup M] (σ : Representation ℤ Γ' M) : ∃ ρ : Representation ℤ Γ M, Eqv ρ σ q (.id M) ∧ Eqv σ ρ q.symm (.id M) :=
    ⟨σ.comp q.toMonoidHom, fun _ _ => rfl, fun _ _ => by simp⟩
  refine ⟨w, m.mem (.triv _) h.deg, by simp [m.comm (.triv _) v w, h.cl], fun {M _} σ n hn x mx cl => ?_, fun {M _ σ} x mx cl => ?_,
    fun {M _ σ a} ha y c => ?_⟩ <;> obtain ⟨ρ, e, e'⟩ := ex σ
  · obtain ⟨y, hy⟩ := h.exact ρ n hn _ (m'.mem e' mx) (by simp [m'.comm e' w v, cl])
    obtain ⟨u, hu⟩ := m'.back m e' e w r cl
    rw [← hy, ← m.comm e v w, ← map_add] at hu; exact ⟨_, hu.symm⟩
  · obtain ⟨a, ha, y, hy⟩ := h.surj _ (m'.mem e' mx) (by simp [m'.comm e' w v, cl])
    obtain ⟨u, hu⟩ := m'.back m e' e w r cl
    have ha' : Fix σ a := fun γ => (e' γ a).trans (ha _)
    rw [hy, map_add, ← m.comm e v w, add_assoc, ← map_add, m.tens e ha ha'] at hu; exact ⟨a, ha', _, hu⟩
  · have ha' : Fix ρ a := fun γ => (e γ a).trans (ha _)
    obtain ⟨u, hu⟩ := m.back (x := tens 𝔉 ρ a z) m' e e' v l (by simp [ha'.d_tens v, h.cl])
    rw [m.tens e ha' ha, AddMonoidHom.id_apply, ← c, ← m'.comm e' w v, ← map_add] at hu
    exact h.inj ha' _ hu.symm

structure Triple (𝔚 𝔄 ℭ : Fib Γ I) : Prop where
  sub : Mor 𝔚 𝔄 id id
  quo : Mor 𝔄 ℭ id id
  inj : ∀ s, 𝔄.bd s → 𝔚.bd s
  surj : ∀ s, ℭ.ok s → 𝔄.ok s
  zero : ∀ s, 𝔚.ok s → ℭ.bd s
  ker : ∀ s, 𝔄.ok s → ℭ.bd s → 𝔄.bd s ∨ 𝔚.ok s
  acyclic : ∃ f, Relation.ReflTransGen (Near 𝔄) id f ∧ ∀ s, 𝔄.ok s → 𝔄.bd (s.map f)

theorem acyclic (v : 𝔉.Valid) {f} (h : Relation.ReflTransGen (Near 𝔉) id f) (b : ∀ s, 𝔉.ok s → 𝔉.bd (s.map f)) (x : C 𝔉 ρ) (cl : d x = 0) :
    ∃ y, d y = x := by
  obtain ⟨m, y, e⟩ : Mor 𝔉 𝔉 id f ∧ ∃ y, x = mp 𝔉 𝔉 ρ ρ f (.id M) x + d y := by
    clear b
    induction h with
    | refl => exact ⟨.refl _, 0, by simp [mp_id]⟩
    | tail _ n ih =>
      obtain ⟨-, y, e⟩ := ih
      obtain ⟨u, hu⟩ := n.htpy v cl
      exact ⟨n.snd v, u + y, by rwa [map_add, ← add_assoc, ← hu]⟩
  have this (x) : mp 𝔉 𝔉 ρ ρ f (.id M) x = 0 := by clear e; induction x using C.ind <;> simp [m.gen (.refl ρ), gen_bd, *]
  exact ⟨y, by simpa [this] using e.symm⟩

theorem Triple.dual {𝔚 𝔄 ℭ : Fib Γ I} (t : Triple 𝔚 𝔄 ℭ) (vw : 𝔚.Valid) (va : 𝔄.Valid) {z w}
    (h : Dual ℭ (D + 1) (mp 𝔄 ℭ triv triv id (.id ℤ) z)) (deg : w ∈ DifferentialGrading.X D) (e : d z = mp 𝔚 𝔄 triv triv id (.id ℤ) w) : Dual 𝔚 D w := by
  have vc := h.valid
  obtain ⟨f, f1, f2⟩ := t.acyclic
  have inj {M : Type} [AddCommGroup M] (ρ : Representation ℤ Γ M) : Injective (mp 𝔚 𝔄 ρ ρ id (.id M)) :=
    (injective_iff_map_eq_zero _).2 fun x => t.sub.ker (.refl ρ) vw va ⊥ (fun s a _ b => gen_bd (t.inj s b)) (by simp)
  have ker {M : Type} [AddCommGroup M] (ρ : Representation ℤ Γ M) (x) : mp 𝔄 ℭ ρ ρ id (.id M) x = 0 → x ∈ (mp 𝔚 𝔄 ρ ρ id (.id M)).range :=
    t.quo.ker (.refl ρ) va vc _ (fun s a o b => (t.ker s o b).elim (fun b => ⟨0, by simp [gen_bd b]⟩)
      fun o => ⟨gen _ _ s a, by simp [t.sub.gen (.refl ρ) o]⟩) (by rintro s a (rfl : a = 0); exact ⟨0, by simp⟩)
  have surj {M : Type} [AddCommGroup M] (ρ : Representation ℤ Γ M) (x) : x ∈ (mp 𝔄 ℭ ρ ρ id (.id M)).range :=
    C.ind (zero_mem _) (fun s a _ o _ => ⟨gen _ _ s a, by simp [t.quo.gen (.refl ρ) (t.surj s o)]⟩) (fun _ _ => add_mem) x
  have zero {M : Type} [AddCommGroup M] (ρ : Representation ℤ Γ M) (x) : mp 𝔄 ℭ ρ ρ id (.id M) (mp 𝔚 𝔄 ρ ρ id (.id M) x) = 0 := by
    induction x using C.ind with
    | gen s a n o => rw [t.sub.gen (.refl ρ) o, t.quo.gen (.refl ρ) (t.sub.ok s n o)]; simp [gen_bd (t.zero s o)]
    | zero => simp
    | add x y a b => simp [a, b]
  have dt {M : Type} [AddCommGroup M] {ρ : Representation ℤ Γ M} {a} (ha : Fix ρ a) : d (tens 𝔄 ρ a z) = mp 𝔚 𝔄 ρ ρ id (.id M) (tens 𝔚 ρ a w) := by
    rw [ha.d_tens va, e, t.sub.tens (.refl ρ) ha ha]; rfl
  have key {M : Type} [AddCommGroup M] {ρ : Representation ℤ Γ M} {n} (x : C 𝔚 ρ) (m : x ∈ DifferentialGrading.X n) (cl : d x = 0) :
      ∃ u : C ℭ ρ, u ∈ DifferentialGrading.X (n + 1) ∧ d u = 0 ∧ ∀ a, Fix ρ a → ∀ y, u = tens ℭ ρ a (mp 𝔄 ℭ triv triv id (.id ℤ) z) + d y →
        ∃ y, x = tens 𝔚 ρ a w + d y := by
    obtain ⟨u', hu'⟩ := Cut.acyclic va f1 f2 (mp 𝔚 𝔄 ρ ρ id (.id M) x) (by simp [t.sub.comm (.refl ρ) vw va, cl])
    obtain ⟨u, mu, hu⟩ := exists_deg va (hu' ▸ t.sub.mem (.refl ρ) m)
    refine ⟨_, t.quo.mem (.refl ρ) mu, by rw [t.quo.comm (.refl ρ) va vc, hu, hu', zero], fun a ha y hy => ?_⟩
    obtain ⟨y, rfl⟩ := surj ρ y
    obtain ⟨k, hk⟩ := ker ρ (u - (tens 𝔄 ρ a z + d y)) (by simp [hy, t.quo.comm (.refl ρ) va vc, t.quo.tens (.refl ρ) ha ha])
    exact ⟨k, inj ρ (by simp [← t.sub.comm (.refl ρ) vw va, hk, dd va, dt ha, hu, hu'])⟩
  refine ⟨vw, deg, inj triv (by simp [← t.sub.comm (.refl triv) vw va, ← e, dd va]), fun {M _} ρ n hn x m cl => ?_, fun {M _ ρ} x m cl => ?_,
    fun {M _ ρ a} ha y c => ?_⟩
  · obtain ⟨u, u1, u2, u3⟩ := key x m cl
    obtain ⟨y, hy⟩ := h.exact ρ _ (by omega) u u1 u2
    simpa [tens_zero, eq_comm] using u3 0 .zero y (by simp [tens_zero, hy])
  · obtain ⟨u, u1, u2, u3⟩ := key x m cl
    obtain ⟨a, ha, y, hy⟩ := h.surj u u1 u2
    exact ⟨a, ha, u3 a ha y hy⟩
  · obtain ⟨u, hu⟩ := Cut.acyclic va f1 f2 (tens 𝔄 ρ a z - mp 𝔚 𝔄 ρ ρ id (.id M) y) (by simp [dt ha, t.sub.comm (.refl ρ) vw va, c])
    exact h.inj ha (mp 𝔄 ℭ ρ ρ id (.id M) u) (by simp [t.quo.comm (.refl ρ) va vc, hu, zero, t.quo.tens (.refl ρ) ha ha])

end ArtinAllFields.Ch.Cut
