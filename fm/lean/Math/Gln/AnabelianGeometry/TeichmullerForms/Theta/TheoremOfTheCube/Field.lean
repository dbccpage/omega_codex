import Gln.AnabelianGeometry.TeichmullerForms.Theta.HankelRank.Field

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Theta
open Filter Nil
open IntermediateField (adjoin adjoin_le_iff subset_adjoin)

variable {p : ℕ} [Fact p.Prime] {U : Type} [NormedAddCommGroup U] [NormedSpace ℚ_[p] U] [FiniteDimensional ℚ_[p] U]

omit [FiniteDimensional ℚ_[p] U] in
theorem IsFraction.exists_periodic_nsmul {f : U → Qbar} (hf : IsFraction p f) (x : U) :
    ∃ n : ℕ, Function.Periodic f ((n + 1) • x) := by
  have := (tendsto_pow_atTop_nhds_zero_of_norm_lt_one (Padic.norm_p_lt_one (p := p))).smul_const x
  rw [zero_smul] at this
  obtain ⟨n, hn⟩ := (this.eventually hf.periodic).exists
  exact ⟨p ^ n - 1, by rwa [Nat.sub_add_cancel NeZero.one_le, ← Nat.cast_smul_eq_nsmul ℚ_[p], Nat.cast_pow]⟩

namespace MomentField
variable (F : MomentField p U)

def cocycle (a : U) : MomentField p U := translate a F / F

def cocycleField : IntermediateField Qbar (MomentField p U) := adjoin Qbar (Set.range F.cocycle)

def cubeField : IntermediateField Qbar (MomentField p U) :=
  adjoin Qbar (Set.range fun a : U × U => (F.cocycle a.1).cocycle a.2)

theorem cocycle_mem (a : U) : F.cocycle a ∈ F.cocycleField := subset_adjoin _ _ ⟨a, rfl⟩

theorem cocycle_cocycle_mem (a b : U) : (F.cocycle a).cocycle b ∈ F.cubeField := subset_adjoin _ _ ⟨(a, b), rfl⟩

theorem translate_cocycle (a b : U) : translate a (F.cocycle b) = F.cocycle (a + b) / F.cocycle a := by
  obtain rfl | h := eq_or_ne F 0 <;> simp [cocycle, div_div_div_cancel_right₀, *]

theorem cocycle_cocycle (a b : U) : (F.cocycle a).cocycle b = F.cocycle (a + b) / (F.cocycle a * F.cocycle b) := by
  rw [cocycle, translate_cocycle, div_div, add_comm, mul_comm]

theorem cubeField_le : F.cubeField ≤ F.cocycleField := adjoin_le_iff.2 <| Set.range_subset_iff.2 fun _ => by
  rw [cocycle_cocycle]
  exact div_mem (F.cocycle_mem _) (mul_mem (F.cocycle_mem _) (F.cocycle_mem _))

theorem exists_translate_nsmul (a : U) : ∃ n : ℕ, translate ((n + 1) • a) F = F :=
  (F.isFraction.exists_periodic_nsmul a).imp fun _ h => ext ((F.coe_translate _).mono fun y e => e.trans (h y))

variable {F} {G : MomentField p U}

theorem cocycle_ne_zero (h : F ≠ 0) (a : U) : F.cocycle a ≠ 0 := by simp [cocycle, h]

theorem translate_mem_of_adjoin {ι : Type} {s : ι → MomentField p U} {L : IntermediateField Qbar (MomentField p U)}
    {a : U} (hG : G ∈ adjoin Qbar (Set.range s)) (h : ∀ i, translate a (s i) ∈ L) : translate a G ∈ L :=
  (adjoin_le_iff (T := L.comap (translate a))).2 (Set.range_subset_iff.2 h) hG

theorem translate_mem_cocycleField (h : G ∈ F.cocycleField) (a : U) : translate a G ∈ F.cocycleField :=
  translate_mem_of_adjoin h fun b => F.translate_cocycle a b ▸ div_mem (F.cocycle_mem _) (F.cocycle_mem _)

theorem translate_mem_cubeField (h : G ∈ F.cubeField) (a : U) : translate a G ∈ F.cubeField :=
  translate_mem_of_adjoin h fun b =>
    (F.cocycle b.1).translate_cocycle a b.2 ▸ div_mem (F.cocycle_cocycle_mem _ _) (F.cocycle_cocycle_mem _ _)

theorem cocycle_pow_mem (h0 : F ≠ 0) {a : U} {n : ℕ} (h : translate (n • a) F = F) : F.cocycle a ^ n ∈ F.cubeField := by
  suffices F.cocycle a ^ n / F.cocycle (n • a) ∈ F.cubeField by simpa [cocycle, h, h0] using this
  clear h
  induction n with
  | zero => simp [cocycle, h0]
  | succ n ih =>
    convert div_mem ih (F.cocycle_cocycle_mem (n • a) a) using 1
    have := cocycle_ne_zero h0 (n • a)
    rw [cocycle_cocycle, succ_nsmul, pow_succ]
    field_simp

theorem isAlgebraic_of_mem_cocycleField (h0 : F ≠ 0) (h : G ∈ F.cocycleField) : IsAlgebraic F.cubeField G := by
  refine mem_algebraicClosure_iff.1 ((adjoin_le_iff (T := (algebraicClosure F.cubeField _).restrictScalars Qbar)).2
    (Set.range_subset_iff.2 fun a => mem_algebraicClosure_iff.2 ?_) h)
  obtain ⟨n, hn⟩ := F.exists_translate_nsmul a
  exact .of_pow n.succ_pos (isAlgebraic_algebraMap (⟨_, cocycle_pow_mem h0 hn⟩ : F.cubeField))

end MomentField

namespace Cube
open MomentField
variable {F G : MomentField p U} {f g : U → Qbar} {L : IntermediateField Qbar (MomentField p U)}

structure IsGerm (F : MomentField p U) (f : U → Qbar) : Prop where
  eq : ∀ᶠ y in conull U, F y = f y

namespace IsGerm

theorem self (F : MomentField p U) : IsGerm F F := ⟨by simp⟩

theorem const (c : Qbar) : IsGerm (algebraMap Qbar (MomentField p U) c) fun _ => c := ⟨coe_algebraMap p U c⟩

theorem congr (hf : IsGerm F f) (h : ∀ᶠ y in conull U, g y = f y) : IsGerm F g :=
  ⟨(hf.eq.and h).mono fun _ h => h.1.trans h.2.symm⟩

theorem unique (hf : IsGerm F f) (hg : IsGerm G f) : F = G := ext (hf.congr hg.eq).eq

theorem add (hf : IsGerm F f) (hg : IsGerm G g) : IsGerm (F + G) fun y => f y + g y :=
  ⟨EventuallyEq.trans (F.coe_add G) (.add hf.eq hg.eq)⟩

theorem mul (hf : IsGerm F f) (hg : IsGerm G g) : IsGerm (F * G) fun y => f y * g y :=
  ⟨EventuallyEq.trans (F.coe_mul G) (.mul hf.eq hg.eq)⟩

theorem div (hf : IsGerm F f) (hg : IsGerm G g) : IsGerm (F / G) fun y => f y / g y :=
  ⟨EventuallyEq.trans (F.coe_div G) (.div hf.eq hg.eq)⟩

theorem smul (hf : IsGerm F f) (c : Qbar) : IsGerm (c • F) fun y => f y * c := by
  simpa only [Algebra.smul_def, mul_comm F] using hf.mul (const c)

theorem sum {ι : Type} [Fintype ι] {F : ι → MomentField p U} {f : ι → U → Qbar} (h : ∀ i, IsGerm (F i) (f i)) :
    IsGerm (∑ i, F i) fun y => ∑ i, f i y :=
  congr ⟨MomentField.coe_sum _ F⟩ ((eventually_all.2 fun i => (h i).eq).mono fun _ h => by simp [h])

theorem translate (hf : IsGerm F f) (a : U) : IsGerm (MomentField.translate a F) fun y => f (y + a) :=
  ⟨EventuallyEq.trans (F.coe_translate a) ((tendsto_add_conull a).eventually hf.eq)⟩

theorem cocycle (hf : IsGerm F f) (a : U) : IsGerm (F.cocycle a) fun y => f (y + a) / f y := (hf.translate a).div hf

end IsGerm

variable (L) in
def functions : Subalgebra Qbar (U → Qbar) where
  carrier := {f | IsFraction p f ∧ ∃ F ∈ L, IsGerm F f}
  add_mem' := fun ⟨h₁, _, h₂, h₃⟩ ⟨k₁, _, k₂, k₃⟩ => ⟨h₁.add k₁, _, add_mem h₂ k₂, h₃.add k₃⟩
  mul_mem' := fun ⟨h₁, _, h₂, h₃⟩ ⟨k₁, _, k₂, k₃⟩ => ⟨h₁.mul k₁, _, mul_mem h₂ k₂, h₃.mul k₃⟩
  algebraMap_mem' c := ⟨isFraction_const p c, _, L.algebraMap_mem c, .const c⟩

theorem div_mem_functions : f ∈ functions L → g ∈ functions L → (fun y => f y / g y) ∈ functions L :=
  fun ⟨h₁, _, h₂, h₃⟩ ⟨k₁, _, k₂, k₃⟩ => ⟨h₁.div k₁, _, div_mem h₂ k₂, h₃.div k₃⟩

theorem mem_functions_congr (hf : f ∈ functions L) (hg : IsFraction p g) (h : ∀ᶠ y in conull U, g y = f y) :
    g ∈ functions L :=
  ⟨hg, hf.2.imp fun _ k => ⟨k.1, k.2.congr h⟩⟩

theorem mem_functions_top (hf : IsFraction p f) : f ∈ functions (p := p) ⊤ := ⟨hf, _, trivial, ⟨coe_mk ⟨f, hf⟩⟩⟩

theorem IsGerm.mem (h : IsGerm F f) (hf : f ∈ functions L) : F ∈ L := let ⟨_, h₁, h₂⟩ := hf.2; h₂.unique h ▸ h₁

end Cube
end MainClauses.AnabelianReciprocity.Forms.Theta
