import Gln.GaussianModel.Ramanujan.Cycles.DimensionFiltration

noncomputable section
namespace ArthurParameters.Cut.Stack
open RamanujanBound Variety Function CategoryTheory Covering
open Test (twist)
variable {k : Type} [Field k] {X : Variety k} {Γ M : Type} [Group Γ] [AddCommGroup M] [Module ℂ M] {C : X.Covering Γ}
  {ρ : Representation ℂ Γ M} {c : X.Point → M} {V : X.Mod} {t : C.Test ρ} {S U : Set X.Point}

variable (C ρ S) in
def supported : Submodule ℂ (C.Test ρ) := .span ℂ {t | ∃ c V, Mod.IsCoherentSupportedIn V (C.dom ρ c) ∧ X.supp V ⊆ S ∧ C.of ρ c V = t}

theorem of_mem_on (h : V.IsCoherentSupportedIn (C.dom ρ c)) (s : X.supp V ⊆ S) : C.of ρ c V ∈ supported C ρ S := Submodule.subset_span ⟨c, V, h, s, rfl⟩

theorem on_le {P : Submodule ℂ (C.Test ρ)} (h : ∀ c (V : X.Mod), V.IsCoherentSupportedIn (C.dom ρ c) → X.supp V ⊆ S → C.of ρ c V ∈ P) : supported C ρ S ≤ P :=
  Submodule.span_le.2 fun _ ⟨c, V, o, s, e⟩ => e ▸ h c V o s

theorem on_mono (l : ∀ x ∈ C.Z, x ∈ S → x ∈ U) : supported C ρ S ≤ supported C ρ U := on_le fun _ _ o s => of_mem_on o fun x m => l x (o.2 m).1 (s m)

theorem supp_ker_mul (V : X.Mod) (s : X.Form) {x : X.Point} (n : s.val ∉ x.ideal) : x ∉ X.supp (Mod.ker (V.mul s)) :=
  notMem_supp.2 fun v => ⟨_, n, Subtype.ext v.2⟩

theorem supp_coker_mul (V : X.Mod) (s : X.Form) {x : X.Point} (n : s.val ∉ x.ideal) : x ∉ X.supp (Mod.coker (V.mul s)) :=
  notMem_supp.2 <| (Submodule.mkQ_surjective _).forall.2 fun v => ⟨_, n, (Submodule.Quotient.mk_eq_zero _).2 ⟨v, rfl⟩⟩

variable [IsNoetherianRing X.A]

theorem eq_zero_of_on (h : t ∈ supported C ρ S) (n : ∀ x ∈ C.Z, x ∉ S) : t = 0 :=
  on_le (P := ⊥) (fun _ _ o s => of_null (Mod.IsCoherentSupportedIn.null ⟨o.1, fun x m => n x (o.2 m).1 (s m)⟩)) h

theorem gen_mem_on {x : X.Point} (h : ∀ y, x ≤ y → y ∈ S) (m : M) : C.gen ρ x m ∈ supported C ρ S := by
  by_cases z : x ∈ C.Z
  · rw [gen_eq_of z]
    exact of_mem_on (x.over.on_dom (mem_dom_spread z m)) fun y s => h y (x.over.on.2 s)
  · rw [gen_of_notMem z]; exact zero_mem _

theorem twist_of (h : V.IsCoherentSupportedIn (C.dom ρ c)) (g : X.G) : twist g (C.of ρ c V) = C.of ρ c (V.twist g) :=
  IsRule.extend_of ⟨fun c => (C.isAdditive_of ρ c).twist g, fun a b h h' => isRule_of.linear a b (h.twist g) (h'.twist g)⟩ h

theorem twist_symbol {x : X.Point} (z : x ∈ C.Z) (o : V.Over x) (g : X.G) (m : M) :
    twist g (C.symbol ρ x V m) = C.symbol ρ x (V.twist g) m := by
  rw [← of_spread z o, twist_of (o.on_dom (mem_dom_spread z m)), of_spread z (o.twist g)]

@[simp] theorem twist_zero : (twist 0 : Module.End ℂ (C.Test ρ)) = 1 :=
  Test.hom_ext fun c _ _ o => (twist_of o 0).trans ((C.isAdditive_of ρ c).twist_zero o)

theorem twist_add (g h : X.G) : (twist (g + h) : Module.End ℂ (C.Test ρ)) = twist g * twist h := Test.hom_ext fun c _ _ o => by
  rw [Module.End.mul_apply, twist_of o, twist_of o, twist_of (o.twist h), (C.isAdditive_of ρ c).twist_twist o]

theorem twist_twist (g h : X.G) (t : C.Test ρ) : twist g (twist h t) = twist (g + h) t := by rw [twist_add]; rfl

theorem twist_comm (g h : X.G) (t : C.Test ρ) : twist g (twist h t) = twist h (twist g t) := by rw [twist_twist, twist_twist, add_comm]

theorem twist_nsmul (n : ℕ) (g : X.G) : (twist (n • g) : Module.End ℂ (C.Test ρ)) = twist g ^ n := by
  induction n <;> simp [succ_nsmul, twist_add, pow_succ, *]

theorem twist_sub_of (h : V.IsCoherentSupportedIn (C.dom ρ c)) (s : X.Form) :
    twist s.deg (C.of ρ c V) - C.of ρ c V = C.of ρ c (Mod.coker (V.mul s)) - C.of ρ c (Mod.ker (V.mul s)) := by
  rw [twist_of h, ← neg_sub, ← (C.isAdditive_of ρ c).ker_sub_coker h (h.twist _) (V.mul s), neg_sub]

theorem twist_mem_on (g : X.G) (h : t ∈ supported C ρ S) : twist g t ∈ supported C ρ S :=
  on_le (P := (supported C ρ S).comap (twist g)) (fun _ _ o s => by simpa [twist_of o] using of_mem_on (o.twist g) s) h

theorem twist_sub_mem_on (s : X.Form) (h : t ∈ supported C ρ S) : twist s.deg t - t ∈ supported C ρ {x ∈ S | s.val ∈ x.ideal} := by
  refine on_le (P := (supported C ρ {x ∈ S | s.val ∈ x.ideal}).comap (twist s.deg - 1)) (fun c V o l => ?_) h
  change twist s.deg _ - C.of ρ c V ∈ supported C ρ _
  rw [twist_sub_of o]
  exact sub_mem (of_mem_on ((o.twist _).quot _) fun x m => ⟨l (supp_quot _ m), by_contra fun n => supp_coker_mul V s n m⟩)
    (of_mem_on (o.sub _) fun x m => ⟨l (supp_sub _ m), by_contra fun n => supp_ker_mul V s n m⟩)

theorem koszul {n : ℕ} {g : X.G} (s : Fin n → X.A) (d : ∀ i, s i ∈ X.deg g) (h : t ∈ supported C ρ S) (free : ∀ x ∈ C.Z, x ∈ S → ∃ i, s i ∉ x.ideal) :
    ((twist g - 1) ^ n : Module.End ℂ (C.Test ρ)) t = 0 := by
  induction n generalizing S t with
  | zero => exact eq_zero_of_on h fun x z m => (free x z m).elim fun i _ => i.elim0
  | succ n ih =>
    rw [pow_succ]
    exact ih (fun i => s i.succ) (fun _ => d _) (twist_sub_mem_on ⟨g, s 0, d 0⟩ h) fun x z m =>
      (Fin.exists_fin_succ.1 (free x z m.1)).resolve_left (not_not.2 m.2)

theorem mem_on_univ (t : C.Test ρ) : t ∈ supported C ρ .univ :=
  Test.induction (zero_mem _) (fun _ _ => add_mem) (fun _ _ _ _ _ o => of_mem_on o (Set.subset_univ _)) t

def fixing (t : C.Test ρ) : AddSubgroup X.G where
  carrier := {g | twist g t = t}
  zero_mem' := by simp
  add_mem' {g h} (a : _ = t) (b : _ = t) := show _ = t by rw [← twist_twist, b, a]
  neg_mem' {g} (a : _ = t) := (congrArg _ a.symm).trans (by simp [twist_twist])

theorem mem_fixing (s : X.Form) (h : ∀ x ∈ C.Z, s.val ∉ x.ideal) : s.deg ∈ fixing t :=
  sub_eq_zero.1 (eq_zero_of_on (twist_sub_mem_on s (mem_on_univ t)) fun x z m => h x z m.2)

theorem mem_of_twist_gen {P : Submodule ℂ (C.Test ρ)} (h : ∀ x ∈ C.Z, ∀ g m, twist g (C.gen ρ x m) ∈ P) (t : C.Test ρ) : t ∈ P :=
  Test.induction (zero_mem _) (fun _ _ => add_mem) (fun c _ _ _ _ o => (isAdditive_of C ρ c).mem o P.toAddSubgroup fun x m g => by
    have z := o.2 m
    rw [← twist_of (x.over.on_dom z), of_sheaf z]
    exact h x z.1 g _) t

end ArthurParameters.Cut.Stack
