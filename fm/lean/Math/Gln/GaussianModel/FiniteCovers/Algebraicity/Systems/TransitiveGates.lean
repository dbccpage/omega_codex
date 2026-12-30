import Gln.GaussianModel.FiniteCovers.Entropy.Defs

noncomputable section
namespace FiniteCoverTheory.Systems
open GaussianFoundations GaussianFoundations.Flag GaussianFoundations.Motives Entropy Function

variable {L : Lin} [World L] {C : Constants L} {G : Gauss C} {Ω A B : Type} {S T : Finset Reg} {M : Model G Ω}

structure Carries (T : Finset Reg) (M : Model G Ω) : Prop where
  get : DependsOn M.lens.get T
  set (a) : ActsOn T (M.lens.set a)

theorem exists_carries (M : Model G Ω) : ∃ T, Carries T M := M.finitary.imp fun _ h => ⟨h.1, h.2⟩

theorem Carries.mono (h : Carries S M) (l : S ⊆ T) : Carries T M := ⟨h.get.mono l, fun a => (h.set a).mono l⟩

theorem Carries.restrict (h : Carries T M) (l : Lens Ω A) : Carries T (M.restrict l) :=
  ⟨fun _ _ e => congrArg l.get (h.get e), fun a => ⟨fun s => (h.set _).writes s, fun {s s'} e => by
    simpa [Model.restrict, h.get e] using (h.set (l.set a (M.lens.get s'))).reads e⟩⟩

theorem lens_ext {X : Type} {l k : Lens X A} (a : ∀ x, l.get x = k.get x) (b : ∀ a x, l.set a x = k.set a x) : l = k := by
  cases l; cases k; congr; exacts [funext a, funext₂ b]

theorem restrict_restrict (l : Lens Ω A) (k : Lens A B) : (M.restrict l).restrict k = M.restrict (l.trans k) := rfl

instance : MulAction Gates (Model G Ω) where
  smul γ M := ⟨(Lens.ofEquiv γ.1.symm).trans M.lens, by
    obtain ⟨S, h⟩ := exists_carries M
    obtain ⟨T, k⟩ := γ.2
    replace h := h.mono (T := S ∪ T) (by simp)
    replace k := k.mono (T := (S ∪ T : Finset _)) (by simp)
    exact ⟨S ∪ T, fun _ _ e => h.get (k.symm.reads e), fun a => (k.comp (h.set a)).comp k.symm⟩⟩
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

@[simp] theorem smul_get (γ : Gates) (s) : (γ • M).lens.get s = M.lens.get (γ.1.symm s) := rfl
@[simp] theorem smul_set (γ : Gates) (a s) : (γ • M).lens.set a s = γ.1 (M.lens.set a (γ.1.symm s)) := rfl
@[simp] theorem restrict_get (l : Lens Ω A) (s) : (M.restrict l).lens.get s = l.get (M.lens.get s) := rfl
@[simp] theorem restrict_set (l : Lens Ω A) (a s) : (M.restrict l).lens.set a s = M.lens.set (l.set a (M.lens.get s)) s := rfl

theorem smul_restrict (γ : Gates) (l : Lens Ω A) : (γ • M).restrict l = γ • M.restrict l := rfl

def gateOfPerm (M : Model G Ω) (δ : Equiv.Perm Ω) : Gates := ⟨_, M.perm_mem δ⟩

theorem gateOfPerm_smul (δ) : gateOfPerm M δ • M = M.restrict (.ofEquiv δ.symm) := Model.ext (lens_ext (by simp [gateOfPerm]) (by simp [gateOfPerm]))

theorem Carries.exists_prod {N : Model G A} (h : Carries S M) (k : Carries T N) (d : Disjoint S T) :
    ∃ P : Model G (Ω × A), P.restrict .fst = M ∧ P.restrict .snd = N ∧ Carries (S ∪ T) P := by
  have a (x s) : ∀ r ∈ S, N.lens.set x s r = s r := fun r m => (k.set x).writes s r (Finset.disjoint_left.1 d m)
  have b (x s) : ∀ r ∈ T, M.lens.set x s r = s r := fun r m => (h.set x).writes s r (Finset.disjoint_right.1 d m)
  have a' (x s) := h.get (a x s)
  have b' (x s) := k.get (b x s)
  have c (x y s) : N.lens.set y (M.lens.set x s) = M.lens.set x (N.lens.set y s) := funext fun r => by
    by_cases m : r ∈ S
    · rw [a _ _ r m, (h.set x).reads (a y s) r m]
    rw [(h.set x).writes _ r m]
    by_cases n : r ∈ T
    · exact (k.set y).reads (b x s) r n
    rw [(k.set y).writes _ r n, (k.set y).writes _ r n, (h.set x).writes _ r m]
  let l : Lens State (Ω × A) := ⟨fun s => (M.lens.get s, N.lens.get s), fun x s => M.lens.set x.1 (N.lens.set x.2 s),
    by simp [b'], by simp, by simp [c]⟩
  have h' := h.mono (T := S ∪ T) (by simp)
  have k' := k.mono (T := S ∪ T) (by simp)
  have w : DependsOn l.get (S ∪ T : Finset _) ∧ ∀ a, ActsOn (S ∪ T : Finset _) (l.set a) :=
    ⟨fun _ _ e => Prod.ext (h'.get e) (k'.get e), fun x => (h'.set x.1).comp (k'.set x.2)⟩
  exact ⟨⟨l, _, w⟩, Model.ext (lens_ext (fun _ => rfl) (by simp [l])), Model.ext (lens_ext (fun _ => rfl) (by simp [l, ← c])), w.1, w.2⟩

theorem prod_ext {P Q : Model G (Ω × A)} (a : P.restrict .fst = Q.restrict .fst) (b : P.restrict .snd = Q.restrict .snd) : P = Q := by
  have g (P : Model G (Ω × A)) (s) : P.lens.get s = ((P.restrict .fst).lens.get s, (P.restrict .snd).lens.get s) := rfl
  have e (P : Model G (Ω × A)) (x s) : P.lens.set x s = (P.restrict .fst).lens.set x.1 ((P.restrict .snd).lens.set x.2 s) := by simp
  exact Model.ext (lens_ext (fun s => by rw [g, a, b, ← g]) fun x s => by rw [e, a, b, ← e])

section
variable (G Ω) [Finite Ω] [Nonempty Ω] (j : ℕ)

def reg : Reg := (⟨Nat.card Ω, Nat.card_pos⟩, j)

def fresh : Model G Ω := Model.restrict ⟨.apply (reg Ω j), {reg Ω j}, fun _ _ e => e _ (by simp), fun a =>
  ⟨fun _ _ n => update_of_ne (by simpa using n) .., by simp⟩⟩ (.ofEquiv (Finite.equivFin Ω).symm)

theorem carries_fresh : Carries {reg Ω j} (fresh G Ω j) := Carries.restrict ⟨fun _ _ e => e _ (by simp), fun a =>
  ⟨fun _ _ n => update_of_ne (by simpa using n) .., by simp⟩⟩ _

theorem eventually_fresh (T : Finset Reg) : ∀ᶠ j in Filter.atTop, Disjoint T {reg Ω j} :=
  (Filter.eventually_gt_atTop (T.sup (·.2))).mono fun _ h => Finset.disjoint_singleton_right.2 fun m =>
    h.not_ge (Finset.le_sup (f := (·.2)) m)

instance : MulAction.IsPretransitive Gates (Model G Ω) := ⟨fun M N => by
  have swap (M : Model G Ω) : ∀ᶠ j in Filter.atTop, ∃ γ : Gates, γ • M = fresh G Ω j := by
    obtain ⟨T, h⟩ := exists_carries M
    filter_upwards [eventually_fresh Ω T] with j d
    obtain ⟨P, rfl, e, -⟩ := h.exists_prod (carries_fresh G Ω j) d
    exact ⟨gateOfPerm P (.prodComm ..), by rw [← smul_restrict, gateOfPerm_smul, ← e]; rfl⟩
  obtain ⟨j, ⟨γ, a⟩, δ, b⟩ := ((swap M).and (swap N)).exists
  exact ⟨δ⁻¹ * γ, by rw [mul_smul, a, ← b, inv_smul_smul]⟩⟩

end

theorem exists_larger (M : Model G Ω) (γ : Gates) : ∃ (A : Type) (P : Model G A) (l : Lens A Ω) (δ : Equiv.Perm A),
    P.restrict l = M ∧ gateOfPerm P δ = γ := by
  obtain ⟨T, h, k⟩ : ∃ T, Carries T M ∧ ActsOn T γ.1 :=
    let ⟨S, h⟩ := exists_carries M; let ⟨T, k⟩ := γ.2; ⟨S ∪ T, h.mono (by simp), k.mono (by simp)⟩
  let p : Lens State (∀ r : T, Fin r.1.1) := ⟨fun s r => s r, fun a s r => if m : r ∈ T then a ⟨r, m⟩ else s r, by simp, by simp,
    fun a b x => funext fun r => by by_cases m : r ∈ T <;> simp [m]⟩
  let z : State := fun r => ⟨0, r.1.2⟩
  have key {f} (h : ActsOn T f) (s) : p.set (p.get (f (p.set (p.get s) z))) s = f s := funext fun r => by
    by_cases m : r ∈ T
    · exact (dite_eq_left_of_eq_true (eq_true m)).trans (h.reads (by simp +contextual [p]) r m)
    · simp [p, m, h.writes s r m]
  have get {f} (h : ActsOn T f) (s) : p.get (f (p.set (p.get s) z)) = p.get (f s) := by rw [← key h s, p.get_set]
  have read (s) : M.lens.get (p.set (p.get s) z) = M.lens.get s := h.get (by simp +contextual [p])
  refine ⟨_, ⟨p, T, fun _ _ e => funext fun r => e r r.2, fun a => ⟨by simp +contextual [p], by simp +contextual [p]⟩⟩,
    ⟨fun x => M.lens.get (p.set x z), fun a x => p.get (M.lens.set a (p.set x z)), by simp [read], by simp, by simp [get (h.set _)]⟩,
    ⟨fun x => p.get (γ.1 (p.set x z)), fun x => p.get (γ.1.symm (p.set x z)), fun _ => by simp [get k.symm], fun _ => by simp [get k]⟩,
    Model.ext (lens_ext read fun a => key (h.set a)), Subtype.ext (Equiv.ext (key k))⟩

theorem gate_smul_flag_eq_smul_model_flag (M : Model G Ω) (γ : Gates) (k : Ω → A) : G.gate γ • M.flag k = (γ • M).flag k := by
  obtain ⟨B, P, l, δ, rfl, rfl⟩ := exists_larger M γ
  rw [← smul_restrict, gateOfPerm_smul]
  exact P.gate_smul_flag_eq_flag_comp_symm (fun x => k (l.get x)) δ

theorem total_restrict (l : Lens Ω A) : (M.restrict l).total (-1) = M.neg l.rest := by
  rw [← Model.neg_const _ (), M.neg_restrict]
  exact M.neg_congr (by simp)

theorem gate_smul_total_neg_one (M : Model G Ω) (γ : Gates) : G.gate γ • M.total (-1) = (γ • M).total (-1) := by
  obtain ⟨B, P, l, δ, rfl, rfl⟩ := exists_larger M γ
  rw [← smul_restrict, gateOfPerm_smul, restrict_restrict, total_restrict, total_restrict]
  exact (P.gate_smul_neg _ δ).trans (P.neg_congr (by simp [Lens.rest, funext_iff]))

end FiniteCoverTheory.Systems
