import Gln.ArtinConjecture.AllFields.Chains.Cuts.PairChains
import Gln.ArtinConjecture.AllFields.Chains.AcyclicModels
noncomputable section
open scoped Classical
open Function
open ArtinSoluble.Z.K hiding ExactAt
namespace ArtinAllFields.Ch.Cut
open Models (ev sp map_ev ev_mem ev_sub ev_of)
variable {Γ I A N : Type} [Group Γ] [AddCommGroup A] [AddCommGroup N] {𝔉 : Fib Γ I} {τ : Representation ℤ Γ A} {σ : Representation ℤ Γ N}
  {P P' : ℤ → A → Prop} {Q : ℤ → N → Prop} {x y : C 𝔉 τ} {f : A →+ N} {p n D r : ℤ} {a : A} {w : FreeAbelianGroup (List I)}

theorem exists_rep (T : Γ → A →+ A) (one : ∀ a, T 1 a = a) (mul : ∀ γ δ a, T (γ * δ) a = T γ (T δ a)) :
    ∃ τ : Representation ℤ Γ A, ∀ γ a, τ γ a = T γ a :=
  ⟨⟨⟨fun γ => (T γ).toIntLinearMap, LinearMap.ext one⟩, fun γ δ => LinearMap.ext (mul γ δ)⟩, fun _ _ => rfl⟩

theorem exists_sub (S : AddSubgroup A) (st : ∀ γ, ∀ a ∈ S, τ γ a ∈ S) : ∃ σ : Representation ℤ Γ S, Eqv σ τ id S.subtype := by
  obtain ⟨σ, h⟩ := exists_rep (fun γ => .mk' (fun a : S => (⟨_, st γ a a.2⟩ : S)) (by simp)) (by simp) (by simp)
  exact ⟨σ, fun γ a => by rw [h]; rfl⟩

theorem exists_quo (S : AddSubgroup A) (st : ∀ γ, ∀ a ∈ S, τ γ a ∈ S) :
    ∃ (N : Type) (_ : AddCommGroup N) (σ : Representation ℤ Γ N) (π : A →+ N), Eqv τ σ id π ∧ ∀ a, π a = 0 ↔ a ∈ S := by
  obtain ⟨σ, h⟩ := exists_rep (fun γ => QuotientAddGroup.map S S (τ γ).toAddMonoidHom (st γ))
    (QuotientAddGroup.mk_surjective.forall.2 fun a => congrArg QuotientAddGroup.mk (by simp : τ 1 a = a))
    fun γ δ => QuotientAddGroup.mk_surjective.forall.2 fun a => congrArg QuotientAddGroup.mk (by simp : τ (γ * δ) a = τ γ (τ δ a))
  exact ⟨_, _, σ, QuotientAddGroup.mk' S, fun γ a => by rw [h]; rfl, QuotientAddGroup.eq_zero_iff⟩

variable (𝔉 τ) in
def ChainsWithCoefficientCondition (P : ℤ → A → Prop) : AddSubgroup (C 𝔉 τ) := .closure {x | ∃ s a, P (List.length s - 1) a ∧ gen 𝔉 τ s a = x}

theorem gen_mem_gammaSpaceModel {s : List I} (h : P (s.length - 1) a) : gen 𝔉 τ s a ∈ ChainsWithCoefficientCondition 𝔉 τ P := AddSubgroup.subset_closure ⟨s, a, h, rfl⟩

theorem map_mem_addSubgroup_of_mem_Sp (h : x ∈ ChainsWithCoefficientCondition 𝔉 τ P) (f : C 𝔉 τ →+ N) (S : AddSubgroup N) (k : ∀ s a, s ≠ [] → 𝔉.ok s → P (s.length - 1) a → f (gen 𝔉 τ s a) ∈ S) :
    f x ∈ S := by
  refine (AddSubgroup.closure_le (S.comap f)).2 ?_ h
  rintro _ ⟨s, a, p, rfl⟩
  by_cases c : s ≠ [] ∧ 𝔉.ok s; exact k s a c.1 c.2 p
  rw [gen_eq_zero (by tauto)]; exact zero_mem _

theorem gammaSpaceModel_mono (h : x ∈ ChainsWithCoefficientCondition 𝔉 τ P) (k : ∀ i a, P i a → P' i a) : x ∈ ChainsWithCoefficientCondition 𝔉 τ P' := map_mem_addSubgroup_of_mem_Sp h (.id _) _ fun _ _ _ _ p => gen_mem_gammaSpaceModel (k _ _ p)

theorem eq_zero_of_mem_gammaSpaceModel (h : x ∈ ChainsWithCoefficientCondition 𝔉 τ P) (k : ∀ i a, 0 ≤ i → P i a → a = 0) : x = 0 := map_mem_addSubgroup_of_mem_Sp h (.id _) ⊥ fun s a n _ p => by
  simp [k _ a (by have := List.length_pos_iff.2 n; omega) p]

theorem map_mem_gammaSpaceModel (h : x ∈ ChainsWithCoefficientCondition 𝔉 τ P) (e : Eqv τ σ id f) (k : ∀ i a, P i a → Q i (f a)) : mp 𝔉 𝔉 τ σ id f x ∈ ChainsWithCoefficientCondition 𝔉 σ Q :=
  map_mem_addSubgroup_of_mem_Sp h _ _ fun _ _ _ _ p => by rw [e.gen]; exact gen_mem_gammaSpaceModel (k _ _ p)

theorem exists_mem_gammaSpaceModel_map_eq {y} (h : y ∈ ChainsWithCoefficientCondition 𝔉 σ Q) (e : Eqv τ σ id f) (P) (k : ∀ i b, Q i b → ∃ a, P i a ∧ f a = b) : ∃ x ∈ ChainsWithCoefficientCondition 𝔉 τ P, mp 𝔉 𝔉 τ σ id f x = y :=
  map_mem_addSubgroup_of_mem_Sp h (.id _) ((ChainsWithCoefficientCondition 𝔉 τ P).map _) fun s b _ _ q => by obtain ⟨a, p, rfl⟩ := k _ _ q; exact ⟨_, gen_mem_gammaSpaceModel p, e.gen⟩

theorem d_mem_gammaSpaceModel (v : 𝔉.Valid) (h : x ∈ ChainsWithCoefficientCondition 𝔉 τ P) (k : ∀ i a, P i a → P' (i - 1) a) : d x ∈ ChainsWithCoefficientCondition 𝔉 τ P' := map_mem_addSubgroup_of_mem_Sp h _ _ fun s a _ o p => by
  rw [d_gen v o]; exact cob_mem fun t _ l => gen_mem_gammaSpaceModel (k _ _ (by simpa [← l] using p))

theorem proj_mem_gammaSpaceModel (h : x ∈ ChainsWithCoefficientCondition 𝔉 τ P) (p) : pr p x ∈ ChainsWithCoefficientCondition 𝔉 τ fun i a => i = p ∧ P p a := map_mem_addSubgroup_of_mem_Sp h _ _ fun s a _ _ k => by
  rw [pr_gen_eq_ite]; split_ifs with e; exacts [gen_mem_gammaSpaceModel ⟨e, e ▸ k⟩, zero_mem _]

theorem sub_pr_mem_Sp (h : x ∈ ChainsWithCoefficientCondition 𝔉 τ P) (p) : x - pr p x ∈ ChainsWithCoefficientCondition 𝔉 τ fun i a => i ≠ p ∧ P i a := map_mem_addSubgroup_of_mem_Sp h (.id _ - pr p) _ fun s a _ _ k => by
  rw [AddMonoidHom.sub_apply, pr_gen_eq_ite]; split_ifs with e; simp; rw [sub_zero]; exact gen_mem_gammaSpaceModel ⟨e, k⟩

variable (𝔉 τ) in
abbrev Col (p : ℤ) (S : AddSubgroup A) := ChainsWithCoefficientCondition 𝔉 τ fun i a => i = p ∧ a ∈ S

theorem col_deg {S} (h : x ∈ Col 𝔉 τ p S) : x ∈ DifferentialGrading.X p := map_mem_addSubgroup_of_mem_Sp h (.id _) _ fun _ _ _ _ k => gen_mem (by omega)
theorem col_top (h : x ∈ DifferentialGrading.X p) : x ∈ Col 𝔉 τ p ⊤ := deg_ind (.id _) (fun _ _ _ _ => gen_mem_gammaSpaceModel ⟨by omega, trivial⟩) h

theorem col_ker (v : 𝔉.Valid) {S} (h : x ∈ Col 𝔉 τ p S) (st : ∀ γ, ∀ a ∈ S, τ γ a ∈ S) (e : Eqv τ σ id f) (z : mp 𝔉 𝔉 τ σ id f x = 0) :
    x ∈ Col 𝔉 τ p (S ⊓ f.ker) := by
  obtain ⟨ρ, i⟩ := exists_sub S st
  obtain ⟨u, m, rfl⟩ := exists_mem_gammaSpaceModel_map_eq h i (fun i a => i = p ∧ a ∈ (⊤ : AddSubgroup S)) fun _ a k => ⟨⟨a, k.2⟩, ⟨k.1, trivial⟩, rfl⟩
  have e' : Eqv ρ σ id (f.comp S.subtype) := fun γ a => (congrArg f (i γ a)).trans (e γ _)
  have c (u) : mp 𝔉 𝔉 ρ σ id (f.comp S.subtype) u = mp 𝔉 𝔉 τ σ id f (mp 𝔉 𝔉 ρ τ id S.subtype u) := by
    induction u using C.ind <;> simp [e.gen, e'.gen, i.gen, *]
  have := proj_mem_gammaSpaceModel ((Mor.refl 𝔉).ker e' v v (ChainsWithCoefficientCondition 𝔉 ρ fun _ a => f a = 0) (fun s a _ b => by simp [gen_bd b]) (fun s a k => gen_mem_gammaSpaceModel k) ((c u).trans z)) p
  rw [proj_eq_self_of_mem_grading (col_deg m)] at this
  exact map_mem_gammaSpaceModel this i fun _ a k => ⟨k.1, a.2, k.2⟩

variable (𝔉 τ) in
def tn (w : FreeAbelianGroup (List I)) : A →+ C 𝔉 τ := .mk' (fun a => ev (gen 𝔉 τ · a) w) (by simp [Models.ev_add])

theorem tn_eq_ev_gen : tn 𝔉 τ w a = ev (gen 𝔉 τ · a) w := rfl
theorem Eqv.tn (e : Eqv τ σ id f) : mp 𝔉 𝔉 τ σ id f (tn 𝔉 τ w a) = tn 𝔉 σ w (f a) := by simp only [tn_eq_ev_gen, map_ev, e.gen]
theorem Fix.tn (h : Fix τ a) : tens 𝔉 τ a (tn 𝔉 triv w 1) = tn 𝔉 τ w a := by simp [h.eqv.tn]

variable (𝔉) in
structure Rep (D : ℤ) (w : FreeAbelianGroup (List I)) : Prop extends Dual 𝔉 D (tn 𝔉 triv w 1) where
  supp : w ∈ sp fun s => (s.length : ℤ) - 1 = D ∧ s ≠ [] ∧ 𝔉.ok s ∧ ¬ 𝔉.bd s

theorem Dual.exists_rep {z} (h : Dual 𝔉 D z) : ∃ w, Rep 𝔉 D w ∧ tn 𝔉 triv w 1 = z := by
  obtain ⟨w, m, rfl⟩ : z ∈ (sp fun s => (s.length : ℤ) - 1 = D ∧ s ≠ [] ∧ 𝔉.ok s ∧ ¬ 𝔉.bd s).map (ev (gen 𝔉 triv · 1)) := by
    refine deg_ind (.id _) (fun s k o l => ?_) h.deg
    by_cases c : s ≠ [] ∧ ¬ 𝔉.bd s
    · exact ⟨k • .of s, zsmul_mem (Models.of_mem ⟨by omega, c.1, o, c.2⟩) _, by rw [map_zsmul, ev_of, ← map_zsmul]; simp⟩
    · rw [gen_eq_zero (by tauto)]; exact zero_mem _
  exact ⟨w, ⟨h, m⟩, rfl⟩

theorem Rep.mem (h : Rep 𝔉 D w) (k : P D a) : tn 𝔉 τ w a ∈ ChainsWithCoefficientCondition 𝔉 τ P := ev_mem h.supp fun _ e => gen_mem_gammaSpaceModel (e.1 ▸ k)

theorem Rep.sub (h : Rep 𝔉 D w) {S} (m : x ∈ Col 𝔉 τ p S) (st : ∀ γ, ∀ a ∈ S, τ γ a ∈ S) (cl : d x = 0) (l : D ≤ p) :
    ∃ a ∈ S, Fix τ a ∧ (D < p → a = 0) ∧ ∃ y ∈ Col 𝔉 τ (p + 1) S, x = tn 𝔉 τ w a + d y := by
  have v := h.valid
  obtain ⟨ρ, i⟩ := exists_sub S st
  obtain ⟨u, mu, rfl⟩ := exists_mem_gammaSpaceModel_map_eq m i (fun i a => i = p ∧ a ∈ (⊤ : AddSubgroup S)) fun _ a k => ⟨⟨a, k.2⟩, ⟨k.1, trivial⟩, rfl⟩
  rw [(Mor.refl 𝔉).comm i v v] at cl
  replace cl : d u = 0 := (Mor.refl 𝔉).ker i v v ⊥ (fun _ _ _ => gen_bd) (fun s a k => by simp [show a = 0 from Subtype.ext k]) cl
  replace mu := col_deg mu
  obtain ⟨a, ha, z, y, my, rfl⟩ : ∃ a, Fix ρ a ∧ (D < p → a = 0) ∧ ∃ y, d y ∈ DifferentialGrading.X p ∧ u = tn 𝔉 ρ w a + d y := by
    obtain rfl | l := l.eq_or_lt
    · obtain ⟨a, ha, y, rfl⟩ := h.surj u mu cl
      exact ⟨a, ha, by simp, y, (add_mem_cancel_left (ha.tens_mem h.deg)).1 mu, by rw [ha.tn]⟩
    · obtain ⟨y, rfl⟩ := h.exact ρ p l u mu cl
      exact ⟨0, .zero, by simp, y, mu, by simp⟩
  obtain ⟨y', my', e⟩ := exists_deg v my
  exact ⟨a, a.2, fun γ => (i γ a).symm.trans (congrArg _ (ha γ)), by simpa using z, _, map_mem_gammaSpaceModel (col_top my') i fun _ a k => ⟨k.1, a.2⟩,
    by simp [i.tn, (Mor.refl 𝔉).comm i v v, e]⟩

variable [DifferentialGrading A]

variable (τ) in
structure Cx (r : ℤ) : Prop where
  comm : Eqv τ τ id d
  st : ∀ n γ, ∀ a ∈ DifferentialGrading.X n, τ γ a ∈ DifferentialGrading.X n
  dd : ∀ a : A, d (d a) = 0
  deg : ∀ {n} {a : A}, d a ∈ DifferentialGrading.X n → ∃ b ∈ DifferentialGrading.X (n + 1), d b = d a
  exact : ∀ n > r, ExactAt A n

def tot : C 𝔉 τ →+ C 𝔉 τ := d + (sc fun i => i.negOnePow).comp (mp 𝔉 𝔉 τ τ id d)

variable (𝔉 τ) in
abbrev Fil (p n : ℤ) := ChainsWithCoefficientCondition 𝔉 τ fun i a => i ≤ p ∧ a ∈ DifferentialGrading.X (n - i)

variable (A) in
abbrev Bd : AddSubgroup A := (d (M := A)).range

theorem proj_eq_zero_of_mem_filtration {k} (h : x ∈ Fil 𝔉 τ p n) (l : p < k) : pr k x = 0 := eq_zero_of_mem_gammaSpaceModel (proj_mem_gammaSpaceModel h k) fun _ _ _ k => (l.not_ge k.2.1).elim

namespace Cx
variable (c : Cx τ r)
include c

theorem tot_eq (h : x ∈ DifferentialGrading.X p) : tot x = d x + (p.negOnePow : ℤ) • mp 𝔉 𝔉 τ τ id d x :=
  congrArg (d x + ·) (sc_apply _ ((Mor.refl 𝔉).mem c.comm h))

theorem pr_tot_eq_d_pr_add_negOnePow_smul (v : 𝔉.Valid) (x : C 𝔉 τ) (p) : pr p (tot x) = d (pr (p + 1) x) + (p.negOnePow : ℤ) • mp 𝔉 𝔉 τ τ id d (pr p x) := by
  have k (u) (x : C 𝔉 τ) : pr p (sc u x) = u p • pr p x := by
    induction x using C.ind with
    | gen s a => rw [sc_gen, map_zsmul, pr_gen_eq_ite]; split_ifs with e <;> simp [e]
    | _ => simp [*]
  simp only [tot, AddMonoidHom.add_apply, AddMonoidHom.comp_apply, map_add, proj_d v, k, (Mor.refl 𝔉).pr c.comm]

theorem tot_tot (v : 𝔉.Valid) (x : C 𝔉 τ) : tot (tot x) = 0 := by
  induction x using C.ind with
  | gen s a =>
    obtain ⟨p, m⟩ : ∃ p, gen 𝔉 τ s a ∈ DifferentialGrading.X p := ⟨s.length - 1, gen_mem (by simp)⟩
    rw [c.tot_eq m, map_add, map_zsmul, c.tot_eq (d_mem v m), c.tot_eq ((Mor.refl 𝔉).mem c.comm m), (Mor.refl 𝔉).comm c.comm v v]
    simp [Cut.dd v, c.comm.gen, c.dd, Int.negOnePow_sub]
  | _ => simp [*]

theorem quo : ∃ (N : Type) (_ : AddCommGroup N) (σ : Representation ℤ Γ N) (π : A →+ N), Eqv τ σ id π ∧ (∀ a, π a = 0 ↔ a ∈ Bd A) ∧
    (∀ a, Fix σ (π a) ↔ ∀ γ, τ γ a - a ∈ Bd A) ∧ ∀ x, mp 𝔉 𝔉 τ σ id π (mp 𝔉 𝔉 τ τ id d x) = 0 := by
  obtain ⟨N, _, σ, π, e, k⟩ := exists_quo (τ := τ) (Bd A) (by rintro γ _ ⟨a, rfl⟩; exact ⟨_, c.comm γ a⟩)
  refine ⟨N, _, σ, π, e, k, fun a => forall_congr' fun γ => by rw [← k, map_sub, sub_eq_zero, e γ]; rfl, fun x => ?_⟩
  induction x using C.ind with
  | gen s a => rw [c.comm.gen, e.gen, (k _).2 ⟨a, rfl⟩, map_zero]
  | _ => simp [*]

theorem tot_cyc {S} (h : x ∈ Col 𝔉 τ p (S ⊓ (d (M := A)).ker)) : tot x = d x := by
  rw [c.tot_eq (col_deg h), eq_zero_of_mem_gammaSpaceModel (map_mem_gammaSpaceModel (Q := fun _ a => a = 0) h c.comm fun _ _ k => k.2.2) fun _ _ _ => id]; simp

theorem kill (v : 𝔉.Valid) (h : x ∈ Col 𝔉 τ p (DifferentialGrading.X (n - p) ⊓ Bd A)) : ∃ y ∈ Fil 𝔉 τ p (n + 1), x - tot y ∈ Fil 𝔉 τ (p - 1) n := by
  obtain ⟨y, m, rfl⟩ := exists_mem_gammaSpaceModel_map_eq h c.comm (fun i a => i = p ∧ a ∈ DifferentialGrading.X (n - p + 1)) (by
    rintro i _ ⟨e, m, a, rfl⟩; exact (c.deg m).imp fun b k => ⟨⟨e, k.1⟩, k.2⟩)
  refine ⟨(p.negOnePow : ℤ) • y, zsmul_mem (gammaSpaceModel_mono m ?_) _, ?_⟩
  · rintro i a ⟨rfl, m⟩; exact ⟨le_rfl, by rwa [add_sub_right_comm]⟩
  rw [map_zsmul, c.tot_eq (col_deg m), smul_add, smul_smul, Int.units_coe_mul_self, one_smul, sub_add_cancel_right]
  exact neg_mem (zsmul_mem (d_mem_gammaSpaceModel v m (by rintro i a ⟨rfl, m⟩; exact ⟨le_rfl, by rwa [← sub_add]⟩)) _)

theorem lead (v : 𝔉.Valid) (h : x ∈ Fil 𝔉 τ p n) (cl : tot x = 0) :
    pr p x ∈ Col 𝔉 τ p (DifferentialGrading.X (n - p) ⊓ (d (M := A)).ker) ∧ x - pr p x ∈ Fil 𝔉 τ (p - 1) n := by
  refine ⟨col_ker v (gammaSpaceModel_mono (proj_mem_gammaSpaceModel h p) fun _ _ k => ⟨k.1, k.2.2⟩) (c.st _) c.comm ?_, gammaSpaceModel_mono (sub_pr_mem_Sp h p) fun _ _ k => ⟨by omega, k.2.2⟩⟩
  have := c.pr_tot_eq_d_pr_add_negOnePow_smul v x p
  rw [cl, proj_eq_zero_of_mem_filtration h (lt_add_one p), map_zero, map_zero, zero_add] at this
  exact p.negOnePow.isUnit.smul_eq_zero.1 this.symm

theorem low (v : 𝔉.Valid) (h : x ∈ Fil 𝔉 τ p n) (cl : tot x = 0) (l : p + r < n) : ∃ y ∈ Fil 𝔉 τ p (n + 1), tot y = x := by
  obtain ⟨k, hk⟩ := exists_nat_gt p
  induction k generalizing p x with
  | zero => exact ⟨0, zero_mem _, by rw [eq_zero_of_mem_gammaSpaceModel h fun _ _ _ _ => by omega, map_zero]⟩
  | succ k ih =>
    obtain ⟨a, b⟩ := c.lead v h cl
    obtain ⟨y, m, e⟩ := c.kill (p := p) (n := n) v (gammaSpaceModel_mono a fun _ a k => ⟨k.1, k.2.1, c.exact _ (by omega) a k.2.1 k.2.2⟩)
    obtain ⟨y', m', e'⟩ := ih (add_mem b e) (by simp [cl, c.tot_tot v]) (by omega) (by omega)
    exact ⟨y' + y, add_mem (gammaSpaceModel_mono m' fun _ _ k => ⟨by omega, k.2⟩) m, by simp [e']⟩

theorem step (R : Rep 𝔉 D w) (h : x ∈ Fil 𝔉 τ p n) (cl : tot x = 0) (l : D ≤ p) : ∃ a ∈ DifferentialGrading.X (n - p), d a = 0 ∧ (∀ γ, τ γ a - a ∈ Bd A) ∧ (D < p → a = 0) ∧
    ∃ y, x - tot y - tn 𝔉 τ w a ∈ Fil 𝔉 τ (p - 1) n := by
  have v := R.valid
  obtain ⟨m, rest⟩ := c.lead v h cl
  obtain ⟨N, _, σ, π, e, ker, fix, z⟩ := c.quo (𝔉 := 𝔉)
  set Z := DifferentialGrading.X (n - p) ⊓ (d (M := A)).ker
  have st (γ a) (k : a ∈ Z) : τ γ a ∈ Z := ⟨c.st _ γ a k.1, (c.comm γ a).trans (by rw [show d a = 0 from k.2, map_zero])⟩
  obtain ⟨b, mb, fb, zb, y, my, eq⟩ := R.sub (p := p) (S := Z.map π) (map_mem_gammaSpaceModel m e fun _ a k => ⟨k.1, a, k.2, rfl⟩)
    (by rintro γ _ ⟨a, k, rfl⟩; exact ⟨_, st γ a k, e γ a⟩)
    (by simpa [cl, z, (Mor.refl 𝔉).comm e v v] using congrArg (mp 𝔉 𝔉 τ σ id π) (c.pr_tot_eq_d_pr_add_negOnePow_smul v x (p - 1)).symm) l
  obtain ⟨a, ma, rfl, za⟩ : ∃ a ∈ Z, π a = b ∧ (D < p → a = 0) := by
    by_cases k : D < p
    exacts [⟨0, zero_mem _, by simp [zb k]⟩, Exists.imp (fun a h => ⟨h.1, h.2, k.elim⟩) mb]
  obtain ⟨y, my', rfl⟩ := exists_mem_gammaSpaceModel_map_eq my e (fun i a => i = p + 1 ∧ a ∈ Z) fun i b ⟨k, a, m, e⟩ => ⟨a, ⟨k, m⟩, e⟩
  have mt : tn 𝔉 τ w a ∈ Col 𝔉 τ p Z := l.eq_or_lt.elim (fun k => R.mem ⟨k, ma⟩) fun k => by simp [za k]
  have := col_ker v (sub_mem m (add_mem mt (d_mem_gammaSpaceModel v my' fun _ _ k => ⟨by omega, k.2⟩))) st e (by simp [eq, e.tn, (Mor.refl 𝔉).comm e v v])
  obtain ⟨u, -, mu⟩ := c.kill (p := p) (n := n) v (gammaSpaceModel_mono this fun _ a k => ⟨k.1, k.2.1.1, (ker a).1 k.2.2⟩)
  refine ⟨a, ma.1, ma.2, (fix a).1 fb, za, y + u, ?_⟩
  rw [map_add, c.tot_cyc my']; convert add_mem rest mu using 1; abel

theorem reduce (R : Rep 𝔉 D w) (h : x ∈ Fil 𝔉 τ p n) (cl : tot x = 0) : ∃ y, x - tot y ∈ Fil 𝔉 τ D n := by
  obtain l | l := le_total p D
  · exact ⟨0, by rw [map_zero, sub_zero]; exact gammaSpaceModel_mono h fun _ _ k => ⟨by omega, k.2⟩⟩
  induction p, l using Int.le_induction generalizing x with
  | base => exact ⟨0, by simpa using h⟩
  | succ p l ih =>
    obtain ⟨a, -, -, -, z, y, m⟩ := c.step R h cl (by omega)
    rw [z (by omega), map_zero, sub_zero, add_sub_cancel_right] at m
    obtain ⟨u, m⟩ := ih (x := x - tot y) (h := m) (cl := by simp [cl, c.tot_tot R.valid])
    exact ⟨y + u, by rwa [map_add, ← sub_sub]⟩

theorem bounds (v : 𝔉.Valid) {u} (h : u ∈ Col 𝔉 τ p (DifferentialGrading.X r ⊓ Bd A)) (m : x - u ∈ Fil 𝔉 τ (p - 1) (p + r)) (cl : tot x = 0) :
    ∃ y ∈ Fil 𝔉 τ p (p + r + 1), tot y = x := by
  obtain ⟨y, my, e⟩ := c.kill (x := u) (p := p) (n := p + r) v (by rwa [add_sub_cancel_left])
  obtain ⟨y', m', e'⟩ := c.low v (add_mem m e) (by simp [cl, c.tot_tot v]) (by omega)
  exact ⟨y' + y, add_mem (gammaSpaceModel_mono m' fun _ _ k => ⟨by omega, k.2⟩) my, by simp [e']⟩

theorem exists_cycle (R : Rep 𝔉 D w) (m : a ∈ DifferentialGrading.X r) (cl : d a = 0) (inv : ∀ γ, τ γ a - a ∈ Bd A) :
    ∃ x, tot x = 0 ∧ x - tn 𝔉 τ w a ∈ Fil 𝔉 τ (D - 1) (D + r) ∧ (Fix τ a → x = tn 𝔉 τ w a) := by
  have v := R.valid
  have mt : tn 𝔉 τ w a ∈ Col 𝔉 τ D (DifferentialGrading.X r ⊓ (d (M := A)).ker) := R.mem ⟨rfl, m, cl⟩
  by_cases f : Fix τ a
  · exact ⟨_, by rw [c.tot_cyc mt, ← f.tn, f.d_tens v, R.cl, map_zero], by simp, fun _ => rfl⟩
  obtain ⟨N, _, σ, π, e, ker, fix, z⟩ := c.quo (𝔉 := 𝔉)
  have f' := (fix a).2 inv
  have := col_ker (p := D - 1) v (d_mem_gammaSpaceModel v mt fun _ _ k => ⟨by omega, k.2.1⟩) (c.st r) e
    (by rw [← (Mor.refl 𝔉).comm e v v, e.tn, ← f'.tn, f'.d_tens v, R.cl, map_zero])
  obtain ⟨y, my, e⟩ := c.bounds (p := D - 1) v (gammaSpaceModel_mono this fun _ a k => ⟨k.1, k.2.1, (ker a).1 k.2.2⟩)
    (by simp [c.tot_cyc mt]) (c.tot_tot v (tn 𝔉 τ w a))
  exact ⟨tn 𝔉 τ w a - y, by simp [e], by simpa [show D - 1 + r + 1 = D + r by omega] using my, f.elim⟩

theorem inj (R : Rep 𝔉 D w) (inv : ∀ γ, τ γ a - a ∈ Bd A) (m : tot y - tn 𝔉 τ w a ∈ Fil 𝔉 τ (D - 1) n) : a ∈ Bd A := by
  have v := R.valid
  obtain ⟨N, _, σ, π, e, ker, fix, z⟩ := c.quo (𝔉 := 𝔉)
  have f := (fix a).2 inv
  have := proj_eq_zero_of_mem_filtration m (sub_one_lt D)
  rw [map_sub, sub_eq_zero, c.pr_tot_eq_d_pr_add_negOnePow_smul v, proj_eq_self_of_mem_grading (col_deg (p := D) (S := ⊤) (R.mem (a := a) ⟨rfl, trivial⟩))] at this
  refine (ker a).1 (R.inj f (mp 𝔉 𝔉 τ σ id π (pr (D + 1) y)) ?_)
  rw [f.tn, ← e.tn, ← this]; simp [z, (Mor.refl 𝔉).comm e v v]

end ArtinAllFields.Ch.Cut.Cx
