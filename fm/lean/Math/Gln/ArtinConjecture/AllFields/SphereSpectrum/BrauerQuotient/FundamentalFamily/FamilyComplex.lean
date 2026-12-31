import Gln.ArtinConjecture.AllFields.SphereSpectrum.BrauerQuotient.FundamentalFamily.CocompactChains
import Gln.ArtinConjecture.AllFields.Chains.Duality
noncomputable section
open scoped Classical
open Function MulAction
open ArtinSoluble.Z.K (cob_mem cob_congr cob_map cob_apply map_cob cob_smul cob_sub cob_add cob_cob cob_cons)
namespace ArtinAllFields.SphereSpectrum.BrauerQuotient.F
open Ch Ch.Fn
variable (p N : ℕ) {n : ℕ} [Fact p.Prime] (K 𝒜 : Type) [Field K] [MulAction (GeneralLinearOver K N) 𝒜]

def eqv : Submodule (ZMod p) (List 𝒜 → Fun p N K) where
  carrier := {x | ∀ (γ : GeneralLinearOver K N) a t, x (γ • a) (γ • t) = x a t}
  zero_mem' _ _ _ := rfl
  add_mem' a b γ _ _ := by simp [a γ, b γ]
  smul_mem' _ _ a γ _ _ := by simp [a γ]

def fm (n : ℕ) : Submodule (ZMod p) (List 𝒜 → Fun p N K) where
  carrier := {x | x [] = 0 ∧ x ∈ eqv p N K 𝒜 ∧ ∀ a, x a ∈ cocompactChains p N K (n + a.length - 1)}
  zero_mem' := ⟨rfl, zero_mem _, fun _ => zero_mem _⟩
  add_mem' a b := ⟨by simp [a.1, b.1], add_mem a.2.1 b.2.1, fun _ => add_mem (a.2.2 _) (b.2.2 _)⟩
  smul_mem' r _ a := ⟨by simp [a.1], Submodule.smul_mem _ r a.2.1, fun _ => Submodule.smul_mem _ r (a.2.2 _)⟩

def dF : Module.End (ZMod p) (List 𝒜 → Fun p N K) := AddMonoidHom.toZModLinearMap p <|
  .mk' (fun x a => (-1 : ZMod p) ^ a.length • (dl p N K (x a) - cob x a)) fun x y => funext fun a => by
    simp only [Pi.add_apply, map_add, show cob (x + y) a = _ from cob_add]; module

def AllStabilizersNeat : Prop := ∀ v : 𝒜, IsNeat (stabilizer (GeneralLinearOver K N) v)

variable {p N K 𝒜} {x y : List 𝒜 → Fun p N K} {a : List 𝒜}

theorem familyDifferential_apply : dF p N K 𝒜 x a = (-1 : ZMod p) ^ a.length • (dl p N K (x a) - cob x a) := rfl

theorem familyDifferential_eq_zero_iff : dF p N K 𝒜 x = 0 ↔ ∀ a, dl p N K (x a) = cob x a := funext_iff.trans (by simp [familyDifferential_apply, sub_eq_zero])

theorem familyDifferential_singleton (h : x ∈ fm p N K 𝒜 n) (v) : dF p N K 𝒜 x [v] = -dl p N K (x [v]) := by simp [familyDifferential_apply, cob_cons, h.1]

theorem family_singleton_mem_cocompact_chains (h : x ∈ fm p N K 𝒜 n) (v) : x [v] ∈ cocompactChains p N K n := h.2.2 [v]

theorem closed_family_vertex_sub_mem_null (h : x ∈ fm p N K 𝒜 n) (cl : dF p N K 𝒜 x = 0) (v w) : x [v] - x [w] ∈ null p N K n :=
  ⟨_, h.2.2 [w, v], by simp [familyDifferential_eq_zero_iff.1 cl, cob_cons]⟩

theorem cob_eqv (h : x ∈ eqv p N K 𝒜) : cob x ∈ eqv p N K 𝒜 := fun γ a t => by
  rw [cob_apply, cob_apply, smul_list γ a, cob_map]; exact cob_congr fun b _ _ => h γ b t

theorem familyDifferential_familyDifferential (h : x ∈ fm p N K 𝒜 n) : dF p N K 𝒜 (dF p N K 𝒜 x) = 0 := familyDifferential_eq_zero_iff.2 fun a => by
  rw [cob_congr (c := dF p N K 𝒜 x) (c' := fun b => (-(-1 : ZMod p) ^ a.length) • (dl p N K (x b) - cob x b))
    fun b _ e => by simp [familyDifferential_apply, ← e, pow_succ], cob_smul, cob_sub, cob_cob]
  simp [familyDifferential_apply, cocompact_boundary_boundary (h.2.2 a), map_cob]

theorem stab_eq (a : List 𝒜) : stab (toPermHom (GeneralLinearOver K N) 𝒜) a = stabilizer (GeneralLinearOver K N) a := by
  ext γ; simpa [mem_stab, smul_list] using (List.map_inj_left (f := (γ • ·)) (g := id) (l := a)).symm

theorem stab_one (v : 𝒜) : stab (toPermHom (GeneralLinearOver K N) 𝒜) [v] = stabilizer (GeneralLinearOver K N) v := Subgroup.ext fun _ => mem_stab₁

theorem AllStabilizersNeat.list (nt : AllStabilizersNeat N K 𝒜) (ne : a ≠ []) : IsNeat (stabilizer (GeneralLinearOver K N) a) := by
  obtain ⟨v, m⟩ := List.exists_mem_of_ne_nil a ne
  simp only [AllStabilizersNeat, ← stab_one] at nt
  have le := stab_anti (α := toPermHom (GeneralLinearOver K N) 𝒜) (show [v] ⊆ a by simpa)
  rw [← stab_eq]
  exact ⟨.trans ⟨⟨stab_index (good := .univ) (fun a _ b _ => (nt a).1.trans (nt b).1.symm) (by simp) (List.mem_singleton_self v) trivial⟩,
    ⟨by simp [Subgroup.relIndex_eq_one.2 le]⟩⟩ (nt v).1, fun γ k => (nt v).2 γ (le k)⟩

theorem AllStabilizersNeat.sup (nt : AllStabilizersNeat N K 𝒜) (nil : x [] = 0) (h : x a ∈ cocompactChains p N K n) : Sup (tits K N) (stabilizer (GeneralLinearOver K N) a) n (x a) := by
  obtain rfl | ne := eq_or_ne a []
  · rw [nil]; exact .zero
  · exact sup_tits_of_mem_bch (nt.list ne) h

structure IsLoc (Q : Submodule (ZMod p) (List 𝒜 → Fun p N K)) : Prop where
  cob : ∀ y ∈ Q, cob y ∈ Q
  len : ∀ y : ℕ → List 𝒜 → Fun p N K, (∀ l, y l ∈ Q) → (fun a => y a.length a) ∈ Q

theorem loc_eqv : IsLoc (eqv p N K 𝒜) := ⟨fun _ => cob_eqv, fun y h γ a t => by simp [h _ γ]⟩

theorem IsLoc.inf {Q Q' : Submodule (ZMod p) (List 𝒜 → Fun p N K)} (h : IsLoc Q) (k : IsLoc Q') : IsLoc (Q ⊓ Q') :=
  ⟨fun y m => ⟨h.1 y m.1, k.1 y m.2⟩, fun y m => ⟨h.2 y fun l => (m l).1, k.2 y fun l => (m l).2⟩⟩

theorem IsLoc.solve {Q} (loc : IsLoc Q) (le : Q ≤ eqv p N K 𝒜) (h : x ∈ fm p N K 𝒜 n) (q : x ∈ Q) (cl : dF p N K 𝒜 x = 0)
    (sol : ∀ l, ∀ z ∈ Q, z [] = 0 → (∀ a, z a ∈ cocompactChains p N K (n + l) ∧ dl p N K (z a) = 0) → (l = 0 → ∀ a, z a ≠ 0 → ∃ v, z a = -x [v]) →
      ∃ y ∈ Q, ∀ a, y a ∈ cocompactChains p N K (n + l + 1) ∧ dl p N K (y a) = z a) : ∃ y ∈ fm p N K 𝒜 (n + 1), y ∈ Q ∧ dF p N K 𝒜 y = x := by
  let r (l : ℕ) (y : List 𝒜 → Fun p N K) a := (-1 : ZMod p) ^ (l + 1) • x a + Ch.cob y a
  let G (l : ℕ) (y : List 𝒜 → Fun p N K) := y ∈ Q ∧ (∀ a, y a ∈ cocompactChains p N K (n + l)) ∧ (l = 0 → y = 0) ∧ ∀ a : List 𝒜, a.length = l + 1 → dl p N K (r l y a) = 0
  have step l y (g : G l y) : ∃ y', G (l + 1) y' ∧ ∀ a : List 𝒜, a.length = l + 1 → dl p N K (y' a) = r l y a := by
    obtain ⟨y', q', k⟩ := sol l _ (loc.len (fun m => if m = l + 1 then r l y else 0) fun m => by
      split_ifs; exacts [add_mem (Q.smul_mem _ q) (loc.cob y g.1), zero_mem _]) (by simp) (fun a => by
      split_ifs with e
      · exact ⟨add_mem (Submodule.smul_mem _ _ (mem_bch_cast_degree (h.2.2 a))) (cob_mem fun b _ _ => g.2.1 b), g.2.2.2 a e⟩
      · simp) (by
      rintro rfl a
      split_ifs with e
      · obtain ⟨v, rfl⟩ := List.length_eq_one_iff.1 e
        exact fun _ => ⟨v, by simp [r, cob_cons, g.2.2.1]⟩
      · simp)
    have e (a : List 𝒜) (e : a.length = l + 1) : dl p N K (y' a) = r l y a := by rw [(k a).2, if_pos e]
    refine ⟨y', ⟨q', fun a => (k a).1, by simp, fun a len => ?_⟩, e⟩
    rw [map_add, map_cob, cob_congr fun b _ _ => e b (by omega), cob_add, cob_smul, cob_cob, map_smul, familyDifferential_eq_zero_iff.1 cl]
    module
  choose! nx good eq using step
  let Y : ℕ → List 𝒜 → Fun p N K := fun l => Nat.rec 0 nx l
  have g l : G l (Y l) := by
    induction l with
    | succ l ih => exact good l _ ih
    | zero =>
      refine ⟨zero_mem _, fun _ => zero_mem _, fun _ => rfl, fun a e => ?_⟩
      obtain ⟨v, rfl⟩ := List.length_eq_one_iff.1 e
      simp [r, Y, familyDifferential_eq_zero_iff.1 cl, cob_cons, h.1]
  have m := loc.len Y fun l => (g l).1
  refine ⟨_, ⟨rfl, le m, fun a => mem_bch_cast_degree ((g a.length).2.1 a)⟩, m, funext fun a => ?_⟩
  rcases a with _ | ⟨v, a⟩
  · simp [familyDifferential_apply, Y, h.1]
  rw [familyDifferential_apply, show dl p N K (Y (v :: a).length (v :: a)) = _ from eq _ _ (g a.length) (v :: a) rfl,
    cob_congr (c' := Y a.length) fun b _ e => by rw [Nat.succ_injective e]]
  simp [r, smul_smul, ← mul_pow]

variable [NumberField K]

theorem familyDifferential_mem (h : x ∈ fm p N K 𝒜 (n + 1)) : dF p N K 𝒜 x ∈ fm p N K 𝒜 n := by
  refine ⟨by simp [familyDifferential_apply, h.1], fun γ a t => ?_, fun a => ?_⟩
  · simp only [familyDifferential_apply, Pi.smul_apply, Pi.sub_apply, length_smul, cob_eqv h.2.1 γ, ← cocompact_boundary_smul (h.2.2 _), h.2.1 γ]
  · rw [familyDifferential_apply]; exact Submodule.smul_mem _ _ (sub_mem (mem_bch_cast_degree (cocompact_boundary_mem (h.2.2 a))) (cob_mem fun b _ _ => mem_bch_cast_degree (h.2.2 b)))

variable [NumberField.IsTotallyComplex K] [NeZero N]

theorem AllStabilizersNeat.exact_in (nt : AllStabilizersNeat N K 𝒜) {Q} (loc : IsLoc Q) (mono : ∀ z ∈ Q, ∀ y : List 𝒜 → Fun p N K, (∀ a, z a = 0 → y a = 0) → y ∈ Q) (le : dimX K N ≤ n)
    (h : x ∈ fm p N K 𝒜 n) (q : x ∈ Q) (cl : dF p N K 𝒜 x = 0) (top : n = dimX K N → ∀ v, x [v] ∈ null p N K n) :
    ∃ y ∈ fm p N K 𝒜 (n + 1), y ∈ Q ∧ dF p N K 𝒜 y = x := by
  refine ((loc.inf loc_eqv).solve inf_le_right h ⟨q, h.2.1⟩ cl fun l z q nil k lo => ?_).imp fun _ k => ⟨k.1, k.2.1.1, k.2.2⟩
  obtain ⟨f, hf⟩ := exists_fund_tits (toPermHom (GeneralLinearOver K N) (List 𝒜))
  obtain ⟨y, sol, e⟩ := eqv_choice (fun (γ : GeneralLinearOver K N) (a : List 𝒜) => γ • a) (fun γ (w : Fun p N K) t => w (γ⁻¹ • t)) (one_smul _) mul_smul
    (by simp [mul_smul]) (fun a w => (w ∈ cocompactChains p N K (n + l + 1) ∧ dl p N K w = z a) ∧ (z a = 0 → w = 0))
    (fun γ a w ⟨⟨m, e⟩, o⟩ => ⟨⟨mv_mem m _, funext fun t => by rw [cocompact_boundary_smul m, e, ← q.2 γ, smul_inv_smul]⟩, fun e => by
      rw [o (funext fun t => by rw [← q.2 γ, e]; rfl)]; rfl⟩) fun a => by
    by_cases o : z a = 0
    · exact ⟨0, by simp [o], fun _ _ => rfl⟩
    have n' := nt.list (a := a) (by rintro rfl; exact o nil)
    have du := hf.dual a (by rwa [Set.mem_setOf_eq, stab_one])
    rw [stab_one] at du
    obtain ⟨w, m, e, inv⟩ := periodic n' du (Nat.le_add_right_of_le le) (k a).1 (k a).2 (fun γ m t => by rw [← q.2 γ a t, mem_stabilizer_iff.1 m]) fun e => by
      obtain rfl : l = 0 := by omega
      obtain ⟨v, k⟩ := lo rfl a o
      exact k ▸ neg_mem (top e v)
    exact ⟨w, ⟨⟨m, e⟩, (absurd · o)⟩, fun γ e => funext (inv _ (inv_mem e))⟩
  exact ⟨y, ⟨mono z q.1 y fun a => (sol a).2, fun γ a t => by simp [e]⟩, fun a => (sol a).1⟩

theorem AllStabilizersNeat.exact (nt : AllStabilizersNeat N K 𝒜) (le : dimX K N ≤ n) (h : x ∈ fm p N K 𝒜 n) (cl : dF p N K 𝒜 x = 0)
    (top : n = dimX K N → ∀ v, x [v] ∈ null p N K n) : ∃ y ∈ fm p N K 𝒜 (n + 1), dF p N K 𝒜 y = x := by
  simpa using nt.exact_in (Q := ⊤) ⟨by simp, by simp⟩ (by simp) le h trivial cl top

end ArtinAllFields.SphereSpectrum.BrauerQuotient.F
