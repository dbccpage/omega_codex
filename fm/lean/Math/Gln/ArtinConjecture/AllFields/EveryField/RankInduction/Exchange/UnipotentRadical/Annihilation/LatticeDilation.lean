import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.Tori.Coboundary
import Gln.ArtinConjecture.AllFields.PatchedComplexes.BruhatCochains.StandardResolution
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.RankInduction₂.UnipotentRadical₂.RadicalAnnihilation
open ArtinSoluble.Z.K (cob cob_map map_cob prism map_prism cob_prism prism_mem cobHom cob_cob)
variable {Γ V V' V'' H : Type} [AddCommGroup H] {τ : Γ → H →+ H} {a : Γ → V → V} {a' : Γ → V' → V'} {c : List V → H}

def pull (u : V' → V) : (List V → H) →+ List V' → H := .mk' (fun c s => c (s.map u)) fun _ _ => rfl

theorem pull_apply (u : V' → V) (s) : pull u c s = c (s.map u) := rfl
theorem pull_pull (u : V' → V) (v : V'' → V') : pull v (pull u c) = pull (fun x => u (v x)) c := funext fun _ => congrArg c List.map_map
@[simp] theorem pull_id : pull (fun x => x) c = c := funext fun s => congrArg c s.map_id
theorem cob_pull (u : V' → V) : cobHom (pull u c) = pull u (cobHom c) := funext fun s => (cob_map u c s).symm

theorem cob_prism' (z : cobHom c = 0) (u v : V' → V) : cobHom (prism u v c) = pull v c - pull u c := funext fun s =>
  (cob_prism u v c s).trans (sub_eq_self.2 (prism_mem (S := (⊥ : AddSubgroup H)) fun t _ _ => congrFun z t))

variable (τ a) in
def eqv : AddSubgroup (List V → H) where
  carrier := {c | c [] = 0 ∧ ∀ γ (s : List V), c (s.map (a γ)) = τ γ (c s)}
  zero_mem' := by simp
  add_mem' h k := by simp [h.1, h.2, k.1, k.2]
  neg_mem' h := by simp [h.1, h.2]

theorem cob_eqv (h : c ∈ eqv τ a) : cobHom c ∈ eqv τ a := ⟨rfl, by simp [cob_map, map_cob, h.2]⟩

theorem pull_eqv (h : c ∈ eqv τ a) {u : V' → V} (e : ∀ γ x, u (a' γ x) = a γ (u x)) : pull u c ∈ eqv τ a' :=
  ⟨h.1, by simp [pull_apply, ← h.2, Function.comp_def, e]⟩

theorem prism_eqv (h : c ∈ eqv τ a) {u v : V' → V} (e : ∀ γ x, u (a' γ x) = a γ (u x)) (f : ∀ γ x, v (a' γ x) = a γ (v x)) : prism u v c ∈ eqv τ a' :=
  ⟨rfl, fun γ s => by simp only [ArtinAllFields.Cx.StandardResolution₂.prism_map u v (a γ) (e γ) (f γ), h.2, map_prism]⟩

def sh (n : ℤ) : (List (V × ℤ) → H) →+ List (V × ℤ) → H := pull fun x => (x.1, n + x.2)

variable {q : ℕ} (q0 : q ≠ 0) (hq : ∀ x : H, q • x = 0)
include q0 hq

theorem exists_periodic {Φ : List (V × ℤ) → H} (h : Φ ∈ eqv τ fun γ x => (a γ x.1, x.2)) (z : cobHom Φ = 0) (inv : sh 1 Φ = Φ) :
    ∃ b ∈ eqv τ fun γ (x : V × ℤ) => (a γ x.1, x.2), sh q b = b ∧ cobHom b = Φ - pull (fun x => (x.1, 0)) Φ := by
  set P := eqv τ fun γ (x : V × ℤ) => (a γ x.1, x.2)
  have S (n) {c} (h : c ∈ P) : sh n c ∈ P := pull_eqv h fun _ _ => rfl
  have SS (m n) (c : List (V × ℤ) → H) : sh m (sh n c) = sh (n + m) c := by simp only [sh, pull_pull, add_assoc]
  have S0 (c : List (V × ℤ) → H) : sh 0 c = c := by simp [sh]
  have DS (n) (c : List (V × ℤ) → H) : cobHom (sh n c) = sh n (cobHom c) := cob_pull _
  obtain ⟨b, pb, db⟩ : ∃ b ∈ P, cobHom b = Φ - pull (fun x => (x.1, 0)) Φ :=
    ⟨prism (fun x => (x.1, 0)) (fun x => x) Φ, prism_eqv h (fun _ _ => rfl) fun _ _ => rfl, by rw [cob_prism' z, pull_id]⟩
  have κ : cobHom (sh 1 b - b) = 0 := by rw [map_sub, DS, db, map_sub, inv, sh, pull_pull, sub_self]
  have (n : ℕ) : sh n b - b - n • (sh 1 b - b) ∈ P.map cobHom := by
    induction n with
    | zero => simp only [Nat.cast_zero, S0, zero_smul, sub_self, zero_mem]
    | succ n ih =>
      have : sh n (sh 1 b - b) - sh 0 (sh 1 b - b) ∈ P.map cobHom := ⟨prism (fun x => (x.1, 0 + x.2)) (fun x => (x.1, n + x.2)) _,
        prism_eqv (sub_mem (S 1 pb) pb) (fun _ _ => rfl) fun _ _ => rfl, cob_prism' κ _ _⟩
      convert add_mem ih this using 1
      rw [S0, map_sub, SS, Nat.cast_succ, add_comm (1 : ℤ), succ_nsmul]; abel
  obtain ⟨e, pe, de⟩ := this q
  rw [show q • (sh 1 b - b) = 0 from funext fun _ => hq _, sub_zero] at de
  obtain ⟨F, hF⟩ := ArtinAllFields.Cx.Tori.exists_prim fun n => (⟨_, S (q * n) pe⟩ : P)
  obtain ⟨E, pE, hE⟩ : ∃ E : ℤ → List (V × ℤ) → H, (∀ n, E n ∈ P) ∧ ∀ n, sh q (E (n + 1)) - E n = e := ⟨fun n => sh (-(q * n)) (F n), fun n => S _ (F n).2, fun n => by
    rw [SS, show -(q * (n + 1)) + q = -(q * n) by ring, ← map_sub, ← AddSubgroup.coe_sub, hF, SS, add_neg_cancel, S0]⟩
  let f (s : List (V × ℤ)) := s.head?.elim 0 fun x => E (x.2 / q) s
  have pf : f ∈ P := ⟨rfl, fun γ s => by rcases s with _ | ⟨x, s⟩; exacts [(map_zero _).symm, (pE _).2 γ (x :: s)]⟩
  have sf : sh q f - f = e := by
    ext (_ | ⟨x, s⟩)
    · exact (sub_self _).trans pe.1.symm
    rw [← hE (x.2 / q), ← Int.add_mul_ediv_right _ _ (mod_cast q0), one_mul, add_comm]; rfl
  refine ⟨b - cobHom f, sub_mem pb (cob_eqv pf), ?_, ?_⟩
  · rw [map_sub, sub_eq_sub_iff_sub_eq_sub, ← DS, ← map_sub, sf, de]
  · rw [map_sub, db, sub_eq_self]; exact funext fun _ => cob_cob

theorem dilate [AddCommGroup V] [AddCommGroup Γ] [Module.Free ℤ Γ] [Module.Finite ℤ Γ] {f : Γ →+ V} (inj : Function.Injective f) (β : Γ →+ V)
    (h : c ∈ eqv τ (f · + ·)) (z : cobHom c = 0) (inv : ∀ γ, pull (β γ + ·) c = c) {u : V → V} (hu : ∀ γ x, u (f γ + x) = q • β γ + (f γ + u x)) :
    pull u c - c ∈ (eqv τ (f · + ·)).map cobHom := by
  obtain ⟨r, hr⟩ : ∃ r : V → Γ, ∀ γ x, r (f γ + x) = γ + r x := by
    obtain ⟨s, a, b⟩ := ArtinAllFields.Cx.Tori.exists_rep (LinearMap.range f.toIntLinearMap)
    choose r a using a
    replace a : ∀ x, f (r x) = s x - x := a
    exact ⟨(-r ·), fun γ x => inj (by simp only [map_add, map_neg, a, b (f γ) ⟨γ, rfl⟩]; abel)⟩
  let U (g : Γ →ₗ[ℤ] Γ) (x : V) := q • β (g (r x)) + x
  have hU (g γ x) : U g (f γ + x) = q • β (g γ) + (f γ + U g x) := by simp only [U, hr, map_add, smul_add]; abel
  have hc (g : Γ →ₗ[ℤ] Γ) : c ∈ eqv τ fun γ x => q • β (g γ) + (f γ + x) :=
    ⟨h.1, fun γ s => by simpa [pull_apply, Function.comp_def] using (congrFun (inv (q • g γ)) _).trans (h.2 γ s)⟩
  have step (g) (l : Γ →ₗ[ℤ] ℤ) (w : Γ) : pull (U (l.smulRight w + g)) c - pull (U g) c ∈ (eqv τ (f · + ·)).map cobHom := by
    obtain ⟨b, pb, sb, db⟩ := exists_periodic q0 hq (a := fun γ x => q • β (g γ) + (f γ + x)) (pull_eqv (hc g) (u := fun x : V × ℤ => x.2 • β w + x.1) fun _ _ => by abel)
      (by rw [cob_pull, z, map_zero]) (by
        conv_rhs => rw [← inv w]
        simp only [sh, pull_pull, add_smul, one_smul, add_assoc])
    have per (n : ℤ) : sh (n * q) b = b := (Function.Periodic.int_mul_eq (f := (sh · b)) (c := (q : ℤ)) (fun n => by
      conv_rhs => rw [← sb]
      simp only [sh, pull_pull, add_comm n q, add_assoc]) n).trans (by simp [sh])
    refine ⟨pull (fun x => (U g x, l (r x) * q)) b, ⟨pb.1, fun γ s => ?_⟩, ?_⟩
    · refine .trans ?_ ((congrFun (per (l γ)) _).trans (pb.2 γ _))
      simp only [sh, pull_apply, List.map_map, Function.comp_def, hU, hr, map_add, add_mul]
    · simp only [cob_pull, db, map_sub, pull_pull, zero_smul, zero_add]
      congr 3; ext x
      simp only [U, LinearMap.add_apply, LinearMap.smulRight_apply, map_add, map_zsmul]; module
  let e := Module.Free.chooseBasis ℤ Γ
  have (t : Finset _) : pull (U (∑ i ∈ t, (e.coord i).smulRight (e i))) c - c ∈ (eqv τ (f · + ·)).map cobHom := by
    induction t using Finset.induction with
    | empty => simp [U, -AddSubgroup.mem_map]
    | insert i t n ih => rw [Finset.sum_insert n, ← sub_add_sub_cancel]; exact add_mem (step ..) ih
  specialize this .univ
  rw [show ∑ i, (e.coord i).smulRight (e i) = .id by ext; simp] at this
  rw [← sub_add_sub_cancel]
  exact add_mem ⟨_, prism_eqv (hc .id) (hU .id) hu, cob_prism' z _ _⟩ this

end ArtinAllFields.EF.RankInduction₂.UnipotentRadical₂.RadicalAnnihilation
