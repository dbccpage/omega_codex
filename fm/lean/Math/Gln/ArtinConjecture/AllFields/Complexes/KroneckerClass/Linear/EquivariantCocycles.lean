import Gln.ArtinConjecture.AllFields.Complexes.KroneckerClass.Linear.Global
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical
namespace ArtinAllFields.Kron.Lin
open ArtinSoluble.Z.K (cob cob_apply cob_mem cob_congr cob_sub cob_cob IsCob IsPresheaf cochainRep Equivariant)
open Set
variable {V X A L I Γ : Type} [TopologicalSpace X] [CommRing A] [CompleteLattice L] [Group Γ]

variable (Γ) in
structure Action (S : Site V X A) where
  v : Γ → V → V
  x : Γ → X → X
  χ : Γ →* A
  v_one : ∀ u, v 1 u = u
  v_mul : ∀ γ δ u, v (γ * δ) u = v γ (v δ u)
  x_one : ∀ y, x 1 y = y
  x_mul : ∀ γ δ y, x (γ * δ) y = x γ (x δ y)
  free : ∀ γ u, v γ u = u → γ = 1
  cont : ∀ γ, Continuous (x γ)
  dom : ∀ γ, MapsTo (x γ) S.dom S.dom
  supp : ∀ γ (s : List V) y, x γ y ∈ S.supp (s.map (v γ)) ↔ y ∈ S.supp s
  sub : ∀ g ∈ S.sym, ∃ γ, (v γ, x γ, χ γ) = g
  gen : ∀ γ, ∃ a b, γ = a * b ∧ (v a, x a, χ a) ∈ S.sym ∧ (v b, x b, χ b) ∈ S.sym

variable {S : Site V X A} {ker : I → L} {n k : ℕ} {c : List V → Set X → A} {U : Set X}

namespace Action
variable (α : Action Γ S) (γ : Γ)

@[simp] theorem x_inv (y) : α.x γ (α.x γ⁻¹ y) = y := by simp [← α.x_mul, α.x_one]
def homeo : X ≃ₜ X := ⟨⟨α.x γ, α.x γ⁻¹, fun y => by simp [← α.x_mul, α.x_one], α.x_inv γ⟩, α.cont γ, α.cont γ⁻¹⟩
theorem test (u : IsTest S.dom U) : IsTest S.dom (α.x γ '' U) := u.image (α.homeo γ) (α.dom γ)

abbrev mulAction : MulAction Γ V := { smul := α.v, one_smul := α.v_one, mul_smul := α.v_mul }

def rep : Representation A Γ (Set X → A) where
  toFun γ := α.χ γ⁻¹ • LinearMap.funLeft A A (α.x γ⁻¹ '' ·)
  map_one' := by ext; simp [α.x_one]
  map_mul' _ _ := by ext; simp [α.x_mul, image_image]; ring

def tw (c : List V → Set X → A) (s : List V) (U : Set X) : A := α.χ γ * c (s.map (α.v γ)) (α.x γ '' U)

theorem presheaf {Z : List V → Set X} (mono : ∀ s s', s ⊆ s' → Z s ⊆ Z s') (inv : ∀ γ (s : List V) y, α.x γ y ∈ Z (s.map (α.v γ)) ↔ y ∈ Z s) :
    letI := α.mulAction; IsPresheaf α.rep (sheaf A S.dom Z) := by
  let _ := α.mulAction
  refine ⟨fun _ h => h.2.2 rfl, fun s s' sub m h => ⟨h.1, fun U u d => h.2.1 U u (d.mono_right (mono _ _ sub)),
    fun e => h.2.2 (by simpa [e] using sub)⟩, fun γ s m h => ⟨(h.1.image (α.homeo γ⁻¹) (α.dom _)).const_mul _, fun U u d => ?_,
    fun e => by rw [h.2.2 (by simpa using e), map_zero]⟩⟩
  refine mul_eq_zero_of_right _ (h.2.1 _ (α.test _ u) (Set.disjoint_left.2 ?_))
  rintro _ ⟨y, hy, rfl⟩
  rw [← inv γ, x_inv]
  exact Set.disjoint_left.1 d hy

theorem isCochain {Q : ℕ → Prop} (eqv : letI := α.mulAction; Equivariant α.rep c) (mem : ∀ s : List V, Q s.length → c s ∈ sheaf A S.dom S.supp s) :
    S.IsCochain (part Q c) := by
  let _ := α.mulAction
  have mem' (s) : part Q c s ∈ sheaf A S.dom S.supp s := by rw [part]; split_ifs with h; exacts [mem s h, zero_mem _]
  refine ⟨(mem' _).2.2 rfl, fun s _ => (mem' s).1, fun s U _ => (mem' s).2.1 U, fun g hg s U _ _ => ?_⟩
  obtain ⟨γ, rfl⟩ := α.sub g hg
  have : α.tw γ⁻¹⁻¹ c s U = c s U := congrFun₂ (ArtinSoluble.Z.K.equivariant_iff.1 eqv γ⁻¹) s U
  by_cases h : Q s.length
  · simpa [part, h, tw] using this
  · simp [part, h]
end Action

namespace Geom
variable [T2Space X] [LocallyCompactSpace X] [TotallyDisconnectedSpace X] (g : Geom S ker n)
include g

theorem mem (h : S.IsCochain c) (s) : c s ∈ sheaf A S.dom S.supp s :=
  ⟨h.dist s (g.allowed s), fun U => h.supp s U (g.allowed s), fun e => e ▸ h.nil⟩

theorem raw (h : S.IsCocycle k c) : Raw S c := ⟨g.mem h.toIsCochain, fun s U u => (cob_apply ..).trans (h.closed s U (g.allowed s) u)⟩

theorem exactAt {r : ℕ} (hr : r < n + 1) :
    ArtinSoluble.Z.K.ExactAt (fun s => (sheaf A S.dom S.supp s : Set (Set X → A))) (fun s => sheaf A S.dom (fun _ => ∅) s) r :=
  fun c a b => g.isCob hr.le c a (fun s l => (mem_sheaf_empty.1 (b s l)).1) fun e => (hr.ne e).elim

theorem tw_eq (α : Action Γ S) (h : S.IsCocycle k c) (γ s U) (u : IsTest S.dom U) : α.tw γ c s U = c s U := by
  obtain ⟨a, b, rfl, ha, hb⟩ := α.gen γ
  rw [← h.sym _ hb s U (g.allowed _) u, ← h.sym _ ha _ _ (g.allowed _) (α.test b u), Action.tw, funext (α.v_mul a b)]
  simp [α.x_mul, image_image, Function.comp_def]; ring

theorem isExact (α : Action Γ S) (hk : k ≤ n) (h : S.IsCocycle k c) (cubes : k = n → g.HasSym c 0) : S.IsExact c := by
  let _ := α.mulAction
  obtain ⟨e, eqv, -, mem, eq⟩ := IsCob.exists_equivariant (d := k + 1) (ρ := α.rep) α.free (α.presheaf (fun _ _ => g.supp_mono) α.supp)
    (α.presheaf (Z := fun _ => ∅) (by simp) (by simp)) (fun s m h => ⟨h.1, fun U u _ => h.2.1 U u (by simp), h.2.2⟩) k.succ_ne_zero
    (fun r _ => g.exactAt (by omega)) (g.isCob (by omega) c (fun s _ => (g.raw h).mem s) (fun s _ => (g.raw h).closed s) fun _ => cubes (by omega))
    fun γ s l => mem_sheaf_empty.2 ⟨fun U u => sub_eq_zero.2 (g.tw_eq α h γ⁻¹ s U u), fun e => by simp [e] at l⟩
  refine ⟨part (· = k) e, α.isCochain eqv fun s l => mem s (by omega), fun s U _ u => ?_⟩
  rw [← cob_apply, cob_part (· = k + 1) (by simp), part]
  split_ifs with l
  exacts [sub_eq_zero.1 ((mem_sheaf_empty.1 (eq s l)).1 U u), congrFun (h.deg s l) U]

theorem exists_cocycle (α : Action Γ S) {σ} (hσ : g.IsSym σ) (inv : ∀ γ c, Raw S c → g.HasSym c σ → g.HasSym (α.tw γ c) σ) :
    ∃ c, S.IsCocycle n c ∧ g.HasSym c σ := by
  let _ := α.mulAction
  obtain ⟨c, raw, sym⟩ := g.exists_cochain_hasSymbol hσ
  have pre := α.presheaf (fun _ _ => g.supp_mono) α.supp
  have key (γ) : IsCob (sheaf A S.dom S.supp) (sheaf A S.dom fun _ => ∅) (n + 1) (α.tw γ⁻¹ c - c) := by
    refine g.isCob le_rfl _ (fun s _ => sub_mem ?_ (raw.mem s)) (fun s _ U u => ?_) fun _ t U l b u k => ?_
    · have := pre.smul γ _ _ (raw.mem (s.map (γ⁻¹ • ·)))
      rwa [show (s.map (γ⁻¹ • ·)).map (γ • ·) = s by simp [Function.comp_def]] at this
    · have a := raw.closed s U u
      have b := raw.closed (s.map (α.v γ⁻¹)) _ (α.test γ⁻¹ u)
      simp only [ArtinSoluble.Z.K.cob_map, cob_apply] at a b
      simp [cob_apply, cob_sub, Action.tw, ArtinSoluble.Z.K.cob_mul, a, b]
    · simp [geom_cube_sub, inv γ⁻¹ c raw sym t U l b u k, sym t U l b u k]
  obtain ⟨c', eqv, e, mem, eq⟩ := ArtinSoluble.Z.K.exists_equivariant (d := n + 1) (c := c) (ρ := α.rep) α.free pre
    (α.presheaf (Z := fun _ => ∅) (by simp) (by simp)) (fun s m h => ⟨h.1, fun U u _ => h.2.1 U u (by simp), h.2.2⟩) n.succ_ne_zero
    (fun r => g.exactAt) key
  have mem' (s) : part (· = n) e s ∈ sheaf A S.dom S.supp s := by rw [part]; split_ifs with h; exacts [mem s (by omega), zero_mem _]
  have val {U} (u : IsTest S.dom U) (s : List V) (l : s.length = n + 1) : c' s U = (c - cob (part (· = n) e)) s U := by
    have : c s U - c' s U - cob e s U = 0 := (mem_sheaf_empty.1 (eq s l)).1 U u
    rw [Pi.sub_apply, Pi.sub_apply, cob_part (· = n + 1) (by simp), part, if_pos l]
    linear_combination -this
  generalize part (· = n) e = e at mem' val
  refine ⟨part (· = n + 1) c', ⟨α.isCochain eqv fun s l => ?_, fun s l => part_neg l, fun s U _ u => ?_⟩, fun t U l b u k => ?_⟩
  · have := sub_mem (raw.mem s) (cob_mem (s := s) fun r sub _ => pre.mono sub (mem' r))
    exact ⟨this.1.congr fun U u => val u s l, fun U u d => (val u s l).trans (this.2.1 U u d), fun e => by simp [e] at l⟩
  · rw [← cob_apply, cob_part (· = n + 2) (by simp), part]
    split_ifs with l
    · rw [cob_apply, cob_congr fun r _ _ => val u r (by omega)]
      simpa [cob_sub, cob_apply] using raw.closed s U u
    · rfl
  · rw [g.cube_congr₂ (c' := c') fun s _ => part_pos (by omega), geom_cube_apply, g.cube_congr₂ fun s _ => val u s (by omega), ← geom_cube_apply, geom_cube_sub]
    simp [sym t U l b u k, g.hasSym_cob mem' t U l b u k]

end Geom
end ArtinAllFields.Kron.Lin
