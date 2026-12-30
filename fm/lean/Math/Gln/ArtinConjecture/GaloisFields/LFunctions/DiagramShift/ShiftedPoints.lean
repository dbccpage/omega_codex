import Gln.ArtinConjecture.GaloisFields.LFunctions.DiagramShift.GaussianDecay
set_option autoImplicit false
open MeasureTheory Complex Filter Set
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.IdlePieceShift
open ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies ArtinGalois.A6 ArtinGalois.LabelledConfigurationBounds

section pieces
variable {m r n : ℕ} (d : Dg m r n)

lemma mem_piece_self (a : Fin m) : a ∈ d.piece a := ⟨SimpleGraph.Reachable.refl a, rfl⟩

lemma g_of_mem_piece {a b : Fin m} (h : b ∈ d.piece a) : d.g b = d.g a := h.2

lemma mem_piece_of_edge (hv : d.Valid) {a b b' : Fin m} (hb : b ∈ d.piece a)
    (he : (b, b') ∈ d.Edges₂ ∨ (b', b) ∈ d.Edges₂) (hg : d.g b' = d.g b) : b' ∈ d.piece a := by
  refine ⟨?_, hg.trans hb.2⟩
  have hne : b ≠ b' := by
    rcases he with he | he
    · exact ne_of_lt (hv.2.2 _ he)
    · exact (ne_of_lt (hv.2.2 _ he)).symm
  have hadj : (SimpleGraph.fromRel fun x y => (x, y) ∈ d.Edges₂).Adj b b' := by
    rw [SimpleGraph.fromRel_adj]; exact ⟨hne, he⟩
  exact hb.1.trans hadj.reachable

lemma g_ne_of_edge (hv : d.Valid) {a b b' : Fin m} (hb : b ∈ d.piece a) (hb' : b' ∉ d.piece a)
    (he : (b, b') ∈ d.Edges₂ ∨ (b', b) ∈ d.Edges₂) : d.g b' ≠ d.g b := fun hg => hb' (mem_piece_of_edge d hv hb he hg)
end pieces

section shift
variable {B : Base}

lemma members_add_eq_map (κ : Kind B) (s w : ℂ) : kindPointMembers (κ, s + w) = (kindPointMembers (κ, s)).map fun p => (p.1, p.2 + w) := by
  rcases κ with π | ⟨π, π', z⟩
  · rfl
  · simp only [kindPointMembers, List.map_cons, List.map_nil, Prod.mk.injEq, true_and, List.cons.injEq, and_true]; ring

lemma In_shift {W : TowerWithFamilies B} {c : Consts} {i : W.Fam} {x : ℝ} {κ : Kind B} {s : ℂ} (h : ArtinGalois.FactorConvergenceClaims.MembersInStrip W c i x (κ, s)) (w : ℂ) :
    ArtinGalois.FactorConvergenceClaims.MembersInStrip W c i (x + |w.re|) (κ, s + w) := by
  intro p hp
  rw [members_add_eq_map, List.mem_map] at hp
  obtain ⟨q, hq, rfl⟩ := hp
  obtain ⟨h1, h2⟩ := h q hq
  refine ⟨h1, ?_⟩
  simp only [add_re]
  exact (abs_add_le _ _).trans (by linarith)

lemma In_mono {W : TowerWithFamilies B} {c : Consts} {i : W.Fam} {x x' : ℝ} {ξ : KindPoint B} (h : ArtinGalois.FactorConvergenceClaims.MembersInStrip W c i x ξ) (hx : x ≤ x') :
    ArtinGalois.FactorConvergenceClaims.MembersInStrip W c i x' ξ := fun p hp => ⟨(h p hp).1, (h p hp).2.trans hx⟩
end shift

lemma apply_eq_pairing_single_bar {B : Places} (hb : ∀ p : B.P, bar (bar p) = p) (a : B.P → ℂ) (p : B.P) :
    a p = pr (Pi.single (bar p) 1) a := by
  unfold pr
  rw [tsum_eq_single (bar p)]
  · simp [hb]
  · intro q hq; simp [hq]

lemma single_support_finite {B : Places} (p : B.P) : (Function.support (Pi.single p (1 : ℂ) : B.P → ℂ)).Finite :=
  (Set.finite_singleton p).subset fun q hq => by
    by_contra h; exact hq (by simp [show q ≠ p from h])

section diff
variable {B : Base} (W : TowerWithFamilies B) (c : Consts) (i : W.Fam) (M : Set B.Form) {m r n : ℕ}

def shiftPointsOn (A : Finset (Fin m)) (ξ : Fin m → KindPoint B) (w : ℂ) : Fin m → KindPoint B :=
  fun b => ((ξ b).1, (ξ b).2 + if b ∈ A then w else 0)

def OpenShiftStrip : Set ℂ := {w | -W.ι i / 2 < w.re ∧ w.re < 3 / 2 * c.y}

lemma isOpen_St : IsOpen (OpenShiftStrip W c i) :=
  (isOpen_lt continuous_const continuous_re).inter (isOpen_lt continuous_re continuous_const)

lemma abs_re_St {w : ℂ} (hw : w ∈ OpenShiftStrip W c i) (hι : 0 < W.ι i) (hιy : 4 * W.ι i ≤ c.y) : |w.re| < 3 / 2 * c.y := by
  obtain ⟨h1, h2⟩ := hw
  rw [abs_lt]; constructor <;> linarith

lemma abs_ite_re {m : ℕ} (A : Finset (Fin m)) (b : Fin m) (w : ℂ) :
    |(if b ∈ A then w else 0).re| ≤ |w.re| := by
  split_ifs <;> simp

lemma const_one_mem_lenK (i : W.Fam) : (1 : W.K → ℂ) ∈ W.LenK i 1 :=
  Submodule.subset_span ⟨0, by simp, by simp [len], by funext g; simp [mono]⟩

lemma re_alpha_nonneg {d : Dg m r n} {α : Fin m → ℂ}
    (hα : ∀ b, (d.g b = none → α b = 0) ∧ ∀ l, d.g b = some l → (α b).re = 3 * c.y) (hy : 0 ≤ c.y) (b : Fin m) :
    0 ≤ (α b).re := by
  rcases h : d.g b with _ | l
  · rw [(hα b).1 h]; simp
  · rw [(hα b).2 l h]; linarith

lemma re_gamma {d : Dg m r n} {α : Fin m → ℂ}
    (hα : ∀ b, (d.g b = none → α b = 0) ∧ ∀ l, d.g b = some l → (α b).re = 3 * c.y) (hy : 0 ≤ c.y) {b b' : Fin m}
    (hg : d.g b ≠ d.g b') : 3 * c.y ≤ (α b + α b').re := by
  rw [add_re]
  have h1 := re_alpha_nonneg c hα hy b
  have h2 := re_alpha_nonneg c hα hy b'
  rcases h : d.g b with _ | l
  · rcases h' : d.g b' with _ | l'
    · exact absurd (h.trans h'.symm) hg
    · rw [(hα b').2 l' h']; linarith
  · rw [(hα b).2 l h]; linarith

end diff

end ArtinGaloisProofs.IdlePieceShift
