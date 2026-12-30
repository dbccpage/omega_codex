import Gln.AnabelianGeometry.GrothendieckTeichmuller.ProfiniteGroups.Endomorphisms.Part05

noncomputable section
namespace PadicSections.GrothendieckTeichmullerTheory.ProfiniteEndomorphisms
open Polynomial

theorem restrictionAlongFieldMap_holds : RestrictionAlongFieldMap := by
  intro B E K L _ _ e ι σ h
  let j : K ↪ L := ⟨e, e.injective⟩
  refine ⟨⟨fun I _ a b => h.1.bij I (a.trans j) (b.trans j), fun I _ a => h.1.cl I (a.trans j),
    fun I J _ k a b => h.1.forgetAux I J k (a.trans j) (b.trans j)⟩, ?_⟩
  intro I J _ _ _ S g hg l l' hl hl' u v x y x' y' a1 a2 a3 a4
  refine h.2 I J (S.trans j) (fun k => (g k).map e) (fun k => natDegree_map_le.trans (hg k)) l l' ?_ ?_
    (e u) (e v) x y x' y' a1 a2 a3 a4
  · simp only [eval₂_map]; exact hl
  · simp only [eval₂_map]; exact hl'

theorem root_lift (B : Base) {X : Type} [TopologicalSpace X] {n : ℕ} (R : X → ℂ[X])
    (hc : ∀ k, Continuous fun x => (R x).coeff k) (hs : ∀ x, (R x).natDegree = n ∧ (R x).Separable)
    (π : C({w : X × ℂ // (R w.1).eval w.2 = 0}, X)) (hπ : ∀ w, π w = w.1.1) (y) (x' : X) :
    ∀ p ∈ P (π y) x', ∃! q : _ × _, π q.1 = x' ∧ q.2 ∈ P y q.1 ∧ profinitePathMap π q.2 = p := by
  have e : (π : _ → X) = fun w => w.1.1 := funext hπ
  refine B.cv _ _ π (e ▸ B.ro X n R hc hs) (fun x => ?_) y x'
  refine Set.Finite.of_finite_image (f := fun w => w.1.2)
    (((R x).roots.toFinset.finite_toSet).subset ?_) ?_
  · rintro _ ⟨w, hw, rfl⟩
    have h1 : w.1.1 = x := (hπ w).symm.trans hw
    simp only [Finset.mem_coe, Multiset.mem_toFinset, mem_roots (hs x).2.ne_zero]
    exact h1 ▸ w.2
  · intro w hw w' hw' h
    exact Subtype.ext (Prod.ext (((hπ w).symm.trans hw).trans ((hπ w').symm.trans hw').symm) h)

theorem f2_holds : F2 := by
  intro B Z Y T _ _ _ τ a d n hc hs w w' c f ρ hw hw' h0 h1 y y' x₀ x₁ x₀' e a1 a2 a3 a4 b1 b2 b3 q hq b hb β' hβ sq
  constructor
  · obtain ⟨r, ⟨r1, r2, r3⟩, -⟩ := root_lift B (n := n) (fun u : PuncturedLine (τ (f y')) => a (f y') - C u.1 * d (f y'))
      (fun k => by simp only [coeff_sub, coeff_C_mul]; fun_prop) (fun u => hs (PuncturedLineFamily.fib τ _ u))
      (RationalMapCover.pr _ _ _) (fun _ => rfl) x₀' e β' hβ
    exact ⟨r.1, r1, r.2, r2, r3⟩
  rintro x₁' rfl ⟨b', hb', rfl⟩
  let R : PuncturedLineFamily τ → ℂ[X] := fun u => a u.1.1 - C u.1.2 * d u.1.1
  let W := {u : PuncturedLineFamily τ × ℂ // (R u.1).eval u.2 = 0}
  let π : C(W, PuncturedLineFamily τ) := ⟨fun u => u.1.1, continuous_fst.comp continuous_subtype_val⟩
  let i : ∀ z, C(RationalMapCover (τ z) (a z) (d z), W) := fun z =>
    ⟨fun u => ⟨(PuncturedLineFamily.fib τ z u.1.1, u.1.2), u.2⟩, Continuous.subtype_mk
      (((PuncturedLineFamily.fib τ z).continuous.comp (RationalMapCover.pr _ _ _).continuous).prodMk
        (continuous_snd.comp continuous_subtype_val)) _⟩
  have k0 : ∀ u : Y, (R (w (f u))).eval c = 0 := fun u => by
    have : (w (f u)).1.1 = f u := hw _
    simp only [R, this]; exact h0 _
  have k1 : ∀ u : Y, (R (w' (f u))).eval (ρ u) = 0 := fun u => by
    have : (w' (f u)).1.1 = f u := hw' _
    simp only [R, this]; exact h1 _
  let s0 : C(Y, W) := ⟨fun u => ⟨(w (f u), c), k0 u⟩, Continuous.subtype_mk
    ((w.continuous.comp f.continuous).prodMk continuous_const) _⟩
  let s1 : C(Y, W) := ⟨fun u => ⟨(w' (f u), ρ u), k1 u⟩, Continuous.subtype_mk
    ((w'.continuous.comp f.continuous).prodMk ρ.continuous) _⟩
  have e0 : i _ x₀ = s0 y := Subtype.ext (Prod.ext a1 b1)
  have e1 : i _ x₁ = s1 y := Subtype.ext (Prod.ext a2 b3)
  have e2 : i _ x₀' = s0 y' := Subtype.ext (Prod.ext a3 b2)
  have m1 : profinitePathMap s1 q * profinitePathMap (i _) b ∈ P (s0 y) (s1 y') := P.mul (P.map s1 hq) (e0 ▸ e1 ▸ P.map (i _) hb)
  have m2 : profinitePathMap (i _) b' * profinitePathMap s0 q ∈ P (s0 y) (i _ x₁') := P.mul (e2 ▸ P.map (i _) hb') (P.map s0 hq)
  have pi : ∀ z g, profinitePathMap π (profinitePathMap (i z) g) = profinitePathMap (PuncturedLineFamily.fib τ z) (profinitePathMap (RationalMapCover.pr _ _ _) g) := fun z g => by
    rw [← profinitePathMap_comp, ← profinitePathMap_comp]; rfl
  have p0 : profinitePathMap π (profinitePathMap s0 q) = profinitePathMap w (profinitePathMap f q) := by rw [← profinitePathMap_comp, ← profinitePathMap_comp]; rfl
  have p1 : profinitePathMap π (profinitePathMap s1 q) = profinitePathMap w' (profinitePathMap f q) := by rw [← profinitePathMap_comp, ← profinitePathMap_comp]; rfl
  have hu := root_lift B (n := n) R (fun k => by
    simp only [R, coeff_sub, coeff_C_mul]
    exact ((hc k).1.comp (PuncturedLineFamily.pr τ).continuous).sub ((continuous_snd.comp continuous_subtype_val).mul
      ((hc k).2.comp (PuncturedLineFamily.pr τ).continuous))) hs π (fun _ => rfl) (s0 y) (π (s1 y')) _ (P.map π m1)
  have := hu.unique (y₁ := (i _ x₁', _)) (y₂ := (s1 y', _))
    ⟨a4, m2, by rw [map_mul, map_mul, pi, pi, p0, p1, sq]⟩ ⟨rfl, m1, rfl⟩
  exact congrArg (fun u => u.1.1.2) this

end PadicSections.GrothendieckTeichmullerTheory.ProfiniteEndomorphisms
