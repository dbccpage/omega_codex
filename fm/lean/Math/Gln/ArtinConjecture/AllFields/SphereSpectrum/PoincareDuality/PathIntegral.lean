import Gln.ArtinConjecture.AllFields.SphereSpectrum.PoincareDuality.PontryaginThom
noncomputable section
set_option backward.isDefEq.respectTransparency false
open CategoryTheory Function
open scoped Classical TensorProduct
open ArtinSoluble.Z.K hiding ExactAt cob
namespace ArtinAllFields.SphereSpectrum.PoincareDuality₃
open Ch
variable {p : ℕ} [Fact p.Prime] [StableData p] [Stable p] {I V W : Type} [SmallCategory I]

variable (p I) in
abbrev circle : Fam p Bool fun _ : I => ZMod p :=
  cells (bd := fun _ s => ∃ c, ∀ x ∈ s, x = c) (.const p I _) (isSub_const (.triv I Bool) True)
    ⟨fun _ _ _ l => .imp fun _ h x m => h x (l m), fun _ _ => .imp fun _ h => List.forall_mem_map.2 h⟩

theorem sph_bottom {X : Cx p (Discrete Unit)} (a : Lift (Cx.one p (Discrete Unit))) (x : Lift X) {e f} (m : IsMap (𝟭 _) (Cx.one p _) X e f)
    (z : ∀ i, ∀ n < e, ∀ y : X.M i, y ∈ DifferentialGrading.X n → 0 = y) : Sph (𝟭 _) a x e f := by
  obtain ⟨E, _, _, ⟨u⟩⟩ : ∃ (E : Type) (_ : SmallCategory E), IsEmpty E ∧ Nonempty (E ⥤ Discrete Unit) := ⟨Discrete PEmpty, _, inferInstance, ⟨Functor.empty _⟩⟩
  refine (Stable.kan _ _).rigid ⟨Unit, (⟨·⟩), fun _ => (1 : ZMod p), fun _ => ⟨0, Dg.mem_complex_degree_iff.2 (.inl rfl)⟩, fun j => ?_⟩
    ⟨Empty, Empty.elim, (·.elim), (·.elim), isEmptyElim⟩ (a.sph_comap u) (x.sph_comap u) (sph_id _)
    (fun _ _ _ _ => ⟨_, .zero, Null.zero.congr isEmptyElim⟩)
    (fun n l g m _ => Null.zero.congr fun i r => z i (0 + n) (by omega) _ (m.deg i (Dg.mem_complex_degree_iff.2 (.inl rfl)))) m (sph_zero.congr isEmptyElim)
  let _ : Unique (Σ b : Unit, ⟨b⟩ ⟶ j) := ⟨⟨⟨(), 𝟙 j⟩⟩, fun _ => rfl⟩
  change Bijective (Finsupp.linearCombination (ZMod p) fun _ : Σ b : Unit, ⟨b⟩ ⟶ j => (1 : ZMod p))
  exact ⟨linearIndependent_unique_iff.2 one_ne_zero, fun r => ⟨.single default r, by simp⟩⟩

theorem circle_of_vertex_eq_zero (i c a) : (circle p I).of i [c] a = 0 := Fam.of_null (by simp)

variable (p I) in
theorem circle_isMap : IsMap (𝟭 I) (Cx.one p I) (circle p I).cx 1 fun i => (circle p I).of i [false, true] := by
  have m (i a) : a ∈ (circle p I).sub i [false, true] := by simp
  exact Dg.isMap_from (u := 𝟭 I) (X := .const I (ZMod p)) (Y := (circle p I).cx) (fun i => (circle p I).of i [false, true]) (fun i a b => Fam.of_add (m i a) (m i b))
    (fun φ a => (Fam.push_of φ (m _ a)).symm) (fun _ _ => Sys.of_mem rfl) fun i a => (Fam.d_of (m i a)).trans (by simp [cob_cons, circle_of_vertex_eq_zero])

theorem circle_low (i n) (l : n < 1) (y : (circle p I).FamilyChains i) (m : y ∈ DifferentialGrading.X n) : 0 = y := by
  refine (AddSubgroup.mem_bot.1 (Sys.mem_of_deg (LinearMap.id (R := ZMod p)) (fun s a _ k => ?_) m)).symm
  obtain _ | ⟨c, _ | ⟨c', s⟩⟩ := s
  · simp
  · exact circle_of_vertex_eq_zero ..
  · simp at k; omega

variable (p I) in
theorem circle_sph : Sph (𝟭 I) (MeanDiagram.const p I (ZMod p)).lift (circle p I).lift 1 fun i => (circle p I).of i [false, true] := by
  have := (sph_bottom (MeanDiagram.const p _ (ZMod p)).lift (circle p _).lift (circle_isMap p _) circle_low).comap (Functor.star I)
  rwa [(MeanDiagram.const p _ (ZMod p)).comap_lift, Fam.comap_lift] at this

theorem IsSph.path {T : Act I V} {S : Act I W} {K K'} {b : IsSub T fun _ => K} {L : OrientedSphereDiagram p I} {n θ} (h : IsSph b L (n + 1) θ) (b' : IsSub S fun _ => K')
    (π : W × Bool → V) (act : ∀ {i j} (φ : i ⟶ j) x c, π (S.act φ x, c) = T.act φ (π (x, c)))
    (ends : ∀ (r : List (W × Bool)) c, (∀ x ∈ r, x.2 = c) → K (r.map π)) (null : ∀ r : List (W × Bool), K' (r.map Prod.fst) → K (r.map π)) :
    IsSph b' L n fun s => ez (fun r => θ (r.map π)) s [false, true] := by
  let F := cells (.const p I (ZMod p)) (isSub_const S True) b'
  have pa : (cells (.const p I (ZMod p)) (isSub_const T True) b).Pairing F (circle p I) π fun _ => .mul _ _ := by
    refine ⟨act, fun _ _ _ => rfl, fun _ => .mul, by simp, fun i r _ a _ c _ => ?_⟩
    simp only [F, cells_null, mem_when]
    rintro ((k | rfl) | ⟨c, k⟩ | rfl)
    exacts [.inl (null r k), by simp, .inl (ends r c (List.forall_mem_map.1 k)), by simp]
  obtain ⟨f, sf, hf⟩ := pa.exists_sph (Cx.tensorTens _ _)
  obtain ⟨g, sg, hg⟩ := F.cx.tensOne.exists_sph (Cx.tensorTens _ _) (sph_id F.lift) (circle_sph p I)
  rw [← OrientedSphereDiagram.tens_comm, OrientedSphereDiagram.tens_one] at sg
  refine ⟨.of_sph ((sg.post (n := 1) sf).post (n := -n) h.sph.sph) fun i s l a m => ?_⟩
  have e := (congrArg (g i) (one_smul (ZMod p) (F.of i s a))).symm.trans (hg i (F.of i s a) (1 : ZMod p))
  refine (congrArg _ ((congrArg (f i) e).trans (hf i s _ a m 1 (by simp)))).trans ((Shuffle.map_eilenbergZilber₂ ..).trans (.trans ?_ (Shuffle.ez_fun_smul a)))
  exact Shuffle.eilenbergZilber_congr₂ fun r _ k _ _ => (h.sph.ev_eq (j := i) (s := r.map π) (by simp at k ⊢; omega) (by simp)).trans (by simp)

end ArtinAllFields.SphereSpectrum.PoincareDuality₃
