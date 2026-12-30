import Gln.ArtinConjecture.AllFields.SphereSpectrum.EisensteinKronecker.FreeDiagram
import Gln.ArtinConjecture.AllFields.SphereSpectrum.SphericalMaps.Products
noncomputable section
open scoped Classical
open CategoryTheory Function
namespace ArtinAllFields.SphereSpectrum.EisensteinKronecker₂
open Ch
open ArtinSoluble.Z.K hiding ExactAt cob
variable {p : ℕ} [Fact p.Prime] {J V W : Type} [SmallCategory J]

variable (p J) in
def circle : Fam p Bool fun _ : J => ZMod p where
  toAct := .triv J Bool
  toMeanDiagram := .const p J _
  sub _ _ := allIf _ True
  null _ s := allIf _ (∃ b, ∀ x ∈ s, x = b)
  sub_anti _ _ _ _ _ := le_rfl
  null_anti _ _ _ _ l := allIf_mono (.imp fun _ h x m => h x (l m))
  sub_act _ _ _ _ h := h
  null_act _ _ _ _ _ := by simp [Act.triv]
  pair _ _ _ := allIf_pair _ _

theorem mem_circle (j s a) : a ∈ (circle p J).sub j s := mem_allIf.2 (.inl trivial)

theorem eilenbergZilber_edge_eq_prism {M : Type} [AddCommGroup M] (c : List (V × W) → M) (x y s) : ez c s [x, y] = -(-1 : ℤ) ^ s.length • prism (·, x) (·, y) c s := by
  have one (c : List (V × W) → M) (v s) : ez c (v :: s) [y] = c ((v :: s).map (·, y)) := by induction s generalizing c v <;> rw [ez] <;> simp [*]
  induction s generalizing c with
  | nil => simp [prism]
  | cons v s ih => rw [ez, ih, one]; simp [prism, pow_succ, smul_sub]; abel

variable [StableData p] [Stable p]

variable (p J) in
theorem circle_sph : Sph (𝟭 J) (MeanDiagram.const p J (ZMod p)).lift (circle p J).lift 1 fun j r => (circle p J).of j [false, true] r := by
  let K := Discrete Unit
  let T := MeanDiagram.const p K (ZMod p)
  suffices Sph (𝟭 K) T.lift (circle p K).lift 1 fun j r => (circle p K).of j [false, true] r by
    have := this.comap ((Functor.const J).obj ⟨()⟩)
    rw [MeanDiagram.comap_lift, Fam.comap_lift] at this
    exact this
  let u : Discrete PEmpty.{1} ⥤ K := Functor.empty K
  have nul {X Y : Cx p (Discrete PEmpty.{1})} {e f} : Null (𝟭 _) X Y e f := Null.zero.congr (·.1.elim)
  refine (Stable.kan _ _).rigid (u := u) ⟨Unit, fun _ => ⟨()⟩, fun _ => (1 : ZMod p), fun _ => ⟨0, Dg.mem_complex_degree_iff.2 (.inl rfl)⟩, fun j => ?_⟩
    ⟨Empty, (·.elim), (·.elim), (·.elim), (·.1.elim)⟩ (T.lift.sph_comap u) (StableData.Lift.sph_comap _ u) (sph_id _) (fun _ _ _ _ => ⟨_, .zero, nul⟩)
    (fun n l g m _ => Null.zero.congr fun j x => .symm ?_) (Dg.isMap_from _ (fun _ _ _ => Fam.of_add (mem_circle _ _ _) (mem_circle _ _ _))
      (fun φ r => (Fam.push_of φ (mem_circle (p := p) _ [false, true] r)).symm) (fun _ _ => Sys.of_mem rfl) fun j r => ?_) nul.sph
  · let : Unique (Σ _ : Unit, (⟨()⟩ : K) ⟶ j) := ⟨⟨(), 𝟙 _⟩, fun _ => rfl⟩
    change Bijective (Finsupp.linearCombination (ZMod p) fun _ : Σ _ : Unit, (⟨()⟩ : K) ⟶ j => (1 : ZMod p))
    exact ⟨fun a b e => Finsupp.unique_ext (by simpa [Finsupp.linearCombination_unique] using e), fun r => ⟨.single default r, by simp⟩⟩
  · refine Sys.mem_of_deg (AddMonoidHom.id _) (S := ⊥) (fun s a _ e => Fam.of_null (F := circle p K) (mem_allIf.2 (.inl ?_))) (m.deg j (n := 0) (Dg.mem_complex_degree_iff.2 (.inl rfl)))
    rcases s with _ | ⟨b, _ | _⟩
    exacts [by simp, ⟨b, by simp⟩, by simp at e; omega]
  · refine (Fam.d_of (mem_circle _ _ _)).trans (cob_mem (S := (⊥ : AddSubgroup _)) fun t _ l => Fam.of_null (F := circle p K) (mem_allIf.2 (.inl ?_)))
    obtain ⟨b, rfl⟩ := List.length_eq_one_iff.1 (Nat.succ.inj l)
    exact ⟨b, by simp⟩

variable {A C : J → Type} [∀ j, AddCommGroup (A j)] [∀ j, Mean p (A j)] [∀ j, Module (ZMod p) (A j)]
  [∀ j, AddCommGroup (C j)] [∀ j, Mean p (C j)] [∀ j, Module (ZMod p) (C j)]

theorem spherical_prism {F : Fam p (V × Bool) A} {X : MeanDiagram p C} {L n c} (h : F.Spherical X L (n + 1) c) (T : Act J V)
    (act : ∀ {i j} (φ : i ⟶ j) x y, (T.act φ x, y) = F.act φ (x, y)) (sub : ∀ j s a, a ∈ F.sub j s)
    (null : ∀ j s a b, (∀ x ∈ s, x.2 = b) → a ∈ F.null j s) :
    (Fam.bar T F.toMeanDiagram).Spherical X L n fun j s a => prism (·, false) (·, true) (c j · a) s := by
  let B := Fam.bar T F.toMeanDiagram
  have pa : F.Pairing B (circle p J) id fun j => (LinearMap.lsmul (ZMod p) (A j)).flip :=
    ⟨act, fun φ a r => ZMod.map_smul _ r a, fun _ => IsMean₂.smul.flip, fun _ _ _ _ _ _ _ => sub _ _ _, fun j s _ a _ r _ k => by
      obtain (rfl : a = 0) | k := k
      · simp
      obtain ⟨b, k⟩ | rfl := mem_allIf.1 k
      exacts [null _ _ _ b (by rw [List.map_id]; exact List.forall_mem_map.1 k), by simp]⟩
  obtain ⟨f, sf, ef⟩ := pa.exists_sph (Cx.tensorTens _ _)
  obtain ⟨g, sg, eg⟩ := B.cx.tensOne.exists_sph (Cx.tensorTens _ _) (sph_id B.lift) (circle_sph p J)
  rw [← OrientedSphereDiagram.tens_comm, OrientedSphereDiagram.tens_one] at sg
  refine .of_sph (g := fun j x => (-1 : ℤ) ^ n • F.ev (n + 1) c j (f j (g j x))) (((sg.post sf (n := 1)).post h.sph).zsmul _) fun j s l a m => ?_
  have := (congrArg (f j) ((congrArg (g j) (one_smul (ZMod p) (B.of j s a))).symm.trans (eg j (B.of j s a) (1 : ZMod p)))).trans (ef j s [false, true] a m 1 (mem_circle _ _ _))
  rw [this, eilenbergZilber_edge_eq_prism, map_zsmul, map_prism, smul_smul, l, show (-1 : ℤ) ^ n * -(-1) ^ (n + 1) = 1 by simp [pow_succ, ← mul_pow], one_smul]
  exact prism_congr fun t _ k => by simpa using h.ev_eq (s := t) (by omega) (sub j _ a)

end ArtinAllFields.SphereSpectrum.EisensteinKronecker₂
