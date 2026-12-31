import Gln.ArtinConjecture.AllFields.SphereSpectrum.SphericalMaps.AlexanderWhitney
noncomputable section
set_option backward.isDefEq.respectTransparency false
open CategoryTheory Function
open scoped TensorProduct
namespace ArtinAllFields.SphereSpectrum
open Ch
variable {p : ℕ} {I J K : Type} [SmallCategory I] [SmallCategory J] [SmallCategory K]
  [Fact p.Prime] [StableData p] [Stable p] {V V₁ V₂ W : Type}
  {A : J → Type} [∀ j, AddCommGroup (A j)] [∀ j, Mean p (A j)] [∀ j, Module (ZMod p) (A j)]
  {A₁ : J → Type} [∀ j, AddCommGroup (A₁ j)] [∀ j, Mean p (A₁ j)] [∀ j, Module (ZMod p) (A₁ j)]
  {A₂ : J → Type} [∀ j, AddCommGroup (A₂ j)] [∀ j, Mean p (A₂ j)] [∀ j, Module (ZMod p) (A₂ j)]
  {B : J → Type} [∀ j, AddCommGroup (B j)] [∀ j, Mean p (B j)] [∀ j, Module (ZMod p) (B j)]
  {C : J → Type} [∀ j, AddCommGroup (C j)] [∀ j, Mean p (C j)] [∀ j, Module (ZMod p) (C j)]
  {D : J → Type} [∀ j, AddCommGroup (D j)] [∀ j, Mean p (D j)] [∀ j, Module (ZMod p) (D j)]
open ArtinSoluble.Z.K hiding ExactAt cob
namespace Fam
variable {F : Fam p V A} {F₁ : Fam p V₁ A₁} {F₂ : Fam p V₂ A₂} {μ : ∀ j, A₁ j →ₗ[ZMod p] A₂ j →ₗ[ZMod p] A j} {Y Z : Cx p J}
  {π₁ : V → V₁} {π₂ : V → V₂} {L M : OrientedSphereDiagram p J} {m n : ℕ} {e : ℤ} {X : MeanDiagram p C}

theorem IsProd.exists_cap {c} (h : F.IsProd F₁ F₂ π₁ π₂ μ) (hc : F₂.Spherical X M n c) (β : F₁.cx.Tens X.cx Z) :
    ∃ f : ∀ j, F.FamilyChains j → Z.M j, Sph (𝟭 J) F.lift (M • tens β F₁.lift X.lift) (-n) f ∧ ∀ j s, ∀ a ∈ F₁.sub j (s.map π₁), ∀ b ∈ F₂.sub j (s.map π₂),
      f j (F.of j s (μ j a b)) = aw n (fun t u => β.mul j (F₁.of j (t.map π₁) a) (c j (u.map π₂) b)) s := by
  obtain ⟨W, ⟨γ⟩⟩ : ∃ W, Nonempty (F₁.cx.Tens F₂.cx W) := ⟨_, ⟨Cx.tensorTens _ _⟩⟩
  obtain ⟨f, sf, ef⟩ := h.exists_sph γ
  obtain ⟨g, sg, eg⟩ := γ.exists_sph β (sph_id F₁.lift) hc.sph
  rw [tens_smul] at sg
  refine ⟨_, sg.pre sf, fun j s a ha b hb => ?_⟩
  rw [ef j s a ha b hb, apply_alexanderWhitney (Q := Z.M j) ha hb (g j) (sg.isMap.add j)
    (fun t u => if u.length = n + 1 then β.mul j (F₁.of j (t.map π₁) a) (c j (u.map π₂) b) else 0), Shuffle.alexanderWhitney_eq_ite n fun _ _ l => if_neg l]
  · split_ifs with l
    exacts [if_pos (by rw [List.length_drop]; omega), by simp [Shuffle.alexanderWhitney_of_short (not_lt.1 l)]]
  · intro t u _ m
    rw [eg, hc.ev_of m, List.length_map]
    split_ifs; exacts [rfl, map_zero _]

theorem isProd_one (F : Fam p V A) {T : Act J W} (π : V → W) (act : ∀ {i j} (φ : i ⟶ j) x, π (F.act φ x) = T.act φ (π x)) :
    F.IsProd (bar T (.const p J (ZMod p))) F π id fun _ => LinearMap.lsmul _ _ :=
  ⟨act, fun _ _ => rfl, fun φ => ZMod.map_smul (F.map φ), fun _ => IsMean₂.smul, fun j s _ => by rw [List.map_id]; exact .one_left⟩

theorem SphCo.tensor {T : Act J V} {b : Lift Y} {η : ∀ j, List V → ZMod p → Y.M j} (h : (bar T (.const p J (ZMod p))).SphCo L (𝟭 J) b e η)
    (β : Y.Tens X.cx Z) : (bar T X).SphCo L (𝟭 J) (tens β b X.lift) e fun j s a => β.mul j (η j s 1) a := by
  obtain ⟨W, ⟨γ⟩⟩ : ∃ W, Nonempty ((bar T (.const p J (ZMod p))).cx.Tens X.cx W) := ⟨_, ⟨Cx.tensorTens _ _⟩⟩
  obtain ⟨f, sf, ef⟩ := ((bar T X).isProd_one (T := T) id fun _ _ => rfl).exists_cap (.of_mean (bar_isCocycle T X) fun _ _ _ _ => rfl) γ
  obtain ⟨g, sg, eg⟩ := h.ex
  obtain ⟨k, sk, ek⟩ := γ.exists_sph₂ β sg (sph_id X.lift) (add_zero _)
  rw [smul_tens] at sk
  rw [one_smul] at sf
  refine ⟨by simp [h.nil], _, sk.pre (sf.twist' L), fun j s n a _ => ?_⟩
  have := ef j s 1 trivial a trivial
  simp only [LinearMap.lsmul_apply, one_smul, aw, List.map_id, Nat.sub_zero, List.take_length] at this
  rw [this, ek j 0 _ (Dg.mem_complex_degree_iff.2 (.inl rfl)), eg j s n 1 trivial, mul_zero]
  exact one_smul _ _

theorem IsProd.cap {E : Fam p W B} {π ν c} {u : J ⥤ K} {Y : Cx p K} {b : Lift Y} {η} (h : F.IsProd F₁ F₂ π₁ π₂ μ) (hc : F₂.Spherical X M n c)
    (hν : E.IsMul F₁ X π ν) (hη : E.SphCo (L * M) u b e η) (k : ∀ j, List V → A j → B j)
    (add : ∀ j t, t.length = n + 1 → ∀ a ∈ F.sub j t, ∀ b ∈ F.sub j t, k j t (a + b) = k j t a + k j t b)
    (eq : ∀ j t, t.length = n + 1 → ∀ a ∈ F₁.sub j (t.map π₁), ∀ b ∈ F₂.sub j (t.map π₂), k j t (μ j a b) = ν j a (c j (t.map π₂) b)) :
    F.SphCo L u b (e - n) fun j => cup n (fun s => η j (s.map fun x => π (π₁ x))) (k j) := by
  obtain ⟨W, ⟨γ⟩⟩ : ∃ W, Nonempty (F₁.cx.Tens X.cx W) := ⟨_, ⟨Cx.tensorTens _ _⟩⟩
  obtain ⟨f, sf, ef⟩ := h.exists_cap hc γ
  obtain ⟨g, sg, eg⟩ := hν.exists_sph γ
  obtain ⟨r, sr, er⟩ := hη.ex
  rw [mul_smul] at sr
  have sk := (sg.twist' M).pre sf (add_zero _)
  refine ⟨by simp [cup, hη.nil], _, sr.pre (sk.twist' L), fun j s ne x m => ?_⟩
  obtain l | l := le_or_gt s.length n
  · rw [show g j (f j (F.of j s x)) = 0 from ((E.cx.isDG j).neg _ (by omega)).le (sk.isMap.deg j (Sys.of_mem (n := s.length - 1) (by simp)))]
    simp [cup, Nat.sub_eq_zero_of_le l, hη.nil, sr.isMap.map_zero]
  have nt : s.take (s.length - n) ≠ [] := List.ne_nil_of_length_pos (by simpa)
  have lu : (s.drop (s.length - (n + 1))).length = n + 1 := by rw [List.length_drop]; omega
  have st := List.take_subset (s.length - n) s
  have su := List.drop_subset (s.length - (n + 1)) s
  specialize ef j s
  unfold cup
  unfold aw at ef
  generalize s.take (s.length - n) = t, s.drop (s.length - (n + 1)) = v at *
  have nv := List.ne_nil_of_length_eq_add_one lu
  suffices k : ∀ x ∈ F.sub j s, k j v x ∈ E.sub j ((t.map π₁).map π) ∧ g j (f j (F.of j s x)) = E.of j ((t.map π₁).map π) (k j v x) by
    rw [(k x m).2, er j _ (by simpa) _ (k x m).1, List.map_map]; rfl
  refine (h.stalk j s ne).ind (fun a ha b hb => ?_) fun x hx y hy a b => ?_
  · rw [eq j v lu a (sub_face ha nv su) b (sub_face hb nv su), ef a ha b hb]
    exact ⟨hν.sub j _ (by simpa) a (sub_face ha nt st) _, eg j _ a (sub_face ha nt st) _⟩
  · rw [add j v lu x (F.sub_anti j nv su hx) y (F.sub_anti j nv su hy), of_add hx hy, of_add a.1 b.1, ← a.2, ← b.2]
    exact ⟨add_mem a.1 b.1, sk.isMap.add j _ _⟩

theorem IsProd.exists_cup {X₁ : MeanDiagram p B} {U : MeanDiagram p D} {c₁ c₂} (h : F.IsProd F₁ F₂ π₁ π₂ μ) (h₁ : F₁.Spherical X₁ L m c₁) (h₂ : F₂.Spherical X M n c₂)
    (ν : ∀ j, B j →ₗ[ZMod p] C j →ₗ[ZMod p] D j) (nat : ∀ {i j} (φ : i ⟶ j) a b, U.map φ (ν i a b) = ν j (X₁.map φ a) (X.map φ b))
    (me : ∀ j, IsMean₂ p fun a b => ν j a b) : ∃ c, F.Spherical U (L * M) (m + n) c ∧
      ∀ j s, s.length = m + n + 1 → ∀ a ∈ F₁.sub j (s.map π₁), ∀ b ∈ F₂.sub j (s.map π₂),
        c j s (μ j a b) = ν j (c₁ j ((s.take (m + 1)).map π₁) a) (c₂ j ((s.drop m).map π₂) b) := by
  obtain ⟨W, ⟨γ⟩⟩ : ∃ W, Nonempty (F₁.cx.Tens X.cx W) := ⟨_, ⟨Cx.tensorTens _ _⟩⟩
  obtain ⟨f, sf, ef⟩ := h.exists_cap h₂ γ
  obtain ⟨g, sg, eg⟩ := γ.exists_sph₂ (X₁.tensorTens X) h₁.sph (sph_id X.lift) (add_zero _)
  rw [smul_tens] at sg
  have k := ((((X₁.sph_mul X U (𝟭 J) ν nat me).twist' L).pre sg rfl).twist' M).pre (n := -(m + n : ℕ)) sf
  rw [smul_smul, mul_comm] at k
  refine ⟨_, .of_sph k fun _ _ _ _ _ => rfl, fun j s l a ha b hb => ?_⟩
  have lt : (s.take (m + 1)).length = m + 1 := by simp [l]
  rw [ef j s a ha b hb, aw, eg j 0 _ (Dg.mem_complex_degree_iff.2 (.inl rfl)), mul_zero, Int.negOnePow_zero, one_smul, show s.length - n = m + 1 by omega,
    show s.length - (n + 1) = m by omega, h₁.ev_eq (by rwa [List.length_map]) (sub_face ha (List.ne_nil_of_length_eq_add_one lt) (List.take_subset _ _))]
  rfl

theorem Spherical.comp {T : Act J W} {U : MeanDiagram p D} {c c'} (h : F.Spherical X L n c) (k : (bar T X).Spherical U M m c') (π : V → W)
    (act : ∀ {i j} (φ : i ⟶ j) x, π (F.act φ x) = T.act φ (π x)) : F.Spherical U (L * M) (m + n) fun j => cup n (fun s => c' j (s.map π)) (c j) := by
  have ν : (bar T X).IsMul (bar T (.const p J (ZMod p))) X id fun _ => LinearMap.lsmul _ _ :=
    ⟨fun _ _ => rfl, fun φ => ZMod.map_smul (X.map φ), fun _ => IsMean₂.smul, by simp, by simp +contextual⟩
  have η : (bar T X).SphCo (1 * L) (𝟭 J) (L • M • U.lift) (-m) fun j s a => (if s.length = m + 1 then c' j s a else 0 : D j) :=
    ⟨fun _ _ => if_neg (by simp), fun j => (bar T X).ev m c' j, by rw [one_mul]; exact k.sph.twist' L, fun _ _ _ _ => k.ev_of⟩
  obtain ⟨g, sg, eg⟩ := ((F.isProd_one π act).cap h ν η c h.add fun j t l r _ b hb => by
    rw [List.map_id] at hb ⊢
    exact (linOn_of_add (S := (F.sys j).sub t) (h.add j t l)).smul r b hb).ex
  rw [one_smul, smul_smul] at sg
  exact .of_sph sg.cast fun j s l a ha => (eg j s (List.ne_nil_of_length_eq_add_one l) a ha).trans (if_pos (by simp; omega))

end Fam
end ArtinAllFields.SphereSpectrum
