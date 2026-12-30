import Gln.AnabelianGeometry.ReciprocityLaw.SurfaceGroupCuts.LoopOrders

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Cuts.Gluing
open List

variable {G Q : Type} [Group G] [Group Q]

theorem exists_ofFn {α : Type} {l : List α} {n : ℕ} (h : l.length = n) :
    ∃ f : Fin n → α, l = ofFn f := by
  subst h
  exact ⟨l.get, (ofFn_get l).symm⟩

private theorem exists_append {α β : Type} {l : List α} {a b : List β}
    (h : l.length = (a ++ b).length) :
    ∃ a' b', l = a' ++ b' ∧ a'.length = a.length ∧ b'.length = b.length :=
  ⟨l.take a.length, l.drop a.length, by simp, by simp [h], by simp [h]⟩

theorem word_ofFn {g n : ℕ} (h : Fin g → G × G) (c : Fin n → G) :
    word (ofFn h) (ofFn c) = surfaceWord (fun i => (h i).1) (fun i => (h i).2) c := by
  simp only [word, surfaceWord, map_ofFn, Function.comp_def]

theorem map_word (f : G →* Q) (h : List (G × G)) (c : List G) :
    f (word h c) = word (h.map (Prod.map f f)) (c.map f) := by
  simp [word, map_list_prod, Function.comp_def]

def ConjIn (D : Subgroup G) (x y : G) : Prop := ∃ d ∈ D, y = d * x * d⁻¹

theorem ConjIn.conj {D : Subgroup G} {x y d : G} (h : ConjIn D x y) (hd : d ∈ D) :
    ConjIn D (d * x * d⁻¹) y := by
  obtain ⟨a, ha, rfl⟩ := h
  exact ⟨a * d⁻¹, mul_mem ha (inv_mem hd), by group⟩

theorem ConjIn.mono {D D' : Subgroup G} (hD : D ≤ D') ⦃x y : G⦄ (h : ConjIn D x y) : ConjIn D' x y :=
  h.imp fun _ h => ⟨hD h.1, h.2⟩

variable [TopologicalSpace G] {D D' D₀ D₁ : Subgroup G}

structure IsHomOn (D : Subgroup G) (ψ : G → Q) : Prop where
  locallyConstant : IsLocallyConstant fun x : D => ψ x
  mul : ∀ {x y}, x ∈ D → y ∈ D → ψ (x * y) = ψ x * ψ y

theorem exists_isHomOn (f : D →* Q) (hf : IsLocallyConstant f) :
    ∃ ψ, IsHomOn D ψ ∧ ∀ x : D, ψ x = f x := by
  have h := Subtype.val_injective.extend_apply f (1 : G → Q)
  refine ⟨_, ⟨by simpa only [h], fun {x y} hx hy => ?_⟩, h⟩
  rw [h ⟨x, hx⟩, h ⟨y, hy⟩, ← map_mul, ← h]
  rfl

theorem isHomOn_hom {F : G →* Q} (hF : IsLocallyConstant F) : IsHomOn D F :=
  ⟨hF.comp_continuous continuous_subtype_val, fun _ _ => map_mul ..⟩

theorem isHomOn_one (D : Subgroup G) : IsHomOn D (1 : G → Q) := ⟨.const 1, by simp⟩

namespace IsHomOn
variable {ψ : G → Q} (hψ : IsHomOn D ψ) {x y : G}
include hψ

def toHom : D →* Q := .mk' (fun x => ψ x) fun x y => hψ.mul x.2 y.2

theorem one : ψ 1 = 1 := map_one hψ.toHom

theorem inv (hx : x ∈ D) : ψ x⁻¹ = (ψ x)⁻¹ := map_inv hψ.toHom ⟨x, hx⟩

theorem conj (hx : x ∈ D) (hy : y ∈ D) : ψ (x * y * x⁻¹) = ψ x * ψ y * (ψ x)⁻¹ := by
  rw [hψ.mul (mul_mem hx hy) (inv_mem hx), hψ.mul hx hy, hψ.inv hx]

theorem comp (f : G →* G) (hf : Continuous f) (h : ∀ x ∈ D', f x ∈ D) : IsHomOn D' (ψ ∘ f) :=
  ⟨hψ.locallyConstant.comp_continuous ((hf.comp continuous_subtype_val).subtype_mk fun x => h _ x.2),
    fun hx hy => by simp [hψ.mul (h _ hx) (h _ hy)]⟩

theorem mono (h : D' ≤ D) : IsHomOn D' ψ := hψ.comp (.id G) continuous_id h

theorem map {P : Type} [Group P] (f : Q →* P) : IsHomOn D fun x => f (ψ x) :=
  ⟨hψ.locallyConstant.comp f, fun hx hy => by simp [hψ.mul hx hy]⟩

theorem prod {P : Type} [Group P] {χ : G → P} (hχ : IsHomOn D χ) : IsHomOn D fun x => (ψ x, χ x) :=
  ⟨hψ.locallyConstant.prodMk hχ.locallyConstant, fun hx hy => by simp [hψ.mul hx hy, hχ.mul hx hy]⟩

theorem word {h : List (G × G)} {c : List G} (hh : ∀ p ∈ h, p.1 ∈ D ∧ p.2 ∈ D)
    (hc : ∀ x ∈ c, x ∈ D) : ψ (word h c) = word (h.map (Prod.map ψ ψ)) (c.map ψ) := by
  obtain ⟨h, rfl⟩ : h ∈ Set.range (List.map (Prod.map D.subtype D.subtype)) := by
    rw [Set.range_list_map]
    exact fun p hp => ⟨(⟨_, (hh p hp).1⟩, ⟨_, (hh p hp).2⟩), rfl⟩
  obtain ⟨c, rfl⟩ : c ∈ Set.range (List.map D.subtype) := by
    rw [Set.range_list_map]
    exact fun x hx => ⟨⟨x, hc x hx⟩, rfl⟩
  rw [← map_word, map_map, map_map]
  exact map_word hψ.toHom h c

end IsHomOn

structure Presents (D : Subgroup G) (h : List (G × G)) (c : List G) : Prop where
  handles_mem : ∀ p ∈ h, p.1 ∈ D ∧ p.2 ∈ D
  loops_mem : ∀ x ∈ c, x ∈ D
  relation : word h c = 1
  exists_hom : ∀ (Q : Type) [Group Q] [Finite Q] (h' : List (Q × Q)) (c' : List Q),
    h'.length = h.length → c'.length = c.length → word h' c' = 1 →
    ∃ ψ, IsHomOn D ψ ∧ h.map (Prod.map ψ ψ) = h' ∧ c.map ψ = c'
  eqOn : ∀ (Q : Type) [Group Q] [Finite Q] (ψ χ : G → Q), IsHomOn D ψ → IsHomOn D χ →
    (∀ p ∈ h, ψ p.1 = χ p.1 ∧ ψ p.2 = χ p.2) → (∀ x ∈ c, ψ x = χ x) → ∀ x ∈ D, ψ x = χ x

theorem presents_ofFn {g n : ℕ} {a b : Fin g → D} {c : Fin n → D} :
    Presents D (ofFn fun i => (a i, b i)) (ofFn fun i => c i) ↔ IsSurfacePresentation a b c := by
  have key {P : Type} [Group P] (f : D →* P) :
      f (surfaceWord a b c) = surfaceWord (f ∘ a) (f ∘ b) (f ∘ c) := by
    simp [surfaceWord, map_list_prod, Function.comp_def]
  have rel : word (ofFn fun i => ((a i : G), (b i : G))) (ofFn fun i => c i) = 1 ↔
      surfaceWord a b c = 1 := by
    rw [← map_eq_one_iff D.subtype D.subtype_injective, key, word_ofFn]
    rfl
  refine ⟨fun P => ⟨rel.1 P.relation, fun Q _ _ a' b' c' h => ?_⟩, fun P => ?_⟩
  · obtain ⟨ψ, hψ, h₁, h₂⟩ := P.exists_hom Q (ofFn fun i => (a' i, b' i)) (ofFn c') (by simp)
      (by simp) (by rwa [word_ofFn])
    simp only [map_ofFn, ofFn_inj, funext_iff, Function.comp_apply, Prod.map_apply,
      Prod.mk.injEq, forall_and] at h₁ h₂
    refine ⟨hψ.toHom, ⟨hψ.locallyConstant, funext h₁.1, funext h₁.2, funext h₂⟩, ?_⟩
    rintro f ⟨hf, rfl, rfl, rfl⟩
    obtain ⟨χ, hχ, e⟩ := exists_isHomOn f hf
    refine MonoidHom.ext fun x => (e x).symm.trans (P.eqOn Q χ ψ hχ hψ ?_ ?_ x x.2) <;>
      rw [forall_mem_ofFn_iff] <;> simp [e, h₁, h₂]
  refine ⟨forall_mem_ofFn_iff.2 (by simp), by simp, rel.2 P.1, fun Q _ _ h' c' h₁ h₂ h => ?_,
    fun Q _ _ ψ χ hψ hχ h₁ h₂ x hx => ?_⟩
  · obtain ⟨h', rfl⟩ := exists_ofFn (h₁.trans length_ofFn)
    obtain ⟨c', rfl⟩ := exists_ofFn (h₂.trans length_ofFn)
    obtain ⟨f, ⟨hf, h⟩, -⟩ := P.2 Q _ _ _ ((word_ofFn _ _).symm.trans h)
    obtain ⟨ψ, hψ, e⟩ := exists_isHomOn f hf
    simp only [funext_iff, Function.comp_apply] at h
    exact ⟨ψ, hψ, by simp [Function.comp_def, e, h]⟩
  · rw [forall_mem_ofFn_iff] at h₁ h₂
    exact DFunLike.congr_fun ((P.2 Q _ _ _ ((key hχ.toHom).symm.trans (by simp [P.1]))).unique
      (y₁ := hψ.toHom) (y₂ := hχ.toHom)
      ⟨hψ.locallyConstant, funext fun i => (h₁ i).1, funext fun i => (h₁ i).2, funext h₂⟩
      ⟨hχ.locallyConstant, rfl, rfl, rfl⟩) ⟨x, hx⟩

namespace Presents
variable {h h₀ h₁ : List (G × G)} {c c₀ c₁ : List G} {x y t : G}

theorem swap (P : Presents D h (c₀ ++ x :: y :: c₁)) :
    Presents D h (c₀ ++ (x * y * x⁻¹) :: x :: c₁) := by
  have mem := P.loops_mem
  simp only [forall_mem_append, forall_mem_cons] at mem
  obtain ⟨m₀, hx, hy, m₁⟩ := mem
  refine ⟨P.handles_mem, ?_, by simpa [word, mul_assoc] using P.relation,
    fun Q _ _ h' c' hh hc rel => ?_, fun Q _ _ ψ χ hψ hχ hh hc => P.eqOn Q ψ χ hψ hχ hh ?_⟩
  · simp only [forall_mem_append, forall_mem_cons]
    exact ⟨m₀, mul_mem (mul_mem hx hy) (inv_mem hx), hx, m₁⟩
  · obtain ⟨a, b, rfl, ha, hb⟩ := exists_append hc
    obtain _ | ⟨y', _ | ⟨x', b⟩⟩ := b
    · simp at hb
    · simp at hb
    obtain ⟨ψ, hψ, e, e'⟩ := P.exists_hom Q h' (a ++ x' :: (x'⁻¹ * y' * x') :: b) hh
      (by simpa using hc) (by simpa [word, mul_assoc] using rel)
    rw [map_append] at e'
    have := append_inj e' (by simp [ha])
    simp only [map_cons, cons.injEq] at this
    refine ⟨ψ, hψ, e, ?_⟩
    rw [map_append, map_cons, hψ.conj hx hy]
    simp [this, mul_assoc]
  · simp only [forall_mem_append, forall_mem_cons, hψ.conj hx hy, hχ.conj hx hy] at hc ⊢
    exact ⟨hc.1, hc.2.2.1, by simpa [hc.2.2.1] using hc.2.1, hc.2.2.2⟩

theorem conj [IsTopologicalGroup G] (P : Presents D h c) (d : G) (hD : ∀ x, d * x * d⁻¹ ∈ D' ↔ x ∈ D) :
    Presents D' (h.map (Prod.map (MulAut.conj d) (MulAut.conj d))) (c.map (MulAut.conj d)) := by
  have back (x) (hx : x ∈ D') : d⁻¹ * x * d⁻¹⁻¹ ∈ D := (hD _).1 (by simpa [mul_assoc])
  refine ⟨forall_mem_map.2 fun p hp => (P.handles_mem p hp).imp (hD _).2 (hD _).2,
    forall_mem_map.2 fun x hx => (hD _).2 (P.loops_mem x hx),
    (map_word (MulAut.conj d).toMonoidHom h c).symm.trans (by rw [P.relation, map_one]),
    fun Q _ _ h' c' hh hc rel => ?_, fun Q _ _ ψ χ hψ hχ hh hc x hx => ?_⟩
  · obtain ⟨ψ, hψ, rfl, rfl⟩ := P.exists_hom Q h' c' (by simpa using hh) (by simpa using hc) rel
    exact ⟨_, hψ.comp (MulAut.conj d⁻¹).toMonoidHom (IsTopologicalGroup.continuous_conj _) back,
      by simp [mul_assoc]⟩
  · have comp {ψ : G → Q} (hψ : IsHomOn D' ψ) := hψ.comp (MulAut.conj d).toMonoidHom
      (IsTopologicalGroup.continuous_conj _) fun x => (hD x).2
    rw [forall_mem_map] at hh hc
    simpa [mul_assoc] using P.eqOn Q _ _ (comp hψ) (comp hχ) hh hc _ (back x hx)

private theorem map_handles (P : Presents D h c) {α : Type} {ψ χ : G → α} (e : ∀ x ∈ D, ψ x = χ x) :
    h.map (Prod.map ψ ψ) = h.map (Prod.map χ χ) :=
  map_congr_left fun p hp => Prod.ext (e _ (P.handles_mem p hp).1) (e _ (P.handles_mem p hp).2)

end Presents

structure IsAmalgam (D D₀ D₁ : Subgroup G) (x : G) : Prop where
  left_le : D₀ ≤ D
  right_le : D₁ ≤ D
  exists_hom : ∀ (Q : Type) [Group Q] [Finite Q] (φ₀ φ₁ : G → Q), IsHomOn D₀ φ₀ → IsHomOn D₁ φ₁ →
    φ₀ x * φ₁ x⁻¹ = 1 → ∃ ψ, IsHomOn D ψ ∧ (∀ x ∈ D₀, ψ x = φ₀ x) ∧ ∀ x ∈ D₁, ψ x = φ₁ x
  eqOn : ∀ (Q : Type) [Group Q] (ψ χ : G → Q), IsHomOn D ψ → IsHomOn D χ →
    (∀ x ∈ D₀, ψ x = χ x) → (∀ x ∈ D₁, ψ x = χ x) → ∀ x ∈ D, ψ x = χ x

structure IsProfiniteHNNExtension (D D₀ : Subgroup G) (t x y : G) : Prop where
  le : D₀ ≤ D
  mem : t ∈ D
  relation : t * x * t⁻¹ * y = 1
  exists_hom : ∀ (Q : Type) [Group Q] [Finite Q] (φ : G → Q) (s : Q), IsHomOn D₀ φ →
    s * φ x * s⁻¹ * φ y = 1 → ∃ ψ, IsHomOn D ψ ∧ (∀ x ∈ D₀, ψ x = φ x) ∧ ψ t = s
  eqOn : ∀ (Q : Type) [Group Q] (ψ χ : G → Q), IsHomOn D ψ → IsHomOn D χ →
    (∀ x ∈ D₀, ψ x = χ x) → ψ t = χ t → ∀ x ∈ D, ψ x = χ x

namespace Presents
variable {h h₀ h₁ : List (G × G)} {c c₀ c₁ : List G} {x y t d : G}

theorem amalgam (P₀ : Presents D₀ h₀ (x :: c₀)) (P₁ : Presents D₁ h₁ (c₁ ++ [x⁻¹]))
    (A : IsAmalgam D D₀ D₁ x) : Presents D (h₀ ++ h₁) (c₁ ++ c₀) := by
  have hx : word h₁ c₁ = x := mul_inv_eq_one.1 (by simpa [word, mul_assoc] using P₁.relation)
  obtain ⟨mx, m₀⟩ := forall_mem_cons.1 P₀.loops_mem
  have m₁ := (forall_mem_append.1 P₁.loops_mem).1
  refine ⟨forall_mem_append.2 ⟨fun p hp => (P₀.handles_mem p hp).imp (A.left_le ·) (A.left_le ·),
      fun p hp => (P₁.handles_mem p hp).imp (A.right_le ·) (A.right_le ·)⟩,
    forall_mem_append.2 ⟨fun x hx => A.right_le (m₁ x hx), fun x hx => A.left_le (m₀ x hx)⟩,
    by simpa [← hx, word, mul_assoc] using P₀.relation,
    fun Q _ _ h' c' hh hc rel => ?_, fun Q _ _ ψ χ hψ hχ hh hc => ?_⟩
  · obtain ⟨a₀, a₁, rfl, ha₀, ha₁⟩ := exists_append hh
    obtain ⟨b₁, b₀, rfl, hb₁, hb₀⟩ := exists_append hc
    obtain ⟨φ₀, hφ₀, e₀, f₀⟩ := P₀.exists_hom Q a₀ (word a₁ b₁ :: b₀) ha₀ (by simpa)
      (by simpa [word, mul_assoc] using rel)
    obtain ⟨φ₁, hφ₁, e₁, f₁⟩ := P₁.exists_hom Q a₁ (b₁ ++ [(word a₁ b₁)⁻¹]) ha₁ (by simpa)
      (by simp [word])
    simp only [map_cons, cons.injEq, map_append, map_nil, append_singleton_inj] at f₀ f₁
    obtain ⟨ψ, hψ, g₀, g₁⟩ := A.exists_hom Q φ₀ φ₁ hφ₀ hφ₁ (by simp [f₀, f₁])
    refine ⟨ψ, hψ, by rw [map_append, P₀.map_handles g₀, P₁.map_handles g₁, e₀, e₁], ?_⟩
    rw [map_append, map_congr_left fun x hx => g₀ x (m₀ x hx),
      map_congr_left fun x hx => g₁ x (m₁ x hx), f₀.2, f₁.1]
  · rw [forall_mem_append] at hh hc
    have e : ψ x = χ x := by
      rw [← hx, (hψ.mono A.right_le).word P₁.handles_mem m₁,
        (hχ.mono A.right_le).word P₁.handles_mem m₁]
      exact congrArg₂ word (map_congr_left fun p hp => Prod.ext_iff.2 (hh.2 p hp))
        (map_congr_left hc.1)
    exact A.eqOn Q ψ χ hψ hχ
      (P₀.eqOn Q ψ χ (hψ.mono A.left_le) (hχ.mono A.left_le) hh.1 (forall_mem_cons.2 ⟨e, hc.2⟩))
      (P₁.eqOn Q ψ χ (hψ.mono A.right_le) (hχ.mono A.right_le) hh.2 (forall_mem_append.2
        ⟨hc.1, by simp [hψ.inv (A.left_le mx), hχ.inv (A.left_le mx), e]⟩))

theorem hnn (P : Presents D₀ h (x :: y :: c)) (hd : d ∈ D₀) (A : IsProfiniteHNNExtension D D₀ (d * t) x (d * y * d⁻¹)) :
    Presents D (h ++ [(x, t)]) c := by
  have mem := P.loops_mem
  simp only [forall_mem_cons] at mem
  obtain ⟨mx, my, mc⟩ := mem
  have mt : t ∈ D := (mul_mem_cancel_left (A.le hd)).1 A.mem
  have hy : y = t * x⁻¹ * t⁻¹ := (MulAut.conj d).injective <| by
    simpa [mul_assoc] using eq_inv_of_mul_eq_one_right A.relation
  refine ⟨forall_mem_append.2 ⟨fun p hp => (P.handles_mem p hp).imp (A.le ·) (A.le ·),
      forall_mem_singleton.2 ⟨A.le mx, mt⟩⟩, fun x hx => A.le (mc x hx),
    by simpa [hy, word, mul_assoc] using P.relation,
    fun Q _ _ h' c' hh hc rel => ?_, fun Q _ _ ψ χ hψ hχ hh hc => ?_⟩
  · obtain ⟨a, b, rfl, ha, hb⟩ := exists_append hh
    obtain ⟨⟨x', t'⟩, rfl⟩ := length_eq_one_iff.1 hb
    obtain ⟨φ, hφ, e, f⟩ := P.exists_hom Q a (x' :: (t' * x'⁻¹ * t'⁻¹) :: c') ha (by simpa)
      (by simpa [word, mul_assoc] using rel)
    simp only [map_cons, cons.injEq] at f
    obtain ⟨ψ, hψ, g, gt⟩ := A.exists_hom Q φ (φ d * t') hφ
      (by rw [hφ.conj hd my, f.1, f.2.1]; group)
    rw [hψ.mul (A.le hd) mt, g d hd, mul_right_inj] at gt
    refine ⟨ψ, hψ, ?_, (map_congr_left fun x hx => g x (mc x hx)).trans f.2.2⟩
    rw [map_append, P.map_handles g, e]
    simp [gt, g x mx, f.1]
  · rw [forall_mem_append, forall_mem_singleton] at hh
    obtain ⟨hh, ex : ψ x = χ x, et : ψ t = χ t⟩ := hh
    have mx := A.le mx
    have e := P.eqOn Q ψ χ (hψ.mono A.le) (hχ.mono A.le) hh <| by
      refine forall_mem_cons.2 ⟨ex, forall_mem_cons.2 ⟨?_, hc⟩⟩
      rw [hy, hψ.conj mt (inv_mem mx), hχ.conj mt (inv_mem mx), hψ.inv mx, hχ.inv mx, ex, et]
    exact A.eqOn Q ψ χ hψ hχ e (by rw [hψ.mul (A.le hd) mt, hχ.mul (A.le hd) mt, e d hd, et])

end Presents

def IsPiece (D : Subgroup G) (g : ℕ) (l : List G) : Prop :=
  ∃ h c, h.length = g ∧ Presents D h c ∧ Forall₂ (ConjIn D) c l

theorem isPiece_ofFn {g n : ℕ} {y : Fin n → G} : IsPiece D g (ofFn y) ↔
    ∃ (a b : Fin g → D) (c : Fin n → D), IsSurfacePresentation a b c ∧ ∀ i, ConjIn D (c i) (y i) := by
  have key (c : Fin n → G) : Forall₂ (ConjIn D) (ofFn c) (ofFn y) ↔ ∀ i, ConjIn D (c i) (y i) := by
    simp [ofFn_eq_map, forall₂_map_left_iff, forall₂_map_right_iff]
  refine ⟨fun ⟨h, c, hg, P, hc⟩ => ?_,
    fun ⟨a, b, c, P, hc⟩ => ⟨_, _, length_ofFn, presents_ofFn.2 P, (key _).2 hc⟩⟩
  obtain ⟨h, rfl⟩ := exists_ofFn hg
  obtain ⟨c, rfl⟩ := exists_ofFn (hc.length_eq.trans length_ofFn)
  have mh := forall_mem_ofFn_iff.1 P.handles_mem
  exact ⟨fun i => ⟨_, (mh i).1⟩, fun i => ⟨_, (mh i).2⟩,
    fun i => ⟨_, forall_mem_ofFn_iff.1 P.loops_mem i⟩, presents_ofFn.1 P, (key _).1 hc⟩

namespace IsPiece
variable {g g₀ g₁ : ℕ} {l l' l₀ l₁ : List G} {x y t : G}

theorem perm (P : IsPiece D g l) (p : l ~ l') : IsPiece D g l' := by
  obtain ⟨h, c, hg, P, hc⟩ := P
  suffices ∀ b c, Presents D h (b ++ c) → Forall₂ (ConjIn D) c l →
      ∃ c', Presents D h (b ++ c') ∧ Forall₂ (ConjIn D) c' l' from
    ⟨h, (this [] c P hc).imp fun _ h => ⟨hg, h⟩⟩
  clear P hc c
  induction p with intro b c P hc
  | nil => exact ⟨c, P, hc⟩
  | cons x _ ih =>
    obtain ⟨y, c, hy, hl, rfl⟩ := forall₂_cons_right_iff.1 hc
    obtain ⟨c', P, hc⟩ := ih (b ++ [y]) c (by simpa) hl
    exact ⟨y :: c', by simpa using P, .cons hy hc⟩
  | swap =>
    obtain _ | ⟨hx, _ | ⟨hy, hc⟩⟩ := hc
    exact ⟨_, P.swap, .cons (hy.conj (P.loops_mem _ (by simp))) (.cons hx hc)⟩
  | trans _ _ ih ih' =>
    obtain ⟨c, P, hc⟩ := ih b c P hc
    exact ih' b c P hc

theorem exists_orderOf (P : IsPiece D g l) (orders : LoopOrders) (hg : 2 < 2 * g + l.length) {N : ℕ}
    (pos : 0 < N) : ∃ (Q : Type) (_ : Group Q) (_ : Finite Q) (ψ : G → Q),
      IsHomOn D ψ ∧ ∀ x ∈ l, orderOf (ψ x) = N := by
  obtain rfl | hl := eq_or_ne l []
  · exact ⟨Unit, inferInstance, inferInstance, 1, isHomOn_one D, by simp⟩
  obtain ⟨Q, _, _, a, b, c', rel, ord⟩ := orders g _ N pos (length_pos_iff.2 hl) hg
  obtain ⟨h, c, rfl, P, hc⟩ := P
  obtain ⟨ψ, hψ, -, e⟩ := P.exists_hom Q (ofFn fun i => (a i, b i)) (ofFn c') length_ofFn
    (length_ofFn.trans hc.length_eq.symm) (by rwa [word_ofFn])
  have hN : ∀ x ∈ c.map ψ, orderOf x = N := e ▸ forall_mem_ofFn_iff.2 ord
  refine ⟨Q, _, ‹_›, ψ, hψ, fun x hx => ?_⟩
  obtain ⟨i, rfl⟩ := get_of_mem hx
  obtain ⟨d, hd, e⟩ := hc.get (i.2.trans_eq hc.length_eq.symm) i.2
  rw [e, hψ.conj hd (P.loops_mem _ (get_mem ..))]
  exact ((MulAut.conj (ψ d)).orderOf_eq _).trans (hN _ (mem_map_of_mem (get_mem ..)))

variable [IsTopologicalGroup G]

theorem conj (P : IsPiece D g l) (d : G) (hD : ∀ x, d * x * d⁻¹ ∈ D' ↔ x ∈ D) :
    IsPiece D' g (l.map (MulAut.conj d)) := by
  obtain ⟨h, c, hg, P, hc⟩ := P
  refine ⟨_, _, by simpa, P.conj d hD, forall₂_map_left_iff.2 (forall₂_map_right_iff.2 (hc.imp ?_))⟩
  rintro x _ ⟨a, ha, rfl⟩
  exact ⟨_, (hD a).2 ha, by simp only [MulAut.conj_apply]; group⟩

theorem exists_eq (P : IsPiece D g (l₀ ++ x :: l₁)) : ∃ h c₀ c₁, h.length = g ∧
    Presents D h (c₀ ++ x :: c₁) ∧ Forall₂ (ConjIn D) c₀ l₀ ∧ Forall₂ (ConjIn D) c₁ l₁ := by
  obtain ⟨h, c, hg, P, hc⟩ := P
  obtain ⟨y, c₁, ⟨d, hd, rfl⟩, h₁, e⟩ := forall₂_cons_right_iff.1 (forall₂_drop_append _ _ _ hc)
  replace P := P.conj (D' := D) d fun x => by
    rw [mul_mem_cancel_right (inv_mem hd), mul_mem_cancel_left hd]
  rw [← take_append_drop l₀.length c, e, map_append, map_cons] at P
  exact ⟨_, _, _, by simpa, P,
    forall₂_map_left_iff.2 ((forall₂_take_append _ _ _ hc).imp fun _ _ h => h.conj hd),
    forall₂_map_left_iff.2 (h₁.imp fun _ _ h => h.conj hd)⟩

theorem amalgam (P₀ : IsPiece D₀ g₀ (x :: l₀)) (P₁ : IsPiece D₁ g₁ (x⁻¹ :: l₁))
    (A : IsAmalgam D D₀ D₁ x) : IsPiece D (g₀ + g₁) (l₁ ++ l₀) := by
  obtain ⟨h₀, _, c₀, rfl, P₀, ⟨⟩, e₀⟩ := P₀.exists_eq (l₀ := [])
  obtain ⟨h₁, c₁, _, rfl, P₁, e₁, ⟨⟩⟩ := (P₁.perm (perm_append_singleton _ _).symm).exists_eq
  exact ⟨_, _, length_append, Presents.amalgam P₀ P₁ A,
    rel_append (e₁.imp (ConjIn.mono A.right_le)) (e₀.imp (ConjIn.mono A.left_le))⟩

theorem hnn (P : IsPiece D₀ g (x :: y :: l)) (A : IsProfiniteHNNExtension D D₀ t x y) : IsPiece D (g + 1) l := by
  obtain ⟨h, _, c, rfl, P, ⟨⟩, e⟩ := P.exists_eq (l₀ := [])
  obtain ⟨z, c, ⟨d, hd, rfl⟩, hl, rfl⟩ := forall₂_cons_right_iff.1 e
  rw [← mul_inv_cancel_left d t] at A
  exact ⟨_, _, by simp, Presents.hnn P hd A, hl.imp (ConjIn.mono A.le)⟩

end IsPiece
end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Cuts.Gluing
