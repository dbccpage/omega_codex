import Gln.GaussianModel.ArthurParameters.Statement.Reductive
import Gln.GaussianModel.ArthurParameters.ChevalleyGroup.Product
import Gln.GaussianModel.ArthurParameters.Arithmetic.Points

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ArthurParameters
open Matrix Chevalley
variable {ι κ n m R S : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
  [CommRing R] [CommRing S] {C : Cartan ι} {D : Datum C κ}

namespace Split
variable (G : Split D n) (F : Chevalley C m) (z z' : κ → Rˣ) (f : R →+* S)

theorem mem_of_wt (M : Submodule ℤ (κ → ℤ)) (h : ∀ a, G.wt a ∈ M) (μ) : μ ∈ M :=
  Submodule.span_le.2 (Set.range_subset_iff.2 h) (G.span_wt.ge trivial)

theorem divided_e (i) : Divided (G.e i) :=
  ⟨Homog.isNilpotent (d := (G.wt · ⬝ᵥ D.coroot i)) fun a b h => by simp [G.wt_e i a b h, D.pairing], G.dvd_e i⟩

theorem divided_f (i) : Divided (G.f i) :=
  ⟨Homog.isNilpotent (d := (-G.wt · ⬝ᵥ D.coroot i)) fun a b h => by simp [G.wt_f i a b h, D.pairing], G.dvd_f i⟩

def cover : Chevalley C (n ⊕ m) where
  wt := Sum.elim (fun a i => G.wt a ⬝ᵥ D.coroot i) F.wt
  span_wt := top_le_iff.1 (F.span_wt.ge.trans (Submodule.span_mono (Set.range_subset_iff.2 fun a => ⟨.inr a, rfl⟩)))
  e i := fromBlocks (G.e i) 0 0 (F.e i)
  f i := fromBlocks (G.f i) 0 0 (F.f i)
  wt_e := by
    rintro i (a | a) (b | b) h <;> try exact (h rfl).elim
    exacts [by ext; simp [G.wt_e i a b h, D.pairing], F.wt_e i a b h]
  wt_f := by
    rintro i (a | a) (b | b) h <;> try exact (h rfl).elim
    exacts [by ext; simp [G.wt_f i a b h, D.pairing], F.wt_f i a b h]
  lie i j := by
    simp only [fromBlocks_multiply, sub_eq_add_neg, fromBlocks_neg, fromBlocks_add]
    simp [← sub_eq_add_neg, G.lie, F.lie]
    split_ifs <;> ext (a | a) (b | b) <;> simp [diagonal_apply]
  dvd_e i := ((G.divided_e i).blocks (F.divided_e i)).dvd
  dvd_f i := ((G.divided_f i).blocks (F.divided_f i)).dvd
  exists_form := by
    obtain ⟨⟨B, p, h⟩, B', p', h'⟩ := And.intro G.exists_form F.exists_form
    exact ⟨_, posDef_blocks p p', by simp [fromBlocks_transpose, fromBlocks_multiply, h, h']⟩

theorem cover_induction {P : Matrix (n ⊕ m) (n ⊕ m) R → Prop} (one : P 1) (mul : ∀ X Y, P X → P Y → P (X * Y))
    (e : ∀ i c, P (fromBlocks (exp (G.e i) c) 0 0 (exp (F.e i) c))) (f : ∀ i c, P (fromBlocks (exp (G.f i) c) 0 0 (exp (F.f i) c)))
    (x : (G.cover F).points R) : P x.1.1 := by
  have key {X Y} (p : Divided X) (q : Divided Y) (h : ∀ c, P (fromBlocks (exp X c) 0 0 (exp Y c))) {g : GL _ R} {c}
      (e : g.1 = exp (fromBlocks X 0 0 Y) c) : P g.1 ∧ P g⁻¹.1 := by
    rw [Units.inv_eq_of_mul_eq_one_right (a := exp (fromBlocks X 0 0 Y) (-c)) (by simp [e, ← (p.blocks q).exp_add]), e]
    simp [exp_blocks p q, h]
  have gen (g : GL _ R) : (∃ i c, g.1 = exp ((G.cover F).e i) c ∨ g.1 = exp ((G.cover F).f i) c) → P g.1 ∧ P g⁻¹.1 := fun ⟨i, _, h⟩ =>
    h.elim (key (G.divided_e i) (F.divided_e i) (e i)) (key (G.divided_f i) (F.divided_f i) (f i))
  exact Subgroup.closure_induction'' (p := fun g _ => P g.1) (fun g h => (gen g h).1) (fun g h => (gen g h).2) one (fun _ _ _ _ => mul _ _) x.2

theorem blocks_zero (x : (G.cover F).points R) : ∀ a b, x.1.1 (.inl a) (.inr b) = 0 :=
  G.cover_induction F (P := fun X => ∀ a b, X (.inl a) (.inr b) = 0) (by simp) (by simp +contextual [mul_apply]) (by simp) (by simp) x

def corner : (G.cover F).points R →* GL n R := MonoidHom.toHomUnits
  { toFun x := x.1.1.toBlocks₁₁
    map_one' := by ext; simp [toBlocks₁₁, one_apply]
    map_mul' x y := by ext; simp [toBlocks₁₁, mul_apply, blocks_zero] }

theorem range_corner : (G.corner F).range = .closure {g : GL n R | ∃ i c, g.1 = exp (G.e i) c ∨ g.1 = exp (G.f i) c} := by
  have key {X Y} (p : Divided X) (q : Divided Y) {x : (G.cover F).points R} {c} (e : x.1.1 = exp (fromBlocks X 0 0 Y) c) : (G.corner F x).1 = exp X c :=
    congrArg toBlocks₁₁ (e.trans (exp_blocks p q c))
  have unit {X : Matrix (n ⊕ m) _ _} (p : Divided X) (c : R) : IsUnit (exp X c) := .of_mul_eq_one (exp X (-c)) (by simp [← p.exp_add])
  rw [MonoidHom.range_eq_map, show (⊤ : Subgroup ((G.cover F).points R)) = _ from Subgroup.closure_closure_coe_preimage.symm, MonoidHom.map_closure]
  refine congrArg _ (subset_antisymm ?_ ?_)
  · rintro _ ⟨x, ⟨i, c, h⟩, rfl⟩
    exact ⟨i, c, h.imp (key (G.divided_e i) (F.divided_e i)) (key (G.divided_f i) (F.divided_f i))⟩
  rintro g ⟨i, c, h | h⟩
  · obtain ⟨x, e⟩ := unit ((G.cover F).divided_e i) c
    exact ⟨⟨x, Subgroup.subset_closure ⟨i, c, .inl e⟩⟩, ⟨i, c, .inl e⟩, Units.ext ((key (G.divided_e i) (F.divided_e i) e).trans h.symm)⟩
  · obtain ⟨x, e⟩ := unit ((G.cover F).divided_f i) c
    exact ⟨⟨x, Subgroup.subset_closure ⟨i, c, .inr e⟩⟩, ⟨i, c, .inr e⟩, Units.ext ((key (G.divided_f i) (F.divided_f i) e).trans h.symm)⟩

def proj : (G.cover F).points R →* G.points R :=
  (G.corner F).codRestrict _ fun x => Subgroup.closure_mono Set.subset_union_right ((G.range_corner F).le ⟨x, rfl⟩)

theorem proj_apply (x : (G.cover F).points R) (a b) : (G.proj F x).1.1 a b = x.1.1 (.inl a) (.inl b) := rfl

theorem coe_torus : (G.torus z).1 = diagonal fun a => (char (G.wt a) z).1 := rfl

def tor : (κ → Rˣ) →* G.points R := .mk' (fun z => ⟨G.torus z, Subgroup.subset_closure (.inl ⟨z, rfl⟩)⟩) fun z z' =>
  Subtype.ext (Units.ext (by simp [coe_torus]))

theorem coe_tor : (G.tor z).1 = G.torus z := rfl

theorem map_torus : GeneralLinearGroup.map f (G.torus z) = G.torus fun k => Units.map f (z k) :=
  Units.ext (by simp [coe_map, coe_torus, ← map_char])

theorem torus_mul_e (i) (c : R) : (G.torus z).1 * exp (G.e i) c = exp (G.e i) ((char (D.root i) z).1 * c) * (G.torus z).1 :=
  diagonal_mul_exp (z := fun a => char (G.wt a) z) (fun a b h => by rw [G.wt_e i a b h, char_add, mul_comm]) c

theorem torus_mul_f (i) (c : R) : (G.torus z).1 * exp (G.f i) c = exp (G.f i) ((char (-D.root i) z).1 * c) * (G.torus z).1 :=
  diagonal_mul_exp (z := fun a => char (G.wt a) z) (fun a b h => by rw [G.wt_f i a b h, sub_eq_neg_add, char_add]) c

theorem exists_conj (s) : ∃ s', G.proj F s * G.tor z = G.tor z * G.proj F s' := by
  have : (G.corner F).range ≤ (G.corner F).range.comap (MulAut.conj (G.tor z⁻¹).1).toMonoidHom := by
    rw [range_corner, Subgroup.closure_le]
    rintro g ⟨i, c, h | h⟩
    · exact Subgroup.subset_closure ⟨i, _, .inl ((Units.mul_inv_eq_iff_eq_mul _).2 ((congrArg (_ * ·) h).trans (G.torus_mul_e _ i c)))⟩
    · exact Subgroup.subset_closure ⟨i, _, .inr ((Units.mul_inv_eq_iff_eq_mul _).2 ((congrArg (_ * ·) h).trans (G.torus_mul_f _ i c)))⟩
  obtain ⟨s', e⟩ := this ⟨s, rfl⟩
  exact ⟨s', Subtype.ext (by simp [proj, e, mul_assoc])⟩

theorem exists_factors (x : G.points R) : ∃ z s, G.tor z * G.proj F s = x := by
  obtain ⟨x, h⟩ := x
  induction h using Subgroup.closure_induction with
  | mem x h =>
    obtain ⟨z, rfl⟩ | h := h
    · exact ⟨z, 1, by rw [map_one, mul_one]; rfl⟩
    obtain ⟨s, rfl⟩ := (G.range_corner F).ge (Subgroup.subset_closure h)
    exact ⟨1, s, by rw [map_one, one_mul]; rfl⟩
  | one => exact ⟨1, 1, by rw [map_one, map_one, one_mul]; rfl⟩
  | mul x y _ _ p q =>
    obtain ⟨⟨z, s, p⟩, z', s', q⟩ := And.intro p q
    obtain ⟨r, e⟩ := G.exists_conj F z' s
    exact ⟨z * z', r * s', Eq.trans (by simp only [map_mul, mul_assoc]; rw [← mul_assoc (G.tor z'), ← e, mul_assoc]) congr($p * $q)⟩
  | inv x _ p =>
    obtain ⟨z, s, p⟩ := p
    obtain ⟨r, e⟩ := G.exists_conj F z⁻¹ s⁻¹
    exact ⟨z⁻¹, r, e.symm.trans (Eq.trans (by simp) congr($p⁻¹))⟩

theorem map_proj (x) : GeneralLinearGroup.map f (G.proj F x).1 = (G.proj F ((G.cover F).mapPoints f x)).1 := Units.ext rfl

theorem proj_mem {x : (G.cover F).points S} (h : x.1 ∈ ((G.cover F).points R).map (GeneralLinearGroup.map f)) :
    (G.proj F x).1 ∈ (G.points R).map (GeneralLinearGroup.map f) := by
  obtain ⟨y, m, e⟩ := h
  exact ⟨_, (G.proj F ⟨y, m⟩).2, (G.map_proj F f _).trans (by congr 2; exact Subtype.ext e)⟩

theorem dot_coroots (χ : κ → ℤ) (μ : ι → ℤ) : χ ⬝ᵥ ∑ i, μ i • D.coroot i = (χ ⬝ᵥ D.coroot ·) ⬝ᵥ μ := by
  simp only [dotProduct_sum, dotProduct_smul, smul_eq_mul, mul_comm (μ _)]; rfl

theorem proj_cochar (μ) (t : Rˣ) : G.proj F ⟨_, (G.cover F).cochar_mem μ t⟩ = G.tor (t ^ (∑ i, μ i • D.coroot i) ·) := by
  refine Subtype.ext (Units.ext (Matrix.ext fun a b => ?_))
  simp only [proj_apply, coe_tor, coe_torus, coe_cochar, char_zpow, dot_coroots, diagonal_apply, Sum.inl.injEq]
  rfl

theorem isUnipotent_proj {x : (G.cover F).points R} (h : (G.cover F).IsUnipotent x.1) : G.IsUnipotent (G.proj F x).1 := by
  refine ⟨(G.proj F x).2, fun a b ne => ?_⟩
  let Q := Submodule.span ℤ (Set.range D.root)
  have root (i) : Q.mkQ (D.root i) = 0 := (Submodule.Quotient.mk_eq_zero _).2 (Submodule.subset_span ⟨i, rfl⟩)
  let d : n ⊕ m → _ := Sum.elim (Q.mkQ ∘ G.wt) 0
  have gen {X Y} (h : Homog (Q.mkQ ∘ G.wt) 0 X) : Homog d 0 (fromBlocks (α := R) X 0 0 Y) := by
    rintro (a | a) (b | b) ne
    exacts [h a b ne, (ne rfl).elim, (ne rfl).elim, sub_self 0]
  have hom := G.cover_induction F (P := Homog d 0) (.diagonal _) (fun _ _ p q => by simpa using p.mul q)
    (fun i c => gen (.exp (fun a b h => by simp [G.wt_e i a b h, root, -Submodule.mkQ_apply]) c))
    (fun i c => gen (.exp (fun a b h => by simp [G.wt_f i a b h, root, -Submodule.mkQ_apply]) c)) x
  have same : Q.mkQ (G.wt a - G.wt b) = 0 := by
    obtain rfl | ab := eq_or_ne a b
    exacts [by simp, hom (.inl a) (.inl b) (by simpa [ab, proj_apply] using ne)]
  have lift {μ} (h : μ ∈ AddSubsemigroup.closure (Set.range fun i => C.A i)) :
      ∃ χ ∈ AddSubsemigroup.closure (Set.range D.root), Q.mkQ χ = 0 ∧ ∀ i, χ ⬝ᵥ D.coroot i = μ i := by
    induction h using AddSubsemigroup.closure_induction with
    | mem _ h => obtain ⟨i, rfl⟩ := h; exact ⟨_, AddSubsemigroup.subset_closure ⟨i, rfl⟩, root i, D.pairing i⟩
    | add _ _ _ _ p q => obtain ⟨⟨χ, m, p⟩, χ', m', q⟩ := And.intro p q; exact ⟨_, add_mem m m', by simp [p, q, -Submodule.mkQ_apply]⟩
  obtain ⟨χ, mem, zero, e⟩ := lift (h.2 (.inl a) (.inl b) (by simpa [one_apply, proj_apply] using ne))
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).1 ((Submodule.Quotient.eq _).1 (same.trans zero.symm))
  obtain rfl : c = 0 := C.vecMul_injective <| funext fun i => by
    have := congr($hc ⬝ᵥ D.coroot i)
    simp only [sum_dotProduct, smul_dotProduct, D.pairing, sub_dotProduct, e] at this
    exact this.trans (by simp [cover])
  rwa [show G.wt a - G.wt b = χ by simpa [sub_eq_zero] using hc.symm]

end Split
end ArthurParameters
