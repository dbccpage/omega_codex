import Gln.ArtinConjecture.AllFields.GammaSpaces.CellAttachment.MooreSpace
open CategoryTheory Limits Simplicial Opposite AlgebraicTopology HomologicalComplex
noncomputable section
namespace ArtinAllFields.GammaSpaceModel.Cell

open scoped Classical

section
variable {G S T : Type} [Group G] [MulAction G S] [MulAction G T]

lemma equivariant_choice (free : ∀ (g : G) (x : S), g • x = x → g = 1) (r : S → T → Prop) (hr : ∀ (g : G) x y, r x y → r (g • x) (g • y))
    (h : ∀ x, ∃ y, r x y) : ∃ f : S → T, (∀ (g : G) x, f (g • x) = g • f x) ∧ ∀ x, r x (f x) := by
  choose f hf using h
  let o (x : S) : S := (Quotient.mk (MulAction.orbitRel G S) x).out
  have ho (g : G) (x) : o (g • x) = o x := congrArg Quotient.out (_root_.Quotient.sound (MulAction.mem_orbit x g))
  choose k hk using show ∀ x, ∃ g : G, g • x = o x from fun x => Quotient.mk_out (s := MulAction.orbitRel G S) x
  refine ⟨fun x => (k x)⁻¹ • f (o x), fun g x => ?_, fun x => by simpa [← hk] using hr (k x)⁻¹ _ _ (hf (o x))⟩
  have : k x = k (g • x) * g := inv_mul_eq_one.1 (free _ x (by rw [mul_smul, mul_smul, hk, ho, ← hk, inv_smul_smul]))
  simp [ho, this, mul_smul]

@[reducible] def listAction : MulAction G (List S) where
  smul g := List.map (g • ·)
  one_smul l := show List.map _ l = l by simp
  mul_smul g h l := show List.map _ l = List.map _ (List.map _ l) by simp [mul_smul]

@[reducible] def natAction : MulAction G ℕ := { smul _ n := n, one_smul _ := rfl, mul_smul _ _ _ := rfl }
end

variable {Γ κ : Type} [Group Γ] [Field κ] [Nontriv (Units.coeHom κ)]
local notation "χ" => Units.coeHom κ

theorem exists_telescope₂ (T : SimplicialGSet (Γ × κˣ)) (m : ℕ) (e : Module.End κ (((C χ).obj T).X (m + 1))) (idem : ∀ z, e (e z) = e z)
    (he : ∀ g z, e ((twistedChainAction χ T g).f _ z) = (twistedChainAction χ T g).f _ (e z)) (S : SubMulAction (Γ × κˣ) (T.S ⦋m + 1⦌))
    (free : ∀ (g : Γ × κˣ) (x : S), g • x = x → g = 1) (low : ∀ x, Low T m x → x ∉ S) (off : ∀ x ∉ S, e (gen χ T x) = 0) :
    ∃ (V : SimplicialGSet (Γ × κˣ)) (q : skel T (m + 1) ⟶ V) (b : pt ⟶ V) (v : ((C χ).obj V).X (m + 1) →ₗ[κ] ((C χ).obj T).X (m + 1)),
      Dim V (m + 2) ∧ RelFree b ∧ (∀ x y : V.S ⦋m⦌, x = y) ∧ (∀ i, i ≠ m + 1 → IsZero (((C χ).obj V).homology i)) ∧
      (∀ z, e (v (((C χ).map q).f _ z)) = e (((C χ).map (skelι T _)).f _ z)) ∧
      ∀ z, e (v z) = 0 ↔ ∃ w, ((C χ).obj V).d (m + 2) (m + 1) w = z := by
  let _ := listAction (G := Γ × κˣ) (S := S)
  let _ := listAction (G := Γ × κˣ) (S := T.S ⦋m + 1⦌)
  let _ := natAction (G := Γ × κˣ)
  obtain ⟨L, hL, sum⟩ := equivariant_choice free (fun x (l : List (T.S ⦋m + 1⦌)) => (l.map (gen χ T)).sum = e (gen χ T x))
    (fun g x l h => by
      have this (y : T.S ⦋m + 1⦌) : gen χ T (g • y) = χ g.2 • (twistedChainAction χ T g.1).f _ (gen χ T y) := by rw [cact_gen_eq_gen_smul, ← gen_smul, smul_smul]; simp
      show ((l.map _).map _).sum = e (gen χ T (g • x.1))
      rw [this, map_smul, he, ← h]
      simp only [map_list_sum, List.smul_sum, List.map_map, Function.comp_def, this])
    fun x => lin_mem .id
      { carrier := {z | ∃ l : List (T.S ⦋m + 1⦌), (l.map (gen χ T)).sum = z}
        zero_mem' := ⟨[], rfl⟩
        add_mem' := by rintro _ _ ⟨l, rfl⟩ ⟨l', rfl⟩; exact ⟨l ++ l', by simp⟩
        smul_mem' := by
          rintro c _ ⟨l, rfl⟩
          by_cases h : c = 0
          exacts [⟨[], by simp [h]⟩, ⟨l.map (((1 : Γ), Units.mk0 c h) • ·), by simp [List.smul_sum, Function.comp_def, gen_smul]⟩] }
      (fun y => ⟨[y], by simp⟩) _
  let s (x : T.S ⦋m + 1⦌) : List S := if h : x ∈ S then [⟨x, h⟩] else []
  have hs (g : Γ × κˣ) (x) : s (g • x) = (s x).map (g • ·) := by by_cases h : x ∈ S <;> simp [s, h, S.smul_mem_iff' g]
  obtain ⟨D, ho, φ₀, ψ₀, φ₁, ψ₁⟩ : ∃ D : MooreSpaceData (Γ × κˣ) (List S × ℕ), D.o = ([], 0) ∧ (∀ n, D.φ ([], n) = ([], n + 1)) ∧
      (∀ n, D.ψ ([], n) = ([], n + 1)) ∧ (∀ x l n, D.φ (x :: l, n) = ((L x).flatMap s, n + 1)) ∧ ∀ x l n, D.ψ (x :: l, n) = (l, n) := by
    refine ⟨⟨([], 0), fun e => (e.1.casesOn [] fun x _ => (L x).flatMap s, e.2 + 1), fun e => e.1.casesOn ([], e.2 + 1) fun _ l => (l, e.2),
      fun _ => rfl, ?_, ?_⟩, rfl, fun _ => rfl, fun _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl⟩ <;> rintro g ⟨_ | ⟨x, l⟩, n⟩
    exacts [rfl, Prod.ext (show (L (g • x)).flatMap s = ((L x).flatMap s).map _ by
      rw [show L (g • x) = (L x).map _ from hL g x, List.flatMap_map, List.map_flatMap]; simp only [hs]) rfl, rfl, rfl]
  obtain ⟨q, hq⟩ := D.exists_map m (dim_skel T _) (fun x => (s x.1, 0)) (fun g x => Prod.ext (hs g x.1) rfl)
    fun x h => by simp [s, ho, low _ (h.map (skelι T _))]
  obtain ⟨v, hv⟩ := D.lift m χ (fun e => (e.1.map fun x : S => gen χ T x.1).sum) fun a e => by
    show ((e.1.map _).map _).sum = _
    simp only [List.smul_sum, List.map_map, Function.comp_def, SubMulAction.val_smul, gen_smul]
  have es (x) : e ((s x).map fun x : S => gen χ T x.1).sum = e (gen χ T x) := by by_cases h : x ∈ S <;> simp [s, h, off]
  refine ⟨_, q, _, v, D.dim m, D.relFree m ?_, MooreSpaceData.low_eq le_rfl, D.isZero m χ (fun e => toLex (e.2, -(e.1.length : ℤ)))
    (fun g e => congrArg (fun k : ℕ => toLex (e.2, -(k : ℤ))) (List.length_map _)) ?_ ?_, ?_, fun z => ⟨fun hz => ?_, ?_⟩⟩
  · rintro g ⟨_ | ⟨x, l⟩, n⟩ hg h g'
    exacts [rfl, absurd (congrArg Prod.fst (free g x (List.cons.inj (congrArg Prod.fst h)).1)) hg]
  · rintro ⟨_ | ⟨x, l⟩, n⟩ <;> simp [φ₀, φ₁, Prod.Lex.toLex_lt_toLex]
  · rintro ⟨_ | ⟨x, l⟩, n⟩ <;> simp [ψ₀, ψ₁, Prod.Lex.toLex_lt_toLex]
  · refine lin_eq (e ∘ₗ v ∘ₗ (((C χ).map q).f _).hom) (e ∘ₗ (((C χ).map (skelι T _)).f _).hom) fun x => ?_
    simp only [LinearMap.comp_apply, map_gen, hq]
    rw [← MooreSpaceData.c, hv, es]
  · obtain ⟨N, _, _, k, hk⟩ : ∃ (N : Type) (_ : AddCommGroup N) (_ : Module κ N) (k : _ →ₗ[κ] N),
        ∀ z, k z = 0 ↔ ∃ w, ((C χ).obj (D.V m)).d (m + 2) (m + 1) w = z :=
      ⟨_, _, _, (LinearMap.range (((C χ).obj (D.V m)).d (m + 2) (m + 1)).hom).mkQ, fun _ => Submodule.Quotient.mk_eq_zero _⟩
    have k₀ (n : ℕ) : D.c m χ ([], n) = 0 := IsScalarFixedSimplex.gen χ fun a => (D.cell_smul m _ _).symm
    have k₁ (x l n) : k (D.c m χ (x :: l, n)) = k (D.c m χ ((L x).flatMap s, n + 1)) + k (D.c m χ (l, n)) := by
      have := (hk _).2 ⟨_, D.d_rel m χ (x :: l, n)⟩
      rwa [φ₁, ψ₁, map_sub, map_add, sub_eq_zero, eq_comm] at this
    choose u hu using fun n : ℕ => exists_lift χ T (fun x => k (D.c m χ (s x, n))) fun a x => by rw [← map_smul, ← D.c_smul, hs]; rfl
    have k₂ (l : List _) (n) : k (D.c m χ (l.flatMap s, n)) = u n (l.map (gen χ T)).sum := by
      induction l with
      | nil => simp [k₀]
      | cons x l ih => rw [List.flatMap_cons, List.map_cons, List.sum_cons, map_add, ← ih, hu]; by_cases h : x ∈ S <;> simp [s, h, k₁, k₀]
    have k₃ (n) : ∀ z, u n z = u (n + 1) (e z) := lin_eq (u n) (u (n + 1) ∘ₗ e) fun x => by
      by_cases h : x ∈ S
      · rw [hu, show s x = _ from dif_pos h, k₁, k₂, sum, k₀, map_zero, add_zero]; rfl
      · simp [hu, s, h, off, k₀]
    have k₄ (n z) : u n (e z) = u 0 (e z) := by
      induction n with
      | zero => rfl
      | succ n ih => rw [← ih, k₃ n, idem]
    rw [← hk, MooreSpaceData.c_eq k (u 0 ∘ₗ e ∘ₗ v) ?_ z]
    · simp [hz]
    rintro ⟨l, n⟩
    simp only [LinearMap.comp_apply, hv]
    induction l with
    | nil => simp [k₀]
    | cons x l ih => rw [k₁, ih, k₂, sum, k₄, List.map_cons, List.sum_cons, map_add, map_add]
  · rintro ⟨w, rfl⟩
    have this (l : List _) : e ((l.flatMap s).map fun x : S => gen χ T x.1).sum = e (l.map (gen χ T)).sum := by
      induction l with
      | nil => rfl
      | cons x l ih => simp only [List.flatMap_cons, List.map_append, List.sum_append, map_add, ih, es, List.map_cons, List.sum_cons]
    refine D.apply_d m χ (e ∘ₗ v) ?_ w
    rintro ⟨_ | ⟨x, l⟩, n⟩ <;> simp only [LinearMap.comp_apply, hv, φ₀, ψ₀, φ₁, ψ₁, this, sum, idem] <;> simp

end ArtinAllFields.GammaSpaceModel.Cell
