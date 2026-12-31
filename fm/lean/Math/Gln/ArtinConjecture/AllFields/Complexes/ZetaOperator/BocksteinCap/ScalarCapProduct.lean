import Gln.ArtinConjecture.AllFields.Chains.CapProduct
import Gln.ArtinConjecture.AllFields.Chains.ListFormulas
noncomputable section
open scoped Classical
namespace ArtinAllFields.Zeta.BocksteinCap
open Ch
open ArtinSoluble.Z.K (map_cob cob_map cob_smul cob_congr cob_zero)
variable {R Λ Γ Γ' I J A B M N : Type} [CommRing R] [CommRing Λ] [Algebra R Λ] [Group Γ] [Group Γ'] [AddCommGroup A] [Module R A]
  [AddCommGroup B] [Module R B] [AddCommGroup M] [Module R M] [Module Λ M] [IsScalarTower R Λ M] {Φ : Sys R Γ I A} {Ψ : Sys R Γ' J B}
  {χ : Γ → Λ} {G : List I → A → M} {g : ℕ} {s : List I} {a : A}

variable (Φ χ G) in
def IsTwistedInvariant₂ : Prop := (∀ a, G [] a = 0) ∧ ∀ s γ r a b x, Φ.Comb s γ r a b x → ∀ t ⊆ s, χ γ • G (t.map (Φ.act γ)) x = r • G t a + G t b

theorem IsTwistedInvariant₂.isCo (h : IsTwistedInvariant₂ Φ χ G) (v : Φ.Valid) {c : List I → Λ} (hc : ∀ γ s, c (List.map (Φ.act γ) s) = c s * χ γ) (α β : List I → List I)
    (hα : ∀ f s, α (List.map f s) = (α s).map f) (hβ : ∀ f s, β (List.map f s) = (β s).map f) (le : ∀ s, β s ⊆ s) :
    Φ.IsCo fun s a => c (α s) • G (β s) a :=
  .of_comb v (fun a => by rw [List.subset_nil.1 (le []), h.1, smul_zero]) fun s _ γ r a b x k => by
    rw [hα, hβ, hc, mul_smul, h.2 _ _ _ _ _ _ k _ (le s), smul_add, smul_comm]

variable (G g) in
def capCo (c : List I → Λ) (s : List I) (a : A) : M := aw g (fun t u => c u • G t a) s

theorem IsTwistedInvariant₂.isCo_cap (h : IsTwistedInvariant₂ Φ χ G) (v : Φ.Valid) {c : List I → Λ} (hc : ∀ γ s, c (List.map (Φ.act γ) s) = c s * χ γ) (g : ℕ) :
    Φ.IsCo (capCo G g c) :=
  h.isCo v hc (fun s => s.drop (s.length - (g + 1))) (fun s => s.take (s.length - g)) (by simp) (by simp) fun _ => List.take_subset _ _

theorem capCo_congr (nil : ∀ a, G [] a = 0) {c c' : List I → Λ} (h : ∀ u : List I, u.length = g + 1 → c u = c' u) : capCo G g c = capCo G g c' := by
  funext s a
  obtain e | ⟨-, e⟩ := CapAux.faces g s
  · simp only [capCo, aw, e, nil, smul_zero]
  · simp only [capCo, aw, h _ e]

theorem cob_smul_const (c : List I → Λ) (m : M) : cob (fun u => c u • m) s = cob c s • m := (map_cob (LinearMap.toSpanSingleton Λ M m) c s).symm

theorem d_capCo [DifferentialGrading M] (hM : IsDifferentialGraded Λ M) (nil : ∀ a, G [] a = 0) (cl : ∀ t ⊆ s, d (G t a) = cob (G · a) t) (c : List I → Λ) :
    cob (capCo G g c · a) s = d (capCo G g c s a) + (-1 : ℤ) ^ (s.length + g) • capCo G (g + 1) (cob c) s a := by
  refine (coboundary_alexanderWhitney₂ g (m := fun t u => c u • G t a) (funext fun _ => by simp [nil]) s).trans ?_
  simp only [capCo, aw, hM.d_smul, cl _ (List.take_subset _ _), cob_smul, cob_smul_const]

theorem d_face (v : Φ.Valid) (m : a ∈ Φ.sub s) (t) (le : t ⊆ s) : d (Φ.of t a) = cob (Φ.of · a) t := by
  obtain rfl | ne := eq_or_ne t []
  · simp
  · exact v.d_of (v.sub_anti ne le m)

theorem tw_of_isCo (h : Φ.IsCo G) (v : Φ.Valid) : IsTwistedInvariant₂ Φ (1 : Γ → R) G := ⟨h.nil, fun _ _ _ _ _ _ k _ le => (one_smul _ _).trans (h.comb v k le)⟩

variable (Φ g) in
def cp (c : List I → R) : Module.End R Φ.Ch := Φ.desc (capCo Φ.of g c)

variable (Φ) in
structure Inv (c : List I → R) : Prop where
  valid : Φ.Valid
  inv : ∀ γ s, c (List.map (Φ.act γ) s) = c s

namespace Inv
variable {c c' : List I → R} (h : Inv Φ c)
include h

theorem isCo (g : ℕ) : Φ.IsCo (capCo Φ.of g c) := (tw_of_isCo Φ.isCo_of h.1).isCo_cap h.1 (by simp [h.2]) g

theorem desc_cp_of (k : Φ.IsCo G) (m : a ∈ Φ.sub s) : Φ.desc G (cp Φ g c (Φ.of s a)) = capCo G g c s a := by
  rw [cp, (h.isCo g).desc_of m, capCo, capCo, aw, aw, map_smul]
  obtain e | ⟨e, -⟩ := CapAux.faces g s
  · simp only [e, k.nil, Sys.of_nil, map_zero]
  · rw [k.desc_of (h.1.sub_anti e (List.take_subset _ _) m)]

theorem deg : Deg (-g) (cp Φ g c) := fun n x => Sys.mem_of_deg (cp Φ g c) fun s a m l => by
  rw [cp, (h.isCo g).desc_of m]
  refine h.1.isDifferentialGraded₂.smul_mem _ ?_
  obtain e | e := le_or_gt s.length g
  · simp [Nat.sub_eq_zero_of_le e]
  · exact Sys.of_mem (by rw [List.length_take]; omega)

theorem isHom (cl : ∀ s, cob c s = 0) : IsHom (-g) (cp Φ g c) := ⟨h.deg, fun x => by
  induction x using Sys.Ch.ind with
  | add x y a b => simp only [map_add, a, b]
  | of s a m =>
    rw [cp, (h.isCo g).desc_of m, (h.isCo g).desc_d h.1 m, d_capCo h.1.isDifferentialGraded₂ (by simp) (d_face h.1 m)]
    simp [capCo, aw, cl]⟩

theorem map_scalarCapProduct {q π f} {c' : List J → R} (k : Inv Ψ c') (hf : Φ.IsMap Ψ q π f) (e : ∀ s, c' (List.map π s) = c s) (x) :
    Φ.map Ψ π f (cp Φ g c x) = cp Ψ g c' (Φ.map Ψ π f x) := by
  induction x using Sys.Ch.ind' with
  | zero => simp
  | add x y a b => simp only [map_add, a, b]
  | of s ne a m =>
    rw [hf.map_of m, Sys.map, h.desc_cp_of (hf.isCo Ψ.isCo_of) m, cp, (k.isCo g).desc_of (hf.sub s ne a m)]
    simp [capCo, aw, ← e]

theorem mem_chainsOnVertices {V x} (m : x ∈ Φ.chainsOnVertices V) : cp Φ g c x ∈ Φ.chainsOnVertices V := by
  refine (Submodule.span_le (p := (Φ.chainsOnVertices V).comap (cp Φ g c))).2 ?_ m
  rintro _ ⟨s, a, k, rfl⟩
  by_cases m : a ∈ Φ.sub s
  · rw [SetLike.mem_coe, Submodule.mem_comap, cp, (h.isCo g).desc_of m]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, a, fun i m => k i (List.take_subset _ _ m), rfl⟩)
  · simp [Sys.of_eq_zero (.inr (.inl m))]

theorem cp_mul_cp (k : Inv Φ c') {g' : ℕ} {w} (l : Inv Φ w) (e : ∀ s, w s = c (s.take (g + 1)) * c' (s.drop g)) :
    cp Φ g c * cp Φ g' c' = cp Φ (g + g') w := Sys.hom_ext fun s _ a m => by
  refine (k.desc_cp_of (h.isCo g) m).trans (.trans ?_ ((l.isCo _).desc_of m).symm)
  have t : (s.take (s.length - g')).take ((s.take (s.length - g')).length - g) = s.take (s.length - (g + g')) := by
    rw [List.take_take, List.length_take]; congr 1; omega
  simp only [capCo, aw, t]
  obtain z | z := le_or_gt s.length (g + g')
  · simp [Nat.sub_eq_zero_of_le z]
  · rw [e, smul_comm, smul_smul, List.drop_drop, List.drop_take, List.length_take,
      show min (s.length - g') s.length - (g + 1) = s.length - (g + g' + 1) by omega]
    congr 4 <;> omega

theorem comm (cl : ∀ s, cob c s = 0) {G : List I → A → R} (k : Φ.IsCo G) (cl' : ∀ s, ∀ a ∈ Φ.sub s, cob (G · a) s = 0) {e : ℕ} (ev : Even e)
    {x : Φ.Ch} (m : x ∈ DifferentialGrading.X (e + g : ℕ)) (cy : d x = 0) : Φ.desc G (cp Φ g c x) = Φ.desc (cup e (fun s (r : R) => c s * r) G) x := by
  have co := (tw_of_isCo k h.1).isCo h.1 (c := c) (by simp [h.2])
  have k' : Φ.IsCo (cup e (fun s (r : R) => c s * r) G) :=
    co (fun s => s.take (s.length - e)) (fun s => s.drop (s.length - (e + 1))) (by simp) (by simp) fun _ => List.drop_subset _ _
  obtain ⟨z, hz⟩ := exists_cupOne g e
  have b : Φ.IsCo fun t a => (z t.length).sum fun f n => n • c (.ofFn (t.get ∘ f.1)) • G (.ofFn (t.get ∘ f.2)) a := by
    let α {n} (l : List (Fin n)) (t : List I) := l.filterMap (t[·.1]?)
    have nat {n} (l : List (Fin n)) (f s) : α l (List.map f s) = (α l s).map f := by simp [α, List.map_filterMap]
    have eq (t : List I) {j} (f : Fin j → Fin t.length) : List.ofFn (t.get ∘ f) = α (.ofFn f) t := by simp [α, Function.comp_def]
    simp only [eq]
    exact .byLength (η := fun n t a => (z n).sum fun f n => n • c (α (.ofFn f.1) t) • G (α (.ofFn f.2) t) a) fun n => .sum fun f _ =>
      (co _ _ (nat _) (nat _) fun s i m => (List.mem_filterMap.1 m).elim fun _ m => List.mem_of_getElem? m.2).zsmul _
  obtain ⟨F, hF⟩ : ∃ F : Φ.Ch →ₗ[R] R, ∀ s, ∀ a ∈ Φ.sub s, s.length = g + e + 1 →
      cup e (fun s (r : R) => c s * r) G s a - capCo G g c s a = F (d (Φ.of s a)) := ⟨_, fun s a m l => .trans (by
    rw [← hz I R (fun t u => c t • G u a) s l (fun _ _ _ _ _ _ => by rw [cob_smul_const, cl, zero_smul])
      (fun _ _ u le _ l => by rw [cob_smul, cl' _ _ (h.1.sub_anti (by rintro rfl; simp at l) le m), smul_zero]),
      (ev.mul_left g).neg_one_pow, one_smul]
    rfl) (b.desc_d h.1 m).symm⟩
  have := Sys.mem_of_deg (Φ.desc (cup e (fun s (r : R) => c s * r) G) - Φ.desc G ∘ₗ cp Φ g c - F ∘ₗ Φ.D) (S := ⊥)
    (fun s a m l => by simp [k'.desc_of m, h.desc_cp_of k m, hF s a m (by omega)]) m
  exact .symm (by simpa [cy, sub_eq_zero] using this)

end Inv
end ArtinAllFields.Zeta.BocksteinCap
