import Gln.ArtinConjecture.AllFields.PatchedComplexes.Patching.Transfer
import Gln.ArtinConjecture.AllFields.PatchedComplexes.Frames.HypothesisDefs
noncomputable section
open scoped Classical
namespace ArtinAllFields.Pat
open CategoryTheory ArtinAllFields.CyclicPatchedModules CochainComplex Filter
variable {I Λ ι ι' J : Type} {A : I → Type} [∀ i, CommRing (A i)] [CommRing Λ] {𝒰 : Ultrafilter I} (x : (∀ i, A i) →+* Λ) {X Y Z : ∀ i, Cx (A i)}

namespace Cone
open mappingCone
variable {a b c : ℤ} (f g : ∀ i, (X i).X a ⟶ (Y i).X b)

abbrev pr := OperatorCalculus.piMod.map (X := fun i => (X i).X a) (Y := fun i => (Y i).X b) f

def pe : (pat x X).X a ⟶ (pat x Y).X b := (OperatorCalculus.tens x).F.map (pr f)

@[reassoc] theorem pe_comp_pe (g : ∀ i, (Y i).X b ⟶ (Z i).X c) : pe x f ≫ pe x g = pe x fun i => f i ≫ g i := ((OperatorCalculus.tens x).F.map_comp (pr f) (pr g)).symm

theorem patchedEntry_add : pe x f + pe x g = pe x fun i => f i + g i := ((OperatorCalculus.tens x).F.map_add (f := pr f) (g := pr g)).symm

theorem pe_neg : -pe x f = pe x fun i => -f i := ((OperatorCalculus.tens x).F.map_neg (f := pr f)).symm

theorem pe_id_eq_id : (pe x fun i => 𝟙 ((X i).X a)) = 𝟙 _ := (OperatorCalculus.tens x).F.map_id ((OperatorCalculus.pi X).X a)

theorem patchedEntry_zero : (pe x fun i => (0 : (X i).X a ⟶ (Y i).X b)) = 0 := (OperatorCalculus.tens x).F.map_zero ((OperatorCalculus.pi X).X a) ((OperatorCalculus.pi Y).X b)

theorem pat_d_eq_pe_d : (pat x X).d a b = pe x fun i => (X i).d a b := rfl

theorem patchedMap_f (f : ∀ i, X i ⟶ Y i) : (patchedMap x f).f a = pe x fun i => (f i).f a := rfl

theorem map_f {C : Cx Λ} {t u : C ⟶ C} (h) : (mappingCone.map t t u u h).f a ≫ (fst t).1.v a (a + 1) rfl = (fst t).1.v a (a + 1) rfl ≫ u.f _ ∧
    (mappingCone.map t t u u h).f a ≫ (snd t).v a a (add_zero a) = (snd t).v a a (add_zero a) ≫ u.f _ := by
  constructor <;> apply ext_from _ (a + 1) a rfl <;> simp [mappingCone.map]

variable (t : ∀ i, X i ⟶ X i)

theorem exists_term (n : ℤ) : ∃ e : (pat x fun i => mappingCone (t i)).X n ≅ (mappingCone (patchedMap x t)).X n,
    (e.hom ≫ (fst _).1.v n (n + 1) rfl = pe x fun i => (fst (t i)).1.v n (n + 1) rfl) ∧
      e.hom ≫ (snd _).v n n (add_zero n) = pe x fun i => (snd (t i)).v n n (add_zero n) := by
  refine ⟨⟨pe x (fun i => (fst (t i)).1.v n (n + 1) rfl) ≫ (inl _).v (n + 1) n (by omega) + pe x (fun i => (snd (t i)).v n n (add_zero n)) ≫ (inr _).f n,
    (fst _).1.v n (n + 1) rfl ≫ pe x (fun i => (inl (t i)).v (n + 1) n (by omega)) + (snd _).v n n (add_zero n) ≫ pe x fun i => (inr (t i)).f n,
    ?_, ?_⟩, by simp, by simp⟩ <;> simp [pe_comp_pe, pe_comp_pe_assoc, patchedEntry_add, id_X, pe_id_eq_id, patchedEntry_zero]

theorem exists_iso {t'} (ht : patchedMap x t = t') : ∃ e : (pat x fun i => mappingCone (t i)) ≅ mappingCone t',
    ∀ (u : ∀ i, X i ⟶ X i) (h : ∀ i, t i ≫ u i = u i ≫ t i) u', patchedMap x u = u' →
      ∃ h', patchedMap x (fun i => mappingCone.map _ _ _ _ (h i)) ≫ e.hom = e.hom ≫ mappingCone.map t' t' u' u' h' := by
  subst ht
  choose e a b using exists_term x t
  refine ⟨HomologicalComplex.Hom.isoOfComponents e ?_, ?_⟩
  · rintro n _ rfl
    apply ext_to _ (n + 1) (n + 1 + 1) rfl <;>
      simp only [Category.assoc, a, b, reassoc_of% a, reassoc_of% b, d_fst_v _ n (n + 1) (n + 1 + 1) rfl rfl, d_snd_v _ n (n + 1) rfl,
        Preadditive.comp_neg, Preadditive.comp_add, pat_d_eq_pe_d, patchedMap_f, pe_comp_pe, pe_neg, patchedEntry_add]
  · rintro u h _ rfl
    refine ⟨by rw [← patchedMap_comp₂, ← patchedMap_comp₂, funext h], HomologicalComplex.hom_ext _ _ fun n => ?_⟩
    apply ext_to _ n (n + 1) rfl <;>
      simp only [HomologicalComplex.comp_f, HomologicalComplex.Hom.isoOfComponents_hom_f, Category.assoc, a, b, reassoc_of% a, reassoc_of% b,
        map_f, patchedMap_f, pe_comp_pe]

end Cone

abbrev patchedOperatorComplex (K : ∀ i, OperatorComplex (A i) ι) : OperatorComplex Λ ι := ⟨pat x fun i => (K i).X, fun b => patchedMap x fun i => (K i).op b⟩

abbrev rename (f : ι' → ι) (K : OperatorComplex Λ ι) : OperatorComplex Λ ι' := ⟨K.X, fun b => K.op (f b)⟩

theorem isKoszul_rename (f : ι' → ι) (a : J → ι') {c : J → Λ} {L : OperatorComplex Λ ι} : ∀ {l : List J} {K}, OperatorComplex.IsKoszul (l.map fun j => (f (a j), c j)) K L →
    OperatorComplex.IsKoszul (l.map fun j => (a j, c j)) (rename f K) (rename f L)
  | [], _, h => congrArg (rename f) h
  | _ :: _, _, ⟨K, ⟨h, e, k⟩, r⟩ => ⟨rename f K, ⟨fun _ => h _, e, fun _ => k _⟩, isKoszul_rename f a r⟩

def Raised {N : ℕ} (p k : ℕ) (a : ℕ → ι) (good : ι → Prop) (x : Fin N → Λ) (𝔡 : Ideal Λ) (C C' : OperatorComplex Λ ι) : Prop :=
  let 𝔟 := Ideal.span {(p : Λ)} ⊔ 𝔡
  let Δ := ∏ a ∈ (Finset.univ : Finset (Fin N)).offDiag, (x a.1 - x a.2)
  ∃ L, OperatorComplex.IsKoszul ((List.range N).map fun i => (a (i + 1), (∏ j, (1 - Polynomial.C (x j) * Polynomial.X)).coeff (i + 1))) C L ∧
    ∃ (α : Mat L.X C'.X) (β : Mat C'.X L.X), IsChainMapMod 𝔡 0 α ∧ (∀ a, good a → Inter 𝔡 0 α (L.op a) (C'.op a)) ∧
      IsChainMapMod 𝔟 0 β ∧ Null 𝔟 0 (β ∘[0] α - Δ ^ k • mat (𝟙 L.X)) ∧ Null 𝔟 0 (α ∘[0] β - Δ ^ k • mat (𝟙 C'.X))

variable {x} [IsLocalRing Λ] [IsNoetherianRing Λ] (h : IsLim 𝒰 x) {K K' : ∀ i, OperatorComplex (A i) ι} {P : ∀ i, OperatorComplex (A i) ι → Prop}
include h

theorem IsLim.cone {a} {c : ∀ i, A i} (H : ∀ᶠ i in 𝒰, ∃ L, OperatorComplex.IsCone a (c i) (K i) L ∧ P i L) :
    ∃ L, OperatorComplex.IsCone a (x c) (patchedOperatorComplex x K) (patchedOperatorComplex x L) ∧ ∀ᶠ i in 𝒰, P i (L i) := by
  let t (i) := (K i).op a - c i • 𝟙 _
  have : ∀ i, ∃ (L : OperatorComplex (A i) ι) (e : L.X ≅ mappingCone (t i)) (u : ι → ((K i).X ⟶ (K i).X)) (hu : ∀ b, t i ≫ u b = u b ≫ t i),
      (∀ b, L.op b ≫ e.hom = e.hom ≫ mappingCone.map _ _ _ _ (hu b)) ∧ ((∃ L, OperatorComplex.IsCone a (c i) (K i) L ∧ P i L) → u = (K i).op ∧ P i L) := fun i => by
    by_cases k : ∃ L, OperatorComplex.IsCone a (c i) (K i) L ∧ P i L
    · obtain ⟨L, ⟨hu, e, k⟩, p⟩ := k; exact ⟨L, e, _, hu, k, fun _ => ⟨rfl, p⟩⟩
    · exact ⟨⟨mappingCone (t i), fun _ => 𝟙 _⟩, .refl _, fun _ => 𝟙 _, by simp, by simp [mappingCone.map_id], k.elim⟩
  choose L e u hu he g using this
  obtain ⟨E, k⟩ := Cone.exists_iso x t (t' := (patchedOperatorComplex x K).op a - x c • 𝟙 _) (by dsimp only [t]; rw [patchedMap_sub, patchedMap_smul, patchedMap_id])
  choose cm k using fun b => k (u · b) (hu · b) ((patchedOperatorComplex x K).op b) (h.map_congr (H.mono fun i m => congrFun (g i m).1 b))
  refine ⟨L, ⟨cm, Iso.mk (patchedMap x fun i => (e i).hom) (patchedMap x fun i => (e i).inv) (by rw [← patchedMap_comp₂]; simp only [Iso.hom_inv_id, patchedMap_id])
    (by rw [← patchedMap_comp₂]; simp only [Iso.inv_hom_id, patchedMap_id]) ≪≫ E, fun b => ?_⟩, H.mono fun i m => (g i m).2⟩
  rw [Iso.trans_hom, Category.assoc, ← k, ← Category.assoc, ← Category.assoc]
  dsimp only
  rw [← patchedMap_comp₂, ← patchedMap_comp₂, funext (he · b)]

theorem IsLim.koszul {l : List J} {a : J → ι} {c : J → ∀ i, A i} (H : ∀ᶠ i in 𝒰, ∃ L, OperatorComplex.IsKoszul (l.map fun j => (a j, c j i)) (K i) L ∧ P i L) :
    ∃ L, OperatorComplex.IsKoszul (l.map fun j => (a j, x (c j))) (patchedOperatorComplex x K) (patchedOperatorComplex x L) ∧ ∀ᶠ i in 𝒰, P i (L i) := by
  induction l generalizing K with
  | nil => exact ⟨K, rfl, H.mono fun i ⟨L, (e : K i = L), p⟩ => e ▸ p⟩
  | cons j l ih =>
    obtain ⟨M, m, H⟩ := h.cone (K := K) (a := a j) (c := c j) (P := fun i M => ∃ L, OperatorComplex.IsKoszul (l.map fun j => (a j, c j i)) M L ∧ P i L)
      (H.mono fun i ⟨L, ⟨M, m, k⟩, p⟩ => ⟨M, m, L, k, p⟩)
    exact (ih H).imp fun _ k => ⟨⟨_, m, k.1⟩, k.2⟩

theorem IsLim.raised {N p k a 𝔟} {y : Fin N → ∀ i, A i} {𝔞 : ∀ i, Ideal (A i)} {g : I → ι → Prop} (le : Into x 𝔞 𝔟)
    (H : ∀ᶠ i in 𝒰, Raised p k a (g i) (y · i) (𝔞 i) (K i) (K' i)) :
    Raised p k a (fun b => ∀ᶠ i in 𝒰, g i b) (fun j => x (y j)) 𝔟 (patchedOperatorComplex x K) (patchedOperatorComplex x K') := by
  have co : ∀ {R : Type} [CommRing R] (f : (∀ i, A i) →+* R) m, (∏ j, (1 - Polynomial.C (f (y j)) * Polynomial.X)).coeff m =
      f ((∏ j, (1 - Polynomial.C (y j) * Polynomial.X)).coeff m) := fun f m => by rw [← Polynomial.coeff_map, Polynomial.map_prod]; simp
  have co' := fun i => co (Pi.evalRingHom A i)
  simp only [Pi.evalRingHom_apply] at co'
  have di : ∏ a ∈ (Finset.univ : Finset (Fin N)).offDiag, (x (y a.1) - x (y a.2)) =
      x fun i => ∏ a ∈ (Finset.univ : Finset (Fin N)).offDiag, (y a.1 i - y a.2 i) := by
    simp only [← map_sub, ← map_prod, Finset.prod_fn, Pi.sub_apply]
  simp only [Raised, co, co', di, ← map_pow] at H ⊢
  obtain ⟨L, ko, H⟩ := h.koszul H
  obtain ⟨α, H⟩ := skolem.1 H
  obtain ⟨β, H⟩ := skolem.1 H
  simp only [eventually_and] at H
  obtain ⟨c, i, c', n, n'⟩ := H
  replace n := h.null (le.sup_natCast p) n
  replace n' := h.null (le.sup_natCast p) n'
  rw [patchedGradedMap_sub, patchedGradedMap_comp, patchedGradedMap_smul, patchedGradedMap_mat, patchedMap_id] at n n'
  exact ⟨_, ko, patchedGradedMap x α, patchedGradedMap x β, h.isChainMapMod_patched le c, fun b m => h.inter le ((i.and m).mono fun _ k => k.1 b k.2), h.isChainMapMod_patched (le.sup_natCast p) c', n, n'⟩

end ArtinAllFields.Pat
