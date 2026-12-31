import Gln.ArtinConjecture.AllFields.SphereSpectrum.SphericalMaps.SphericalCochains
import Gln.ArtinConjecture.AllFields.SphereSpectrum.SphericalMaps.ProductDefs
import Gln.ArtinConjecture.AllFields.SphereSpectrum.SphericalMaps.TensorProduct
import Gln.ArtinConjecture.AllFields.Chains.ListFormulas
noncomputable section
set_option backward.isDefEq.respectTransparency false
open CategoryTheory Function
open scoped TensorProduct
namespace ArtinAllFields.SphereSpectrum
open Ch
variable {p : ℕ} {I J K : Type} [SmallCategory I] [SmallCategory J] [SmallCategory K]
  [Fact p.Prime] {V V₁ V₂ M : Type} [AddCommGroup M]
  {A : J → Type} [∀ j, AddCommGroup (A j)] [∀ j, Mean p (A j)] [∀ j, Module (ZMod p) (A j)]
  {A₁ : J → Type} [∀ j, AddCommGroup (A₁ j)] [∀ j, Mean p (A₁ j)] [∀ j, Module (ZMod p) (A₁ j)]
  {A₂ : J → Type} [∀ j, AddCommGroup (A₂ j)] [∀ j, Mean p (A₂ j)] [∀ j, Module (ZMod p) (A₂ j)]
  {C : K → Type} [∀ j, AddCommGroup (C j)] [∀ j, Mean p (C j)] [∀ j, Module (ZMod p) (C j)]
open ArtinSoluble.Z.K hiding ExactAt cob
open Shuffle (map_eilenbergZilber₂ eilenbergZilber_congr₂ eilenbergZilber_add₂ eilenbergZilber_zero)

theorem MeanDiagram.sph_mul [StableData p] [Stable p] (X : MeanDiagram p A₁) (Y : MeanDiagram p A₂) (Z : MeanDiagram p C) (u : J ⥤ K) (ν : ∀ j, A₁ j →ₗ[ZMod p] A₂ j →ₗ[ZMod p] C (u.obj j))
    (nat : ∀ {i j} (φ : i ⟶ j) a b, Z.map (u.map φ) (ν i a b) = ν j (X.map φ a) (Y.map φ b)) (me : ∀ j, IsMean₂ p fun a b => ν j a b) :
    Sph u (tens (X.tensorTens Y) X.lift Y.lift) Z.lift 0 fun j => TensorProduct.lift (ν j) := by
  rw [MeanDiagram.tensor_lift]
  exact (X.tensor Y).sph Z u _ (by simp) (fun φ x => by induction x <;> simp_all) fun j => .of_tmul _ (me j)

theorem MeanDiagram.exists_sph_mul [StableData p] [Stable p] {X : MeanDiagram p A₁} {Y : MeanDiagram p A₂} (Z : MeanDiagram p C) (u : J ⥤ K) {P Q R : Cx p J} (β : P.Tens Q R) {a b}
    {f : ∀ j, P.M j → A₁ j} {g : ∀ j, Q.M j → A₂ j} (hf : Sph (𝟭 J) a X.lift 0 f) (hg : Sph (𝟭 J) b Y.lift 0 g)
    (ν : ∀ j, A₁ j →ₗ[ZMod p] A₂ j →ₗ[ZMod p] C (u.obj j))
    (nat : ∀ {i j} (φ : i ⟶ j) a b, Z.map (u.map φ) (ν i a b) = ν j (X.map φ a) (Y.map φ b)) (me : ∀ j, IsMean₂ p fun a b => ν j a b) :
    ∃ h : ∀ j, R.M j → C (u.obj j), Sph u (tens β a b) Z.lift 0 h ∧ ∀ j x y, h j (β.mul j x y) = ν j (f j x) (g j y) :=
  let ⟨_, s, e⟩ := β.exists_sph (X.tensorTens Y) hf hg
  ⟨_, (X.sph_mul Y Z u ν nat me).pre s, fun j x y => congrArg (TensorProduct.lift (ν j)) (e j x y)⟩

theorem MeanPair.exists_bilin {N P : Type} [AddCommGroup N] [AddCommGroup P] [Module (ZMod p) M] [Module (ZMod p) N] [Module (ZMod p) P] [Mean p M]
    [Mean p N] [Mean p P] {S₁ Z₁ : AddSubgroup M} {S₂ Z₂ : AddSubgroup N} {S Z : AddSubgroup P} (h₁ : MeanPair p (S₁ : Set M) Z₁)
    (h₂ : MeanPair p (S₂ : Set N) Z₂) (h : MeanPair p (S : Set P) Z) (μ : M →ₗ[ZMod p] N →ₗ[ZMod p] P) (me : IsMean₂ p fun a b => μ a b)
    (k : ∀ a ∈ S₁, ∀ b ∈ S₂, μ a b ∈ S ∧ (a ∈ Z₁ ∨ b ∈ Z₂ → μ a b ∈ Z)) :
    ∃ ν : h₁.Q →ₗ[ZMod p] h₂.Q →ₗ[ZMod p] h.Q, (IsMean₂ p fun a b => ν a b) ∧ ∀ a ∈ S₁, ∀ b ∈ S₂, ν (h₁.germ a) (h₂.germ b) = h.germ (μ a b) := by
  have z {a b} (m n z) := (h.germ_eq_zero (k a m b n).1).2 ((k a m b n).2 z)
  have e (a) (m : a ∈ S₁) (b) (n : b ∈ S₂) : h.germ (μ (h₁.rep (h₁.germ a)) (h₂.rep (h₂.germ b))) = h.germ (μ a b) := by
    have x := z (sub_mem (h₁.rep_mem _) m) (h₂.rep_mem (h₂.germ b)) (.inl ((h₁.germ_eq (h₁.rep_mem _) m).1 (h₁.germ_rep _)))
    have y := z m (sub_mem (h₂.rep_mem _) n) (.inr ((h₂.germ_eq (h₂.rep_mem _) n).1 (h₂.germ_rep _)))
    simp only [map_sub, LinearMap.sub_apply, sub_eq_zero] at x y
    exact x.trans y
  refine ⟨(μ.compl₁₂ h₁.rep h₂.rep).compr₂ h.germ, fun v w => ?_, e⟩
  obtain ⟨v, m, rfl⟩ := h₁.surj_fun v
  obtain ⟨w, n, rfl⟩ := h₂.surj_fun w
  simp only [LinearMap.compr₂_apply, LinearMap.compl₁₂_apply, ← h₁.germ_mean m, ← h₂.germ_mean n, e _ (h₁.1.1 v m) _ (h₂.1.1 w n), e _ (m _) _ (n _), me v w]
  exact h.germ_mean fun i => (k _ (m i) _ (n i)).1

namespace Fam
variable {F : Fam p V A} {F₁ : Fam p V₁ A₁} {F₂ : Fam p V₂ A₂} {μ : ∀ j, A₁ j →ₗ[ZMod p] A₂ j →ₗ[ZMod p] A j} {Y Z : Cx p J} {j : J}

theorem exists_desc [Module (ZMod p) M] (η : ∀ s : List V, s ≠ [] → A j → M) (add : ∀ s n, ∀ a ∈ F.sub j s, ∀ b ∈ F.sub j s, η s n (a + b) = η s n a + η s n b)
    (null : ∀ s n, ∀ a ∈ F.sub j s, a ∈ F.null j s → η s n a = 0) : ∃ f : F.FamilyChains j →ₗ[ZMod p] M, ∀ s n, ∀ a ∈ F.sub j s, f (F.of j s a) = η s n a := by
  classical
  have h : F.IsCo j fun s a => if n : s = [] then 0 else η s n a := ⟨by simp, fun s n => by simpa [n] using add s n, fun s n => by simpa [n] using null s n⟩
  exact ⟨_, fun s n a m => (h.desc_of m).trans (dif_neg n)⟩

theorem ext₂ (β : F₁.cx.Tens F₂.cx Z) (f g : Z.M j → M) (hf : ∀ x y, f (x + y) = f x + f y) (hg : ∀ x y, g (x + y) = g x + g y)
    (h : ∀ s t, s ≠ [] → t ≠ [] → ∀ a ∈ F₁.sub j s, ∀ b ∈ F₂.sub j t, f (β.mul j (F₁.of j s a) (F₂.of j t b)) = g (β.mul j (F₁.of j s a) (F₂.of j t b))) :
    ∀ z, f z = g z := β.ext' f g hf hg fun x y =>
  ext (fun x => f (β.mul j x y)) (fun x => g (β.mul j x y)) (by simp [hf]) (by simp [hg]) (fun s n a m =>
    ext (fun y => f (β.mul j _ y)) (fun y => g (β.mul j _ y)) (by simp [hf]) (by simp [hg]) (fun t k => h s t n k a m) y) x

namespace Pairing
variable {π : V₁ × V₂ → V} (h : F.Pairing F₁ F₂ π μ) {s : List V₁} {t : List V₂} {a : A₁ j} {b : A₂ j}
include h

theorem mem {r : List (V₁ × V₂)} (n : r ≠ []) (le : ∀ x ∈ r, x.1 ∈ s ∧ x.2 ∈ t) (ha : a ∈ F₁.sub j s) (hb : b ∈ F₂.sub j t) :
    μ j a b ∈ F.sub j (r.map π) ∧ (a ∈ F₁.null j s ∨ b ∈ F₂.null j t → μ j a b ∈ F.null j (r.map π)) :=
  have l : r.map Prod.fst ⊆ s := List.forall_mem_map.2 fun x m => (le x m).1
  have k : r.map Prod.snd ⊆ t := List.forall_mem_map.2 fun x m => (le x m).2
  have ha := F₁.sub_anti j (by simpa) l ha
  have hb := F₂.sub_anti j (by simpa) k hb
  ⟨h.sub j r n a ha b hb, fun z => h.null j r n a ha b hb (z.imp (F₁.null_anti j (by simpa) l ·) (F₂.null_anti j (by simpa) k ·))⟩

omit h in
theorem ez_congr_on_pairs {c c' : List (V₁ × V₂) → M} (k : ∀ r, r ≠ [] → (∀ x ∈ r, x.1 ∈ s ∧ x.2 ∈ t) → c r = c' r) : ez c s t = ez c' s t :=
  eilenbergZilber_congr₂ fun r n _ a b => k r n fun _ m => ⟨(a _).1 (List.mem_map_of_mem m), (b _).1 (List.mem_map_of_mem m)⟩

theorem apply_eilenbergZilber (ha : a ∈ F₁.sub j s) (hb : b ∈ F₂.sub j t) {T : Type} [FunLike T (F.FamilyChains j) M] [AddMonoidHomClass T (F.FamilyChains j) M] (f : T) (c : List V → M)
    (k : ∀ r, μ j a b ∈ F.sub j r → f (F.of j r (μ j a b)) = c r) : f (ez (fun r => F.of j (r.map π) (μ j a b)) s t) = ez (fun r => c (r.map π)) s t :=
  (map_eilenbergZilber₂ f _ s t).trans (ez_congr_on_pairs fun _ n le => k _ (h.mem n le ha hb).1)

theorem exists_bilin (j) : ∃ m : F₁.FamilyChains j →ₗ[ZMod p] F₂.FamilyChains j →ₗ[ZMod p] F.FamilyChains j,
    ∀ {s t a b}, a ∈ F₁.sub j s → b ∈ F₂.sub j t → m (F₁.of j s a) (F₂.of j t b) = ez (fun r => F.of j (r.map π) (μ j a b)) s t := by
  have co {s a} (m : a ∈ F₁.sub j s) : F₂.IsCo j fun t b => ez (fun r => F.of j (r.map π) (μ j a b)) s t :=
    ⟨by simp, fun t _ b hb c hc => (ez_congr_on_pairs fun r n le => by rw [map_add, of_add (h.mem n le m hb).1 (h.mem n le m hc).1]).trans eilenbergZilber_add₂,
      fun t _ b hb z => (ez_congr_on_pairs fun r n le => of_null ((h.mem n le m hb).2 (.inr z))).trans eilenbergZilber_zero⟩
  obtain ⟨m, e⟩ := F₁.exists_desc (fun s _ a => (F₂.sys j).desc fun t b => ez (fun r => F.of j (r.map π) (μ j a b)) s t)
    (fun s _ a ha c hc => Sys.hom_ext fun t _ b m => by
      rw [LinearMap.add_apply, (co ha).desc_of m, (co hc).desc_of m, (co (add_mem ha hc)).desc_of m, ← eilenbergZilber_add₂]
      exact ez_congr_on_pairs fun r n le => by rw [LinearMap.map_add₂, of_add (h.mem n le ha m).1 (h.mem n le hc m).1])
    fun s _ a ha z => Sys.hom_ext fun t _ b m => ((co ha).desc_of m).trans ((ez_congr_on_pairs fun r n le => of_null ((h.mem n le ha m).2 (.inl z))).trans eilenbergZilber_zero)
  refine ⟨m, fun {s t a b} ha hb => ?_⟩
  by_cases n : s = []
  · simp [n]
  · rw [e s n a ha, (co ha).desc_of hb]

theorem exists_map (β : F₁.cx.Tens F₂.cx Z) : ∃ f : ∀ j, Z.M j → F.FamilyChains j, IsMap (𝟭 J) Z F.cx 0 f ∧
    ∀ j s t, ∀ a ∈ F₁.sub j s, ∀ b ∈ F₂.sub j t, f j (β.mul j (F₁.of j s a) (F₂.of j t b)) = ez (fun r => F.of j (r.map π) (μ j a b)) s t := by
  choose m e using h.exists_bilin
  refine (β.exists_map (u := 𝟭 J) (Z' := F.cx) (e := 0) m (fun j k l x hx y hy => ?_) (fun j k x hx => ?_) fun {i j} φ x => ?_).imp fun f k =>
    ⟨k.1, fun j s t a ha b hb => (k.2 _ _ _).trans (e j ha hb)⟩
  · refine Sys.mem_of_deg ((m j).flip y) (fun s a ha ls => Sys.mem_of_deg (m j _) (fun t b hb lt => ?_) hy) hx
    rw [e j ha hb]
    exact Shuffle.ez_mem_of_forall_mem fun r _ _ _ _ => Sys.of_mem (by rw [List.length_map]; omega)
  · change ∀ y : F₂.FamilyChains j, d (m j x y) = m j (d x) y + k.negOnePow • m j x (d y)
    induction hx using AddSubgroup.closure_induction with
    | zero => simp
    | add _ _ _ _ a b => intro y; simp only [map_add, LinearMap.add_apply, a, b, smul_add]; abel
    | neg _ _ a => intro y; simp only [map_neg, LinearMap.neg_apply, a, smul_neg, neg_add]
    | mem x hx =>
      obtain ⟨s, a, ha, ls, rfl⟩ := hx
      refine ext _ _ (by simp) (fun _ _ => by simp only [map_add, smul_add]; abel) fun t _ b hb => ?_
      rw [e j ha hb, h.apply_eilenbergZilber ha hb d _ fun _ => d_of, d_of hb, d_of (F := F₁) ha]
      simp only [cob_map]
      rw [eilenbergZilber_coboundary₃ (by simp), ← Int.coe_negOnePow_natCast, ls, Int.negOnePow_succ, ← Units.smul_def, Units.neg_smul, sub_neg_eq_add, ← (m j).flip_apply,
        map_cob, map_cob]
      exact congrArg₂ (· + k.negOnePow • ·) (cob_congr' (F := F₁) ha (by simp) fun _ _ _ ha => (e j ha hb).symm)
        (cob_congr' hb (by simp) fun _ _ _ hb => (e j ha hb).symm)
  · change ∀ y : F₂.FamilyChains i, m j (F₁.push φ x) (F₂.push φ y) = F.push φ (m i x y)
    refine ind (by simp) (fun s n a ha => ext _ _ (by simp) (by simp) fun t k b hb => ?_) (by simp +contextual) x
    rw [push_of φ ha, push_of φ hb, e j (F₁.sub_act φ s n a ha) (F₂.sub_act φ t k b hb), e i ha hb, h.apply_eilenbergZilber ha hb _ _ fun _ => push_of φ, eilenbergZilber_list_map]
    simp only [List.map_map, comp_def, Prod.map, h.act, h.nat]

omit h in
theorem prod_ne (n : s ≠ []) (k : t ≠ []) : s ×ˢ t ≠ [] := by simpa [← List.length_pos_iff, List.length_product] using And.intro n k

abbrev el : (F₂.comap F₁.pr).El ⥤ F.El where
  obj x := ⟨x.j.j, (x.j.l ×ˢ x.l).map π, by simpa using prod_ne x.j.ne x.ne⟩
  map φ := ⟨φ.1.1, List.forall_mem_map.2 fun ⟨a, b⟩ m => by
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 (φ.1.2 (List.mem_product.1 m).1)
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 (φ.2 (List.mem_product.1 m).2)
    exact List.mem_map.2 ⟨_, List.mem_map_of_mem (List.mem_product.2 ⟨ha, hb⟩), (h.act _ _ _).symm⟩⟩
  map_id _ := rfl
  map_comp _ _ := rfl

theorem star : (F.star.comap h.el).Pairing (F₁.star.comap (F₂.comap F₁.pr).pr) (F₂.comap F₁.pr).star π fun x => μ x.j.j := by
  have le (s : List V₁) (t : List V₂) (r) : ∀ x ∈ s ×ˢ t ++ r, x.1 ∈ s ++ r.map Prod.fst ∧ x.2 ∈ t ++ r.map Prod.snd := by
    rintro ⟨a, b⟩; simp only [List.mem_append, List.mem_product, List.mem_map]; grind
  refine ⟨fun φ => h.act φ.1.1, fun φ => h.nat φ.1.1, fun _ => h.mean _, fun x r n a ha b hb => ?_, fun x r n a ha b hb z => ?_⟩
  · simpa using (h.mem (by simp [n]) (le x.j.l x.l r) ha hb).1
  · simpa using (h.mem (by simp [n]) (le x.j.l x.l r) ha hb).2 z

end Pairing

variable [StableData p] [Stable p]

section
variable (F) {v : J ⥤ K} {T : Cx p K} {t : Lift T} {b : Lift Y} {Z' : Cx p F.El} {e : ℤ} {g : ∀ j, Z.M j → T.M (v.obj j)} {g' : ∀ x, Z'.M x → T.M (v.obj x.j)}

theorem sph_of_star_left (β : F.cx.Tens Y Z) (β' : F.star.cx.Tens (Y.comap F.pr) Z') (m : IsMap v Z T e g)
    (s : Sph (F.pr ⋙ v) (tens β' F.starLift (b.comap F.pr)) t e g') (k : ∀ x a y, g' x (β'.mul x a y) = g _ (β.mul _ (F.inc x a) y)) :
    Sph v (tens β F.lift b) t e g := by
  obtain ⟨h, sh, eh⟩ := β'.exists_sph β F.inc_sph (b.sph_comap _)
  exact (F.isKan_inc.tensor F.isCofib β' β sh.isMap eh).sph sh m (s.congr fun x =>
    β'.ext' (g' x) _ (s.isMap.add x) (fun _ _ => by rw [sh.isMap.add, m.add]) fun _ _ => by rw [k, eh])

theorem sph_of_star_right (β : Y.Tens F.cx Z) (β' : (Y.comap F.pr).Tens F.star.cx Z') (m : IsMap v Z T e g)
    (s : Sph (F.pr ⋙ v) (tens β' (b.comap F.pr) F.starLift) t e g') (k : ∀ x y a, g' x (β'.mul x y a) = g _ (β.mul _ y (F.inc x a))) :
    Sph v (tens β b F.lift) t e g := by
  rw [← Cx.Tens.tens_swap] at s ⊢
  have add : ∀ x a b, g' x (a + b) = g' x a + g' x b := s.isMap.add
  refine F.sph_of_star_left _ _ m s fun x => (F.star.cx.isDG x).induct (fun i a ha => (Y.isDG _).induct (fun n y hy => ?_)
    (by simp +contextual [add, m.add])) (by simp +contextual [add, m.add])
  rw [β'.swap_mul hy ha, β.swap_mul hy (F.inc_isMap.deg x ha), zmod_units_smul p, zmod_units_smul p, m.map_smul, add_zero, ← k]
  exact s.isMap.map_smul _ _ _
end

theorem sph_of_star₂ {v : J ⥤ K} {T : Cx p K} {t : Lift T} {Z' : Cx p (F₂.comap F₁.pr).El} {e g} {g' : ∀ x, Z'.M x → T.M (v.obj x.j.j)}
    (β : F₁.cx.Tens F₂.cx Z) (β' : (F₁.star.comap (F₂.comap F₁.pr).pr).cx.Tens (F₂.comap F₁.pr).star.cx Z') (m : IsMap v Z T e g)
    (s : Sph ((F₂.comap F₁.pr).pr ⋙ F₁.pr ⋙ v) (tens β' (F₁.starLift.comap (F₂.comap F₁.pr).pr) (F₂.comap F₁.pr).starLift) t e g')
    (k : ∀ (x : (F₂.comap F₁.pr).El) s t, s ≠ [] → t ≠ [] → ∀ a ∈ F₁.star.sub x.j s, ∀ b ∈ (F₂.comap F₁.pr).star.sub x t,
      g' x (β'.mul x ((F₁.star.comap (F₂.comap F₁.pr).pr).of x s a) ((F₂.comap F₁.pr).star.of x t b)) =
        g x.j.j (β.mul x.j.j (F₁.of x.j.j s a) (F₂.of x.j.j t b))) : Sph v (tens β F₁.lift F₂.lift) t e g := by
  obtain ⟨W, ⟨γ⟩⟩ : ∃ W, Nonempty (F₁.star.cx.Tens (F₂.cx.comap F₁.pr) W) := ⟨_, ⟨Cx.tensorTens _ _⟩⟩
  obtain ⟨h, mh, eh⟩ := γ.exists_tensor β F₁.inc_isMap (.comap _ _)
  refine F₁.sph_of_star_left (g' := fun x z => g _ (h x z)) β γ m ?_ fun _ _ _ => by rw [eh]
  rw [F₂.comap_lift]
  obtain ⟨l, ml, el⟩ := β'.exists_tensor γ (.comap F₁.star.cx _) (F₂.comap F₁.pr).inc_isMap
  refine (F₂.comap F₁.pr).sph_of_star_right γ β' (mh.comp m) s fun x y z => Eq.trans ?_ (congrArg (fun z => g _ (h _ z)) (el x y z))
  refine ext₂ β' (g' x) (fun z => g _ (h _ (l x z))) (s.isMap.add x) (by simp [ml.add, mh.add, m.add]) (fun s t ns nt a ha b hb => ?_) _
  rw [el, eh]
  exact (k x s t ns nt a ha b hb).trans (congrArg₂ (fun y z => g _ (β.mul _ y z)) (F₁.inc_of ha) ((F₂.comap F₁.pr).inc_of hb)).symm

theorem eilenbergZilber_vertex (c : M) (s : List V₁) (t : List V₂) : ez (fun r => if r.length = 1 then c else 0) s t = if s.length = 1 ∧ t.length = 1 then c else 0 := by
  obtain _ | ⟨x, s⟩ := s; · simp
  obtain _ | ⟨y, t⟩ := t; · simp
  split_ifs with h
  · obtain ⟨rfl, rfl⟩ : s = [] ∧ t = [] := by simpa using h
    simp [Shuffle.eilenbergZilber_cons_cons₂]
  · exact (eilenbergZilber_congr₂ fun r _ l _ _ => if_neg (by simp only [List.length_cons] at *; omega)).trans eilenbergZilber_zero

theorem Pairing.exists_sph {π} (h : F.Pairing F₁ F₂ π μ) (β : F₁.cx.Tens F₂.cx Z) : ∃ f : ∀ j, Z.M j → F.FamilyChains j, Sph (𝟭 J) (tens β F₁.lift F₂.lift) F.lift 0 f ∧
    ∀ j s t, ∀ a ∈ F₁.sub j s, ∀ b ∈ F₂.sub j t, f j (β.mul j (F₁.of j s a) (F₂.of j t b)) = ez (fun r => F.of j (r.map π) (μ j a b)) s t := by
  obtain ⟨f, mf, ef⟩ := h.exists_map β
  obtain ⟨W, ⟨γ⟩⟩ : ∃ W, Nonempty ((F₁.star.comap (F₂.comap F₁.pr).pr).cx.Tens (F₂.comap F₁.pr).star.cx W) := ⟨_, ⟨Cx.tensorTens _ _⟩⟩
  obtain ⟨g, mg, eg⟩ := h.star.exists_map γ
  suffices s : Sph h.el (tens γ (F₁.starLift.comap (F₂.comap F₁.pr).pr) (F₂.comap F₁.pr).starLift) F.starLift 0 g from
    ⟨f, sph_of_star₂ β γ mf (s.comp F.inc_sph) fun x s t ns nt a ha b hb => ((congrArg (F.inc _) (eg x s t a ha b hb)).trans
      (h.star.apply_eilenbergZilber (T := _ →ₗ[ZMod p] _) ha hb (F.inc (h.el.obj x)) _ fun _ => F.inc_of)).trans
      (ef _ s t a (F₁.star_right ns ha) b (star_right _ nt hb)).symm, ef⟩
  have S (x : (F₂.comap F₁.pr).El) (a) (ha : a ∈ F₁.sub x.j.j x.j.l) (b) (hb : b ∈ F₂.sub x.j.j x.l) :=
    h.mem (prod_ne x.j.ne x.ne) (fun _ => List.mem_product.1) ha hb
  choose ν me eν using fun x : (F₂.comap F₁.pr).El => (F₁.at x.j).exists_bilin ((F₂.comap F₁.pr).at x) (F.at (h.el.obj x)) (μ _) (h.mean _) (S x)
  have s₁ := F₁.aug_sph.comap (F₂.comap F₁.pr).pr
  rw [MeanDiagram.comap_lift] at s₁
  obtain ⟨k, sk, ek⟩ := MeanDiagram.exists_sph_mul F.stalks h.el γ s₁ (F₂.comap F₁.pr).aug_sph ν (fun {x y} φ a b => by
    obtain ⟨a, ha, rfl⟩ := (F₁.at x.j).surj a
    obtain ⟨b, hb, rfl⟩ := ((F₂.comap F₁.pr).at x).surj b
    change _ = ν y (F₁.stalks.map φ.1 _) _
    rw [eν x a ha b hb, F.stalks_map (h.el.map φ) (S x a ha b hb).1, F₁.stalks_map _ ha, stalks_map _ φ hb, eν y _ (F₁.map_mem_sub_of_hom φ.1 ha) _ (map_mem_sub_of_hom _ φ hb), h.nat]
    rfl) me
  have mg' := (isMap_comap (Y := F.star.cx) (u := h.el)).1 mg
  refine F.aug_sph.cancel_target (n := 0) F.augmentation_quasiIso₂ mg' (sk.congr fun x =>
    ext₂ γ (k x) _ (sk.isMap.add x) ((mg'.comp F.aug_isMap rfl).add x) fun s t _ _ a ha b hb => ?_)
  rw [ek, eg x s t a ha b hb]
  refine (congrArg₂ (fun y z => ν x y z) (F₁.aug_of ha) (aug_of _ hb)).trans
    (Eq.trans ?_ (h.star.apply_eilenbergZilber (T := _ →ₗ[ZMod p] _) ha hb (F.aug (h.el.obj x)) _ fun _ => F.aug_of).symm)
  simp only [List.length_map, eilenbergZilber_vertex]
  by_cases l : s.length = 1 <;> by_cases k : t.length = 1 <;> simp [l, k]
  exact eν x a (F₁.star_left ha) b (star_left _ hb)

theorem IsMul.exists_sph {X : MeanDiagram p A₂} {π} (h : F.IsMul F₁ X π μ) (β : F₁.cx.Tens X.cx Z) : ∃ f : ∀ j, Z.M j → F.FamilyChains j,
    Sph (𝟭 J) (tens β F₁.lift X.lift) F.lift 0 f ∧ ∀ j s, ∀ a ∈ F₁.sub j s, ∀ b : A₂ j, f j (β.mul j (F₁.of j s a) b) = F.of j (s.map π) (μ j a b) := by
  have k : F.Pairing F₁ (bar (.triv J Unit) X) (π ∘ Prod.fst) μ := ⟨fun φ x _ => h.act φ x, h.nat, h.mean,
    fun j r n a m b _ => by simpa using h.sub j _ (by simpa) a m b,
    fun j r n a m b _ z => z.elim (by simpa using h.null j _ (by simpa) a m b) (by simp +contextual)⟩
  have s : Sph (𝟭 J) X.lift (bar (.triv J Unit) X).lift 0 fun j => (bar (.triv J Unit) X).of j [()] :=
    (bar_sph _ X).cancel_target (n := 0) (bar_quasiIso _ X) (Dg.isMap_from _ (fun _ _ _ => of_add trivial trivial)
      (fun φ _ => (push_of (s := [()]) (F := bar _ X) φ trivial).symm) (fun _ _ => Sys.of_mem rfl) fun _ _ => (d_of (F := bar _ X) trivial).trans (by simp [cob_cons]))
      ((sph_id _).congr fun j a => ((bar_isCocycle _ X).ev_of (s := [()]) trivial).symm)
  obtain ⟨f, sf, ef⟩ := k.exists_sph (Cx.tensorTens _ _)
  obtain ⟨g, sg, eg⟩ := β.exists_sph (Cx.tensorTens _ _) (sph_id F₁.lift) s
  refine ⟨_, sf.pre sg, fun j s a m b => ((congrArg (f j) (eg j _ b)).trans (ef j s [()] a m b trivial)).trans ?_⟩
  have e (s) : ∀ x (c : List (V₁ × Unit) → F.FamilyChains j), ez c (x :: s) [()] = c ((x :: s).map (·, ())) := by
    induction s <;> intro x c <;> rw [Shuffle.eilenbergZilber_cons_cons₂] <;> simp_all only [Shuffle.e0_nil, Shuffle.e0_cons, Shuffle.eilenbergZilber_nil_left₃, Shuffle.eilenbergZilber_nil_right₃, one_smul, zero_smul, smul_zero, add_zero, zero_add, List.map]
  cases s <;> simp [e, comp_def]

end Fam
end ArtinAllFields.SphereSpectrum
