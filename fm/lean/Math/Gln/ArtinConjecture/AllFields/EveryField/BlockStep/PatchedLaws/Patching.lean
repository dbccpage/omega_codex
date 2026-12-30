import Gln.ArtinConjecture.AllFields.EveryField.BlockStep.LawsTransfer
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.Patching
import Gln.ArtinConjecture.AllFieldsProofs.BlockStep.LimitLaws.ZeroOperators
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.BlockStep₂.PatchedLaws
open CategoryTheory Sh
variable {A ι σ : Type} [CommRing A] {r : ℕ}

variable (A) in
structure Fn (𝒞 : Type 1) [Category.{0} 𝒞] where
  (E B W X : 𝒞 ⥤ CyclicPatchedModules.Cx A)
  incl : B ⟶ W
  proj : W ⟶ X

section
variable {𝒞 : Type 1} [Category.{0} 𝒞] (Y : Fn A 𝒞)

abbrev Fn.obj (V : 𝒞) : BoundarySequence A := ⟨Y.E.obj V, Y.B.obj V, Y.W.obj V, Y.X.obj V, Y.incl.app V, Y.proj.app V⟩

def Fn.Laws (𝔅 : 𝒞 → Prop) (p : ℕ) (𝔟 : Ideal A) (g : ℤ) (t : Fin r → A) (Z : Y.E ⟶ Y.E) (dZ : Fin (r + 1) → (Y.E ⟶ Y.E)) (e : ι → (Y.E ⟶ Y.E)) (w : ι → (Y.W ⟶ Y.W))
    (own polar : Set ι) (b : ℤ → ℕ) : Prop := ∃ φ : ∀ V, Finset (Fin r) → CyclicPatchedModules.Mat (Y.obj V).B (Y.obj V).E, (∀ V, IsKos g t (φ V)) ∧
  (∀ V V' (f : V ⟶ V') J i j y, φ V' J i j (((Y.B.map f).f i).hom y) = ((Y.E.map f).f j).hom (φ V J i j y)) ∧
  ∀ V, 𝔅 V → ∃ (Φ : Maps r (Y.obj V)) (op : ι → _), Φ.Laws p 𝔟 g (Z.app V) (fun a => (dZ a).app V) op own polar b (φ V) ∧ ∀ ν, (op ν).E = (e ν).app V ∧ (op ν).W = (w ν).app V

theorem Fn.Laws.out {E B W X : 𝒞 ⥤ CyclicPatchedModules.Cx A} {m : B ⟶ W} {q : W ⟶ X} {𝔅 p 𝔟 g t} {Z Z' D D' : E ⟶ E} {dZ : _ → (E ⟶ E)} {e e' : ι → (E ⟶ E)} {w w' : ι → (W ⟶ W)} {own polar b}
    (h : (⟨E, B, W, X, m, q⟩ : Fn A 𝒞).Laws 𝔅 p 𝔟 g t Z dZ e w own polar b) {P : Prop} (hP : P) (a : Fin r) (hZ : Z = Z') (hD : dZ 0 = D) (hD' : dZ a.succ = D')
    (he : ∀ ν, e ν = e' ν) (hw : ∀ ν, w ν = w' ν) :
    letI Y V : BoundarySequence A := ⟨E.obj V, _, _, _, m.app V, q.app V⟩
    ∃ φ : ∀ V, Finset (Fin r) → CyclicPatchedModules.Mat (Y V).B (Y V).E, P ∧ (∀ V, IsKos g t (φ V)) ∧
      (∀ V V' (f : V ⟶ V') J i j y, φ V' J i j (((B.map f).f i).hom y) = ((E.map f).f j).hom (φ V J i j y)) ∧
      ∀ V, 𝔅 V → ∃ (Φ : Maps r (Y V)) (dZ b : _) (op : ι → _), Φ.Laws p 𝔟 g (Z'.app V) dZ op own polar b (φ V) ∧ dZ 0 = D.app V ∧ dZ a.succ = D'.app V ∧
        ∀ ν, (op ν).E = (e' ν).app V ∧ (op ν).W = (w' ν).app V := by
  subst hZ hD hD'
  obtain rfl := funext he
  obtain rfl := funext hw
  obtain ⟨φ, k, n, h⟩ := h
  exact ⟨φ, hP, k, n, fun V m => let ⟨Φ, op, l, e⟩ := h V m; ⟨Φ, _, b, op, l, rfl, rfl, e⟩⟩
end

variable {R : ℕ → Type} [∀ j, CommRing (R j)] (x : StageRingProduct R →+* A) {𝒞 : StageIndex₂ → Type 1} [∀ i, Category.{0} (𝒞 i)] {E B W X : ∀ i : StageIndex₂, 𝒞 i ⥤ CyclicPatchedModules.Cx (R i.1)}

abbrev pat (f : ∀ i, E i ⟶ B i) : Functor.pi E ⋙ patchingFunctor x ⟶ Functor.pi B ⋙ patchingFunctor x := Functor.whiskerRight (NatTrans.pi f) _

variable {x} (ae : FactorsThroughGerm x)
include ae

theorem patchedMap_congr {f g : ∀ i, E i ⟶ B i} (h : ∀ᶠ i : StageIndex₂ in StageUltrafilter₃, f i = g i) : pat x f = pat x g :=
  NatTrans.ext (funext fun V => ae.map_congr (h.mono fun i e => NatTrans.congr_app e (V i)))

set_option maxHeartbeats 800000 in
theorem laws_patched [Finite σ] [Nonempty σ] (m : ∀ i, B i ⟶ W i) (q : ∀ i, W i ⟶ X i) (𝔅 : ∀ i, 𝒞 i → Prop) (p) (𝔟 : Ideal A) (g) (c : ∀ i : StageIndex₂, σ → R i.1) (t : Fin r → σ) (t' : Fin r → A)
    (Z : ∀ i, E i ⟶ E i) (dZ : Fin (r + 1) → ∀ i, E i ⟶ E i) {κ : StageIndex₂ → Type} (e : ∀ i, κ i → (E i ⟶ E i)) (w : ∀ i, κ i → (W i ⟶ W i)) (own polar : ∀ i, Set (κ i))
    (own' polar' : Set ι) (b) (l : ι → ∀ i, κ i) (sp : ∀ i V, 𝔅 i V → CyclicPatchedModules.IsSplit ((m i).app V) ((q i).app V)) (hc : ∀ a, x (c · a) ∈ 𝔟) (ht : ∀ a, x (c · (t a)) = t' a)
    (hl : ∀ ν, ∀ᶠ i : StageIndex₂ in StageUltrafilter₃, (ν ∈ own' → l ν i ∈ own i) ∧ (ν ∈ polar' → l ν i ∈ polar i))
    (h : ∀ᶠ i : StageIndex₂ in StageUltrafilter₃, Fn.Laws ⟨E i, _, _, _, m i, q i⟩ (𝔅 i) p (.span (.range (c i))) g (fun a => c i (t a)) (Z i) (dZ · i) (e i) (w i) (own i) (polar i) b) :
    Fn.Laws ⟨Functor.pi E ⋙ patchingFunctor x, _, _, _, pat x m, pat x q⟩ (fun V => ∀ i, 𝔅 i (V i)) p 𝔟 g t' (pat x Z) (fun a => pat x (dZ a)) (fun ν => pat x fun i => e i (l ν i))
      (fun ν => pat x fun i => w i (l ν i)) own' polar' b := by
  obtain rfl := funext ht
  obtain ⟨G, hG, h⟩ := h.exists_mem
  have pick {α : Type 1} {P Q T : α → Prop} {G : Prop} (h : G → ∃ a, P a ∧ Q a ∧ T a) (a) (p : P a) (q : Q a) : ∃ a, P a ∧ Q a ∧ (G → T a) := by
    by_cases g : G
    exacts [(h g).imp fun _ h => ⟨h.1, h.2.1, fun _ => h.2.2⟩, ⟨a, p, q, g.elim⟩]
  choose φ kos nat h using fun i => pick (h i) (fun _ _ => 0) (fun _ => ArtinAllFieldsProofs.StageLimitDictionary.isKos_zero _ _) fun _ _ _ _ _ _ _ => (map_zero _).symm
  have lin {M N : ModuleCat (StageRingProduct R)} (a : StageRingProduct R) (u : M ⟶ N) : (ArtinAllFields.OperatorCalculus.tens x).F.map (a • u) = x a • (ArtinAllFields.OperatorCalculus.tens x).F.map u := (ArtinAllFields.OperatorCalculus.tens x).smul a u
  refine ⟨fun V J => functorGradedMap (ArtinAllFields.OperatorCalculus.tens x).F (piMat fun i => φ i (V i) J), fun V => (IsKos.pi (t := fun a i => c i (t a)) fun i => kos i (V i)).map lin, fun V V' f J i j => ?_, fun V hV => ?_⟩
  · have sq (F : ModuleCat.{0} (StageRingProduct R) ⥤ ModuleCat.{0} A) {M N P Q : ModuleCat.{0} (StageRingProduct R)} (a : M ⟶ N) (b : N ⟶ Q) (c : M ⟶ P) (d : P ⟶ Q) (h : ∀ y, b.hom (a.hom y) = d.hom (c.hom y)) (y) :
        (F.map b).hom ((F.map a).hom y) = (F.map d).hom ((F.map c).hom y) := congr($((CommSq.map F (⟨ModuleCat.hom_ext (LinearMap.ext h)⟩ : CommSq a c b d)).w).hom y)
    exact sq (ArtinAllFields.OperatorCalculus.tens x).F ((ArtinAllFields.OperatorCalculus.piMap fun k => (B k).map (f k)).f i) (ModuleCat.ofHom (piMat (fun k => φ k (V' k) J) i j)) (ModuleCat.ofHom (piMat (fun k => φ k (V k) J) i j))
      ((ArtinAllFields.OperatorCalculus.piMap fun k => (E k).map (f k)).f j) fun y => funext fun k => nat k _ _ (f k) J i j (y k)
  let Y (i) := Fn.obj ⟨E i, _, _, _, m i, q i⟩ (V i)
  have ex (i) : ∃ op : ι → (Y i).SequenceOperator, i ∈ G → (∃ Φ : Maps r (Y i), Φ.Laws p (.span (.range (c i))) g ((Z i).app _) (fun a => (dZ a i).app _) op own' polar' b (φ i (V i))) ∧
      ∀ ν, (ν ∈ own' → l ν i ∈ own i) ∧ (ν ∈ polar' → l ν i ∈ polar i) → (op ν).E = (e i (l ν i)).app _ ∧ (op ν).W = (w i (l ν i)).app _ := by
    by_cases hi : i ∈ G
    swap; exact ⟨fun _ => ArtinAllFieldsProofs.StageLimitDictionary.zeroOperator _, hi.elim⟩
    obtain ⟨Φ, op, L, k⟩ := h i hi _ (hV i)
    refine ⟨fun ν => if (ν ∈ own' → l ν i ∈ own i) ∧ (ν ∈ polar' → l ν i ∈ polar i) then op (l ν i) else ArtinAllFieldsProofs.StageLimitDictionary.zeroOperator _,
      fun _ => ⟨⟨Φ, ArtinAllFieldsProofs.StageLimitDictionary.laws_mix L _ _ _ fun ν => ?_⟩, fun ν a => by simp only [if_pos a]; exact k _⟩⟩
    split_ifs with a
    exacts [.inr ⟨_, rfl, a⟩, .inl rfl]
  choose op ex using ex
  obtain ⟨Φ, L⟩ := laws_pi (R := fun i : StageIndex₂ => R i.1) (Y := Y) (own := own') (polar := polar') (b := b) (g := g) (p := p) (c := fun a i => if i ∈ G then c i a else 1) (Z := fun i => (Z i).app _)
    (dZ := fun a i => (dZ a i).app _) (op := fun ν i => op i ν) (φ := fun i => φ i (V i)) (fun i => sp i _ (hV i)) fun i ne => by
      have hi : i ∈ G := by_contra fun h => ne (Classical.arbitrary _) (if_neg h)
      simp only [if_pos hi]; exact (ex i hi).1
  replace L := L.map lin (𝔟' := 𝔟) (Ideal.span_le.2 (Set.range_subset_iff.2 fun a => by
    have := ae ((fun i => if i ∈ G then c i a else 1) - (c · a)) (Filter.eventually_of_mem hG fun i h => sub_eq_zero.2 (if_pos h))
    rw [map_sub, sub_eq_zero] at this
    exact Ideal.mem_comap.2 (this ▸ hc a)))
  refine ⟨Φ.map x (ArtinAllFields.OperatorCalculus.tens x).F, fun ν => (BoundarySequence.SequenceOperator.pi (Y := Y) (op · ν)).map (onComplexes (ArtinAllFields.OperatorCalculus.tens x).F), L, fun ν => ?_⟩
  have := ((hl ν).and hG).mono fun i h => (ex i h.2).2 ν h.1
  exact ⟨ae.map_congr (this.mono fun _ => And.left), ae.map_congr (this.mono fun _ => And.right)⟩

end ArtinAllFields.EF.BlockStep₂.PatchedLaws
