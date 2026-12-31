import Gln.ArtinConjecture.SolubleLayers.TwistPolynomials.Domination
import Gln.ArtinConjecture.SolubleLayers.TwistPolynomials.Dominance.Unfolding
namespace ArtinSoluble.G
open R Charts
set_option linter.unusedSectionVars false
variable {p : ℕ} [Fact p.Prime] {D : Setting p} {C : Ctx D} {L L' L'' : LimitField p} {ι ι' σ B : Type} [CommRing B]
  {χ χ' χ'' η : C.UnitValuedFunctions} {w : ι → Place p} {w' : ι' → Place p} {c : ι → ι} {π : ι' → ι} {v : Place p} {W Z F : Set (Place p)}
variable [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι']
namespace Ctx
theorem exists_unfolds (anti : Prop) (hL : IsFld D L) (hW : IsCStablePrimeSet D L W) (hZ : IsCStablePrimeSet D L Z) (dj : Disjoint W Z) (sp : ∀ z ∈ Z, ¬ Inert D L z)
    (h : C.IsTwist L χ) (r : C.Reg L χ) (t : ∀ v ∈ W ∪ Z, C.Through L χ v) (ha : anti → C.Anti L χ) (hF : Bdd F) :
    ∃ ψ, C.IsTwist L ψ ∧ C.Unfolds L anti W Z ψ χ ∧ (anti → C.Anti L ψ) ∧ (C.IsGood L χ → (∀ z ∈ Z, D.Good z) → C.IsGood L ψ) ∧
      ∀ v ∈ F, v ∉ D.pR → v ∉ Z → C.Unr L χ v → C.Unr L χ (D.c • v) → C.Unr L ψ v := by
  obtain ⟨U, hU, sub⟩ := CharacterDominance.bdd_level (CharacterDominance.bdd_union hF (CharacterDominance.bdd_union hW.finite hZ.finite))
  simp only [Set.union_subset_iff] at sub
  obtain ⟨Q, hQ, o, ax⟩ := CharacterDominance.exists_aux hL (χ := fun _ : Unit => χ) (fun _ => ⟨h.1, r.nondeg⟩) (hU ⊤)
  obtain ⟨T, _, _, _, _, γ, hγ⟩ := CharacterDominance.exists_torus hL anti (CharacterDominance.cSet_union hZ hQ).finite W
  obtain ⟨ψ, G⟩ := CharacterDominance.exists_gen hγ.hom h.1
  have co : CharacterDominance.Coords D L anti Z γ := ⟨hL, hZ, fun z m => ⟨(t z (.inr m)).line, (t z (.inr m)).unram, sp z m⟩, hγ.hom.mul, hγ.anti, fun v m f =>
    (CharacterDominance.extend_kind anti hL o ((hU ⊤).stable _ trivial) (CharacterDominance.cSet_union hZ hQ) Set.subset_union_right hW sub.2.1 (sub.2.2 m) (dj.notMem_of_mem_right m) (sp v m) f
      (.inl (.inl m))).imp fun a k => ⟨hγ.has a k.1, k.2.1, fun x m => k.2.2 x (sub.2.2 m)⟩⟩
  have dm := G.dominates CharacterDominance.on_self hγ.triv h.1 hQ.finite (fun v m _ => (ax v m).2.2.2 ()) fun v n => (Not.imp_symm (hγ.unr v) n).symm.imp id fun m =>
    (CharacterDominance.kind_moves anti hL o (hU ⊤) hQ hW sub.2.1 (sub.2.2 m) (dj.notMem_of_mem_right m) (sp v m)).imp fun a k =>
      ⟨k.1.1, hγ.has a (k.1.mono Set.subset_union_right le_rfl), k.2⟩
  exact ⟨ψ, G.isTwist h fun v i => hγ.unr v fun m => m.elim (fun m => sp v m i) fun m => not_inert hL.reached.le_K (.inr (ax v m).2.2.1) i,
    co.unfolds G h.1 dm dj hγ.triv (fun v n => (em' (v ∈ Q)).imp (fun q => hγ.unr v fun m => m.elim n q) fun m => (ax v m).2.2.2 ()) fun z m => t z (.inr m),
    fun a => G.anti (ha a) hL (hγ.anti a), fun gd gz v n ng => G.unr (gd v n ng) (hγ.unr v fun m => ng (m.elim (gz v) fun m => (ax v m).2.2.1)),
    fun v f _ n u _ => G.unr u (hγ.unr v fun m => m.elim n fun m => (ax v m).1 (sub.1 f))⟩

def _root_.ArtinSoluble.G.SlopesTo (anti : Prop) (c : ι → ι) (f : ι' → ι) (b : Bool → Finset ι' → B) (a : Bool → Finset ι → B) : Prop :=
  ∀ t : ι → B, (∀ i, t (f i) = 0) → (anti → ∀ i, t (c i) = -t i) →
    Spec (fun x : {e // ev (a e) t ≠ 0} × Finset ι' => b x.1 x.2) fun x => part f (slope (a x.1) t) x.2

theorem Passes.unfold (anti : Prop) (h : C.Passes L χ w) (hL : IsFld D L) (hw : Lines D L w c) {f : ι' → ι}
    (sp : ∀ i ∉ Set.range f, c i ≠ i ∧ c i ∉ Set.range f) (ha : anti → C.Anti L χ) (hF : Bdd F) :
    ∃ ψ, C.Passes L ψ (w ∘ f) ∧ (anti → C.Anti L ψ) ∧ (C.IsGood L χ → (∀ i ∉ Set.range f, D.Good (w i)) → C.IsGood L ψ) ∧
      SlopesTo anti c f (C.P L C.inc ψ (w ∘ f)) (C.P L C.inc χ w) ∧ SlopesTo anti c f (C.P L C.red ψ (w ∘ f)) (C.P L C.red χ w) ∧
      ∀ v ∈ F, v ∉ D.pR → (∀ i, v ∉ (w i).prime L) → C.Unr L χ v → C.Unr L χ (D.c • v) → C.Unr L ψ v := by
  classical
  have hK := hL.reached.le_K
  let Y := fun X : Set ι => {v : Place p | ∃ i ∈ X, v ∈ (w i).prime L}
  have un : ∀ {v i j}, v ∈ (w i).prime L → v ∈ (w j).prime L → i = j := fun a b =>
    hw.distinct _ _ (by rw [← Place.prime_eq_of_mem a, Place.prime_eq_of_mem b]; exact Place.mem_prime_self _ _)
  have st := fun i => (Place.isPrimeSet_prime L.toSubgroup (w i)).stable
  have cm : ∀ {v i}, v ∈ (w i).prime L → D.c • v ∈ (w (c i)).prime L := fun {v i} m => Place.prime_eq_of_mem (hw.conj i) ▸ (Fld.nm_c_of_isFld hL).prime m
  have sub : ∀ X, Y X ⊆ primesOf L (Set.range w) := fun _ _ ⟨i, _, m⟩ => ⟨_, ⟨i, rfl⟩, m⟩
  have cs : ∀ X : Set ι, (∀ i ∈ X, c i ∈ X) → IsCStablePrimeSet D L (Y X) := fun X k =>
    ⟨⟨fun g l v ⟨i, x, m⟩ => ⟨i, x, st i g l v m⟩, CharacterDominance.bdd_subset (hw.cSet hL).finite (sub X)⟩, fun v ⟨i, x, m⟩ => ⟨_, k i x, cm m⟩⟩
  have th := fun X v m => CharacterDominance.through_primes hK h.twist.1 h.through v (sub X m)
  have me : ∀ {X i}, i ∈ X → w i ∈ Y X := fun x => ⟨_, x, Place.mem_prime_self _ _⟩
  obtain ⟨ψ, tw, u, an, gd, ur⟩ := exists_unfolds anti hL (cs (Set.range f) fun i m => by_contra fun n => (sp _ n).2 (by rwa [hw.invol hL i]))
    (cs (Set.range f)ᶜ fun i m => (sp i m).2) (Set.disjoint_left.2 fun v ⟨i, x, m⟩ ⟨j, y, n⟩ => y (un m n ▸ x))
    (fun v ⟨i, x, m⟩ k => (sp i x).1 (un (cm m) ((Place.prime_eq_of_mem m).subset k))) h.twist h.reg (fun v m => m.elim (th _ v) (th _ v)) ha hF
  obtain ⟨r, t', -⟩ := u.dominates.simple (w := w ∘ f) le_rfl h.reg fun i => ⟨me ⟨i, rfl⟩, h.through _⟩
  have sl : C.SlopeHypotheses L L (Y (Set.range f)) (Y (Set.range f)ᶜ) χ 1 w := ⟨le_rfl, isFin_one hK, by simpa using h.reg, fun z m => ⟨(th _ z m).unram, fun _ _ _ => rfl⟩,
    hw.distinct, fun i => (em (i ∈ Set.range f)).imp me (me (X := (Set.range f)ᶜ)), by simpa using h.through, fun z ⟨i, _, m⟩ _ => ⟨i, m⟩⟩
  have ext : ∀ {B : Type} [CommRing B] (t : ι → B), (∀ i, t (f i) = 0) → (anti → ∀ i, t (c i) = -t i) → ∃ s, Slopes D L anti (Y (Set.range f)ᶜ) s ∧ s ∘ w = t := by
    intro B _ t t0 tc
    obtain ⟨s, s1, s0⟩ : ∃ s : Place p → B, (∀ {v i}, v ∈ (w i).prime L → s v = t i) ∧ ∀ v ∉ Y .univ, s v = 0 :=
      ⟨fun v => if k : v ∈ Y .univ then t k.choose else 0, fun {v i} m => have k : v ∈ Y .univ := ⟨i, trivial, m⟩
        (dif_pos k).trans (congrArg t (un k.choose_spec.2 m)), fun _ n => dif_neg n⟩
    have a := cs .univ fun _ _ => trivial
    refine ⟨s, ⟨fun v k => ?_, fun g l v => ?_, fun an v => ?_⟩, funext fun i => s1 (Place.mem_prime_self _ _)⟩ <;> rcases em (v ∈ Y .univ) with ⟨i, -, m⟩ | n
    · obtain ⟨j, rfl⟩ : i ∈ Set.range f := by_contra fun x => k ⟨i, x, m⟩
      rw [s1 m, t0]
    · exact s0 v n
    · rw [s1 m, s1 (st i g l v m)]
    · rw [s0 v n, s0 _ (mt (a.stable.smul_mem_iff l).1 n)]
    · rw [s1 m, s1 (cm m), tc an]
    · rw [s0 v n, s0 _ (mt (CharacterDominance.c_mem_iff hL a).1 n), neg_zero]
  have hJ : ∀ J : Finset ι', ∀ i ∈ J.image f, w i ∈ Y (Set.range f) := fun J i m => me ((Finset.mem_image.1 m).imp fun _ => And.right)
  refine ⟨ψ, ⟨tw, r, t'⟩, an, fun a b => gd a fun z ⟨i, x, g, l, e⟩ => e ▸ (D.good_smul (D.K_le_F (hK l))).2 (b i x), fun t t0 tc => ?_, fun t t0 tc => ?_,
    fun v m n k => ur v m n fun ⟨i, _, m⟩ => k i m⟩
  · obtain ⟨s, hs, rfl⟩ := ext t t0 tc
    have := u.spec s hs ({e // ev (C.P L C.inc χ w e) (s ∘ w) ≠ 0} × Finset ι') (fun _ => L) (fun _ => 1) (·.1) (fun _ => ι) (fun _ => w) (·.2.image f) (fun _ => sl) fun _ => hJ _
    simp only [mul_one, show ∀ v, deg L L v = 1 from fun _ => Subgroup.relIndex_eq_one.2 inf_le_right, Nat.cast_one, div_one] at this
    exact (this fun x => x.1.2).congr (fun x => by rw [P_comp]; rfl) fun _ => rfl
  · choose l hl using C.red_surjective
    have two : (2 : C.κ) ≠ 0 := Ring.two_ne_zero (by rw [ringChar.eq C.κ p]; exact D.p_ne_two)
    obtain ⟨s, hs, e⟩ := ext (fun i => l (t i / 2) - l (-t i / 2)) (by simp [t0]) fun a i => by simp [tc a]
    have e : (fun i => C.red ((s ∘ w) i)) = t := by funext i; simp only [e, map_sub, hl]; field_simp; ring
    have den : ∀ x : {e // ev (C.P L C.red χ w e) t ≠ 0}, IsUnit (ev (C.A L χ w x) (s ∘ w)) := fun x => by rw [C.isUnit_iff, map_ev, e]; exact x.2
    have := u.dom s hs L ⟨le_rfl, fun g l x => (Place.Aux.conj_iff l x).2⟩ hL ι w ({e // ev (C.P L C.red χ w e) t ≠ 0} × Finset ι') (fun _ => 1) (·.1) (·.2.image f)
      (fun _ => sl) (fun z ⟨i, _, m⟩ => ⟨i, m⟩) fun _ => hJ _
    simp only [mul_one] at this
    exact ((this fun x => den x.1).spec C.red).congr (fun x => by rw [P_comp]; rfl) fun x => by rw [map_slope _ (den x.1), e]; rfl
end Ctx
end ArtinSoluble.G
