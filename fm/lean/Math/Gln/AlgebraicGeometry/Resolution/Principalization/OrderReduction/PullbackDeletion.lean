import Mathlib
import Gln.AlgebraicGeometry.Resolution.Blowup.BlowupBasic
import Gln.AlgebraicGeometry.Resolution.Blowup.BlowupGlobal
import Gln.AlgebraicGeometry.Resolution.Blowup.Sequence
import Gln.AlgebraicGeometry.Resolution.Blowup.StrictTransformOffCenter
import Gln.AlgebraicGeometry.Resolution.Blowup.Transforms
import Gln.AlgebraicGeometry.Resolution.Charts.StrictTransformFlatBaseChange
import Gln.AlgebraicGeometry.Resolution.Derivations.IdealSheafOrder
import Gln.AlgebraicGeometry.Resolution.Derivations.OrderComap
import Gln.AlgebraicGeometry.Resolution.Principalization.AlgorithmSpec
import Gln.AlgebraicGeometry.Resolution.Principalization.DimRecursion
import Gln.AlgebraicGeometry.Resolution.Principalization.DivisorReduction.DivisorRedStep
import Gln.AlgebraicGeometry.Resolution.Principalization.MarkedOrderReduction.PullbackCompare
import Gln.AlgebraicGeometry.Resolution.Principalization.MarkedOrderReduction.PullbackMarkedTransport
import Gln.AlgebraicGeometry.Resolution.Principalization.Monomial.MonomialKey
import Gln.AlgebraicGeometry.Resolution.Principalization.Monomial.MonomialRelabel
import Gln.AlgebraicGeometry.Resolution.Principalization.OrderReduction.MaxContactBody
import Gln.AlgebraicGeometry.Resolution.Principalization.OrderReduction.TrivialMarks
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.BlowupData
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.MarkedSeq
import Gln.AlgebraicGeometry.Resolution.Principalization.Seq.MarkedTriple
import Gln.AlgebraicGeometry.Resolution.Statement

universe u

open CategoryTheory AlgebraicGeometry

namespace Hironaka

private theorem comap_eqToHom_of_eq {F : ℕ → Scheme.{u}} (K : ∀ i : ℕ, (F i).IdealSheafData)
    {a b : ℕ} (h : a = b) : (K b).comap (eqToHom (congrArg F h)) = K a := by
  subst h
  exact AlgebraicGeometry.Scheme.IdealSheafData.comap_id _

private theorem smooth_of_isPullback {A B C D : Scheme.{u}} {f : A ⟶ B} {g : A ⟶ C}
    {h : B ⟶ D} {k : C ⟶ D} (sq : IsPullback f g h k) [AlgebraicGeometry.Smooth k] :
    AlgebraicGeometry.Smooth f :=
  MorphismProperty.of_isPullback (P := @AlgebraicGeometry.Smooth) sq.flip inferInstance

private theorem flat_of_isPullback {A B C D : Scheme.{u}} {f : A ⟶ B} {g : A ⟶ C}
    {h : B ⟶ D} {k : C ⟶ D} (sq : IsPullback f g h k) [AlgebraicGeometry.Flat k] :
    AlgebraicGeometry.Flat f :=
  MorphismProperty.of_isPullback (P := @AlgebraicGeometry.Flat) sq.flip inferInstance

private theorem isPullback_of_unique {P A C B : Scheme.{u}} (e : P ⟶ A) [IsIso e]
    (ψ : A ⟶ C) (h : C ⟶ B) (φ : A ⟶ B) (hψ : ψ ≫ h = φ)
    (huniq : ∀ (T : Scheme.{u}) (v : T ⟶ A) (u : T ⟶ C), u ≫ h = v ≫ φ → u = v ≫ ψ) :
    IsPullback (e ≫ ψ) e h φ := by
  have w : (e ≫ ψ) ≫ h = e ≫ φ := by rw [Category.assoc, hψ]
  refine IsPullback.of_isLimit' ⟨w⟩
    (Limits.PullbackCone.IsLimit.mk w (fun s => s.snd ≫ inv e) ?_ ?_ ?_)
  · intro s
    have h1 := huniq s.pt s.snd s.fst s.condition
    simp only [Category.assoc, IsIso.inv_hom_id_assoc]
    exact h1.symm
  · intro s
    simp
  · intro s m _ hm2
    rw [← hm2]
    simp

private theorem invisible_lift {A B : Scheme.{u}} (φ : A ⟶ B) (c : BlowupSeq B)
    (hinv : ∀ i : ℕ, i < c.length → ∀ ψ : A ⟶ c.obj i,
      ψ ≫ c.structMap i = φ → (c.center i).comap ψ = ⊤) :
    ∀ i : ℕ, i ≤ c.length → ∃ ψ : A ⟶ c.obj i, ψ ≫ c.structMap i = φ ∧
      ∀ (T : Scheme.{u}) (v : T ⟶ A) (u : T ⟶ c.obj i), u ≫ c.structMap i = v ≫ φ →
        u = v ≫ ψ := by
  intro i
  induction i with
  | zero =>
    intro _
    have : IsIso (c.structMap 0) := by
      rw [BlowupSeq.structMap_zero]
      infer_instance
    refine ⟨φ ≫ CategoryTheory.inv (c.structMap 0), by simp, ?_⟩
    intro T v u h
    rw [← Category.assoc, ← h]
    simp
  | succ m ih =>
    intro hm
    obtain ⟨ψ, hψ, hu⟩ := ih (Nat.le_of_lt hm)
    have hmlt : m < c.length := hm
    have htop : (c.center m).comap ψ = ⊤ := hinv m hmlt ψ hψ
    have hbl : IsBlowup (c.blowupMap m) (c.center m) := c.isBlowup_blowupMap m hmlt
    have hcart : IsEffectiveCartier ((c.center m).comap ψ) := by
      rw [htop]
      exact isEffectiveCartier_top _
    have h2 : c.blowupMap m ≫ c.structMap m = c.structMap (m + 1) := by
      rw [BlowupSeq.blowupMap_eq_down]
      exact c.structMap_down _
    refine ⟨hbl.lift ψ hcart, ?_, ?_⟩
    · have h1 : hbl.lift ψ hcart ≫ c.blowupMap m = ψ := hbl.lift_comp ψ hcart
      rw [← h2, ← Category.assoc, h1, hψ]
    · intro T v u h
      have hdown : u ≫ c.blowupMap m = v ≫ ψ := by
        refine hu T v (u ≫ c.blowupMap m) ?_
        rw [Category.assoc, h2]
        exact h
      have hcart2 : IsEffectiveCartier ((c.center m).comap (v ≫ ψ)) := by
        rw [Scheme.IdealSheafData.comap_comp, htop]
        exact isEffectiveCartier_comap_top v
      refine hbl.hom_ext hcart2 hdown ?_
      rw [Category.assoc, hbl.lift_comp ψ hcart]

private theorem family_missed {X X' : Scheme.{u}} {φ : X' ⟶ X} {t' : BlowupSeq X'}
    {t : BlowupSeq X} (c : PullbackComparison φ t' t)
    (K : ∀ i : ℕ, (t.obj i).IdealSheafData)
    (hN : ∀ i : ℕ, i ≤ t.length → AlgebraicGeometry.IsNoetherian (t.obj i))
    (hrec : ∀ i : ℕ, i < t.length → K (i + 1) = strictTransform (t.blowupMap i) (t.center i) (K i))
    (j : ℕ) (hj : j ≤ t'.length) (i : ℕ) (hi : i < c.idx j)
    (hmiss : ∀ j' : ℕ, j' < t'.length → c.idx j' ≠ i)
    (L : (t'.obj j).IdealSheafData)
    (h : L = (K i).comap (c.mapTo j hj i (le_of_lt hi))) :
    L = (K (i + 1)).comap (c.mapTo j hj (i + 1) hi) := by
  have hilt : i < t.length := lt_of_lt_of_le hi (c.idx_le_length j hj)
  have : AlgebraicGeometry.IsNoetherian (t.obj (i + 1)) := hN (i + 1) hilt
  have hcenter : ((t.center i).comap (t.blowupMap i)).comap (c.mapTo j hj (i + 1) hi) = ⊤ := by
    rw [← Scheme.IdealSheafData.comap_comp, ← c.mapTo_blowupMap j hj i hi]
    exact c.comap_center_mapTo_eq_top j hj i hi hmiss
  rw [h, hrec i hilt,
    Hironaka.strictTransform_comap_of_comap_center_eq_top (t.blowupMap i) (t.center i) (K i)
      (c.mapTo j hj (i + 1) hi) hcenter,
    ← Scheme.IdealSheafData.comap_comp, ← c.mapTo_blowupMap j hj i hi]

private theorem family_block {X X' : Scheme.{u}} {φ : X' ⟶ X} {t' : BlowupSeq X'}
    {t : BlowupSeq X} (c : PullbackComparison φ t' t)
    (K : ∀ i : ℕ, (t.obj i).IdealSheafData)
    (hN : ∀ i : ℕ, i ≤ t.length → AlgebraicGeometry.IsNoetherian (t.obj i))
    (hrec : ∀ i : ℕ, i < t.length → K (i + 1) = strictTransform (t.blowupMap i) (t.center i) (K i))
    (j : ℕ) (hj : j ≤ t'.length) (L : (t'.obj j).IdealSheafData) (i₀ : ℕ) (hi₀ : i₀ ≤ c.idx j)
    (hmiss : ∀ i : ℕ, i₀ ≤ i → i < c.idx j → ∀ j' : ℕ, j' < t'.length → c.idx j' ≠ i)
    (h : L = (K i₀).comap (c.mapTo j hj i₀ hi₀)) :
    ∀ i : ℕ, i₀ ≤ i → ∀ hi : i ≤ c.idx j, L = (K i).comap (c.mapTo j hj i hi) := by
  intro i hii
  induction i, hii using Nat.le_induction with
  | base => intro _; exact h
  | succ p hp ih =>
    intro hi
    have hplt : p < c.idx j := hi
    exact family_missed c K hN hrec j hj p hplt (hmiss p hp hplt) L (ih (le_of_lt hplt))

private theorem family_succ {X X' : Scheme.{u}} {φ : X' ⟶ X} {t' : BlowupSeq X'}
    {t : BlowupSeq X} (c : PullbackComparison φ t' t) [AlgebraicGeometry.Flat φ]
    (K : ∀ i : ℕ, (t.obj i).IdealSheafData) (K' : ∀ j : ℕ, (t'.obj j).IdealSheafData)
    (hN : ∀ i : ℕ, i ≤ t.length → AlgebraicGeometry.IsNoetherian (t.obj i))
    (hN' : ∀ j : ℕ, j ≤ t'.length → AlgebraicGeometry.IsNoetherian (t'.obj j))
    (hrec : ∀ i : ℕ, i < t.length → K (i + 1) = strictTransform (t.blowupMap i) (t.center i) (K i))
    (hrec' : ∀ j : ℕ, j < t'.length →
      K' (j + 1) = strictTransform (t'.blowupMap j) (t'.center j) (K' j))
    (j : ℕ) (hj : j < t'.length)
    (h : K' j = (K (c.idx j)).comap (c.map j (le_of_lt hj))) :
    K' (j + 1) = (K (c.idx (j + 1))).comap (c.map (j + 1) hj) := by
  have hidxlt : c.idx j < t.length := c.idx_lt j hj
  have : AlgebraicGeometry.IsNoetherian (t.obj (c.idx j + 1)) := hN (c.idx j + 1) hidxlt
  have : AlgebraicGeometry.IsNoetherian (t'.obj (j + 1)) := hN' (j + 1) hj
  have : AlgebraicGeometry.Flat (c.map j (le_of_lt hj)) := c.flat_map j (le_of_lt hj)
  have hsq := c.isPullback_step j hj
  have key := Hironaka.comap_strictTransform_of_flat_of_isLocallyNoetherian
    (t.blowupMap (c.idx j)) (c.map j (le_of_lt hj)) (t'.blowupMap j)
    (c.mapTo (j + 1) hj (c.idx j + 1) (c.idx_strictMono j hj)) hsq
    (t.center (c.idx j)) (K (c.idx j)) (t.isBlowup_blowupMap (c.idx j) hidxlt)
  have e1 : K (c.idx j + 1)
      = strictTransform (t.blowupMap (c.idx j)) (t.center (c.idx j)) (K (c.idx j)) :=
    hrec (c.idx j) hidxlt
  have e2 : K' (j + 1)
      = (K (c.idx j + 1)).comap (c.mapTo (j + 1) hj (c.idx j + 1) (c.idx_strictMono j hj)) := by
    rw [hrec' j hj, e1, key, h, c.center_comap j hj]
  have hmiss : ∀ i : ℕ, c.idx j + 1 ≤ i → i < c.idx (j + 1) →
      ∀ j' : ℕ, j' < t'.length → c.idx j' ≠ i :=
    fun i h1 h2 => c.idx_unmatched_of_between j hj i h1 h2
  have hfin := family_block c K hN hrec (j + 1) hj (K' (j + 1)) (c.idx j + 1)
    (c.idx_strictMono j hj) hmiss e2 (c.idx (j + 1)) (c.idx_strictMono j hj) le_rfl
  rw [c.mapTo_idx (j + 1) hj] at hfin
  exact hfin

private theorem family_transport {X X' : Scheme.{u}} {φ : X' ⟶ X} {t' : BlowupSeq X'}
    {t : BlowupSeq X} (c : PullbackComparison φ t' t) [AlgebraicGeometry.Flat φ]
    (K : ∀ i : ℕ, (t.obj i).IdealSheafData) (K' : ∀ j : ℕ, (t'.obj j).IdealSheafData)
    (hN : ∀ i : ℕ, i ≤ t.length → AlgebraicGeometry.IsNoetherian (t.obj i))
    (hN' : ∀ j : ℕ, j ≤ t'.length → AlgebraicGeometry.IsNoetherian (t'.obj j))
    (hzero : K' 0 = (K 0).comap (c.mapTo 0 (Nat.zero_le _) 0 (Nat.zero_le _)))
    (hrec : ∀ i : ℕ, i < t.length → K (i + 1) = strictTransform (t.blowupMap i) (t.center i) (K i))
    (hrec' : ∀ j : ℕ, j < t'.length →
      K' (j + 1) = strictTransform (t'.blowupMap j) (t'.center j) (K' j)) :
    K' t'.length = (K t.length).comap c.topMap := by
  have main : ∀ (j : ℕ) (hj : j ≤ t'.length), K' j = (K (c.idx j)).comap (c.map j hj) := by
    intro j
    induction j with
    | zero =>
      intro hj
      have hmiss : ∀ i : ℕ, 0 ≤ i → i < c.idx 0 → ∀ j' : ℕ, j' < t'.length → c.idx j' ≠ i :=
        fun i _ h2 => c.idx_unmatched_of_lt_idx_zero i h2
      have hfin := family_block c K hN hrec 0 hj (K' 0) 0 (Nat.zero_le _) hmiss hzero
        (c.idx 0) (Nat.zero_le _) le_rfl
      rw [c.mapTo_idx 0 hj] at hfin
      exact hfin
    | succ m ih =>
      intro hj
      exact family_succ c K K' hN hN' hrec hrec' m hj (ih (Nat.le_of_lt hj))
  have hend := main t'.length le_rfl
  have htopm : c.topMap = c.map t'.length le_rfl ≫ eqToHom (congrArg t.obj c.idx_length) := rfl
  rw [hend, htopm, Scheme.IdealSheafData.comap_comp, comap_eqToHom_of_eq]
  exact c.idx_length

namespace PullbackComparison

section Bare

variable {X X' : Scheme.{u}} {φ : X' ⟶ X}

theorem smooth_map {s' : BlowupSeq X'} {s : BlowupSeq X} (c : PullbackComparison φ s' s)
    [AlgebraicGeometry.Smooth φ] (j : ℕ) (hj : j ≤ s'.length) :
    AlgebraicGeometry.Smooth (c.map j hj) :=
  smooth_of_isPullback (c.isPullback j hj)

theorem smooth_topMap {s' : BlowupSeq X'} {s : BlowupSeq X} (c : PullbackComparison φ s' s)
    [AlgebraicGeometry.Smooth φ] : AlgebraicGeometry.Smooth c.topMap :=
  smooth_of_isPullback c.topMap_isPullback

theorem flat_topMap {s' : BlowupSeq X'} {s : BlowupSeq X} (c : PullbackComparison φ s' s)
    [AlgebraicGeometry.Flat φ] : AlgebraicGeometry.Flat c.topMap :=
  flat_of_isPullback c.topMap_isPullback

end Bare

section Marked

variable {k k' : Type u} [Field k] [Field k']
variable {X Y : Scheme.{u}}
variable {p : X ⟶ Spec (CommRingCat.of k)} {q : Y ⟶ Spec (CommRingCat.of k')}
variable {g : Y ⟶ X}
variable {I : X.IdealSheafData} {I' : Y.IdealSheafData} {m : ℕ}
variable {E : List X.IdealSheafData} {E' : List Y.IdealSheafData}

abbrev ComapAt {S : MarkedBlowupSeq p I m E} {S' : MarkedBlowupSeq q I' m E'}
    (c : PullbackComparison g S'.toBlowupSeq S.toBlowupSeq)
    (K : ∀ i : ℕ, (S.obj i).IdealSheafData) (K' : ∀ j : ℕ, (S'.obj j).IdealSheafData)
    (j : ℕ) (hj : j ≤ S'.length) (i : ℕ) (hi : i ≤ c.idx j) : Prop :=
  K' j = (K i).comap (c.mapTo j hj i hi)

theorem topTransport_family {s : MarkedBlowupData p I m E} {s' : MarkedBlowupData q I' m E'}
    (d : PullbackComparison g s'.toMarkedSeq.toBlowupSeq s.toMarkedSeq.toBlowupSeq)
    [AlgebraicGeometry.Flat g]
    (K : ∀ i : ℕ, (s.obj i).IdealSheafData) (K' : ∀ j : ℕ, (s'.obj j).IdealSheafData)
    (hN : ∀ i : ℕ, i ≤ s.length → AlgebraicGeometry.IsNoetherian (s.obj i))
    (hN' : ∀ j : ℕ, j ≤ s'.length → AlgebraicGeometry.IsNoetherian (s'.obj j))
    (hzero : K' 0 = (K 0).comap (d.mapTo 0 (Nat.zero_le _) 0 (Nat.zero_le _)))
    (hrec : ∀ i : ℕ, i < s.length →
      K (i + 1) = strictTransform (s.map i) (s.center i) (K i))
    (hrec' : ∀ j : ℕ, j < s'.length →
      K' (j + 1) = strictTransform (s'.map j) (s'.center j) (K' j)) :
    K' s'.length = (K s.length).comap d.topMap := by
  refine family_transport d K K' ?_ ?_ hzero ?_ ?_
  · intro i hi
    exact hN i hi
  · intro j hj
    exact hN' j hj
  · intro i hi
    rw [MarkedBlowupData.toMarkedSeq_blowupMap, MarkedBlowupData.toMarkedSeq_center]
    exact hrec i hi
  · intro j hj
    rw [MarkedBlowupData.toMarkedSeq_blowupMap, MarkedBlowupData.toMarkedSeq_center]
    exact hrec' j hj

end Marked

end PullbackComparison

theorem isPullbackSeq_of_length_zero_of_centers_invisible {A B : Scheme.{u}} (φ : A ⟶ B)
    (n : BlowupSeq A) (c : BlowupSeq B) (hn : n.length = 0)
    (hinv : ∀ i : ℕ, i < c.length → ∀ ψ : A ⟶ c.obj i,
      ψ ≫ c.structMap i = φ → (c.center i).comap ψ = ⊤) :
    IsPullbackSeq φ n c := by
  obtain ⟨ψ, hψ, huniq⟩ := invisible_lift φ c hinv c.length le_rfl
  have hlt : ∀ j : ℕ, ¬ j < n.length := by
    intro j hj
    rw [hn] at hj
    exact Nat.not_lt_zero j hj
  refine PullbackComparison.isPullbackSeq
    { idx := fun _ => c.length
      map := fun j _ => n.structMap j ≫ ψ
      idx_length := rfl
      idx_lt := fun j hj => absurd hj (hlt j)
      idx_strictMono := fun j hj => absurd hj (hlt j)
      isPullback := ?_
      step := fun j hj => absurd hj (hlt j)
      center_comap := fun j hj => absurd hj (hlt j)
      center_ne_top := fun j hj => absurd hj (hlt j)
      omitted := ?_ }
  · intro j hj
    have hj0 : j = 0 := by
      rw [hn] at hj
      omega
    subst hj0
    have : IsIso (n.structMap 0) := by
      rw [BlowupSeq.structMap_zero]
      infer_instance
    exact isPullback_of_unique (n.structMap 0) ψ (c.structMap c.length) φ hψ huniq
  · intro i hi _ z hz x' hcon
    obtain ⟨ψi, hψi, huniqi⟩ := invisible_lift φ c hinv i (le_of_lt hi)
    have htop : (c.center i).comap ψi = ⊤ := hinv i hi ψi hψi
    obtain ⟨w, hw1, hw2⟩ :=
      AlgebraicGeometry.Scheme.Pullback.exists_preimage_pullback
        (f := c.structMap i) (g := φ) (x := z) (y := x') hcon.symm
    have hfac : Limits.pullback.fst (c.structMap i) φ
        = Limits.pullback.snd (c.structMap i) φ ≫ ψi :=
      huniqi _ (Limits.pullback.snd (c.structMap i) φ) (Limits.pullback.fst (c.structMap i) φ)
        Limits.pullback.condition
    have hza : ψi.base ((Limits.pullback.snd (c.structMap i) φ).base w) = z := by
      rw [← hw1]
      show (Limits.pullback.snd (c.structMap i) φ ≫ ψi).base w
        = (Limits.pullback.fst (c.structMap i) φ).base w
      rw [hfac]
    have key : (1 : ℕ∞) ≤ orderAt ((c.center i).comap ψi)
        ((Limits.pullback.snd (c.structMap i) φ).base w) := by
      refine le_trans ?_ (orderAt_le_orderAt_comap ψi (c.center i) _)
      show (1 : ℕ∞) ≤ orderAt (c.center i) (ψi.base _)
      rw [hza]
      exact (one_le_orderAt_iff_mem_support _ _).2 hz
    rw [htop, orderAt_top] at key
    simp at key

namespace MaxContactBody

theorem finalTracked_comap_topMap {k : Type u} [Field k] {X Y : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {q : Y ⟶ Spec (CommRingCat.of k)} {g : Y ⟶ X}
    [AlgebraicGeometry.Flat g]
    {I : X.IdealSheafData} {I' : Y.IdealSheafData} {m : ℕ}
    {E : List X.IdealSheafData} {E' : List Y.IdealSheafData}
    (s : MarkedBlowupData p I m E) (s' : MarkedBlowupData q I' m E')
    (d : PullbackComparison g s'.toMarkedSeq.toBlowupSeq s.toMarkedSeq.toBlowupSeq)
    (H : X.IdealSheafData)
    (hN : ∀ i : ℕ, i ≤ s.length → AlgebraicGeometry.IsNoetherian (s.obj i))
    (hN' : ∀ j : ℕ, j ≤ s'.length → AlgebraicGeometry.IsNoetherian (s'.obj j))
    (hzero : trackedIdeal s' (H.comap g) 0 =
      (trackedIdeal s H 0).comap (d.mapTo 0 (Nat.zero_le _) 0 (Nat.zero_le _)))
    (hrec : ∀ i : ℕ, i < s.length →
      trackedIdeal s H (i + 1) =
        strictTransform (s.map i) (s.center i) (trackedIdeal s H i))
    (hrec' : ∀ j : ℕ, j < s'.length →
      trackedIdeal s' (H.comap g) (j + 1) =
        strictTransform (s'.map j) (s'.center j) (trackedIdeal s' (H.comap g) j))
    (htop : finalTracked s H = trackedIdeal s H s.length)
    (htop' : finalTracked s' (H.comap g) = trackedIdeal s' (H.comap g) s'.length) :
    finalTracked s' (H.comap g) = (finalTracked s H).comap d.topMap := by
  rw [htop, htop']
  exact PullbackComparison.topTransport_family d (trackedIdeal s H)
    (trackedIdeal s' (H.comap g)) hN hN' hzero hrec hrec'

end MaxContactBody

end Hironaka
