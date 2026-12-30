import Gln.ArtinConjecture.AllFields.GaloisPoints.NonSpanningLocus.ConstantRankLocus
import Gln.ArtinConjecture.AllFields.GaloisPoints.LargeLevels
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Duality.PoitouTate
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Lines.DeepPrimes
noncomputable section
namespace ArtinAllFields.Gal.NonSpan
open ArtinSoluble ArtinSoluble.CA ArtinSoluble.Tate Module Matrix
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {S T : F.Lev} {w : F.Prime}
  {A k ι : Type} [CommRing A] [Field k] [Algebra A k] [Fintype ι] [DecidableEq ι]

theorem exists_subrep {G X : Type} [Group G] [TopologicalSpace G] [AddCommGroup X] [Module k X] [Module A X] [IsScalarTower A k X]
    (π : Representation k G X) (hc : ∀ x, IsCont A (π · x)) (B : Submodule k X) [FiniteDimensional k B] (hB : ∀ g, ∀ x ∈ B, π g x ∈ B) :
    ∃ (m : ℕ) (ρ : MatRep G (Fin m) k) (em : (Fin m → k) →ₗ[k] X) (co : X →ₗ[k] Fin m → k), finrank k B = m ∧
      (∀ a, co (em a) = a) ∧ (∀ a, em a ∈ B) ∧ (∀ x ∈ B, em (co x) = x) ∧ (∀ g a, ρ.lin g a = co (π g (em a))) ∧ ρ.Cont A ∧
      ∀ J h, IsContCocycle A π J h → (∀ g, h g ∈ B) → IsContCocycle A ρ.lin J fun g => co (h g) := by
  obtain ⟨em, co, h1, h2, h3⟩ : ∃ (em : (Fin (finrank k B) → k) →ₗ[k] X) (co : X →ₗ[k] Fin (finrank k B) → k),
      (∀ a, co (em a) = a) ∧ (∀ a, em a ∈ B) ∧ ∀ x ∈ B, em (co x) = x := by
    let e := (finBasis k B).equivFun
    obtain ⟨co, h⟩ := e.toLinearMap.exists_extend
    have h (x : B) : co x = e x := LinearMap.congr_fun h x
    exact ⟨B.subtype ∘ₗ e.symm.toLinearMap, co, fun a => by simp [h], fun a => (e.symm a).2, fun x m => by simp [h ⟨x, m⟩]⟩
  let r : G →* Module.End k (Fin (finrank k B) → k) := ⟨⟨fun g => co ∘ₗ π g ∘ₗ em, LinearMap.ext fun a => by simp [h1]⟩,
    fun g h => LinearMap.ext fun a => by simp [h3 _ (hB h _ (h2 a))]⟩
  let ρ : MatRep G (Fin (finrank k B)) k := (LinearMap.toMatrixAlgEquiv' (R := k)).toMonoidHom.comp r
  have e (g a) : ρ.lin g a = co (π g (em a)) := LinearMap.toMatrix'_mulVec (r g) a
  exact ⟨_, ρ, em, co, rfl, h1, h2, h3, e, fun i j => ((hc _).map (co.restrictScalars A)).apply i, fun J h c m =>
    ⟨fun g g' => by rw [e, c.mul, map_add, h3 _ (m _)], c.cont.map (co.restrictScalars A), fun g hg => by simp [c.unr g hg]⟩⟩

variable [IsCNL A] {ρ : MatRep F.G ι k} {C : Submodule k (F.G → ι → k)}

variable (A ρ C w) in
def LocLe (l : ℕ) : Prop :=
  ∃ L ≤ ρ.localOneCocycles A w.place, ρ.localOneCoboundaries w.place ≤ L ∧ (∀ h ∈ C, Tate.loc w.place h ∈ L) ∧ finrank k L ≤ l + Fintype.card ι

theorem complex (F : Fld E) : TotallyComplex F.G := E.complex.mono F.le

theorem deep_of_mem (hT : T.IsDeep) (m : w ∈ T.primes) (h : ¬ Wild w) : Deep w := (hT _ (T.mem_primes.1 m)).resolve_left h

theorem tau_off (h : w ∉ S.primes) : tau w ∈ inertiaOff F.G S.set :=
  ⟨w.place, mt S.mem_primes.2 h, (isTau_tau fun a => h (a.mem S)).1.1.1⟩

variable (hρ : ρ.IsRep A S.set)
include hρ

theorem locLe_wild (hC : C ≤ ρ.cocycles A T.set) (hw : Wild w) (B : Submodule k (ι → k)) (hB : ∀ g ∈ Dec w, ∀ x ∈ B, ρ.lin g x ∈ B)
    (H : ∀ h ∈ C, ∀ g ∈ Dec w, h g ∈ B) {a : ℕ} (ha : finrank k B ≤ a) : LocLe w A ρ C ((w.place.locDeg F.G + 2) * a) := by
  have t := hρ.isTate w.place
  have st (g : Loc F.G w.place) : ∀ x ∈ B, (ρ.loc w.place).lin g x ∈ B := hB (toK g) g.2.1
  obtain ⟨m, r, em, co, hm, h1, h2, h3, e, c, cc⟩ := exists_subrep (A := A) (ρ.loc w.place).lin t.cont.orbit B st
  obtain ⟨fd, fr⟩ := IsTate.finrank_contCocycles (K := F.K) (r := r) ⟨hρ.p_mem, c, rfl⟩
  refine ⟨(contCocycles A r.lin ∅).map (em.compLeft _) ⊔ ρ.localOneCoboundaries w.place, sup_le ?_ ?_, le_sup_right, fun h mh => ?_, ?_⟩
  · rintro _ ⟨h, a, rfl⟩
    exact IsContCocycle.map a (em.restrictScalars A) fun g x => by rw [e]; exact h3 _ (st g _ (h2 x))
  · rintro _ ⟨x, rfl⟩; exact t.cobd_mem x
  · have (g : Loc F.G w.place) := H h mh (toK g) g.2.1
    exact Submodule.mem_sup_left ⟨_, cc _ _ (loc_mem (hC mh) _) this, funext fun g => h3 _ (this g)⟩
  refine (Submodule.finrank_add_le_finrank_add_finrank _ _).trans (add_le_add ((Submodule.finrank_map_le _ _).trans ?_)
    ((LinearMap.finrank_range_le _).trans (by simp)))
  have := (r.tate A).lin.invariants.finrank_le
  rw [finrank_fin_fun] at this
  rw [fr, Fintype.card_fin, show Dual.pDeg F.K w.place = w.place.locDeg F.G from if_pos hw]
  refine le_trans ?_ (Nat.mul_le_mul_left _ (hm ▸ ha))
  linarith

theorem locLe_deep (hC : C ≤ ρ.cocycles A T.set) (hw : Deep w)
    (H : ∀ h ∈ C, ∀ x, h (frob w) + cobd ρ.lin x (frob w) = 0 → h (tau w) + cobd ρ.lin x (tau w) = 0) : LocLe w A ρ C 0 := by
  have le : C ⊔ LinearMap.range (cobd ρ.lin) ≤ contCocycles A ρ.lin ∅ :=
    sup_le (fun h m => IsContCocycle.anti (hC m) (Set.empty_subset _)) (by rintro _ ⟨x, rfl⟩; exact (hρ.cobd x).anti (Set.empty_subset _))
  let L := (C ⊔ LinearMap.range (cobd ρ.lin)).map (LinearMap.funLeft k (ι → k) (toK (K := F.G) (w := w.place)))
  refine ⟨L, ?_, ?_, fun h m => ⟨h, Submodule.mem_sup_left m, rfl⟩, ?_⟩
  · rintro _ ⟨h, m, rfl⟩; exact loc_mem (le m) _
  · rintro _ ⟨x, rfl⟩; exact ⟨_, Submodule.mem_sup_right ⟨x, rfl⟩, rfl⟩
  refine (LinearMap.finrank_le_finrank_of_injective
    (f := LinearMap.proj (⟨frob w, frob_mem w, (frob w).2⟩ : Loc F.G w.place) ∘ₗ L.subtype) ((injective_iff_map_eq_zero _).2 ?_)).trans (by simp)
  rintro ⟨_, h, m, rfl⟩ (e : h (frob w) = 0)
  have : h (tau w) = 0 := by
    obtain ⟨h, m', _, ⟨x, rfl⟩, rfl⟩ := Submodule.mem_sup.1 m
    exact H h m' x e
  exact Subtype.ext (funext fun g => IsContCocycle.eq_on_D (K := F.K) (le m) (le (zero_mem _)) hw.marked.1 this e (g := toK g) g.2.1)

theorem lower_level {S' : F.Lev} (l : S ≤ S') (hT : T.IsDeep) {h} (hh : h ∈ ρ.cocycles A T.set)
    (H : ∀ w ∈ T.primes, w ∉ S'.primes → h (tau w) = 0) : h ∈ ρ.cocycles A S'.set := by
  refine Lines.lower (K := F.K) hh (fun g m x => by simp [hρ.unr g (inertiaOff_anti l m)]) fun w a c => ?_
  have m (S : F.Lev) : F.prime w ∈ S.primes ↔ w ∈ S.set := by
    rw [S.mem_primes, ← F.mover_smul]; exact S.isLevel.1.1.smul_mem_iff (F.mover_mem w)
  rw [← m] at a c
  exact ⟨_, (deep_of_mem hT a fun e => c (e.mem _)).marked, mt S'.mem_primes.2 c, F.prime_eq_iff.1 (F.prime_place _).symm,
    (congrArg h (Lines.inK_coe _ _)).trans (H _ a c)⟩

theorem pair_fresh (hw : Fresh w S) {h y} (hh : h ∈ ρ.cocycles A T.set) (hy : y ∈ (ρ.tate A).cocycles A S.set) :
    pair A (Tate.loc w.place h) (Tate.loc w.place y) = h (tau w) ⬝ᵥ y (frob w) := by
  obtain ⟨ψ⟩ := padicHom_nonempty (p := p) (A := A) hρ.p_mem
  have u := w.place.I_le_D.trans hw.split
  have := (hρ.isTate w.place).pair_deep (K := F.K) (loc_mem hh _) (loc_mem hy _) (τ := ⟨tau w, tau_mem hw.deep.not_wild, (tau w).2⟩)
    (φ := ⟨frob w, frob_mem w, (frob w).2⟩) hw.deep.marked u ψ
  rw [(isTau_tau hw.deep.not_wild).2 u, map_one, one_smul, md_eq_dotProduct, md_eq_dotProduct] at this
  rw [this]
  change h (tau w) ⬝ᵥ ρ.tate A (tau w) *ᵥ y (frob w) - h (frob w) ⬝ᵥ ρ.tate A (frob w) *ᵥ y (tau w) = _
  simp [(hρ.tate S.isLevel.2).unr _ (tau_off hw.notMem), hy.unr _ (tau_off hw.notMem)]

theorem exists_dual {l : F.Prime → ℕ} (hl : ∀ w ∈ S.primes, LocLe w A ρ C (l w)) :
    ∃ W ≤ (ρ.tate A).cocycles A S.set, (∀ y ∈ W, ∀ h ∈ C, ∑ w ∈ S.primes, pair A (Tate.loc w.place h) (Tate.loc w.place y) = 0) ∧
      finrank k ↥(C ⊓ ρ.cocycles A S.set) + F.d * Fintype.card ι ≤ finrank k W + ∑ w ∈ S.primes, l w := by
  choose L l1 l2 l3 l4 using fun w : S.primes => hl w w.2
  have (w : S.primes) : FiniteDimensional k (L w) :=
    have := ((hρ.isTate w.1.place).finrank_contCocycles (K := F.K)).1; Submodule.finiteDimensional_of_le (l1 w)
  have := Selmer.finite_cocycles (K := F.K) (complex F) S.isLevel hρ
  obtain ⟨M, m, hM⟩ : ∃ M : Submodule k (∀ w : S.primes, ρ.localOneCocycles A w.1.place),
      (∀ x : ∀ w : S.primes, ρ.localOneCocycles A w.1.place, (∀ w, (x w).1 ∈ L w) → x ∈ M) ∧ finrank k M ≤ ∑ w, finrank k (L w) :=
    ⟨LinearMap.range (LinearMap.piMap fun w => Submodule.inclusion (l1 w)), fun x h => ⟨fun w => ⟨_, h w⟩, rfl⟩,
      (LinearMap.finrank_range_le _).trans (finrank_pi_fintype k).le⟩
  have e := finrank_condition (K := F.K) (complex F) S.isLevel (isReps S) hρ M fun x h => m x fun w => l2 w (h w)
  generalize hW : (M.map (pairAll hρ fun w : S.primes => w.1.place)).dualCoannihilator.comap
    (locAll S.set A (fun w : S.primes => w.1.place) (ρ.tate A)) = W at e
  generalize hU : M.comap (locAll S.set A (fun w : S.primes => w.1.place) ρ) = U at e
  refine ⟨W.map (Submodule.subtype _), Submodule.map_subtype_le _ _, ?_, ?_⟩
  · rintro _ ⟨y, my, rfl⟩ h mh
    have := (Submodule.mem_dualCoannihilator _).1 (Submodule.mem_comap.1 (hW.ge my)) _
      (Submodule.mem_map_of_mem (m (fun w => ⟨_, l1 w (l3 w h mh)⟩) fun w => l3 w h mh))
    rw [pairAll_apply] at this
    rw [← Finset.sum_coe_sort]; exact this
  have a := Submodule.finrank_mono (show C ⊓ ρ.cocycles A S.set ≤ U.map (Submodule.subtype _) from
    fun h mh => ⟨⟨h, mh.2⟩, hU.le (m _ fun w => l3 w h mh.1), rfl⟩)
  have c := hM.trans (Finset.sum_le_sum fun w _ => l4 w)
  rw [Submodule.finrank_map_subtype_eq] at a ⊢
  rw [Finset.sum_add_distrib, Finset.sum_coe_sort S.primes l, Finset.sum_const, Finset.card_univ, smul_eq_mul] at c
  rw [show F.K.toSubgroup.index / 2 = F.d by rw [index_eq F]; omega] at e
  linarith

theorem cuts_count (le : S ≤ T) (hT : T.IsDeep) {Z : Type} [AddCommGroup Z] [Module k Z] (V : Submodule k Z) [FiniteDimensional k V]
    (c : Z →ₗ[k] F.G → ι → k) (hc : V.map c ≤ ρ.cocycles A T.set) {N : ℕ} (η : F.Prime → Z →ₗ[k] Fin N → k)
    (U : F.Prime → (Fin N → k) →ₗ[k] ι → k) (new : ∀ w ∈ T.primes, w ∉ S.primes → ∀ v ∈ V, c v (tau w) = U w (η w v))
    (l : F.Prime → ℕ) (hl : ∀ w ∈ S.primes, LocLe w A ρ (V.map c) (l w)) (s : Finset F.G)
    (det : ∀ y ∈ (ρ.tate A).cocycles A S.set, (∀ g ∈ s, y g = 0) →
      (∀ w ∈ T.primes, Fresh w S → ∀ a, U w a ⬝ᵥ y (frob w) = 0) → y = 0) :
    Cuts V (fun v => c v = 0 ∧ ∀ w ∈ T.primes \ S.primes, η w v = 0)
      ((∑ w ∈ S.primes, l w : ℕ) + (T.primes \ S.primes).card * N + (s.card - F.d) * Fintype.card ι) := by
  obtain ⟨S', l1, l2, hS'⟩ : ∃ S' : F.Lev, S ≤ S' ∧ S' ≤ T ∧ ∀ w, w ∈ S'.primes \ S.primes ↔ w ∈ T.primes ∧ Fresh w S := by
    refine ⟨⟨S.set ∪ {w ∈ T.set | w.D ≤ F.G}, S.isLevel.union ⟨fun g m w h => ⟨T.isLevel.1.1 g m w h.1, fun x hx => ?_⟩,
      T.isLevel.1.2.subset (Set.image_mono fun _ h => h.1)⟩⟩, fun _ => Or.inl, fun _ h => h.elim (le ·) (·.1), fun w => ?_⟩
    · have := h.2 (Place.mem_D_smul.1 hx)
      rwa [mul_mem_cancel_right m, mul_mem_cancel_left (inv_mem m)] at this
    rw [Finset.mem_sdiff, Fld.Lev.mem_primes]
    refine ⟨fun ⟨a, n⟩ => ?_, fun ⟨a, f⟩ => ⟨.inr ⟨T.mem_primes.1 a, f.split⟩, f.notMem⟩⟩
    have a := a.resolve_left (mt S.mem_primes.2 n)
    exact ⟨T.mem_primes.2 a.1, n, deep_of_mem hT (T.mem_primes.2 a.1) fun e => n (e.mem _), a.2⟩
  have s1 := primes_subset.2 l1
  have s2 := primes_subset.2 l2
  obtain ⟨W, lW, orth, fr⟩ := exists_dual hρ hl
  have := Selmer.finite_cocycles (K := F.K) (complex F) S.isLevel (hρ.tate S.isLevel.2)
  have := Submodule.finiteDimensional_of_le lW
  obtain ⟨W₀, lW₀, van, fr₀⟩ := cuts_all W s fun g => LinearMap.proj (R := k) (φ := fun _ => ι → k) g
  have low {S'} (l : S ≤ S') {v} (m : v ∈ V) (H : ∀ w ∈ T.primes \ S'.primes, η w v = 0) : c v ∈ ρ.cocycles A S'.set :=
    lower_level hρ l hT (hc ⟨v, m, rfl⟩) fun w a n => by
      rw [new w a (fun e => n (primes_subset.2 l e)) v m, H w (Finset.mem_sdiff.2 ⟨a, n⟩), map_zero]
  have key : Cuts V (fun v => ∀ w ∈ T.primes \ S.primes, η w v = 0) ((T.primes \ S.primes).card * N - finrank k W₀) := by
    let B : (F.G → ι → k) →ₗ[k] (↥(S'.primes \ S.primes) → Fin N → k) →ₗ[k] k :=
      ∑ w : ↥(S'.primes \ S.primes), (dotProductBilin k k).flip.compl₁₂ (LinearMap.proj (frob w.1)) (U w ∘ₗ LinearMap.proj w)
    have hB (y a) : B y a = ∑ w : ↥(S'.primes \ S.primes), U w (a w) ⬝ᵥ y (frob w) := by
      simp only [B, LinearMap.sum_apply]; rfl
    refine ((cuts_all V (T.primes \ S'.primes) η).trans fun V₁ a _ H =>
      cuts_rel (LinearMap.pi fun w : ↥(S'.primes \ S.primes) => η w) B W₀ (fun v m y my => ?_) fun y my e => ?_).mono (fun v _ h w m => ?_) ?_
    · have cv := low l1 (a m) (H v m)
      have e := sum_pair (K := F.K) (complex F) S'.isLevel (isReps S') (hρ.mono l1) cv (MatRep.cocycles_mono l1 (lW (lW₀ my)))
      rw [Finset.sum_coe_sort S'.primes fun w => pair A (Tate.loc w.place (c v)) (Tate.loc w.place y), ← Finset.sum_sdiff s1,
        orth y (lW₀ my) _ ⟨v, a m, rfl⟩, add_zero, ← Finset.sum_coe_sort] at e
      rw [hB, ← e]
      refine Finset.sum_congr rfl fun w _ => ?_
      obtain ⟨t, f⟩ := (hS' w).1 w.2
      rw [pair_fresh hρ f cv (lW (lW₀ my)), new w t f.notMem v (a m)]; rfl
    · refine det y (lW (lW₀ my)) (van y my) fun w t f a => ?_
      have := LinearMap.congr_fun e (Pi.single ⟨w, (hS' w).2 ⟨t, f⟩⟩ a)
      rwa [hB, Fintype.sum_eq_single ⟨w, (hS' w).2 ⟨t, f⟩⟩ fun u ne => by rw [Pi.single_eq_of_ne ne]; simp, Pi.single_eq_same] at this
    · rw [Finset.mem_sdiff] at m
      by_cases e : w ∈ S'.primes
      · exact congrFun h.2 ⟨w, Finset.mem_sdiff.2 ⟨e, m.2⟩⟩
      · exact h.1 w (Finset.mem_sdiff.2 ⟨m.1, e⟩)
    · have : (T.primes \ S.primes).card = (T.primes \ S'.primes).card + (S'.primes \ S.primes).card := by
        have := Finset.card_sdiff_add_card_eq_card s1
        have := Finset.card_sdiff_add_card_eq_card s2
        have := Finset.card_sdiff_add_card_eq_card (s1.trans s2)
        omega
      rw [this, finrank_fin_fun, finrank_pi_fintype, finrank_fin_fun, Finset.sum_const, Finset.card_univ, Fintype.card_coe, smul_eq_mul]
      push_cast; linarith
  refine (key.trans fun V₁ a _ H => cuts_sub c (V.map c ⊓ ρ.cocycles A S.set) fun v m =>
    ⟨⟨v, a m, rfl⟩, low le_rfl (a m) (H v m)⟩).mono (fun _ _ => And.symm) ?_
  rw [finrank_fintype_fun_eq_card] at fr₀
  generalize ∑ w ∈ S.primes, l w = x at fr
  zify at fr; linarith

end ArtinAllFields.Gal.NonSpan
