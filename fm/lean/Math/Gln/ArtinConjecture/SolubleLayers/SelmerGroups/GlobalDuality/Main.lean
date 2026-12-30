import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.GlobalDuality.WithinOneLevel
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.GlobalDuality.ClassicalLemmas
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.GlobalDuality.HilbertClassField
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.PoitouTate.GreenbergWiles.Levels
import Gln.ArtinConjecture.SolubleLayers.ClassicalTheorems.LocalDuality
noncomputable section
namespace ArtinSoluble.PoitouTate₃.GreenbergWiles₃.Glob
open Function Filter
set_option linter.unusedSectionVars false
variable {p : ℕ} [hp : Fact p.Prime] {ι X M M' A : Type} [Fintype ι] [AddCommGroup M] [AddCommGroup M'] [AddCommGroup A]
  {ρ : GQ → M →+ M} {ρ' : GQ → M' →+ M'} {B : M →+ M' →+ A} {U : Subgroup GQ} {J : Set GQ} {v : ι → QPlace}
  {inv : Subgroup GQ → QPlace → InvMap GQ}

theorem isOpen_map {L : Subgroup U} (hU : IsOpen (U : Set GQ)) (h : ∀ᶠ j in fil U J, j ∈ L) : IsOpen (L.map U.subtype : Set GQ) := by
  obtain ⟨N, hN⟩ := (ev_fil.1 h).1
  exact Subgroup.isOpen_mono (H₁ := U ⊓ N.toSubgroup) (fun g hg => ⟨⟨g, hg.1⟩, hN _ hg.2, rfl⟩) (hU.inter N.isOpen')

theorem arith (hv : ALevel p U v) : Arith p (fil U (InertiaOutsidePlaces U v)) (dec U v) where
  factor := factor
  deg L hL i := by
    obtain ⟨W, oW, iW, _, ⟨gD, g, gL, rfl⟩, h⟩ := exists_local_degree p (isOpen_map hv.isOpen hL) (v i)
    obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one oW W.one_mem
    exact ⟨W.subgroupOf U, ev_fil.2 ⟨⟨N, fun _ h => hN h⟩, fun g ⟨_, w, out, hg⟩ =>
      iW w (fun e => let ⟨i, g, m, e⟩ := hv.over_p w e; out i g m e) hg⟩, g, ⟨gD, gL⟩, h⟩
  hilb L nL hL := by
    obtain ⟨V, oV, h⟩ := hilbert_finite (isOpen_map hv.isOpen hL)
    obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one oV V.one_mem
    refine ev_fil.2 ⟨⟨N, fun g hg W le hW comm loc => ?_⟩, fun g hg W _ hW _ _ => (ev_fil.1 hW).2 g hg⟩
    refine (Subgroup.mem_map_iff_mem U.subtype_injective).1 (h _ (isOpen_map hv.isOpen hW) (Subgroup.map_mono le) ?_ ?_ (hN hg))
    · rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩; exact ⟨_, comm a ha b hb, rfl⟩
    rintro w _ ⟨yI, y, yL, rfl⟩
    refine ⟨y, by_contra fun no => no ((ev_fil.1 hW).2 y ⟨y.2, w, ?_, yI⟩), rfl⟩
    rintro i x hx rfl
    lift x to U using hx
    have := loc i (x⁻¹ * y * x) ⟨(v i).I_le_D (QPlace.mem_I_smul.1 yI), nL.conj_mem' y yL x⟩ x
    exact no (by simpa [mul_assoc] using this)

open Classical in
variable (U) in
def ret (g : GQ) : U := if h : g ∈ U then ⟨g, h⟩ else 1
@[simp] theorem ret_coe (g : U) : ret U g = g := dif_pos g.2
@[simp] theorem ret_mul (g h : U) : ret U (g * h) = g * h := ret_coe (g * h)

theorem ret_fac {f : U → X} {j : U} (h : ∀ a, f (a * j) = f a) (a : GQ) : f (ret U (a * j)) = f (ret U a) := by
  by_cases ha : a ∈ U
  · lift a to U using ha; simp [h]
  · simp [ret, ha, mul_mem_cancel_right j.2]

theorem isContinuousCochain1_ret (hU : IsOpen (U : Set GQ)) {f : U → X} (h : IsLevelCochain1 (fil U J) f) : IsContinuousCochain1 fun a => f (ret U a) := by
  obtain ⟨N, hN⟩ := (ev_fil.1 h).1
  obtain ⟨V, hV⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one hU U.one_mem
  exact ⟨N ⊓ V, fun a j hj => ret_fac (hN ⟨j, hV hj.2⟩ hj.1) a⟩

theorem isContinuousCochain2_ret (hU : IsOpen (U : Set GQ)) {c : U → U → X} (h : IsLevelCochain2 (fil U J) c) : IsContinuousCochain2 fun a b => c (ret U a) (ret U b) := by
  obtain ⟨N, hN⟩ := isContinuousCochain1_ret hU (J := J) (f := fun a b => (c a b, c b a)) (Eventually.mono h fun j h => by simp only [h, implies_true])
  exact ⟨N, fun a j hj => funext fun b => congr(($(hN a j hj) (ret U b)).1), fun a b j hj => congr(($(hN b j hj) (ret U a)).2)⟩

theorem z2_ret (hU : IsOpen (U : Set GQ)) {H : Subgroup GQ} {c} (h : c ∈ LevelTwoCocycles (fil U J) (res U ρ) (H.subgroupOf U)) :
    Z2 ρ (H ⊓ U) fun a b => c (ret U a) (ret U b) := ⟨isContinuousCochain2_ret hU h.1, by
  rintro a ⟨ha, ha'⟩ b ⟨hb, hb'⟩ e ⟨he, he'⟩
  lift a to U using ha'; lift b to U using hb'; lift e to U using he'
  simpa [d2] using h.2 a ha b hb e he⟩

variable (p U v inv) in
structure Counted (d : Arch U) : Prop where
  ctx : ∀ {A : Type} [AddCommGroup A] [Finite A] [IsAddCyclic A], IsTorsionKilledByPow p A →
    Ctx p d (fil U (InertiaOutsidePlaces U v)) (dec U v) (res U (tw (ratCyclotomicCharacter p) A))
  one : ∀ {M M' A : Type} [AddCommGroup M] [AddCommGroup M'] [AddCommGroup A] {ρ ρ'} {B : M →+ M' →+ A},
    IsDual (ratCyclotomicCharacter p) U ρ ρ' B → Triv ρ (InertiaOutsidePlaces U v) → Ineq d (fil U (InertiaOutsidePlaces U v)) (dec U v) (res U ρ) (res U ρ') →
    Ineq d (fil U (InertiaOutsidePlaces U v)) (dec U v) (res U ρ') (res U ρ) → ∀ x : ι → GQ → M, (∀ i, Z1 ρ ((v i).D ⊓ U) (x i)) →
    (∀ h', Z1 ρ' U h' → (∀ j ∈ InertiaOutsidePlaces U v, h' j = 0) → ∑ i, inv U (v i) A (cupOneOne B (x i) h') = 0) →
    ∃ h, Z1 ρ U h ∧ (∀ j ∈ InertiaOutsidePlaces U v, h j = 0) ∧ ∀ i, OneCoboundary ρ ((v i).D ⊓ U) (h - x i)

variable (b : IsBrauer p inv) (hv : ALevel p U v) {d : Arch U} (C : Counted p U v inv d)
include b hv C

theorem recip [Finite A] [IsAddCyclic A] (t : IsTorsionKilledByPow p A) : Recip d (fil U (InertiaOutsidePlaces U v)) (dec U v) (res U (tw (ratCyclotomicCharacter p) A))
    fun i c => inv U (v i) A fun a b => c (ret U a) (ret U b) where
  add i _ hc _ he := (b.loc U hv.isOpen (v i)).add t (z2_ret hv.isOpen hc) (z2_ret hv.isOpen he)
  eq i _ hc _ he u lu h := (b.loc U hv.isOpen (v i)).eq_of_bd t (z2_ret hv.isOpen hc) (z2_ret hv.isOpen he) ⟨_, isContinuousCochain1_ret hv.isOpen lu, by
    rintro x ⟨hx, hx'⟩ y ⟨hy, hy'⟩
    lift x to U using hx'; lift y to U using hy'
    simpa [d1] using h x hx y hy⟩
  sum c hc := b.sum_level hv t ((z2_ret (H := ⊤) hv.isOpen hc).mono (le_inf le_top le_rfl)) fun x hx y hy j hj => by
    lift x to U using hx; lift y to U using hy; lift j to U using hj.1
    simpa using (ev_fil.1 hc.1).2 j hj x y
  one {M M' _ _ σ σ' B} du i₁ i₂ x lx cx orth := by
    obtain ⟨ρ, ρ', du', tr, rfl, rfl⟩ := du.exists_isDual t fun _ h => h.1
    have z : ∀ i, Z1 ρ ((v i).D ⊓ U) fun g => x i (ret U g) := fun i => ⟨isContinuousCochain1_ret hv.isOpen (lx i), by
      rintro g ⟨hg, hg'⟩ y ⟨hy, hy'⟩
      lift g to U using hg'; lift y to U using hy'
      simpa using cx i g hg y hy⟩
    obtain ⟨h, hh, hJ, bd⟩ := C.one du' tr i₁ i₂ _ z fun h' z' hJ => by
      have m := res_mem du'.right.act.one z' hJ
      refine (Finset.sum_congr rfl fun i _ => ?_).trans (orth _ m)
      refine (b.loc U hv.isOpen (v i)).congr t ((z i).cup (z'.mono inf_le_right) fun g hg => du'.equiv g hg.2)
        (z2_ret hv.isOpen ⟨(lx i).fst.comp₂ ((isLevelCochain1_of_mem_cocycles m).act du.right) (B · ·), fun a ha b hb g _ => ?_⟩) ?_
      · simp only [d2, ← du.equiv, cx i a ha b hb, m.1, du.right.mul, map_add, AddMonoidHom.add_apply]; abel
      rintro g ⟨-, hg : g ∈ U⟩ y ⟨-, hy : y ∈ U⟩
      rw [z'.cup_eq hg hy]
      simp [ret, hg, hy]
    exact ⟨_, res_mem du'.left.act.one hh hJ, fun i => (bd i).imp fun m e g hg => by simpa using e g ⟨hg, g.2⟩⟩

omit b C in
theorem nonempty_level : Nonempty ι :=
  let ⟨w, e⟩ := QPlace.exists_char_eq hp.out; (hv.over_p w e).nonempty

theorem ineq_all (du : IsDual (ratCyclotomicCharacter p) U ρ ρ' B) (tr : Triv ρ (InertiaOutsidePlaces U v)) :
    Ineq d (fil U (InertiaOutsidePlaces U v)) (dec U v) (res U ρ) (res U ρ') :=
  have := du.finiteA; have := du.cyclic; have := nonempty_level hv
  ineq (C.ctx du.tors) (arith hv) (recip b hv C du.tors) (dual_res du tr (out_eps hv)).flip

theorem globalDuality : GlobalDuality (ratCyclotomicCharacter p) U (InertiaOutsidePlaces U v) (fun i => (v i).D ⊓ U) fun i => inv U (v i) where
  sum t _ := b.sum_level hv t
  one du tr := C.one du tr (ineq_all b hv C du tr) (ineq_all b hv C du.flip (triv_dual du tr (out_eps hv)))
  two du tr := two_of_dual (fun i => ClassicalResults.localDuality b.loc b.res U hv.isOpen (v i)) (fun _ => inf_le_right) du fun z hz orth => by
    have := du.finiteA; have := du.cyclic; have := nonempty_level hv
    obtain ⟨y, y₁, y₂⟩ := two (C.ctx du.tors) (arith hv) (recip b hv C du.tors) (dual_res du tr (out_eps hv)) z
      (fun i g hg => hz i g ⟨hg, g.2⟩) fun c hc =>
      orth _ ((z2_ret (H := ⊤) hv.isOpen hc).mono (le_inf le_top le_rfl)) fun x hx y hy j hj => by
        lift x to U using hx; lift y to U using hy; lift j to U using hj.1
        simpa using (ev_fil.1 hc.1).2 j hj x y
    exact ⟨y, fun g hg => y₁ ⟨g, hg⟩, y₂⟩

omit hv C in
theorem isInvSystem {d : ∀ U : Subgroup GQ, Arch U}
    (C : ∀ {U : Subgroup GQ} {ι : Type} [Fintype ι] {v : ι → QPlace}, ALevel p U v → Counted p U v inv (d U)) :
    IsInvSystem p inv := ⟨ClassicalResults.localDuality b.loc b.res, b.res, b.tame, fun hv => globalDuality b hv.any (C hv.any)⟩

end ArtinSoluble.PoitouTate₃.GreenbergWiles₃.Glob
