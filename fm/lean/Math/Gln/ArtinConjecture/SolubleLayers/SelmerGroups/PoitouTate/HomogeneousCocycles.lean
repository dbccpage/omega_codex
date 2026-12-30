import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.PoitouTate.Basic
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Cohomology.LowDegrees

set_option linter.unusedSectionVars false

namespace ArtinSoluble.PoitouTate₃.Hom
open DiscreteCohomology (Fn dF Through dF_map dF_natural)

variable {G M M' ι κ : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [AddCommGroup M] [AddCommGroup M'] {k : ℕ} (ρ : G → M →+ M) (H : Subgroup G)

def Ch : AddSubgroup (Fn G M k) where
  carrier := {f | (∃ U : OpenNormalSubgroup G, Through U.toSubgroup f) ∧ ∀ g ∈ H, ∀ x, (f fun i => g * x i) = ρ g (f x)}
  zero_mem' := ⟨⟨default, .zero⟩, by simp⟩
  add_mem' := fun ⟨⟨U, a⟩, a'⟩ ⟨⟨V, b⟩, b'⟩ =>
    ⟨⟨U ⊓ V, (a.anti fun _ h => And.left h).add (b.anti fun _ h => And.right h)⟩, fun g hg x => by simp [a' g hg, b' g hg]⟩
  neg_mem' := fun ⟨⟨U, a⟩, a'⟩ => ⟨⟨U, a.comp Neg.neg⟩, fun g hg x => by simp [a' g hg]⟩

def HomogeneousCocycles : AddSubgroup (Fn G M 3) := Ch ρ H ⊓ dF.ker
def HomogeneousCoboundaries : AddSubgroup (Fn G M 3) := (Ch ρ H).map dF

def inh (f : Fn G M 3) (a b : G) : M := f ![1, a, a * b]

def tr (g : G) : Fn G M k →+ Fn G M k := .mk' (fun f x => ρ g (f fun i => g⁻¹ * x i)) fun _ _ => by ext; simp

theorem tr_apply (g : G) (f : Fn G M k) (x) : tr ρ g f x = ρ g (f fun i => g⁻¹ * x i) := rfl

def TransversalNorm [Fintype ι] (t : ι → G) : Fn G M k →+ Fn G M k := ∑ i, tr ρ (t i)

theorem norm_eq_sum_tr [Fintype ι] (t : ι → G) (f : Fn G M k) : TransversalNorm ρ t f = ∑ i, tr ρ (t i) f := by simp [TransversalNorm]

def Eqv (ρ' : G → M' →+ M') (φ : M →+ M') : Prop := ∀ g ∈ H, ∀ m, φ (ρ g m) = ρ' g (φ m)

variable {ρ H} {V P : Subgroup G} {ρ' : G → M' →+ M'} {φ : M →+ M'} {f : Fn G M 3} {b : Fn G M k}

theorem comp_mem_homogeneousCochains (h : b ∈ Ch ρ H) (e : Eqv ρ H ρ' φ) : φ ∘ b ∈ Ch ρ' H :=
  ⟨h.1.imp fun _ a => a.comp φ, fun g hg x => by simp [h.2 g hg, e g hg]⟩

theorem comp_mem_homogeneousCocycles (h : f ∈ HomogeneousCocycles ρ H) (e : Eqv ρ H ρ' φ) : φ ∘ f ∈ HomogeneousCocycles ρ' H :=
  ⟨comp_mem_homogeneousCochains h.1 e, (dF_map φ f).trans (by rw [show dF f = 0 from h.2]; ext; simp)⟩

theorem homogeneousCoboundary_map (h : f ∈ HomogeneousCoboundaries ρ H) (e : Eqv ρ H ρ' φ) : φ ∘ f ∈ HomogeneousCoboundaries ρ' H := by
  obtain ⟨b, hb, rfl⟩ := h
  exact ⟨_, comp_mem_homogeneousCochains hb e, dF_map φ b⟩

theorem mem_homogeneousCocycles_of_comp (h : φ ∘ f ∈ HomogeneousCocycles ρ' H) (e : Eqv ρ H ρ' φ) (i : Function.Injective φ) : f ∈ HomogeneousCocycles ρ H :=
  ⟨⟨h.1.1.imp fun _ a x y s => i (a x y s), fun g hg x => i ((h.1.2 g hg x).trans (e g hg _).symm)⟩,
    funext fun x => i ((congrFun ((dF_map φ f).symm.trans h.2) x).trans φ.map_zero.symm)⟩

theorem homogeneousCocycles_anti (h : f ∈ HomogeneousCocycles ρ H) (l : V ≤ H) : f ∈ HomogeneousCocycles ρ V := ⟨⟨h.1.1, fun g hg => h.1.2 g (l hg)⟩, h.2⟩

section Compare
variable (a : IsAct ρ H)

def rep : Representation ℤ H M where
  toFun g := (ρ g).toIntLinearMap
  map_one' := LinearMap.ext a.one
  map_mul' g h := LinearMap.ext (a.mul g g.2 h h.2)

theorem smooth (s : IsContinuousCochain1 ρ) : DiscreteCohomology.Smooth (rep a) := fun m => s.imp fun N h g hg => by
  change ρ g m = m
  rw [← one_mul (g : G), h 1 g hg, a.one]

theorem mem_homogeneousCochains_iff {b : Fn G M (k + 1)} : b ∈ Ch ρ H ↔ DiscreteCohomology.IsCochain (rep a) ⊤ ⊥ b :=
  ⟨fun h => ⟨h.1, fun g _ => h.2 g g.2, .of_le_bot _ inf_le_right, by simp⟩,
    fun h => ⟨h.1, fun g hg => h.2 ⟨g, hg⟩ trivial⟩⟩

include a

theorem homogeneousCocycle_of_coboundary (h : f ∈ HomogeneousCoboundaries ρ H) : f ∈ HomogeneousCocycles ρ H := by
  obtain ⟨b, hb, rfl⟩ := h
  exact ⟨(mem_homogeneousCochains_iff a).2 ((mem_homogeneousCochains_iff a).1 hb).d, DiscreteCohomology.dF_dF b⟩

omit a in
theorem through_eq {U : OpenNormalSubgroup G} (h : Through U.toSubgroup b) {x y : Fin k → G}
    (e : ∀ i, (y i : G ⧸ U.toSubgroup) = x i) : b y = b x :=
  h x y fun i => by rw [← div_eq_mul_inv]; exact QuotientGroup.eq_iff_div_mem.1 (e i)

theorem twoCocycle_inhomogeneous (h : f ∈ HomogeneousCocycles ρ H) : Z2 ρ H (inh f) := by
  refine ⟨h.1.1.imp fun U t => rightInvariantTwoCochain_of_quotient fun x x' y y' e e' => through_eq t fun i => ?_, fun x hx y hy z hz => ?_⟩
  · fin_cases i <;> simp [e, e']
  · have : inh f (x * y) z + inh f x y = ρ x (inh f y z) + inh f x (y * z) :=
      (((mem_homogeneousCochains_iff a).1 h.1).inhomogeneousTwoCochain_mem h.2).2 ⟨x, hx⟩ ⟨y, hy⟩ ⟨z, hz⟩ trivial trivial trivial
    rw [← sub_eq_zero.2 this.symm, d2]; abel

theorem exists_homogeneousCocycle (s : IsContinuousCochain1 ρ) {c} (z : Z2 ρ H c) : ∃ f ∈ HomogeneousCocycles ρ H, ∀ x ∈ H, ∀ y ∈ H, inh f x y = c x y := by
  have : (fun x y : H => c x y) ∈ DiscreteCohomology.Z2 (rep a) ⊤ := by
    refine ⟨z.sm.imp fun N h x y u v _ _ _ _ hu hv => ?_, fun x y w _ _ _ => ?_⟩
    · exact (h.2 _ y v hv).trans (congrFun (h.1 x u hu) y)
    · change c (x * y) w + c x y = ρ x (c y w) + c x (y * w)
      rw [eq_comm, ← sub_eq_zero, ← z.cyc x x.2 y y.2 w w.2, d2]; abel
  obtain ⟨f, h1, h2, -⟩ := DiscreteCohomology.exists_of_Z2 this (smooth a s)
  exact ⟨f.1, ⟨(mem_homogeneousCochains_iff a).2 f.2, congrArg Subtype.val h1⟩, fun x hx y hy => h2 ⟨x, hx⟩ ⟨y, hy⟩ trivial trivial⟩

theorem homogeneousCoboundary_iff (s : IsContinuousCochain1 ρ) (h : f ∈ HomogeneousCocycles ρ H) : f ∈ HomogeneousCoboundaries ρ H ↔ IsContinuousCoboundary2 ρ H (inh f) := by
  constructor
  · rintro ⟨b, hb, rfl⟩
    refine ⟨fun x => b ![1, x], hb.1.imp fun U t => rightInvariantOneCochain_of_quotient fun x y e => through_eq t fun i => ?_, fun x hx y _ => ?_⟩
    · fin_cases i <;> simp [e]
    · have : (fun i => x * ![1, y] i) = ![x, x * y] := by ext i; fin_cases i <;> simp
      simp only [d1, ← hb.2 x hx, this, inh, DiscreteCohomology.dF_cons, DiscreteCohomology.dF_nil]; abel
  · rintro ⟨u, u1, u2⟩
    obtain ⟨b, hb⟩ := (DiscreteCohomology.mem_B_two_iff (H := ⊤) (smooth a s) (c := ⟨f, (mem_homogeneousCochains_iff a).1 h.1⟩) (Subtype.ext h.2)).2
      ⟨fun x => u x, u1.imp fun N h x v _ _ hv => h x v hv, fun x y _ _ => u2 x x.2 y y.2⟩
    exact ⟨b.1, (mem_homogeneousCochains_iff a).2 b.2, congrArg Subtype.val hb⟩

theorem homogeneousCoboundary_lift (s : IsContinuousCochain1 ρ) (a' : IsAct ρ' H) (e : Eqv ρ H ρ' φ) (o : Function.Surjective φ) {f' : Fn G M' 3}
    (h : f' ∈ HomogeneousCoboundaries ρ' H) : ∃ f ∈ HomogeneousCoboundaries ρ H, φ ∘ f = f' := by
  obtain ⟨b', hb, rfl⟩ := h
  obtain ⟨b, hb⟩ := DiscreteCohomology.exists_cochain_lift₂ (ρ := rep a) (ρ' := rep a') (H := ⊤) (N := ⊥) (q := φ.toIntLinearMap) (n := 1)
    (fun g _ => e g g.2) (smooth a s) DiscreteCohomology.trivialOn_bot ⟨b', (mem_homogeneousCochains_iff a').1 hb⟩ fun _ => o _
  exact ⟨_, ⟨b.1, (mem_homogeneousCochains_iff a).2 b.2, rfl⟩, (dF_map φ b.1).symm.trans (congrArg (fun x => dF x.1) hb)⟩

end Compare

structure IsTr (V H : Subgroup G) (t : ι → G) : Prop where
  mem : ∀ i, t i ∈ H
  uniq : ∀ h ∈ H, ∃! i, (t i)⁻¹ * h ∈ V

variable {t : ι → G} {s : κ → G} {g : G}

theorem isTr_out (V H : Subgroup G) : IsTr V H fun i : H ⧸ V.subgroupOf H => (i.out : G) := by
  refine ⟨fun i => i.out.2, fun h hh => ?_⟩
  have : ∀ i : H ⧸ V.subgroupOf H, (i.out : G)⁻¹ * h ∈ V ↔ i = (⟨h, hh⟩ : H) := fun i => by
    conv_rhs => rw [← QuotientGroup.out_eq' i, QuotientGroup.eq]
    rfl
  simp [this]

theorem IsTr.equiv (h : IsTr V H t) (h' : IsTr V H s) : ∃ e : ι ≃ κ, ∀ i, (s (e i))⁻¹ * t i ∈ V := by
  choose e e1 e2 using fun i => h'.uniq _ (h.mem i)
  choose d d1 d2 using fun i => h.uniq _ (h'.mem i)
  exact ⟨⟨e, d, fun i => (d2 _ i (by simpa using V.inv_mem (e1 i))).symm,
    fun i => (e2 _ i (by simpa using V.inv_mem (d1 i))).symm⟩, e1⟩

theorem IsTr.left (h : IsTr V H t) (hg : g ∈ H) : IsTr V H fun i => g * t i :=
  ⟨fun i => mul_mem hg (h.mem i), fun x hx => by simpa [mul_assoc] using h.uniq _ (mul_mem (inv_mem hg) hx)⟩

theorem IsTr.right (h : IsTr V H t) (hg : g ∈ H) (n : ∀ x, g * x * g⁻¹ ∈ V ↔ x ∈ V) : IsTr V H fun i => t i * g :=
  ⟨fun i => mul_mem (h.mem i) hg, fun x hx => (existsUnique_congr fun i => by rw [← n]; simp [mul_assoc]).2
    (h.uniq _ (mul_mem hx (inv_mem hg)))⟩

theorem IsTr.mul (h : IsTr P H s) (h' : IsTr V P t) (l : V ≤ P) (l' : P ≤ H) : IsTr V H fun i : κ × ι => s i.1 * t i.2 := by
  refine ⟨fun i => mul_mem (h.mem _) (l' (h'.mem _)), fun x hx => ?_⟩
  obtain ⟨i, i1, i2⟩ := h.uniq x hx
  obtain ⟨j, j1, j2⟩ := h'.uniq _ i1
  refine ⟨(i, j), by simpa [mul_assoc] using j1, fun ⟨i', j'⟩ e => ?_⟩
  obtain rfl := i2 i' (by simpa [mul_assoc] using mul_mem (h'.mem j') (l e))
  rw [j2 j' (by simpa [mul_assoc] using e)]

theorem tr_mul (a : IsAct ρ H) {g h} (hg : g ∈ H) (hh : h ∈ H) : tr ρ (g * h) b = tr ρ g (tr ρ h b) := by
  ext x; simp [tr_apply, a.mul g hg h hh, mul_assoc]

theorem tr_self (h : b ∈ Ch ρ H) (hg : g ∈ H) : tr ρ g b = b := by ext x; simp [tr_apply, ← h.2 g hg]

theorem mem_homogeneousCochains_of_tr (s : ∃ U : OpenNormalSubgroup G, Through U.toSubgroup b) (h : ∀ g ∈ H, tr ρ g b = b) : b ∈ Ch ρ H :=
  ⟨s, fun g hg x => by simpa [tr_apply] using (congrFun (h g hg) fun i => g * x i).symm⟩

theorem through_tr {U : OpenNormalSubgroup G} (h : Through U.toSubgroup b) : Through U.toSubgroup (tr ρ g b) :=
  h.conj (ρ g) g fun ν hν => U.isNormal'.conj_mem' ν hν g

theorem dF_tr : dF (tr ρ g b) = tr ρ g (dF b) := dF_natural (ρ g) (g⁻¹ * ·) b

theorem tr_mem_homogeneousCocycles (a : IsAct ρ H) (l : V ≤ H) (hg : g ∈ H) (n : ∀ x, g * x * g⁻¹ ∈ V ↔ x ∈ V) (h : f ∈ HomogeneousCocycles ρ V) :
    tr ρ g f ∈ HomogeneousCocycles ρ V := by
  refine ⟨mem_homogeneousCochains_of_tr (h.1.1.imp fun _ => through_tr) fun v hv => ?_, dF_tr.trans (by rw [show dF f = 0 from h.2, map_zero])⟩
  have m : g⁻¹ * (v * g) ∈ V := (n _).1 (by simpa)
  rw [← tr_mul a (l hv) hg, ← mul_inv_cancel_left g (v * g), tr_mul a hg (l m), tr_self h.1 m]

variable [Fintype ι] [Fintype κ]

theorem dF_norm : dF (TransversalNorm ρ t b) = TransversalNorm ρ t (dF b) := by simp [norm_eq_sum_tr, dF_tr]

theorem IsTr.comp_norm_of_equivariant (h : IsTr V H t) (e : Eqv ρ H ρ' φ) : φ ∘ TransversalNorm ρ t b = TransversalNorm ρ' t (φ ∘ b) := by
  ext x; simp [norm_eq_sum_tr, tr_apply, e _ (h.mem _)]

theorem IsTr.norm_eq_relIndex_smul (h : IsTr V H t) (hb : b ∈ Ch ρ H) : TransversalNorm ρ t b = V.relIndex H • b := by
  obtain ⟨e, -⟩ := h.equiv (isTr_out V H)
  simp only [norm_eq_sum_tr, tr_self hb (h.mem _), Finset.sum_const, Finset.card_univ]
  rw [← Nat.card_eq_fintype_card, Nat.card_congr e]; rfl

variable (h : IsTr V H t) (a : IsAct ρ H) (l : V ≤ H)
include h a l

theorem IsTr.norm_eq_of_transversal (h' : IsTr V H s) (hb : b ∈ Ch ρ V) : TransversalNorm ρ t b = TransversalNorm ρ s b := by
  obtain ⟨e, he⟩ := h.equiv h'
  rw [norm_eq_sum_tr, norm_eq_sum_tr]
  refine Fintype.sum_equiv e _ _ fun i => ?_
  rw [← mul_inv_cancel_left (s (e i)) (t i), tr_mul a (h'.mem _) (l (he i)), tr_self hb (he i)]

theorem IsTr.ch (hb : b ∈ Ch ρ V) : TransversalNorm ρ t b ∈ Ch ρ H := by
  refine mem_homogeneousCochains_of_tr (hb.1.imp fun U u x y e => ?_) fun g hg => ?_
  · simp only [norm_eq_sum_tr, Finset.sum_apply, through_tr u x y e]
  · conv_rhs => rw [h.norm_eq_of_transversal a l (h.left hg) hb]
    simp only [norm_eq_sum_tr, map_sum, tr_mul a hg (h.mem _)]

theorem IsTr.hz (hf : f ∈ HomogeneousCocycles ρ V) : TransversalNorm ρ t f ∈ HomogeneousCocycles ρ H :=
  ⟨h.ch a l hf.1, dF_norm.trans (by rw [show dF f = 0 from hf.2, map_zero])⟩

theorem IsTr.hb (hf : f ∈ HomogeneousCoboundaries ρ V) : TransversalNorm ρ t f ∈ HomogeneousCoboundaries ρ H := by
  obtain ⟨b, hb, rfl⟩ := hf
  exact ⟨_, h.ch a l hb, dF_norm⟩

end ArtinSoluble.PoitouTate₃.Hom
