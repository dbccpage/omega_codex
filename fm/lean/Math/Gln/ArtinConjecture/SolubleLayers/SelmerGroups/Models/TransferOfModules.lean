import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Models.Limits
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Models.Solutions

open Function Filter IsLocalRing

namespace ArtinSoluble.Model

open Net

variable {A E G I X Y m n : Type} [CommRing A] [Ring E] [Algebra A E] [AddCommGroup X] [Module E X] [Module A X]
  [IsScalarTower A E X] [AddCommGroup Y] [Module E Y] [Fintype n] [Group G]

variable (X) in
def act (r : G →* E) : Representation ℤ G X := (Module.toModuleEnd ℤ X (S := E)).toMonoidHom.comp r

@[simp] theorem act_apply (r : G →* E) (g : G) (x : X) : act X r g x = r g • x := rfl

theorem act_alg (r : G →* E) (c : MonoidAlgebra ℤ G) (x : X) :
    (act X r).asAlgebraHom c x = MonoidAlgebra.lift ℤ E G r c • x := by
  induction c using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb => simp [ha, hb, add_smul]
  | single g c => rw [Representation.asAlgebraHom_single, MonoidAlgebra.lift_single, smul_assoc]; rfl

theorem mulVec_comp₂ (f : X →ₗ[E] Y) (D : Matrix m n E) (x : n → X) : mvec D (f ∘ x) = f ∘ mvec D x := by
  ext; simp [mvec]

theorem mulVec_sub_apply (D : Matrix m n E) (x y : n → X) (i : m) : mvec D (x - y) i = mvec D x i - mvec D y i := by
  simp [mvec, smul_sub]

variable [TopologicalSpace G] {e : Eqns G I} {r : G →* E} {D : Matrix m n E} {u : Matrix I n E}

variable (A e r D u X) in
def Good : Prop := Set.BijOn (mvec u) {x : n → X | mvec D x = 0} {b | e.Sol A (fun g => act X r g) b}

theorem good_of_fg [IsNoetherianRing A] (he : e.Bounded) (h : ∀ N : Submodule E X, N.FG → Good A N e r D u) :
    Good A X e r D u := by
  have z : ∀ (N : Submodule E X) (y : n → N), mvec D (N.subtype ∘ y) = 0 ↔ mvec D y = 0 := fun N y => by
    rw [mulVec_comp₂]; exact N.injective_subtype.comp_left.eq_iff' rfl
  have k : ∀ x x' : n → X, ∃ N : Submodule E X, N.FG ∧ ∃ y y', N.subtype ∘ y = x ∧ N.subtype ∘ y' = x' := fun x x' =>
    ⟨_, Submodule.fg_span (Set.finite_range (Sum.elim x x')), fun j => ⟨x j, Submodule.subset_span ⟨.inl j, rfl⟩⟩,
      fun j => ⟨x' j, Submodule.subset_span ⟨.inr j, rfl⟩⟩, rfl, rfl⟩
  refine ⟨fun x hx => ?_, fun x hx x' hx' a => ?_, fun b hb => ?_⟩
  · obtain ⟨N, hN, y, -, rfl, -⟩ := k x x
    rw [mulVec_comp₂]
    exact Eqns.Sol.map (e := e) (A := A) (a := fun g => act N r g) (a' := fun g => act X r g) (b := mvec u y)
      ((h N hN).mapsTo ((z N y).1 hx)) (N.subtype.restrictScalars A) fun _ _ => rfl
  · obtain ⟨N, hN, y, y', rfl, rfl⟩ := k x x'
    rw [mulVec_comp₂, mulVec_comp₂] at a
    rw [(h N hN).injOn ((z N y).1 hx) ((z N y').1 hx') (N.injective_subtype.comp_left a)]
  · obtain ⟨P, hP, fP, T, fT, he⟩ := he
    rw [Set.mem_setOf_eq] at hb
    have := fP.to_subtype
    choose M fM mM _ using fun γ : P => hb.2 γ (hP γ.2)
    let N : Submodule E X := (⨆ γ, Submodule.span E (M γ)) ⊔ Submodule.span E (b '' T)
    have hN : N.FG := (Submodule.fg_iSup _ fun γ => (fM γ).span).sup (Submodule.fg_span (fT.image b))
    have := he (X ⧸ N) A (act _ r) _ (Eqns.Sol.map hb (N.mkQ.restrictScalars A) fun _ _ => rfl)
      (fun γ hγ g => (Submodule.Quotient.mk_eq_zero N).2
        (Submodule.mem_sup_left (Submodule.mem_iSup_of_mem ⟨γ, hγ⟩ (Submodule.subset_span (mM ⟨γ, hγ⟩ g)))))
      fun t ht => (Submodule.Quotient.mk_eq_zero N).2 (Submodule.mem_sup_right (Submodule.subset_span ⟨t, ht, rfl⟩))
    obtain ⟨y, h1, h2⟩ := (h N hN).surjOn (a := fun t => ⟨b t, (Submodule.Quotient.mk_eq_zero N).1 (congrFun this t)⟩)
      (by rw [Set.mem_setOf_eq]; exact .comap (N.subtype.restrictScalars A) N.injective_subtype hb fun _ _ => rfl)
    exact ⟨N.subtype ∘ y, (z N y).2 h1, by rw [mulVec_comp₂, h2]; rfl⟩

variable {p : ℕ} {H : Subgroup G} [Fintype m] {D' : Stage H → Matrix m n (MonoidAlgebra ℤ G)}
  {u' : Stage H → I → n → MonoidAlgebra ℤ G}

variable (H) in
noncomputable def toNet : G →* Stage H → MonoidAlgebra ℤ G := (Pi.constMonoidHom _ _).comp (MonoidAlgebra.of ℤ G)

theorem act_toNet [Module (Stage H → MonoidAlgebra ℤ G) X] (c : MonoidAlgebra ℤ G) (x : X) :
    (act X (toNet H)).asAlgebraHom c x = (fun _ : Stage H => c) • x := by
  have : (act X (toNet H)).asAlgebraHom.toRingHom = (Module.toModuleEnd ℤ X).comp (Pi.constRingHom (Stage H) _) :=
    MonoidAlgebra.ringHom_ext' (Subsingleton.elim _ _) (MonoidHom.ext fun g => (act X (toNet H)).asAlgebraHom_of g)
  exact congr($this c x)

def netMat {m : Type} (D : Stage H → m → n → MonoidAlgebra ℤ G) : Matrix m n (Stage H → MonoidAlgebra ℤ G) :=
  fun i j s => D s i j

variable (p) in
structure Disc (s : Stage H) (X : Type) [AddCommGroup X] [Module (Stage H → MonoidAlgebra ℤ G) X] : Prop where
  torsion : ∀ x : X, p ^ s.k • x = 0
  trivial : ∀ g ∈ s.U, ∀ x : X, toNet H g • x = x
  lim : ∀ (c : Stage H → MonoidAlgebra ℤ G) (x : X), ∀ᶠ t in stages H, (fun _ : Stage H => c t) • x = c • x

theorem good_finite [Module (Stage H → MonoidAlgebra ℤ G) X] [Finite X] (h : e.IsModel p D' u') {s : Stage H}
    (hX : Disc p s X) : Good ℤ X e (toNet H) (netMat D') (netMat u') := by
  have k : ∀ {m : Type} (C : Stage H → m → n → MonoidAlgebra ℤ G) (x : n → X) i,
      ∀ᶠ t in stages H, groupRingDot (act X (toNet H)) (C t i) x = mvec (netMat C) x i := fun C x i => by
    filter_upwards [eventually_all.2 fun j => hX.lim (netMat C i j) (x j)] with t ht
    exact Finset.sum_congr rfl fun j _ => by rw [act_toNet]; exact ht j
  have b : ∀ᶠ t in stages H, Set.BijOn (fun x i => groupRingDot (act X (toNet H)) (u' t i) x) {x | mvec (netMat D') x = 0}
      {b | e.Sol ℤ (fun g => act X (toNet H) g) b} := by
    filter_upwards [s.eventually_ge, eventually_all.2 fun x => eventually_all.2 (k D' x)] with t h1 h2
    simpa only [ModelsOn, h2, funext_iff, Pi.zero_apply] using
      h t X (act X (toNet H)) (Stage.Mod.mono ⟨‹_›, hX.torsion, hX.trivial⟩ h1)
  have fin := b.exists.choose_spec.finite_iff_finite.1 (Set.toFinite _)
  have c : ∀ x ∈ {x : n → X | mvec (netMat D') x = 0},
      ∀ᶠ t in stages H, (fun i => groupRingDot (act X (toNet H)) (u' t i) x) = mvec (netMat u') x := fun x hx => by
    obtain ⟨y, -, hy⟩ := (Ultrafilter.eventually_exists_mem_iff
      (P := fun y t => (fun i => groupRingDot (act X (toNet H)) (u' t i) x) = y) fin).1 (b.mono fun t ht => ⟨_, ht.mapsTo hx, rfl⟩)
    refine hy.mono fun t ht => ht.trans (funext fun i => ?_)
    obtain ⟨t, rfl, h2⟩ := (hy.and (k u' x i)).exists
    exact h2
  obtain ⟨t, h1, h2⟩ := (b.and ((eventually_all_finite (Set.toFinite _)).2 c)).exists
  exact h1.congr h2

variable [IsTopologicalGroup G] [CompactSpace G] [Fact p.Prime]

theorem Disc.finite [Module (Stage H → MonoidAlgebra ℤ G) X] {s : Stage H} (hX : Disc p s X)
    {N : Submodule (Stage H → MonoidAlgebra ℤ G) X} (hN : N.FG) : Finite N ∧ Disc p s N := by
  refine ⟨Set.Finite.to_subtype (s := (N : Set X)) ?_, fun x => Subtype.ext (hX.torsion x),
    fun g hg x => Subtype.ext (hX.trivial g hg x), fun c x => (hX.lim c x).mono fun _ h => Subtype.ext h⟩
  induction N, hN using Submodule.fg_induction with
  | sup N N' _ _ a b => rw [Submodule.coe_sup]; exact a.add b
  | singleton x =>
    refine (finite_range (G := G) (pow_ne_zero s.k (Fact.out : p.Prime).ne_zero) hX.torsion
      (AddMonoidHom.mk' (fun c => (fun _ : Stage H => c) • x) fun a b => add_smul (fun _ : Stage H => a) (fun _ => b) x)
      ((IsLocallyConstant.iff_exists_open _).2 fun g => ?_)).subset fun y hy => ?_
    · refine ⟨(g⁻¹ * ·) ⁻¹' s.U, s.U.isOpen.preimage (by fun_prop), by simp, fun g' hg => ?_⟩
      have := congrArg (toNet H g • ·) (hX.trivial _ hg x)
      simp only [smul_smul, ← map_mul, mul_inv_cancel_left] at this
      exact this
    · obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hy
      obtain ⟨t, ht⟩ := (hX.lim c x).exists
      exact ⟨c t, ht⟩

variable (A E X) in
def maximalIdealPowFiltration (k : ℕ) : Submodule E X := { (fil A X k).toAddSubmonoid with smul_mem' := fun c _ => smul_mem_fil_right c }

variable [IsNoetherianRing A] [IsLocalRing A] {φ : (Stage H → MonoidAlgebra ℤ G) →+* E}

variable (A p r φ) in
structure IsLim : Prop where
  p_mem : (p : A) ∈ maximalIdeal A
  cont : IsCont A r
  le : H ≤ r.ker
  tends : ∀ x, Tends A (stages H) (fun a => MonoidAlgebra.lift ℤ E G r (x a)) (φ x)

theorem IsLim.const (L : IsLim A r p φ) (c : MonoidAlgebra ℤ G) : φ (fun _ => c) = MonoidAlgebra.lift ℤ E G r c :=
  (L.tends _).unique (.const _)

theorem IsLim.toNet (L : IsLim A r p φ) (g : G) : φ (toNet H g) = r g := (L.const _).trans (by simp)

variable (X) in
theorem IsLim.disc (L : IsLim A r p φ) (k : ℕ) :
    ∃ s : Stage H, letI := Module.compHom (X ⧸ maximalIdealPowFiltration A E X k) φ; Disc p s (X ⧸ maximalIdealPowFiltration A E X k) := by
  let _ := Module.compHom (X ⧸ maximalIdealPowFiltration A E X k) φ
  obtain ⟨U, hU⟩ := exists_kerMod L.cont k
  have z : ∀ a b : E, a - b ∈ fil A E k → ∀ x : X ⧸ maximalIdealPowFiltration A E X k, a • x = b • x := fun a b h => by
    rintro ⟨x⟩
    exact (Submodule.Quotient.eq _).2 (sub_smul a b x ▸ smul_mem_fil_left h x)
  refine ⟨⟨k, U, fun g hg => (hU g).2 (by simp [show r g = 1 from L.le hg])⟩, ?_, fun g hg x => ?_, fun c x => ?_⟩
  · rintro ⟨x⟩
    exact (Submodule.Quotient.mk_eq_zero _).2 (pow_smul_mem_fil L.p_mem k x)
  · exact (z (φ (Model.toNet H g)) 1 (by rw [L.toNet]; exact (hU g).1 hg) x).trans (one_smul _ _)
  · exact ((L.tends c).top k).mono fun t ht => z (φ fun _ => c t) (φ c) (by rwa [L.const]) x

variable [IsAdicComplete (maximalIdeal A) A]

theorem good_of_quot [Module.Finite A X] (h : ∀ k, Good ℤ (X ⧸ maximalIdealPowFiltration A E X k) e r D u) : Good A X e r D u := by
  let q := fun k => (maximalIdealPowFiltration A E X k).mkQ
  have q0 : ∀ k x, q k x = 0 ↔ x ∈ fil A X k := fun k x => Submodule.Quotient.mk_eq_zero _
  have qe : ∀ k x y, q k x = q k y ↔ x - y ∈ fil A X k := fun k x y => Submodule.Quotient.eq _
  have sep : ∀ {κ : Type} {x y : κ → X}, (∀ k, q k ∘ x = q k ∘ y) → x = y := fun a =>
    funext fun i => sub_eq_zero.1 (fil_sep fun k => (qe k _ _).1 (congrFun (a k) i))
  have ker : ∀ x : n → X, mvec D x = 0 → ∀ k, mvec D (q k ∘ x) = 0 := fun x hx k => by rw [mulVec_comp₂, hx]; rfl
  have sol : ∀ b, e.Sol A (fun g => act X r g) b ↔ ∀ k, e.Sol ℤ (fun g => act _ r g) (q k ∘ b) := fun b => by
    have eq := fun k => map_eqn (a := fun g => act X r g) (a' := fun g => act _ r g) ((q k).restrictScalars A) (fun _ _ => rfl) b
    simp only [LinearMap.restrictScalars_apply] at eq
    simp only [Eqns.Sol, comp_apply, ← eq, q0, isCont_int_iff, IsLocallyConstant.iff_eventually_eq, qe, isCont_iff_of_finite]
    exact ⟨fun a k => ⟨fun l hl => by rw [a.1 l hl]; exact zero_mem _, fun γ hγ => a.2 γ hγ k⟩,
      fun a => ⟨fun l hl => fil_sep fun k => (a k).1 l hl, fun γ hγ k => (a k).2 γ hγ⟩⟩
  refine ⟨fun x hx => (sol _).2 fun k => ?_, fun x hx y hy a => sep fun k => ?_, fun b hb => ?_⟩
  · rw [← mulVec_comp₂]; exact (h k).mapsTo (ker x hx k)
  · exact (h k).injOn (ker x hx k) (ker y hy k) (by rw [mulVec_comp₂, mulVec_comp₂, a])
  have : ∀ k, ∃ x : n → X, mvec D (q k ∘ x) = q k ∘ (0 : m → X) ∧ mvec u (q k ∘ x) = q k ∘ b := fun k => by
    obtain ⟨x, hx⟩ := (h k).surjOn ((sol b).1 hb k)
    obtain ⟨x, rfl⟩ := (maximalIdealPowFiltration A E X k).mkQ_surjective.comp_left x
    exact ⟨x, hx⟩
  choose x h1 h2 using this
  choose y hy using fun j => fil_complete (A := A) (fun k => x k j) fun k l hkl => by
    have low : ∀ {κ : Type} {C : Matrix κ n E} {y}, mvec C (q l ∘ x l) = q l ∘ y → mvec C (q k ∘ x l) = q k ∘ y := fun a => by
      rw [mulVec_comp₂] at a ⊢
      exact funext fun i => (qe _ _ _).2 (fil_anti hkl ((qe _ _ _).1 (congrFun a i)))
    exact (qe _ _ _).1 (congrFun ((h k).injOn (h1 k) (low (h1 l)) ((h2 k).trans (low (h2 l)).symm)) j)
  have hy : ∀ k, q k ∘ x k = q k ∘ y := fun k => funext fun j => (qe _ _ _).2 (hy j k)
  simp only [hy, mulVec_comp₂] at h1 h2
  exact ⟨y, sep h1, sep h2⟩

variable (X) in
theorem IsLim.good [Module.Finite A E] (L : IsLim A r p φ) (h : e.IsModel p D' u') (he : e.Bounded) :
    Good A X e r ((netMat D').map φ) ((netMat u').map φ) := by
  refine good_of_fg he fun N hN => ?_
  have := Module.Finite.iff_fg.2 hN
  have : Module.Finite A N := .trans E N
  refine good_of_quot fun k => ?_
  let _ := Module.compHom (N ⧸ maximalIdealPowFiltration A E N k) φ
  obtain ⟨s, hs⟩ := L.disc N k
  have : Good ℤ (N ⧸ maximalIdealPowFiltration A E N k) e (Model.toNet H) (netMat D') (netMat u') := good_of_fg he fun P hP =>
    have := (hs.finite hP).1
    good_finite h (hs.finite hP).2
  rw [← show φ.toMonoidHom.comp (Model.toNet H) = r from MonoidHom.ext L.toNet]
  exact this

theorem IsLim.congr [Module.Finite A E] (L : IsLim A r p φ) {x y : Stage H → MonoidAlgebra ℤ G}
    (h : ∀ (s : Stage H) (X : Type) [AddCommGroup X] (π : Representation ℤ G X),
      s.Mod p π → π.asAlgebraHom (x s) = π.asAlgebraHom (y s)) : φ x = φ y := by
  have key : ∀ (X : Type) [AddCommGroup X] [Module (Stage H → MonoidAlgebra ℤ G) X] (s : Stage H), Disc p s X →
      ∀ v : X, x • v = y • v := fun X _ _ s hs v => by
    obtain ⟨a, b⟩ := hs.finite (Submodule.fg_span_singleton v)
    obtain ⟨t, h1, h2, h3⟩ := (s.eventually_ge.and ((hs.lim x v).and (hs.lim y v))).exists
    have := LinearMap.congr_fun (h t _ (act _ (Model.toNet H)) (Stage.Mod.mono ⟨a, b.torsion, b.trivial⟩ h1))
      ⟨v, Submodule.mem_span_singleton_self v⟩
    rw [act_toNet, act_toNet] at this
    exact h2.symm.trans ((congrArg Subtype.val this).trans h3)
  refine sub_eq_zero.1 (fil_sep (A := A) fun k => ?_)
  let _ := Module.compHom (E ⧸ maximalIdealPowFiltration A E E k) φ
  obtain ⟨s, hs⟩ := L.disc E k
  have : φ x * 1 - φ y * 1 ∈ fil A E k := (Submodule.Quotient.eq (maximalIdealPowFiltration A E E k)).1 (key _ s hs (Submodule.Quotient.mk 1))
  simpa using this

end ArtinSoluble.Model
