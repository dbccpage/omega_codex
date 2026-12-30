import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Duality.LocalInvariant
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Models.CocycleCount

noncomputable section

open Function IsLocalRing MulOpposite

namespace ArtinSoluble.LocalPair

open Model Net

variable {X Y : Type} [AddCommGroup X] [AddCommGroup Y]

theorem exists_finite_quot {G T : Type} [Group G] [Finite T] (π : Representation ℤ G X) (hπ : (Set.range π).Finite) {q : ℕ}
    (hq : 0 < q) (hX : ∀ x : X, q • x = 0) {L : Submodule ℤ (T → X)} {y : T → X} (hy : y ∉ L) :
    ∃ (M : Type) (_ : AddCommGroup M) (_ : Finite M) (τ : Representation ℤ G M) (f : X →+ M), Surjective f ∧
      (∀ g x, τ g (f x) = f (π g x)) ∧ ∀ z ∈ L, ¬ ∀ t, f (y t) = f (z t) := by
  classical
  have := Fintype.ofFinite T
  have := hπ.to_subtype
  obtain ⟨χ, h1, h2⟩ : ∃ χ : (T → X) →+ AddCircle (1 : ℚ), χ y ≠ 0 ∧ ∀ z ∈ L, χ z = 0 := by
    obtain ⟨χ, h⟩ := CharacterModule.exists_character_apply_ne_zero_of_ne_zero (a := L.mkQ y) (by simpa)
    exact ⟨AddMonoidHom.comp χ L.mkQ.toAddMonoidHom, h, fun z hz =>
      (congrArg χ ((Submodule.Quotient.mk_eq_zero L).2 hz)).trans (map_zero χ)⟩
  let F : X →ₗ[ℤ] Set.range π × T → AddCircle (1 : ℚ) :=
    LinearMap.pi fun a => χ.toIntLinearMap ∘ₗ LinearMap.single ℤ (fun _ => X) a.2 ∘ₗ a.1.1
  have hF : ∀ x, x ∈ LinearMap.ker F ↔ ∀ g t, χ (Pi.single t (π g x)) = 0 := fun x => by simp [F, funext_iff]
  have : Finite (LinearMap.range F) := Set.Finite.subset (t := Set.range F)
    (Set.Finite.pi' fun _ => AddCircle.finite_torsion (1 : ℚ) hq) <| Set.range_subset_iff.2 fun x a =>
      congrFun (show q • F x = 0 by rw [← map_nsmul, hX, map_zero]) a
  have := F.quotKerEquivRange.finite_iff.2 this
  generalize LinearMap.ker F = N at hF this
  refine ⟨X ⧸ N, inferInstance, this, π.quotient N fun g x hx => (hF _).2 fun a t => by simpa using (hF x).1 hx (a * g) t,
    N.mkQ.toAddMonoidHom, N.mkQ_surjective, fun _ _ => rfl, fun z hz e => h1 ?_⟩
  rw [← h2 z hz, ← sub_eq_zero, ← map_sub, ← Finset.univ_sum_single (y - z), map_sum]
  exact Finset.sum_eq_zero fun t _ => by simpa using (hF _).1 ((Submodule.Quotient.eq N).1 (e t)) 1 t

variable {p : ℕ} [Fact p.Prime] {K : LimitField p} {w : Place p} {A E m n : Type} [CommRing A] [Ring E] [Algebra A E]
  [Module A X] [Module E X] [IsScalarTower A E X] [Module A Y] [Module E Y] [IsScalarTower A E Y] [Fintype m]

variable (A) in
def IsCo (r : LG K w →* E) (h' : LG K w → X → Y) : Prop :=
  ∀ (a b : LG K w) x, h' (a * b) x = h' a x + h' b (epsA A (a : 𝔾 p) • r a⁻¹ • x)

variable (X) in
def img (R : Type) [Ring R] [Module R X] [SMulCommClass R E X] (D : Matrix n m E) : Submodule R (n → X) :=
  LinearMap.range (⟨⟨mvec D, fun x y => by ext; simp [mvec, Finset.sum_add_distrib]⟩,
    fun c x => by ext; simp [mvec, Finset.smul_sum, smul_comm c]⟩ : (m → X) →ₗ[R] n → X)

variable (A X) in
def co (D : Matrix n m E) (u : LG K w → n → E) (g : LG K w) : X →ₗ[A] (n → X) ⧸ img X A D :=
  (img X A D).mkQ ∘ₗ LinearMap.pi fun j => Algebra.lsmul A A X (u g j)

variable (A) in
def IsUniv (r : LG K w →* E) (D : Matrix n m E) (u : LG K w → n → E) : Prop :=
  ∀ (X : Type) [AddCommGroup X] [Module A X] [Module E X] [IsScalarTower A E X],
    (IsCont A (co X A D u) ∧ IsCo A r fun g => co X A D u g) ∧
    ∀ (C : Type) [AddCommGroup C] (h' : LG K w → X →+ C), IsLocallyConstant h' → (IsCo A r fun g => h' g) →
      ∃ F : (n → X) ⧸ img X A D →+ C, ∀ g x, h' g x = F (co X A D u g x)

variable (A) in
def obs (D : Matrix n m E) (u : LG K w → n → E) (h : LG K w → X) : (n → X) ⧸ img X A D :=
  inv A fun a b => co X A D u (a * b) (h a) - co X A D u a (h a)

variable [IsNoetherianRing A] [IsLocalRing A] [IsAdicComplete (maximalIdeal A) A] (hp : (p : A) ∈ maximalIdeal A)
  {h : LG K w → X}

include hp

theorem cobd_of_killed {r : K.toSubgroup →* E} (hr : IsCont A r) (k : Killed A X)
    (hh : IsContCocycle A (act X (r.comp (incl w))) ∅ h)
    (h0 : ∀ (n : ℕ) (h' : LG K w → X →+ ZMod (p ^ n)), IsLocallyConstant h' → (IsCo A (r.comp (incl w)) fun g => h' g) →
      dinv (fun a b => h' (a * b) (h a) - h' a (h a)) = 0) : ∃ x, ∀ g, h g = r (incl w g) • x - x := by
  have lc : IsLocallyConstant (act X r) := (IsLocallyConstant.iff_eventually_eq _).2 fun t =>
    (hr.eventually_mem_top k.choose t).mono fun s e => LinearMap.ext fun x => sub_eq_zero.1 <| (sub_smul (r s) (r t) x).symm.trans
      ((Submodule.smul_le (P := ⊥)).2 (fun c hc x _ => k.choose_spec c hc x) (smul_mem_fil_left e x))
  let T := Set.range fun g => (act X r (incl w g), h g)
  have : Finite T := ((lc.comp_continuous (f := incl w) (continuous_subtype_val.subtype_mk _)).prodMk
    (k.const hh.cont)).range_finite
  obtain ⟨n, hn⟩ := k.tors hp
  by_contra no
  obtain ⟨M, _, _, τ, f, sf, ef, hf⟩ := exists_finite_quot (act X r) lc.range_finite (pow_pos (Fact.out : p.Prime).pos n) hn
    (L := LinearMap.range (LinearMap.pi fun t : T => t.1.1 - LinearMap.id)) (y := fun t => t.1.2)
    fun ⟨x, e⟩ => no ⟨x, fun g => by simpa using (congrFun e ⟨_, g, rfl⟩).symm⟩
  have hM : ∀ x : M, p ^ n • x = 0 := sf.forall.2 fun x => by rw [← map_nsmul, hn, map_zero]
  obtain ⟨τ', d⟩ := Dual.exists_dual (K := K) (ρ := τ) ⟨‹_›, DiscreteCohomology.smooth_of_isOpen (sf.forall.2 fun x => by
    simp only [ef]; exact lc {e | f (e x) = f x}), n, hM⟩ hM
  suffices (fun g => f (h (toLoc w g))) ∈ DiscreteCohomology.B1 τ w.D by
    obtain ⟨x, hx⟩ := this
    obtain ⟨x, rfl⟩ := sf x
    refine hf _ ⟨x, rfl⟩ ?_
    rintro ⟨_, g, rfl⟩
    simpa [ef] using hx (incl w g) g.2.1
  refine Dual.mem_B1_of_pair d ⟨smoothOn_toLoc ((k.const hh.cont).comp f), fun a b ha hb => ?_⟩ fun h' ⟨⟨N, hN⟩, e⟩ => ?_
  · obtain ⟨⟨a, rfl⟩, b, rfl⟩ := And.intro (exists_incl ha) (exists_incl hb)
    simp only [← map_mul, toLoc_incl, hh.mul, map_add, ef]; rfl
  have e : ∀ a b : LG K w, h' (incl w (a * b)) = h' (incl w a) + τ'.comp (incl w) a (h' (incl w b)) :=
    fun a b => e (incl w a) (incl w b) a.2.1 b.2.1
  have lc := isCont_int_iff.1 ((isCont_iff_smooth (h := fun a => h' (incl w a)) e).2
    ⟨N, fun a b => hN (incl w a) (incl w b) a.2.1 b.2.1⟩)
  rw [Dual.pair, ← dinv_incl_eq_dualInv, ← h0 n (fun g => (h' (incl w g)).comp f) (lc.comp fun φ => φ.comp f) fun a b x => ?_]
  · simp [cupOneOne]
  have := d.equiv (incl w a) (f (act X r (incl w a)⁻¹ x)) (h' (incl w b))
  rw [ef, Representation.self_inv_apply] at this
  beta_reduce
  rw [e, ← show _ = epsA A (a : 𝔾 p) • _ from k.twist hp (incl w a) _, (Dual.isTwist_twist _ _).apply,
    map_pmul (k.tors hp) (.zmod n)]
  exact congrArg (h' (incl w a) (f x) + ·) this

variable {r : LG K w →* E}

theorem exists_good [Module.Finite A E] (hr : IsCont A r) : ∃ (m n : ℕ) (D : Matrix (Fin m) (Fin n) E)
    (u : Matrix (LG K w) (Fin n) E), ∀ (X : Type) [AddCommGroup X] [Module A X] [Module E X] [IsScalarTower A E X],
      Set.BijOn (mvec u) {x : Fin n → X | mvec D x = 0} {h | IsContCocycle A (act X r) ∅ h} := by
  obtain ⟨c, D, u, -, k, -⟩ := (counts_local (K := K) (w := w)).exists_model
    (virtProP_inf_eps (virtProP_ker hp hr) (hr.isClosed_eq (.const 1)) continuous_epsOn) continuous_epsOn inf_le_right
  obtain ⟨φ, hφ⟩ := exists_limHom hp hr (stages (r.ker ⊓ (epsOn _).ker))
  exact ⟨_, _, (netMat D).map φ, (netMat u).map φ, fun X _ _ _ _ => by
    simpa only [Good, Eqns.sol_cocycle] using IsLim.good X ⟨hp, hr, inf_le_left, hφ⟩ k (Eqns.bounded_cocycle _)⟩

theorem cobd_of_quot [Module.Finite A E] [Module.Finite A X] (hr : IsCont A r) (hh : IsContCocycle A (act X r) ∅ h)
    (h0 : ∀ k, ∃ x, ∀ g, (maximalIdealPowFiltration A E X k).mkQ (h g) = r g • x - x) : ∃ x, ∀ g, h g = r g • x - x := by
  obtain ⟨m, n, D, u, P⟩ := exists_good hp hr
  obtain ⟨c, c1, c2⟩ := (P E).surjOn (a := cobd (act E r) 1) (IsContCocycle.cobd (by simpa) (by simp))
  obtain ⟨y, y1, rfl⟩ := (P X).surjOn (a := h) hh
  rw [Set.mem_setOf_eq] at c1 y1
  obtain ⟨C, C1, C2⟩ : ∃ C : X →ₗ[A] Fin n → X, (∀ x, mvec D (C x) = 0) ∧ ∀ x, mvec u (C x) = fun g => r g • x - x :=
    ⟨LinearMap.pi fun j => Algebra.lsmul A A X (c j),
      fun x => (mulVec_comp₂ (LinearMap.toSpanSingleton E X x) D c).trans (by rw [c1]; ext; simp),
      fun x => (mulVec_comp₂ (LinearMap.toSpanSingleton E X x) u c).trans (by rw [c2]; ext; simp [sub_smul])⟩
  suffices y ∈ LinearMap.range C by obtain ⟨x, rfl⟩ := this; exact ⟨x, congrFun (C2 x)⟩
  refine (Submodule.Quotient.mk_eq_zero _).1 (fil_sep (A := A) fun k => ?_)
  obtain ⟨⟨x⟩, hx⟩ := h0 k
  have e : (maximalIdealPowFiltration A E X k).mkQ ∘ y = (maximalIdealPowFiltration A E X k).mkQ ∘ C x := (P _).injOn (by rw [Set.mem_setOf_eq, mulVec_comp₂, y1]; rfl)
    (by rw [Set.mem_setOf_eq, mulVec_comp₂, C1]; rfl) (by rw [mulVec_comp₂, mulVec_comp₂, C2]; exact funext hx)
  rw [(Submodule.Quotient.eq _ (y := y - C x)).2 (by simp), ← Finset.univ_sum_single (y - C x)]
  exact IsCont.map_mem_smul (N := ⊤) (LinearMap.range C).mkQ (fun _ _ => Submodule.mem_top) (Submodule.sum_mem _ fun j _ =>
    IsCont.map_mem_smul (N := ⊤) (LinearMap.single A (fun _ => X) j) (fun _ _ => Submodule.mem_top)
      ((Submodule.Quotient.eq (maximalIdealPowFiltration A E X k)).1 (congrFun e j)))

theorem exists_isUniv [Module.Finite A E] (hr : IsCont A r) :
    ∃ (m n : ℕ) (D : Matrix (Fin n) (Fin m) E) (u : _), IsUniv A r D u := by
  obtain ⟨r', hr', e⟩ : ∃ r' : LG K w →* Eᵐᵒᵖ, IsCont A r' ∧ ∀ g, (r' g).unop = epsA A (g : 𝔾 p) • r g⁻¹ :=
    ⟨⟨⟨fun g => op (epsA A (g : 𝔾 p) • r g⁻¹), by simp⟩, fun a b => by simp [smul_smul, mul_comm]⟩,
      ((isCont_epsA hp).smul (hr.comp continuous_inv)).map (opLinearEquiv A).toLinearMap, fun _ => rfl⟩
  obtain ⟨m, n, D, u, P⟩ := exists_good hp hr'
  refine ⟨m, n, D.transpose.map unop, fun g j => (u g j).unop, fun X _ _ _ _ => ?_⟩
  let N := img X A (D.transpose.map unop)
  refine ⟨?_, fun C _ h' lc hc => ?_⟩
  · obtain ⟨_, sm⟩ : ∃ _ : Module Eᵐᵒᵖ (X →ₗ[A] _ ⧸ N), ∀ (c : Eᵐᵒᵖ) (f : X →ₗ[A] _ ⧸ N) x, (c • f) x = f (c.unop • x) :=
      ⟨(inferInstance : Module Eᵈᵐᵃ (X →ₗ[A] _ ⧸ N)), fun _ _ _ => rfl⟩
    have : IsScalarTower A Eᵐᵒᵖ (X →ₗ[A] _ ⧸ N) := ⟨fun a c f => by ext; simp [sm]⟩
    let y : Fin n → X →ₗ[A] _ ⧸ N := fun j => N.mkQ ∘ₗ LinearMap.single A (fun _ => X) j
    have k : ∀ {I : Type} (v : Matrix I (Fin n) Eᵐᵒᵖ) i x, mvec v y i x = N.mkQ fun j => (v i j).unop • x := fun v i x => by
      simp only [mvec, LinearMap.sum_apply, sm, y, LinearMap.comp_apply, ← map_sum]
      exact congrArg _ (Finset.univ_sum_single _)
    have c : IsContCocycle A (act _ r') ∅ (mvec u y) := (P (X →ₗ[A] _ ⧸ N)).mapsTo (x := y) <| funext fun i => LinearMap.ext fun x =>
      (k D i x).trans ((Submodule.Quotient.mk_eq_zero N).2 ⟨Pi.single i x, by ext; simp [mvec, Pi.single_apply]⟩)
    rw [← show mvec u y = co X A (D.transpose.map unop) fun g j => (u g j).unop from funext fun g => LinearMap.ext (k u g)]
    exact ⟨c.cont, fun a b x => (LinearMap.congr_fun (c.mul a b) x).trans (by simp [sm, e])⟩
  · obtain ⟨_, sm⟩ : ∃ _ : Module Eᵐᵒᵖ (X →+ C), ∀ (c : Eᵐᵒᵖ) (f : X →+ C) x, (c • f) x = f (c.unop • x) :=
      ⟨FinModel.dualModule (.id _) X C, fun _ _ _ => rfl⟩
    let _ := Module.compHom (X →+ C) (algebraMap A Eᵐᵒᵖ)
    have : IsScalarTower A Eᵐᵒᵖ (X →+ C) := .of_algebraMap_smul fun _ _ => rfl
    obtain ⟨y, hy, rfl⟩ := (P (X →+ C)).surjOn (a := h')
      ⟨fun a b => AddMonoidHom.ext fun x => (hc a b x).trans (by simp [sm, e]), .of_isLocallyConstant lc, by simp⟩
    obtain ⟨F, hF⟩ : ∃ F : (Fin n → X) →+ C, ∀ x, F x = ∑ j, y j (x j) :=
      ⟨∑ j, (y j).comp (Pi.evalAddMonoidHom (fun _ => X) j), by simp⟩
    refine ⟨QuotientAddGroup.lift N.toAddSubgroup F ?_, fun g x => Eq.trans ?_ (hF fun j => (u g j).unop • x).symm⟩
    · rintro _ ⟨z, rfl⟩
      have := Finset.sum_eq_zero (s := .univ) fun i _ => show mvec D y i (z i) = 0 by rw [show mvec D y = 0 from hy]; rfl
      simp only [mvec, AddMonoidHom.finset_sum_apply, sm] at this
      rw [Finset.sum_comm] at this
      simpa [hF, mvec] using this
    · simp [mvec, sm]

variable {D : Matrix n m E} {u : LG K w → n → E}

theorem IsUniv.isTwo (U : IsUniv A r D u) (hh : IsContCocycle A (act X r) ∅ h) :
    IsTwo A fun a b => co X A D u (a * b) (h a) - co X A D u a (h a) := by
  obtain ⟨c, e⟩ := (U X).1
  generalize co X A D u = h' at c e
  refine ⟨hp, ((c.comp continuous_mul).sub (c.comp continuous_fst)).map₂ (hh.cont.comp continuous_fst) .id, fun a b d => ?_⟩
  have i : ∀ x : X, r a⁻¹ • r a • x = x := (act X r).inv_self_apply a
  simp only [IsCo] at e
  simp only [e, hh.mul, act_apply, mul_inv_rev, Subgroup.coe_mul, map_mul, mul_smul, smul_add, map_add, map_smul, i,
    ← smul_comm (M := A) (N := E) (α := X)]
  module

theorem IsUniv.obs_comp_eq_mkQ (U : IsUniv A r D u) (hh : IsContCocycle A (act X r) ∅ h) (f : X →ₗ[E] Y) {x : n → X}
    (e : obs A D u h = (img X A D).mkQ x) :
    IsContCocycle A (act Y r) ∅ (f ∘ h) ∧ obs A D u (f ∘ h) = (img Y A D).mkQ (f ∘ x) := by
  let F := (img X A D).mapQ (img Y A D) ((f.restrictScalars A).compLeft n) (by
    rintro _ ⟨z, rfl⟩; exact ⟨f ∘ z, mulVec_comp₂ f D z⟩)
  have k : ∀ g x, co Y A D u g (f x) = F (co X A D u g x) := fun g x =>
    congrArg (img Y A D).mkQ (funext fun j => (f.map_smul (u g j) x).symm)
  refine ⟨hh.map (f.restrictScalars A) fun g x => f.map_smul (r g) x, ?_⟩
  simp only [obs, comp_apply, k, ← map_sub F]
  exact ((U.isTwo hp hh).inv_map F).trans (congrArg F e)

theorem IsUniv.exists_cobd [Module.Finite A E] {r : K.toSubgroup →* E} (hr : IsCont A r) (U : IsUniv A (r.comp (incl w)) D u)
    (hh : IsContCocycle A (act X (r.comp (incl w))) ∅ h) (h0 : obs A D u h = 0) : ∃ x, ∀ g, h g = r (incl w g) • x - x := by
  wlog fin : Module.Finite A X generalizing X with key
  · obtain ⟨N, fg, m⟩ : ∃ N : Submodule E X, N.FG ∧ ∀ g, h g ∈ N :=
      let ⟨N, a, b, _⟩ := hh.cont
      ⟨_, a.span, fun g => Submodule.subset_span (b g)⟩
    have c : IsContCocycle A (act N (r.comp (incl w))) ∅ fun g => ⟨h g, m g⟩ := ⟨fun a b => Subtype.ext (hh.mul a b),
      .of_injective (N.subtype.restrictScalars A) N.injective_subtype hh.cont, by simp⟩
    obtain ⟨x, hx⟩ := (img N A D).mkQ_surjective (obs A D u fun g => ⟨h g, m g⟩)
    obtain ⟨z, hz⟩ := (Submodule.Quotient.mk_eq_zero (img X A D)).1 ((U.obs_comp_eq_mkQ hp c N.subtype hx.symm).2.symm.trans h0)
    obtain ⟨P, fg, le, m'⟩ : ∃ P : Submodule E X, P.FG ∧ N ≤ P ∧ ∀ i, z i ∈ P :=
      ⟨_, fg.sup (Submodule.fg_span (Set.finite_range z)), le_sup_left,
        fun i => Submodule.mem_sup_right (Submodule.subset_span ⟨i, rfl⟩)⟩
    have := Module.Finite.iff_fg.2 fg
    obtain ⟨a, b⟩ := U.obs_comp_eq_mkQ hp c (Submodule.inclusion le) hx.symm
    obtain ⟨y, hy⟩ := key a (b.trans ((Submodule.Quotient.mk_eq_zero _).2
      ⟨fun i => ⟨z i, m' i⟩, P.injective_subtype.comp_left ((mulVec_comp₂ P.subtype D _).symm.trans hz)⟩)) (.trans E P)
    exact ⟨y, fun g => congrArg Subtype.val (hy g)⟩
  refine cobd_of_quot hp (r := r.comp (incl w)) (hr.comp (continuous_subtype_val.subtype_mk _)) hh fun k => ?_
  obtain ⟨a, b⟩ := U.obs_comp_eq_mkQ hp hh (maximalIdealPowFiltration A E X k).mkQ (x := 0) h0
  have k1 : Killed A (X ⧸ maximalIdealPowFiltration A E X k) := killed_quot (X := X) k
  have k2 : Killed A (_ ⧸ img (X ⧸ maximalIdealPowFiltration A E X k) A D) := k1.imp fun _ e c hc => by
    rintro ⟨x⟩
    exact congrArg (Submodule.mkQ _) (funext fun j => e c hc (x j))
  refine cobd_of_killed (h := (maximalIdealPowFiltration A E X k).mkQ ∘ h) hp hr k1 a fun j h' lc hc => ?_
  obtain ⟨F, hF⟩ := (U _).2 _ h' lc hc
  simp only [hF, ← map_sub F]
  rw [(U.isTwo hp a).dinv_comp_addMonoidHom k2 (.zmod j), ← (U.isTwo hp a).inv_disc k2]
  exact (congrArg F b).trans (map_zero F)

end ArtinSoluble.LocalPair
