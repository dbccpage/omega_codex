import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Selmer.Reciprocity
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Models.Limits

noncomputable section

open Function IsLocalRing

namespace ArtinSoluble.LocalPair

open Model

variable {p : ℕ} {K : LimitField p} {w : Place p} {A X Y : Type} [CommRing A] [AddCommGroup X] [Module A X]
  [AddCommGroup Y] [Module A Y] {H : Subgroup (𝔾 p)}

variable (K w) in
abbrev LG : Type := ↥(w.D ⊓ K.toSubgroup)

instance compactSpace_localGaloisGroup : CompactSpace (LG K w) := isCompact_iff_compactSpace.1 (w.isClosed_D.inter K.isClosed).isCompact

variable (w) in
abbrev incl : LG K w →* K.toSubgroup := Subgroup.inclusion inf_le_right

open Classical in
variable (w) in
def toLoc (g : K.toSubgroup) : LG K w := if h : (g : 𝔾 p) ∈ w.D then ⟨g, h, g.2⟩ else 1

@[simp] theorem toLoc_incl (g : LG K w) : toLoc w (incl w g) = g := dif_pos g.2.1

theorem exists_incl {g : K.toSubgroup} (h : (g : 𝔾 p) ∈ w.D) : ∃ a, incl w a = g := ⟨⟨g, h, g.2⟩, rfl⟩

theorem smoothOn_toLoc {P : Type} {u : LG K w → P} (hu : IsLocallyConstant u) : DiscreteCohomology.SmoothOn w.D fun g => u (toLoc w g) := by
  refine (Selmer.uniform_right (T := Unit) (hu.comp_continuous continuous_fst)).imp fun _ h a b ha hb hU => ?_
  obtain ⟨⟨a, rfl⟩, b, rfl⟩ := And.intro (exists_incl ha) (exists_incl hb)
  simp only [← map_mul, toLoc_incl]
  exact h b hU a ()

variable (A X) in
def Killed : Prop := ∃ n : ℕ, ∀ r ∈ Ring.jacobson A ^ n, ∀ x : X, r • x = 0

theorem killed_quot (n : ℕ) : Killed A (X ⧸ fil A X n) :=
  ⟨n, fun r hr _ => Module.isTorsionBySet_quotient_ideal_smul X _ (a := ⟨r, hr⟩)⟩

theorem Killed.const (k : Killed A X) {T : Type} [TopologicalSpace T] {u : T → X} (h : IsCont A u) : IsLocallyConstant u :=
  h.isLocallyConstant k.choose_spec

variable [Fact p.Prime]

variable (A) in
def epsA : 𝔾 p →* A := (Units.coeHom A).comp ((epsChar ⊤ A A).comp Subgroup.topEquiv.symm.toMonoidHom)

variable (A) in
structure IsTwo (c : H → H → X) : Prop where
  p_mem : (p : A) ∈ nonunits A
  cont : IsCont A fun x : H × H => c x.1 x.2
  rel : ∀ a b d : H, c (a * b) d + c a b = epsA A (a : 𝔾 p) • c b d + c a (b * d)

def dinv (c : LG K w → LG K w → X) : X := Dual.inv w fun a b => c (toLoc w a) (toLoc w b)

theorem dinv_incl_eq_dualInv (f : K.toSubgroup → K.toSubgroup → X) : dinv (fun a b => f (incl w a) (incl w b)) = Dual.inv w f :=
  Dual.inv_congr fun a b ha hb => by
    obtain ⟨⟨a, rfl⟩, b, rfl⟩ := And.intro (exists_incl ha) (exists_incl hb)
    simp only [toLoc_incl]

variable (A) in
def toSpan (c : H → H → X) (a b : H) : Submodule.span A (Set.range fun x : H × H => c x.1 x.2) :=
  ⟨c a b, Submodule.subset_span ⟨(a, b), rfl⟩⟩

variable (A) in
def inv (c : LG K w → LG K w → X) : X :=
  (Classical.epsilon fun y : Submodule.span A (Set.range fun x : LG K w × LG K w => c x.1 x.2) =>
    ∀ n, (fil A _ n).mkQ y = dinv fun a b => (fil A _ n).mkQ (toSpan A c a b)).1

theorem IsTwo.map {c : H → H → X} (h : IsTwo A c) (f : X →ₗ[A] Y) : IsTwo A fun a b => f (c a b) :=
  ⟨h.p_mem, h.cont.map f, fun a b d => by simpa using congrArg f (h.rel a b d)⟩

theorem IsTwo.add {c c' : H → H → X} (h : IsTwo A c) (h' : IsTwo A c') : IsTwo A fun a b => c a b + c' a b :=
  ⟨h.p_mem, h.cont.add h'.cont, fun a b d => by rw [add_add_add_comm, h.rel, h'.rel, smul_add, add_add_add_comm]⟩

theorem IsTwo.res {c : K.toSubgroup → K.toSubgroup → X} (h : IsTwo A c) (w : Place p) :
    IsTwo A fun a b => c (incl w a) (incl w b) :=
  have : Continuous (incl (K := K) w) := continuous_subtype_val.subtype_mk _
  ⟨h.p_mem, h.cont.comp (this.prodMap this), fun a b d => h.rel (incl w a) (incl w b) (incl w d)⟩

variable [IsNoetherianRing A]

theorem IsTwo.toSpan {c : H → H → X} (h : IsTwo A c) : IsTwo A (toSpan A c) :=
  ⟨h.p_mem, .of_injective (Submodule.subtype _) Subtype.val_injective h.cont, fun a b d => Subtype.ext (h.rel a b d)⟩

theorem IsTwo.exists_finite {c : H → H → X} (h : IsTwo A c) : ∃ (P : Type) (_ : AddCommGroup P) (_ : Module A P)
    (_ : Module.Finite A P) (f : P →ₗ[A] X) (c' : H → H → P), IsTwo A c' ∧ c = fun a b => f (c' a b) :=
  ⟨_, inferInstance, inferInstance, Module.Finite.iff_fg.2 h.cont.fg_span, Submodule.subtype _, _, h.toSpan, rfl⟩

variable (A) in
theorem eq_of_killed [Module.Finite A X] {x y : X}
    (h : ∀ (Y : Type) [AddCommGroup Y] [Module A Y], Killed A Y → ∀ f : X →ₗ[A] Y, f x = f y) : x = y :=
  sub_eq_zero.1 (fil_sep fun n => (Submodule.Quotient.eq _).1 (h _ (killed_quot n) (fil A X n).mkQ))

variable [IsLocalRing A]

theorem epsA_eq_map_eps (hp : (p : A) ∈ nonunits A) (ψ : ℤ_[p] →+* A) (g : 𝔾 p) : epsA A g = ψ (eps p g) :=
  epsChar_eq (K := ⊤) hp ψ ⟨g, trivial⟩

theorem isCont_epsA (hp : (p : A) ∈ nonunits A) : IsCont A fun g : H => epsA A (g : 𝔾 p) :=
  (isCont_epsChar (K := ⊤) hp).comp (f := fun g : H => ⟨g, trivial⟩) (by fun_prop)

theorem Killed.tors (k : Killed A X) (hp : (p : A) ∈ nonunits A) : IsTorsionKilledByPow p X := k.imp fun n h x => by
  rw [← Nat.cast_smul_eq_nsmul A, Nat.cast_pow]
  exact h _ (Ideal.pow_mem_pow (ringJacobson_eq_maximalIdeal A ▸ hp) n) x

theorem Killed.pmul (k : Killed A X) (hp : (p : A) ∈ nonunits A) (ψ : ℤ_[p] →+* A) (u : ℤ_[p]) (x : X) : pmul u x = ψ u • x :=
  let _ := Module.compHom X ψ; pmul_eq_smul (k.tors hp) u x

variable [IsAdicComplete (maximalIdeal A) A]

theorem Killed.twist (k : Killed A X) (hp : (p : A) ∈ nonunits A) (g : K.toSubgroup) (x : X) :
    Dual.twist K.toSubgroup (k.tors hp) g x = epsA A (g : 𝔾 p) • x := by
  obtain ⟨ψ⟩ := padicHom_nonempty hp
  rw [epsA_eq_map_eps hp ψ, ← k.pmul hp]; rfl

namespace IsTwo

variable {c c' : LG K w → LG K w → X}

theorem mem_Z2 (h : IsTwo A c) (k : Killed A X) :
    (fun a b => c (toLoc w a) (toLoc w b)) ∈ DiscreteCohomology.Z2 (Dual.twist K.toSubgroup (k.tors h.p_mem)) w.D := by
  obtain ⟨U, hU⟩ := Selmer.uniform_right (k.const h.cont)
  obtain ⟨V, hV⟩ := Selmer.uniform_right ((k.const h.cont).comp_continuous continuous_swap)
  refine ⟨⟨U ⊓ V, fun a b u v ha hb hu hv h1 h2 => ?_⟩, fun a b u ha hb hu => ?_⟩ <;>
    obtain ⟨⟨a, rfl⟩, ⟨b, rfl⟩, u, rfl⟩ := And.intro (exists_incl ha) (And.intro (exists_incl hb) (exists_incl hu))
  · obtain ⟨v, rfl⟩ := exists_incl hv
    simp only [← map_mul, toLoc_incl]
    exact (hU u h1.1 a _).trans (hV v h2.2 b a)
  · simp only [← map_mul, toLoc_incl, k.twist h.p_mem]
    exact h.rel a b u

theorem dinv_comp_addMonoidHom (h : IsTwo A c) (k : Killed A X) {C : Type} [AddCommGroup C] (hC : IsTorsionKilledByPow p C) (f : X →+ C) :
    dinv (fun a b => f (c a b)) = f (dinv c) := Dual.inv_map (Dual.isTwist_twist _ _) hC f (h.mem_Z2 k)

theorem apply_eq_dinv_comp (h : IsTwo A c) {n : ℕ} {y : X} (hy : (fil A X n).mkQ y = dinv fun a b => (fil A X n).mkQ (c a b))
    (k : ∀ r ∈ Ring.jacobson A ^ n, ∀ x : Y, r • x = 0) (f : X →ₗ[A] Y) : f y = dinv fun a b => f (c a b) :=
  let g := (fil A X n).liftQ f (Submodule.smul_le.2 fun r hr x _ => by simp [k r hr])
  (congrArg g hy).trans ((h.map (fil A X n).mkQ).dinv_comp_addMonoidHom (killed_quot n) (Killed.tors ⟨n, k⟩ h.p_mem) g.toAddMonoidHom).symm

theorem exists_lim [Module.Finite A X] (h : IsTwo A c) :
    ∃ y, ∀ n, (fil A X n).mkQ y = dinv fun a b => (fil A X n).mkQ (c a b) := by
  choose x hx using fun n => (fil A X n).mkQ_surjective (dinv fun a b => (fil A X n).mkQ (c a b))
  obtain ⟨y, hy⟩ := fil_complete (A := A) x fun m n le => (Submodule.Quotient.eq _).1 <| (hx m).trans
    (h.apply_eq_dinv_comp (hx n) (fun r hr _ => Module.isTorsionBySet_quotient_ideal_smul X _ (a := ⟨r, Ideal.pow_le_pow_right le hr⟩))
      (fil A X m).mkQ).symm
  exact ⟨y, fun n => ((Submodule.Quotient.eq _).2 (hy n)).symm.trans (hx n)⟩

theorem inv_spec (h : IsTwo A c) : ∃ y, Subtype.val y = inv A c ∧ ∀ (Y : Type) [AddCommGroup Y] [Module A Y], Killed A Y →
    ∀ f : Submodule.span A (Set.range fun x : LG K w × LG K w => c x.1 x.2) →ₗ[A] Y,
      f y = dinv fun a b => f (LocalPair.toSpan A c a b) :=
  ⟨_, rfl, fun _ _ _ ⟨n, k⟩ f => h.toSpan.apply_eq_dinv_comp (Classical.epsilon_spec
    (have := Module.Finite.iff_fg.2 h.cont.fg_span; h.toSpan.exists_lim) n) k f⟩

theorem inv_disc (h : IsTwo A c) (k : Killed A X) : inv A c = dinv c :=
  let ⟨_, a, b⟩ := h.inv_spec
  a.symm.trans (b X k (Submodule.subtype _))

theorem inv_map (h : IsTwo A c) (f : X →ₗ[A] Y) : inv A (fun a b => f (c a b)) = f (inv A c) := by
  obtain ⟨y, a, b⟩ := h.inv_spec
  obtain ⟨y', a', b'⟩ := (h.map f).inv_spec
  have := Module.Finite.iff_fg.2 (h.map f).cont.fg_span
  have le : Submodule.span A (Set.range fun x : LG K w × LG K w => c x.1 x.2) ≤
      (Submodule.span A (Set.range fun x : LG K w × LG K w => f (c x.1 x.2))).comap f :=
    Submodule.span_le.2 (Set.range_subset_iff.2 fun x => Submodule.subset_span ⟨x, rfl⟩)
  rw [← a, ← a', show y' = f.restrict le y from
    eq_of_killed A fun Z _ _ k g => (b' Z k g).trans (b Z k (g ∘ₗ f.restrict le)).symm]
  rfl

theorem inv_add (h : IsTwo A c) (h' : IsTwo A c') : inv A (fun a b => c a b + c' a b) = inv A c + inv A c' := by
  have k := (h.map (.inl A X X)).add (h'.map (.inr A X X))
  have := k.inv_map (LinearMap.fst A X X + LinearMap.snd A X X)
  rw [LinearMap.add_apply, ← k.inv_map, ← k.inv_map] at this
  simpa using this

theorem inv_deep (h : IsTwo A c) {τ φ : LG K w} (hq : Marked.IsDeep ⟨w, τ, φ⟩ K) (hu : w.I ≤ K) (ψ : ℤ_[p] →+* A) :
    ψ (w.tame τ) • inv A c = c τ φ - c φ τ := by
  obtain ⟨P, _, _, _, f, c, hc, rfl⟩ := h.exists_finite
  rw [hc.inv_map, ← map_smul, ← map_sub]
  refine congrArg f (eq_of_killed A fun Y _ _ k g => ?_)
  rw [map_smul, ← hc.inv_map, (hc.map g).inv_disc k, ← k.pmul h.p_mem]
  exact (Dual.inv_deep (Dual.isTwist_twist _ _) hq hu ((hc.map g).mem_Z2 k) (τ := incl w τ) (φ := incl w φ) rfl rfl).trans
    (by simp only [toLoc_incl, map_sub])

end IsTwo

theorem isTwo_cobd (hp : (p : A) ∈ nonunits A) {u : H → X} (hu : IsCont A u) :
    IsTwo A fun a b : H => epsA A (a : 𝔾 p) • u b - u (a * b) + u a :=
  ⟨hp, ((((isCont_epsA hp).comp continuous_fst).smul (hu.comp continuous_snd)).sub (hu.comp continuous_mul)).add
    (hu.comp continuous_fst), fun a b d => by simp only [Subgroup.coe_mul, map_mul, mul_assoc]; module⟩

theorem inv_cobd (hp : (p : A) ∈ nonunits A) {u : LG K w → X} (hu : IsCont A u) {c : LG K w → LG K w → X}
    (e : ∀ a b, c a b = epsA A (a : 𝔾 p) • u b - u (a * b) + u a) : inv A c = 0 := by
  obtain ⟨P, _, _, _, f, u, hv, rfl⟩ : ∃ (P : Type) (_ : AddCommGroup P) (_ : Module A P) (_ : Module.Finite A P)
      (f : P →ₗ[A] X) (u' : LG K w → P), IsCont A u' ∧ u = fun a => f (u' a) :=
    ⟨_, inferInstance, inferInstance, Module.Finite.iff_fg.2 hu.fg_span, Submodule.subtype _,
      fun a => ⟨u a, Submodule.subset_span ⟨a, rfl⟩⟩, .of_injective (Submodule.subtype _) Subtype.val_injective hu, rfl⟩
  have hc := isTwo_cobd hp hv
  simp only [← map_smul, ← map_sub, ← map_add] at e
  rw [funext₂ e, hc.inv_map, ← map_zero f]
  refine congrArg f (eq_of_killed A fun Y _ _ k g => ?_)
  rw [← hc.inv_map, (hc.map g).inv_disc k, map_zero]
  refine (Dual.inv_eq_zero_iff (Dual.isTwist_twist _ _) ((hc.map g).mem_Z2 k)).2
    ⟨_, smoothOn_toLoc (k.const (hv.map g)), fun a b ha hb => ?_⟩
  obtain ⟨⟨a, rfl⟩, b, rfl⟩ := And.intro (exists_incl ha) (exists_incl hb)
  simp only [← map_mul, toLoc_incl, k.twist hp, map_add, map_sub, map_smul]; rfl

theorem IsTwo.sum_inv {c : K.toSubgroup → K.toSubgroup → X} (h : IsTwo A c) (hK : TotallyComplex K.toSubgroup)
    {S : Set (Place p)} (hS : IsLevel K S) {σ : Type} [Fintype σ] {v : σ → Place p} (hv : IsReps K S v)
    (hu : ∀ a b, ∀ j ∈ inertiaOff K.toSubgroup S, c (a * j) b = c a b ∧ c a (b * j) = c a b) :
    ∑ i, inv A (fun a b => c (incl (v i) a) (incl (v i) b)) = 0 := by
  have hc := h.toSpan
  have := Module.Finite.iff_fg.2 h.cont.fg_span
  refine (Finset.sum_congr rfl fun i _ => (hc.res (v i)).inv_map (Submodule.subtype _)).trans ?_
  rw [← map_sum, map_eq_zero_iff _ (Submodule.injective_subtype _)]
  refine eq_of_killed A fun Y _ _ k g => ?_
  have hg := hc.map g
  have hz : (fun a b => g (LocalPair.toSpan A c a b)) ∈ DiscreteCohomology.Z2 (Dual.twist K.toSubgroup (k.tors h.p_mem)) ⊤ :=
    ⟨Selmer.smoothOn₂_of (k.const hg.cont) _, fun a b d _ _ _ => by simpa only [k.twist h.p_mem] using hg.rel a b d⟩
  rw [map_zero, map_sum, ← Dual.sum_inv hK hS.1 hv (Dual.isTwist_twist _ _) hz fun z hw => ?_]
  · exact Finset.sum_congr rfl fun i _ => by rw [← (hc.res _).inv_map, (hg.res _).inv_disc k, ← dinv_incl_eq_dualInv]
  refine Dual.mem_B2_of_unram (DiscreteCohomology.smooth_of_isOpen fun x => ?_) (k.tors h.p_mem) (fun j hj x => ?_) (DiscreteCohomology.Z2_anti le_top hz)
    fun a b j _ _ hj => (hu a b j ⟨z, hw, hj⟩).imp (fun e => congrArg g (Subtype.ext e)) fun e => congrArg g (Subtype.ext e)
  · simp only [k.twist h.p_mem]
    exact k.const ((isCont_epsA h.p_mem).smul (.const x)) {x}
  · rw [(Dual.isTwist_twist _ _).apply, Place.eps_eq_one_of_mem_I (fun a => hw (hS.2 a)) hj]
    exact pmul_one (k.tors h.p_mem) x

end ArtinSoluble.LocalPair
