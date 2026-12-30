import Gln.GaussianModel.ArthurParameters.Degeneration.Stack.Pullback
import Gln.GaussianModel.Ramanujan.Variety.GradedModule.VarietyConstructions

noncomputable section
namespace ArthurParameters.Cut.Stack
open RamanujanBound Variety Function CategoryTheory Covering
open Test (twist)
variable {k : Type} [Field k] {X : Variety k} {Γ M : Type} [Group Γ] [AddCommGroup M] [Module ℂ M] {C : X.Covering Γ}
  {ρ : Representation ℂ Γ M} {V : X.Mod} {J : Ideal X.A} [X.Homog J] {fg : J.FG} {h : J ≤ X.irr.radical}

theorem ideal_pt_open (y : (X.withIrr J fg).Point) : ((X.openMap J fg h).pt y).ideal = y.ideal :=
  @core_eq _ _ X y.ideal ⟨y.homog.out⟩

variable (fg h) in
theorem exists_pt_open {x : X.Point} (n : x ∉ X.zeros J) : ∃ y, (X.openMap J fg h).pt y = x :=
  ⟨@Point.mk _ _ (X.withIrr J fg) x.ideal x.isPrime ⟨x.homog.out⟩ n, Point.ext (ideal_pt_open _)⟩

variable [Algebra.FiniteType k X.A]

instance instFiniteTypeAWithIrr : Algebra.FiniteType k (X.withIrr J fg).A := ‹Algebra.FiniteType k X.A›

theorem pull_open_gen [C.Smooth] (y : (X.withIrr J fg).Point) (m : M) :
    (C.hom (X.openMap J fg h)).pull (C.gen ρ ((X.openMap J fg h).pt y) m) = gen _ ρ y m :=
  pull_gen (C.hom (X.openMap J fg h)) (Map.flatOn_of_ring (RingHom.Flat.id X.A)) rfl (fun w a m => ⟨1, w.ideal.one_notMem,
    Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem (X.openMap J fg h).ring ((ideal_pt_open (h := h) y).ge m))⟩) m

theorem supported_of_pull [C.Smooth] {t : C.Test ρ} (z : (C.hom (X.openMap J fg h)).pull t = 0) : t ∈ supported C ρ (X.zeros J) := by
  let f := C.hom (X.openMap J fg h)
  let q := (supported C ρ (X.zeros J)).mkQ
  let up (V : (X.withIrr J fg).Mod) : X.Mod := @Variety.Mod.mk _ _ X V V.group V.module V.base V.tower V.deg V.internal V.smul_mem
  have ov {V : (X.withIrr J fg).Mod} {y} (o : V.Over y) : (up V).Over (f.pt y) := ⟨o.finite, fun a m => o.kills a ((ideal_pt_open (h := h) y).le m)⟩
  let l y V := q ∘ₗ C.symbol ρ (f.pt y) (up V)
  have fam c : IsFamily (dom (C.comap (X.openMap J fg h)) ρ c) fun y V => l y V (c y) := by
    refine ⟨fun {y V} d o n => (Submodule.Quotient.mk_eq_zero _).2 ?_, fun {y U V W} u v _ o i e s => ?_, fun d l o => ?_⟩
    · have z := f.mem_Z.1 d.1
      rw [← of_spread z (ov o)]
      refine of_mem_on ((ov o).on_dom (mem_dom_spread z _)) fun x m a ha => by_contra fun ne => notMem_supp.2 (fun v => ?_) m
      obtain ⟨j, e⟩ := n v a ha
      exact ⟨a ^ j, fun m => ne (x.isPrime.mem_of_pow_mem j m), e⟩
    · exact (congrArg q (symbol_ext (U := up U) (W := up W) (ov o) ⟨⟨u.hom, u.map_mem⟩, ⟨v.hom, v.map_mem⟩, i, e, s⟩ _)).trans (map_add ..)
    · exact congrArg q ((congrArg _ (d.2 _ l)).trans (symbol_spec (f.mem_Z.1 d.1) (f.pt_mono l) (ov o) _))
  have key : Test.lift (fun y V => l y V) (f.pull t) = q t := by
    refine mem_of_twist_gen (P := LinearMap.eqLocus (Test.lift (fun y V => l y V) ∘ₗ f.pull) q) (fun x z g m => ?_) t
    rw [LinearMap.mem_eqLocus, LinearMap.comp_apply]
    by_cases n : x ∈ X.zeros J
    · have s := twist_mem_on g (gen_mem_on (C := C) (ρ := ρ) (fun _ => mem_zeros_of_le n) m)
      rw [eq_zero_of_on (pull_mem_on f s) fun y _ m => y.relevant (le_trans m (ideal_pt_open (h := h) y).le), map_zero]
      exact ((Submodule.Quotient.mk_eq_zero _).2 s).symm
    obtain ⟨y, rfl⟩ := exists_pt_open fg h n
    rw [pull_twist, pull_open_gen, gen, gen, twist_symbol z (Point.over _), twist_symbol (f.mem_Z.2 z) y.over,
      Test.lift_symbol fam (f.mem_Z.2 z) (y.over.twist _)]
    have (I : Ideal X.A) (_ : X.Homog I) (e : (f.pt y).ideal = I) : X.O.quot I = (f.pt y).sheaf := by subst e; rfl
    exact congrArg (fun V : X.Mod => q (C.symbol ρ (f.pt y) (V.twist g) m)) (this y.ideal ⟨y.homog.out⟩ (ideal_pt_open (h := h) y))
  exact (Submodule.Quotient.mk_eq_zero _).1 (key.symm.trans (by rw [z, map_zero]))

variable {B : Type*} [AddCommGroup B] {l : X.Mod → B}

variable (l) in
def special (s : X.Form) (V : X.Mod) : B := l (Mod.coker (V.mul s)) - l (Mod.ker (V.mul s))

theorem on_ker_mul (o : X.Coherent V) (s : X.Form) : (Mod.ker (V.mul s)).IsCoherentSupportedIn {x | s.val ∈ x.ideal} :=
  ⟨(Mod.IsCoherentSupportedIn.sub ⟨o, le_rfl⟩ _).1, fun _ m => by_contra fun n => supp_ker_mul V s n m⟩

theorem on_coker_mul (o : X.Coherent V) (s : X.Form) : (Mod.coker (V.mul s)).IsCoherentSupportedIn {x | s.val ∈ x.ideal} :=
  ⟨(Mod.IsCoherentSupportedIn.quot (V := V.twist s.deg) ⟨o, le_rfl⟩ _).1, fun _ m => by_contra fun n => supp_coker_mul V s n m⟩

variable {s : X.Form} (a : IsAdditive {x | s.val ∈ x.ideal} l)
include a

theorem special_eq_zero (o : V.IsCoherentSupportedIn {x | s.val ∉ x.ideal}) : special l s V = 0 := by
  rw [special, a.null, a.null, sub_self]
  · exact (((o.sub _).inter (on_ker_mul o.1 s)).mono fun _ h => h.1 h.2).null
  · exact ((((o.twist _).quot _).inter (on_coker_mul o.1 s)).mono fun _ h => h.1 h.2).null

theorem special_of_on (o : V.IsCoherentSupportedIn {x | s.val ∈ x.ideal}) : special l s V = l (V.twist s.deg) - l V := by
  rw [special, ← neg_sub, a.ker_sub_coker o (o.twist _), neg_sub]

theorem special_sheaf {x : X.Point} (n : s.val ∉ x.ideal) : special l s x.sheaf = l (Mod.coker (x.sheaf.mul s)) := by
  refine sub_eq_self.2 (a.null ?_)
  rintro ⟨v, h⟩
  obtain ⟨b, rfl⟩ := Submodule.mkQ_surjective x.ideal v
  convert zero_mem (X.torsion (Mod.ker (x.sheaf.mul s)))
  exact (Submodule.Quotient.mk_eq_zero _).2 ((x.isPrime.mem_or_mem ((Submodule.Quotient.mk_eq_zero _).1 h)).resolve_left n)

theorem special_twist (o : X.Coherent V) (g : X.G) : special l s (V.twist g) = special (fun N => l (N.twist g)) s V := by
  refine congrArg₂ (· - ·) (a.of_bijective (on_coker_mul (V := V.twist g) o s) ⟨.id, ?_⟩ bijective_id) rfl
  rintro d _ ⟨v, h, rfl⟩
  exact ⟨v, show v ∈ V.deg (d + g + s.deg) from add_right_comm d s.deg g ▸ h, rfl⟩

theorem isAdditive_special : IsAdditive .univ (special l s) where
  null n := special_eq_zero a (.of_null n)
  exact {U V W} u v o i e su := by
    have hU := (o.of_injective u i).1
    have hW := (o.of_surjective v su).1
    have K {U V : X.Mod} (u : U ⟶ V) : ∃ f : Mod.ker (U.mul s) ⟶ Mod.ker (V.mul s), ∀ m, (f m).1 = u m.1 :=
      ⟨⟨u.hom.restrict fun m h => (map_smul u.hom s.val m).symm.trans ((congrArg u.hom h).trans (map_zero _)), u.map_mem⟩, fun _ => rfl⟩
    have Q {U V : X.Mod} (u : U ⟶ V) : ∃ f : Mod.coker (U.mul s) ⟶ Mod.coker (V.mul s),
        ∀ m, f (Submodule.Quotient.mk m) = Submodule.Quotient.mk (u m) :=
      ⟨⟨Submodule.mapQ _ _ u.hom (by rintro _ ⟨m, rfl⟩; exact ⟨u m, (map_smul u.hom s.val m).symm⟩),
        by rintro g _ ⟨m, h, rfl⟩; exact ⟨_, u.map_mem h, rfl⟩⟩, fun _ => rfl⟩
    obtain ⟨⟨f₁, e₁⟩, ⟨f₂, e₂⟩, ⟨f₄, e₄⟩, f₅, e₅⟩ := And.intro (K u) (And.intro (K v) (And.intro (Q u) (Q v)))
    obtain ⟨f₃, p, q⟩ := Tor.snake (a := u) (a' := v) (b := Mod.twistMap u s.deg) (b' := Mod.twistMap v s.deg) (f₁ := U.mul s) (f₂ := V.mul s)
      (f₃ := W.mul s) (π := (U.twist s.deg).toQuot (U.mul s).hom.range) (fun m => (map_smul u.hom s.val m).symm)
      (fun m => (map_smul v.hom s.val m).symm) e su i e (LinearMap.exact_map_mkQ_range _)
    have h₀ := a.image_of_injOn (on_ker_mul hU s) f₁ (.of_injective fun m n h => Subtype.ext (i (by rw [← e₁, ← e₁]; exact congrArg _ h)))
    have h₁ := a.image_add_image (on_ker_mul o.1 s) f₁ f₂ (.of_exact fun m => by
      rw [Subtype.ext_iff, e₂]
      refine (e _).trans ⟨fun ⟨n, h⟩ => ⟨⟨n, i ?_⟩, Subtype.ext ((e₁ _).trans h)⟩, fun ⟨n, h⟩ => ⟨n.1, by rw [← e₁, ← h]⟩⟩
      exact (map_smul u.hom s.val n).trans (((congrArg (s.val • ·) h).trans m.2).trans (map_zero _).symm))
    have h₂ := a.image_add_image (on_ker_mul hW s) f₂ f₃ (.of_exact fun m =>
      (p m).trans ⟨fun ⟨n, z, h⟩ => ⟨⟨n, z⟩, Subtype.ext ((e₂ _).trans h)⟩, fun ⟨n, h⟩ => ⟨n.1, n.2, by rw [← e₂, ← h]⟩⟩)
    have h₃ := a.image_add_image (on_coker_mul hU s) f₃ f₄ (.of_exact ((Submodule.Quotient.mk_surjective _).forall.2 fun m => by
      rw [e₄]; exact (Submodule.Quotient.mk_eq_zero _).trans (q m).symm))
    have h₄ := a.image_add_image (on_coker_mul o.1 s) f₄ f₅ (.of_exact ((Submodule.Quotient.mk_surjective _).forall.2 fun m => by
      refine ⟨fun h => ?_, fun ⟨n, h⟩ => ?_⟩
      · obtain ⟨w, h⟩ := (Submodule.Quotient.mk_eq_zero _).1 ((e₅ m).symm.trans h)
        obtain ⟨w, rfl⟩ := su w
        obtain ⟨n, h⟩ := (e (m - s.val • w)).1 (by rw [map_sub, map_smul, sub_eq_zero]; exact h.symm)
        exact ⟨Submodule.Quotient.mk n, (e₄ n).trans ((Submodule.Quotient.eq _).2 ⟨-w, by simp [h]⟩)⟩
      obtain ⟨n, rfl⟩ := Submodule.Quotient.mk_surjective _ n
      rw [← h, e₄, e₅, e.apply_apply_eq_zero]; rfl))
    have h₅ := a.image_of_surjOn (on_coker_mul hW s) f₅ (.of_surjective ((Submodule.Quotient.mk_surjective _).forall.2 (su.forall.2 fun m => ⟨_, e₅ m⟩)))
    simp only [special]
    rw [← h₁, ← h₂, ← h₃, ← h₄, ← h₀, ← h₅]; abel

end ArthurParameters.Cut.Stack
