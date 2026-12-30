import Gln.GaussianModel.ArthurParameters.Degeneration.Stack.TwistSupport
import Gln.GaussianModel.Ramanujan.Cycles.Tor.Pullback

noncomputable section
namespace ArthurParameters.Cut.Stack
open RamanujanBound Variety Function CategoryTheory Covering RightExact
open Test (twist)
variable {k : Type} [Field k] {X Y W : Variety k} {Γ M : Type} [Group Γ] [AddCommGroup M] [Module ℂ M] {C : X.Covering Γ} {D : Y.Covering Γ}
  {E : W.Covering Γ} {ρ : Representation ℂ Γ M} {c : X.Point → M} {V : X.Mod}

instance (priority := 50) noetherian [Algebra.FiniteType k X.A] : IsNoetherianRing X.A := Algebra.FiniteType.isNoetherianRing k X.A

theorem like_pull_quot (f : Map Y X) (I : Ideal X.A) [X.Homog I] (J : Ideal Y.A) [Y.Homog J] (le : I.map f.ring ≤ J)
    (ge : ∀ y : Y.Point, ∀ a ∈ J, ∃ b ∉ y.ideal, b * a ∈ I.map f.ring) : Mod.Like .univ (f.pull (X.O.quot I)) (Y.O.quot J) := by
  let u : (X.A ⧸ I) →ₛₗ[f.ring] Y.A ⧸ J := Submodule.mapQ I J f.ring.toSemilinearMap fun _ h => le (Ideal.mem_map_of_mem f.ring h)
  let v := f.pullDesc (X.O.quot I) (Y.O.quot J) u (by rintro g _ ⟨a, h, rfl⟩; exact ⟨_, f.map_mem h, rfl⟩)
  let e := f.toPull (X.A ⧸ I) (Submodule.Quotient.mk 1)
  have e₁ (a : X.A) : f.toPull (X.A ⧸ I) (Submodule.Quotient.mk a) = f.ring a • e := by
    rw [← LinearMap.map_smulₛₗ, ← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one]
  have e₂ (b : Y.A) : v (b • e) = Submodule.Quotient.mk b := by
    refine (map_smul v.hom b e).trans ((congrArg (b • ·) (f.descLin_toPull u _)).trans ?_)
    change Submodule.Quotient.mk (b * f.ring 1) = _
    rw [map_one, mul_one]
  have span (m : f.Pull (X.A ⧸ I)) : ∃ b : Y.A, b • e = m :=
    Map.Pull.induction f ((Submodule.mkQ_surjective I).forall.2 fun a => ⟨_, (e₁ a).symm⟩)
      (fun _ _ ⟨a, p⟩ ⟨b, q⟩ => ⟨a + b, by rw [add_smul, p, q]⟩) (fun b _ ⟨a, p⟩ => ⟨b * a, by rw [mul_smul, p]⟩) m
  have kill : I.map f.ring ≤ (LinearMap.toSpanSingleton Y.A _ e).ker := Ideal.map_le_iff_le_comap.2 fun a h =>
    (e₁ a).symm.trans (by rw [(Submodule.Quotient.mk_eq_zero I).2 h, map_zero])
  refine .of_isoOn v fun y _ => ⟨(injOn_iff (S := .univ)).2 (fun y _ m z => ?_) y trivial,
    SurjOn.of_surjective (S := .univ) ((Submodule.mkQ_surjective J).forall.2 fun b => ⟨_, e₂ b⟩) y trivial⟩
  obtain ⟨a, rfl⟩ := span m
  obtain ⟨b, n, h⟩ := ge y a ((Submodule.Quotient.mk_eq_zero J).1 ((e₂ a).symm.trans z))
  exact ⟨b, n, (mul_smul ..).symm.trans (kill h)⟩

variable [Algebra.FiniteType k X.A]

theorem exists_projDimLE {I : Ideal X.A} (h : X.SmoothAlong I) : ∃ n, ∀ V : X.Mod, X.ProjDimLE (X.zeros I) V n := by
  obtain ⟨n, φ, s⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.1 ‹Algebra.FiniteType k X.A›
  refine ⟨n, fun V => h.regular.projDimLE_of_height fun x _ => ?_⟩
  have := (Ideal.height_le_ringKrullDim_of_ne_top x.isPrime.ne_top).trans (ringKrullDim_le_of_surjective φ.toRingHom s)
  simp only [MvPolynomial.ringKrullDim_of_isNoetherianRing, ringKrullDim_eq_zero_of_field, zero_add] at this
  exact WithBot.coe_le_coe.1 (by simpa using this)

variable [C.Smooth] (f : D.Hom C) (t : C.Test ρ)

section
variable [IsNoetherianRing Y.A]

theorem finOn_tor (h : V.IsCoherentSupportedIn (C.dom ρ c)) : FinOn (D.dom ρ (c ∘ f.pt)) (f.tor V) :=
  let ⟨_, d⟩ := exists_projDimLE (Smooth.out (C := C))
  (f.toMap.finOn_tor h fun x m => d V x m.1).mono f.preimage_dom

theorem pull_of (h : V.IsCoherentSupportedIn (C.dom ρ c)) : f.pull (C.of ρ c V) = altSum (D.of ρ (c ∘ f.pt)) (f.tor V) :=
  (isRule_altSum f.rightExact (· ∘ f.pt) (fun _ _ => finOn_tor f) fun _ _ _ _ _ _ => id).extend_of h

theorem pull_of_acyclic (h : V.IsCoherentSupportedIn (C.dom ρ c)) (a : f.Acyclic D.Z V) : f.pull (C.of ρ c V) = D.of ρ (c ∘ f.pt) (f.toMap.pull V) :=
  (pull_of f h).trans (altSum_eq_first fun n => of_null (((finOn_tor f h).each _).null_of_disjoint (a n)))

theorem pull_twist (g : X.G) : f.pull (twist g t) = twist (f.deg g) (f.pull t) := by
  refine LinearMap.congr_fun (f := f.pull ∘ₗ twist g) (g := twist (f.deg g) ∘ₗ f.pull) (Test.hom_ext fun c V _ o => ?_) t
  rw [LinearMap.comp_apply, LinearMap.comp_apply, twist_of o, pull_of _ o, pull_of _ (o.twist g),
    map_altSum _ ((finOn_tor f o).zero (isAdditive_of ..))]
  exact altSum_congr fun n => ((f.like_tor_twist V g n).apply_eq (isAdditive_of ..) ((finOn_tor f (o.twist g)).each n)).trans
    (twist_of ((finOn_tor f o).each n) _).symm

variable {t} in
theorem pull_mem_on {S : Set X.Point} (h : t ∈ supported C ρ S) : f.pull t ∈ supported D ρ (f.pt ⁻¹' S) := by
  refine on_le (P := (supported D ρ (f.pt ⁻¹' S)).comap f.pull) (fun c V o s => ?_) h
  rw [Submodule.mem_comap, pull_of f o]
  exact finsum_induction (· ∈ supported D ρ _) (zero_mem _) (fun _ _ => add_mem) fun n =>
    zsmul_mem (of_mem_on ((finOn_tor f o).each n) fun _ m => s (f.rightExact.supp_tor V n m)) _

theorem pull_gen (flat : f.FlatOn D.Z) {x : X.Point} {y : Y.Point} (e : f.pt y = x)
    (ge : ∀ w : Y.Point, ∀ a ∈ y.ideal, ∃ b ∉ w.ideal, b * a ∈ x.ideal.map f.ring) (m : M) : f.pull (C.gen ρ x m) = D.gen ρ y m := by
  subst e
  by_cases z : f.pt y ∈ C.Z; swap
  · rw [gen_of_notMem z, gen_of_notMem (f.mem_Z.not.2 z), map_zero]
  have d := mem_dom_spread (ρ := ρ) z m
  have d' := f.preimage_dom d
  rw [gen_eq_of z, pull_of_acyclic f ((f.pt y).over.on_dom d) (acyclic_of_injOn (T := f.rightExact) flat _),
    ← (like_pull_quot f.toMap _ y.ideal (f.le_pt.1 le_rfl) ge).symm.apply_eq (isAdditive_of ..) (y.over.on_dom d'), of_sheaf d',
    comp_apply, spread_self z]

end

theorem pull_comp [Algebra.FiniteType k Y.A] [IsNoetherianRing W.A] [D.Smooth] (g : E.Hom D) : (f.comp g).pull t = g.pull (f.pull t) := by
  refine LinearMap.congr_fun (g := g.pull ∘ₗ f.pull) (Test.hom_ext fun c V _ o => ?_) t
  have h := finOn_tor f o
  rw [LinearMap.comp_apply, pull_of _ o, pull_of _ o, map_altSum g.pull (h.zero (isAdditive_of ..)),
    show c ∘ (f.comp g).pt = (c ∘ f.pt) ∘ g.pt from funext fun x => congrArg c (f.pt_comp g.toMap x)]
  exact (f.altSum_tor_comp g.toMap h.null (fun n => finOn_tor g (h.each n)) (isAdditive_of ..)).trans
    (altSum_congr fun n => (pull_of g (h.each n)).symm)

end ArthurParameters.Cut.Stack
