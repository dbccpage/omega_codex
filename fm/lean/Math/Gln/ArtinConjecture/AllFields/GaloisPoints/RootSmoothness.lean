import Gln.ArtinConjecture.AllFields.GaloisPoints.NormalityAndFlatness
import Gln.ArtinConjecture.AllFields.GaloisPoints.TangentDimension
import Gln.ArtinConjecture.AllFields.GaloisPoints.Coincidences.LocalCupProducts
namespace ArtinAllFields.Gal
open ArtinSoluble ArtinSoluble.CA IsLocalRing Module Tate Count
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {n : ℕ} {b : Frame F} {S : F.Lev} {z : Point (Y n b S)} {v : F.Prime}

namespace RootLocusSmooth
section
variable {A k : Type} [CommRing A] [IsCNL A] [Field k] [Algebra A k]

variable (v A k) in
def LocalAdditiveClasses : Submodule k (Dec v → k) where
  carrier := {u | IsCont A u ∧ ∀ g g', u (g * g') = u g + u g'}
  zero_mem' := ⟨.const 0, by simp⟩
  add_mem' a c := ⟨a.1.add c.1, fun _ _ => by simp only [Pi.add_apply, a.2, c.2]; ring⟩
  smul_mem' r _ a := ⟨a.1.const_smul r, fun _ _ => by simp [a.2, mul_add]⟩

noncomputable def toD : Loc F.K.toSubgroup v.place →ₜ* Dec v :=
  ⟨.mk' (fun g => ⟨⟨g, g.2.2⟩, g.2.1⟩) fun _ _ => rfl, (continuous_subtype_val.subtype_mk _).subtype_mk _⟩

theorem toD_surjective : Function.Surjective (toD (v := v)) := fun g => ⟨⟨g.1, g.2, g.1.2⟩, rfl⟩

variable (A) in
noncomputable def sym (c u : Dec v → k) : k := localInvariantCoeff A fun a b : Loc F.K.toSubgroup v.place => c (toD a) * u (toD b)

theorem eps_one (p0 : (p : k) = 0) (ψ : ℤ_[p] →+* k) (g : F.G) : ψ (F.ε g) = 1 := by
  have := map_dvd ψ (F.mu g g.2)
  rwa [map_natCast, p0, zero_dvd_iff, map_sub, map_one, sub_eq_zero] at this

variable (hp : (p : A) ∈ nonunits A)
include hp

variable (v) in
theorem exists_form (p0 : (p : k) = 0) :
    ∃ Φ : LocalAdditiveClasses v A k →ₗ[k] LocalAdditiveClasses v A k →ₗ[k] k, (∀ c u, Φ c u = sym A c.1 u.1) ∧ ∀ c, (∀ u, Φ c u = 0) → ∀ g, c.1 g = 0 := by
  let r : MatRep (Loc F.K.toSubgroup v.place) Unit k := 1
  have t : IsTate A r r := ⟨hp, fun _ _ => .const _,
    (MatRep.tate_eq_dual (ρ := r) p0 fun g h => F.mu g h.2).trans (MonoidHom.ext fun _ => Matrix.transpose_one)⟩
  have lin (g x) : r.lin g x = x := funext fun _ => by rw [GaloisCoincidences.lin_unit]; simp [r]
  let L : LocalAdditiveClasses v A k →ₗ[k] contCocycles A r.lin ∅ := ⟨⟨fun u => ⟨fun g _ => u.1 (toD g),
    fun g g' => by rw [lin]; exact funext fun _ => u.2.2 (toD g) (toD g'), .pi fun _ => u.2.1.comp toD.continuous, by simp⟩,
    fun _ _ => rfl⟩, fun _ _ => rfl⟩
  refine ⟨(t.form k).compl₁₂ L L, fun c u => congrArg (localInvariantCoeff A) (funext₂ fun a b => ?_), fun c h g => ?_⟩
  · change ∑ _i : Unit, (u.1 (toD a * toD b) - u.1 (toD a)) • c.1 (toD a) = _
    simp [u.2.2, mul_comm]
  · obtain ⟨x, hx⟩ := t.mem_range_cobd (L c).2 fun u hu => h ⟨fun g => u ⟨g.1, g.2, g.1.2⟩ (),
      (hu.cont.map (LinearMap.proj ())).comp (by fun_prop), fun g g' => by
        have := hu.mul ⟨g.1, g.2, g.1.2⟩ ⟨g'.1, g'.2, g'.1.2⟩
        rw [lin] at this; exact congrFun this ()⟩
    obtain ⟨g, rfl⟩ := toD_surjective g
    have := congrFun hx g
    rw [cobd_apply, lin, sub_self] at this
    exact (congrFun this ()).symm

theorem sym_cobd (p0 : (p : k) = 0) {c u H : Dec v → k} (co : IsCont A H) (e : ∀ g g', c g * u g' = H g' - H (g * g') + H g) :
    sym A c u = 0 := by
  obtain ⟨ψ⟩ := padicHom_nonempty (A := A) hp
  refine (congrArg (localInvariantCoeff A) (funext₂ fun a b => ?_)).trans (localInvariant_coboundary hp (co.comp toD.continuous))
  rw [e, d1, ep_eq_map_eps hp ψ, Algebra.smul_def, show algebraMap A k (ψ (eps p a)) = 1 from eps_one p0 ((algebraMap A k).comp ψ) (toD a).1, one_mul]
  rfl

theorem sym_sigma [IsDomain A] (ne : (p : A) ≠ 0) (ψ : ℤ_[p] →+* A) (l : Dec v →ₜ* Multiplicative ℤ_[p]) :
    sym A (fun g : Dec v => algebraMap A k (ψ (F.dε g))) (fun g => algebraMap A k (ψ (l g).toAdd)) = 0 := by
  have cl : Continuous fun g => (l (toD g)).toAdd := l.continuous.comp toD.continuous
  have ep (a : Loc F.K.toSubgroup v.place) : ep A a.1 = ψ (F.ε (toD a)) := ep_eq_map_eps hp ψ _
  have c2 : IsTateTwistTwoCocycle A fun a b : Loc F.K.toSubgroup v.place => ψ (F.dε (toD a) * (l (toD b)).toAdd) :=
    ⟨hp, IsCont.padic hp ψ (((F.continuous_dε.comp toD.continuous.subtype_val).comp continuous_fst).mul (cl.comp continuous_snd)),
      fun a b d => by simp [ep, F.dε_mul]; ring⟩
  have := (c2.localInvariant_map (LinearMap.mulLeft A (F.q : A))).symm.trans <|
    (congrArg (localInvariantCoeff A) (funext₂ fun a b => by simp [d1, ep, F.ε_eq]; ring)).trans (localInvariant_coboundary hp (IsCont.padic hp ψ cl))
  obtain ⟨m, -, hq⟩ := F.q_spec
  have k := c2.localInvariant_map (Algebra.linearMap A k)
  rw [(mul_eq_zero.1 this).resolve_left (by simp [hq, ne])] at k
  simpa [sym] using k
end

theorem exists_cond (cl : Clean n b S) (hp : (p : Y n b S) ∈ z.ker) (B : LocBasis v) (c : LocalAdditiveClasses v (Y n b S) z.k) {γ : Dec v}
    (hγ : F.ε γ = 1) (ne : c.1 γ ≠ 0) : ∃ j, ∀ u : LocalAdditiveClasses v (Y n b S) z.k, sym (Y n b S) c.1 u.1 = 0 → u.1 B.s = 0 →
      (∀ m ≠ j, u.1 (B.g m) = 0) → u.1 (B.g j) = 0 := by
  have pm := (isLocPt_universalPoint n b S).p_mem
  have p0 : (p : z.k) = 0 := by simpa using hp
  have := (CharP.charP_iff_prime_eq_zero Fact.out).2 p0
  have := cl.isDomain
  obtain ⟨ψ⟩ := padicHom_nonempty (A := Y n b S) pm
  obtain ⟨Φ, eΦ, nd⟩ := exists_form v pm p0
  let κ := (algebraMap _ z.k).comp ψ
  have co {f : Dec v → ℤ_[p]} (h : Continuous f) : IsCont (Y n b S) fun g => κ (f g) := (IsCont.padic pm ψ h).algebraMap z.k
  let l (j) : LocalAdditiveClasses v (Y n b S) z.k := ⟨fun g => κ (B.l j g).toAdd, co (B.l j).continuous, by simp⟩
  let σ : LocalAdditiveClasses v (Y n b S) z.k := ⟨fun g => κ (F.dε g), co (F.continuous_dε.comp continuous_subtype_val), by simp [F.dε_mul, eps_one p0]⟩
  have σl (j) : Φ σ (l j) = 0 :=
    (eΦ _ _).trans (sym_sigma pm (by simpa using cl.nice.notMem ∅ (a := none) (by simp)) ψ _)
  have sum (c u : LocalAdditiveClasses v (Y n b S) z.k) (h : u.1 B.s = 0) : Φ c u = ∑ j, u.1 (B.g j) * Φ c (l j) := by
    let w := u - ∑ j, u.1 (B.g j) • l j
    have : w = 0 := Subtype.ext <| funext <| hom_eq_zero hp B w.2.1 w.2.2 (by simp [w, h, l, (B.tors _).1 B.s_mem]) (by simp [w, l, B.dual])
    simpa only [map_sum, map_smul, smul_eq_mul] using congrArg (Φ c) (sub_eq_zero.1 this)
  obtain ⟨j, hj⟩ : ∃ j, Φ c (l j) ≠ 0 := by
    by_contra! h
    obtain ⟨e, he⟩ : ∃ e, Φ σ e ≠ 0 := by
      by_contra! k
      exact (IsUnit.map κ (not_not.1 fun m => B.witness (PadicInt.ker_toZMod.ge m))).ne_zero (nd σ k (B.g 0))
    have es : e.1 B.s ≠ 0 := fun k => he (by simp [sum σ e k, σl])
    have line (c) (h : ∀ j, Φ c (l j) = 0) (u) : Φ c u = u.1 B.s / e.1 B.s * Φ c e := by
      simpa [h, sub_eq_zero] using sum c (u - (u.1 B.s / e.1 B.s) • e) (by simp [es])
    have s0 : σ.1 γ = 0 := by
      have := F.ε_eq γ
      rw [hγ, Units.val_one, left_eq_add] at this
      exact (congrArg κ ((mul_eq_zero.1 this).resolve_left F.cast_q_ne_zero)).trans κ.map_zero
    simpa [s0, he, ne] using nd (Φ σ e • c - Φ c e • σ) (fun u => by simp [line c h u, line σ σl u]; ring) γ
  refine ⟨j, fun u h hs hm => ?_⟩
  rw [← eΦ, sum c u hs, Fintype.sum_eq_single j fun m k => by rw [hm m k, zero_mul]] at h
  exact (mul_eq_zero.1 h).resolve_right hj

theorem dloss_one (cl : Clean n b S) (hp : (p : Y n b S) ∈ z.ker) {α : Root F n} (hα : (upt n b S).rootIdeal α ≤ z.ker)
    {γ : Dec α.v} (hγ : F.ε γ = 1) (ne : (z.pt.loc α.v γ).y α.i α.k ≠ 0) (P : (Dec α.v → Mat n z.k) → Prop) : DiagonalDimensionDrop P 1 := by
  have B := basis cl.toOk α.wild
  have tr (g : Dec α.v) := (fl z).tri _ α.wild g g.2
  obtain ⟨d, di⟩ : ∃ d : Dec α.v →* z.kˣ, ∀ g : Dec α.v, (z.pt.loc α.v g).y α.i α.i = d g := ⟨ch (fl z) α.wild α.i, fun _ => rfl⟩
  have dk (g : Dec α.v) : (z.pt.loc α.v g).y α.k α.k = d g := (root_δ hα g g.2).symm.trans (di g)
  have co {f : Dec α.v → z.k} (h : IsCont (Y n b S) f) : IsCont (Y n b S) fun g => f g / d g := by
    have : IsCont (Y n b S) fun g : Dec α.v => f g * (z.pt.loc α.v (g⁻¹ : Dec α.v)).y α.i α.i :=
      h.mul ((loc_cont (fl z) α.v α.i α.i).comp (by fun_prop))
    simpa only [di, map_inv, Units.val_inv_eq_inv_val, div_eq_mul_inv] using this
  let c : LocalAdditiveClasses α.v (Y n b S) z.k := ⟨fun g => (z.pt.loc α.v g).y α.i α.k / d g,
    co ((loc_cont (fl z) α.v α.i α.k).comp continuous_subtype_val), fun g g' => by
      simp only [Subgroup.coe_mul, loc_mul (fl z), triangularAlgebraMul_eq_mul_of_triangular _ (tr g) (tr g'), mul_next (tr g) (tr g') (pos_root α), di, dk, map_mul, Units.val_mul]
      field⟩
  obtain ⟨j, hj⟩ := exists_cond cl hp B c hγ (div_ne_zero ne (d γ).ne_zero)
  refine cut_of {(j, α.i)}ᶜ (fun a => ev z α.v (B.g a.1) a.2 a.2) (by simp [Finset.card_compl]) fun h ⟨_, t⟩ e g i => ?_
  have all (i) := (low (i := i) (l := i) α.wild t (fun g => fil_zero.2 (t.tri g)) rfl).eq_zero hp α.wild B (fun _ _ => rfl) (t.tors _ B.s_mem i)
  have e (m i) (k : (m, i) ≠ (j, α.i)) : h (B.g m) i i = 0 := e (m, i) (by simpa using k)
  have hk := all α.k fun m => e _ _ (by simp [(root_ne α).symm])
  refine all i (fun m => ?_) g
  obtain k | ⟨⟨⟩⟩ := ne_or_eq (m, i) (j, α.i)
  · exact e _ _ k
  let u : LocalAdditiveClasses α.v (Y n b S) z.k := ⟨fun g => h g α.i α.i / d g, co (t.cont _ _), fun g g' => by
    simp only [t.mul, Matrix.add_apply, mul_diag (t.tri g) (tr g'), mul_diag (tr g) (t.tri g'), di, map_mul, Units.val_mul]
    field⟩
  simpa [u] using hj u (sym_cobd (H := fun g => h g α.i α.k / d g - u.1 g * c.1 g) (isLocPt_universalPoint n b S).p_mem (by simpa using hp)
    ((co (t.cont _ _)).sub (u.2.1.mul c.2.1)) fun g g' => by
      rw [u.2.2, c.2.2]
      simp only [u, c, t.mul, Matrix.add_apply, mul_next (t.tri g) (tr g') (pos_root α), mul_next (tr g) (t.tri g') (pos_root α),
        di, dk, hk, map_mul, Units.val_mul]
      field) (by simp [u, t.tors _ B.s_mem]) fun m k => by simp [u, e m α.i (by simpa)]
end RootLocusSmooth

theorem Clean.tangentDim_root (cl : Clean n b S) {α : Root F n} (hz : z.ker = (upt n b S).rootIdeal α ⊔ I0 n b S) (h : IsFree ∅ z) :
    z.tangentDim (ts n b S) ≤ expectedDimension n S := by
  have hα : (upt n b S).rootIdeal α ≤ z.ker := hz ▸ le_sup_left
  have hp := h.p_mem
  obtain ⟨-, only, ind, γ, m, hγ, ne⟩ := h.root cl.toOk α hα (by
    have := (cl.nice_root α).dim_eq .univ (z := z) (by simpa using hz)
    simp at this; omega)
  suffices ∀ v, Wild v → Loss z v ∅ 0 by simpa using sum_loss (s := ∅) h 0 fun v m => this v (by simpa using m)
  intro v hv
  obtain k | rfl := ne_or_eq v α.v
  · exact loss_zero hp hv (basis cl.toOk hv) (indep_distinct hv (ind v hv k))
  have pr := pos_root α
  refine ((RootLocusSmooth.dloss_one cl hp hα (γ := ⟨γ, m⟩) hγ ne _).total hv (fun a => if a = (α.i, α.k) then -1 else 0) ?_ (by simp [pr])).loss hp hv
  rintro ⟨i, l⟩ m
  split_ifs with k
  · exact rootDimensionDrop_neg_one hp hv (basis cl.toOk hv)
  refine rootDimensionDrop_zero_of_ne hp hv ?_
  contrapose! k
  obtain ⟨c, hc⟩ := (only _).1 (rel_root α.wild fun g m _ => k g m)
  have x := congrFun hc i
  have y := congrFun hc l
  simp only [mem_roots] at m
  simp only [rootVec, Pi.sub_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul, Prod.mk.injEq, ← pos_inj (up α.v), m.ne, m.ne', if_true, if_false] at x y ⊢
  split_ifs at x y <;> omega

end ArtinAllFields.Gal
