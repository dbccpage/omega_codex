import Gln.ArtinConjecture.AllFields.PadicFamilies.Soluble.Obstruction.AuxiliaryPrimes
import Gln.ArtinConjecture.AllFields.Monodromy.FiniteGeneration
noncomputable section
namespace ArtinAllFields.SL.SolubleObstruction
open ArtinSoluble ArtinSoluble.CA Gal Framed IsLocalRing
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : ArtinAllFields.Fld E} {n : ℕ} {v : F.Prime} {H H' Z : Type} [Group H] [Group H'] [CommGroup Z] {r s : F.G → H}

variable (v r) in
structure LocHom : Prop where
  sm : DiscreteCohomology.SmoothOn v.place.D r
  mul : ∀ g ∈ Dec v, ∀ h ∈ Dec v, r (g * h) = r g * r h

theorem LocHom.map (h : LocHom v r) (f : H →* H') : LocHom v fun g => f (r g) :=
  ⟨h.1.comp₂ h.1 fun a _ => f a, fun a ha b hb => by rw [h.2 a ha b hb, map_mul]⟩

def LocHom.hom (h : LocHom v r) : v.D →* H := .mk' (fun g => r ⟨g, g.2.2⟩) fun a b => h.2 ⟨a, a.2.2⟩ a.2.1 ⟨b, b.2.2⟩ b.2.1

theorem LocHom.const (h : LocHom v r) : IsLocallyConstant h.hom := by
  obtain ⟨U, e⟩ := h.1
  refine (IsLocallyConstant.iff_exists_open _).2 fun a => ⟨{b | (a⁻¹ * b).1 ∈ U}, U.isOpen'.preimage (by fun_prop), by simp, fun b hb => ?_⟩
  exact mul_inv_cancel_left a b ▸ e ⟨a, a.2.2⟩ ⟨_, (a⁻¹ * b).2.2⟩ a.2.1 (a⁻¹ * b).2.1 hb

theorem LocHom.of (c : IsLocallyConstant fun g : v.D => r ⟨g, g.2.2⟩) (mul : ∀ g ∈ Dec v, ∀ h ∈ Dec v, r (g * h) = r g * r h) : LocHom v r := by
  obtain ⟨V, hV, s⟩ := (mem_nhds_subtype _ _ _).1 (c.eventually_eq 1)
  obtain ⟨U, hU⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one isOpen_interior (mem_interior_iff_mem_nhds.2 hV)
  refine ⟨⟨U, fun a u ha hu m => ?_⟩, mul⟩
  rw [mul a ha u hu, show r u = r 1 from @s ⟨u, hu, u.2⟩ (interior_subset (s := V) (hU m)), ← mul a ha 1 (one_mem _), mul_one]

theorem exists_locHom (f : v.D →* H) (c : IsLocallyConstant f) : ∃ r, LocHom v r ∧ ∀ g (h : g ∈ Dec v), r g = f ⟨g, h, g.2⟩ := by
  choose! r e using fun g (h : g ∈ Dec v) => exists_eq (a' := f ⟨g, h, g.2⟩)
  exact ⟨r, .of (by convert c with g; exact e _ g.2.1) fun g hg h hh => by rw [e g hg, e h hh, e _ (mul_mem hg hh), ← map_mul]; rfl, e⟩

theorem LocHom.eq (hr : LocHom v r) (hs : LocHom v s) (d : Deep v) (a : r (tau v) = s (tau v)) (b : r (frob v) = s (frob v)) {g} (hg : g ∈ Dec v) : r g = s g := by
  obtain ⟨⟨x, _⟩, e, rfl : x = g⟩ := d.marked.1.D_le (H := (hr.hom.eqLocus hs.hom).map v.D.subtype)
    ((v.place.isClosed_D.inter F.K.isClosed).isClosedMap_subtype_val _ ⟨hr.const.prodMk hs.const {x | x.1 ≠ x.2}⟩)
    ⟨⟨_, tau_mem d.not_wild, (tau v).2⟩, a, rfl⟩ ⟨⟨_, frob_mem v, (frob v).2⟩, b, rfl⟩ ⟨hg, g.2⟩
  exact e

theorem exists_cl [TopologicalSpace Z] [IsFiniteZpModule p Z] (f : v.D →ₜ* Z) : ∃ G : v.H →ₜ* Z, ∀ g : v.D, G (cl v.D .univ g) = f g := by
  simp only [cl_coe]
  exact Cl.exists_lift (fun a ha => (not_forall.1 (mt (IsFiniteZpModule.eq_one (p := p)) ha)).imp fun U h => ⟨h, IsFiniteZpModule.exists_pow_mem U⟩) f fun _ h => (h trivial).elim

theorem LocHom.exists_root [Finite Z] (hZ : IsPGroup p Z) {r : F.G → Z} (h : LocHom v r) (t : ∀ g ∈ Tors v, r g = 1) {q : ℕ} (d : ∀ g, ∃ z, z ^ q = r g) :
    ∃ s, LocHom v s ∧ ∀ g ∈ Dec v, s g ^ q = r g := by
  let : TopologicalSpace Z := ⊥
  have : DiscreteTopology Z := ⟨rfl⟩
  have := IsFiniteZpModule.of_isPGroup hZ
  obtain ⟨G, hG⟩ := exists_cl ⟨h.hom, h.const.continuous⟩
  have sur (a : v.H) : ∃ g : v.D, cl v.D .univ g = a := by simp only [cl_coe]; exact toCl_surjective _ _ a
  obtain ⟨k, e, he⟩ := IsFiniteZpModule.exists_equiv (p := p) (G := v.H)
  have d (a : v.H) : ∃ z, z ^ q = G a := by obtain ⟨g, rfl⟩ := sur a; rw [hG]; exact d _
  have t (a : CommGroup.torsion v.H) : G a = 1 := by
    obtain ⟨a, ha⟩ := a; obtain ⟨g, rfl⟩ := sur a; exact (hG g).trans (t _ ⟨g.2.1, ha⟩)
  choose z hz using d
  obtain ⟨f, hf⟩ := IsFiniteZpModule.exists_lift (p := p) fun i => z (e.symm (1, .ofAdd (Pi.single i 1)))
  have eq := IsFiniteZpModule.pi_ext (p := p) (f := f ^ q) (f' := G.comp ((ContinuousMonoidHom.toContinuousMonoidHom e.symm).comp (.inr _ _))) fun i => by
    rw [ContinuousMonoidHom.pow_apply, hf, hz]; rfl
  have key (a : v.H) : f (e a).2 ^ q = G a := by
    conv_rhs => rw [← e.symm_apply_apply a, ← (e a).fst_mul_snd, map_mul, map_mul, he, t, one_mul]
    rw [← ContinuousMonoidHom.pow_apply, eq]; rfl
  let φ : v.D →ₜ* Z := (f.comp (.snd _ _)).comp ((ContinuousMonoidHom.toContinuousMonoidHom e).comp (toCl _ _))
  obtain ⟨s, a, b⟩ := exists_locHom φ.toMonoidHom ((IsLocallyConstant.iff_continuous _).2 φ.continuous)
  exact ⟨s, a, fun g hg => by rw [b g hg]; exact (key _).trans ((congrArg G (cl_coe _).symm).trans (hG _))⟩

theorem const_toZModPow (k : ℕ) : IsLocallyConstant (PadicInt.toZModPow (p := p) k) := (IsLocallyConstant.iff_exists_open _).2 fun a =>
  ⟨_, (IsFiniteZpModule.isClopen_dvd k).isOpen.preimage (continuous_sub_right a), by simp, fun b h => by
    rwa [← RingHom.sub_mem_ker_iff, PadicInt.ker_toZModPow, Ideal.mem_span_singleton]⟩

theorem exists_pow (f : v.D →ₜ* Multiplicative ℤ_[p]) {a : H} {k : ℕ} (e : a ^ p ^ k = 1) : ∃ r, LocHom v r ∧ (∀ g ∈ Tors v, r g = 1) ∧
    (∀ g ∈ Dec v, ∃ m : ℕ, r g = a ^ m) ∧ ∀ g (h : g ∈ Dec v) (m : ℕ), (f ⟨g, h, g.2⟩).toAdd = m → r g = a ^ m := by
  obtain ⟨r, h, hr⟩ := exists_locHom (.mk' (fun g : v.D => a ^ ((f g).toAdd.toZModPow k).val) fun g h => by
    simp only [map_mul, toAdd_mul, map_add, ZMod.val_add, ← pow_eq_pow_mod _ e, pow_add])
    (((const_toZModPow k).comp (a ^ ·.val)).comp_continuous (continuous_toAdd.comp f.continuous))
  refine ⟨r, h, fun g hg => ?_, fun g hg => ⟨_, hr g hg⟩, fun g hg m hm => by simp [hr g hg, hm, ← pow_eq_pow_mod _ e]⟩
  obtain ⟨G, hG⟩ := exists_cl f
  simp [hr g hg.1, (hG ⟨g, hg.1, g.2⟩).symm.trans (G.toMonoidHom.isOfFinOrder hg.2).eq_one']

theorem exists_deep (d : Deep v) {a b : H} (c : Commute a b) {k l : ℕ} (ha : a ^ p ^ k = 1) (hb : b ^ p ^ l = 1) :
    ∃ r, LocHom v r ∧ (∀ g ∈ Tors v, r g = 1) ∧ r (tau v) = a ∧ r (frob v) = b := by
  obtain ⟨f, τ, φ, -⟩ := d.marked.exists_coords
  have τ := τ ⟨tau v, tau_mem d.not_wild, (tau v).2⟩ rfl
  have φ := φ ⟨frob v, frob_mem v, (frob v).2⟩ rfl
  obtain ⟨r, hr, tr, pr, er⟩ := exists_pow (v := v) (.comp ⟨(AddMonoidHom.fst ℤ_[p] ℤ_[p]).toMultiplicative, continuous_fst⟩ f) ha
  obtain ⟨s, hs, ts, ps, es⟩ := exists_pow (v := v) (.comp ⟨(AddMonoidHom.snd ℤ_[p] ℤ_[p]).toMultiplicative, continuous_snd⟩ f) hb
  refine ⟨r * s, ⟨hr.1.comp₂ hs.1 (· * ·), fun g hg h hh => ?_⟩, fun g h => by simp [tr g h, ts g h], ?_, ?_⟩
  · obtain ⟨i, hi⟩ := pr h hh; obtain ⟨j, hj⟩ := ps g hg
    simp only [Pi.mul_apply, hr.2 g hg h hh, hs.2 g hg h hh, hi, hj, (c.pow_pow i j).mul_mul_mul_comm]
  · simp [er _ (tau_mem d.not_wild) 1 (congr($(τ).toAdd.1).trans (by simp)), es _ (tau_mem d.not_wild) 0 (congr($(τ).toAdd.2).trans (by simp))]
  · simp [er _ (frob_mem v) 0 (congr($(φ).toAdd.1).trans (by simp)), es _ (frob_mem v) 1 (congr($(φ).toAdd.2).trans (by simp))]

end ArtinAllFields.SL.SolubleObstruction
