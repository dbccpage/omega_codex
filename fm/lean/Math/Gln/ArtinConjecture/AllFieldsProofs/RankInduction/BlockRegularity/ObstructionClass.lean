import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Duality.LimitFields
import Gln.ArtinConjecture.AllFields.GaloisPoints.LocalGenerators
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.DecompositionCharacterLifts
open ArtinSoluble ArtinSoluble.DiscreteCohomology ArtinSoluble.Dual ArtinAllFields ArtinAllFields.Gal Topology Filter Function

section Uniform
variable {G α : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]

theorem eventually_invariant {f : G → α} (hf : IsLocallyConstant f) : ∀ᶠ u in 𝓝 (1 : G), ∀ a, f (a * u) = f a := by
  have h : ∀ a ∈ (Set.univ : Set G), ∀ᶠ z : G × G in 𝓝 (1, a), f (z.2 * z.1) = f z.2 := fun a _ => by
    have e1 : ∀ᶠ z : G × G in 𝓝 (1, a), f (z.2 * z.1) = f a :=
      ((continuous_snd.mul continuous_fst).tendsto' (1, a) a (by simp)).eventually (hf.eventually_eq a)
    have e2 : ∀ᶠ z : G × G in 𝓝 (1, a), f z.2 = f a :=
      ((continuous_snd : Continuous fun z : G × G => z.2).tendsto' (1, a) a rfl).eventually (hf.eventually_eq a)
    filter_upwards [e1, e2] with z x y using x.trans y.symm
  exact (isCompact_univ.eventually_forall_of_forall_eventually (P := fun u a => f (a * u) = f a) h).mono
    fun u hu a => hu a trivial

end Uniform

variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E}

theorem compactSpace_dec (v : F.Prime) : CompactSpace (Dec v) :=
  have : CompactSpace F.G := LimitField.compactSpace F.K
  isCompact_iff_compactSpace.1 ((v.place.isClosed_D.preimage continuous_subtype_val).isCompact (X := F.G))

theorem exists_normal (v : F.Prime) {P : Dec v → Prop} (h : ∀ᶠ u in 𝓝 (1 : Dec v), P u) :
    ∃ U : OpenNormalSubgroup (𝔾 p), (∀ x ∈ U, x ∈ F.G) ∧ ∀ u : Dec v, u.1.1 ∈ U → P u := by
  rw [(Topology.IsInducing.subtypeVal.comp Topology.IsInducing.subtypeVal).nhds_eq_comap, eventually_comap] at h
  obtain ⟨W, hW, oW, mW⟩ := eventually_nhds_iff.1 h
  obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (G := 𝔾 p) (oW.inter F.K.isOpen)
    ⟨mW, F.G.one_mem⟩
  exact ⟨N, fun x hx => (hN hx).2, fun u hu => hW u.1.1 (hN hu).1 u rfl⟩

theorem exists_smul_cocycle_eq_coboundary (v : F.Prime) {A M : Type} [CommRing A] [AddCommGroup M] [Module A M] (hM : IsTorsionKilledByPow p M)
    (ρ : Dec v →* Module.End A M) (sρ : IsLocallyConstant ρ) (u : A)
    (rel : ∀ m, u • m ∈ Submodule.span A {x | ∃ (g : Dec v) (m' : M), x = ρ g m' - pmul (eps p g.1.1 : ℤ_[p]) m'})
    (κ : Dec v → Dec v → M) (sκ : IsLocallyConstant (uncurry κ))
    (hκ : ∀ a b c, κ (a * b) c + κ a b = ρ a (κ b c) + κ a (b * c)) :
    ∃ β : Dec v → M, IsLocallyConstant β ∧ ∀ a b, u • κ a b = ρ a (β b) - β (a * b) + β a := by
  have := compactSpace_dec v
  have iρ := eventually_invariant sρ
  have iκ : ∀ᶠ u in 𝓝 (1 : Dec v), ∀ a b, κ (a * u) b = κ a b ∧ κ a (b * u) = κ a b := by
    have h := eventually_invariant sκ
    have h1 : ∀ᶠ u in 𝓝 (1 : Dec v), ∀ z : Dec v × Dec v, uncurry κ (z * (u, 1)) = uncurry κ z :=
      ((continuous_id.prodMk continuous_const).tendsto' (1 : Dec v) ((1 : Dec v), (1 : Dec v)) rfl).eventually h
    have h2 : ∀ᶠ u in 𝓝 (1 : Dec v), ∀ z : Dec v × Dec v, uncurry κ (z * (1, u)) = uncurry κ z :=
      ((continuous_const.prodMk continuous_id).tendsto' (1 : Dec v) ((1 : Dec v), (1 : Dec v)) rfl).eventually h
    filter_upwards [h1, h2] with u x y a b using ⟨by simpa using x (a, b), by simpa using y (a, b)⟩
  obtain ⟨U, lG, hU⟩ := exists_normal v (iρ.and iκ)
  have : U.toSubgroup.Normal := U.isNormal'
  let K' : LimitField p := ⟨(v.place.D ⊓ F.G) ⊔ U.toSubgroup, Subgroup.isOpen_mono le_sup_right U.isOpen'⟩
  have ex : ∀ x : K'.toSubgroup, ∃ d : Dec v, (d.1.1)⁻¹ * (x : 𝔾 p) ∈ U.toSubgroup := fun x => by
    obtain ⟨d, hd, n, hn, e⟩ := Subgroup.mem_sup_of_normal_right.1 x.2
    exact ⟨⟨⟨d, hd.2⟩, hd.1⟩, by rw [← e, inv_mul_cancel_left]; exact hn⟩
  choose d hd using ex
  have same : ∀ a b : Dec v, (a.1.1)⁻¹ * b.1.1 ∈ U.toSubgroup →
      ρ a = ρ b ∧ ∀ c, κ a c = κ b c ∧ κ c a = κ c b := fun a b h => by
    have h := hU (a⁻¹ * b) h
    refine ⟨?_, fun c => ⟨?_, ?_⟩⟩
    · simpa using (h.1 a).symm
    · simpa using (h.2 a c).1.symm
    · simpa using (h.2 c a).2.symm
  have dmul : ∀ x y, ((d x * d y).1.1)⁻¹ * (d (x * y)).1.1 ∈ U.toSubgroup := fun x y => by
    have q := fun z => QuotientGroup.eq.2 (hd z)
    refine QuotientGroup.eq.1 ?_
    rw [q (x * y)]
    change ((((d x).1.1 * (d y).1.1 : 𝔾 p)) : 𝔾 p ⧸ U.toSubgroup) = _
    rw [QuotientGroup.mk_mul, q x, q y]; rfl
  have dU : ∀ x y : K'.toSubgroup, (y : 𝔾 p) ∈ U.toSubgroup → ((d (x * y)).1.1)⁻¹ * (d x).1.1 ∈ U.toSubgroup := fun x y hy => by
    have q := fun z => QuotientGroup.eq.2 (hd z)
    refine QuotientGroup.eq.1 ?_
    rw [q (x * y), q x, Subgroup.coe_mul, QuotientGroup.mk_mul, (QuotientGroup.eq_one_iff _).2 hy, mul_one]
  let ρ' : Representation A K'.toSubgroup M :=
    { toFun := fun x => ρ (d x)
      map_one' := by
        refine ((same (1 : Dec v) (d 1) ?_).1.symm).trans (map_one ρ)
        have := U.toSubgroup.inv_mem (hd 1)
        simpa using this
      map_mul' := fun x y => (same _ _ (dmul x y)).1.symm.trans (map_mul ρ _ _) }
  have sm : Smooth ρ' := fun m => ⟨U, fun g hg => by
    have := (same (1 : Dec v) (d g) (by
      have := U.toSubgroup.mul_mem hg (U.toSubgroup.inv_mem (hd g))
      simpa [mul_inv_rev] using this)).1
    change ρ (d g) m = m
    rw [← this, map_one]; rfl⟩
  let c : K'.toSubgroup → K'.toSubgroup → M := fun a b => κ (d a) (d b)
  have hc : c ∈ Z2 ρ' v.place.D := ⟨⟨U, fun a b x y _ _ _ _ hx hy => by
      change κ _ _ = κ _ _
      rw [((same _ _ (dU a x hx)).2 _).1, ((same _ _ (dU b y hy)).2 _).2]⟩, fun a b e _ _ _ => by
      change κ _ _ + κ _ _ = ρ (d a) (κ _ _) + κ _ _
      rw [← ((same _ _ (dmul a b)).2 _).1, ← ((same _ _ (dmul b e)).2 _).2]
      exact hκ _ _ _⟩
  let inc : Dec v → K'.toSubgroup := fun g => ⟨g.1.1, Subgroup.mem_sup_left ⟨g.2, g.1.2⟩⟩
  have dinc : ∀ g, ρ (d (inc g)) = ρ g ∧ ∀ e, κ (d (inc g)) e = κ g e ∧ κ e (d (inc g)) = κ e g :=
    fun g => same _ _ (hd (inc g))
  have hu : (fun a b => u • c a b) ∈ Z2 ρ' v.place.D := (Z2 ρ' v.place.D).smul_mem u hc
  obtain ⟨m, hm⟩ := (coinvRel ρ' v.place).mkQ_surjective (trace ρ' v.place c)
  have z : trace ρ' v.place (fun a b => u • c a b) = 0 := by
    refine (Dual.trace_map hM hM (DistribSMul.toAddMonoidHom M u) (fun g _ m => ((ρ' g).map_smul u m).symm) hc hm.symm).trans ?_
    refine (Submodule.Quotient.mk_eq_zero _).2 ?_
    refine Submodule.span_mono ?_ (rel m)
    rintro _ ⟨g, m', rfl⟩
    exact ⟨inc g, m', g.2, by rw [show ρ' (inc g) = ρ g from (dinc g).1]⟩
  obtain ⟨β, ⟨V, hV⟩, hβ⟩ := (Dual.trace_eq_zero_iff sm hM hu).1 z
  refine ⟨fun g => β (inc g), (IsLocallyConstant.iff_eventually_eq _).2 fun g => ?_, fun a b => ?_⟩
  · have o : IsOpen {u : Dec v | u.1.1 ∈ V} := V.isOpen'.preimage (continuous_subtype_val.comp continuous_subtype_val)
    have t : ∀ᶠ h in 𝓝 g, g⁻¹ * h ∈ {u : Dec v | u.1.1 ∈ V} :=
      ((continuous_const.mul continuous_id).tendsto' g 1 (inv_mul_cancel g)).eventually (o.mem_nhds (one_mem V.toSubgroup))
    filter_upwards [t] with h hh
    have := hV (inc g) (inc (g⁻¹ * h)) g.2 (g⁻¹ * h).2 hh
    rwa [show inc g * inc (g⁻¹ * h) = inc h from Subtype.ext (by simp [inc])] at this
  · have := hβ (inc a) (inc b) a.2 b.2
    rw [show inc a * inc b = inc (a * b) from rfl, show ρ' (inc a) = ρ a from (dinc a).1] at this
    rw [← this]
    change _ = u • κ _ _
    rw [((dinc a).2 _).1, ((dinc b).2 _).2]

end ArtinAllFieldsProofs.DecompositionCharacterLifts
