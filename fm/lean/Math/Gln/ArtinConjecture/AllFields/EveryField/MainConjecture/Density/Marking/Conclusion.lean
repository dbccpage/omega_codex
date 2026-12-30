import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Density.Marking.Units
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Density.Marking.Wild
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Purity.Model.Transport
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFields.EF.MC.ParallelDensity.MarkingLevels
open ArtinSoluble ArtinSoluble.CA IsLocalRing Filter
variable {p : ℕ} [Fact p.Prime]

theorem clKer_map {K₁ K₂ : Subgroup (𝔾 p)} (c : ↥K₁ →* ↥K₂) (hc : Continuous c) {x : ↥K₁}
    (hx : x ∈ clKer K₁ Set.univ) : c x ∈ clKer K₂ Set.univ := by
  rw [clKer, Subgroup.mem_sInf] at hx ⊢
  rintro U ⟨hUo, hUc, ⟨n, hn⟩, -⟩
  refine hx (U.comap c) ⟨hUo.preimage hc, ?_, ⟨n, fun h => by simpa using hn (c h)⟩, fun w hw => absurd trivial hw⟩
  refine (Subgroup.map_le_iff_le_comap).1 ((Subgroup.map_commutator _ _ _).le.trans ?_)
  exact (Subgroup.commutator_mono le_top le_top).trans hUc

theorem finOrder_cl_map {K₁ K₂ : Subgroup (𝔾 p)} (c : ↥K₁ →* ↥K₂) (hc : Continuous c) {x : ↥K₁}
    (h : IsOfFinOrder (cl K₁ Set.univ (x : 𝔾 p))) : IsOfFinOrder (cl K₂ Set.univ ((c x : ↥K₂) : 𝔾 p)) := by
  rw [cl_coe] at h ⊢
  obtain ⟨n, hn, e⟩ := h.exists_pow_eq_one
  refine isOfFinOrder_iff_pow_eq_one.2 ⟨n, hn, ?_⟩
  rw [← map_pow] at e ⊢
  have h1 : x ^ n ∈ clKer K₁ Set.univ := (QuotientGroup.eq_one_iff _).1 e
  rw [← map_pow] 
  exact (QuotientGroup.eq_one_iff _).2 (clKer_map c hc h1)

theorem isUnits_conj {H : Subgroup (𝔾 p)} {w : Place p} {g : 𝔾 p} (hg : g ∈ H) {ι : Type} {u : ι → 𝔾 p}
    (h : ParallelDensity.IsUnits H (g • w) u) : ParallelDensity.IsUnits H w (fun a => g⁻¹ * u a * g) := by
  have memc : ∀ y : ↥((g • w).D ⊓ H), g⁻¹ * (y : 𝔾 p) * g ∈ w.D ⊓ H := fun y =>
    ⟨Place.mem_D_smul.1 (Subgroup.mem_inf.1 y.2).1, H.mul_mem (H.mul_mem (H.inv_mem hg) (Subgroup.mem_inf.1 y.2).2) hg⟩
  let c : ↥((g • w).D ⊓ H) →* ↥(w.D ⊓ H) :=
    { toFun := fun y => ⟨g⁻¹ * y * g, memc y⟩, map_one' := by ext; simp, map_mul' := fun a b => by ext; simp [mul_assoc] }
  have hc : Continuous c := ((continuous_const.mul continuous_subtype_val).mul continuous_const).subtype_mk _
  refine ⟨fun a => ⟨(Place.mem_I_smul).1 (Subgroup.mem_inf.1 (h.mem a)).1,
    H.mul_mem (H.mul_mem (H.inv_mem hg) (Subgroup.mem_inf.1 (h.mem a)).2) hg⟩, ?_⟩
  intro B _ _ _ _ δ hδc hδ1 htors x hxI e
  have hx' : g * (x : 𝔾 p) * g⁻¹ ∈ (g • w).D ⊓ H :=
    ⟨Place.conj_mem_D_smul.2 (Subgroup.mem_inf.1 x.2).1, H.mul_mem (H.mul_mem hg (Subgroup.mem_inf.1 x.2).2) (H.inv_mem hg)⟩
  let x' : ↥((g • w).D ⊓ H) := ⟨_, hx'⟩
  have cx : c x' = x := by ext; simp [c, x', mul_assoc]
  have hcont : IsCont B (δ.comp c) := by
    obtain ⟨N, fg, mem, hN⟩ := hδc
    exact ⟨N, fg, fun t => mem _, fun n t => hc.continuousAt.eventually (hN n (c t))⟩
  obtain ⟨y, hy, hdy⟩ := h.gen B (δ.comp c) hcont (fun t => hδ1 _)
    (fun t ht => htors _ (finOrder_cl_map c hc ht)) x' (Place.conj_mem_I_smul.2 hxI) e
  refine ⟨y, Submonoid.closure_mono ?_ hy, by simpa [cx] using hdy⟩
  rintro _ ⟨t, ⟨a, ha⟩, rfl⟩
  exact ⟨c t, ⟨a, by simp [c, ha]⟩, rfl⟩

theorem isUnits_conj' {H : Subgroup (𝔾 p)} {w z : Place p} {g : 𝔾 p} (hg : g ∈ H) (hz : g • w = z) {ι : Type}
    {u : ι → 𝔾 p} (h : ParallelDensity.IsUnits H z u) : ParallelDensity.IsUnits H w (fun a => g⁻¹ * u a * g) := by
  subst hz; exact isUnits_conj hg h

theorem isUnits_comp {H : Subgroup (𝔾 p)} {w : Place p} {ι ι' : Type} {u : ι → 𝔾 p} (h : ParallelDensity.IsUnits H w u)
    (f : ι' → ι) (hf : Function.Surjective f) : ParallelDensity.IsUnits H w (u ∘ f) := by
  refine ⟨fun a => h.mem (f a), ?_⟩
  intro B _ _ _ _ δ hc h1 ht x hx e
  obtain ⟨y, hy, h2⟩ := h.gen B δ hc h1 ht x hx e
  refine ⟨y, Submonoid.closure_mono ?_ hy, h2⟩
  rintro _ ⟨t, ⟨a, ha⟩, rfl⟩
  obtain ⟨a', rfl⟩ := hf a
  exact ⟨t, ⟨a', ha⟩, rfl⟩

theorem decomposition_inf_eq_of_mem_pPlaces (D : Setting p) {z : Place p} (hz : z ∈ pPlaces p) :
    z.D ⊓ (D.k : Subgroup (𝔾 p)) = z.D ⊓ D.K.G := by
  refine le_antisymm (fun x hx => ⟨hx.1, ?_⟩) (inf_le_inf_left _ fun x hx => D.K_le_k hx)
  have h1 : x ∈ z.D ⊓ (D.F : Subgroup (𝔾 p)) := ⟨hx.1, D.k_le_F hx.2⟩
  exact D.L_le_K (D.split hz h1)

theorem exists_units (D : Setting p) {w : Place p} (hw : w ∈ pPlaces p) :
    ∃ u : Fin (w.locDeg D.k) → 𝔾 p, ParallelDensity.IsUnits D.k w u := by
  classical
  obtain ⟨v, hv⟩ : ∃ v : D.K.Prime, Quotient.mk'' w = v := ⟨_, rfl⟩
  have horb : v.place ∈ MulAction.orbit ↥D.K.G w := by
    subst hv
    exact MulAction.orbitRel_apply.1 (Quotient.mk_out (s := MulAction.orbitRel ↥D.K.G (Place p)) w)
  clear hv
  obtain ⟨m, hm⟩ := horb
  have hg : (m : 𝔾 p) • w = v.place := hm
  have hgK : (m : 𝔾 p) ∈ D.K.G := m.2
  generalize (m : 𝔾 p) = g at hg hgK
  have hz : v.place ∈ pPlaces p := hg ▸ Place.smul_mem_pPlaces.2 hw
  have hk := decomposition_inf_eq_of_mem_pPlaces D hz
  have hdeg : v.place.locDeg (D.k : Subgroup (𝔾 p)) = v.place.locDeg D.K.G := by
    unfold Place.locDeg Subgroup.relIndex
    congr 1
    ext x
    simp only [Subgroup.mem_subgroupOf]
    constructor
    · intro h
      have h2 : (x : 𝔾 p) ∈ v.place.D ⊓ (D.k : Subgroup (𝔾 p)) := ⟨x.2, h⟩
      rw [hk] at h2
      exact h2.2
    · intro h; exact D.K_le_k h
  obtain ⟨u0, hu0I, hu0F⟩ := Cheb.exists_unramChar D.k v.place
  have hres : v.place.resDeg (D.k : Subgroup (𝔾 p)) = v.place.resDeg D.K.G := by
    unfold Place.resDeg; rw [hk]
  have hF : ∀ x : ↥(v.place.D ⊓ (D.k : Subgroup (𝔾 p))), (x : 𝔾 p) = (ArtinAllFields.Gal.frob v : 𝔾 p) →
      u0 x = Multiplicative.ofAdd 1 := fun x hx => by
    refine hu0F x ?_
    obtain ⟨h1, φ₀, h2, h3⟩ := ArtinAllFields.Gal.isFrob_frob v
    exact ⟨hx ▸ D.K_le_k h1, φ₀, h2, by rw [hres, hx]; exact h3⟩
  obtain ⟨u, hu⟩ := units_core D.f1 v hz hk hdeg u0 hu0I hF
  have hgk : g ∈ (D.k : Subgroup (𝔾 p)) := D.K_le_k hgK
  have hconj : ∀ x : 𝔾 p, g * x * g⁻¹ ∈ (D.k : Subgroup (𝔾 p)) ↔ x ∈ (D.k : Subgroup (𝔾 p)) := fun x => by
    constructor
    · intro h
      have := (D.k : Subgroup (𝔾 p)).mul_mem ((D.k : Subgroup (𝔾 p)).mul_mem ((D.k : Subgroup (𝔾 p)).inv_mem hgk) h) hgk
      simpa [mul_assoc] using this
    · intro h
      exact (D.k : Subgroup (𝔾 p)).mul_mem ((D.k : Subgroup (𝔾 p)).mul_mem hgk h) ((D.k : Subgroup (𝔾 p)).inv_mem hgk)
  have e1' : (g • w).locDeg (D.k : Subgroup (𝔾 p)) = w.locDeg D.k := ArtinSoluble.L.Purity₂.Mod.Tr.locDeg_conj hconj w
  have e1 : v.place.locDeg (D.k : Subgroup (𝔾 p)) = w.locDeg D.k := hg ▸ e1'
  have hu2 := isUnits_comp hu (finCongr e1.symm) (finCongr e1.symm).surjective
  exact ⟨_, isUnits_conj' hgk hg hu2⟩

end ArtinAllFields.EF.MC.ParallelDensity.MarkingLevels
