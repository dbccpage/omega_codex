import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.Basic.BorelIwasawa
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical Pointwise Topology
namespace ArtinAllFieldsProofs.FineGroupModule
open ArtinAllFields.Cx ArtinAllFields.Cx.Ind ArtinAllFields.Cx.Lc

variable {p N : ℕ} [Fact p.Prime] {K A W : Type} [Field K] [NumberField K] [CommRing A] [AddCommGroup W] [Module A W]
  {T : Set (Pl K)}

theorem part_compl_one (x : GA K N) : part T (part Tᶜ x) = 1 := by simp [part_part]
theorem part_one_compl (x : GA K N) : part Tᶜ (part T x) = 1 := by simp [part_part]
theorem compl_mul_part (x : GA K N) : part Tᶜ x * part T x = x := ga_ext fun v => by by_cases h : v ∈ T <;> simp [h]
theorem part_comm (x y : GA K N) : part T x * part Tᶜ y = part Tᶜ y * part T x := ga_ext fun v => by by_cases h : v ∈ T <;> simp [h]

variable (T) in
structure IsIndAt (π : Submodule A (GA K N → W)) (Hs : Subgroup (GA K N)) (χ : Hs →* Aˣ) : Prop where
  sat : ∀ h, part T h = 1 → h ∈ Hs
  off : ∀ h : Hs, part T (h : GA K N) = 1 → χ h = 1
  mem : ∀ f, f ∈ π ↔ IsInd χ f

variable {π : Submodule A (GA K N → W)} {Hs : Subgroup (GA K N)} {χ : Hs →* Aˣ}

theorem IsIndAt.part_mem (i : IsIndAt T π Hs χ) {h : GA K N} (m : h ∈ Hs) : part T h ∈ Hs := by
  have e : part T h = h * (part Tᶜ h)⁻¹ := eq_mul_inv_of_mul_eq (part_mul_compl T h)
  rw [e]
  exact Hs.mul_mem m (Hs.inv_mem (i.sat (part Tᶜ h) (part_compl_one h)))

theorem IsIndAt.chi_part (i : IsIndAt T π Hs χ) (h : Hs) : χ ⟨part T h, i.part_mem h.2⟩ = χ h := by
  have e : (⟨part T h, i.part_mem h.2⟩ * ⟨part Tᶜ h, i.sat _ (part_compl_one _)⟩ : Hs) = h :=
    Subtype.ext (part_mul_compl T (h : GA K N))
  have k := congrArg χ e
  rw [map_mul, i.off ⟨part Tᶜ h, i.sat _ (part_compl_one _)⟩ (part_compl_one _), mul_one] at k
  exact k

variable (p T Hs) in
def coefGrp : Subgroup (GA K N) := Hs ⊓ (cong p K N).comap (part Tᶜ)

variable (p T) in
abbrev coefChr (χ : Hs →* Aˣ) : coefGrp p T Hs →* Aˣ := χ.comp (Subgroup.inclusion inf_le_left)

theorem mem_coef_iff (i : IsIndAt T π Hs χ) (f : GA K N → W) : f ∈ coef T (cong p K N) π ↔ IsInd (coefChr p T χ) f := by
  have np : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  constructor
  · rintro ⟨sl, inv, sm, C, cC, supp⟩
    refine ⟨fun a h => ?_, lc_of_smooth sm, ?_⟩
    · have e1 : f (a * h) = f (a * part T (h : GA K N)) := by
        have := inv _ (Subgroup.mem_inf.1 h.2).2 (a * part T (h : GA K N))
        rwa [part_part, Set.inter_self, mul_assoc, part_mul_compl] at this
      have e2 := ((i.mem _).1 (sl a)).eqv 1 ⟨h, h.2.1⟩
      simp only [one_mul, map_one, mul_one] at e2
      rw [e1, e2]
      rfl
    · choose D cD hD using fun x => ((i.mem _).1 (sl x)).cpt
      obtain ⟨O, hO, oO, mO⟩ := mem_nhds_iff.1 sm
      obtain ⟨t, ht⟩ := cC.elim_finite_subcover (fun x : C => {z | z * (x : GA K N)⁻¹ ∈ O})
        (fun x => oO.preimage (continuous_mul_const _)) (fun z hz => Set.mem_iUnion.2 ⟨⟨z, hz⟩, by simpa using mO⟩)
      refine ⟨C * ⋃ x ∈ t, part T '' D x, cC.mul (t.isCompact_biUnion fun x _ => (cD x).image (continuous_part T)), fun a n => ?_⟩
      have ca : part Tᶜ a ∈ C := by_contra fun k => n (supp a k)
      obtain ⟨x, xt, hx⟩ := Set.mem_iUnion₂.1 (ht ca)
      have e1 : f a = f ((x : GA K N) * part T (part T a)) := by
        have := hO hx ((x : GA K N) * part T (part T a))
        rw [← this]
        congr 1
        simp only [part_part, Set.inter_self, mul_assoc, inv_mul_cancel_left, compl_mul_part]
      obtain ⟨h, hh⟩ := hD x (part T a) (e1 ▸ n)
      refine ⟨⟨part T (h : GA K N), i.part_mem h.2, by simp [part_one_compl]⟩, ?_⟩
      have : a * part T (h : GA K N) = part Tᶜ a * part T (part T a * (h : GA K N)) :=
        ga_ext fun v => by by_cases k : v ∈ T <;> simp [k]
      rw [this]
      exact Set.mul_mem_mul ca (Set.mem_iUnion₂.2 ⟨x, xt, _, hh, rfl⟩)
  · intro hf
    obtain ⟨D, cD, hD⟩ := hf.cpt
    have mem' (h : Hs) : part T (h : GA K N) ∈ coefGrp p T Hs :=
      Subgroup.mem_inf.2 ⟨i.part_mem h.2, by simp [part_one_compl]⟩
    have sl (x : GA K N) : (fun b => f (x * part T b)) ∈ π := by
      refine (i.mem _).2 ⟨fun b h => ?_, hf.lc.comp_continuous ((continuous_const_mul x).comp (continuous_part T)), ?_⟩
      · have := hf.eqv (x * part T b) ⟨_, mem' h⟩
        simp only [map_mul, ← mul_assoc, this, MonoidHom.comp_apply]
        congr 1
        exact i.chi_part h
      · refine ⟨(fun d => (part T x)⁻¹ * part T d) '' D, (cD.image ((continuous_const_mul _).comp (continuous_part T))), fun b n => ?_⟩
        obtain ⟨h, hh⟩ := hD _ n
        have hs : (h : GA K N) ∈ Hs := (Subgroup.mem_inf.1 h.2).1
        refine ⟨⟨part T (h : GA K N) * (part Tᶜ b)⁻¹, Hs.mul_mem (i.part_mem hs) (Hs.inv_mem (i.sat _ (part_compl_one _)))⟩,
          _, hh, ?_⟩
        exact ga_ext fun v => by by_cases k : v ∈ T <;> simp [k, mul_assoc]
    have inv (u) (hu : u ∈ cong p K N) (a : GA K N) : f (a * part Tᶜ u) = f a := by
      have m : part Tᶜ u ∈ coefGrp p T Hs :=
        Subgroup.mem_inf.2 ⟨i.sat _ (part_compl_one _), by simpa [part_part] using part_mem_cong Tᶜ hu⟩
      have k : coefChr p T χ ⟨_, m⟩ = 1 := i.off _ (part_compl_one u)
      rw [hf.eqv a ⟨_, m⟩, k, one_smul]
    have supp (a : GA K N) (n : part Tᶜ a ∉ part Tᶜ '' D * (cong p K N : Set (GA K N))) : f a = 0 := by
      by_contra n'
      obtain ⟨h, hh⟩ := hD a n'
      have hc : part Tᶜ (h : GA K N) ∈ cong p K N := (Subgroup.mem_inf.1 h.2).2
      refine n (Set.mem_mul.2 ⟨part Tᶜ (a * h), ⟨_, hh, rfl⟩, (part Tᶜ (h : GA K N))⁻¹, (cong p K N).inv_mem hc, ?_⟩)
      rw [map_mul, mul_inv_cancel_right]
    refine ⟨sl, inv, hf.smooth, ?_⟩
    exact ⟨_, (cD.image (continuous_part Tᶜ)).mul isCompact_cong, supp⟩

end ArtinAllFieldsProofs.FineGroupModule
