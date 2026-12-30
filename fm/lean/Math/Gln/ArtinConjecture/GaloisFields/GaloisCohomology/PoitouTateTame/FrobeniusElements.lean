import Gln.ArtinConjecture.GaloisFields.Statements.Selmer.TamePoitouTateDuality
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.LiftingInduction.FiniteOrderElements
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.PoitouTate.Pontryagin
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Chebotarev.OpenSubgroups
set_option autoImplicit false
set_option linter.unusedVariables false
open CharactersWithLocalConditions AutomorphyLiftingStatement ArtinGalois.Newton
open scoped Pointwise NumberField
noncomputable section
namespace ArtinGaloisProofs.TamePoitouTateDuality

def ext1 {Y : Type} (H K : Subgroup G) (f : G → Y) (g : G) : Y :=
  open Classical in if h : ∃ d ∈ H, d⁻¹ * g ∈ K then f h.choose else f 1

theorem ext1_eq {Y : Type} {H K : Subgroup G} {f : G → Y} (hf : ∀ g ∈ H, ∀ k ∈ H ⊓ K, f (g * k) = f g)
    {g : G} (hg : g ∈ H) : ext1 H K f g = f g := by
  have h : ∃ d ∈ H, d⁻¹ * g ∈ K := ⟨g, hg, by simp [K.one_mem]⟩
  rw [ext1, dif_pos h]
  obtain ⟨hd, hk⟩ := h.choose_spec
  have := hf _ hd (h.choose⁻¹ * g) ⟨H.mul_mem (H.inv_mem hd) hg, hk⟩
  rw [mul_inv_cancel_left] at this
  exact this.symm

theorem ext1_mem {Y : Type} (H K : Subgroup G) (f : G → Y) (g : G) : ∃ d ∈ H, ext1 H K f g = f d := by
  unfold ext1
  split_ifs with h
  · exact ⟨_, h.choose_spec.1, rfl⟩
  · exact ⟨1, H.one_mem, rfl⟩

theorem ext1_congr {Y : Type} (H K : Subgroup G) {f f' : G → Y} (h : ∀ g ∈ H, f g = f' g) :
    ext1 H K f = ext1 H K f' := by
  funext g
  unfold ext1
  split_ifs with hh
  · exact h _ hh.choose_spec.1
  · exact h 1 H.one_mem

theorem ext1_fac {Y : Type} {H K : Subgroup G} {f : G → Y} (hf : ∀ g ∈ H, ∀ k ∈ H ⊓ K, f (g * k) = f g) :
    ArtinSoluble.PoitouTate₃.IsRightInvariantOneCochain (K : Set G) (ext1 H K f) := by
  intro g k hk
  have e : (∃ d ∈ H, d⁻¹ * (g * k) ∈ K) ↔ ∃ d ∈ H, d⁻¹ * g ∈ K := by
    constructor <;> rintro ⟨d, hd, h⟩ <;> refine ⟨d, hd, ?_⟩
    · have := K.mul_mem h (K.inv_mem hk); simpa [mul_assoc] using this
    · have := K.mul_mem h hk; simpa [mul_assoc] using this
  unfold ext1
  by_cases h : ∃ d ∈ H, d⁻¹ * g ∈ K
  · have h' := e.2 h
    rw [dif_pos h', dif_pos h]
    obtain ⟨hd1, hk1⟩ := h'.choose_spec
    obtain ⟨hd2, hk2⟩ := h.choose_spec
    have hm : h.choose⁻¹ * h'.choose ∈ H ⊓ K := ⟨H.mul_mem (H.inv_mem hd2) hd1, by
      have := K.mul_mem hk2 (K.mul_mem hk (K.inv_mem hk1))
      simpa [mul_assoc] using this⟩
    have := hf _ hd2 _ hm
    rwa [mul_inv_cancel_left] at this
  · rw [dif_neg h, dif_neg (fun h' => h (e.1 h'))]

theorem exists_K {U : Set G} (hU : IsOpen U) (h1 : (1 : G) ∈ U) : ∃ K : OpenNormalSubgroup G, (K : Set G) ⊆ U :=
  ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one hU h1

theorem unramifiedCochain_of_conj_stable {Y : Type} (F : Fld) [FiniteDimensional ℚ F] (S : Ideal Zb → Prop) (f : G → Y)
    (K : OpenNormalSubgroup G) (hf : ∀ g ∈ Gal F, ∀ k ∈ K, f (g * k) = f g)
    (T : Set G) (hTU : T ⊆ Gal F) (hTc : ∀ g ∈ Gal F, ∀ t ∈ T, g * t * g⁻¹ ∈ T)
    (hT : ∀ g ∈ Gal F, ∀ t ∈ T, f (g * t) = f g)
    (hS : ∀ P : Ideal Zb, P.IsMaximal → ¬ S P → ((Ine P ⊓ Gal F : Subgroup G) : Set G) ⊆ T) : C1S F S f := by
  let J : Subgroup G :=
    { carrier := {x | x ∈ Gal F ∧ ∀ g ∈ Gal F, ∀ h ∈ Gal F, f (g * (h * x * h⁻¹)) = f g}
      one_mem' := ⟨(Gal F).one_mem, fun g _ h _ => by simp⟩
      mul_mem' := by
        rintro x y ⟨hx, hx'⟩ ⟨hy, hy'⟩
        refine ⟨(Gal F).mul_mem hx hy, fun g hg h hh => ?_⟩
        have hc : h * x * h⁻¹ ∈ Gal F := (Gal F).mul_mem ((Gal F).mul_mem hh hx) ((Gal F).inv_mem hh)
        have e : g * (h * (x * y) * h⁻¹) = (g * (h * x * h⁻¹)) * (h * y * h⁻¹) := by group
        rw [e, hy' _ ((Gal F).mul_mem hg hc) h hh, hx' g hg h hh]
      inv_mem' := by
        rintro x ⟨hx, hx'⟩
        refine ⟨(Gal F).inv_mem hx, fun g hg h hh => ?_⟩
        have hc : h * x⁻¹ * h⁻¹ ∈ Gal F :=
          (Gal F).mul_mem ((Gal F).mul_mem hh ((Gal F).inv_mem hx)) ((Gal F).inv_mem hh)
        have := hx' _ ((Gal F).mul_mem hg hc) h hh
        have e : g * (h * x⁻¹ * h⁻¹) * (h * x * h⁻¹) = g := by group
        rw [e] at this
        exact this.symm }
  have hKJ : (K : Subgroup G) ⊓ Gal F ≤ J := fun x ⟨hxK, hxF⟩ => ⟨hxF, fun g hg h hh => hf g hg _
    (K.isNormal'.conj_mem x hxK h)⟩
  have hJo : IsOpen (J : Set G) := Subgroup.isOpen_mono hKJ (K.isOpen.inter (ArtinSoluble.FrobeniusInertiaGalois₂.isOpen_Gal F))
  obtain ⟨N, fN, eN⟩ := ArtinSoluble.GQ.exists_field hJo
  have eN' : Gal N = J := eN
  have hJF : J ≤ Gal F := fun x hx => hx.1
  refine ⟨N, ⟨fN, ⟨fun x hx => ArtinSoluble.FrobeniusInertiaGalois₂.mem_of_fixed fun g hg => ?_, fun g hg h hh => ?_⟩, ?_⟩, ?_⟩
  · exact ArtinSoluble.FrobeniusInertiaGalois₂.mem_Gal.1 (hJF (eN' ▸ hg)) x hx
  · rw [eN'] at hh ⊢
    refine ⟨(Gal F).mul_mem ((Gal F).mul_mem hg hh.1) ((Gal F).inv_mem hg), fun g' hg' h' hh' => ?_⟩
    have e : h' * (g * h * g⁻¹) * h'⁻¹ = (h' * g) * h * (h' * g)⁻¹ := by group
    rw [e]
    exact hh.2 g' hg' _ ((Gal F).mul_mem hh' hg)
  · intro P hP hnS x hx
    rw [eN']
    have ht := hS P hP hnS hx
    exact ⟨hx.2, fun g hg h hh => hT g hg _ (hTc h hh _ ht)⟩
  · intro g hg u hu
    have hJ : u ∈ J := eN' ▸ hu.2
    have := hJ.2 g hg 1 (Gal F).one_mem
    simpa using this

variable {p : ℕ} [hp : Fact p.Prime]

omit hp in
theorem pow_not_mem {P : Ideal Zb} [hP : P.IsMaximal] (hpP : (p : Zb) ∉ P) (m : ℕ) : ((p ^ m : ℕ) : Zb) ∉ P := by
  rw [Nat.cast_pow]
  exact fun h => hpP (hP.isPrime.mem_of_pow_mem _ h)

theorem epm_eq_one_of_mem_inertia (m : ℕ) {P : Ideal Zb} [hP : P.IsMaximal] (hpP : (p : Zb) ∉ P) {g : G} (hg : g ∈ Ine P) :
    epm p m g = 1 := by
  refine ArtinGaloisProofs.FiniteOrderAnnihilation.one_of_fix (mem_Gal_cyc.2 fun z hz => ?_)
  obtain ⟨y, rfl, hy⟩ := ArtinSoluble.FrobeniusInertiaGalois₂.root_int (pow_pos hp.out.pos m) hz
  have := hP.isPrime
  exact congrArg (fun x : Zb => (x : Qb)) (ArtinSoluble.FrobeniusInertiaGalois₂.inertia_smul_rootOfUnity₂ (pow_not_mem hpP m) hy hg)

theorem frob_facts (m : ℕ) {F : Fld} {P : Ideal Zb} [hP : P.IsMaximal] (hpP : (p : Zb) ∉ P) {g : G}
    (hf : CharactersWithLocalConditions.IsFrob F P g) (hq : Nat.card (𝓞 F ⧸ P.under (𝓞 F)) ≡ 1 [MOD p ^ m]) :
    g ∈ Dec P ∧ epm p m g = 1 := by
  set q := Nat.card (𝓞 F ⧸ P.under (𝓞 F)) with hqd
  have hq0 : q ≠ 0 := by
    intro h
    have := hf.2 0
    rw [← hqd, h, pow_zero, smul_zero, zero_sub, neg_mem_iff] at this
    exact hP.ne_top ((Ideal.eq_top_iff_one _).2 this)
  refine ⟨?_, ?_⟩
  · have le : g • P ≤ P := fun y hy => by
      rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem] at hy
      have h1 : g • (g⁻¹ • y) - (g⁻¹ • y) ^ q ∈ P := hf.2 _
      have h2 : (g⁻¹ • y) ^ q ∈ P := P.pow_mem_of_mem hy _ (Nat.pos_of_ne_zero hq0)
      have := P.add_mem h1 h2
      rwa [smul_inv_smul, sub_add_cancel] at this
    have hmax : (g • P).IsMaximal := (g • (⟨P, hP⟩ : ArtinSoluble.QPlace)).isMaximal
    exact MulAction.mem_stabilizer_iff.2 (hmax.eq_of_le hP.ne_top le)
  · refine ArtinGaloisProofs.FiniteOrderAnnihilation.one_of_fix (mem_Gal_cyc.2 fun z hz => ?_)
    have hn : 0 < p ^ m := pow_pos hp.out.pos m
    obtain ⟨y, rfl, hy⟩ := ArtinSoluble.FrobeniusInertiaGalois₂.root_int hn hz
    have hyq : y ^ q = y := by
      rw [pow_eq_pow_mod q hy, hq, ← pow_eq_pow_mod 1 hy, pow_one]
    have hd : g • y - y ∈ P := by
      have := hf.2 y
      rwa [← hqd, hyq] at this
    have hyP : y ∉ P := fun h => hP.ne_top ((Ideal.eq_top_iff_one _).2 (hy ▸ P.pow_mem_of_mem h _ hn))
    have := hP.isPrime
    have e := ArtinSoluble.FrobeniusInertiaGalois₂.kummer_eq (pow_not_mem hpP m) hyP (by rw [← smul_pow', hy, smul_one]) hd
    exact congrArg (fun x : Zb => (x : Qb)) e

end ArtinGaloisProofs.TamePoitouTateDuality
