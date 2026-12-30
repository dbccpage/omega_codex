import Gln.ArtinConjecture.AllFieldsProofs.BaseChange.TowerExistence.LinesExistence

set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace ArtinAllFieldsProofs.TowerMarkedPrimes
open ArtinSoluble Iwasawa ArtinAllFields ArtinAllFields.Fld ArtinAllFields.Fld.Lev ArtinAllFields.BaseChange₃

variable {p : ℕ} [hp : Fact p.Prime] {E : ImagQuad p} {F F' : Fld E} {S T T₁ : F.Lev}

theorem sigma_eq_zero {g : F.G} (h : F.ε g = 1) : F.σ g = 0 := by
  obtain ⟨c, -, -, hσ, hk, -⟩ := F.exists_cyc
  rw [← hσ, (hk g).2 h, map_zero]

theorem sigma_add (a b : F.G) : F.σ (a * b) = F.σ a + F.σ b := by
  obtain ⟨c, hc, -, hσ, -, -⟩ := F.exists_cyc
  rw [← hσ, ← hσ, ← hσ, (hc ⟨_, isLevel_pPlaces _⟩).1, map_add]

theorem phase2 (T₁ : F.Lev) {ψ φ₀ : F.G → ℤ_[p]} (hl : Lines T₁ ψ φ₀) (hsh : ∀ w ∈ T₁, Van ψ w ∨ w ∈ pPlaces p ∨ w.IsDeep F.G)
    (hw : ∀ w ∈ pPlaces p, ∃ g : F.G, (g : 𝔾 p) ∈ w.D ∧ F.σ g ≠ 0 ∧ bar ψ g = 0) {𝒬 : Set (Place p)} (h𝒬 : 𝒬 ∈ fresh F) :
    ∃ T₂ : F.Lev, T₁.DeepLE T₂ ∧ (∀ w ∈ T₂, w ∉ T₁ → w ∈ 𝒬 ∧ ¬ Van (bar ψ) w) ∧ ∃ ξ, IsTwin T₂ ψ ξ := by
  classical
  obtain ⟨g₁, hg₁, hg₁'⟩ := hl.moves
  let Φ : Finset (F.G → ZMod p) := (finite_homs T₁).toFinset.filter fun η => ∀ c : ZMod p, η ≠ c • F.σ
  have hψ := hl.hom
  obtain ⟨T₂, le, hnew, hcov, hfix⟩ := exists_new_inert T₁ hψ h𝒬 Φ fun η hη => by
    rw [Finset.mem_filter, Set.Finite.mem_toFinset] at hη
    obtain ⟨g, hg, hg'⟩ := not_sigma_ker hη.1 hη.2
    obtain ⟨x, hx, a, b⟩ := exists_ne_and (H := F.ε.ker) hη.1.1 (bar_add hψ) (MonoidHom.mem_ker.2 hg) (MonoidHom.mem_ker.2 hg₁) hg' hg₁'
    exact ⟨hη.1, x, MonoidHom.mem_ker.1 hx, a, b⟩
  let V : Set (Place p) := {w | w ∈ T₂ ∧ w ∉ T₁}
  have hV : IsStable F.G V := fun g hg w hw => ⟨(T₂.smul_mem_iff hg).2 hw.1, fun m => hw.2 ((T₁.smul_mem_iff hg).1 m)⟩
  have h1 : ∀ η ∈ T₂.homs (ZMod p), (∀ w ∈ V, Van η w) → ∃ c : ZMod p, η = c • F.σ := fun η hη hv => by
    have hη₁ : η ∈ T₁.homs (ZMod p) := by
      obtain ⟨hadd, hc, -⟩ := T₂.mem_homs_zmod.1 hη
      refine T₁.mem_homs_zmod.2 ⟨hadd, hc, fun w hw g hg => ?_⟩
      by_cases h2 : w ∈ T₂
      · exact hv w ⟨h2, hw⟩ g (w.I_le_D hg)
      · exact homs_inertia hη h2 hg
    by_contra hc
    push Not at hc
    obtain ⟨w, hw, hn, nv⟩ := hcov η (by rw [Finset.mem_filter, Set.Finite.mem_toFinset]; exact ⟨hη₁, hc⟩)
    exact nv (hv w ⟨hw, hn⟩)
  have nsp : ∀ w ∈ T₁, ¬ Van (bar ψ) w → w ∈ pPlaces p ∨ w.IsDeep F.G := fun w hw nv =>
    (hsh w hw).resolve_left fun v => nv fun g hg => by simp [bar, v g hg]
  have ex : ∀ v : F.Prime, ∃ f : v.H →ₜ* Multiplicative ℤ_[p], (Van (bar ψ) v.place → f = 1) ∧ (v.place ∈ T₁ → ¬ Van (bar ψ) v.place →
      (∀ a b, ∃ (g : F.G) (hg : (g : 𝔾 p) ∈ v.place.D), ψ g = a ∧ (f (ArtinSoluble.toCl v.D Set.univ ⟨g, hg, g.2⟩)).toAdd = b) ∧
      (v.place ∈ pPlaces p → ∃ (g : F.G) (hg : (g : 𝔾 p) ∈ v.place.D),
        F.σ g ≠ 0 ∧ ψ g = 0 ∧ (f (ArtinSoluble.toCl v.D Set.univ ⟨g, hg, g.2⟩)).toAdd = 0)) := fun v => by
    by_cases hv : v.place ∈ T₁ ∧ ¬ Van (bar ψ) v.place
    · obtain ⟨f, a, b⟩ := exists_local v hψ (nsp _ hv.1 hv.2) hv.2 (hw _)
      exact ⟨f, fun e => absurd e hv.2, fun _ _ => ⟨a, b⟩⟩
    · exact ⟨1, fun _ => rfl, fun a b => absurd ⟨a, b⟩ hv⟩
  choose fv hfv₀ hfv using ex
  let f : T₂.H →ₜ* Multiplicative ℤ_[p] := T₂.lift fun v => fv v.1
  have hd : ∀ w ∈ V, w ∈ T₂ ∧ w.IsDeep F.G := fun w hw => ⟨hw.1, (hnew w hw.1 hw.2).2.1⟩
  obtain ⟨ξ₀, hξ₀, hval⟩ := exists_hom hV hd h1 f.toMonoidHom
  obtain ⟨δ, hδ, hδv, hon⟩ := hfix T₂ le_rfl ξ₀ hξ₀
  have hξ : ξ₀ + δ ∈ T₂.homs ℤ_[p] := add_mem hξ₀ hδ
  have hψ₂ : ψ ∈ T₂.homs ℤ_[p] := homs_mono _ le hψ
  have val : ∀ w ∈ T₁, ∀ (g : F.G) (hg : (g : 𝔾 p) ∈ w.D), (ξ₀ + δ) g =
      (fv (F.prime w) (cl _ _ (F.mover w * g * (F.mover w)⁻¹))).toAdd := fun w hw g hg => by
    rw [Pi.add_apply, hδv w hw g hg, add_zero, hval w (le hw) (fun h => h.2 hw) g hg]
    exact congrArg Multiplicative.toAdd (T₂.lift_incl _ ⟨F.prime w, T₂.prime_mem_primes.2 (le hw)⟩ _)
  have back : ∀ w ∈ T₁, ∀ (g : F.G), (g : 𝔾 p) ∈ (F.prime w).place.D → ∀ hg : (g : 𝔾 p) ∈ (F.prime w).D, ∃ g' : F.G, (g' : 𝔾 p) ∈ w.D ∧
      (∀ A : Type, [AddCommGroup A] → ∀ η : F.G → A, (∀ a b, η (a * b) = η a + η b) → η g' = η g) ∧
      (ξ₀ + δ) g' = (fv (F.prime w) (ArtinSoluble.toCl _ Set.univ ⟨g, hg⟩)).toAdd := fun w hw g hgD hg => by
    let m : F.G := ⟨F.mover w, F.mover_mem w⟩
    have hm : ((m⁻¹ * g * m⁻¹⁻¹ : F.G) : 𝔾 p) ∈ w.D := by
      rw [← F.mover_smul, Place.mem_D_smul] at hgD
      simpa [m] using hgD
    refine ⟨_, hm, fun A _ η h => hom_conj h _ _, ?_⟩
    rw [val w hw _ hm, show F.mover w * ((m⁻¹ * g * m⁻¹⁻¹ : F.G) : 𝔾 p) * (F.mover w)⁻¹ = g by simp [m, mul_assoc], cl_of_mem hg]
  have van : ∀ w ∈ T₁, Van (bar ψ) w → Van (ξ₀ + δ) w := fun w hw v g hg => by
    have : Van (bar ψ) (F.prime w).place := by
      rw [← F.mover_smul]; exact van_smul (bar_add hψ) (F.mover_mem w) v
    rw [val w hw g hg, hfv₀ _ this]
    rfl
  have nvp : ∀ w, ¬ Van (bar ψ) w → ¬ Van (bar ψ) (F.prime w).place := fun w nv v => nv (by
    rw [← F.mover_smul] at v; exact (van_smul_iff (bar_add hψ) (F.mover_mem w)).1 v)
  have memp : ∀ w ∈ T₁, (F.prime w).place ∈ T₁ := fun w hw => by
    rw [← F.mover_smul]; exact (T₁.smul_mem_iff (F.mover_mem w)).2 hw
  have vbar : ∀ w, Van ψ w → Van (bar ψ) w := fun w v g hg => by simp [bar, v g hg]
  have hdeep : T₁.DeepLE T₂ := ⟨le, fun w hw hn => (hnew w hw hn).2.1⟩
  refine ⟨T₂, hdeep, fun w hw hn => ⟨(hnew w hw hn).1, (hnew w hw hn).2.2⟩, ξ₀ + δ, hψ₂, hξ, fun w hw v => ?_, fun w hw => ?_, fun w hw nv a b => ?_, fun w hwP => ?_, ?_⟩
  · by_cases h' : w ∈ T₁
    · exact van w h' (vbar w v)
    · exact absurd (vbar w v) (hnew w hw h').2.2
  · by_cases h' : w ∈ T₁
    · exact hsh w h'
    · exact .inr (.inr (hnew w hw h').2.1)
  · by_cases h' : w ∈ T₁
    · have nb : ¬ Van (bar ψ) w := fun v => nv (hl.split w h' v).1
      obtain ⟨g, hg, ha, hb⟩ := (hfv _ (memp w h') (nvp w nb)).1 a b
      obtain ⟨g', hg', e, eξ⟩ := back w h' g hg ⟨hg, g.2⟩
      exact ⟨g', hg', (e _ ψ hψ.1).trans ha, eξ.trans hb⟩
    · exact hon w hw h' a b
  · have h' : w ∈ T₁ := T₁.isLevel.pPlaces_subset hwP
    by_cases nb : Van (bar ψ) w
    · obtain ⟨g, hg, hσ, -⟩ := hw w hwP
      exact ⟨g, hg, hσ, (hl.split w h' nb).1 g hg, van w h' nb g hg⟩
    · have hP : (F.prime w).place ∈ pPlaces p := by rw [← F.mover_smul]; exact Place.smul_mem_pPlaces.2 hwP
      obtain ⟨g, hg, hσ, h0, h0'⟩ := (hfv _ (memp w h') (nvp w nb)).2 hP
      obtain ⟨g', hg', e, eξ⟩ := back w h' g hg ⟨hg, g.2⟩
      exact ⟨g', hg', by rwa [e _ F.σ sigma_add], (e _ ψ hψ.1).trans h0, eξ.trans h0'⟩
  · obtain ⟨w, hw, hn, -⟩ := hcov (bar ψ) (by
      rw [Finset.mem_filter, Set.Finite.mem_toFinset]
      exact ⟨bar_mem hψ, fun c e => hg₁' (by rw [e]; simp [sigma_eq_zero hg₁])⟩)
    exact ⟨w, hw, (hnew w hw hn).2.1, fun v => (hnew w hw hn).2.2 (vbar w v)⟩

end ArtinAllFieldsProofs.TowerMarkedPrimes
