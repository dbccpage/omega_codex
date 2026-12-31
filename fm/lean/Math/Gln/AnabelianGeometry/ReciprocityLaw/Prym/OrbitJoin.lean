import Gln.AnabelianGeometry.ReciprocityLaw.Prym.OrbitCover
import Gln.AnabelianGeometry.ReciprocityLaw.Prym.OrbitForm

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Prym.Orbit
open Filter Topology ProPGrothendieck.MotivicMarkedExtensions.T1
variable {p : ℕ} [hp : Fact p.Prime]

theorem exists_hasWildClass (hball : BallOfCircle) {X : Fr p} {N : Subfield X.T.KK} (hN : X.IsModelOverPadicField N) :
    ∃ Z V, IsCoverOf Z X V ∧ ∀ T : Finset Z.T.KK, (∀ a ∈ T, ∀ u, Z.T.af u a = a) →
      ∃ N', Z.IsModelOverPadicField N' ∧ (∀ a ∈ T, a ∈ N') ∧ Form.HasWildClass Z N' := by
  obtain ⟨⟨k, _, ρ, hρ⟩, -⟩ := Top.main_lemma24 p
  obtain ⟨ζ, hζ⟩ := M.o0_z (p := p)
  obtain ⟨V, Z, i, ι, Λ, -, hι, -, hg, ⟨N₁, hN₁, hNN₁⟩, hlattice, hample⟩ :=
    Top.main_lemma93 Top.main_lemma89 p X (ζ 1) k ρ N (by simpa using (hζ 1).1) hρ hN
  refine ⟨Z, V.toOpenSubgroup, ⟨i, ι, fun a => (hι a).1, hg⟩, fun T hT => ?_⟩
  obtain ⟨N₂, hN₂, hN₁₂, hTN⟩ := Top.main_lemma83 p Z N₁ T hN₁ fun a ha => (ProPGrothendieck.tower_mem_fixedField_top_iff Z.T a).2 (hT a ha)
  let f : Z.P →* X.P := V.toSubgroup.subtype.comp i.toMonoidHom
  have hf : Continuous f := continuous_subtype_val.comp i.continuous
  have hclosed : IsClosed (B.ProPQuotientKernel p (⊤ : Subgroup X.P) : Set X.P) :=
    isClosed_univ.isClosedMap_subtype_val _ <| by
      rw [Subgroup.coe_sInf]
      exact isClosed_biInter fun O hO => O.isClosed_of_isOpen hO.1
  have hkernel : B.ProPQuotientKernel p ⊤ ≤ (B.ProPQuotientKernel p ⊤).comap f := by
    rintro _ ⟨d, hd, rfl⟩
    exact ⟨⟨_, trivial⟩, Subgroup.mem_sInf.2 fun O hO => Subgroup.mem_sInf.1 hd _
      (M.mk_lq ((f.comp (⊤ : Subgroup _).subtype).codRestrict ⊤ fun _ => trivial)
        ((hf.comp continuous_subtype_val).subtype_mk _) hO), rfl⟩
  obtain ⟨u, n, hn, heuler⟩ := Nat.exists_eq_pow_mul_and_not_dvd
    (show 2 * Z.g - 2 ≠ 0 by have := ProPGrothendieck.MotivicMarkedExtensions.T1.Z.two_le_genus₂ Z; omega) p hp.out.ne_one
  rw [mul_comm (p ^ u)] at heuler
  obtain ⟨N₃, hN₂₃, Φ, c, hΦ, hturn, hleads⟩ := Top.main_lemma60 Top.main_lemma89 Top.main_lemma96 Top.r_g_tw
    p Z ζ hζ k ρ ((B.ProPQuotientKernel p ⊤).comap f) _ N₂ Λ n u hρ heuler hn
    ⟨(B.kn_normal₂ ⊤).comap f, hclosed.preimage hf, hkernel, N₂, hN₂⟩ hN₂
    (fun a ha => hN₁₂ (hNN₁ a ha)) hlattice hample
  obtain ⟨H, -, hH, hleads⟩ := hleads ⊤ le_top ⟨le_top, fun _ _ => ⟨1, fun a _ => by simp, trivial⟩⟩
  obtain ⟨H', -, hcircle⟩ := Top.main_lemma4 p Z ζ N₃ Φ c H hζ hΦ hH n hleads
  exact ⟨N₃, hΦ.1, fun a ha => hN₂₃ (hTN a ha),
    Form.hasWildClass_of_circle hball hζ hΦ hturn heuler hcircle⟩

theorem oneOrbit_of (hball : BallOfCircle) (hforms : GoodForms) (htwist : Twisting) : OneOrbit := by
  classical
  intro K _ _ X p _ Y T S hY hT hS hindex
  obtain ⟨Z₀, c₀, hc₀, N₀, hN₀⟩ := exists_covering hY hT hS hindex
  obtain ⟨Z, V, hZ, hwild⟩ := exists_hasWildClass hball hN₀
  obtain ⟨c, hc⟩ := c₀.exists_comp hZ
  have hcS (d) : c.hom d ∈ S := (hc d).elim fun e he => he.2 ▸ hc₀ e
  obtain ⟨T', hT', hgood⟩ := hforms p Z
  choose! b hfixed hb using c.holds
  obtain ⟨N, hN, hTN, O, μ, hcontinuous, hadd, htails⟩ :=
    hwild (T' ∪ T.image b) (Finset.forall_mem_union.2 ⟨hT', Finset.forall_mem_image.2 hfixed⟩)
  rw [Finset.forall_mem_union, Finset.forall_mem_image] at hTN
  obtain ⟨ν, rfl⟩ : ∃ ν : X.E → ℤ_[p], ν ∘ c.hom = μ :=
    ⟨_, Function.extend_comp c.isEmbedding_hom.injective μ 0⟩
  refine ⟨O.toSubgroup.map c.hom, ν, c.isCover_map O, Subgroup.map_le_iff_le_comap.2 fun d _ => hcS d,
    ⟨c.isEmbedding_hom.isInducing.continuousOn_image_iff.2 hcontinuous, ?_⟩, fun η f hη hf hpow => ?_⟩
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    rw [← map_mul]
    exact hadd x hx y hy
  have htame : IsTame (hη.toMonoidHom.comp (c.hom.codRestrict S hcS)) :=
    ⟨(Extension.isCover_iff.1 (hη.isCover_ker hS)).2.preimage c.isOpenEmbedding.continuous, f, hf,
      fun u => hpow _ (hcS u)⟩
  filter_upwards [htails]
  rintro m ⟨ζ, ψ, hζ, hψ, h⟩
  obtain ⟨k, hk⟩ := c.hasTails (θ := η * power (O.toSubgroup.map c.hom) ν m ζ) hN
    (fun a ha => ⟨b a, hTN.2 ha, hb a ha⟩)
    (fun d => by
      rw [Pi.mul_apply, power_of_mem (Subgroup.mem_map_of_mem _ d.2), MonoidHom.mul_apply, hψ]
      rfl)
    (htwist p Z N O ψ _ hN (hgood N hN hTN.1) htame h)
  exact ⟨ζ, k, hζ, hk⟩

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Prym.Orbit
