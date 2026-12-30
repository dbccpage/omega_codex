import Gln.Functoriality.SmallRank.PadicGroups.GeometricLemma.SubgroupHaarMeasures
open Set Filter Topology MeasureTheory
open scoped Pointwise
set_option linter.unusedSectionVars false
namespace SymplecticTransfer.GeometricLemmaDoubleCoset
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
  [LocallyCompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  {Y : Type} [AddCommGroup Y] [Module ℂ Y] {P Q : Subgroup G} {E : Representation ℂ P Y}

def compactInductionSubmodule (E : Representation ℂ P Y) (O : Set G) : Submodule ℂ (G → Y) where
  carrier := compactInductionSubmodule₂ P E O
  zero_mem' := ⟨FSmooth.zero, by simp, ⟨∅, isCompact_empty, by simp⟩, by simp⟩
  add_mem' := by
    rintro f g ⟨a1, a2, ⟨C, a3, a4⟩, a5⟩ ⟨b1, b2, ⟨C', b3, b4⟩, b5⟩
    have k : ∀ x, (f + g) x ≠ 0 → f x ≠ 0 ∨ g x ≠ 0 := fun x hx => by
      by_contra h; push Not at h; exact hx (by simp [h.1, h.2])
    exact ⟨a1.add b1, fun p x => by simp [a2, b2], ⟨C ∪ C', a3.union b3, fun x hx => (k x hx).elim
      (fun h => mul_subset_mul_left subset_union_left (a4 x h))
      (fun h => mul_subset_mul_left subset_union_right (b4 x h))⟩,
      fun x hx => (k x hx).elim (a5 x) (b5 x)⟩
  smul_mem' := by
    rintro c f ⟨a1, a2, ⟨C, a3, a4⟩, a5⟩
    have k : ∀ x, (c • f) x ≠ 0 → f x ≠ 0 := fun x hx h => hx (by simp [h])
    exact ⟨a1.comp (c • ·), fun p x => by simp [a2], ⟨C, a3, fun x hx => a4 x (k x hx)⟩,
      fun x hx => a5 x (k x hx)⟩
theorem rt_mem_compactInductionSubmodule {O : Set G} {f : G → Y} (hf : f ∈ compactInductionSubmodule E O) {q : G} (hO : ∀ g, g * q ∈ O → g ∈ O) :
    rt q f ∈ compactInductionSubmodule E O := by
  obtain ⟨a1, a2, ⟨C, a3, a4⟩, a5⟩ := hf
  refine ⟨a1.rt q, fun p x => by simp [mul_assoc, a2], ⟨C * {q⁻¹}, a3.mul isCompact_singleton,
    fun x hx => ?_⟩, fun x hx => hO x (a5 _ hx)⟩
  obtain ⟨p, hp, c, hc, e⟩ := a4 _ hx
  exact ⟨p, hp, c * q⁻¹, mul_mem_mul hc rfl, by simp only at e ⊢; rw [← mul_assoc, e]; simp⟩
theorem comp_mem_compactInductionSubmodule {O : Set G} {f : G → Y} (hf : f ∈ compactInductionSubmodule E O) {a : Module.End ℂ Y}
    (ha : ∀ p, a * E p = E p * a) : (fun g => a (f g)) ∈ compactInductionSubmodule E O := by
  obtain ⟨a1, a2, ⟨C, a3, a4⟩, a5⟩ := hf
  have k : ∀ x, a (f x) ≠ 0 → f x ≠ 0 := fun x hx h => hx (by simp [h])
  exact ⟨a1.comp a, fun p x => by simp only [a2]; exact LinearMap.congr_fun (ha p) _,
    ⟨C, a3, fun x hx => a4 x (k x hx)⟩, fun x hx => a5 x (k x hx)⟩
abbrev Pw (P : Subgroup G) (w : G) : Subgroup G := P.comap (MulAut.conj w).toMonoidHom
theorem mem_conjSubgroup_iff_mul_mul_inv {w x : G} : x ∈ Pw P w ↔ w * x * w⁻¹ ∈ P := Iff.rfl
theorem mem_Z {w g : G} : g ∈ (P : Set G) * {w} * (Q : Set G) ↔ ∃ a ∈ P, ∃ b ∈ Q, g = a * w * b := by
  constructor
  · rintro ⟨_, ⟨a, ha, w', hw', rfl⟩, b, hb, rfl⟩
    exact ⟨a, ha, b, hb, by rw [show w' = w from hw']⟩
  · rintro ⟨a, ha, b, hb, rfl⟩; exact mul_mem_mul (mul_mem_mul ha rfl) hb
open Classical in
noncomputable def rho (E : Representation ℂ P Y) (w r : G) : Module.End ℂ Y :=
  if h : w * r * w⁻¹ ∈ P then E ⟨_, h⟩ else 0
theorem rho_eq {w r : G} (h : r ∈ Pw P w) : rho E w r = E ⟨w * r * w⁻¹, h⟩ := dif_pos (mem_conjSubgroup_iff_mul_mul_inv.1 h)
theorem rho_act (hE : Smooth E) (w : G) : Act (Pw P w) (rho E w) := by
  refine ⟨fun a ha b hb y => ?_, fun y => ?_⟩
  · rw [rho_eq ((Pw P w).mul_mem ha hb), rho_eq ha, rho_eq hb, ← Module.End.mul_apply, ← map_mul]
    congr 2; ext; simp [mul_assoc]
  · obtain ⟨U, hU, e⟩ := isOpen_induced_iff.1 (hE y)
    have h1 : (1 : G) ∈ U := by
      have : (1 : P) ∈ Subtype.val ⁻¹' U := by rw [e]; simp
      exact this
    have c : Continuous fun r : G => w * r * w⁻¹ := by fun_prop
    filter_upwards [c.continuousAt.preimage_mem_nhds (hU.mem_nhds (by simpa using h1))] with r hr hp
    rw [rho_eq hp]
    have : (⟨_, hp⟩ : P) ∈ Subtype.val ⁻¹' U := hr
    rw [e] at this; exact this
theorem compactInduction_apply_mul_eq_rho {O : Set G} {f : G → Y} (hf : f ∈ compactInductionSubmodule E O) (w : G) :
    ∀ p ∈ Pw P w, ∀ x, f (w * (p * x)) = rho E w p (f (w * x)) := fun p hp x => by
  rw [rho_eq hp, ← hf.2.1]; congr 1; simp [mul_assoc]
theorem compactInduction_CS_leftTranslate (hP : IsClosed (P : Set G)) (hQ : IsClosed (Q : Set G)) {w : G} {O : Set G}
    (hO : IsOpen O) (hd : ∀ p ∈ P, ∀ q ∈ Q, p * w * q ∉ O)
    (hO' : IsOpen (O ∪ (P : Set G) * {w} * (Q : Set G))) {f : G → Y}
    (hf : f ∈ compactInductionSubmodule E (O ∪ (P : Set G) * {w} * (Q : Set G))) : HasCompactSupportModulo (Pw P w) Q fun g => f (w * g) := by
  obtain ⟨a1, a2, ⟨C, a3, a4⟩, a5⟩ := hf
  have hcl : IsClosed {g | f g ≠ 0} := ((a1.isLocallyConstant.isClopen_fiber 0).compl).isClosed
  have hZ : (P : Set G) * {w} * (Q : Set G) = Oᶜ ∩ (O ∪ (P : Set G) * {w} * (Q : Set G)) := by
    ext g
    refine ⟨fun h => ⟨?_, Or.inr h⟩, fun h => h.2.resolve_left h.1⟩
    obtain ⟨a, ha, b, hb, rfl⟩ := mem_Z.1 h
    exact hd a ha b hb
  obtain ⟨D, d1, d2, d3⟩ := baire P Q hP hQ w _ (fun g => mem_Z)
    (hZ ▸ hO.isClosed_compl.isLocallyClosed.inter hO'.isLocallyClosed) (C ∩ {g | f g ≠ 0} ∩ Oᶜ)
    ((a3.inter_right hcl).inter_right hO.isClosed_compl)
    (fun g hg => (a5 g hg.1.2).resolve_left hg.2)
  refine ⟨D, d1, d2, fun q hq h0 => ?_⟩
  obtain ⟨p, hp, c, hc, e⟩ := a4 _ h0
  have e : p * c = w * q := e
  have e1 : c = p⁻¹ * w * q := by rw [mul_assoc, ← e]; simp
  obtain ⟨a, ha, d, hd', e2⟩ := d3 c ⟨⟨hc, fun h => h0 (by
    show f (w * q) = 0
    rw [← e, a2 ⟨p, hp⟩, h, map_zero])⟩, e1 ▸ hd _ (P.inv_mem hp) q hq⟩
  refine ⟨w⁻¹ * (p * a) * w, mem_conjSubgroup_iff_mul_mul_inv.2 (by simpa [mul_assoc] using P.mul_mem hp ha), d, hd', ?_⟩
  calc q = w⁻¹ * (p * c) := by rw [e]; simp
    _ = _ := by rw [e2]; group
end SymplecticTransfer.GeometricLemmaDoubleCoset
namespace SymplecticTransfer
open GeometricLemmaDoubleCoset
theorem tGeo : GeometricObligation := by
  intro G _ _ _ _ _ _ _ _ _ P Q V w t O ht cV cw hP hQ hV hVQ hn hB hHV htQ hc hO hOs hw hO' mV mW
    Y _ _ E hE N a ha hann f hf
  have hPw : IsClosed (Pw P w : Set G) := hP.preimage (f := fun x => w * x * w⁻¹) (by fun_prop)
  have hW : IsClosed ((V ⊓ Pw P w : Subgroup G) : Set G) := hV.inter hPw
  have hB := big_of hV hB
  obtain ⟨ν, hν, m⟩ := exists_subgroupHaarMeasure_map_conj_eq_smul hV hB mV
  obtain ⟨ν₁, hν₁, m₁⟩ := exists_subgroupHaarMeasure_map_conj_eq_smul hW (hB.sub hW inf_le_left) mW
  have := hν.fin
  have hd : ∀ p ∈ P, ∀ q ∈ Q, p * w * q ∉ O := fun p hp q hq h =>
    hw (by simpa [mul_assoc] using hOs _ (P.inv_mem hp) _ (Q.inv_mem hq) _ h)
  have hr : ∀ q ∈ Q, ∀ g, g * q ∈ O ∪ (P : Set G) * {w} * (Q : Set G) →
      g ∈ O ∪ (P : Set G) * {w} * (Q : Set G) := by
    rintro q hq g (h | h)
    · exact Or.inl (by simpa using hOs 1 P.one_mem _ (Q.inv_mem hq) _ h)
    · obtain ⟨x, hx, y, hy, e⟩ := mem_Z.1 h
      exact Or.inr (mem_Z.2 ⟨x, hx, y * q⁻¹, Q.mul_mem hy (Q.inv_mem hq), by rw [← mul_assoc, ← e]; simp⟩)
  replace hf : f ∈ compactInductionSubmodule E _ := hf
  set F := ∑ j : Fin N, ((((cV / cw : NNReal) : ℝ) : ℂ) ^ (j : ℕ))⁻¹ •
    (fun g => a j (f (g * t ^ (j : ℕ)))) with hFd
  have hF : F ∈ compactInductionSubmodule E (O ∪ (P : Set G) * {w} * (Q : Set G)) := Submodule.sum_mem _ fun j _ =>
    Submodule.smul_mem _ _ (comp_mem_compactInductionSubmodule (rt_mem_compactInductionSubmodule hf (hr _ (Q.pow_mem htQ j))) (ha j))
  obtain ⟨J, hJ, H⟩ := GeometricLemmaDoubleCoset.unif (ρ := rho E w) hB hν hν₁ hPw hQ hV hVQ hHV hn (hF.1.lt w) (compactInduction_apply_mul_eq_rho hF w)
    (compactInduction_CS_leftTranslate hP hQ hO hd hO' hF) (by
      intro q hq
      obtain ⟨C, c1, c2, c3⟩ := (compactInduction_CS_leftTranslate hP hQ hO hd hO' hf).supp hPw hQ hV hVQ hHV
        (D' := insert q (range fun j : Fin N => q * t ^ (j : ℕ))) ((finite_range _).insert _).isCompact
        (insert_subset hq (range_subset_iff.2 fun j => Q.mul_mem hq (Q.pow_mem htQ _)))
      obtain ⟨J, hJ, hCJ⟩ := hB C c1 c2
      have s1 : ∀ j : Fin N, Supp V (V ⊓ Pw P w) J fun x => f (w * (x * q * t ^ (j : ℕ))) := fun j => by
        simpa only [mul_assoc] using c3 _ (Or.inr ⟨j, rfl⟩) J hCJ
      refine van_of_inv (φ := fun x => F (w * (x * q))) hB hν hν₁ hW inf_le_left inf_le_right (rho_act hE w)
        ((hF.1.lt w).isLocallyConstant.comp_continuous (continuous_mul_const q))
        (fun r hr x => by rw [mul_assoc r, compactInduction_apply_mul_eq_rho hF w r hr.2]) hJ (fun x hx h0 => ?_) fun ℓ hℓ => ?_
      · by_contra h
        refine h0 ?_
        simp only [hFd, Finset.sum_apply, Pi.smul_apply]
        refine Finset.sum_eq_zero fun j _ => ?_
        have : f (w * (x * q * t ^ (j : ℕ))) = 0 := by
          by_contra h1; exact h (s1 j x hx h1)
        rw [mul_assoc w, this]; simp
      · have := point hB hν hν₁ hW (rho_act hE w) hn htQ (mem_conjSubgroup_iff_mul_mul_inv.2 ht) hc m m₁ a
          (fun j p hp y => by rw [rho_eq hp]; exact LinearMap.congr_fun (ha j _) y)
          (fun ℓ hℓ y => by
            have e : ∀ j : ℕ, rho E w (t ^ j) = E ⟨_, ht⟩ ^ j := fun j => by
              rw [rho_eq ((Pw P w).pow_mem (mem_conjSubgroup_iff_mul_mul_inv.2 ht) j), ← map_pow]; congr 1; ext; simp [_root_.conj_pow]
            simp only [e]
            refine (Submodule.span_le (p := LinearMap.ker ℓ)).2 ?_ (hann y)
            rintro _ ⟨p, y', hp, rfl⟩
            have h1 : w⁻¹ * p.1 * w ∈ Pw P w := mem_conjSubgroup_iff_mul_mul_inv.2 (by simp [mul_assoc])
            have := hℓ _ ⟨hp, h1⟩ y'
            rw [rho_eq h1] at this
            simpa [mul_assoc, sub_eq_zero] using this)
          (hf.1.lt w).isLocallyConstant (compactInduction_apply_mul_eq_rho hf w) hq hJ (c3 _ (Or.inl rfl) J hCJ) s1 ℓ hℓ
        simpa only [hFd, Finset.sum_apply, Pi.smul_apply, mul_assoc] using this)
  obtain ⟨s, r, c, h1, h2, h3⟩ := avg hF.1 ν J hJ.2.1
  have p0 : ((ν.real J : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (hν.real_pos hJ).ne'
  have hA : ∑ m ∈ s, c m • rt (r m) F ∈ compactInductionSubmodule E (O ∪ (P : Set G) * {w} * (Q : Set G)) :=
    Submodule.sum_mem _ fun m hm => Submodule.smul_mem _ _ (rt_mem_compactInductionSubmodule hF (hr _ (hVQ (hJ.1 (h1 m hm)))))
  have hA0 : ∑ m ∈ s, c m • rt (r m) F ∈ compactInductionSubmodule₂ P E O := by
    refine ⟨hA.1, hA.2.1, hA.2.2.1, fun g hg => (hA.2.2.2 g hg).resolve_right fun h => hg ?_⟩
    obtain ⟨p, hp, q, hq, rfl⟩ := mem_Z.1 h
    have z : (∑ m ∈ s, c m • rt (r m) F) (w * q) = 0 :=
      (Module.forall_dual_apply_eq_zero_iff ℂ _).1 fun ℓ => by
        rw [← h3]; simpa only [mul_assoc] using H q hq ℓ
    rw [mul_assoc, hA.2.1 ⟨p, hp⟩, z, map_zero]
  have e : F = ((ν.real J : ℝ) : ℂ)⁻¹ • (∑ m ∈ s, c m • rt (r m) F - ∑ m ∈ s, c m • (rt (r m) F - F)) := by
    rw [← Finset.sum_sub_distrib]
    simp only [smul_sub, sub_sub_cancel]
    rw [← Finset.sum_smul, h2, smul_smul, inv_mul_cancel₀ p0, one_smul]
  rw [e]
  exact Submodule.smul_mem _ _ (Submodule.sub_mem _ (Submodule.mem_sup_left (Submodule.subset_span hA0))
    (Submodule.mem_sup_right (Submodule.sum_mem _ fun m hm => Submodule.smul_mem _ _
      (Submodule.subset_span ⟨_, hJ.1 (h1 m hm), F, hF, rfl⟩))))
end SymplecticTransfer
