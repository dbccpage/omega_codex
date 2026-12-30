import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MarkedLineExtensions.AbelianCover.CommonKernel

namespace AbsoluteGrothendieck.LocalLinesDensityOne.AbelianCover
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0 AbsoluteGrothendieck.ProPCurveIsomorphisms AbsoluteGrothendieck.LocalLinesDensityOne.MarkedExtensions
noncomputable section

variable {k : Type} [Field k] {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  {pr : E →* AbsGaloisGroup₂ k} {M : ℕ+} {m : ℕ} {x : Fin (m + 3) → E} {p : ℕ} [Fact p.Prime] {ι : Kb k →+* Qb p}
  {F1 : Type} [Group F1] [TopologicalSpace F1] [IsTopologicalGroup F1] {q : Uab pr M →* F1}
  {G1 : Subgroup (padicAbsGaloisGroup p)} {ρ1 : G1 →* MulAut F1} {s : G1 →* E} {n' : ℕ} {y1 : Fin n' → F1}
  {cb : Fin n' → Fin (m + 3)} {tb : Fin n' → E}

def cj (e : E) : Uab pr M ≃* Uab pr M := MulAut.conjNormal e

theorem coe_cj_eq_conj (e : E) (u : Uab pr M) : ((cj e u : Uab pr M) : E) = e * u * e⁻¹ := rfl

theorem continuous_cj₃ (e : E) : Continuous (cj (pr := pr) (M := M) e) :=
  Continuous.subtype_mk (f := fun u : Uab pr M => e * (u : E) * e⁻¹) (by fun_prop) _

theorem mem_coverQuotientKernel_iff {e : E} : e ∈ CoverQuotientKernel pr M q ↔ ∃ h : e ∈ Uab pr M, q ⟨e, h⟩ = 1 :=
  ⟨fun ⟨u, hu, h⟩ => h ▸ ⟨u.2, hu⟩, fun ⟨h, h1⟩ => ⟨⟨e, h⟩, h1, rfl⟩⟩

theorem coe_mem_coverQuotientKernel_iff (u : Uab pr M) : (u : E) ∈ CoverQuotientKernel pr M q ↔ q u = 1 := mem_coverQuotientKernel_iff.trans ⟨fun h => h.2, fun h => ⟨u.2, h⟩⟩

theorem coverQuotientKernel_le : CoverQuotientKernel pr M q ≤ Uab pr M := fun _ h => (mem_coverQuotientKernel_iff.1 h).1

theorem map_cj_eq_one (hC : Cov pr x p ι M q ρ1 s y1 cb tb) (e : E) {u : Uab pr M} (hu : q u = 1) : q (cj e u) = 1 := by
  rw [hC.ker] at hu ⊢
  rintro V hV hO ⟨a, ha⟩
  exact hu (V.comap (cj (pr := pr) (M := M) e).toMonoidHom) (hV.comap _) (hO.preimage (continuous_cj₃ e))
    ⟨a, (Subgroup.index_comap_of_surjective (f := (cj (pr := pr) (M := M) e).toMonoidHom) V (cj e).surjective).trans ha⟩

theorem coverQuotientKernel_normal (hC : Cov pr x p ι M q ρ1 s y1 cb tb) : (CoverQuotientKernel pr M q).Normal :=
  ⟨fun f hf e => by
    obtain ⟨h, h1⟩ := mem_coverQuotientKernel_iff.1 hf
    exact (coe_mem_coverQuotientKernel_iff (cj e ⟨f, h⟩)).2 (map_cj_eq_one hC e h1)⟩

theorem kil_nq_proP_quotient : KilledByCharacters pr (CoverQuotientKernel pr M q) M := fun l hl _ hu => (coverQuotientKernel_le hu).2 l hl

theorem killedByCharacters_coverQuotientKernel (hC : Cov pr x p ι M q ρ1 s y1 cb tb) (a : ℕ) (M' : ℕ+) (h : (M' : ℕ) = p ^ a) :
    KilledByCharacters pr (CoverQuotientKernel pr M q) M' := by
  intro l hl u hu
  obtain ⟨h0, h1⟩ := mem_coverQuotientKernel_iff.1 hu
  let φ : Uab pr M →* Multiplicative (ZMod M') := MonoidHom.mk' (fun v => Multiplicative.ofAdd (l v))
    (fun v w => congrArg Multiplicative.ofAdd (hl.2 _ v.2.1 _ w.2.1))
  have hc : Continuous (fun v : Uab pr M => (⟨v, v.2.1⟩ : pr.ker)) := by fun_prop
  have h2 : φ.ker.index ∣ p ^ a := by
    rw [Subgroup.index_ker, ← h]
    simpa using Subgroup.card_subgroup_dvd_card φ.range
  obtain ⟨b, -, hb⟩ := (Nat.dvd_prime_pow Fact.out).1 h2
  exact (hC.ker _).1 h1 φ.ker inferInstance ((hl.1.isOpen_fiber 0).preimage hc) ⟨b, hb⟩

def IsConjugationAction (q : Uab pr M →* F1) (κ : E →* MulAut F1) : Prop := ∀ (e : E) (u : Uab pr M), κ e (q u) = q (cj e u)

theorem exists_isConjugationAction (hC : Cov pr x p ι M q ρ1 s y1 cb tb) : ∃ κ : E →* MulAut F1, IsConjugationAction q κ := by
  let f : E → F1 → F1 := fun e d => q (cj e (Function.surjInv hC.onto d))
  have hf : ∀ e u, f e (q u) = q (cj e u) := by
    intro e u
    have h := map_cj_eq_one hC e (u := Function.surjInv hC.onto (q u) * u⁻¹) (by simp [Function.surjInv_eq])
    rwa [map_mul, map_mul, map_inv, map_inv, mul_inv_eq_one] at h
  have hm : ∀ e e' d, f (e * e') d = f e (f e' d) := by
    intro e e' d
    obtain ⟨u, rfl⟩ := hC.onto d
    rw [hf (e * e') u, hf e' u, hf e (cj e' u)]
    congr 1
    exact Subtype.ext (by simp [coe_cj_eq_conj, mul_assoc])
  have h1 : ∀ d, f 1 d = d := by
    intro d
    obtain ⟨u, rfl⟩ := hC.onto d
    rw [hf]
    congr 1
    exact Subtype.ext (by simp [coe_cj_eq_conj])
  let g : E → MulAut F1 := fun e =>
    { toFun := f e
      invFun := f e⁻¹
      left_inv := fun d => by rw [← hm, inv_mul_cancel, h1]
      right_inv := fun d => by rw [← hm, mul_inv_cancel, h1]
      map_mul' := fun d d' => by
        obtain ⟨u, rfl⟩ := hC.onto d
        obtain ⟨u', rfl⟩ := hC.onto d'
        rw [← map_mul, hf, hf, hf, map_mul, map_mul] }
  exact ⟨MonoidHom.mk' g fun e e' => MulEquiv.ext (hm e e'), hf⟩

variable {κ : E →* MulAut F1}

theorem conjugationAction_coe_eq_conj (hC : Cov pr x p ι M q ρ1 s y1 cb tb) (hκ : IsConjugationAction q κ) (u : Uab pr M) (d : F1) :
    κ u d = q u * d * (q u)⁻¹ := by
  obtain ⟨v, rfl⟩ := hC.onto d
  rw [hκ, ← map_inv, ← map_mul, ← map_mul]
  rfl

theorem conjugationAction_section_eq (hC : Cov pr x p ι M q ρ1 s y1 cb tb) (hκ : IsConjugationAction q κ) (τ : G1) (d : F1) : κ (s τ) d = ρ1 τ d := by
  obtain ⟨v, rfl⟩ := hC.onto d
  rw [hκ]
  exact hC.act τ v _ rfl

theorem continuous_conjugationAction [CompactSpace E] [T2Space F1] (hm : Mark pr x) (hC : Cov pr x p ι M q ρ1 s y1 cb tb) (hκ : IsConjugationAction q κ)
    (e : E) : Continuous (κ e) := by
  have : CompactSpace (Uab pr M) := isCompact_iff_compactSpace.1 (isClosed_characterKernel hm).isCompact
  rw [(hC.cont.isClosedMap.isQuotientMap hC.cont hC.onto).continuous_iff]
  have h : κ e ∘ q = q ∘ cj e := funext (hκ e)
  rw [h]
  exact hC.cont.comp (continuous_cj₃ e)

end
end AbsoluteGrothendieck.LocalLinesDensityOne.AbelianCover
