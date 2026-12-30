import Gln.ArtinConjecture.AllFieldsProofs.EveryField.Automorphy.CohomologyComparison.Statements
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.Basic
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.Hecke.AdelicOperators
import Gln.ArtinConjecture.AllFields.Assembly.PrincipalSeries.AdelicMatrices
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical
namespace ArtinAllFieldsProofs.EfAuto.CoefFactsP
open ArtinAllFields.Ch ArtinAllFields.Cx ArtinAllFields.Cx.Lc ArtinAllFields.Cx.HeckeOperators ArtinAllFields.Cx.HeckeOperators.Dvr

variable {p N : ℕ} {K : Type} [Field K] [NumberField K] {T : Set (Pl K)} {J : Subgroup (GA K N)} {W : Rep.{0} ℂ J}

theorem part_part_compl (T : Set (Pl K)) (x : GA K N) : part T (part Tᶜ x) = 1 :=
  ga_ext fun v => by by_cases h : v ∈ T <;> simp [h]

theorem part_compl_part (T : Set (Pl K)) (x : GA K N) : part Tᶜ (part T x) = 1 :=
  ga_ext fun v => by by_cases h : v ∈ T <;> simp [h]

theorem part_idem (T : Set (Pl K)) (x : GA K N) : part T (part T x) = part T x :=
  ga_ext fun v => by by_cases h : v ∈ T <;> simp [h]

theorem rel_cong {c : GA K N} (hc : c ∈ cong p K N) : (part Tᶜ c, (1 : J), (1 : ℂ)) ∈ compactIndRelations p K N T J ℂ :=
  ⟨by rw [part_part_compl]; rfl, by rw [part_idem]; exact part_mem_cong Tᶜ hc, rfl⟩

theorem rel_J (hJ : ArtinAllFields.EF.Sh.IsCompactOpenSubgroupAt T J) (j : J) : ((j : GA K N), j, (1 : ℂ)) ∈ compactIndRelations p K N T J ℂ := by
  have e : part T (j : GA K N) = j := hJ.at_ j j.2
  refine ⟨e, ?_, rfl⟩
  show part Tᶜ (j : GA K N) ∈ cong p K N
  rw [← e, part_compl_part]
  exact one_mem _

theorem inv_cong {f : GA K N → W} (h : f ∈ compactIndMaximalTame p K N T J W) {c : GA K N} (hc : c ∈ cong p K N) (a : GA K N) :
    f (a * part Tᶜ c) = f a := by
  simpa using h.1 _ (rel_cong (J := J) hc) a

theorem inv_J (hJ : ArtinAllFields.EF.Sh.IsCompactOpenSubgroupAt T J) {f : GA K N → W} (h : f ∈ compactIndMaximalTame p K N T J W) (j : J) (a : GA K N) :
    W.ρ j (f (a * j)) = f a := by
  simpa using h.1 _ (rel_J (p := p) hJ j) a

theorem smul_apply_eq_of_mem_compactIndRelations {F : GA K N → W} (hc : ∀ c ∈ cong p K N, ∀ a, F (a * part Tᶜ c) = F a)
    (hj : ∀ (j : J) a, W.ρ j (F (a * j)) = F a) :
    ∀ b ∈ compactIndRelations p K N T J ℂ, ∀ g, b.2.2 • W.ρ b.2.1 (F (g * b.1)) = F g := by
  rintro ⟨b, j, r⟩ ⟨e1, e2, e3⟩ g
  dsimp only at e1 e2 e3 ⊢
  subst e3
  have h2 := hc _ e2 (g * j)
  rw [part_idem] at h2
  rw [one_smul, ← part_mul_compl T b, e1, ← mul_assoc, h2, hj]

theorem left_mem {f : GA K N → W} (h : f ∈ compactIndMaximalTame p K N T J W) (x : GA K N) :
    (fun a => f (x * a)) ∈ compactIndMaximalTame p K N T J W := by
  obtain ⟨h1, C, hC, s⟩ := h
  refine ⟨fun b hb g => by simpa only [mul_assoc] using h1 b hb (x * g), (fun g => x * g) ⁻¹' C,
    (Homeomorph.mulLeft x).isCompact_preimage.2 hC, fun g hg => s _ fun b hb c => hg b hb ?_⟩
  show x * (g * b.1) ∈ C
  rwa [← mul_assoc]

theorem sph (hT : ∀ w, w ∈ T ↔ ((p : NumberField.RingOfIntegers K) ∈ w.asIdeal)) {v : Pl K} (hv : v ∉ T)
    {f : GA K N → W} (hc : ∀ c ∈ cong p K N, ∀ a, f (a * part Tᶜ c) = f a) : Sph v f := fun u m a => by
  obtain ⟨x, k, e⟩ := (isMax (S := Tᶜ) hv (fun h => hv ((hT v).2 h))).ge u m
  rw [← e, hc x k]

theorem heckeP_mem_compactIndMaximalTame (hT : ∀ w, w ∈ T ↔ ((p : NumberField.RingOfIntegers K) ∈ w.asIdeal)) (hJ : ArtinAllFields.EF.Sh.IsCompactOpenSubgroupAt T J)
    {v : Pl K} (hv : v ∉ T) (i : ℕ) {f : GA K N → W} (h : f ∈ compactIndMaximalTame p K N T J W) :
    ArtinAllFields.Cx.heckeP v i f ∈ compactIndMaximalTame p K N T J W := by
  have hc : ∀ c ∈ cong p K N, ∀ a, f (a * part Tᶜ c) = f a := fun c m a => inv_cong h m a
  have hs : Sph v f := sph hT hv hc
  have hmax : IsMax v ((cong p K N).map (part Tᶜ)) := isMax (S := Tᶜ) hv (fun h => hv ((hT v).2 h))
  have h0 := h
  obtain ⟨-, C, hC, s⟩ := h0
  rw [hs.heckeP ℂ]
  refine ⟨smul_apply_eq_of_mem_compactIndRelations (fun c m a => ?_) (fun j a => ?_), ?_⟩
  · rw [hp_apply, hp_apply, hmax.sum_left (by rintro _ ⟨u, m, rfl⟩; exact hc u m) ⟨c, m, rfl⟩]
  · have ej : evG v (j : GA K N) = 1 := by rw [← hJ.at_ j j.2, evalGL_part, if_neg hv]
    rw [hp_apply, hp_apply, map_smul, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun Z _ => ?_
    rw [mul_assoc, mul_singleAt_comm ej, ← mul_assoc, inv_J hJ h j]
  · let B : Set (GA K N) := (fun x : GA K N × GA K N => x.1 * x.2) '' ((J : Set (GA K N)) ×ˢ (ArtinAllFields.Top.PrincipalSeries₂.MaximalCompactSubgroup N K : Set (GA K N)))
    have hB : IsCompact B := (hJ.compact.prod ArtinAllFields.Top.PrincipalSeries₂.isCompact_maximalCompactSubgroup).image (by fun_prop)
    have memB : ∀ b ∈ compactIndRelations p K N T J ℂ, b.1 ∈ B := fun b hb =>
      ⟨(part T b.1, part Tᶜ b.1), ⟨by rw [hb.1]; exact b.2.1.2, ArtinAllFields.Top.PrincipalSeries₂.cong_le p hb.2.1⟩, part_mul_compl T b.1⟩
    let m (Z : CoordinateSubspace₂ (completionValuationRing v).k N) : GA K N × GA K N → GA K N := fun x => x.1 * x.2⁻¹ * (put v (rep Z))⁻¹ * x.2
    have cm (Z : CoordinateSubspace₂ (completionValuationRing v).k N) : Continuous (m Z) :=
      ((continuous_fst.mul continuous_snd.inv).mul continuous_const).mul continuous_snd
    let C' : Set (GA K N) := ⋃ Z ∈ gr (completionValuationRing v).k N i, m Z '' (C ×ˢ B)
    have hC' : IsCompact C' := Finset.isCompact_biUnion _ fun Z _ => (hC.prod hB).image (cm Z)
    refine ⟨C', hC', fun g hg => ?_⟩
    rw [hp_apply, Finset.sum_eq_zero fun Z k => s _ fun b hb c => hg b hb
      (Set.mem_biUnion k ⟨(g * put v (rep Z) * b.1, b.1), ⟨c, memB b hb⟩, show m Z _ = _ by simp only [m]; group⟩), smul_zero]

theorem valid (X : Side p K) (𝒮 : Submodule ℂ (GA K N → W))
    (hl : ∀ f ∈ 𝒮, ∀ x : GA K N, (fun a => f (x * a)) ∈ 𝒮) [Fact p.Prime] : (X.sys 𝒮 ∅).Valid where
  act_one := one_smul _
  act_mul := mul_smul
  free _ _ h := mul_eq_right.1 (congrArg Vx.g h)
  lin _ := ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  ρ_one _ := by ext; simp
  ρ_mul _ _ _ := by ext; simp [mul_assoc]
  sub_anti _ _ _ _ := le_rfl
  null_anti _ _ _ le _ h a m := h a fun F sh => m F fun v k => sh v (le k)
  sub_act _ _ _ h := hl _ h _
  null_act _ _ _ h _ m := h _ (BorelIwasawa.inv_mul_mem_support_of_smul X m)

end ArtinAllFieldsProofs.EfAuto.CoefFactsP

open ArtinAllFields.Ch ArtinAllFields.Cx ArtinAllFields.Cx.Lc ArtinAllFields.Cx.HeckeOperators ArtinAllFieldsProofs.EfAuto.CoefFactsP in
theorem ArtinAllFieldsProofs.EfAuto.coefFacts_holds : ArtinAllFieldsProofs.EfAuto.CohomologyComparison.CoefFacts := by
  intro p N _ K _ _ X T J W ι v k hT hJ hv
  have hl : ∀ f ∈ compactIndMaximalTame p K N T J W, ∀ x : GA K N, (fun a => f (x * a)) ∈ compactIndMaximalTame p K N T J W :=
    fun f h x => left_mem h x
  have hm : ∀ j, ∀ f ∈ compactIndMaximalTame p K N T J W, ArtinAllFields.Cx.heckeP (v j) (k j) f ∈ compactIndMaximalTame p K N T J W :=
    fun j f h => heckeP_mem_compactIndMaximalTame hT hJ (hv j) (k j) h
  have hlin : ∀ j, LinOn (compactIndMaximalTame p K N T J W) (ArtinAllFields.Cx.heckeP (N := N) (W := W) (v j) (k j)) := fun j => heckeP_lin (v := v j) _
  refine ⟨valid X _ hl, fun γ f hf => hl f hf _, fun j => ⟨
    { toFun := fun f => ⟨ArtinAllFields.Cx.heckeP (v j) (k j) (f : GA K N → W), hm j f f.2⟩
      map_add' := fun f g => Subtype.ext ((hlin j).add _ f.2 _ g.2)
      map_smul' := fun r f => Subtype.ext ((hlin j).smul r _ f.2) }, fun f => rfl⟩, fun j => ?_⟩
  exact ⟨fun _ _ => rfl, fun _ _ => hlin j, fun _ _ _ f _ => heckeP_left (v := v j) _ f, fun _ _ f h => hm j f h,
    fun s _ f h z => s.map_id.symm ▸ (sph hT (hv j) fun c m a => inv_cong h m a).vanish X (hv j) (A := ∅) (fun _ h => h.elim) z⟩
