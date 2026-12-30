import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.RationalField.Defs
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SteinbergConverse.DeterminantTwist
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.PotentialAutomorphy.Preliminaries
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.PotentialAutomorphy.RepresentedSums
import Gln.AutomorphicForms.GeneralLinear.Assembly.Artin.UnitaryPowers
import Gln.GaussianModel.SteinbergForms.TrueCovers.Patching.Main

open NumberField Filter Complex RamanujanSelberg Matrix
open scoped Classical ComplexConjugate

namespace GeneralLinearForms.NoTransfers
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Descent LanglandsGroupTheory
open SteinbergForms.Actual.Patch (place exists_pow_mem eventually_split eventually_place pnorm_place)

theorem s_cover (K : Type) [Field K] [NumberField K] : St_cover K where
  twist β s hs h L _ _ Θ Z N hE hA := by
    refine ⟨(h L Θ Z N hE hA).1, fun Λ => ?_⟩
    obtain ⟨n, ρ, hρ, irr⟩ := (h L Θ Z N hE hA).2 Λ
    refine ⟨n, Steinberg.DeterminantTwistRemoval₂.twist s hs ρ, hρ.mono fun v hv => ⟨hv.1, fun u hu => ?_⟩, fun j hj M hM => irr j hj M fun g => ?_⟩
    · change (exp (s * Z.pos u) • (ρ u).val).charpoly.roots = _
      rw [FiniteCoverTheory.Join.roots_smul, hv.2 u hu, Multiset.map_map]
      refine (Multiset.map_congr rfl fun z _ => ?_).trans (Multiset.map_id _)
      have n0 : (GaussianFoundations.Ideles.pnorm v : ℂ) ≠ 0 := by
        have := NumberField.HeightOneSpectrum.one_lt_absNorm v
        exact Nat.cast_ne_zero.2 (by unfold GaussianFoundations.Ideles.pnorm; omega)
      change exp (s * Z.pos u) * (Arcs.placeNormNegPow v s * z) = z
      rw [hu.pos, Arcs.placeNormNegPow, cpow_def_of_ne_zero n0, ← mul_assoc, ← exp_add, natCast_log]
      simp [mul_comm]
    · have h : Commute M (exp (s * Z.pos (g ^ j : Λ.group)) • (ρ (g ^ j)).val) := hM g
      have := h.smul_right (exp (s * Z.pos (g ^ j : Λ.group)))⁻¹
      rwa [inv_smul_smul₀ (exp_ne_zero _)] at this
  res γ h L _ _ Θ Z N hE hA := by
    obtain ⟨ι, hι⟩ := FiniteCoverTheory.Main.setting.infinite N hE
    refine ⟨(FiniteCoverTheory.Main.setting.labels hE hA hι K).1, fun Λ => ?_⟩
    obtain ⟨n, ρ, hρ, irr⟩ := (h L Θ Z N hE hA).2 (Forms.rationalLabels N)
    have D := degs K
    let i : Λ.group →ₜ* (Forms.rationalLabels N).group := ⟨Subgroup.inclusion le_top, continuous_inclusion (Set.subset_univ _)⟩
    obtain ⟨j, pos, mem⟩ := exists_pow_mem Λ.isOpen
    refine ⟨n, ρ.comp i, Λ.eventually_exists.and ?_, fun a ha M c => irr _ (mul_pos pos ha) M fun z => pow_mul z j a ▸ c ⟨_, mem z⟩⟩
    have e : ∀ᶠ w : Pl ℚ in cofinite, ∀ p, place p = w → ∀ θ, IsFrobenius N p θ → (ρ ⟨θ, trivial⟩).val.charpoly.roots = γ w := by
      refine eventually_place.1 ((eventually_split (hρ.mono fun _ => And.right)).mono fun p hp p' e θ f => ?_)
      obtain rfl : p' = p := Rat.HeightOneSpectrum.primesEquiv.symm.injective e
      obtain ⟨v, k, e⟩ := hp ⟨θ, trivial⟩ f
      obtain rfl : v = place p' := SteinbergRankThree.Full.injective_pnorm_rat (by simpa)
      exact e
    refine (D.up _ e).mono fun v hv u hu => ?_
    obtain ⟨p, θ, m, f, pow⟩ := hu.power
    have un := (D.mem p (place p) (Maass.Legs.mem_primesAbove.1 (Forms.mem_above_rat.2 rfl)) v).1 (Maass.Legs.mem_primesAbove.1 m)
    rw [res, ← hv p un.symm θ f, ← (D.deg v).1, ← cross_pow, ← map_pow]
    exact congrArg (fun z => (ρ z).val.charpoly.roots) (Subtype.ext pow)
  norm β h ne := by
    obtain ⟨L, _, _, ⟨Θ⟩, hE⟩ := LanglandsGroupTheory.Main.equipped_exists
    obtain ⟨Z, N, hA⟩ := (LanglandsGroupTheory.Main.theorem4 L Θ).2
    obtain ⟨⟨Λ⟩, h⟩ := h L Θ Z N hE hA
    obtain ⟨n, ρ, hρ, irr⟩ := h Λ
    have X := Link.level hA Λ
    refine (Link.level hA Λ).ip (auxiliary_assembly_step_holds K) (degs K) (s_ad s_dec.1 s_dec.2) (s_abel auxiliary_assembly_step_holds degs) ρ ⟨Nat.pos_of_ne_zero ?_, fun M hM => irr 1 one_pos M fun g => hM _⟩ _
      ((auxiliary_assembly_step_holds K).tm _ (X.tm s_uni β ⟨Z, N, Λ, n, ρ, hρ.mono fun _ => And.right⟩)) (hρ.mono fun v hv u hu => ?_)
    · rintro rfl
      obtain ⟨v, -, ⟨⟨u, hu⟩, e⟩, h⟩ := ((degs K).inf.and_eventually (hρ.and ne)).exists
      exact h ((e u hu).symm.trans (by simp))
    · exact (trace_eq_sum_roots_charpoly _).trans (congrArg Multiset.sum (hv.2 u hu))
  rep β h L _ _ Θ hE := by
    obtain ⟨Z, N, hA⟩ := (LanglandsGroupTheory.Main.theorem4 L Θ).2
    obtain ⟨⟨Λ⟩, h⟩ := h L Θ Z N hE hA
    obtain ⟨n, ρ, hρ, -⟩ := h Λ
    exact ⟨Z, N, Λ, n, ρ, hρ.mono fun _ => And.right⟩

theorem s_pairs : St_pairs := by
  intro aut L _ _ Θ hE
  have P := s_pre L Θ hE
  refine ⟨fun K _ _ α β hα hβ => ?_, fun K _ _ γ β c hγ hβ h => ?_, fun S c γ δ hc => ((s_part _ P).1 ℚ (aut L Θ hE) S c hc).2 γ δ⟩
  · have X := (P.level K).some
    obtain ⟨_, tb⟩ := X.tm s_uni β hβ
    have h : Represents Θ (ProductsFromTransfers.tn α (cj β)) := (hα.tensor hβ.dual).congr (tb.mono fun v hv => by
      change tensor _ _ = _
      rw [multiset_tensor_eq_ten]
      exact congrArg _ (Multiset.map_congr rfl fun z hz => Complex.inv_eq_conj (hv.2 z hz)))
    obtain ⟨n, hn⟩ := (waP ℚ _ _ (aut L Θ hE _ (P.induce K _ h)) (aut L Θ hE _ P.one)).1
    have e1 : (fun v => tr (inductionToRat (ProductsFromTransfers.tn α (cj β))) v * conj (tr (SatakeSystemBackground.one : Sys ℚ) v)) = tr (inductionToRat (ProductsFromTransfers.tn α (cj β))) := by
      funext v; simp [tr, SatakeSystemBackground.one]
    rw [HasMeanInnerProduct, e1] at hn
    have := (indM K _ α (X.tm s_uni _ h)).1 n hn
    rw [funext (Uniq.trace_tensor_conj α β)] at this
    exact ⟨n, this⟩
  · choose T hN hT using (degs K).fib
    have tr' : Tm (res K γ) := hγ.imp fun n h => ((degs K).up _ h).mono fun v hv => ⟨by simp [res, hv.1], fun z hz => by
      obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.1 hz
      rw [norm_pow, hv.2 x hx, one_pow]⟩
    obtain ⟨C, hC⟩ := (auxiliary_assembly_step_holds K).tm _ tr'
    obtain ⟨D, hD⟩ := (auxiliary_assembly_step_holds K).tm _ hβ
    refine (hasDirichletMean_degreeOnePlaceSum_iff hT (degs K) ⟨C * D, fun v => ?_⟩ c).1 ?_
    · rw [norm_mul, RCLike.norm_conj]; exact mul_le_mul (hC v) (hD v) (norm_nonneg _) ((norm_nonneg _).trans (hC v))
    · unfold HasMeanInnerProduct at h
      convert h using 1
      funext w
      simp only [trace_inductionToRat hT, degreeOnePlaceSum, map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun v hv => ?_
      split_ifs with e
      · simp [tr, res, show v.asIdeal.inertiaDeg (𝓞 ℚ) = 1 from e, (hT w v).1 hv]
      · simp

end GeneralLinearForms.NoTransfers
