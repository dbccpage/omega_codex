import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.RankinSelberg.Periods.Places
import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.RankinSelberg.Periods.AsaiEulerProduct
open NumberField MeasureTheory Filter Topology
open scoped Classical
noncomputable section
namespace ArtinSoluble.X.A12.Per
open ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.PW ArtinGalois.AutomorphicHeckeAnalysis.ConverseTheoremMasses ArtinGalois.AutomorphicHeckeAnalysis.MassIdentityPieces ArtinGalois.AutomorphicHeckeAnalysis.SpectralProjectionPieces ArtinGalois.AutomorphicHeckeAnalysis.MassGlobalUnfolding
open ArtinSoluble.X.A12.Norm (above)
variable {k : Fld} [NumberField k] [IsCMField k]

variable {k' L K : Fld} [NumberField K] [NumberField L] {hS : Setting k k' L K} {T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS} {gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants}
  {Tw : Tower2 k} {n : ℕ} {i : ArtinGalois.PW.Fam Tw} {τ : ArtinGalois.PW.Mem Tw i} {π : Form k} {Sg : Finset (places k).V}

namespace Asai
theorem germ {R : ℕ} {f g : ℂ → ℂ} (a : AnalyticOnNhd ℂ f {u | -1 / ((R : ℝ) ^ 2 + 1) < u.re})
    (b : AnalyticOnNhd ℂ g {u | -1 / ((R : ℝ) ^ 2 + 1) < u.re}) (h : ∀ u : ℂ, 1 / 2 < u.re → f u = g u) : f =ᶠ[𝓝 0] g := by
  have n : -1 / ((R : ℝ) ^ 2 + 1) < 0 := div_neg_of_neg_of_pos (by simp) (by positivity)
  have o (r : ℝ) : IsOpen {u : ℂ | r < u.re} := isOpen_lt continuous_const Complex.continuous_re
  exact eventually_of_mem ((o _).mem_nhds n) (a.eqOn_of_preconnected_of_eventuallyEq b (convex_halfSpace_re_gt _).isPreconnected (z₀ := 1)
    (n.trans one_pos) (eventually_of_mem ((o (1 / 2)).mem_nhds (by norm_num)) h))

theorem partialAsaiContinuation_eq {B : ArtinGalois.AW.Base} {Sg c π} {G : ℂ → ℂ} (a : AnalyticOnNhd ℂ G {u | -1 / ((B.rank π : ℝ) ^ 2 + 1) < u.re})
    (h : ∀ u : ℂ, 1 / 2 < u.re → G u = u * Apm c (ArtinGalois.AW.Places.sh (ArtinGalois.AW.Places.off Sg (B.dat π)) u)) : PartialAsaiContinuation B Sg c π 0 = G 0 := by
  unfold PartialAsaiContinuation; split_ifs with e
  exacts [(germ e.choose_spec.1 a fun u l => (e.choose_spec.2 u l).trans (h u l).symm).eq_of_nhds, (e ⟨G, a, h⟩).elim]

open ArtinGalois.AW.Places in
theorem pole {B : ArtinGalois.AW.Base} {W : ArtinGalois.AW.TowerWithFamilies B} {π G G'} {g : ℂ → ℂ} (a : IsAs W 1 π G) (b : IsAs W (-1) π G') (z : G' 0 = 0)
    (sd : ∀ p, W.dat π (bar p) = starRingEnd ℂ (W.dat π p)) (d : Differentiable ℂ g) (ne : g 1 ≠ 0)
    (h : ∀ z : ℂ, 0 < z.re → g (z + 1) = z * D (sh (W.dat π) z) (st (W.dat π))) : G 0 ≠ 0 := fun z' => by
  have n : -1 / ((B.rank π : ℝ) ^ 2 + 1) < 0 := div_neg_of_neg_of_pos (by simp) (by positivity)
  have d : Differentiable ℂ fun u => g (2 * u + 1) / 2 := by fun_prop
  have e := germ (f := fun u => u * (g (2 * u + 1) / 2)) (fun u _ => (differentiable_id.mul d).analyticAt u) (a.1.mul b.1) fun u l => by
    have p : 0 < (2 * u).re := by simp; linarith
    rw [a.2 u l, b.2 u l, h _ p, D, ← ArtinGaloisProofs.SpectralMassNewtonSums.pr_sh_half_sh_half _ sd _ (Complex.ne_zero_of_re_pos p), ← ArtinGaloisProofs.SpectralMassNewtonSums.asai_plus_mul_asai_minus,
      mul_div_cancel_left₀ _ two_ne_zero]; ring
  have := ((hasDerivAt_id (0 : ℂ)).mul (d 0).hasDerivAt).unique
    (((a.1 0 n).differentiableAt.hasDerivAt.mul (b.1 0 n).differentiableAt.hasDerivAt).congr_of_eventuallyEq e)
  simp [z, z', ne] at this

open ArtinGalois.AW.Places (pl deg nm sh off) in
theorem prod_off (g : GlobalChoices k) {N : ℕ} {α : RamanujanSelberg.Pl k → Fin N → ℂ} (one : ∀ w ∉ above Sg, ∀ j, ‖α w j‖ = 1) {a : (places k).P → ℂ}
    (h : ∀ p, pl p ∉ Sg → a p = (∑ i, α (wOf p) i ^ deg p) / (Real.sqrt (deg p * nm p) : ℂ)) :
    (∀ v ∉ below Sg, fac (fun w => AutomorphicRepresentationsGL.ms (α w)) 1 v ≠ 0) ∧ ∀ u : ℂ, 1 / 2 < u.re →
      HasProd (fun v => if v ∈ below Sg then 1 else asai α (2 * u + 1) v) (Apm (B := base T) 1 (sh (B := places k) (off Sg a) u)) := by
  let t (w) : Multiset ℂ := if w ∈ above Sg then 0 else AutomorphicRepresentationsGL.ms (α w)
  have o (w) : ∀ z ∈ t w, ‖z‖ = 1 := by by_cases m : w ∈ above Sg <;> simp [t, m, one w]
  have e (s v) : fac t s v = if v ∈ below Sg then 1 else fac (fun w => AutomorphicRepresentationsGL.ms (α w)) s v := by
    unfold fac; split_ifs with m
    · rw [_root_.CMBaseChange.AsaiHolomorphy.asaiEulerPolynomial_congr (t := t) (t' := fun _ => 0) fun w h => if_pos ((mem_below h).1 m)]
      simp [_root_.CMBaseChange.asaiEulerPolynomial, _root_.CMBaseChange.asP, AutomorphicTensorProduct.eulerPolynomial₂, AutomorphicTensorProduct.tens, Multiset.powersetCard_zero_right]
    · rw [_root_.CMBaseChange.AsaiHolomorphy.asaiEulerPolynomial_congr (t := t) fun w h => if_neg (mt (mem_below h).2 m)]
  refine ⟨fun v m => ?_, fun u l => ?_⟩
  · simpa [e, m] using (fac_inv (split_or_inert₂ g) o (s := 1 / 2) (by simp) v).trans_ne (Complex.exp_ne_zero _)
  have := hasProd_fac (split_or_inert₂ g) o (N := N) (a := off Sg a) (fun w => by unfold t; split_ifs <;> simp) (fun p => by
    simp only [t, off, not_iff_not.1 (Norm.Res.notMem_iff (Sg := Sg) p)]
    split_ifs with m
    · simp [ArtinGalois.Pair.ps]
    · rw [h p m, ArtinGalois.Pair.ps, Multiset.map_map]; rfl) l
  unfold Apm
  simp only [Units.val_one, Int.cast_one, one_mul]
  refine this.congr_fun fun v => ?_
  rw [e, show 2 * (u + 1 / 2) = 2 * u + 1 by ring]
  split_ifs; exacts [inv_one.symm, rfl]

open ArtinGalois.AW.Places (pl deg nm) in
theorem exists_pole (H : Hyps) (hk : BaseField k) (hn : 1 ≤ n) (hN : Tw.N = 2 * n + 1) (M : Match T gc Tw n i τ π) :
    ∃ α : RamanujanSelberg.Pl k → Fin (2 * n + 1) → ℂ,
      (∀ w ∉ above (PlacesOfRealSubfield Tw), (∀ j, ‖α w j‖ = 1) ∧ ∃ h : w ∉ Tw.S, τ.1 ⟨w, h⟩ = Finset.univ.val.map (α w)) ∧
      (∀ p : (places k).P, pl p ∉ PlacesOfRealSubfield Tw → (base T).dat π p = (∑ i, α (wOf p) i ^ deg p) / (Real.sqrt (deg p * nm p) : ℂ)) ∧
      ∃ G, IsAs (W0 T Tw n gc) 1 π G ∧ G 0 ≠ 0 := by
  obtain ⟨pos, -, -, -, -, -, -, -, shape, -, -, I, h1, h2, h3, h4, h5, h6, as⟩ := H
  have fl : τ.1 ∈ Tw.Floor i.1 := let ⟨_, _, e⟩ := i.2.2; (e.le τ.2.1).1
  obtain ⟨f, hf⟩ := id fl
  have out {w} (m : w ∉ above (PlacesOfRealSubfield Tw)) := Norm.Res.notMem_S (Tw := Tw) subset_rfl m
  have sat {w} (m : w ∉ above (PlacesOfRealSubfield Tw)) : satAt Tw τ.1 w = τ.1 ⟨w, out m⟩ := dif_pos _
  obtain ⟨α, one, eq, g, d, ne, hg⟩ := Norm.Res.pole (above (PlacesOfRealSubfield Tw)) I f (hf.1.1.trans hN) (t := satAt Tw τ.1) fun w m =>
    ⟨by rw [sat m]; exact hf.2.2.1 ⟨w, out m⟩, (shape k Tw n _ hk hN _ fl w (out m)).1⟩
  have dat (p : (places k).P) (m : pl p ∉ PlacesOfRealSubfield Tw) : (base T).dat π p = (∑ i, α (wOf p) i ^ deg p) / (Real.sqrt (deg p * nm p) : ℂ) := by
    have m' := (Norm.Res.notMem_iff p).2 m
    refine (if_neg m).symm.trans ((M.2 p m).trans (congrArg (· / _)
      ((ArtinGaloisProofs.g1true.trace_eq_satake_power_sum shape hk T Tw n gc ⟨fun _ _ _ => 0, fun _ _ => 0⟩ hN i τ p (out m')).trans ?_)))
    rw [eq _ m', Multiset.map_map]; rfl
  have is (c) : IsAs (W0 T Tw n gc) c π (AsC (W0 T Tw n gc) c π) := by
    have e := (as k k' L K hS T gc hk Tw n c π).1
    unfold AsC; rw [dif_pos e]; exact e.choose_spec
  obtain ⟨_, -, z, -⟩ := pos shape I h1 h2 h3 h4 h5 h6 as k k' L K hS T gc hk n Tw hn hN i τ π M
  exact ⟨α, fun w m => ⟨one w m, out m, (sat m).symm.trans (eq w m)⟩, dat, _, is 1,
    pole (is 1) (is (-1)) z (ArtinGaloisProofs.SpectralMassNewtonSums.dat_bar T gc Tw n i τ π M) d ne fun z h =>
      (hg _ (by simpa)).trans (congrArg₂ _ (add_sub_cancel_right z 1) (Norm.Res.D_eq (a := (base T).dat π) dat z).symm)⟩

theorem remove {X : Type} {S S' : Finset X} (sub : S ⊆ S') {f : X → ℂ} {a b} (ne : a ≠ 0) (h : HasProd (fun v => if v ∈ S then 1 else (f v)⁻¹) a)
    (h' : HasProd (fun v => if v ∈ S' then 1 else (f v)⁻¹) b) : a * ∏ v ∈ S' \ S, f v = b := by
  have := h.unique ((h'.mul (hasProd_prod_of_ne_finset_one (s := S' \ S) (f := fun v => if v ∈ S' \ S then (f v)⁻¹ else 1)
    fun _ m => if_neg m)).congr_fun fun v => by have := @sub v; by_cases v ∈ S <;> by_cases v ∈ S' <;> simp_all)
  rw [Finset.prod_ite_of_true fun _ => id, Finset.prod_inv_distrib] at this
  rw [this] at ne ⊢
  exact inv_mul_cancel_right₀ (mt inv_eq_zero.2 (right_ne_zero_of_mul ne)) _
end Asai

theorem exists_asai (H : Hyps) (hk : BaseField k) (g : GlobalChoices k) (hn : 1 ≤ n) (hN : Tw.N = 2 * n + 1) (sub : (W0 T Tw n gc).S ⊆ Sg)
    (M : Match T gc Tw n i τ π) : ∃ (α : RamanujanSelberg.Pl k → Fin (2 * n + 1) → ℂ) (Λ : ℂ → ℂ),
      (∀ w ∉ above Sg, (∀ j, ‖α w j‖ = 1) ∧ ∃ h : w ∉ Tw.S, τ.1 ⟨w, h⟩ = Finset.univ.val.map (α w)) ∧
      AnalyticOnNhd ℂ Λ {s | 1 ≤ s.re} ∧ Λ 1 = 2 * PartialAsaiContinuation (base T) Sg 1 π 0 ∧ Λ 1 ≠ 0 ∧
      ∀ s : ℂ, 2 < s.re → HasProd (fun v : {v // v ∉ below Sg} => asai α s v.1) (Λ s / (s - 1)) := by
  obtain ⟨α, one, dat, G, ⟨an, hG⟩, ne⟩ := Asai.exists_pole H hk hn hN M
  change PlacesOfRealSubfield Tw ⊆ Sg at sub
  have one' (w) (m : w ∉ above Sg) := one w (Norm.notMem_above.2 fun v h => Norm.notMem_above.1 m v (sub h))
  obtain ⟨nz, p⟩ := Asai.prod_off (T := T) (a := (base T).dat π) g (fun w m => (one w m).1) dat
  obtain ⟨-, p'⟩ := Asai.prod_off (T := T) (a := (base T).dat π) g (fun w m => (one' w m).1) fun p m => dat p (mt (@sub _) m)
  let E (u : ℂ) := ∏ v ∈ below Sg \ below (PlacesOfRealSubfield Tw), Asai.fac (fun w => AutomorphicRepresentationsGL.ms (α w)) (2 * u + 1) v
  have d : Differentiable ℂ E := .fun_finset_prod fun v _ => (Polynomial.differentiable _).comp
    (Differentiable.const_cpow (by fun_prop) (.inl (Complex.ofReal_ne_zero.2 (SymplecticTransfer.residueCard_pos₃ v).ne')))
  have E0 : E 0 ≠ 0 := Finset.prod_ne_zero_iff.2 fun v m => by rw [mul_zero, zero_add]; exact nz v (Finset.mem_sdiff.1 m).2
  have e (u : ℂ) (l : 1 / 2 < u.re) : G u * E u = u * _ := (congrArg (· * E u) (hG u l)).trans <| (mul_assoc _ _ _).trans <| congrArg (u * ·) <|
    Asai.remove (S := below (PlacesOfRealSubfield Tw)) (S' := below Sg) (Finset.image_subset_image sub) (Complex.exp_ne_zero _) (p u l) (p' u l)
  clear_value E
  have an := an.mul fun u _ => d.analyticAt u
  refine ⟨α, fun s => 2 * (G ((s - 1) / 2) * E ((s - 1) / 2)), one', fun s (h : 1 ≤ s.re) => analyticAt_const.mul
    (AnalyticAt.comp (f := fun s : ℂ => (s - 1) / 2) (an _ ?_) (by fun_prop)), ?_, by simp [ne, E0], fun s h => ?_⟩
  · exact (div_neg_of_neg_of_pos neg_one_lt_zero (by positivity)).trans_le (show 0 ≤ ((s - 1) / 2).re by simp; linarith)
  · simp only [sub_self, zero_div]; exact congrArg _ (Asai.partialAsaiContinuation_eq (B := base T) (Sg := Sg) (c := 1) an e).symm
  obtain ⟨u, rfl⟩ : ∃ u, s = 2 * u + 1 := ⟨(s - 1) / 2, by ring⟩
  have l : 1 / 2 < u.re := by simp at h; linarith
  simp only [add_sub_cancel_right, mul_div_cancel_left₀ u two_ne_zero]
  rw [e u l, ← mul_assoc, mul_div_cancel_left₀ _ (mul_ne_zero two_ne_zero (Complex.ne_zero_of_re_pos (by linarith)))]
  exact (hasProd_subtype_iff_mulIndicator (s := {v | v ∉ below Sg}) (f := asai α (2 * u + 1))).2
    ((p' u l).congr_fun fun v => by simp [Set.mulIndicator])

end ArtinSoluble.X.A12.Per
