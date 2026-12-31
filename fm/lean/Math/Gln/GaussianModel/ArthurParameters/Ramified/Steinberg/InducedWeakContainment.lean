import Gln.GaussianModel.ArthurParameters.Ramified.Steinberg.JacquetConstantTerm
import Gln.GaussianModel.ArthurParameters.Ramified.Steinberg.UnitaryAction
import Gln.GaussianModel.ArthurParameters.BaseChange.Cusp.ApproximateEigenvectors
import Gln.GaussianModel.ArthurParameters.Spectrum.Induction.Main

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ArthurParameters.Change.KatoIdentity.Sign
open Cusp (par rad weyl)
open _root_.ArthurParameters.Spectrum.Induce hiding act dot sum
open scoped ENNReal
open NumberField Matrix MeasureTheory Filter Topology Chevalley Cartan
open GaussianFoundations.Ideles (Place)
open scoped AdeleRing InnerProductSpace
variable {ι ι' n E H : Type} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι'] [Fintype n] [DecidableEq n] {C : Cartan ι} {C' : Cartan ι'} (G : Chevalley C n)
  (σ : C'.Embedding C) [Field E] [NumberField E] (v : Place E) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {χ : ι → ℂˣ}

local notation "K" => IsDedekindDomain.HeightOneSpectrum.adicCompletion E v
local notation "𝓛" => setting G v
local notation "𝓜" => setting (Chevalley.levi G σ) v
local notation "𝓘" => Setting.I (setting G v)
local notation "𝓙" => Setting.I (setting (Chevalley.levi G σ) v)
local notation "𝐭" => step G (full v)
local notation "𝓡" => localRep G v
local notation "𝓢" => localRep (Chevalley.levi G σ) v

def functional (A : Hecke 𝓛) (F : G.points K → ℂ) : ℂ := app 𝓛 A (F ·.out) (1 : G.points K)

theorem functional_heckeT (x F) : functional G v (elementT 𝓛 x) F = mean 𝓘 (x : _ ⧸ 𝓘) (F ·.out) := by simp only [functional, app_heckeT, heckeOperator_apply₂ le_rfl, one_smul]

theorem conv_functional (A) {F} (h : RightInv 𝓘 F) (x) : Spectrum.Induce.conv (functional G v A) F x = app 𝓛 A (F ·.out) x := by
  refine .trans (congrArg (app 𝓛 A · _) (funext fun p => ?_)) ((app_smul 𝓛 A _ x _).trans (congrArg _ (congrArg QuotientGroup.mk (mul_one x))))
  simpa using h (x • p).out _ (QuotientGroup.eq.1 ((x • p).out_eq'.trans (MulAction.Quotient.mk_smul_out _ x p).symm))

theorem isHecke_functional (A) : IsHecke 𝓘 (functional G v A) := by
  refine ⟨hecke_induction A (fun x => ?_) (fun _ _ p q => ?_) fun c _ p => ?_, fun h k m => (conv_functional G v A h k).trans (congrArg _ (QuotientGroup.eq.2 (by simpa)))⟩
  · convert ((IsFinite.sum (orb 𝓘 (x : _ ⧸ 𝓘))).comp («K» := fun F p => F p.out) fun _ => .eval _).mul ((orb 𝓘 (x : _ ⧸ 𝓘)).card : ℂ)⁻¹
    rw [functional_heckeT, mean_apply]; rfl
  · convert p.sub (q.mul (-1)); simp [functional]
  · convert p.mul c; simp [functional]

theorem coe_localRep {f : Lp ℂ 2 (G.measure E)} {φ} (e : f =ᵐ[G.measure E] φ) (x) : 𝓡 x f =ᵐ[G.measure E] fun ω => φ (G.place v x⁻¹ • ω) := by
  rw [map_inv]; exact (coe_regular (G.place v x) f).trans ((measurePreserving_smul (G.place v x)⁻¹ (G.measure E)).quasiMeasurePreserving.ae_eq_comp e)

theorem coe_oper (A) {f φ} (m : f ∈ fixed 𝓡 𝓘) (e : f =ᵐ[G.measure E] φ) : oper 𝓛 𝓡 A f =ᵐ[G.measure E] Spectrum.Induce.act (G.place v) (functional G v A) φ := by
  refine hecke_induction A (fun x => ?_) (fun _ _ p q => ?_) fun c _ p => ?_
  · rw [oper_heckeT, coset_apply, proj_eq_self.2 m, proj_eq_avg m, avg_apply, mean_apply]
    unfold Spectrum.Induce.act
    simp only [functional_heckeT, mean_apply]
    refine (Lp.coeFn_smul ..).trans (EventuallyEq.const_smul (f := ⇑(∑ p ∈ orb 𝓘 (x : _ ⧸ 𝓘), 𝓡 p.out f))
      (g := fun ω => ∑ p ∈ orb 𝓘 (x : _ ⧸ 𝓘), φ (G.place v p.out⁻¹ • ω)) ?_ ((orb 𝓘 (x : _ ⧸ 𝓘)).card : ℂ)⁻¹)
    induction orb 𝓘 (x : _ ⧸ 𝓘) using Finset.cons_induction with
    | empty => exact Lp.coeFn_zero ..
    | cons p s _ ih => simp only [Finset.sum_cons]; exact (Lp.coeFn_add ..).trans ((coe_localRep G v e p.out).add ih)
  · rw [map_add]; exact (Lp.coeFn_add ..).trans ((p.add q).trans (.of_forall (by simp [Spectrum.Induce.act, functional])))
  · rw [map_smul]; exact (Lp.coeFn_smul ..).trans ((p.const_smul c).trans (.of_forall (by simp [Spectrum.Induce.act, functional])))

set_option maxHeartbeats 800000 in
theorem norm_le_of_res (a b : ℕ) {A B} (h : ∀ F, Flat G σ v F → (∀ x : G.points K, F (𝐭 ((b : ℤ) • face σ) • ↑x) ≠ 0 → ∃ ρ ∈ horo K G σ, ∃ j ∈ 𝓘, x = ρ * j) →
    app 𝓛 A F (𝐭 ((a : ℤ) • face σ)) = app 𝓜 B (res G σ v (F <| 𝐭 ((b : ℤ) • face σ) • ·)) (1 : (G.levi σ).points K)) :
    ‖(v.asIdeal.absNorm : ℂ) ^ ∑ i, ((a - b : ℤ) • face σ) i‖ * ‖oper 𝓜 𝓢 B‖ ≤ ‖oper 𝓛 𝓡 A‖ := by
  obtain ⟨𝒩, mono, weak, orbit⟩ := (isFactor G σ v).exists_norm (J := 𝓘) (τ := ((G.levi σ).place v).comp (toLevi K G σ)) isClosed_horo (isSplit E G σ)
    (fun ρ => Subtype.ext (Units.ext (block_place G σ v ρ).symm)) (mem_of_away G σ v) (isCompact_iwahori G (full v)) (𝓛).isOpen (G.measure E) ((G.levi σ).measure E)
  have inside (k : ℕ) (ρ) (p : ρ ∈ horo K G σ) (m : (𝐭 ((k : ℤ) • face σ))⁻¹ * ρ * 𝐭 ((k : ℤ) • face σ) ∈ 𝓘) : ρ ∈ 𝓘 := by
    obtain ⟨ρ, rfl⟩ : ∃ y : horo K G σ, 𝐭 ((k : ℤ) • face σ) * y * (𝐭 ((k : ℤ) • face σ))⁻¹ = ρ :=
      ⟨⟨_, Cusp.conj_mem_horo (inv_mem (Cusp.step_mem G _ (full v) ((k : ℤ) • face σ))) p⟩, by simp [mul_assoc]⟩
    replace m : ρ.1 ∈ 𝓘 := by simpa [mul_assoc] using m
    obtain ⟨u, hu, e, -⟩ := exists_mul_transl G σ v (z := 0) (by simp) ρ
    have l := ofLevi_mem_I G σ v ((toLevi_mem_I G σ v ((𝓛).le m)).2 m)
    rw [e, mul_mem_cancel_right l] at m
    rw [e, mul_assoc, mul_assoc, ← (commute_face G σ v k _).inv_left.eq, ← mul_assoc, ← mul_assoc]
    exact mul_mem (radical_le G (full v) (step_conj _ (dominant_face σ k) ((U_inf_hyper G v).le ⟨hu, (G.mem_integral_hyper v).1 ((𝓛).le m)⟩)).2) l
  choose N N0 card count using fun k : ℕ => show ∃ N : ℕ, N ≠ 0 ∧ (N : ℂ) = ((v.asIdeal.absNorm : ℂ) ^ ∑ i, ((k : ℤ) • face σ) i) ^ 2 ∧
      ((fun j => (↑(j * 𝐭 ((k : ℤ) • face σ)) : _ ⧸ 𝓘)) '' (horo K G σ ⊓ 𝓘 : Subgroup _)).ncard = N from
    ⟨(orb 𝓘 (𝐭 ((k : ℤ) • face σ) : _ ⧸ 𝓘)).card, Nat.cast_ne_zero.1 card_orb_ne,
      (card_orb G (full v) (dominant_face σ k)).trans (by simp [full]), .trans (congrArg _ (Set.ext fun y => .trans
      ⟨fun ⟨j, m, e⟩ => ⟨j, m.2, e⟩, fun ⟨j, m, e⟩ => let ⟨u, m, f⟩ := exists_unip_step (dominant_face σ k) m; ⟨u, ⟨mem_horo_of_U m.1, radical_le G (full v) m.2⟩, f.symm.trans e⟩⟩
      (mem_orb (L := 𝓘) (p := (𝐭 ((k : ℤ) • face σ) : _ ⧸ 𝓘))).symm)) (Set.ncard_coe_finset _)⟩
  have Z : IsCentral 𝓘 (horo K G σ) 𝓙 1 1 (toLevi K G σ) ((G.levi σ).place v) ((G.levi σ).measure E) (fun F => ∫⁻ η, ‖F (𝐭 ((b : ℤ) • face σ)) η‖ₑ ^ 2 ∂(G.levi σ).measure E)
      (𝐭 ((b : ℤ) • face σ)) := ⟨fun ρ m => (toLevi_mem_I G σ v ((𝓛).le (inside b ρ ρ.2 m))).2 (inside b ρ ρ.2 m),
    fun k m => ⟨_, toLevi_ofLevi k, by rw [(commute_face G σ v b k).inv_mul_cancel]; exact ofLevi_mem_I G σ v m⟩, by simp, one_ne_zero, by simp⟩
  obtain ⟨e, fin, supp, -, ext⟩ := Z.exists_extension (fun _ _ _ => rfl) fun _ _ _ => rfl
  refine le_of_forall_gt_imp_ge_of_dense fun c lt => ?_
  lift c to NNReal using (norm_nonneg _).trans lt.le
  have pos (k : ℤ) : 0 < ‖(v.asIdeal.absNorm : ℂ) ^ k‖ := norm_pos_iff.2 (zpow_ne_zero _ (𝓛).q_ne)
  refine (le_div_iff₀' (pos _)).1 (ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun f => ?_)
  grw [← oper_proj, ← norm_proj_le 𝓢 𝓙 f]
  have fix := proj_mem 𝓢 𝓙 f
  generalize proj 𝓢 𝓙 f = f at fix
  obtain ⟨φ, meas, ae, inv⟩ : ∃ φ, Measurable φ ∧ f =ᵐ[(G.levi σ).measure E] φ ∧ ∀ k ∈ 𝓙, ∀ ω, φ ((G.levi σ).place v k • ω) = φ ω := by
    borelize ↥((G.levi σ).points K)
    exact exists_invariant _ 𝓙 (isCompact_iwahori _ (full v)) (((G.levi σ).continuous_place v).snd'.inv.smul continuous_fst).measurable fix
  choose right base left using fun η => ext _ (Fixed.rightInv ⟨meas, inv⟩ η)
  have ind : IsInduced 𝓘 (horo K G σ) (((G.levi σ).place v).comp (toLevi K G σ)) fun x η => e (fun y => φ ((G.levi σ).place v y⁻¹ • η)) x :=
    ⟨fun x => (fin x).measurable fun _ => meas.comp (measurable_const_smul _), right, fun ρ x η => (left ..).trans (by simp [mul_smul])⟩
  have key := (mono (fun x η => Spectrum.Induce.cut 𝓘 (horo K G σ) (cell _ _ (𝐭 ((a : ℤ) • face σ))) (Spectrum.Induce.conv (functional G v A) (e fun y => φ ((G.levi σ).place v y⁻¹ • η))) x) _
    fun x η => by rw [Spectrum.Induce.cut]; split_ifs; exacts [le_rfl, by simp]).trans (weak _ c (isHecke_functional G v A).1 (fun ψ p => ?_) _ ind)
  swap
  · rw [lintegral_sq_le p.1 (p.act (isHecke_functional G v A)).1]
    obtain top | fin := eq_top_or_lt_top (eLpNorm ψ 2 (G.measure E))
    · simp [top, (NNReal.coe_pos.1 ((norm_nonneg _).trans_lt lt)).ne']
    have m : MemLp ψ 2 (G.measure E) := fin
    rw [← eLpNorm_congr_ae (coe_oper G v A (f := m.toLp) (fun k h => Lp.ext ((coe_localRep G v m.coeFn_toLp k).trans
      (.trans (.of_forall (p.2 _ (inv_mem h))) m.coeFn_toLp.symm))) m.coeFn_toLp), ← Lp.enorm_def, ← Lp.enorm_toLp m]
    exact ENNReal.coe_le_coe.2 (show ‖_‖₊ ≤ c * ‖_‖₊ from (oper 𝓛 𝓡 A).le_of_opNorm_le lt.le m.toLp)
  rw [orbit _ _ (N0 a) (count a) (inside a) _ ((ind.map (isHecke_functional G v A).isKernel).map (isKernel_cut _)) fun _ _ ne => ite_eq_right ne,
    orbit _ _ (N0 b) (count b) (inside b) _ ind fun _ _ => supp _ _] at key
  have val (η) : Spectrum.Induce.conv (functional G v A) (e fun y => φ ((G.levi σ).place v y⁻¹ • η)) (𝐭 ((a : ℤ) • face σ)) =
      Spectrum.Induce.act ((G.levi σ).place v) (functional _ v B) φ η := by
    have out (x : G.points K) := let ⟨k, f⟩ := QuotientGroup.mk_out_eq_mul 𝓘 x
      show e _ (x : _ ⧸ 𝓘).out = e (fun y => φ ((G.levi σ).place v y⁻¹ • η)) x from (congrArg _ f).trans (right η x k k.2)
    rw [conv_functional G v A (right η), h _ (fun u m => QuotientGroup.forall_mk.2 fun x => ?_) fun x ne => ?_]
    · refine congrArg (app 𝓜 B · _) (funext fun y => (out _).trans ?_)
      simp only [smul_eq_mul, (commute_face G σ v b _).eq, left]
      exact (ext _ ((Fixed.rightInv ⟨meas, inv⟩ η).left _)).2.1.trans (by rw [mul_one, toLevi_ofLevi])
    · exact (out _).trans ((left η ⟨u, Cusp.rad_le_horo G σ m⟩ x).trans (by simp only [Cusp.toLevi_eq_one (ρ := ⟨u, _⟩) |>.2 m, one_mul, out]))
    obtain ⟨ρ, p, j, q, f⟩ := DoubleCoset.eq.1 (not_not.1 (mt (supp _ _) ((out _).symm.trans_ne ne))).symm
    exact ⟨_, Cusp.conj_mem_horo (inv_mem (Cusp.step_mem G _ (full v) ((b : ℤ) • face σ))) p, j, q, (eq_inv_mul_of_mul_eq f).trans (by simp only [mul_assoc, inv_inv])⟩
  simp only [Spectrum.Induce.cut, ↓reduceIte, val, base, inv_one, map_one, one_smul, Cusp.lintegral_norm_sq ae, Cusp.lintegral_norm_sq (coe_oper _ v B fix ae)] at key
  replace key : ‖(N a : ℂ)‖ * ‖oper 𝓜 𝓢 B f‖ ^ 2 ≤ c ^ 2 * (‖(N b : ℂ)‖ * ‖f‖ ^ 2) := by simpa using ENNReal.toReal_mono (by finiteness) key
  simp only [card, norm_pow, ← mul_pow] at key
  simp only [sub_smul, Pi.sub_apply, Finset.sum_sub_distrib, zpow_sub₀ (a := (v.asIdeal.absNorm : ℂ)) (𝓛).q_ne, norm_div]
  rw [div_div_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀' (pos _), mul_assoc]
  exact le_of_sq_le_sq key (by positivity)

end ArthurParameters.Change.KatoIdentity.Sign
