import Gln.Functoriality.SmallRank.PadicHodgeTheory.FontaineLaffailleRankTwo.LocalData
import Gln.Functoriality.SmallRank.PadicHodgeTheory.FontaineLaffailleRankTwo.AutomorphicDatum
import Gln.Functoriality.SmallRank.GaloisRepresentations.Patching.Main

section core
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing PolarisedDeformation PolarisedDeformation.th3
set_option linter.unusedSectionVars false

namespace TotallyRealModularity.FontaineLaffaille.c
variable {l : ℕ} [Fact l.Prime]
theorem forall_exists_unramifiedLocalData (hFL : FontaineLaffailleIrreducibleUnramified) {K : Fld} (fK : FiniteDimensional ℚ K) {Y : TameTypeData l 2} {ρb : Rep 2 (kl l)}
    (hY : Y.Ok K ∅ ρb) (hLru : Lru l K) {T : Finset (Ideal Zb)} (hT : GreenbergWilesCohomology.Reps (kp K) T) (hYT : Y.T ⊆ T)
    (hTm : ∀ P ∈ T, P.IsMaximal ∧ (P ∈ Y.U K ∨ (l : Zb) ∈ P)) (h1 : ∀ P ∈ Y.T, ∀ j, Y.n P j = 1)
    {E : Cf l} (fE : FiniteDimensional ℚ_[l] E) (ov : Over E (Gal K) ρb)
    (lar : ∀ P ∈ T, (l : Zb) ∈ P → Large E K P) (hc : ∀ P ∈ Y.T, ∀ j, Y.c P j ∈ E) (P : T) :
    ∃ (Rv : CompleteNoetherianLocalAlgebra E) (ρv : Rep 2 Rv.R) (Jf Jt Ix It : Ideal Rv.R) (e : ℕ),
      UnramifiedLocalData K Y P.1 ρb Rv ρv Jf Jt Ix It e := by
  obtain ⟨P, hP⟩ := P
  have hle : loc K P ≤ Gal K := inf_le_right
  have ovP : Over E (loc K P) ρb := ⟨ov.1.mono hle, let ⟨N, f, s⟩ := ov.2.1;
    ⟨N, f, fun g hg => s g (hle hg)⟩, fun g hg => ov.2.2 g (hle hg)⟩
  have hM := (hTm P hP).1
  have hl11 := hLru.1
  by_cases hYP : P ∈ Y.T
  · obtain ⟨Rv, ρv, Jf, Jt, Ix, It, h⟩ := exists_unramifiedLocalData_two_sq RankTwoModularityLifting.iA2 _root_.TameTaylorWilesSystems.L.tameGal _root_.TameTaylorWilesSystems.L.tDim _root_.TameTaylorWilesSystems.L.chi fE fK
      hY hM (fun h => hY.dv.ne P (T_U hYP) h) hYP (by omega) ovP
      (fun j => ⟨Y.c P j, LocalLiftingRing.mem_coefficientRing_iff.2 ⟨hc P hYP j, by
        have e1 := (hY.root P hYP j).2
        calc ‖Y.c P j‖ = ‖(Y.c P j - 1) + 1‖ := by rw [sub_add_cancel]
          _ ≤ max ‖Y.c P j - 1‖ ‖(1 : Ql l)‖ := IsUltrametricDist.norm_add_le_max _ _
          _ ≤ 1 := max_le e1.le (by rw [norm_one])⟩⟩) (fun j => rfl) (h1 P hYP)
    exact ⟨Rv, ρv, Jf, Jt, Ix, It, _, h⟩
  · have hl : (l : Zb) ∈ P := by
      rcases (hTm P hP).2 with h | h
      · exfalso
        have : ¬ GreenbergWilesCohomology.Out (kp K) Y.T P := h
        simp only [GreenbergWilesCohomology.Out, not_forall, not_not] at this
        obtain ⟨P', hP', hs⟩ := this
        exact hYP (hT.2 P' (hYT hP') P hP hs ▸ hP')
      · exact h
    exact exists_unramifiedLocalData_over_residual_prime hFL PerfectRingCohomology.boxCrystallineQuotientExists_holds PerfectRingCohomology.dimLe PerfectRingCohomology.dimEq hl11 fE fK hY hM hl hYP (hLru.2.1 P hM hl) (lar P hP hl) ovP

theorem coreC {E : Cf l} (fd : FiniteDimensional ℚ_[l] E) (hCI : C.CopIrr) (hCF : C.CopFlat) {K : Fld}
    {Y : TameTypeData l 2} {ρb : Rep 2 (kl l)} {T : Finset (Ideal Zb)} {Rv : T → CompleteNoetherianLocalAlgebra E}
    {ρv : ∀ P, Rep 2 (Rv P).R} {Jf Jt Ix It : ∀ P, Ideal (Rv P).R} {e : T → ℕ}
    (hLU : ∀ P : T, UnramifiedLocalData K Y P.1 ρb (Rv P) (ρv P) (Jf P) (Jt P) (Ix P) (It P) (e P))
    {g h d : ℕ} {R : CompleteNoetherianLocalAlgebra E} {f : ∀ P, (Rv P).R →ₐ[OE E] R.R} {x : Fin g → R.R}
    {φ : PS E h →ₐ[OE E] R.R} {ψ : Bool → R.R →+* Matrix (Fin d) (Fin d) (PS E h)}
    (hcop : IsCop Rv g R f x) (hh : g + ∑ P, e P ≤ h) (hM : ∀ b, Mod R h d φ (ψ b))
    (hJf : loI f Jf ≤ RingHom.ker (ψ false)) (hJt : loI f Jt ≤ RingHom.ker (ψ true))
    (hcong : ∀ r i j, ψ true r i j - ψ false r i j ∈ maximalIdealExtension E (PS E h))
    (hne : ∀ P, (V (Rv P) (It P)).Nonempty)
    {A : CompleteNoetherianLocalAlgebra E} (z : R.R →ₐ[OE E] A.R) (hzφ : ∀ i, z (φ (MvPowerSeries.X i)) = 0)
    (hnil : ∀ P : T, ∀ i ∈ van (Rv P) (V (Rv P) (It P)), IsNilpotent (z (f P i))) (r : R.R) :
    IsIntegral (OE E) (z r) := by
  have c2 := (C.suppL2 hCI hCF l E T Rv g R f x h d φ (ψ false) Jf Ix e fd hcop (hM false) hh hJf
    (fun P => (hLU P).ld.boxF) fun P => ⟨(hLU P).ld.kdF, (hLU P).ld.tf,
      (hLU P).ld.geometricallyIrreducible₂ ((hLU P).neT (hne P))⟩).2 (ψ true) Jt It (hM true) hJt
    (fun P => (hLU P).ld.boxT) (fun P => (hLU P).ld.kdT) hcong
  set I : ∀ P : T, Ideal (Rv P).R := fun P => van (Rv P) (V (Rv P) (It P)) with hI
  have hV : ∀ P, V (Rv P) (I P) = V (Rv P) (It P) := fun P => V_van _
  have hTf : QuotientEllTorsionFree R (loI f I) := hCF l E T Rv g R f x I fd hcop fun P => quotientEllTorsionFree_van _
  have c3 : RingHom.ker (ψ true) ≤ (loI f I).radical := by
    rw [← Ideal.sInf_minimalPrimes]
    refine le_sInf fun p hp => ?_
    have hlp : (l : R.R) ∉ p := fun hl' => by
      obtain ⟨y, hy, hy'⟩ := Ideal.exists_mul_mem_of_mem_minimalPrimes hp hl'
      exact hy (hTf y hy')
    refine (ca1.le_van le_rfl).trans (ca1.van_le fd hp.1.1 hlp fun y hy => c2 y fun P => ?_)
    have : y.comp (f P) ∈ V (Rv P) (I P) := ca1.mem_V.1 (hp.1.2.trans hy) P
    rw [hV] at this
    exact (hLU P).iaT _ this
  set Q := (nilradical A.R).comap (z : R.R →+* A.R)
  have hQr : Q.IsRadical := (Ideal.radical_isRadical ⊥).comap _
  have hQ : loI f I ≤ Q := ca1.loI_le_iff_le_comap.2 fun P i hi => (mem_nilradical.2 (hnil P i hi) :)
  have h1 : RingHom.ker (ψ true) ≤ Q.radical := c3.trans (Ideal.radical_mono hQ)
  have hsp : Ideal.span (Set.range fun i => φ (MvPowerSeries.X i)) ≤ Q :=
    Ideal.span_le.2 (Set.range_subset_iff.2 fun i => by
      change z _ ∈ nilradical A.R
      rw [hzφ]; exact zero_mem _)
  have hfin := (C.supp l E R h d φ (ψ true) fd (hM true)).2.2.2 Q h1
  obtain ⟨p, hp, hp0⟩ := Algebra.IsIntegral.isIntegral (R := OE E)
    (Ideal.Quotient.mk (Q ⊔ Ideal.span (Set.range fun i => φ (MvPowerSeries.X i))) r)
  have h2 : Polynomial.aeval r p ∈ Q := by
    have : Ideal.Quotient.mk (Q ⊔ Ideal.span (Set.range fun i => φ (MvPowerSeries.X i)))
        (Polynomial.aeval r p) = 0 := by
      have e := Polynomial.aeval_algHom_apply
        (Ideal.Quotient.mkₐ (OE E) (Q ⊔ Ideal.span (Set.range fun i => φ (MvPowerSeries.X i)))) r p
      rw [Ideal.Quotient.mkₐ_eq_mk] at e
      rw [← e]; exact hp0
    exact sup_le le_rfl hsp (Ideal.Quotient.eq_zero_iff_mem.1 this)
  obtain ⟨k, hk⟩ := mem_nilradical.1 (show z (Polynomial.aeval r p) ∈ nilradical A.R from h2)
  refine ⟨p ^ k, hp.pow k, ?_⟩
  rw [← Polynomial.aeval_def, map_pow, Polynomial.aeval_algHom_apply]
  exact hk

theorem unramified_lifting_of_fontaineLaffailleIrreducible (hFL : FontaineLaffailleIrreducibleUnramified) : PatchingIharaAvoidanceFiniteness := by
  intro l _ K Y ρb T E d M₀ hLru hY h1 hYT hTm hRes hAdq lar hc hSys
  have fK : FiniteDimensional ℚ K := hRes.cm.fd
  have hMx := hRes.reps.1
  have fE := hRes.fd
  choose Rv ρv Jf Jt Ix It e hLU using forall_exists_unramifiedLocalData hFL fK hY hLru hRes.reps hYT
    (fun P hP => ⟨hMx P hP, hTm P hP⟩) h1 hRes.fd hRes.ovr lar hc
  obtain ⟨g, h, R, f, x, φ, ψ, hcop, hgh, hMod, hcong, hpt, hfin⟩ :=
    RankTwoModularityLifting.LI.patchMain l 2 E (_root_.PolarisedDeformation.kp K) K T ρb Bool (Y.S K) d M₀ Rv ρv
      (fun b P => if b then Jt P else Jf P) hRes hAdq hSys (fun P => (hLU P).ld.univ) fun b P => by
        cases b
        · simpa using (hLU P).ld.cutF
        · simpa using (hLU P).ld.cutT
  have hh : g + ∑ P, e P ≤ h := le_trans (Nat.add_le_add_left (sum_e fK hRes.reps
    (fun P hP hl => hLru.2.2 P (hMx P hP) hl) e fun P => (hLU P).ld.upper_bound₂) g) hgh
  have hJf : loI f Jf ≤ RingHom.ker (ψ false) := by simpa using (hMod false).2
  have hJt : loI f Jt ≤ RingHom.ker (ψ true) := by simpa using (hMod true).2
  refine ⟨fun σ hG hS => ?_, fun A r hGL hLim gg hgg i => ?_⟩
  · obtain ⟨y, hy1, hy2⟩ := hpt σ hG
    exact (hy2 true).1 (RankTwoModularityLifting.DefiniteUnitaryCore.coreT fE C.copIrr C.copFlat (fun P => (hLU P).ld) hcop hh (fun b => (hMod b).1)
      hJf hJt (fun r i j => hcong true false r i j) hy1 (fun P => hS P.1 P.2)
      fun P => (hLU P).iaT _ ((hLU P).ptT _ σ (hy1 P) (hS P.1 P.2)))
  obtain ⟨z, γ, hγ, hCls, hzφ, hrange⟩ := hfin A r hGL
  obtain ⟨r', hr'⟩ := hrange gg hgg i
  rw [← hr']
  by_cases hall : ∀ P, (V (Rv P) (It P)).Nonempty
  · refine coreC fE C.copIrr C.copFlat hLU hcop hh (fun b => (hMod b).1) hJf hJt
      (fun r i j => hcong true false r i j) hall z hzφ (fun P j hj => ?_) r'
    exact nil_at fE C.copFlat (hLU P).ld.univ (quotientEllTorsionFree_van _) (hLU P).cjT
      (fun x σ hx hS => by rw [V_van]; exact (hLU P).ptT x σ hx hS)
      (hLim P.1 P.2) (z.comp (f P)) (hγ P) (hCls P) j hj
  · push Not at hall
    obtain ⟨P, hP⟩ := hall
    have := lim_empty fE (hLU P).ld.univ (hLU P).ptT (Set.not_nonempty_iff_eq_empty.2 hP)
      (hLim P.1 P.2)
    rw [Subsingleton.elim (z.toRingHom r') 0]; exact isIntegral_zero

end TotallyRealModularity.FontaineLaffaille.c
end core

open scoped Matrix Classical NumberField
open IsDedekindDomain CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing TameTaylorWilesSystems IsLocalRing RankTwoModularityLifting RankTwoModularityLifting.PrimeTypeCoefficientField
set_option linter.unusedSectionVars false

noncomputable section
namespace TotallyRealModularity.FontaineLaffaille
namespace c
variable {l a : ℕ} [Fact l.Prime]

theorem lim_mono {E : Cf l} {H : Subgroup G} {ρb : Rep a (kl l)} {A : CompleteNoetherianLocalAlgebra E} {r : Rep a A.R}
    {S S' : Rep a (Ol l) → Prop} (h : ∀ σ, S σ → S' σ) (hL : _root_.PolarisedDeformation.Lim H ρb A r S) :
    _root_.PolarisedDeformation.Lim H ρb A r S' := by
  obtain ⟨B, σ, u, γ, Z, a1, a2, a3, a4, a5⟩ := hL
  exact ⟨B, σ, u, γ, Z, a1, a2, a3, a4, fun y hy σ' hp => h _ (a5 y hy σ' hp)⟩

theorem gen_sq (σ : Rep 2 (Ol l)) (g : G) (h : ((σ g).val - 1) ^ 2 = 0) : ((gen σ g).val - 1) ^ 2 = 0 := by
  have e : (gen σ g).val - 1 = (algebraMap (Ol l) (Ql l)).mapMatrix ((σ g).val - 1) := by
    rw [map_sub, map_one]; rfl
  rw [e, ← map_pow, h, map_zero]

end c

theorem coreUOf : CoreUOf := c.unramified_lifting_of_fontaineLaffailleIrreducible

theorem liftUOf : UnramifiedLiftingImplication := by
  intro hC l _ K _ ι 𝒰 r Q R x₀ hCM hL hG hCr hB hQ hO hCg hrep polarization_condition hunr
  have l11 := hL.1
  obtain ⟨Y, T₀, T₁, ok, y, c₀, cv, sub, tm, gp, E₀, f₀, hE⟩ :=
    c.exists_coefficientField_residual_adequate Q R (by norm_num) hCM hL (by omega) hB hQ hrep polarization_condition hunr
  obtain ⟨D₀, 𝒜, e, he, hX⟩ := c.exists_automorphicDatum_of_unramified ι 𝒰 r T₀ (⊥ : Cf l) hG (by omega) hL.2.1
    fun P hP ho => ((c₀ P hP).1 ho).2
  have adm : Adm (_root_.PolarisedDeformation.kp K) T₀ Q (iwahoriLevelType K 2) (1 : ∀ w : TameTaylorWilesSystems.Pl K, Fin 2 → Fv w → Ql l) :=
    ⟨fun w hw => ⟨fun P ov => ⟨(c₀ P ov.1).2 ⟨by simp, hQ.ne w hw P ov⟩, (hQ.gd w hw P ov).2⟩,
      fun _ _ h => h, fun i => i.2, fun j => UnitaryFormTowers.isTameChar_one⟩, hQ.ap⟩
  have i1 : (fun w j y => ι ((1 : ∀ w : TameTaylorWilesSystems.Pl K, Fin 2 → Fv w → Ql l) w j y)) =
      (1 : ∀ w : TameTaylorWilesSystems.Pl K, Fin 2 → Fv w → ℂ) := by funext w j y; simp
  obtain ⟨-, hI, hU⟩ := hX Q (iwahoriLevelType K 2) 1 adm
  rw [i1] at hI hU
  obtain ⟨x₁, rfl⟩ := hU x₀ hO
  obtain ⟨E₁, f₁, H⟩ := RankTwoModularityLifting.pair_of_taylorWiles_systems RankTwoModularityLifting.LR.A.taylorWiles_systems_exist RankTwoModularityLifting.up RankTwoModularityLifting.ty0 (RankTwoModularityLifting.g4 RankTwoModularityLifting.up RankTwoModularityLifting.root RankTwoModularityLifting.nil) RankTwoModularityLifting.nil l 2 ⊥ K T₀ T₁ (red R)
    𝒰.Γ 𝒰.U 𝒰.Δ D₀ Unit _ 𝒜 Q Y x₁ inferInstance (by omega) c₀ cv sub ok y hQ
    (fun x Q' b χ hA' hO' σ hσ hi P hP hlP => hCr (e x) ((hX Q' b χ hA').1 x hO') σ hσ
      (by rw [← he]; exact hi) P hP hlP) ((hI x₁).2 hO) (by rw [he]; exact hCg)
  have f₂ : FiniteDimensional ℚ_[l] ↥(E₀ ⊔ E₁) := IntermediateField.finiteDimensional_sup _ _
  refine ⟨fun hT => ?_, E₀ ⊔ E₁, f₂, fun E le fE A s hs hp hu hbox huni g hg => ?_⟩
  · obtain ⟨res, adequate₂, lar, cE⟩ := hE (E₀ ⊔ E₁) le_sup_left f₂
    obtain ⟨d, M₀, sys, hz⟩ := H _ le_sup_right res adequate₂
    obtain ⟨z, iz⟩ := (hC l K Y (red R) T₁ (E₀ ⊔ E₁) d M₀ hL ok y.one sub tm res adequate₂ lar cE sys).1 R gp
      (fun P hP => ⟨fun h => hT.box P (res.reps.1 P hP) h, fun hY => by
        obtain ⟨w, hw, ov⟩ := y.qm P hY
        simpa using ((RankTwoModularityLifting.nil l 2 (Y.s P) (Y.n P) (gen R (Y.τ P)).val (y.one P hY) (ok.sum P hY)).1
          ((hT.uni w hw P ov).1 _ (ok.gen P hY).1)).1⟩)
    obtain ⟨x, ox, ix⟩ := hz z
    exact ⟨e x, (hI x).1 ox, by rw [← he]; exact iz.trans ix⟩
  · obtain ⟨res, adequate₂, lar, cE⟩ := hE E (le_sup_left.trans le) fE
    obtain ⟨d, M₀, sys, -⟩ := H E (le_sup_right.trans le) res adequate₂
    have hfin := (hC l K Y (red R) T₁ E d M₀ hL ok y.one sub tm res adequate₂ lar cE sys).2
    have hMx := res.reps.1
    have gl : _root_.PolarisedDeformation.PolarisedTaylorWilesLift (_root_.PolarisedDeformation.kp K) K T₁ (red R) (_root_.PolarisedDeformation.TaylorWilesData₂.nil E) A s :=
      ⟨hs, hp, fun P hP ho _ g hg => hu P hP ((cv P hP).1 ho).2 (fun w hw P' ov sm => by
        obtain ⟨P₀, h₀, ov₀⟩ := y.qo w hw
        exact ((cv P hP).1 ho).1 (not_out.2 ⟨P₀, h₀,
          UnitaryFormTowers.same_trans (UnitaryFormTowers.same_mono hCM.le (UnitaryFormTowers.same_place_of_liesOver ov₀ ov)) sm⟩)) g hg, fun i => i.elim0⟩
    have lim : ∀ P ∈ T₁, _root_.PolarisedDeformation.Lim (loc K P) (red R) A s (Y.S K true P) := fun P hP => by
      by_cases hl : (l : Zb) ∈ P
      · have hPY : P ∉ Y.T := fun h => ok.dv.ne P (_root_.PolarisedDeformation.th3.T_U h) hl
        exact c.lim_mono (fun σ h => ⟨fun _ => h, fun h' => (hPY h').elim⟩) (hbox P (hMx P hP) hl)
      · have hY : P ∈ Y.T := by
          rcases tm P hP with h | h
          · have h' : ¬ _root_.PolarisedDeformation.GreenbergWilesCohomology.Out (_root_.PolarisedDeformation.kp K) Y.T P := h
            obtain ⟨P', hP', hs'⟩ := not_out.1 h'
            exact res.reps.2 P' (sub hP') P hP hs' ▸ hP'
          · exact (hl h).elim
        obtain ⟨w, hw, ov⟩ := y.qm P hY
        refine c.lim_mono (fun σ h => ⟨fun h' => (hl h').elim, fun _ => ?_⟩) (huni w hw P ov)
        simpa using ((RankTwoModularityLifting.nil l 2 (Y.s P) (Y.n P) (gen σ (Y.τ P)).val (y.one P hY) (ok.sum P hY)).1
          (c.gen_sq σ _ (h _ (ok.gen P hY).1))).1
    have hi := hfin A s gl lim g hg 1
    have tr := Matrix.trace_eq_neg_charpoly_coeff (s g).val
    rw [Fintype.card_fin] at tr
    rw [tr]
    exact hi.neg

end TotallyRealModularity.FontaineLaffaille
