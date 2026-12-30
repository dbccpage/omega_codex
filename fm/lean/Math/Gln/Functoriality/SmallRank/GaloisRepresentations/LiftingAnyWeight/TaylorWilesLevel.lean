import Gln.Functoriality.SmallRank.GaloisRepresentations.Patching.ResidualData
section
set_option linter.unusedSectionVars false
namespace AutomorphyLifting.X.TaylorWilesLevelLocalProduct
section
open scoped TensorProduct Matrix
open _root_.PolarisedDeformation.th1 hiding cls_ex globalLift_cj lev_ex out pts_ex isUnivG_conjRep univ_pair
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing LocalLiftingRing.A IsLocalRing _root_.PolarisedDeformation.ca1 _root_.PolarisedDeformation.ca2 _root_.RankTwoModularityLifting.LI.th1 MvPowerSeries Module
open _root_.PolarisedDeformation hiding Res GaloisPatchingTheorem
open _root_.RankTwoModularityLifting.LI (Res)
variable {l a : ℕ} [Fact l.Prime] {E : Cf l} {T : Finset (Ideal Zb)} {κ : Type} {d h₀ q g N : ℕ}
def LocalProductVanishesAtLifts (L : Fld) (ρb : Rep a (kl l)) (S : Ideal Zb → Rep a (Ol l) → Prop) {Rv : T → CompleteNoetherianLocalAlgebra E}
    (ρv : ∀ P, Rep a (Rv P).R) (j : ∀ P, (Rv P).R) : Prop :=
  ∀ σ ∈ Lifts (Gal L) ρb, (∀ P ∈ T, S P σ) → ∀ (γ : T → GL (Fin a) (Ol l)) (y : ∀ P, Pt (Rv P)),
    (∀ P : T, IsPt (loc L P.1) (ρv P) (y P : (Rv P).R →+* Ql l) (cj (γ P) σ)) → ∏ P, y P (j P) = 0
theorem kill_P (fd : FiniteDimensional ℚ_[l] E) {L : Fld} {ρb : Rep a (kl l)} {A : CompleteNoetherianLocalAlgebra E} {h : ℕ} {D : Type}
    [CommRing D] [Algebra (OE E) D] {H : HeckeModule E (Gal L) a (Fin d → D)} {r : Rep a A.R} {y Ψ}
    (hH : MatrixHeckeAction H A r y Ψ) {Rv : T → CompleteNoetherianLocalAlgebra E} {ρv : ∀ P, Rep a (Rv P).R} {S : Ideal Zb → Rep a (Ol l) → Prop}
    (hS : ∀ x, (∀ P ∈ T, S P (H.r x)) ∧ H.r x ∈ Lifts (Gal L) ρb) (f : ∀ P, (Rv P).R →ₐ[OE E] (psC A h).R)
    {γ : T → GL (Fin a) (psC A h).R}
    (hf : ∀ P : T, ∀ g ∈ loc L P.1, push (f P : (Rv P).R →+* (psC A h).R) (ρv P) g =
      cj (γ P) (push (constPowerSeriesAlgHom A h : A.R →+* (psC A h).R) r) g) {j : ∀ P, (Rv P).R}
    (hj : LocalProductVanishesAtLifts L ρb S ρv j) (n) :
    Ψ (coeff n ((∏ P, f P (j P) : (psC A h).R) : MvPowerSeries (Fin h) A.R)) = 0 := by
  refine (hH.ker _).2 fun x => ?_
  let m : (psC A h).R →+* MvPowerSeries (Fin h) (Ql l) := MvPowerSeries.map (y x : A.R →+* Ql l)
  have : IsDomain (MvPowerSeries (Fin h) (Ql l)) := NoZeroDivisors.to_isDomain _
  suffices e : m (∏ P, f P (j P)) = 0 from congrArg (MvPowerSeries.coeff n) e
  by_contra h0
  obtain ⟨w, h1, h2⟩ := dens_a fd (psC A h) (RingHom.ker m) (RingHom.ker_isPrime m) (fun e => by
    rw [RingHom.mem_ker, map_natCast] at e
    exact l_ne (by simpa using congrArg MvPowerSeries.constantCoeff e)) _ h0
  obtain ⟨x', e⟩ := hH.chr (w.comp (constPowerSeriesAlgHom A h)) fun c hc => h1 (by
    refine (MvPowerSeries.map_C _ c).trans ?_
    rw [show (y x : A.R →+* Ql l) c = 0 from (hH.ker c).1 hc x, map_zero])
  obtain ⟨β, hβ⟩ := hH.pt x'
  rw [← e] at hβ
  have h3 : ∀ P : T, IsPt (loc L P.1) (ρv P) ((w.comp (f P) : Pt (Rv P)) : (Rv P).R →+* Ql l)
      (cj (Matrix.GeneralLinearGroup.map (toO w) (γ P) * β) (H.r x')) := fun P => by
    have := isPt_comp_conj (f P : (Rv P).R →+* (psC A h).R) w (hf P) (σ := cj β (H.r x')) fun g hg => hβ g hg.2
    rw [_root_.PolarisedDeformation.th1.conjRep_conjRep₃] at this
    exact this
  refine h2 ?_
  rw [map_prod]
  exact hj _ (hS x').2 (hS x').1 _ (fun P => w.comp (f P)) h3
theorem lev_exists₂ (hW : _root_.RankTwoModularityLifting.LI.D.TWb) (hU : _root_.RankTwoModularityLifting.LI.D.Univ) (hP : _root_.RankTwoModularityLifting.LI.D.Pts)
    (hG : _root_.RankTwoModularityLifting.LI.D.Gen) {F L : Fld} {ρb : Rep a (kl l)}
    {S : κ → Ideal Zb → Rep a (Ol l) → Prop} {M₀ : κ → HeckeModule E (Gal L) a (Fin d → OE E)}
    {Rv : T → CompleteNoetherianLocalAlgebra E} {ρv : ∀ P, Rep a (Rv P).R} {J : κ → ∀ P, Ideal (Rv P).R}
    (h : Res F L T E ρb) (hv : AreUniversalLocalLifts L ρb Rv ρv)
    (hJ : ∀ k (P : T), Cuts (loc L P.1) ρb (Rv P) (ρv P) (S k P.1) (J k P))
    {Q : TaylorWilesData₂ E q} (hQ : Q.Ok F L T ρb N) (D : Ad E F L ρb) {e} (he : D.Prj Q e)
    (z1 : Module.Finite D.k (Submodule.span D.k (GreenbergWilesCohomology.FramedCocycles F D.ad T Q.set e)))
    (z2 : finrank D.k (Submodule.span D.k (GreenbergWilesCohomology.FramedCocycles F D.ad T Q.set e)) ≤ g + a ^ 2 + 1)
    {Γ : T → Fin a → Fin a → Option (Fin h₀)}
    (hΓ : ∀ A r, IsUnivG F L T ρb Q A r → ∃ γ, Pat Γ A γ ∧
      IsFrm F L T ρb Q (psC A h₀) (push (constPowerSeriesAlgHom A h₀ : A.R →+* (psC A h₀).R) r) γ)
    {R₀ : CompleteNoetherianLocalAlgebra E} {r₀ γ₀ f₀} {y₀ : ∀ k, (M₀ k).X → Pt R₀}
    {Ψ₀ : κ → R₀.R →ₐ[OE E] Matrix (Fin d) (Fin d) (OE E)} (h0 : IsUnivG F L T ρb (TaylorWilesData₂.nil E) R₀ r₀) (h1 : Pat Γ R₀ γ₀)
    (h2 : Cls L ρv (push (constPowerSeriesAlgHom R₀ h₀ : R₀.R →+* (psC R₀ h₀).R) r₀) γ₀ f₀)
    (h3 : ∀ k, MatrixHeckeAction (M₀ k) R₀ r₀ (y₀ k) (Ψ₀ k))
    (M : κ → HeckeModule E (Gal L) a (Fin d → DiamondGroupRing E q N)) (τ : Fin q → G)
    (m1 : ∀ i, τ i ∈ Ine (Q.P i) ⊓ Gal L)
    (m2 : ∀ k x, GPt F L T ρb Q.P ((M k).r x) ∧ (∀ P ∈ T, S k P ((M k).r x)) ∧ ∀ i, ∃ c,
        IsTaylorWilesConditionIntegral L (Q.P i) (Q.φ i) (Q.α i : Ql l) ((M k).r x) (τ i) c ∧
        ∀ w ∈ (M k).W x, (diamondGenerator E q N d i).baseChange (Ql l) w = c • w)
    (m3 : ∀ k, ∀ g ∈ Gal L, ∀ m, (fun j => aug E q N ((M k).t g m j)) =
        (M₀ k).t g fun j => aug E q N (m j))
    (m4 : ∀ k k', ∀ g ∈ Gal L, ∀ m j, (M k).t g m j - (M k').t g m j ∈ maximalIdealExtension E (DiamondGroupRing E q N)) :
    ∃ A p Ψ δ f x, Lev (N := N) (q := q) (g := g) J R₀ f₀ Ψ₀ A p Ψ δ f x ∧
      ∀ k (j : ∀ P, (Rv P).R), LocalProductVanishesAtLifts L ρb (S k) ρv j → ∀ n, Ψ k (coeff n
        ((∏ P, f P (j P) : (psC A h₀).R) : MvPowerSeries (Fin h₀) A.R)) = 0 := by
  have : NeZero (l ^ N) := ⟨pow_ne_zero _ (Fact.out : l.Prime).ne_zero⟩
  obtain ⟨A, r, p, a1, a2, a3, a4⟩ := univ_pair hW hU h hQ h0
  have dn : IsTopologicallyGeneratedBy A _ := (hU l a E F L T ρb q N Q h hQ).2 A r a1
  choose ε ψ hψ using a1.1.tw
  choose c c1 c2 using fun k x => (m2 k x).2.2
  choose y y1 y2 using fun k x => pts_ex hW hP h hQ a1 (m2 k x).1 m1 (c1 k x)
  choose Ψ b1 b2 using fun k => heckeM h.fd (M k) A r (y k) dn (y1 k) (gn E q N) (fun i => ψ i (τ i))
    gr_top fun i x w hw => (c2 k x i w hw).trans (by rw [y2 k x i _ _ (hψ i)])
  obtain ⟨γ, g1, g2⟩ := hΓ A r a1
  obtain ⟨f, hf⟩ := cls_ex hW h hQ hv g2
  obtain ⟨x, x1, x2⟩ := hG l a E F L T ρb D q N g Q e Rv ρv _ _ γ f h hQ he hv g2 hf z1 z2
  refine ⟨A, p, Ψ, _, f, x, ⟨a2, b2, fun i => (a4 i _ _ (hψ i) _ (m1 i)).1,
    fun i => (a4 i _ _ (hψ i) _ (m1 i)).2, fun D _ _ μ k b => ?_, fun D _ _ ν hν k k' b => ?_,
    fun P => ?_, x1, x2, fun k P b hb => kill_J h.fd (b1 k) (hJ k P)
      (fun x => ⟨(m2 k x).2.1 P P.2, (m2 k x).1.lift⟩) (f P) (hf P) hb⟩,
    fun k j hj n => kill_P h.fd (b1 k) (fun x => ⟨(m2 k x).2.1, (m2 k x).1.lift⟩) f hf hj n⟩
  · refine dn.ext (D := Matrix (Fin d) (Fin d) D)
      (α := (μ.comp (aug E q N : DiamondGroupRing E q N →+* OE E)).mapMatrix.comp (Ψ k).toRingHom)
      (β := (μ.mapMatrix.comp (Ψ₀ k).toRingHom).comp p.toRingHom) (fun o => ?_) ?_ b
    · ext i j
      by_cases e : i = j <;> simp [Matrix.algebraMap_matrix_apply, e, aug]
    · rintro _ ⟨s, hs, rfl⟩
      ext i j
      have e : p (r s).val.trace = (r₀ s).val.trace := by
        rw [← a3 s hs]; exact AddMonoidHom.map_trace p _
      change μ (aug E q N (Ψ k _ i j)) = μ (Ψ₀ k (p _) i j)
      rw [e, (b1 k).ent hs, (h3 k).ent hs, congrFun (m3 k s hs _) i]
      refine congrArg (fun v => μ ((M₀ k).t s v i)) (funext fun j' => ?_)
      by_cases e : j' = j <;> simp [e]
  · refine dn.ext (D := Matrix (Fin d) (Fin d) D) (α := ν.mapMatrix.comp (Ψ k).toRingHom)
      (β := ν.mapMatrix.comp (Ψ k').toRingHom) (fun o => by simp) ?_ b
    rintro _ ⟨s, hs, rfl⟩
    ext i j
    change ν (Ψ k _ i j) = ν (Ψ k' _ i j)
    rw [(b1 k).ent hs, (b1 k').ent hs, ← sub_eq_zero, ← map_sub]
    exact hν (m4 k k' s hs _ i)
  · have hl : IsLift E (AutomorphyLiftingStatement.loc L P.1) ρb (maximalIdeal (psC R₀ h₀).R)
        (push (f₀ P : (Rv P).R →+* (psC R₀ h₀).R) (ρv P)) :=
      lift_push (hv P).1 (f₀ P) fun _ => map_max _
    refine ((hv P).2 _ _ hl).unique (fun s hs => ?_) fun _ _ => rfl
    have e1 : Matrix.GeneralLinearGroup.map (mp h₀ p : (psC A h₀).R →+* (psC R₀ h₀).R) (γ P) = γ₀ P := by
      refine Units.ext (sub_left_injective (b := 1) ?_)
      ext i j : 1
      have := congrArg (mp h₀ p) (g1 P i j)
      rw [Matrix.sub_apply, map_sub] at this
      refine .trans ?_ (this.trans (.trans ?_ (h1 P i j).symm))
      · by_cases e : i = j <;> simp [e, Matrix.one_apply]
      · rcases Γ P i j with _ | k
        · exact map_zero _
        · exact mp_X _ _ _
    have e2 : push (mp h₀ p : (psC A h₀).R →+* (psC R₀ h₀).R) (push (constPowerSeriesAlgHom A h₀ : A.R →+* (psC A h₀).R) r) s =
        push (constPowerSeriesAlgHom R₀ h₀ : R₀.R →+* (psC R₀ h₀).R) r₀ s := by
      ext i j : 2
      exact (mp_C _ _ _).trans (congrArg (fun u => constPowerSeriesAlgHom R₀ h₀ (u.val i j)) (a3 s hs.2))
    rw [h2 P s hs, ← e1, ← conjRep_congr _ e2, ← push_conjRep]
    exact congrArg (Matrix.GeneralLinearGroup.map (mp h₀ p : (psC A h₀).R →+* (psC R₀ h₀).R)) (hf P s hs)
end
end AutomorphyLifting.X.TaylorWilesLevelLocalProduct
end
section
set_option linter.unusedSectionVars false
namespace AutomorphyLifting.X.TaylorWilesLevelLocalProduct
section
open scoped TensorProduct Matrix
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing LocalLiftingRing.A IsLocalRing _root_.PolarisedDeformation.ca1 _root_.PolarisedDeformation.ca2 _root_.PolarisedDeformation.th1 MvPowerSeries Module
open _root_.PolarisedDeformation hiding Res GaloisPatchingTheorem
variable {l a : ℕ} [Fact l.Prime] {E : Cf l} {T : Finset (Ideal Zb)} {κ : Type} {d h₀ q g N : ℕ}
theorem lev_patching (fd : FiniteDimensional ℚ_[l] E) {Rv : T → CompleteNoetherianLocalAlgebra E} {J : κ → ∀ P, Ideal (Rv P).R}
    {R₀ : CompleteNoetherianLocalAlgebra E} {f₀ : ∀ P, (Rv P).R →ₐ[OE E] (psC R₀ h₀).R}
    {Ψ₀ : κ → R₀.R →ₐ[OE E] Matrix (Fin d) (Fin d) (OE E)} {R : CompleteNoetherianLocalAlgebra E} {fR xR}
    (hR : IsCop Rv g R fR xR) (ρS : PS E (q + h₀) →ₐ[OE E] PS E h₀)
    (θ₀ : PS E h₀ →ₐ[OE E] (psC R₀ h₀).R)
    (hρ : ∀ i, ρS (X (Fin.castAdd h₀ i)) = 0) (hρ' : ∀ j, ρS (X (Fin.natAdd q j)) = X j)
    (hθ : ∀ j, θ₀ (X j) = X j)
    (ψ₀ : κ → (psC R₀ h₀).R →+* Matrix (Fin d) (Fin d) (PS E (q + h₀) ⧸ RingHom.ker ρS))
    (hψC : ∀ k b, ψ₀ k (constPowerSeriesAlgHom R₀ h₀ b) = (Ψ₀ k b).map (algebraMap _ _))
    (hψX : ∀ k j, ψ₀ k (X j) = Matrix.scalar _ (Ideal.Quotient.mk _ (X (Fin.natAdd q j))))
    {N' : ℕ} (hN : N ≤ N') {A p Ψ δ f x} (hL : Lev (N := N') (q := q) (g := g) J R₀ f₀ Ψ₀ A p Ψ δ f x)
    (B : κ → Set (∀ P, (Rv P).R)) (hB : ∀ k, ∀ j ∈ B k, ∀ n, Ψ k (coeff n
      ((∏ P, f P (j P) : (psC A h₀).R) : MvPowerSeries (Fin h₀) A.R)) = 0) :
    ∃ (π : R.R →ₐ[OE E] (psC R₀ h₀).R) (φ : PS E (q + h₀) →ₐ[OE E] R.R)
      (ψ : κ → R.R →+* Matrix (Fin d) (Fin d) (PowerSeriesTruncation E (q + h₀) N)),
      Function.Surjective π ∧
      (∀ k s, ψ k (φ s) = Matrix.scalar (Fin d) (Ideal.Quotient.mk _ s)) ∧
      (∀ k r, (ψ k r).map (Ideal.Quotient.factor le_sup_right) =
        (ψ₀ k (π r)).map (Ideal.Quotient.factor (le_sup_left (b := maximalIdeal (PS E (q + h₀)) ^ N)))) ∧
      (∀ P, π.comp (fR P) = f₀ P) ∧ (∀ i, π (φ (X i)) = θ₀ (ρS (X i))) ∧
      (∀ k P, ∀ b ∈ J k P, ψ k (fR P b) = 0) ∧ (∀ k, ∀ j ∈ B k, ψ k (∏ P, fR P (j P)) = 0) ∧
      ∀ k k' r i j, Ideal.Quotient.factor (le_sup_right (a := maximalIdealExtension E (PS E (q + h₀)))) (ψ k r i j) =
        Ideal.Quotient.factor le_sup_right (ψ k' r i j) := by
  have := noethO fd
  have := fin_ps fd (q + h₀) N
  let B := PowerSeriesTruncation E (q + h₀) N
  let mk := Ideal.Quotient.mk (maximalIdeal (PS E (q + h₀)) ^ N)
  have hm : ∀ i, (X i : PS E (q + h₀)) ∈ maximalIdeal _ := X_max
  obtain ⟨ω, hω⟩ := gr_lift (E := E) (q := q) (N := N') (fun i => mk (1 + X (Fin.castAdd h₀ i))) fun i => by
    rw [← map_pow, ← sub_eq_zero, ← map_one mk, ← map_sub, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.pow_le_pow_right (by omega) (pow_prime_pow_sub_one_mem_ideal_pow (mem_max.2 (by simpa using mem_lam.2 (norm_natCast_coefficientRing_lt_one (E := E))))
      (by simpa using hm _) N')
  have := compl_B (E := E) (q + h₀) N
  choose Ω hΩC hΩX hΩ0 using fun k => exists_mvPowerSeries_matrix_ringHom (h := h₀) _ ((ω : DiamondGroupRing E q N' →+* B).mapMatrix.comp (Ψ k).toRingHom)
    (fun j => mk (X (Fin.natAdd q j))) fun j => Ideal.mem_map_of_mem _ (hm _)
  obtain ⟨θ, hθ1, hθ2⟩ := (hR.up (psC A h₀) (fun P => f P) x hL.mem).exists
  have hθs : Function.Surjective θ := surj_hom θ (by
    rw [hL.gen, ← lam_map θ]
    refine sup_le (sup_le (iSup_le fun P => ?_) ?_) (Ideal.map_mono lam_le)
    · rw [← hθ1 P, Ideal.map_le_iff_le_comap]
      exact fun r hr => Ideal.mem_map_of_mem θ (map_max (fR P) hr)
    · rw [Ideal.span_le]; rintro _ ⟨i, rfl⟩
      rw [← hθ2 i]; exact Ideal.mem_map_of_mem _ (hR.mem i))
  let w : Fin (q + h₀) → (psC A h₀).R :=
    Fin.append (fun i => constPowerSeriesAlgHom A h₀ (δ i - 1)) (fun j => (X j : MvPowerSeries (Fin h₀) A.R))
  have hwl : ∀ i, w (Fin.castAdd h₀ i) = constPowerSeriesAlgHom A h₀ (δ i - 1) := fun i => Fin.append_left _ _ _
  have hwr : ∀ j, w (Fin.natAdd q j) = X j := fun j => Fin.append_right _ _ _
  have hw : ∀ i, w i ∈ maximalIdeal (psC A h₀).R := Fin.addCases
    (fun i => by rw [hwl]; exact map_max (constPowerSeriesAlgHom A h₀) (hL.max i)) (fun j => by rw [hwr]; exact X_max j)
  choose v hv using fun i => hθs (w i)
  obtain ⟨φ, hφ⟩ := ps_ex R v fun i => max_of θ (by rw [hv]; exact hw i)
  have fB := fin_ps fd (q + h₀) N
  refine ⟨(mp h₀ p).comp θ, φ, fun k => (Ω k).comp θ.toRingHom, (mp_surj h₀ hL.surj).comp hθs,
    fun k s => ?_, fun k r => ?_, fun P => ?_, fun i => ?_, fun k P b hb => ?_, fun k j hj => ?_,
    fun k k' r i j => ?_⟩
  · have h0 : ∀ o : OE E, Ω k (θ (φ (C o))) = Matrix.scalar (Fin d) (mk (C o)) := fun o => by
      have e1 : (θ (φ (C o)) : MvPowerSeries (Fin h₀) A.R) = C (algebraMap (OE E) A.R o) := by
        rw [RingHom.congr_fun c_eq_algebraMap o, φ.commutes, θ.commutes]
        exact ((constPowerSeriesAlgHom A h₀).commutes o).symm
      rw [e1, hΩC]
      ext i j
      have e2 : ω (AddMonoidAlgebra.single 0 o) = mk (C o) := by
        have := ω.commutes o
        rw [AddMonoidAlgebra.coe_algebraMap] at this
        rw [RingHom.congr_fun c_eq_algebraMap o]
        simp only [Function.comp_apply, Algebra.algebraMap_self, RingHom.id_apply] at this
        exact this.trans (Ideal.Quotient.mk_algebraMap _ _ o).symm
      by_cases e : i = j <;> simp [Matrix.algebraMap_matrix_apply, e, e2]
    have h1 : ∀ i, Ω k (θ (φ (X i))) = Matrix.scalar (Fin d) (mk (X i)) := fun i => by
      refine Fin.addCases (fun i => ?_) (fun j => ?_) i
      · rw [hφ, hv, hwl, jC_eq_C, hΩC, RingHom.comp_apply]
        simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_sub, hL.dia, map_one,
          RingHom.mapMatrix_apply]
        ext a b
        by_cases e : a = b <;> simp [e, hω]
      · rw [hφ, hv, hwr, hΩX]
    exact ps_ext (α := ((Ω k).comp θ.toRingHom).comp φ.toRingHom) (β := (Matrix.scalar (Fin d)).comp mk)
      h0 h1 s
  · exact p3 fd ρS hρ ψ₀ hψC hψX hL ω hω (Ω k) (hΩC k) (hΩX k) (θ r)
  · rw [AlgHom.comp_assoc, hθ1 P]; exact hL.loc P
  · refine Fin.addCases (fun i => ?_) (fun j => ?_) i
    · rw [AlgHom.comp_apply, hφ, hv, hwl, hρ, map_zero]
      simp only [map_sub, map_one]
      rw [mp_C, hL.one, map_one, sub_self]
    · rw [AlgHom.comp_apply, hφ, hv, hwr, hρ', hθ, mp_X]
  · change Ω k (θ (fR P b)) = 0
    rw [show θ (fR P b) = f P b from AlgHom.congr_fun (hθ1 P) b]
    exact hΩ0 k _ fun n => by simp [hL.kill k P b hb n]
  · change Ω k (θ (∏ P, fR P (j P))) = 0
    rw [show θ (∏ P, fR P (j P)) = ∏ P, f P (j P) from
      (map_prod θ _ _).trans (Finset.prod_congr rfl fun P _ => AlgHom.congr_fun (hθ1 P) (j P))]
    exact hΩ0 k _ fun n => by
      have e := hB k j hj n
      simp at e ⊢
      simp [e]
  · exact congrFun (congrFun (p7 fd hL ω Ω hΩC hΩX k k' (θ r)) i) j

end
end AutomorphyLifting.X.TaylorWilesLevelLocalProduct
end
