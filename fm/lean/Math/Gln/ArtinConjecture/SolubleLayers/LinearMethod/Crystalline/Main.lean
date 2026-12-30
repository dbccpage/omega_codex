import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Crystalline.PositionCondition
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Crystalline.Ascent
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Crystalline.CrystallineLifts
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Crystalline.Boundary
set_option linter.unusedSectionVars false
namespace ArtinSoluble.L.Crys
variable {p : ℕ} [Fact p.Prime] {C A ν : Type} [NormedField C] [NormedAlgebra ℚ_[p] C] [NormedAlgebra (PadicAlgCl p) C]
  [IsUltrametricDist C] [CompleteSpace C] [IsAlgClosed C] [NormedCommRing A] [NormedAlgebra C A] [IsJet C A]
  [Fintype ν] [DecidableEq ν] {S : Site p C A ν}
  [NormedAlgebra (PadicAlgCl p) A] [IsScalarTower (PadicAlgCl p) C A] [NormOneClass A] [IsUltrametricDist A] [CompleteSpace A] {S' : Site p C A ν} {ρ : PadicAbsoluteGaloisGroup₂ p → Matrix ν ν A}

theorem Geo.Has.isRep {X : Geo S} (h : X.Has ρ) : S.IsRep ρ where
  mul g k := by rw [← Subgroup.coe_mul, h, h, h, map_mul, map_mul]
  cont := (X.cont.comp (X.dec _).continuous).congr fun g => (h g).symm
  red_eq g i j := by rw [h]; exact X.ρ_dec ..

def Site.Below.incl (h : S.Below S') (g : S'.H S'.v) : S.H S.v := ⟨g, IntermediateField.fixingSubgroup_antitone h.le g.2⟩

theorem Site.Comp.std_start {U} (M : S.Comp ρ) (N : S.Comp U) (hρ : S.IsRep ρ) (hU : S.IsRep U) :
    M.Std N (.diagonal (S.up.indicator 1)) (RingHom.ker (IsJet.r (C := C) (A := A))) where
  row i h := by ext j; simp [Matrix.diagonal, h]
  comm g i j := by by_cases e : i = j <;> simp [hρ.red_eq, hU.red_eq, e, mul_comm]
  gauge χ g := by
    obtain ⟨u, hu⟩ : ∃ u : S.β → A, ∀ b, u b = if b.1 = S.v then S.up.indicator 1 b.2 else 0 := ⟨_, fun _ => rfl⟩
    refine ⟨u, fun b h => by simp_all [Site.Up], fun w hw b t => ?_⟩
    have x := congrFun (M.red_eq χ g w hw b) t
    have y := congrFun (N.red_eq χ g (fun b => u b • w b) (fun b => Submodule.smul_mem _ _ (hw b)) b) t
    simp only [red_apply] at x y
    rw [RingHom.mem_ker, Site.diff_apply, Pi.sub_apply, Pi.sub_apply, map_sub, y, Site.act_apply,
      Finset.sum_eq_single b.2 (fun j _ e => by simp [e.symm]) (by simp), Matrix.diagonal_apply_eq, ← hu]
    simp [x]

theorem Site.Comp.Std.congr {U U' π π' I} {M : S.Comp ρ} {N : S.Comp U} {N' : S.Comp U'} (h : M.Std N π I)
    (u : ∀ (g : S.H S.v) i j, U' g i j - U g i j ∈ I) (e : ∀ i j, (π' : Matrix ν ν A) i j - π i j ∈ I) (row : ∀ i ∉ S.up, π' i = 0)
    (n : ∀ χ ∈ S.gen, ∀ w : S.V A, (∀ b, w b ∈ S.Z b χ) → ∀ b t, N'.m χ w b t - N.m χ w b t ∈ I) : M.Std N' π' I := by
  simp only [← Ideal.Quotient.eq] at u e n
  refine ⟨row, fun g i j => ?_, fun χ g => (h.gauge χ g).imp fun x k => ⟨k.zero, fun w hw b t => ?_⟩⟩
  · simpa only [Matrix.sub_apply, ← Ideal.Quotient.eq, Matrix.mul_apply, map_sum, map_mul, e, u] using h.comm g i j
  · simpa only [Site.diff_apply, Pi.sub_apply, ← Ideal.Quotient.eq, Site.act_apply, map_sum, map_mul, apply_ite (Ideal.Quotient.mk I), e,
      n χ g (fun b => x b • w b) fun b => Submodule.smul_mem _ _ (hw b)] using k.mem w hw b t

theorem Tower.induct (𝒯 : Tower C ρ) : ∃ Q, Induct ρ (𝒯.F 𝒯.low).blocks Q := by
  choose M tie test using fun k => (𝒯.D k).exists_comp (𝒯.has k)
  have rep (k) := (𝒯.has k).isRep
  refine ⟨fun L π I => L.Adapted (𝒯.S 𝒯.low) ∧ ∀ k, ∃ N, L.IsMap N ∧ (M k).Std N π I, rep _, (𝒯.F _).laws, 𝒯.special _, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun h => let ⟨_, _, s⟩ := h.2 𝒯.low; ⟨h.1, s.row, s.comm⟩
  · exact fun L h => ⟨h, fun k => (h.up (𝒯.below k)).exists_isMap.imp fun N n =>
      ⟨n, (𝒯.below k).up ▸ (M k).std_start N (rep k) (h.up (𝒯.below k)).rep⟩⟩
  · refine fun h h' l u x e row => ⟨h', fun k => ?_⟩
    have b := 𝒯.below k
    obtain ⟨N, n, s⟩ := h.2 k
    exact (h'.up b).exists_isMap.imp fun N' n' => ⟨n', s.congr (fun g => u (b.incl g)) e (b.up ▸ row) fun χ g w =>
      (h.1.up b).congr (h'.up b) l (fun g => u (b.incl g)) x n n' g⟩
  · rintro L T ⟨a, h⟩ i χ sp j
    obtain ⟨N, n, s⟩ := h 𝒯.low
    obtain ⟨d, o⟩ := s.obstruction (𝒯.F _).laws (test _) (a.isNat _ _ n) a.rep sp (rep _)
    refine ⟨s.isExt (rep _) a.rep i j, ?_⟩
    rcases eq_or_ne j i with rfl | ne
    · exact ⟨fun _ => d, fun P w hw => d _ (Site.red_mem (Site.Blocks.hi_le _ _ _ (BallNeighbourhood.self hw.2)))⟩
    refine ⟨fun big k hk => ?_, o j ne⟩
    obtain ⟨x⟩ := Site.exists_basis sp.clean (sp.ne (b := ((𝒯.S _).v, j)) (by simpa))
    have P : BallNeighbourhood χ := Classical.ofNonempty
    have := o j ne P _ ((𝒯.F _).laws.high sp.clean (sp.flat (.inr fun h => big.resolve_left ne h.2))
      (.sum .univ fun l _ => (x.sec P l).smul (.const (k (x.g l)))))
    simp only [map_sum, map_smul] at this
    rwa [← BallNeighbourhood.self (x.span₀ P) k hk] at this
  rintro L T ⟨a, h⟩ z J le
  choose N n s using h
  have ad (k) := a.up (𝒯.below k)
  have zk (k g) := z ((𝒯.below k).incl g)
  have van (i) (m : ℕ) : ∀ k, i ∈ (𝒯.S k).up → ∀ χ ∈ (𝒯.S k).clean, (∀ u ≠ (𝒯.S k).v, (𝒯.S k).GeneralAt u χ) → ∀ ξ : (𝒯.S k).X,
      (∀ g, ξ ((𝒯.S k).π (𝒯.S k).v g) ^ p ^ m = 1) →
      (∀ g, χ ((𝒯.S k).π _ g) * (𝒯.S k).ψ₀ ((𝒯.S k).v, i) g = (𝒯.S k).eps ((𝒯.S k).π _ g) * ξ ((𝒯.S k).π _ g)) →
      (𝒯.F k).blocks.Vanish (M k) (N k) T i χ := by
    induction m with
    | zero =>
      intro k up χ c o ξ one e
      simp only [pow_zero, pow_one] at one
      exact (s k).vanish (𝒯.F k).laws (test k) ((ad k).isNat _ _ (n k)) (ad k).rep ⟨up, c, fun g => by simpa [one] using e g, o⟩ (zk k)
    | succ m ih =>
      intro k up χ c o ξ one e
      by_cases! h : ∀ g, ξ ((𝒯.S k).π (𝒯.S k).v g) ^ p ^ m = 1
      · exact ih k up χ c o ξ h e
      obtain ⟨l, E, ar, c', one', o'⟩ := 𝒯.step k χ c (ξ ^ p ^ m) (fun g => by simpa [pow_succ, pow_mul] using one g)
        (by simpa only [ContinuousMonoidHom.pow_apply] using h)
      refine E.descends ar (𝒯.has k) (tie k) (tie l) c c' up
        ⟨p ^ (m + 1), NeZero.ne _, fun g => by rw [e, mul_pow, ← Units.val_pow_eq_pow_val (ξ _), one]; simp⟩ L (N k) (N l) T (ad k) (n k) (n l) (s k) (s l) (zk k)
        (ih l (E.below.up ▸ up) _ c' (o' o) (ξ.comp E.φ) (fun g => by simpa using one' g) fun g => ?_)
      have : E.φ ((𝒯.S l).π _ g) = (𝒯.S k).π _ (E.below.incl g) := by
        rw [← (𝒯.X l).tor_dec, ← (𝒯.X k).tor_dec, E.φ_tor]
        exact congrArg _ (Subtype.ext (E.dec_v _ _ rfl).symm)
      have e := e (E.below.incl g)
      rw [Site.eps_eq] at e ⊢
      rw [← this] at e
      rwa [Site.ψ₀, E.below.ψ i (E.below.incl g) g rfl]
  refine ⟨a, fun k => ⟨N k, n k, ?_⟩⟩
  have := (s k).next (𝒯.X k).W.point (𝒯.F k).laws (test k) ((ad k).isNat _ _ (n k)) (ad k).rep (zk k) fun i up =>
    (𝒯.special k i up).imp fun χ sp => ⟨sp, fun ξ fin => by
      obtain ⟨m, e⟩ := (Chars.isOfFinOrder_iff (p := p)).1 fin
      refine van i m k up _ ((𝒯.S k).clean_mul _ sp.clean _ fin) (fun u ne σ => ?_) ξ
        (fun g => by simpa using DFunLike.congr_fun e ((𝒯.S k).π _ g)) fun g => ?_
      · rw [Site.w_mul, Site.w_of_finOrder _ _ fin, add_zero]; exact sp.other u ne σ
      · rw [← sp.eq]; exact mul_right_comm ..⟩
  exact ⟨this.row, fun g i j => (this.comm g i j).elim (le _), fun χ g => (this.gauge χ g).imp fun u h =>
    ⟨h.zero, fun w hw b t => (h.mem w hw b t).elim (le _)⟩⟩

end ArtinSoluble.L.Crys
