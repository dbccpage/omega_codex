import Gln.Functoriality.SmallRank.AutomorphicForms.SymplecticTransfer.LocalLifts
import Gln.Functoriality.SmallRank.AutomorphicForms.SymplecticTransfer.InductionInStages
import Gln.Functoriality.SmallRank.AutomorphicForms.SymplecticTransfer.WhittakerHeredity
open NumberField Matrix Function
open scoped Classical
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace AutomorphicRepresentationsGL.Sp
open AdelicSymplecticBasics SymplecticTransfer Lt Lc SymmetricPowerDeduction.Loc WeilDeligneTheory
open AutomorphicComparison (Rp GLv ParabolicInducedSpace)
variable {x : Pt} {n : ℕ}
def tot (D : SymplecticLeviDatum x.v n) (r : ℤ → ℝ) : Par x := ∑ c ∈ positiveWeightValues D.lam, shift (r c) (rec' x _ (D.δ c))
theorem sum_lst_eq_tot_add_dualP (D : SymplecticLeviDatum x.v n) (r φ₀) : (liftParameterList x D r φ₀).sum = tot D r + φ₀ + dualP (tot D r) := by
  have e : ∀ f : ℤ → Par x, (((positiveWeightValues D.lam).sort (· ≥ ·)).map f).sum = ∑ c ∈ positiveWeightValues D.lam, f c := fun f => by
    rw [((Finset.sort_perm_toList _ _).map f).sum_eq, Finset.sum_map_toList]
  simp only [liftParameterList, List.sum_append, List.sum_cons, List.sum_reverse, List.map_map, e, tot, dualParameter_sum, add_assoc,
    comp_def]
variable (W : WeilGroupTheorems) (P : LocalGLRepresentationTheorems)
include W P
theorem full_sum {D : SymplecticLeviDatum x.v n} {r φ₀ N φ} (h : FullInd x N (liftParameterList x D r φ₀) φ)
    (t : ∀ c ∈ positiveWeightValues D.lam, IsTemperedParameter₂ (rec' x _ (D.δ c))) (t0 : IsTemperedParameter₂ φ₀) (r0 : ∀ c ∈ positiveWeightValues D.lam, 0 ≤ r c)
    (m : MonotoneOn r (positiveWeightValues D.lam)) : φ = tot D r + φ₀ + dualP (tot D r) := by
  obtain ⟨β, π, ρ, g, e, gρ, i, rfl⟩ := h
  have k : ∀ c ∈ positiveWeightValues D.lam, ∀ a ∈ shift (r c) (rec' x _ (D.δ c)), a.2 = r c := fun c hc a ha => by
    obtain ⟨b, hb, rfl⟩ := Multiset.mem_map.1 ha
    simp [t c hc b hb]
  have k' : ∀ c ∈ positiveWeightValues D.lam, ∀ a ∈ dualP (shift (r c) (rec' x _ (D.δ c))), a.2 = -r c := fun c hc a ha => by
    obtain ⟨b, hb, rfl⟩ := Multiset.mem_map.1 ha
    simp [k c hc b hb]
  have pw : ((positiveWeightValues D.lam).sort (· ≥ ·)).Pairwise fun c c' => c ∈ positiveWeightValues D.lam ∧ c' ∈ positiveWeightValues D.lam ∧ r c' ≤ r c :=
    (Finset.pairwise_sort _ _).imp_of_mem fun {a b} ha hb h =>
      ⟨by simpa using ha, by simpa using hb, m (by simpa using hb) (by simpa using ha) h⟩
  have : (liftParameterList x D r φ₀).Pairwise (fun φ ψ => ∀ a ∈ φ, ∀ b ∈ ψ, b.2 ≤ a.2) ∧
      ∀ φ ∈ liftParameterList x D r φ₀, ∀ a ∈ φ, ∀ b ∈ φ, b.2 ≤ a.2 := by
    simp only [liftParameterList, List.pairwise_append, List.pairwise_cons, List.pairwise_reverse, List.pairwise_map,
      List.mem_append, List.mem_cons, List.mem_reverse, List.map_map, List.mem_map, Finset.mem_sort, comp_def]
    refine ⟨⟨pw.imp fun h a ha b hb => ?_, ⟨?_, pw.imp fun h a ha b hb => ?_⟩, ?_⟩, ?_⟩
    · rw [k _ h.1 a ha, k _ h.2.1 b hb]; exact h.2.2
    · rintro _ ⟨c, hc, rfl⟩ a ha b hb; rw [t0 a ha, k' c hc b hb]; simpa using r0 c hc
    · rw [k' _ h.2.1 a ha, k' _ h.1 b hb]; simpa using h.2.2
    · rintro _ ⟨c, hc, rfl⟩ _ (rfl | ⟨c', hc', rfl⟩) a ha b hb <;> rw [k c hc a ha]
      · rw [t0 b hb]; exact r0 c hc
      · rw [k' c' hc' b hb]; linarith [r0 c hc, r0 c' hc']
    · rintro _ (⟨c, hc, rfl⟩ | rfl | ⟨c, hc, rfl⟩) a ha b hb
      · rw [k c hc a ha, k c hc b hb]
      · rw [t0 a ha, t0 b hb]
      · rw [k' c hc a ha, k' c hc b hb]
  rw [← sum_lst_eq_tot_add_dualP, ← e, List.sum_ofFn]
  rw [← e, List.pairwise_ofFn] at this
  refine langlands_rec_quotient_induced_of_not_precedes W P g (fun i j h a ha b hb c => (prec_lt c).not_ge ?_) gρ (quo_of_iso i)
  rcases h.eq_or_lt with rfl | h
  · exact this.2 _ (List.mem_ofFn.2 ⟨i, rfl⟩) a ha b hb
  · exact this.1 h a ha b hb
omit W in
theorem sqG_iff_rec_eq_singleton {D : SymplecticLeviDatum x.v n} : D.SqG ↔ ∀ c ∈ positiveWeightValues D.lam, ∃ a, rec' x _ (D.δ c) = {(a, 0)} :=
  forall₂_congr fun c hc => P.z93 x _ _ (let ⟨⟨a, h⟩, _⟩ := mem_positiveWeightValues.1 hc; ⟨⟨a, h⟩⟩) (D.gδ c hc)
omit W in
theorem dat_of {D : SymplecticLeviDatum x.v n} {τ : LeviSquareIntegrable x.v D.lam} (h : D.IsLeviTensorProduct (sqL τ)) (s : D.SqG) {r 𝒲}
    (f : SubFn (NormalizedParabolicInduction x.v τ r) 𝒲) : Dat x 𝒲 D.lam τ r (tot D r) := by
  have : ∀ c, ∃ δ, c ∈ positiveWeightValues D.lam → IsIsomorphicRep (D.δ c) δ ∧ ∃ d, δ = AutomorphicComparison.squareIntegrableRep d := fun c => by
    by_cases hc : c ∈ positiveWeightValues D.lam
    · obtain ⟨d, e⟩ := s c hc; exact ⟨_, fun _ => ⟨e, d, rfl⟩⟩
    · exact ⟨D.δ c, fun h => absurd h hc⟩
  choose δ hδ using this
  refine ⟨D.anti, D.pos, f, δ, fun c hc => ⟨D.hasBlk h hc ?_ (hδ c hc).1, (hδ c hc).2⟩,
    Finset.sum_congr rfl fun c hc => by rw [rec_iso P (D.gδ c hc) (hδ c hc).1]⟩
  obtain ⟨d, e⟩ := (hδ c hc).2
  exact e ▸ AutomorphicComparison.sq_good d
theorem rec_blk {D D' : SymplecticLeviDatum x.v n} {γ} (R : Ref D.lam D'.lam γ) {Ψ} (f : D.Fr D' γ Ψ) (s : D'.SqG) {c}
    (hc : c ∈ positiveWeightValues D.lam) : rec' x _ (D.δ c) = ∑ c' ∈ (positiveWeightValues D'.lam).filter (γ · = c), rec' x _ (D'.δ c') := by
  obtain ⟨m, e, β, o, g, h⟩ := gl_emb R f hc
  have p : ∀ i, (o i).1 ∈ positiveWeightValues D'.lam := fun i => (Finset.mem_filter.1 (o i).2).1
  have G := fun i => good_reidx (g i) (D'.gδ _ (p i))
  have t : IsTemperedParameter₂ (∑ i, rec' x _ (reidx (g i) (D'.δ (o i)))) := fun a ha => by
    obtain ⟨i, -, ha⟩ := Multiset.mem_sum.1 ha
    obtain ⟨b, hb⟩ := (sqG_iff_rec_eq_singleton P).1 s _ (p i)
    rw [rec_reidx P _ (D'.gδ _ (p i)), hb, Multiset.mem_singleton] at ha
    rw [ha]
  obtain ⟨i1, i2⟩ := zelevinsky_irreducible_induced_and_rec_eq_sum W P G fun a ha b hb c => (prec_lt c).ne ((t a ha).trans (t b hb).symm)
  have g0 := good_reidx e (D.gδ c hc)
  have := g0.2.1
  rw [← rec_reidx P e (D.gδ c hc), i2 _ g0 (quo_of_iso (iso_of_emb i1 h)), ← Finset.sum_coe_sort (Finset.filter _ _),
    ← o.sum_comp fun c' => rec' x _ (D'.δ c')]
  exact Finset.sum_congr rfl fun i _ => rec_reidx P _ (D'.gδ _ (p i))
omit W P in
theorem lp_good {K : SymmetricPowerDeduction.TotallyRealSubfield} {S0} (ψ : GlobalAddCharacter K.K S0) (v) : Continuous (locPsi ψ v) ∧ locPsi ψ v ≠ 1 := by
  unfold locPsi; split_ifs
  · exact ⟨ψ.cont _, ψ.neS _⟩
  · exact ⟨ψ.loc_cont _, ψ.ne _⟩
section
variable {ψ : AddChar x.K Circle} {L : ∀ n, Submodule ℂ (Sp n x.K → ℂ) → Par x}
  (p3 : ∀ n ρ 𝒲, HasWhittakerModel ψ ρ 𝒲 → IsSymplecticDiscreteSeries ρ → ∃ D τ r 𝒲₀, IsSubrepOfSegmentInduction x (n := n) ψ ρ D τ r 𝒲₀ ∧
    GenCon x ψ (2 * n + 1) (liftParameterList _ D r (L _ 𝒲₀)) (L n 𝒲) ∧ IsTemperedParameter₂ (L n 𝒲))
include p3
theorem std_of (w : WaldspurgerTemperedEmbedding) (ro : RodierHeredity) (mu : GenericEqFullInducedSymplectic) (c1 : Continuous ψ) (c2 : ψ ≠ 1)
    (p4 : ∀ n ρ 𝒲 (D : SymplecticLeviDatum x.v n) 𝒲₀, HasWhittakerModel ψ ρ 𝒲 → D.SqG → IsSymplecticDiscreteSeries D.σ → HasWhittakerModel ψ D.σ 𝒲₀ → EmbedsInFunctionSpace (D.Ind 0) ρ →
      FullInd x (2 * n + 1) (liftParameterList _ D 0 (L _ 𝒲₀)) (L n 𝒲)) {𝒲} (h : IsWhittakerModel₂ ψ 𝒲)
    (t4 : ∀ ρ D Y r 𝒲₀, HasWhittakerModel ψ ρ 𝒲 → IsGenericStandardModuleIso ψ ρ D Y r 𝒲₀ → FullInd x (2 * n + 1) (liftParameterList _ D r (L _ 𝒲₀)) (L n 𝒲)) :
    ∃ lam τ r φ φ₀, Dat x 𝒲 lam τ r φ ∧ (∀ c, 0 ≤ r c) ∧ IsTemperedParameter₂ φ₀ ∧ L n 𝒲 = φ + φ₀ + dualP φ := by
  have wm : HasWhittakerModel ψ ⟨𝒲, h.1.1.rep⟩ 𝒲 :=
    ⟨h, 𝒲.subtype, Subtype.val_injective, Subtype.range_coe, fun _ _ => rfl⟩
  obtain ⟨D, Y, r, 𝒲₀, s⟩ := mu _ x.v n _ _ _ c1 c2 wm
  have T := t4 _ D Y r 𝒲₀ wm s
  obtain ⟨s1, s2, s3, s4, s5, T', a1, a2, a3⟩ := s
  obtain ⟨D', γ, ω, m1, m2, m3, u1, u2, u3, u4⟩ := w _ x.v n _ Y D.anti D.pos s2
  have R : Ref D.lam D'.lam γ := ⟨D'.pos, m1, m2, m3⟩
  obtain ⟨q, hq⟩ := fr_of u4
  obtain ⟨Ψ, f⟩ := D.exists_Fr_of_isTen s2.1 s1 u1 hq
  obtain ⟨D₀, b1, b2, b3, b4⟩ := symplectic_factor_embedsIn_induced R f
  have r0 : ∀ c ∈ positiveWeightValues D₀.lam, rec' x _ (D₀.δ c) = rec' x _ (D'.δ c) := fun c hc => by
    obtain ⟨g, e⟩ := b3 c hc
    rw [e]; exact rec_reidx P _ (D'.gδ c (Finset.mem_filter.1 (b2 ▸ hc)).1)
  have u2' := (sqG_iff_rec_eq_singleton P).1 u2
  have q0 : ∀ c ∈ positiveWeightValues D₀.lam, ∃ a, rec' x _ (D₀.δ c) = {(a, 0)} := fun c hc =>
    r0 c hc ▸ u2' c (Finset.mem_filter.1 (b2 ▸ hc)).1
  obtain ⟨𝒲₁, w1⟩ := ro _ x.v _ _ D₀ 0 _ _ c1 c2 s3 b4
  obtain ⟨-, -, -, -, -, -, t1⟩ := p3 _ _ _ w1 (b1 u3)
  have ts : ∀ {a : IrrF x}, IsTemperedParameter₂ (l := locOf x) {(a, 0)} := fun b hb => by
    rw [Multiset.mem_singleton.1 hb]
  have e0 := full_sum W P (p4 _ _ _ D₀ _ s3 ((sqG_iff_rec_eq_singleton P).2 q0) (b1 u3) w1 b4)
    (fun c hc => by obtain ⟨a, e⟩ := q0 c hc; exact e ▸ ts) t1 (fun _ _ => le_rfl) fun _ _ _ _ _ => le_rfl
  have tsum : ∀ S ⊆ positiveWeightValues D'.lam, IsTemperedParameter₂ (∑ c ∈ S, rec' x _ (D'.δ c)) := fun S hS a ha => by
    obtain ⟨c, hc, ha⟩ := Multiset.mem_sum.1 ha
    obtain ⟨b, e⟩ := u2' c (hS hc)
    exact ts a (e ▸ ha)
  have e1 : tot D₀ 0 = ∑ c ∈ (positiveWeightValues D'.lam).filter (γ · = 0), rec' x _ (D'.δ c) := by
    rw [tot, ← b2]; exact Finset.sum_congr rfl fun c hc => by simp [r0 c hc]
  have t0 : IsTemperedParameter₂ (tot D₀ 0) := e1 ▸ tsum _ (Finset.filter_subset _ _)
  have e2 := full_sum W P T (fun c hc => rec_blk W P R f u2 hc ▸ tsum _ (Finset.filter_subset _ _))
    (e0 ▸ fun a ha => by
      simp only [Multiset.mem_add] at ha
      exact ha.elim (·.elim (t0 a) (t1 a)) (isTemperedParameter_dualParameter t0 a)) (fun c hc => (s4 c hc).le) s5.monotoneOn
  let r' := fun c => if c ∈ positiveWeightValues D.lam then r c else 0
  have gp : ∀ c ∈ positiveWeightValues D'.lam, 0 < γ c → γ c ∈ positiveWeightValues D.lam := fun c hc h => by
    obtain ⟨⟨a, rfl⟩, -⟩ := mem_positiveWeightValues.1 hc; exact mem_positiveWeightValues.2 ⟨⟨a, m3 a⟩, h⟩
  have ir : SymplecticTwistedInduction Y r' = SymplecticTwistedInduction Y r := by
    unfold SymplecticTwistedInduction
    simp only [fun l : Sp n x.K => Finset.prod_congr (s₁ := positiveWeightValues D.lam)
      (f := fun c => blkAb x.v D.lam c l ^ (r' c + rhoL D.lam c)) (g := fun c => blkAb x.v D.lam c l ^ (r c + rhoL D.lam c))
      rfl fun c hc => by simp [r', hc]]
  refine ⟨D'.lam, ω, _, _, _, dat_of P u1 u2 (stageS R hq r' wm ⟨T', a1, fun y => ir ▸ a2.le ⟨y, rfl⟩, a3⟩),
    fun c => ?_, t1, ?_⟩
  · simp only [r']; split_ifs with h1 h2
    · exact (s4 _ h2).le
    · rfl
    · rfl
  have : tot D' (fun c => if 0 < γ c then r' (γ c) else 0) = tot D r + tot D₀ 0 := by
    rw [e1, tot, ← Finset.sum_filter_add_sum_filter_not _ (0 < γ ·), ← Finset.sum_fiberwise_of_maps_to
      (s := (positiveWeightValues D'.lam).filter (0 < γ ·)) (t := positiveWeightValues D.lam) (g := γ) fun c hc =>
        gp c (Finset.mem_filter.1 hc).1 (Finset.mem_filter.1 hc).2]
    congr 1
    · refine Finset.sum_congr rfl fun c hc => ?_
      rw [rec_blk W P R f u2 hc, show ∀ f : ℤ → Par x, ∀ S, shift (r c) (∑ c ∈ S, f c) = ∑ c' ∈ S, shift (r c) (f c') from
        fun f S => map_sum (Multiset.mapAddMonoidHom _) f S, Finset.filter_filter]
      refine Finset.sum_congr (Finset.filter_congr fun y _ => ⟨(·.2), fun e => ⟨e ▸ (mem_positiveWeightValues.1 hc).2, e⟩⟩)
        fun y hx => ?_
      simp [(Finset.mem_filter.1 hx).2, (mem_positiveWeightValues.1 hc).2, r', hc]
    · refine Finset.sum_congr (Finset.filter_congr fun c hc => ?_) fun c hc => by simp [(Finset.mem_filter.1 hc).2]
      have := m1 (mem_positiveWeightValues.1 hc).2.le
      omega
  rw [this, e2, e0, dualParameter_add₂]; abel
theorem exists_datum_of_discreteSeries {𝒲} (h : IsWhittakerModel₂ ψ 𝒲) :
    (∃ τ r, Dat x 𝒲 0 τ r 0) → ∃ lam τ r φ φ₀, Dat x (n := n) 𝒲 lam τ r φ ∧ SymplecticBlockSupercuspidal τ ∧
      sup (L n 𝒲) = sup (φ + φ₀ + dualP φ) := by
  rintro ⟨τ, r, -, -, ⟨A, S, a1, a2, a3, a4⟩, -⟩
  let t : Sp n x.K →* leviSp x.v (0 : Fin n → ℤ) := (MonoidHom.id _).codRestrict _ fun g =>
    G1.mem_leviSp.2 fun a b h => (h (by rcases a with a | a <;> rcases b with b | b <;> simp [wtL])).elim
  have ir : Irred (τ.π.comp t) := ⟨τ.irr.1, fun W hW => τ.irr.2 W fun g => hW g.1⟩
  let ι : τ.V →ₗ[ℂ] (Sp n x.K → τ.V) := LinearMap.pi fun g => τ.π (t g)
  have eι : ∀ g y, ι (τ.π (t g) y) = rt g (ι y) := fun g y => funext fun _ => by simp [ι, rt]
  have rA : ∀ f ∈ A, ι (f 1) = f := fun f hf => funext fun g => by
    have := (a1 hf).2 (t g) 1 (one_mem _) 1
    have e : (Finset.univ.image (0 : Fin n → ℤ)).filter (0 < ·) = ∅ := by
      simp [Finset.filter_eq_empty_iff]
    rw [e] at this
    simpa [t, ι] using this.symm
  have all : ∀ y, ι y ∈ A := by
    rcases ir.2 (A.comap ι) (fun g y hy => show ι (τ.π (t g) y) ∈ A from eι g y ▸ a2 g _ hy) with e | e
    · refine (h.1.2.1 (a3 ▸ eq_bot_iff.2 ?_)).elim
      rintro _ ⟨f, hf, rfl⟩
      have : f 1 = 0 := e.le (show ι (f 1) ∈ A from (rA f hf).symm ▸ hf)
      rw [← rA f hf, this]; simp
    · exact fun y => e.ge Submodule.mem_top
  have eq : ∀ g y, S (ι (τ.π (t g) y)) = rt g (S (ι y)) := fun g y => by rw [eι, a4 _ _ (all y)]
  have wm : HasWhittakerModel ψ ⟨τ.V, τ.π.comp t⟩ 𝒲 := ⟨h, S ∘ₗ ι, by
    rw [← LinearMap.ker_eq_bot]
    refine (ir.2 _ fun g y hy => (eq g y).trans (by rw [show S (ι y) = 0 from hy]; rfl)).resolve_right fun e =>
      h.1.2.1 (a3 ▸ eq_bot_iff.2 ?_)
    rintro _ ⟨f, hf, rfl⟩
    rw [← rA f hf]; exact e.ge (Submodule.mem_top (x := f 1)), by
    rw [← a3]; ext W
    exact ⟨by rintro ⟨y, rfl⟩; exact ⟨_, all y, rfl⟩, by rintro ⟨f, hf, rfl⟩; exact ⟨f 1, congrArg S (rA f hf)⟩⟩, eq⟩
  obtain ⟨D, τ', r', 𝒲₀, ⟨b1, b2, b3, -, ⟨T, c1, c2, c3⟩, -⟩, ⟨β, π, ρ, g, e, gρ, s, -, e'⟩, -⟩ :=
    p3 n _ _ wm ⟨τ, .refl _ _, fun _ _ => rfl⟩
  refine ⟨D.lam, τ', r', _, L _ 𝒲₀, dat_of P b1 b2 ?_, b3, ?_⟩
  · obtain ⟨U, -, b', c'⟩ := wm.2
    obtain ⟨s, hs⟩ := T.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 c1)
    have hs : ∀ y, s (T y) = y := LinearMap.congr_fun hs
    refine ⟨LinearMap.range T, U ∘ₗ s, by rintro _ ⟨y, rfl⟩; exact c2 y, by rintro g _ ⟨y, rfl⟩; exact ⟨_, c3 g y⟩,
      SetLike.coe_injective ?_, by rintro g _ ⟨y, rfl⟩; rw [← c3]; simp only [LinearMap.comp_apply, hs, c']⟩
    rw [← b']; ext W
    exact ⟨by rintro ⟨_, ⟨y, rfl⟩, rfl⟩; exact ⟨y, by simp [hs]⟩, by rintro ⟨y, rfl⟩; exact ⟨_, ⟨y, rfl⟩, by simp [hs]⟩⟩
  · rw [← e', supp W P β π 0 ρ g gρ s, ← sum_lst_eq_tot_add_dualP, ← e, List.sum_ofFn]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by rw [rec_tw W P (g i)]; simp [twP, tw1, twistIrr_zero]
end
omit W P in
theorem symplecticFunctoriality_of_clauses (A : AutomorphicLFunctionHypotheses) (w : WaldspurgerTemperedEmbedding) (ro : RodierHeredity) (mu : GenericEqFullInducedSymplectic) : SymplecticFunctorialityClauses → CKPSSGenericSymplecticFunctoriality :=
  fun ⟨_, LL, l, a, b, c, d, p3, p4, t4⟩ => ⟨LL, up_of A l c a, down_of A l c b, d,
    fun K S0 n ψ m σ v 𝒲 hn c g h => std_of (x := pt K v) (L := fun n => LL K v n (locPsi ψ v)) A.W A.G.loc
      (p3 K S0 ψ v) w ro mu (lp_good ψ v).1 (lp_good ψ v).2 (p4 K S0 ψ v) h.1
      fun ρ D Y r 𝒲₀ => t4 K S0 n ψ m σ v ρ 𝒲 D Y r 𝒲₀ hn c g h,
    fun K S0 _ ψ _ _ v _ _ _ _ h => exists_datum_of_discreteSeries (x := pt K v) (L := fun n => LL K v n (locPsi ψ v)) A.W A.G.loc
      (p3 K S0 ψ v) h.1⟩
end AutomorphicRepresentationsGL.Sp
