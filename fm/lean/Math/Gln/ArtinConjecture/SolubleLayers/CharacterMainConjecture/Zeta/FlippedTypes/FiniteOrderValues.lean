import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.FlippedTypes.Statement
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.UniformLimit
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.Limit
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.FlippedTypes.FiniteOrderSequences
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.MixedTypes.Points

namespace ArtinSoluble.C.Mix
open Z PadicHodge Zeta Filter Topology
variable {p : ℕ} [Fact p.Prime] {B : Base p} {t : Typ B} {K : LimitField p} {S T : Set (Place p)} {fr : Frame t K} {z : P.Roots p}
  {W : Type} [CommRing W] [IsDomain W] [Algebra ℤ_[p] W] [Algebra W (𝕌 p)] [Coef p W] [CA.IsCNL W] [PComplete p W]

theorem Frame.exists_isStar (fr : Frame t K) (z : P.Roots p) {χ : Twist K} (h : ∀ i, ∃ j : ℕ, P.wt (fr.loc χ i) (fr.s i) = -j) :
    ∃ c, fr.IsStar z χ c := by
  choose c k _ using fun i => AtZero.adjust fr i z (h i).choose_spec ⊤ (fun _ _ => trivial) 0 (by simp)
  exact ⟨c, fun i => (k i).1, fun i => (k i).2⟩

theorem exists_algSeq (fixed : IsFixedField K.toSubgroup) (hT : IsLevel K T) {χ : Twist K} (hχ : IsPt T χ) {χ₀ k}
    (a : IsAlg B (fixedGrp K) χ₀ k) {n : ℕ} (hn : 0 < n) (e : ∀ g, ((χ g : Qp p) : ℂ_[p]) ^ n = χ₀ (toAbsoluteGalois p g) ^ n) :
    ∃ S' χ', IsAlgSeq B T χ k S' χ' := by
  obtain ⟨S, hS⟩ := (AtZero.fieldSeq fixed).exists_setSeq hT.1
  obtain ⟨f, cf, ef⟩ := AtZero.exists_hom fixed (AtZero.isChar a)
  have f0 := fun g => ((Group.isUnit g).map f).ne_zero
  let ξ : K.toSubgroup →* ℂ_[p] := ⟨⟨fun g => P.toPadicComplex₂ (χ g).1 / f g, by simp⟩, fun _ _ => by simp [mul_div_mul_comm]⟩
  have pw : ∀ g, ξ g ^ n = 1 := fun g => (div_pow _ _ _).trans ((div_eq_one_iff_eq (pow_ne_zero _ (f0 g))).2 (ef g ▸ e g))
  have c : Continuous ξ := (AtZero.iso.continuous.comp (Units.continuous_val.comp χ.continuous)).div cf f0
  obtain ⟨ξ', ch, q⟩ := exists_charSeq (S := .univ) (S' := fun _ => .univ) ξ
    ((IsLocallyConstant.iff_eventually_eq _).2 fun g => AtZero.root_eq hn (.of_forall pw) (c.tendsto g)) (by simp [UnrOut]) (AtZero.fieldSeq fixed) (by simp [IsSetSeq])
  exact ⟨S, _, AtZero.algSeq fixed hT hS hχ a hn pw ch q fun g => by rw [← ef]; exact div_mul_cancel₀ _ (f0 g)⟩

theorem Frame.IsZeta.at_zero {u d} {F : fr.Form T W} (h : fr.IsZeta z u d F) (hu : IsWtUnit u) (ht : t.Good) (U : ValUniform t)
    (hz : t.IsZero K T (t.zero K T)) (hK : t.Over K) (fixed : IsFixedField K.toSubgroup) (hT : IsLevel K T) (et : (etale t T).Nonempty)
    {χ : Twist K} (hχ : IsPt T χ) (fin : IsOfFinOrder χ) (hd : ev T W χ d ≠ 0) {c} (hc : fr.IsSen (up χ) c) :
    Mix.val F χ c = algebraMap ℂ_[p] _ (u 0) * ev T W χ d * t.zero K T fun g => up χ g := by
  have hG := AtZero.fieldSeq fixed
  have op := FixedSeq.isOpen_comap fixed
  have le : fixedGrp K ≤ t.k := fun g m => by simpa using hK _ m
  have ch := hχ.isCh hT fin
  obtain ⟨S, hS⟩ := hG.exists_setSeq hT.1
  obtain ⟨ξ, fi, e⟩ := Zero.exists_fin ch
  have eξ : ∀ g, ξ g = P.toPadicComplex₂ (χ g).1 := fun g => (algebraMap ℂ_[p] (𝕌 p)).injective (e g)
  obtain ⟨ξ', ch', q⟩ := exists_charSeq ξ fi.lc fi.unr hG hS
  obtain ⟨-, N, N0, st, -⟩ := LimitFieldCharacters.char_steps hG hS ht fi q
  obtain ⟨_, _, -, ne⟩ := LimitFieldCharacters.exists_etale hG hS ht hK hT (Set.not_subset.2 et)
  obtain ⟨η, hη, eη, w⟩ := AtZero.exists_eta fixed fr ht hK hT
  obtain ⟨J, c', top, star, lim, ld⟩ := AtZero.exists_seq fr z hT hχ fin hη w hc F
  have u0 := fun k => norm_ne_zero_iff.1 (ne_zero_of_eq_one (hu.norm k))
  have lu : Tendsto (fun j : ℕ => u ((j.factorial : ℤ) • t.Φ.indicator 1)) atTop (𝓝 (u 0)) := by
    generalize t.Φ.indicator (1 : GQ → ℤ) = k
    have : ∀ n : ℕ, u (n • k) = (u k / u 0) ^ n * u 0 := fun n => by
      induction n with
      | zero => simp
      | succ n ih => rw [succ_nsmul, eq_div_of_mul_eq (u0 0) (hu.add _ _), ih]; ring
    simpa only [natCast_zsmul, this, one_mul] using (Rec.tendsto_pow_factorial (x := u k / u 0) (by simp [hu.norm])).mul_const (u 0)
  suffices (t.zero K T fun g => Mix.up χ g) = algebraMap ℂ_[p] _ (u 0)⁻¹ * (Mix.val F χ c / ev T W χ d) by
    have n := (map_ne_zero (algebraMap ℂ_[p] (𝕌 p))).2 (u0 0)
    rw [this, map_inv₀]; field_simp
  simp only [← e]
  refine (hz.val ξ _ S ξ' fi hG hS q).unique (.of_approx fun ε ε0 => ?_)
  obtain ⟨j, near, d0, un⟩ := ((Metric.tendsto_nhds.1 ((((continuous_algebraMap ℂ_[p] (𝕌 p)).tendsto _).comp ((lu.inv₀ (u0 0)).comp top)).mul
    (lim.div (ld d) hd)) ε ε0).and (((ld d).eventually_ne hd).and (top.eventually (U (fixedGrp K).index N N0 ε ε0)))).exists
  refine ⟨fun m => t.valSeq (fixedGrp K) (S m) (ξ' m) (J j), _, ?_, (dist_eq_norm' _ _).ge.trans near.le, ?_⟩
  swap
  · filter_upwards [LimitFieldCharacters.ae_lev hG hS hT, ne, ch', st.step] with m lv ne ch st
    rw [norm_sub_rev]; exact un _ op le rfl _ lv (Set.not_subset.2 ⟨_, ne.1 0⟩) _ ch st
  have pt := AtZero.isPt_mul hχ hη (J j).factorial
  have pos := (J j).factorial_ne_zero
  obtain ⟨n, n0, pw⟩ := PointsOnArcs.fin_iff.1 fin
  refine ((Ultra.HasLim.const _).mul (h.val _ _ S _ _ pt (fun g => ?_) (AtZero.algSeq fixed hT hS pt ((ht.isEta.alg.res le op).zpow (J j).factorial) n0
    (fun g => by rw [eξ, ← map_pow, ← Units.val_pow_eq_pow_val, pw]; simp) (ch'.mono fun _ h => ⟨h.1, h.2, h.3, by simp⟩) q fun g => by simp [eξ, eη])
    (star j) d0 ?_)).congr (.of_forall fun m => ?_)
  · by_cases m : g ∈ t.Φ <;> simp [m, Nat.one_le_iff_ne_zero, pos]
  · have := ht.conj_mem 1
    rw [mul_one] at this
    by_cases m : 1 ∈ t.Φ <;> simp [m, this, pos]
  · simp only [Pi.smul_apply, Set.indicator_of_notMem (AtZero.off fr _ ht hK)]
    simp [u0, Typ.valSeq]

end ArtinSoluble.C.Mix
