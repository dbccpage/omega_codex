import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyThree.Part19.Part30
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyThree.Part19.Part14
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyThree.Part19.Part49

noncomputable section
namespace ProPGrothendieck.CurveTowers.W
open Filter IntermediateField ProPGrothendieck.CurveTowers.F Multiplicative ProPGrothendieck.CurveTowers.T ProPGrothendieck.CurveTowers.T.K Topology Subgroup
open ProPGrothendieck.CurveTowers.A.P (Su DistinguishedElements)
open AbsoluteGrothendieck.L0 (Qb)
theorem exists_classes_at_circle (lu : SmoothLayersFormModPower) (fn : NormFormsOnRadicialLayer) (lg : UnramifiedClassesPairing) (k2 : K2) {p : ℕ} [hp : Fact p.Prime] {Y : Su p} {γ r : ℕ} {S : CuspidalExtension.ProPSurfaceGroup p γ (r + 1) Y.Q} {t} (re : RetractsOnUnramifiedPart S t) {τ : (⊤ : Subgroup Y.Q) →* Multiplicative ℤ_[p]} (rτ : HasUnitResiduesAt S ∅ τ) (un : ∃ d, t d.1 = 1 ∧ IsUnit (τ d).toAdd)
    (l : Lw Y) (ba : t.range ≤ l.U) (rθ : HasUnitResiduesAt S ∅ l.τ) (nm : NormCongruentModulo τ l.τ p) {o} (ko : l.K ≤ Kf S l.U {o} 0) {C} (ix' : l.U.toSubgroup.index = p ^ C) : Function.Surjective l.τ ∧ ∃ V₀ : OpenSubgroup Y.Q, t.ker ≤ V₀ ∧
      ∀ (T : BranchedGaloisCover (Qb p) Y.Q) (w : AbsoluteValue T.KK ℝ) (D : Derivation (Qb p) T.KK T.KK) (ζ : ℕ → Qb p) X X₀ u, IsNonarchimedean w → (∀ c : Qb p, w (algebraMap _ _ c) = ‖c‖) → (∀ m, IsPrimitiveRoot (ζ m) (p ^ m) ∧ ζ (m + 1) ^ p = ζ m) →
        IsSmoothWithCoordinate w ((D X₀)⁻¹ • D) (fx _ T.af ⊤) X₀ → X ∈ fx (Qb p) T.af l.U → D X ≠ 0 → w X₀ = 1 → w X = 1 → HasSameLeadingTerm₂ w (X ^ p ^ C) X₀ → DistinguishedElements T w ⊆ V₀ → (∀ b, SubgroupPairCondition₂ (DistinguishedElements T w) (B.CharacterLevelSubgroup₂ l.τ b) ⊤) →
        (∀ e : V₀.toSubgroup →* Multiplicative ℤ_[p], Continuous e → (∀ q (d : V₀.toSubgroup), d = cu S 0 q → (p : ℤ_[p]) ∣ (e d).toAdd - u) → IsLeadApproximation T w D ζ e (D X₀ / X₀) (w (D X₀ / X₀))) →
        ∃ V ≤ l.U, ∃ (t : l.U.toSubgroup) (e ω : _) (e' : V.toSubgroup →* Multiplicative ℤ_[p]), DistinguishedElements T w ∩ l.U ⊆ V ∧ t.1 ∈ DistinguishedElements T w ∧ l.τ t = ofAdd 1 ∧ l.IsNormCompatibleCuspidalFamily V t e ω ∧ (∀ d, (e' d).toAdd = e 0 d) ∧ IsLeadApproximation T w ((D X)⁻¹ • D) ζ e' X⁻¹ 1 := by
  obtain ⟨B, K, θ, _, _, kθ, _⟩ := l
  obtain ⟨s₀, σ, ks, σt, cs, lg⟩ := lg p Y _ r S t re ⊤ τ le_top rτ un
  replace lg := lg B le_top θ ⟨σ, ba σt⟩ rfl rθ nm
  let V₀ : OpenSubgroup Y.Q := ⟨_, CurveTowers.T.B.isOpen_Lk (U := ⊤) ks.2.1 1⟩
  have mV : ∀ d, d ∈ V₀ ↔ (p : ℤ_[p]) ^ 1 ∣ (s₀ ⟨d, trivial⟩).toAdd := fun d => (CurveTowers.T.B.mem_Lk_iff _ 1 d).trans ⟨fun o => o.2, fun o => ⟨_, o⟩⟩
  have iV : t.ker ≤ V₀ := fun d m => (mV d).2 (by simp [ks.2.2 ⟨d, trivial⟩ m])
  let V₁ : OpenSubgroup Y.Q := ⟨_, CurveTowers.T.B.isOpen_Lk lg.2.1.1.2.1 1⟩
  have e1 : V₁ = B ⊓ V₀ := OpenSubgroup.ext fun d => (CurveTowers.T.B.mem_Lk_iff _ 1 d).trans (exists_prop.trans (and_congr_right fun _ => (mV d).symm))
  have sj : Function.Surjective θ := by
    by_contra n
    exact lg.2.2.2 ⟨0, ⟨fun d m => (CurveTowers.T.B.mem_Lk_iff _ 1 d).2 ⟨rθ.1.1 m, by rw [lg.2.1.1.2.2 _ m]; simp⟩, ⟨continuousOn_const, by simp⟩, by simp⟩, fun d _ => by simpa using by_contra fun o => n (padicHom_surjective_of_not_dvd kθ.2.1 o)⟩
  refine ⟨sj, V₀, iV, fun T w D ζ X X₀ u nw cw z sw sX d1 wX x1 rX ir oH hu => ?_⟩
  have X0 : X₀ ≠ 0 := w.pos_iff.1 (wX ▸ one_pos)
  have w1 := (absoluteValue_prime_pos_le_half cw).2.trans_lt two_inv_lt_one
  have d0 : D X₀ ≠ 0 := right_ne_zero_of_mul sw.2.2.2.1
  have dd : (D X₀ / D X) • (D X₀)⁻¹ • D = (D X)⁻¹ • D := by rw [smul_smul]; congr 1; field_simp
  obtain ⟨⟨I, I1, I2, -⟩, -, I4, -⟩ := lu p Y T w _ ζ ⊤ _ nw cw z sw
  obtain ⟨T₀, t1, t2⟩ := exists_mem_padicHom_eq_of_isClosed kθ.2.1 I2 1 fun b => by
    obtain ⟨y, q⟩ := sj (ofAdd 1)
    obtain ⟨d, i, m⟩ := oH b y trivial
    obtain ⟨m, k⟩ := (CurveTowers.T.B.mem_Lk_iff _ b _).1 m
    have dB : d ∈ B.toSubgroup := by simpa using mul_mem (inv_mem m) y.2
    exact ⟨⟨d, dB⟩, I1.ge i, by rwa [show (⟨_, m⟩ : B.toSubgroup) = y * (⟨d, dB⟩ : B.toSubgroup)⁻¹ from rfl, map_mul, map_inv, q, toAdd_mul, toAdd_inv, ← sub_eq_add_neg] at k⟩
  have IV : DistinguishedElements T w ∩ B ⊆ V₁ := fun d m => e1.ge ⟨m.2, ir m.1⟩
  obtain ⟨φ, hφ⟩ : ∃ φ : ℕ, ∀ x, o * S.c 0 (ofAdd x) * o⁻¹ ∈ B ↔ (p : ℤ_[p]) ^ φ ∣ x := kf_ex o
  obtain ⟨ε, ω, nc, rs, -⟩ := k2 p Y _ r S t re ⟨B, Kf S B {o} 0, θ, 0, 0, ⟨(filledKernel_le_and_normal re.1).1, kθ.2.1, fun d m => rθ.1.2.2 d (filledKernel_le_of_subset (Finset.empty_subset _) m)⟩, isClosed_topologicalClosure _, (filledKernel_le_and_normal re.1).2⟩ _ _ o φ _ u T₀ lg le_rfl hφ rfl t2 (IV ⟨I1.le t1, T₀.2⟩)
  have l0 : V₁.toSubgroup ≤ CurveTowers.T.B.CharacterLevelSubgroup₂ θ 0 ⊓ V₁.toSubgroup := fun d m => ⟨(CurveTowers.T.B.mem_Lk_iff _ 0 d).2 ⟨(e1.le m).1, by simp⟩, m⟩
  let ε' : V₁.toSubgroup →* Multiplicative ℤ_[p] := .mk' (fun d => ofAdd (ε 0 d)) fun a b => (nc 0).1.2.1.2 _ (l0 a.2) _ (l0 b.2)
  have cε : Continuous ε' := continuousOn_iff_continuous_domRestrict.1 ((nc 0).1.2.1.1.mono l0)
  obtain ⟨ix, ē, ē1, ē2, ē3⟩ := nm_cu S (U := V₀) ⟨fun d m q => (mV _).2 (by
      show _ ∣ (s₀ (⟨q, trivial⟩ * ⟨d, trivial⟩ * ⟨q, trivial⟩⁻¹)).toAdd
      rw [s₀.map_mul, s₀.map_mul, s₀.map_inv, mul_inv_cancel_comm]; exact (mV d).1 m)⟩
    (fun y => (mV _).2 (by simp [cs.2.1.1.2.2 ⟨S.c 0 y, trivial⟩ (le_topologicalClosure _ (subset_closure ⟨trivial, 0, 1, y, by simp [CuspIsIndexedIn], by simp⟩))])) (fun q => ⟨t q, ba ⟨q, rfl⟩, iV (by simp [re.2.1.2.1])⟩) e1 hφ ε'
    ⟨fun d m => ((nc 0).1.1 m).2, cε, fun d m => (nc 0).1.2.2 _ m⟩ fun b m d k => k ▸ rs b m
  obtain ⟨ν, -, lν, ν1⟩ := (fn p Y T w _ ζ V₀ X₀ nw cw z ((I4 V₀ le_top).2 fun d m => ir m.1) V₁ C X ē ε' X₀⁻¹ (fun d m => (e1.le m).2) (fun y m => (oH 0 y trivial).imp fun d k => ⟨k.1, e1.ge ⟨map_subtype_le _ k.2, V₀.toSubgroup.mul_mem m (V₀.toSubgroup.inv_mem (ir k.1))⟩⟩)
    (ix.trans ix') ((tower_mem_fixedField_iff T _ _).2 fun d m => (tower_mem_fixedField_iff T _ _).1 sX d (e1.le m).1) (rX.trans_eq wX)).2.2 cε ē2 (by
      convert w_sc (hu ē ē1 ē3) (inv_ne_zero d0) using 1 <;> simp only [Derivation.smul_apply, ← map_mul, smul_eq_mul]
      exacts [by field_simp, by simp [wX]])
  refine ⟨V₁, fun d m => (e1.le m).1, T₀, ε, ω, ε', IV, I1.le t1, t2,
      fun k => ⟨⟨ko.trans (nc k).1.1, (nc k).1.2.1, fun d m => (nc k).1.2.2 d (ko m)⟩, ⟨ko.trans (nc k).2.1.1, (nc k).2.1.2.1, fun d m => (nc k).2.1.2.2 d (ko m)⟩, (nc k).2.2⟩, fun _ => rfl, ?_⟩
  have := w_sc lν (div_ne_zero d0 d1)
  rw [dd, ← map_mul, mul_left_comm, show D X₀ / D X * ((D X₀)⁻¹ • D) X = 1 by rw [Derivation.smul_apply, smul_eq_mul]; field_simp, mul_one, map_one] at this
  refine ⟨this.1, this.2.mono fun m a y k => sub_add_sub_cancel _ ν X⁻¹ ▸ et_alt nw (a y k) (abv_sub_lt_one_of_pow_near_same nw w1 (by simp [wX]) ν1 ?_)⟩
  rw [inv_pow, inv_sub_inv (pow_ne_zero _ (w.pos_iff.1 (x1 ▸ one_pos))) X0, map_div₀, w.map_sub]
  simpa [x1, wX, HasSameLeadingTerm₂] using rX
end ProPGrothendieck.CurveTowers.W
