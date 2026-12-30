import Gln.ArtinConjecture.AllFields.EveryField.Operators.ConstantTermRatio.TestFunction
import Gln.ArtinConjecture.AllFields.EveryField.Operators.ConstantTermRatio.TermRules
import Gln.ArtinConjecture.AllFields.EveryField.Operators.ConstantTermRatio.SmoothSetDistribution
import Gln.ArtinConjecture.AllFields.EveryField.Operators.ConstantTermRatio.WittLinearity
import Gln.ArtinConjecture.AllFields.EveryField.Operators.WittRing
noncomputable section
open scoped Classical ArtinAllFields.EF.Op.LocalMeasure
open Matrix Filter Topology Function IsLocalRing
namespace ArtinAllFields.EF.Op.InvariantMeasures₂
open ArtinSoluble (PComplete IsFiniteZpModule)
open ArtinSoluble.L ArtinSoluble.L.Loc ArtinSoluble.L.Vec
open ArtinSoluble.C.Rec (Pole)
variable {p : ℕ} [Fact p.Prime] [Fact (7 ≤ p)] {𝔈 : Curve p} {K : PField p} [FiniteDimensional ℚ_[p] K] (F : Model 𝔈 K) (s : Bool) {a b : ℕ}
  [NeZero a] [NeZero b] {G : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] {E : Edge p G} {S : Site K E}

omit [Fact (7 ≤ p)] in
theorem eventually_far_of_farTwistsOfWeight (hS : S.IsUniv) {w} {Q : Chars G ℂ_[p] → Prop} (h : ∀ᶠ y in ConstantTermRatio.farTwistsOfWeight 𝔈 S w, Q y.2) : ∀ᶠ y in S.far 𝔈 ℂ_[p], integerWeights y.1.χ = w → Q y.2 := by
  refine hS.eventually_far.2 (eventually_far.2 fun j => (eventually_far.1 (hS.eventually_far.1 (eventually_inf_principal.1 h)) j).imp fun n h x le f δ l e => ?_)
  have eq (u : Kˣ) (o : ‖u.val‖ = 1) : δ.comp S.π u = x.χ u := Units.ext (l u o)
  have al := isAlg_of_wt (χ := δ.comp S.π) fun σ => (wt_congr ((LocalCharacterWeights.eventually_norm p K).mono eq) σ).trans (f.isAlg σ)
  refine h ⟨x.n, x.η, δ.comp S.π⟩ le ⟨f.even, al.1, fun u o => .trans ?_ (f.sm_eq u o), fun u o => by dsimp only; rw [eq u o]; exact f.pro u o⟩ δ (fun _ _ => rfl) ⟨rfl, al.1, al.2.trans e⟩
  have lt := o.trans_lt (pow_lt_one₀ (by positivity) (inv_lt_one_of_one_lt₀ (mod_cast (Fact.out : p.Prime).one_lt)) j.succ_ne_zero)
  have := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (x := u.val - 1) (y := 1) (by rw [norm_one]; exact lt.ne)
  rw [sub_add_cancel, norm_one, max_eq_right lt.le] at this
  dsimp only
  rw [ConstantTermRatio.smoothPart_apply, ConstantTermRatio.smoothPart_apply, al.2, eq u this]

omit [Fact (7 ≤ p)] [NeZero a] [NeZero b] in
theorem exists_splits {Φ : GL (Fin (a + b)) K → ℂ_[p]} (cc : IsCc Φ) (inv : RadInv Φ) : ∃ (I : Type) (_ : Fintype I) (Φ₁ : I → _) (Φ₂ : _), ConstantTermRatio.Splits Φ Φ₁ Φ₂ := by
  have h := ConstantTermRatio.OneFunction.isSch_parabolicConstantTerm ⟨cc.1, cc.2, Set.subset_univ _⟩
  have k := LocalMeasure.isSchwartz_curry h
  let φ x y := ConstantTermRatio.parabolicConstantTerm Φ (x, y)
  have : Fintype (Set.range φ) := by
    let _ : TopologicalSpace (GL (Fin b) K → ℂ_[p]) := ⊥
    have : DiscreteTopology (GL (Fin b) K → ℂ_[p]) := ⟨rfl⟩
    exact (k.2.isCompact_range k.1.continuous).finite_of_discrete.fintype
  refine ⟨Set.range φ, this, _, Subtype.val, cc, inv, fun i => ConstantTermRatio.cc_comp (f := φ) ⟨k.1, k.2⟩ (fun ψ => if i.1 = ψ ∧ ψ ≠ 0 then 1 else 0) (by simp), ?_, fun l => ?_⟩
  · rintro ⟨_, x, rfl⟩; exact ⟨(LocalMeasure.isSchwartz_prodMk_right h x).1, (LocalMeasure.isSchwartz_prodMk_right h x).2⟩
  rw [Fintype.sum_eq_single ⟨φ l.1, _, rfl⟩ fun i n => by rw [if_neg fun e => n (Subtype.ext e.1), zero_mul]]
  show φ l.1 l.2 = _
  by_cases z : φ l.1 = 0 <;> simp [z]

open ConstantTermRatio in
theorem val_mem (hS : S.IsUniv) {U : Set (GL (Fin (a + b)) K)} (t : Kron.IsTest .univ U) (inv : RadInv (· ∈ U)) :
    ∃ w, ∀ᶠ y in S.far 𝔈 ℂ_[p], integerWeights y.1.χ = w →
      (fun α => E.val (Witt p).subtype (meas F s S (Witt p) α U) y.2) ∈ Submodule.span ℂ_[p] {t | ∃ t', IsTerm (a := a) (b := b) F s t t'} := by
  let w (σ : Emb p K) : ℤ := if side σ = s then a + b else 0
  set M := Submodule.span ℂ_[p] {t | ∃ t', IsTerm (a := a) (b := b) F s t t'}
  refine ⟨w, eventually_far_of_farTwistsOfWeight hS (Q := fun δ => (fun α => E.val (Witt p).subtype (meas F s S (Witt p) α U) δ) ∈ M) ?_⟩
  let V z := (· * cen (a + b) F z) ⁻¹' U
  have tV z : Kron.IsTest .univ (V z) := LocalMeasure.test_homeo t (.mulRight _)
  have cc {U : Set (GL (Fin (a + b)) K)} (t : Kron.IsTest .univ U) : IsCc fun x => if x ∈ U then (1 : Witt p) else 0 := ⟨(Cx.Lc.IsSch.ite t _).1, (Cx.Lc.IsSch.ite t _).2⟩
  let H : Subgroup (Z2 p)ˣ := ⟨⟨⟨{z | ∀ u, V (u * z) = V u}, fun h k u => by rw [← mul_assoc, k, h]⟩, fun u => by rw [mul_one]⟩, fun h u => by rw [← h (u * _), inv_mul_cancel_right]⟩
  have o : IsOpen (H : Set (Z2 p)ˣ) := H.isOpen_of_mem_nhds <| (W.cc_fixed (cc t) _ (OneFunction.cont_cen F _)).mono fun z h u => Set.ext fun x => by
    simpa [V, ← mul_assoc] using congrArg (· = 1) (h (x * cen _ F u))
  have := H.quotient_finite_of_isOpen o
  have := Fintype.ofFinite (_ ⧸ H)
  have eq {z u : (Z2 p)ˣ} (e : (z : _ ⧸ H) = u) : V u = V z := by simpa using QuotientGroup.eq.1 e z
  obtain ⟨Λ, _, _, _, _, _, _, _, ι, hι, hw, root⟩ := W.exists_ring p (Monoid.exponent (_ ⧸ H))
  have := hι.inj.isDomain ι
  have : HasEnoughRootsOfUnity Λ (Monoid.exponent (_ ⧸ H)) := ⟨root, inferInstance⟩
  have : Agree p Λ := ⟨fun x y e => hι.inj (by rw [hι.z2, hw]; exact e)⟩
  let v (δ : Chars G ℂ_[p]) (q : _ ⧸ H) α := E.val (Witt p).subtype (meas F s S (Witt p) α (V q.out)) δ
  have key (χ : _ ⧸ H →* Λˣ) : ∀ᶠ y in farTwistsOfWeight 𝔈 S w, ∑ q, ι (χ q) • v y.2 q ∈ M := by
    have n : HasNebentypus₃ F (χ.comp (QuotientGroup.mk' H)) _ := ⟨W.cc_comb (algebraMap _ Λ) (fun q => (χ q).val) fun q => cc (tV q.out), fun z x => by
      rw [Finset.mul_sum]
      refine Fintype.sum_equiv (.mulLeft (z : _ ⧸ H)) _ _ fun q => ?_
      rw [eq (z := z * q.out) (u := (Equiv.mulLeft (z : _ ⧸ H) q).out) (by simp), W.cen_comm]
      simp [V, mul_assoc]⟩
    have g := (gives_of (s := s) (w := w) (j := 0) (𝒱 := triv _) (l := 1) S hι (by exact (LocalMeasure.smooth_mk ⟨H, o⟩).comp χ) rfl (sub_zero _).symm (vecs F _) (fun f _ α => by
      rw [one_mul, ← (isMeas F s _ S Λ).eq]
      exact adic_eq_integ ((isMeas F s _ S Λ).dist α) ((LocalMeasure.mem_lat_triv.1 f.2).comp (algebraMap Λ (E.𝔸 Λ)) (map_zero _))) (by simp [w]) n).2
    obtain ⟨_, _, _, _, sp⟩ := exists_splits (cc_comp n.1 ι ι.map_zero) fun m i x => by simp only [V, Set.mem_preimage, mul_assoc, show ∀ g, (_ ∈ U) = (g ∈ U) from inv m i]
    choose c nl using fun q : _ ⧸ H => (isMeas F s (a + b) S (Witt p)).null (V q.out)
    filter_upwards [g, farTwistsOfWeight_spec 𝔈 S w, of_near (CoefficientExtension₂.val_lin hι.pt .univ (fun q => (χ q).val) fun q => Edge.null_map (algebraMap _ Λ) E.isHom_id (nl q)),
      of_near (eventually_all.2 fun q => E.val_map_uniform hι.pt E.isHom_id (algebraMap (Witt p) Λ) (c q))] with y g ⟨_, al, wt⟩ lin map
    have : ∑ q, ι (χ q) • v y.2 q = _ := funext fun α => .trans (by
      simp only [Finset.sum_apply, Pi.smul_apply] at lin ⊢
      rw [one_mul, W.mv_comb F s S _ fun q : _ ⧸ H => cc (tV q.out)]
      simp only [mv, mu, pow_zero, map_one, one_smul, apply_ite (algebraMap (Witt p) (E.𝔸 (Witt p))), map_zero, adic_ite ((isMeas F s _ S (Witt p)).dist α) (tV _), mul_one]
      rw [lin]
      refine Fintype.sum_congr _ _ fun q => (nl q).1.elim fun m o => ?_
      rw [map q m _ (o α), show ι.comp (algebraMap (Witt p) Λ) = (Witt p).subtype from RingHom.ext hw]; rfl) (g α)
    rw [this, lower_zero]
    exact M.smul_mem _ (Submodule.subset_span ⟨_, sp.isTerm ((posOn_iff F s).2 ⟨al, by simp [wt, w]⟩) (by simp [wt, w]) _⟩)
  filter_upwards [eventually_all.2 key] with y h
  let _ := Module.compHom (_ ⧸ M) ι
  obtain ⟨n, ne, e⟩ := W.torsion_of_chars (Λ := Λ) (fun q => M.mkQ (v y.2 q)) fun χ => (map_sum M.mkQ _ _).symm.trans ((Submodule.Quotient.mk_eq_zero M).2 (h χ))
  rw [← Nat.cast_smul_eq_nsmul ℂ_[p], smul_eq_zero_iff_right (Nat.cast_ne_zero.2 ne)] at e
  rw [← show V (1 : _ ⧸ H).out = U from (eq (z := 1) (by simp)).trans (by simp [V])]
  exact (Submodule.Quotient.mk_eq_zero M).1 e

end ArtinAllFields.EF.Op.InvariantMeasures₂
