import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.FlippedTypes.ZetaForm.Limit
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.FlippedTypes.ZetaForm.LocalFactors
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.FlippedTypes.Coinvariants
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.FlippedTypes.FiniteOrderValues
noncomputable section
namespace ArtinSoluble.C.Zeta.Flip.Join
open Z Mix Filter Ultra
open PadicHodge (Qp Γ)
variable {p : ℕ} [Fact p.Prime] {B : Base p} {t : Typ B} {star : Bool} {K : LimitField p} {T : Set (Place p)}
variable {W : Type} [CommRing W] [IsDomain W] [Algebra ℤ_[p] W] [Algebra W (𝕌 p)] [CA.IsCNL W] [PComplete p W] [Coef p W]

theorem cyc_eq (g : GQ) : ArtinSoluble.C.cyc p g = algebraMap ℚ_[p] ℂ_[p] (ArtinSoluble.eps p (ofAbsGaloisRat p g) : ℤ_[p]) := by
  have : UniformContinuousConstSMul ℤ_[p] (Qp p) := ⟨fun c => uniformContinuous_const_smul (c : ℚ_[p])⟩
  conv_lhs => rw [← toAbsGaloisRat_ofAbsGaloisRat (p := p) g, ArtinSoluble.C.cyc]
  rw [← UniformSpace.Completion.coe_one, ← UniformSpace.Completion.coe_smul, ← Algebra.algebraMap_eq_smul_one]
  rfl

variable (B) in
theorem eps_toC_gal (g : GQ) {L : Leg p} (s) : L.A.eps.toC (L.A.gal s) = algebraMap ℚ_[p] ℂ_[p] (ArtinSoluble.eps p (B.dec g s) : ℤ_[p]) := by
  change algebraMap (Qp p) ℂ_[p] (L.A.eps _).1 = _
  rw [L.A.eps_gal, B.eps_dec]; rfl

theorem exists_eta (ht : t.Good) (hK : t.Over K) (hT : IsLevel K T) : ∃ χ : Twist K, IsPt T χ ∧ ∀ g, ((χ g : Qp p) : ℂ_[p]) = t.eta (toAbsoluteGalois p g) := by
  have h := ht.isEta
  obtain ⟨μ, e, -⟩ := h.alg.wt
  replace e : ∀ g : K.toSubgroup, algebraMap _ ℂ_[p] (μ (toAbsoluteGalois p g)).1 = t.eta (toAbsoluteGalois p g) := fun g => e _ (hK _ g.2)
  have i := algebraMap_isometry (Qp p) ℂ_[p]
  refine ⟨⟨.mk' (fun g => μ (toAbsoluteGalois p g)) fun a b => Units.ext (i.injective ?_), Units.isEmbedding_val₀.continuous_iff.2 (i.comp_continuous_iff.1 ?_)⟩,
    ⟨fun w n g hg => Units.ext (i.injective ((e g).trans (Eq.trans ?_ (map_one _).symm))), fun g => ?_⟩, e⟩
  · rw [Units.val_mul, map_mul, e, e, e, ← h.char.mul _ (hK _ a.2) _ (hK _ b.2), ← map_mul]; rfl
  · exact (h.char.cont.comp_continuous ((map_continuous (toAbsoluteGalois p)).comp continuous_subtype_val) fun g : K.toSubgroup => hK _ g.2).congr fun g => (e g).symm
  · by_cases f : w.IsFixed
    · obtain ⟨v, c, -, -, b, -⟩ := f.exists_qPlace
      exact h.char.unr v (fun k => n (hT.pPlaces_subset (c.trans (congrArg _ k)))) _ (hK _ g.2) (b.1 hg)
    · rw [Place.IsMoving.toAbsoluteGalois_eq_one_of_mem_inertia f hg, h.char.one]
  · change ‖(μ (toAbsoluteGalois p g)).1 - 1‖ < 1
    rw [← norm_algebraMap' ℂ_[p], map_sub, e, map_one]; exact h.pro _ (hK _ g.2)

theorem multi_congr {ι R N : Type} [Fintype ι] [CommRing R] {M : ι → Type} [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)] [AddCommGroup N] [Module R N]
    (E : MultilinearMap R M N) {S : ∀ i, Submodule R (M i)} (h : ∀ x i, x i ∈ S i → E x = 0) {x y : ∀ i, M i} (k : ∀ i, x i - y i ∈ S i) : E x = E y := by
  have : LinearOrder ι := .lift' _ (Fintype.equivFin ι).injective
  simpa [sub_eq_zero] using (E.map_sub_map_piecewise x y .univ).trans (Finset.sum_eq_zero fun i _ => h _ i (by simpa using k i))

variable {ι : Type} [Fintype ι] [DecidableEq ι] {g : ι → GQ} {L : ι → Leg p} (z : P.Roots p)

open Classical in
variable (t star g L) in
def IsGlobal (G : Subgroup GQ) (R : Subring ℂ_[p]) (u : (GQ → ℤ) → ℂ_[p]) : Prop := ∀ S, IsLev p G S →
  ∃ μ : (∀ i, Rec.Pole p (Fin (L i).m)) → (GQ → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p],
    (∀ a f, IsFn G S f → (∀ r : ℝ, (∀ x ∈ G, ‖f x‖ ≤ r) → ‖μ a f‖ ≤ r) ∧ ((∀ x ∈ G, f x ∈ R) → μ a f ∈ R)) ∧
    ∀ χ k (ψ : ∀ i, Rec.Char p (L i).𝒢) (l : ∀ i, Rec.Emb p (L i).K → ℤ) (j : ι → ℤ), Z.IsChar G S χ → IsAlg B G χ k → t.Crit k →
      (∀ i (s : (L i).K.fixingSubgroup), (ψ i).toC ((L i).A.gal s) = (if B.inducedPlace (g i) ∈ B.P star then ArtinSoluble.C.cyc p / χ else χ) (B.loc (g i) s)) →
      (∀ i, (L i).Crit (ψ i) (l i)) → Flip.pair (μ · χ) (fun i => (L i).vec z (ψ i) (l i) (j i)) = u k * t.val G S (B.P star) χ

variable (hL : ∀ i, (L i).IsAt t star (fixedGrp K) (g i)) {inc : ∀ i, (L i).𝒢 →ₜ* Cl K.toSubgroup T}
  (hi : ∀ i s, inc i ((L i).A.gal s) = toCl _ T ⟨B.dec (g i) s, ((hL i).field s).1 s.2⟩)
include z hi

theorem has_of_seq {χ : Twist K} {k S χ'} (h : IsAlgSeq B T χ k S χ') {ψ : Rec.Char p (Cl K.toSubgroup T)} (e : ∀ x, ψ (toCl _ T x) = χ x) :
    (∀ᶠ m in NatHyperfilter, ∀ i (s : (L i).K.fixingSubgroup), Rec.Char.toC (ψ.comp (inc i)) ((L i).A.gal s) = χ' m (B.loc (g i) s)) ∧
      ∀ i, Has B (g i) (L i) (ψ.comp (inc i)) k := by
  refine (and_iff_left_of_imp fun a i => ?_).2 (eventually_all.2 fun i => (ev_loc h (g i)).mono fun m a s => ?_)
  · obtain ⟨m, a, b⟩ := (Eventually.and a h.alg).exists
    exact has_of_alg (hL i) z b.2 (a i)
  · rw [a ⟨s, ((hL i).field s).1 s.2⟩, ← e]
    exact congrArg ψ.toC (hi i s)

set_option maxHeartbeats 600000 in
theorem exists_theta [IsFiniteZpModule p (Cl K.toSubgroup T)] (ht : t.Good) (hK : t.Over K) (fixed : IsFixedField K.toSubgroup) (hT : IsLevel K T) {R u}
    (gl : IsGlobal t star g L z (fixedGrp K) R u) (hR : ∀ c : ℕ → R, ∃ b, HasLim (fun m => (c m : ℂ_[p])) (algebraMap W (𝕌 p) b))
    (hW : ∀ i, ∀ c ∈ Rec.CompletedUnramifiedIntegers p (L i).K, ∃ b, algebraMap W (𝕌 p) b = algebraMap ℂ_[p] _ c) (ret : ∀ i, C(Cl K.toSubgroup T, (L i).𝒢))
    (r1 : ∀ i a x, ret i (inc i a * x) = a * ret i x) (r0 : ∀ i j a x, i ≠ j → ret i (inc j a * x) = ret i x)
    {n : ι → ℕ} {α : ∀ i, Fin (n i) → Rec.Char p (L i).𝒢 → Rec.M p (Fin (L i).m)} (fam : ∀ i l, Rec.IsFam (Rec.CompletedUnramifiedIntegers p (L i).K) (α i l)) :
    ∃ θ : (∀ i, Fin (n i)) → Iwasawa W (Cl K.toSubgroup T), ∀ {χ k S χ'} {ψ : Rec.Char p (Cl K.toSubgroup T)}, IsPt T χ → t.Crit k → IsAlgSeq B T χ k S χ' →
      (∀ x, ψ (toCl _ T x) = χ x) → ∀ (d : ∀ i, Fin (n i) → ℂ_[p]) (c : ι → ℂ_[p]),
      (∀ i, let φ := tw (L i) (B.inducedPlace (g i) ∈ B.P star) (ψ.comp (inc i))
        ∑ l, d i l • α i l φ - c i • (L i).vec z φ (kk (L i) (B.inducedPlace (g i) ∈ B.P star) (localWeights₂ B (g i) (L i) k)) 0 ∈ (L i).G.cob (L i).U (φ.on (L i).A.art (L i).U.π)) →
      HasLim (fun m => (∏ i, c i) * (u k * t.val (fixedGrp K) (S m) (B.P star) (χ' m))) (∑ l, ev T W χ (θ l) * algebraMap ℂ_[p] _ (∏ i, d i (l i))) := by
  have hG := fieldSeq fixed
  obtain ⟨S₀, hS⟩ := hG.exists_setSeq hT.toIsPrimeSet
  have lev := ev_isLev fixed hT hS
  choose! μ₀ bd val using gl
  choose μ hμ using fun a => exists_limit (μ := fun m => μ₀ (S₀ m) a) hG hT hS hR (lev.mono fun m h => bd _ h a)
  have key : ∀ {χ k S χ'} {ψ : Rec.Char p (Cl K.toSubgroup T)}, IsPt T χ → t.Crit k → IsAlgSeq B T χ k S χ' → (∀ x, ψ (toCl _ T x) = χ x) → ∀ j : ι → ℤ,
      HasLim (fun m => u k * t.val (fixedGrp K) (S m) (B.P star) (χ' m)) (Flip.pair (ev T W χ ∘ μ) fun i =>
        (L i).vec z (tw (L i) (B.inducedPlace (g i) ∈ B.P star) (ψ.comp (inc i))) (kk (L i) (B.inducedPlace (g i) ∈ B.P star) (localWeights₂ B (g i) (L i) k)) (j i)) := by
    intro χ k S χ' ψ hχ cr sq e j
    obtain ⟨loc, has⟩ := has_of_seq z hL hi sq e
    have eS := sq.level.unique hS
    have fn : ∀ᶠ m in NatHyperfilter, IsFn (fixedGrp K) (S₀ m) (χ' m) := by filter_upwards [eS, sq.alg] with m a b using a ▸ isFn_char b.1
    refine (hasLim_pair _ (μ := fun m a => μ₀ (S₀ m) a (χ' m)) ?_ fun a => hμ a χ χ' hχ sq.lim fn).congr ?_
    · filter_upwards [lev, fn, ev_le hG sq.lim fun x => ((PointsOnArcs.norm_emb _).trans_le (PointsOnArcs.le_one (hχ.pro x))).trans_lt one_lt_two] with m a b c x
        using (bd _ a x _ b).1 _ c
    filter_upwards [lev, eS, sq.alg, loc] with m a b c d
    rw [b] at c ⊢
    refine val _ a _ k _ _ j c.1 c.2 cr (fun i s => ?_) fun i => (has i).crit (hL i) cr
    split_ifs with h
    · rw [tw_pos _ h, char_toC_div, d, Pi.div_apply, cyc_eq, ← B.dec_apply, eps_toC_gal B (g i)]
    · rw [tw_neg _ h]; exact d i s
  obtain ⟨η, hη, eη⟩ := exists_eta ht hK hT
  obtain ⟨η', eη'⟩ := PointsOnArcs.descend hη
  have alg := ht.isEta.alg.res (G₁ := fixedGrp K) (fun x h => by simpa using hK _ h) (isOpen_fixed fixed)
  have cr : t.Crit (t.Φ.indicator 1) := fun x => by by_cases h : x ∈ t.Φ <;> simp [h]
  obtain ⟨_, _, sq⟩ := exists_algSeq fixed hT hη alg one_pos fun x => by rw [eη]
  have has := (has_of_seq z hL hi sq eη').2
  have ek := fun i => (has i).kk_eq_indicator_range (hL i)
  obtain ⟨ν, h1, h2⟩ := Flip.exists_measure z L hW (fun i => (inc i).comp (sg (L i) (B.inducedPlace (g i) ∈ B.P star)))
    (fun i => (sg (L i) (B.inducedPlace (g i) ∈ B.P star)).toContinuousMap.comp (ret i))
    (fun i a x => (congrArg (sg _ _) (r1 i (sg _ _ a) x)).trans (by rw [map_mul, sg_involutive₂]; rfl)) (fun i j a x n => congrArg (sg _ _) (r0 i j _ x n))
    (fun i => om (L i) (B.inducedPlace (g i) ∈ B.P star)) (fun i => by rw [om]; split_ifs <;> simp) μ η' (fun i => by rw [← ek]; exact (has i).crit (hL i) cr)
    fun ψ f fin hf => by
      obtain ⟨χ, hχ, -, e⟩ := PointsOnArcs.exists_twist hη (.id _) _ fin
      have e' : ∀ x, ψ (toCl _ T x) = χ x := fun x => by rw [e, ← eη']; exact (mul_div_cancel (η' _) _).symm
      obtain rfl := hχ.eq_ev hT f fun x => by rw [hf, e']; rfl
      obtain ⟨n, n0, hn⟩ := PointsOnArcs.fin_iff.1 fin
      obtain ⟨S, χ', sq⟩ := exists_algSeq fixed hT hχ alg n0 fun x => by
        rw [← eη, PadicComplex.coe_eq, PadicComplex.coe_eq, ← map_pow, ← map_pow, ← Units.val_pow_eq_pow_val, e, mul_pow, hn, mul_one]; rfl
      have k := key hχ cr sq e'
      simp only [ek] at k
      exact ⟨_, fun j => (k 0).unique (k j)⟩
  choose θ hθ using fun l : ∀ i, Fin (n i) => h1 (fun i => α i (l i)) fun i => fam i _
  refine ⟨θ, fun {χ k S χ' ψ} hχ cr sq e d c h => ?_⟩
  have isEv : Flip.IsEv ψ (ev T W χ) := (toCl_surjective _ _).forall.2 fun x => by rw [hχ.ev_of hT, e]; rfl
  obtain ⟨E, e1, e2, e3⟩ := h2 ψ _ isEv
  have eq := multi_congr E e2 h
  rw [E.map_sum] at eq
  simp only [E.map_smul_univ] at eq
  refine (congrArg (HasLim _) ?_).mpr ((HasLim.const (∏ i, c i)).mul (key hχ cr sq e 0))
  refine Eq.trans (Finset.sum_congr rfl fun l _ => ?_) (eq.trans (congrArg (_ * ·) (e3 _ fun i => ((has_of_seq z hL hi sq e).2 i).crit (hL i) cr)))
  rw [hθ l ψ _ isEv, ← e1, mul_comm]; rfl

end ArtinSoluble.C.Zeta.Flip.Join
