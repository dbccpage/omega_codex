import Gln.ArtinConjecture.SolubleLayers.LinearMethod.LeadingForms.GroupRingElement
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Bundles.SliceData
noncomputable section
namespace ArtinSoluble.L.SliceTheory
open Function Lines Expansion Lead.Groups
open Lead (full)
variable {p : ℕ} [Fact p.Prime] {D : Setting p} {X : R.Slice D.toR} {M : Meas X} {O O' ι : Type} [CommRing O] [CommRing O']
  [Fintype ι] [DecidableEq ι] {L B : D.Layer} {Q Q' : Finset D.Probe} {S S' : LagrangianBundles.Lev D} {w : Place p} {Z : Set (Place p)}

variable (L S) in
def blkLv : KuriharaNumbers.KuriharaLevel D.K := ⟨S.S ∪ (exists_level_unramifiedOutside_allGood L).choose.S, S.level.union (exists_level_unramifiedOutside_allGood L).choose.level.toIsPrimeSet⟩

theorem IsRamifiedLevel.mono {T T' : KuriharaNumbers.KuriharaLevel D.K} (r : IsRamifiedLevel L T) (l : T.S ⊆ T'.S) (g : AllGood D T'.S) : IsRamifiedLevel L T' :=
  ⟨r.1.trans l, fun w n => r.2.1 w (n <| l ·), g⟩

variable (L S) in
theorem blkLv_spec : S.S ⊆ (blkLv L S).S ∧ IsRamifiedLevel L (blkLv L S) :=
  ⟨Set.subset_union_left, IsRamifiedLevel.mono (exists_level_unramifiedOutside_allGood L).choose_spec Set.subset_union_right ((allGood_lev S).union (exists_level_unramifiedOutside_allGood L).choose_spec.2.2)⟩

theorem antiTw_ch_probe_eq_one {T : KuriharaNumbers.KuriharaLevel D.K} (h : S.S ⊆ T.S) (q : D.Probe) : (antiTw X le_rfl T h).ch q.φ = 1 := by
  rw [anticyclotomicTwist_character_apply _ _ q.isDeep.isFrob.1, q.toT_eq_one_of_mem_decomposition ((allGood_lev S).probe _) q.isDeep.isFrob.mem_D, map_one, map_one]

namespace Meas.Layers
variable (hM : M.Layers)
include hM

theorem anti_blkAt [IsDomain O] (hQ : L.Splits Q) {T T' : KuriharaNumbers.KuriharaLevel D.K} (h : S.S ⊆ T.S) (r : IsRamifiedLevel L T) (l : T ≤ T') (g : AllGood D T'.S)
    {j : S.edge.𝔸 X.Λ →+* O} (inj : Injective j) {η : L.Gal →* O} (hη : IsPChar η) (t b) :
    ∃ c ≠ 0, ∀ J, M.blkAt Q t b ((antiTw X le_rfl T' (h.trans l)).map j) η J = c * M.blkAt Q t b ((antiTw X le_rfl T h).map j) η J := by
  have one := antiTw_ch_probe_eq_one (X := X) h
  have tr (w) (g : D.Good w) (φ) (f : w.IsFrob D.K φ) (P : Polynomial X.Λ)
      (e : P.eval₂ (antiTw X le_rfl T h).coef ((antiTw X le_rfl T h).ch φ) = 0) : P = 0 := by
    rw [anticyclotomicTwist_character_apply _ _ f.1, show (antiTw X le_rfl T h).coef = (algebraMap (Iwasawa X.Λ (D.T S.S)) _).comp (algebraMap _ _) from RingHom.ext (anti_coef le_rfl h),
      ← Polynomial.hom_eval₂, map_eq_zero_iff _ (Edge.algebraMap_injective ..)] at e
    exact transcendental_iff.1 (transcendental_frob X S g (φ := ⟨φ, f.1⟩) f) P e
  rw [← anti_raise le_rfl h l]
  exact (show ∀ {A : Type} [CommRing A] (x : KuriharaNumbers.BoundaryTwist D.B D.K X.Λ A) (j : A →+* O) (l : x.T ≤ T'), Injective j → IsRamifiedLevel L x.T → (∀ q : D.Probe, x.ch q.φ = 1) →
      (∀ w, D.Good w → ∀ φ, w.IsFrob D.K φ → ∀ P : Polynomial X.Λ, P.eval₂ x.coef (x.ch φ) = 0 → P = 0) →
      ∃ c ≠ 0, ∀ J, M.blkAt Q t b ((x.raise l).map j) η J = c * M.blkAt Q t b (x.map j) η J from fun x j l inj r one tr =>
    hM.blkAt_raise hQ (x := x.map j) r (fun q => (congrArg j (one q)).trans j.map_one) t b hη l g fun w g φ f P e =>
      tr w g φ f P (inj (by rw [Polynomial.hom_eval₂, map_zero]; exact e))) (antiTw X le_rfl T h) j l inj r one tr

variable (L S Q) in
theorem exists_blkForm (t J) : ∃ c : L.Gal → S.edge.𝔸 X.Λ, L.Splits Q → ∀ (K : Type) [CommRing K] (j : _ →+* K) (η : L.Gal →* K), IsPChar η →
    ∀ b, ∑ g, j (c g) * (η g * (L.branchGal b g : ℤ)) = M.blkAt Q t b ((antiTw X le_rfl _ (blkLv_spec L S).1).map j) η J := by
  by_cases hQ : L.Splits Q
  exacts [(hM.exists_blk hQ (x := antiTw X le_rfl _ (blkLv_spec L S).1) (blkLv_spec L S).2 (antiTw_ch_probe_eq_one _) t J).imp fun _ h _ => h, ⟨0, (absurd · hQ)⟩]

def blkForm (S : LagrangianBundles.Lev D) (L : D.Layer) (Q t J) := (hM.exists_blkForm L Q S t J).choose

theorem blkForm_eq (hQ : L.Splits Q) (j : S.edge.𝔸 X.Λ →+* O) {η : L.Gal →* O} (h : IsPChar η) (t b J) :
    ∑ g, j (hM.blkForm S L Q t J g) * (η g * (L.branchGal b g : ℤ)) = M.blkAt Q t b ((antiTw X le_rfl _ (blkLv_spec L S).1).map j) η J :=
  (hM.exists_blkForm L Q S t J).choose_spec hQ O j η h b

theorem blkForm_at {K : Type} [Field K] (hQ : L.Splits Q) {T : KuriharaNumbers.KuriharaLevel D.K} (h : S.S ⊆ T.S) (r : IsRamifiedLevel L T) {j : S.edge.𝔸 X.Λ →+* K}
    (inj : Injective j) {η : L.Gal →* K} (hη : IsPChar η) (t b) : ∃ c ≠ 0, ∀ J,
    M.blkAt Q t b ((antiTw X le_rfl T h).map j) η J = c * ∑ g, j (hM.blkForm S L Q t J g) * (η g * (L.branchGal b g : ℤ)) := by
  obtain ⟨T', l, l', g⟩ : ∃ T', T ≤ T' ∧ blkLv L S ≤ T' ∧ AllGood D T'.S := ⟨_, le_sup_left, le_sup_right, r.2.2.union (blkLv_spec L S).2.2.2⟩
  obtain ⟨c, c0, hc⟩ := hM.anti_blkAt hQ h r l g inj hη t b
  obtain ⟨d, d0, hd⟩ := hM.anti_blkAt hQ (blkLv_spec L S).1 (blkLv_spec L S).2 l' g inj hη t b
  exact ⟨c⁻¹ * d, by simp [c0, d0], fun J => by rw [hM.blkForm_eq hQ j hη, mul_assoc, ← hd, hc, inv_mul_cancel_left₀ c0]⟩

def tower : LagrangianBundles.Tower D X.Λ where
  F S := ⟨M.layerLeadingForm S, hM.blkForm S⟩
  norm_relation_layer h _ _ s hQ := hM.norm_relation_layer s hQ h
  norm_blk S L Q _ hQ _ K _ j inj t η := by
    obtain ⟨b, ν, hν, e⟩ := exists_branch η
    obtain ⟨c, c0, hc⟩ := hM.blkForm_at hQ (subset_trans (b := S.S) (bot_le (a := S)) (blkLv_spec L S).1) (blkLv_spec L S).2 inj hν t b
    refine ⟨c, c0, fun J => ?_⟩
    have := hM.blkForm_eq hQ (j.comp (LagrangianBundles.Lev.res X.Λ (bot_le (a := S)))) hν t b J
    have mm {A A' : Type} [CommRing A] [CommRing A'] (x : KuriharaNumbers.BoundaryTwist D.B D.K X.Λ A) (i : A →+* A') (j : A' →+* K) : x.map (j.comp i) = (x.map i).map j := rfl
    rw [mm, anti_map, hc] at this
    simpa only [e, RingHom.comp_apply] using this

theorem drops [X.Principal] : (hM.tower.F ⊥).Drops X (algebraMap (Iwasawa X.Λ (D.T (⊥ : LagrangianBundles.Lev D).S)) _) := by
  intro L Q Q' y h k
  obtain ⟨I, e⟩ := hM.drop k.safe k.splits h
  refine ⟨algebraMap X.Λ _ (∏ z ∈ I, -(X.H z.1.1.w).derivative.eval 1), ?_, e ⊥⟩
  rw [R.SliceRing.reduction_π, Iwasawa.mapCoeff_algebraMap, map_prod, map_prod]
  refine y.asIdeal.primeCompl.prod_mem fun z _ m => (hM.simple_iff_derivative y _).1 (k.simple _ z.1.2) ?_
  rw [map_neg, map_neg] at m
  rw [Polynomial.derivative_map, Polynomial.eval_one_map]; exact neg_mem_iff.1 m

theorem derivative_ne (q : D.Probe) : (X.H q.w).derivative.eval 1 ≠ 0 := fun e =>
  (hM.simple_iff_derivative ⊥ q).1 (R.Setting.simple_bot q) (by rw [Polynomial.derivative_map, Polynomial.eval_one_map, e]; simp)

end Meas.Layers
end ArtinSoluble.L.SliceTheory
